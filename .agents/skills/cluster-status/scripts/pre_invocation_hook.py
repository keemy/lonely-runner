#!/usr/bin/env python3
"""PreInvocation hook for zero-LLM /cluster-status fast path.

- Pure `/cluster-status` (or strictly known CLI flags: --all, --no-http, --recent N, --run ID):
  renders live Markdown inline via metadata.user_markdown and terminates before calling any model.
- `/cluster-status <question>`:
  pre-injects the live cluster snapshot into systemMessage so the model answers in one turn.
- Everything else (or invocationNum != 0): exits immediately with {} (fail-open).
"""

import json
import re
import shlex
import sys
from pathlib import Path
from typing import Dict, Optional, Tuple

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))


def extract_user_text(raw: str) -> str:
    text = (raw or "").strip()
    m = re.search(r"<USER_REQUEST>\s*(.*?)\s*</USER_REQUEST>", text, flags=re.DOTALL)
    if m:
        text = m.group(1).strip()
    return text


def parse_pure_flags(rest: str) -> Optional[Dict[str, object]]:
    """Return kwargs for cluster_status.render_status if rest contains ONLY valid flags, else None."""
    if not rest:
        return {"recent": 5, "run_id": None, "show_all": False, "check_http": True}
    try:
        tokens = shlex.split(rest)
    except ValueError:
        return None

    recent = 5
    run_id: Optional[str] = None
    show_all = False
    check_http = True
    i = 0
    while i < len(tokens):
        tok = tokens[i]
        if tok == "--all":
            show_all = True
            i += 1
        elif tok == "--no-http":
            check_http = False
            i += 1
        elif tok == "--recent" and i + 1 < len(tokens):
            try:
                recent = int(tokens[i + 1])
            except ValueError:
                return None
            i += 2
        elif tok == "--run" and i + 1 < len(tokens):
            run_id = tokens[i + 1]
            i += 2
        else:
            return None
    return {
        "recent": recent,
        "run_id": run_id,
        "show_all": show_all,
        "check_http": check_http,
    }


def match_command(text: str) -> Tuple[bool, str]:
    if text == "/cluster-status":
        return True, ""
    if text.startswith("/cluster-status"):
        after = text[len("/cluster-status") :]
        if after and after[0].isspace():
            return True, after.strip()
    return False, ""


def main() -> None:
    try:
        raw_in = sys.stdin.read()
        if not raw_in.strip():
            print("{}")
            return
        payload = json.loads(raw_in)
        if payload.get("invocationNum", 0) != 0:
            print("{}")
            return

        user_text = extract_user_text(payload.get("lastUserInput", ""))
        matched, rest = match_command(user_text)
        if not matched:
            print("{}")
            return

        import cluster_status  # lazy import only when /cluster-status matched

        pure_kwargs = parse_pure_flags(rest)
        if pure_kwargs is not None:
            md = cluster_status.render_status(
                recent=int(pure_kwargs["recent"]),
                run_id=pure_kwargs["run_id"],  # type: ignore[arg-type]
                show_all=bool(pure_kwargs["show_all"]),
                check_http=bool(pure_kwargs["check_http"]),
                markdown=True,
            )
            result = {
                "injectSteps": [
                    {
                        "systemMessage": {
                            "systemMessage": "",
                            "metadata": {"user_markdown": md},
                        }
                    }
                ],
                "terminationBehavior": "terminate",
            }
            print(json.dumps(result))
            return

        snapshot = cluster_status.render_status(markdown=False)
        result = {
            "injectSteps": [
                {
                    "systemMessage": {
                        "systemMessage": (
                            "Live cluster-status snapshot (pre-fetched by PreInvocation hook — "
                            "no need to re-run cluster_status.py unless drilling into a specific --run):\n\n"
                            + snapshot
                        )
                    }
                }
            ],
            "terminationBehavior": "",
        }
        print(json.dumps(result))
    except Exception:
        print("{}")


if __name__ == "__main__":
    main()

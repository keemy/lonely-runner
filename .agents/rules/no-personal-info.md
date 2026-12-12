---
description: Do not commit personal info (usernames, hostnames, emails, Tailscale/private IPs, or local home paths) into the repository
trigger: always_on
---

# No Personal Info in Tracked Files

Never write or commit personal information into repository files (documentation, scripts, comments, logs, or configs):
- No personal Windows/macOS/Linux usernames, home-directory paths (`/Users/<user>/...`, `C:\Users\<user>\...`), or personal email addresses.
- No machine hostnames (`DESKTOP-*`, `<coordinator-host>`, etc.) or private/Tailscale IP addresses (`100.x.y.z`, `192.168.x.y`, `10.x.y.z`) — always refer to fleet machines by their abstract `worker_id` (`cafe-1`, `cafe-2`, `office-1`, `coordinator`) and use placeholders like `<coordinator-ip>`.
- No API keys, Tailscale auth keys (`tskey-*`), tokens, or credentials.
- Never stage or commit `tools/fleet/fleet.db*` or raw worker logs containing local paths/hostnames.

# Windows Fleet Setup Scripts (PowerShell)

Run in **PowerShell as Administrator** on each new Windows machine.

---

## 1. Standard Worker Setup (Every Windows Machine)

Replace `tskey-auth-YOUR_KEY` with a reusable Tailscale auth key from `https://login.tailscale.com/admin/settings/keys`.  
*(Remove `--hostname=...` if you want Tailscale to keep the PC's existing Windows hostname.)*

```powershell
# --- CONFIG ---
$AuthKey  = "tskey-auth-YOUR_KEY"
$Hostname = "cafe-3"   # change per box, or remove --hostname below
$PubKey   = "ssh-ed25519 AAAAC3NzaC1lZDI1NTE5AAAAIKzy3qYgLxa9ixxHvf8c/ndX3SUKYI6IanONmwOYj6lr devin1891@gmail.com"

# 1. Install Tailscale silently and join in Unattended mode (survives reboots/logouts)
winget install Tailscale.Tailscale --silent --accept-package-agreements --accept-source-agreements
Start-Sleep -Seconds 5
& "$env:ProgramFiles\Tailscale\tailscale.exe" up --unattended --auth-key="$AuthKey" --hostname="$Hostname"

# 2. Prevent sleep / hibernation while on AC power
powercfg /change standby-timeout-ac 0
powercfg /change hibernate-timeout-ac 0

# 3. Install & start OpenSSH Server + open firewall on all profiles
Add-WindowsCapability -Online -Name OpenSSH.Server~~~~0.0.1.0
Start-Service sshd
Set-Service -Name sshd -StartupType Automatic
New-NetFirewallRule -Name "OpenSSH-Server-In-TCP" -DisplayName "OpenSSH Server (sshd)" `
    -Enabled True -Direction Inbound -Protocol TCP -Action Allow -LocalPort 22 -Profile Any -ErrorAction SilentlyContinue

# 4. Install passwordless SSH public key (covers both Admin and standard accounts)
$AdminAuth = "C:\ProgramData\ssh\administrators_authorized_keys"
Set-Content -Path $AdminAuth -Value $PubKey -Encoding ascii
icacls $AdminAuth /inheritance:r /grant "Administrators:F" /grant "SYSTEM:F"

New-Item -ItemType Directory -Force -Path "$env:USERPROFILE\.ssh" | Out-Null
Set-Content -Path "$env:USERPROFILE\.ssh\authorized_keys" -Value $PubKey -Encoding ascii

# 5. Install Python 3 (for worker.py; replaces the Microsoft Store stub)
winget install Python.Python.3.12 --silent --accept-package-agreements --accept-source-agreements
```

*(After running, remember to click `...` → **Disable key expiry** on the machine in Tailscale Admin Console.)*

---

## 2. Build-Box Toolchain Add-On (1 Machine Only, e.g. `cafe-1`)

Only needed on the single machine that compiles `lr-solver.exe` with CUDA:

```powershell
# 1. Visual Studio 2022 Build Tools (MSVC C++ compiler + Windows SDK, required by Rust & nvcc)
winget install Microsoft.VisualStudio.2022.BuildTools --silent --accept-package-agreements --accept-source-agreements `
    --override "--quiet --wait --norestart --add Microsoft.VisualStudio.Workload.VCTools --includeRecommended"

# 2. NVIDIA CUDA Toolkit (provides nvcc for RTX 5060 Ti sm_120)
winget install Nvidia.CUDA --silent --accept-package-agreements --accept-source-agreements

# 3. Rust toolchain (rustup + cargo) & Git
winget install Rustlang.Rustup --silent --accept-package-agreements --accept-source-agreements
winget install Git.Git --silent --accept-package-agreements --accept-source-agreements
```

*(Open a fresh shell after installation so `cl.exe`, `nvcc`, and `cargo` are on `PATH`.)*

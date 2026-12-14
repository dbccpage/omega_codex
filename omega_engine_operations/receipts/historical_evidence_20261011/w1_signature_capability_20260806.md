# W1 signature capability — measurements, 2026-08-06

Companion to `w1_gating_measurements_20260805.md`. Establishes what the
`OperatorSignature` path can actually be built on, on this machine and with the
hardware the operator holds. Every command is reproduced.

`AuthorityEffect: None.` This records measurements. It authorizes nothing.

---

## 1. Host capability

```
$ ssh -V
OpenSSH_10.3p1, OpenSSL 3.5.6 7 Apr 2026

$ ls C:/Windows/System32/OpenSSH/
... ssh-sk-helper.exe        <- FIDO middleware present
... ssh-pkcs11-helper.exe    <- PKCS#11 present
```

`-sk` key types need OpenSSH >= 8.2 and the `ssh-sk-helper` middleware. Both
present. **Host is capable.**

**Gotcha:** two `ssh-keygen` are on PATH and Git's comes first.

```
C:\Program Files\Git\usr\bin\ssh-keygen.exe     <- first on PATH
C:\Windows\System32\OpenSSH\ssh-keygen.exe      <- the one to invoke
```

Invoke the System32 one explicitly; a failure from Git's build says nothing about
the device.

## 2. Device

```
$ Get-PnpDevice | Where-Object { $_.FriendlyName -match 'Yubi|FIDO|Security Key|Smart Card|U2F' }
Status Class    FriendlyName       InstanceId
OK     HIDClass HID-compliant fido HID\VID_1050&PID_0120&...
```

VID `1050` = Yubico. **Exactly one interface: FIDO HID.** No CCID smart-card
interface and no OTP keyboard interface, which means:

- **no PIV applet** — the PKCS#11 fallback does not exist on this device
- **no OpenPGP applet** — the GPG fallback does not exist either

FIDO is the only applet. Two fallback paths considered during design are therefore
unavailable and should not be planned around.

## 3. Generation: CTAP1 only

```
$ ssh-keygen -t ed25519-sk -f ~/.ssh/probe2 -N ""
(fails)

$ ssh-keygen -t ecdsa-sk -f ~/.ssh/anomalon_probe -N "" -C "probe"
Generating public/private ecdsa-sk key pair.
You may need to touch your authenticator to authorize key generation.
The key fingerprint is:
256 SHA256:Mcct948yl7Q7pykAfzKln+/Us+Qz5L5nNYgjmLcFlg8 probe (ECDSA-SK)
```

`ed25519-sk` requires FIDO2/CTAP2; `ecdsa-sk` works over CTAP1/U2F. **This device
is CTAP1 only.**

Consequences:

- `sk-ecdsa-sha2-nistp256@openssh.com` is the key type available
- **`-O verify-required` (FIDO2 PIN) is unavailable.** There is no
  "something you know" factor on this device; presence is the only factor
- touch **is** required, which is the property the design depends on

The on-disk private file is 565 bytes and is a **credential handle**, not key
material — the signing key never leaves the device. That file being readable by
every agent on this host is expected and harmless.

## 4. End-to-end verification against real repository state

Payload built from live values (`origin/main` at the time, its tree, and a digest
over the live ruleset), in the shape of EPIC-008 §W1.8:

```
omega-lander-payload v1
sealed=ee5f02d52161d5729ce9c32a993697578af8ed24
base=ee5f02d52161d5729ce9c32a993697578af8ed24
delta=fd6d2c3f007f0cb925a4bf23b39cc9d7db388a7f
policy=0341fbed3ec3ba9b64206e7f6e7a1f67d2d67c8b82237cac7243236c95871ec4
nonce=b1703c229c94cbe47d7c17340f22d249
expires=2026-08-07T00:00:00Z
```

Signed with `-n omega-lander`; the device prompted **`Confirm user presence`**.

`allowed_signers` names the principal `ooutwire`.

| # | Case | Result | Exit |
|---|---|---|---|
| 1 | real signature, right principal + namespace | `Good "omega-lander" signature for ooutwire` | 0 |
| 2 | one byte of `delta` changed | `Signature verification failed: incorrect signature` | 127 |
| 3 | same signature replayed with `-n git` | `namespace does not match` | 127 |
| 4 | unknown principal `abadonna` | `Could not verify signature` | 127 |
| 5 | empty trust store | `Could not verify signature` | 127 |

Case 1 is the anti-vacuity: a verifier that rejects everything would satisfy 2–5.

**Verification requires no device and no touch.** The lander can check an
authorization it cannot produce — which is the asymmetry the whole path rests on.

## 5. Finding: touch habituation defeats "user presence"

Discovered while preparing a forgery demonstration, **before it was run**.

The intended test was to invoke `ssh-keygen -Y sign` from an agent context to show
that possession of the handle file is insufficient. That test would have made the
operator's key **blink**. Had the operator touched it — reflexively, having touched
it twice in the preceding minutes — the agent would have obtained a valid signature
over a payload of its own choosing, which the operator never read.

The hardware guarantees a signature requires a human touch. **It guarantees nothing
about which human intent that touch expressed.**

Every agent on this host can trigger a prompt at any time. The attack is:

1. agent requests a signature over a payload of its choosing
2. key blinks
3. operator touches it, because it blinked and a touch was expected

There is a second-order form. Two `ssh-keygen` processes can await the device
simultaneously. The operator cannot distinguish blinks, and a single touch goes to
whichever process holds the device. The tell is that **the expected signature does
not appear** — which reads as a bad contact and invites a second touch. The first
touch signed the attacker's payload; the second signs the operator's, and both
succeed.

### Controls, by category

| Control | Enforcement | Discipline |
|---|---|---|
| Key physically absent between windows | ✓ physical | |
| FIDO2 PIN | — **unavailable on this device** | |
| Signing on a host the swarm does not run on | ✓ | |
| Payload-derived challenge in the helper | | ✓ bypassable by invoking `ssh-keygen` directly |
| "Only the operator initiates signing" | | ✓ |

A password in front of the signing helper is **not** a control: an agent need not
use the helper. It can invoke `ssh-keygen` itself. Anything enforced in a wrapper
is advisory against something that runs wrappers.

### Operator protocol (adopted)

```
0.  Prepare and READ the payload          <- key NOT inserted
1.  Insert key
2.  One blink, one touch
3.  Expected .sig appeared?
      yes -> verify it covers the intended payload
      no  -> REMOVE KEY. Do not touch again. Investigate.
4.  Remove key
```

Step 0 precedes insertion so the window in which a blink is possible is seconds
rather than minutes. Step 3's abort rule is the countermeasure to the race: a first
touch that "did not work" is evidence of a competing request, not a bad contact.

## 6. What this does not establish

- **No PIN.** Presence is the only factor on this device.
- **Wrapper-level controls are not enforcement** and are recorded as discipline.
- **The swarm can still trigger a prompt.** The residual is bounded by the key
  being absent, not by anything in software on this host.
- A single key plus a fail-closed lander is a **bricking hazard**: lose it and the
  repository becomes unlandable with no recovery path. Threshold signing is
  availability engineering as much as coercion resistance.
- Android passkey registration was attempted and is a **category error**: a passkey
  authenticates to a relying party and cannot sign an arbitrary payload. It is not
  a route to this capability. Termux + `ssh-keygen` would be.

## 7. Open

- second device ordered (YubiKey 5) — restores availability and adds PIN
- threshold `k`-of-`n` over distinct principals, not a split key
- moving the ceremony to a host the swarm does not run on remains the only control
  that reduces the trigger surface to zero

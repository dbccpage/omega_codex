# The Circus / SIS Apparatus & Real-World Structure

**Bounded Context:** `omega_engine/moscow/govt/intelligence_community`
**Location:** `omega_engine/moscow/govt/intelligence_community/circus/documentation/01_circus_sis_apparatus_and_real_world_structure.md`
**Status:** Public-record summary with labelled historical and literary layers
**AuthorityEffect:** `None` (documentation only; dormant and unhooked)

---

## 1. The real Service (public record)

The **Secret Intelligence Service (SIS)**, commonly **MI6**, is the United Kingdom's foreign intelligence service, founded in **1909** under its first Chief, **Mansfield Smith-Cumming** — the original "C", whose habit of signing in green ink set the style every successor Chief has kept: the Chief of SIS is still known simply as **"C"**. The Service was publicly avowed only in 1992 and put on a statutory footing by the **Intelligence Services Act 1994**. The Chief is appointed by and reports to the **Foreign Secretary**, is accountable to Parliament through the **Intelligence and Security Committee**, and works to requirements set through the **Joint Intelligence Committee (JIC)**. Headquarters has been at **85 Albert Embankment (Vauxhall Cross)**, London, since 1994. **Blaise Metreweli** became Chief in October 2025, the first woman to hold the post.

SIS's sister services — the **Security Service (MI5)**, **GCHQ**, and **Defence Intelligence** — are separate organizations; they appear in this estate only where SIS's liaison and JIC machinery touches them.

### 1.1 What is, and is not, public about its structure

Unlike the CIA, SIS does not publish a directorate chart. What the public record does support:

- The **Chief's office** and the accountability chain above (d01).
- The **classical structure** from official histories: geographic **Controllerates** directing overseas stations and numbered **Production (P) sections**, with **Requirements (R) sections** representing Whitehall customers (d02, b01). This is history, not a current org chart.
- The **counter-intelligence sections** of the wartime and early Cold War Service: **Section V** (counter-intelligence; Felix Cowgill) and **Section IX** (Soviet counter-intelligence from 1944), headed by **Kim Philby** before his exposure as a Soviet penetration agent — the Cambridge Five failure that defines the Service's public counter-intelligence history (d04).
- **Liaison** as a core function, including the UK-US relationship formalized for signals intelligence in the 1946 UKUSA agreement (b02), and a publicly acknowledged **training establishment at Fort Monckton**, Gosport (b03).

Anything finer about the modern internal structure would be invention. This estate does not invent it: in-world elaborations are labelled fictional where they appear at all.

### 1.2 The literary layer

Le Carre's Circus — Smiley, Control, the Lamplighters and Scalphunters — is the source of this estate's in-world name and of Moscow's mole-hunting vocabulary. It is fiction about a service le Carre himself served in (MI5 and MI6, 1959-1964), and it is recorded as fiction (b04). The NKVD estate's `02_directorate_circus.yaml` builds a fictional CCRIC directorate out of that cast; that file is a different organ from this estate and remains untouched.

## 2. The in-world layer (fictional)

In Moscow's world the Circus is the community's **foreign affiliate of record**: the real allied service against which the fictional apparatus measures its counter-intelligence stories. It is registered in the canon as an affiliate under `foreign_affiliates`, at **standby**, because the canon's member mapping is pinned by the `omega_engine_government` validator to the existing US member codes and this pass changes no code. Promotion to a full member key is a government-code change and is fenced for Jeremy.

## 3. Relationship to neighbouring estates

- `cia/` — the real CIA, a canon member; the Circus's closest liaison counterpart, recorded the same way.
- `nkvd/` — fictional CCRIC apparatus. Its Circus-named directorate is in-world fiction and is not this Service.
- Canon registry — `omega_engine/moscow/govt/anomalon_councils/documentation/intelligence_community.yaml`, `foreign_affiliates` section.

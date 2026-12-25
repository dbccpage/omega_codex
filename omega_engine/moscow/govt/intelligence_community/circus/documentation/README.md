# The Circus (SIS / MI6) Design Documentation Estate (Moscow mirror)

**Status:** Real-world agency record with labelled historical and literary layers, dormant in-world estate
**AuthorityEffect:** `None` (documentation and registry only; governed by Prime Rule Zero)
**Location:** `omega_engine/moscow/govt/intelligence_community/circus/`
**Canon:** registered as a foreign affiliate in `omega_engine/moscow/govt/anomalon_councils/documentation/intelligence_community.yaml` (`foreign_affiliates.circus`; see the fence note there for why it is not a member key)

---

## 1. What this estate is

"The Circus" is John le Carre's name for the British Secret Intelligence Service in his novels, and it is Jeremy's designation for MI6 in-world. This folder records the **real** SIS — founded 1909, headed by "C", headquartered at Vauxhall Cross — in the same estate shape as the fictional `nkvd/` apparatus, with three layers kept strictly separate in every file:

- **Real-world facts** (`real_world_scope`): what the public record supports.
- **Historical public record**: the classical controllerate/section structure, which is documented history, not current organization. SIS does **not** publish its modern internal directorate structure; where that is the case, the files say so rather than inventing detail.
- **Literary/fictional**: le Carre's inventions (Lamplighters, Scalphunters, and the Smiley cast) are recorded as literature, never as fact — see `bureaus/b04_lamplighters_and_scalphunters.yaml`.

Moscow's government and intelligence organs are deliberately **dormant and unhooked**: this estate wires nothing, routes nothing, and authorizes nothing.

## 2. Master Document Index

1. **[01. The Circus / SIS Apparatus & Real-World Structure](01_circus_sis_apparatus_and_real_world_structure.md)**
   - Founding and "C", accountability, the sister services, the historical sections, and the estate's governance fence.

## 3. Component files

- `directorates/` — d01 Chief of Service ("C"), d02 Production Controllerates (historical), d03 Requirements & Liaison, d04 Counter-Intelligence Sections V & IX (historical).
- `bureaus/` — b01 Requirements Sections, b02 Allied Liaison, b03 Training Establishment (Fort Monckton), b04 Lamplighters & Scalphunters (literary).

## 4. Not this estate

`nkvd/directorates/02_directorate_circus.yaml` is a **fictional CCRIC directorate** staffed with le Carre characters (Smiley, Control, Guillam, Karla). It belongs to the NKVD estate, predates this one, and is untouched by it. This `circus/` estate is the top-level record of the real Service; the NKVD file is an in-world counter-intelligence directorate that borrows the name. The cross-reference runs one way (this README names the distinction) precisely so the two are never read as duplicate owners of one organ.

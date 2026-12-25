# The CIA Design Documentation Estate (Moscow mirror)

**Status:** Real-world agency record, dormant in-world estate
**AuthorityEffect:** `None` (documentation and registry only; governed by Prime Rule Zero)
**Location:** `omega_engine/moscow/govt/intelligence_community/cia/`
**Canon:** registered member `cia` in `omega_engine/moscow/govt/anomalon_councils/documentation/intelligence_community.yaml` (estate link recorded in that file's `foreign_affiliates.estate_links`)

---

## 1. What this estate is

This folder records the **real** Central Intelligence Agency — its actual directorates and mission centers, from public sources — in the same estate shape as the fictional `nkvd/` apparatus beside it, so Moscow's intelligence community can hold the real foreign services it mirrors next to its invented ones.

Two layers are kept strictly separate in every file:

- **Real-world facts** (`real_world_scope`): the public record — agency publications and official history. The CIA was created by the National Security Act of 1947; it is headquartered at Langley, Virginia; its modern form has five directorates (2015 reorganization) and cross-directorate mission centers.
- **In-world role** (`in_world_role`): the fictional Moscow mapping, labelled fictional in every file. Moscow's government and intelligence organs are deliberately **dormant and unhooked** in the current build: this estate wires nothing, routes nothing, and authorizes nothing.

## 2. Master Document Index

1. **[01. The CIA Apparatus & Real-World Structure](01_cia_apparatus_and_real_world_structure.md)**
   - Founding, headquarters, leadership, the five directorates, the mission centers, and the estate's governance fence.

## 3. Component files

- `directorates/` — d01 Analysis, d02 Operations, d03 Science & Technology, d04 Digital Innovation, d05 Support.
- `bureaus/` — b01 China Mission Center, b02 Counterterrorism, b03 Counterintelligence, b04 Counterproliferation, b05 Transnational & Technology, b06 Offices of the Director.

## 4. Governance Notice

$$\text{AuthorityEffect: None}$$

Status in the canon's terms: the `cia` member record is Jeremy's existing canon entry and is unchanged by this estate. This folder is documentation only — no code in `omega_engine_government` reads it, and no runtime behavior depends on it.

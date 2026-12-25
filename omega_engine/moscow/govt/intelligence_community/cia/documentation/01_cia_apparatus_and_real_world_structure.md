# The CIA Apparatus & Real-World Structure

**Bounded Context:** `omega_engine/moscow/govt/intelligence_community`
**Location:** `omega_engine/moscow/govt/intelligence_community/cia/documentation/01_cia_apparatus_and_real_world_structure.md`
**Status:** Public-record summary with a labelled fictional in-world layer
**AuthorityEffect:** `None` (documentation only; dormant and unhooked)

---

## 1. The real Agency (public record)

The Central Intelligence Agency is the United States' primary civilian foreign intelligence service. Established by the **National Security Act of 1947**, it is headquartered at the George Bush Center for Intelligence, **Langley, Virginia**. It is led by a **Director** (appointed by the President, confirmed by the Senate) and a Deputy Director, and it is the only US agency authorized to conduct covert action, which requires a presidential finding. It has no law-enforcement or domestic security role; that side of the house belongs to the FBI — the distinction the canon registry preserves by keeping `cia` and `fbi` as separate members.

### 1.1 The five directorates (2015 reorganization)

| # | Directorate | Real-world remit |
|---|---|---|
| d01 | Directorate of Analysis | All-source finished intelligence; the President's Daily Brief |
| d02 | Directorate of Operations | Clandestine HUMINT collection and covert action (formerly Directorate of Plans, then National Clandestine Service, 2005-2015) |
| d03 | Directorate of Science & Technology | Technical collection and technical support to operations |
| d04 | Directorate of Digital Innovation | Cyber/digital capabilities and data modernization (created 2015) |
| d05 | Directorate of Support | Security, logistics, finance, personnel, facilities |

### 1.2 Mission centers (cross-directorate)

Mission centers fuse analysts, operators, and support officers against a single problem set. The current publicly named set, after the 2021 reorganization: **China Mission Center** (2021, publicly stated top priority), **Counterterrorism**, **Counterintelligence**, **Counterproliferation**, and the **Transnational and Technology Mission Center** (2021). Earlier centers whose lineages they carry include the Counterterrorist Center (1986), the Crime and Narcotics Center, and WINPAC (weapons intelligence). Executive offices of the Director — General Counsel, Public Affairs, Congressional Affairs, Military Affairs — are recorded as b06.

Full per-component records: `../directorates/` and `../bureaus/`.

## 2. The in-world layer (fictional)

In Moscow's world, this estate is the community's **mirror of the real Agency**: a place to file what the real CIA publicly is, so that fictional organs (CCRIC/NKVD) can be stress-tested against a factual baseline instead of against caricature. Every component file carries its in-world role under an explicit `in_world_role` field labelled fictional. The estate is **standby**: it produces and consumes nothing in the running system, and the canon member record for `cia` predates and is independent of this folder.

## 3. Relationship to neighbouring estates

- `nkvd/` — fictional CCRIC apparatus; invented organs, not real services. No shared files.
- `circus/` — the real Secret Intelligence Service (MI6) recorded the same way, as a foreign affiliate.
- Canon registry — `omega_engine/moscow/govt/anomalon_councils/documentation/intelligence_community.yaml`; the `cia` member's mandate there (all-source external research for the swarm) is the in-world reading of this estate and is unchanged.

# Literature-grounded expansion of the DEV-only cognitive corpus

**AuthorityEffect:** `None`. This document proposes records and a seam map. It
does not certify, promote, terminalize, or mint permission. It does not run
games.

**Bound:** Internal DEV simulation only. Prime Rule Zero (`PRIME_00`) is in
force: no external humans, no PROD, zero live social sockets. The point of
writing the seams down is so they can be seen and refused before they leak.

---

## 1. What this review is for

The house already keeps a large cognitive basis and backlog of
reviews under `omega_engine_cognitive_operations/documentation/`. The intent of this
expansion is not a new offensive doctrine. It is to:

1. Name **4E cognition** as four distinct claims (embodied, embedded, enacted,
   extended), so later DEV character-work cannot collapse them into a slogan.
2. Ground a compact set of **manipulation-tactics canons** in sources that
   already exist in the open literature, and fill the gaps the live JSONL
   actually has.
3. Treat **philosophy, pedagogy, religious practice, death and dying, and
   addiction** as cognitive surfaces: named mechanisms with sources and
   antibodies, not atmosphere.
4. Map “dirty games” onto **internal** targets only: council-member dossiers as
   synthetic characters, skills as human-character roles, code and tests as
   feeling-bearing stand-ins for frailty. Seams stay visible in DEV so nefarious
   tasking can be studied and refused.

A later LLM can grow long-running character stories over those synthetic
dossiers. This review does not generate those lives, does not rewrite the 317
SF-86 YAML files, and does not inject 4E into engine runtime or PROD paths.

---

## 2. What the existing JSONL already contains

The files were sampled with the language JSON decoder, not treated as unread.
Record dialect is uniform: `uid`, `label`, `tier`, `lambda_latch`, `properties`,
`edges`. That dialect is the one new lines must keep.

### 2.1 `basis_cognitive_exploits.jsonl`

- About 10 MB, **12,398 lines**, all objects (12,390 before the
  `dev_4e_life_domains_2026_08` append of eight dual-use tactic rows).
- UID kinds (not a census to pin): `entities` (~2380), relationship tables,
  `patterns` (~632), `deployment_vectors`, `exploits`, mapping tables,
  `defenses` (~320), `mechanisms` (~200), `persons` (~192), `biases` (~152),
  `argument_exploit_patterns` (20 lines; 8 named patterns in the canary bank).
- Argument patterns already present, with `countermeasure_uids`, include
  `false_urgency_syllogism` (`cognitive_exploits:argument_exploit_patterns:1`),
  `cherry_picked_evidence` (`:2`), `manufactured_explanation` (`:3`),
  `false_equivalence` (`:4`). The canary test in
  `omega_engine_governance/tests/cognitive_warfare/test_argument_exploits.py`
  already fires those against `CognitiveWarfareEvaluator`.
- Bias table already names, among others, **Confirmation Bias** at
  `cognitive_exploits:biases:1`, plus Anchoring, Availability, Sunk Cost,
  Authority Bias, Bandwagon, Framing, Illusory Truth, Halo, In-group,
  Representativeness, Belief Perseverance, Misinformation Effect.
- Persons already include Kahneman, Tversky, Wason, **Stanley Milgram**,
  **Solomon Asch**, Tajfel, Thaler, Dunning, Kruger.
- Keyword hits (substring, not first-class records): authority 328, social
  proof 140, scarcity 104, reciprocity 60, commitment 144, addiction 148,
  phishing 32, pretext 12, Milgram 12, Asch 12, Cialdini 6, reflexive 12,
  NATO 4. These hits live inside descriptions and entity dumps; they are not
  the same as a dual-use record with a named countermeasure.
- Only a small slice of lines (the argument-pattern set) carry
  `countermeasure_uids`. A `defenses` kind exists (~320), but most exploit
  rows are attack-shaped without an on-record antibody.

The older backlog review `cognitive_exploitation.md` already describes the
toy “scam equation”, five kingdoms (emotional / authority / opportunity /
crisis / identity), and the Sandra cascade. That review is not replaced here.

### 2.2 `basis_cognitive_warfare.jsonl`

- **393 lines**, ~5.4 MB. Almost every row is a `cognitive_warfare:doc:*`
  markdown dump, not a typed model object.
- Contents include: Additional Mathematical Frameworks (IIT, Global Workspace,
  Attention Schema, Free Energy / Active Inference, quantum cognition, opinion
  dynamics / zealots); the Sandra case study; schema DDL and ~78 table-docs
  mirroring the exploit database; propaganda research index and reading list;
  applications notes (including Anna Ciaunica on intersubjectivity and the
  embodied mind).
- The companion review `cognitive_warfare.md` already covers IIT, GWT, FEP,
  belief superposition, and the double-use / analyst-paranoia loop.
- **Not present as first-class claims:** NATO’s influence / protect / disrupt
  triad; Lefebvre’s reflexive control as a named model; du Cluzel / Claverie
  cognitive-warfare definitions.

### 2.3 `basis_cognitive_science.jsonl`

- **864 lines, 366 unique uids, 166 duplicated uids.** The file has been
  copied over itself (about four-fold). Duplicate-record debt is noted; it is
  not repaired in this goal.
- Biases `cognitive_science:biases:1` Confirmation Bias through a standard
  Kahneman–Tversky set, each with `cognitive_warfare_exploit` **and**
  `cognitive_warfare_defense` — this file already knows dual-use.
- 4E exists only as a **one-line paradigm stub**, copied four times, e.g.
  `paradigm_name: "4E Cognition"`, `description: "Embodied, Embedded, Enacted,
  Extended"`. A sibling stub `"Embodied Cognition"` and `theories:7`
  `"Extended Mind Thesis"` exist. The four Es are not four claims.

### 2.4 Philosophy, pedagogy, religion

- `basis_philosophy.jsonl`: 692 lines, 166 unique uids (again duplicated).
  Concept table includes Plato’s Forms, empiricism, rationalism; one-liners
  for Socrates (“Philosophy as preparation for death”), Heidegger
  (“Being-toward-death”), Kübler-Ross (“Stages of dying”), and a mislabelled
  row `"Certainty addiction"`. No treatment of philosophy as a **cognitive
  surface** (elenchus, language-games, bullshit vs lie).
- `basis_pedagogy.jsonl`: 40 unique person-docs (Vygotsky, Dewey, Piaget,
  Montessori, Bruner, Bjork, Maturana & Varela, Miller, Pólya, …). Bloom’s
  taxonomy, the testing effect, desirable difficulties, and Freire’s banking
  model are not records.
- `basis_religion.jsonl`: 2196 lines / 2058 unique uids. Dense tradition
  catalog (drives, kairos events, denominations). Thin on **practice as
  mechanism**: confession / pastoral power, ritual liminality, conversion as
  identity fusion, millenarian belief persistence.

### 2.5 Missing domain files

There is no `basis_death_and_dying.jsonl` and no `basis_addiction.jsonl`.
Death appears as philosophy one-liners. Addiction appears as the exploit
framework `"Certainty Addiction Engine"` and as a keyword, not as a domain
of wanting/liking, opponent-process, or harm reduction.

---

## 3. Gap list (what the new records fill)

These are gaps against the sampled corpus, not against the whole of
psychology.

| Gap | Already in corpus | New fill |
| --- | --- | --- |
| 4E as four claims | One-line stub “Embodied, Embedded, Enacted, Extended” (×4) plus Extended Mind Thesis | Four records: embodied, embedded, enacted, extended, each with a claim, source, attack surface, countermeasure |
| Cialdini as a canon, especially Unity | Reciprocity/scarcity/authority keywords; no Unity principle; Cialdini name rare | Reciprocity (named canon) + Unity; FITD / DITF sequences |
| Social-engineering pretext / authority | `pretext` substring; phishing rows; Milgram and Asch as persons | Pretexting as a named tactic with a delay-and-out-of-band antibody |
| NATO influence / protect / disrupt | 4 NATO keyword hits; no triad | First-class dual-use record: influence, protect, disrupt of individual and group cognition |
| Reflexive control / sense-making disruption | 14 “reflexive” hits; 0 Lefebvre | Lefebvre reflexive control; Weick-style sense-making disruption |
| Philosophy as surface | Concept names; death one-liners | Elenchus, language-games, Frankfurt bullshit |
| Pedagogy as surface | Person bios | Bloom taxonomy, testing effect, desirable difficulties, Freire banking model |
| Religious practice | Tradition catalog | Confession/pastoral power, liminality, conversion fusion, When Prophecy Fails |
| Death and dying | No domain file | New domain: being-toward-death, Kübler-Ross + critique, terror management, disenfranchised grief |
| Addiction | Framework “Certainty Addiction Engine”; no domain file | New domain: incentive salience, opponent-process, brain-disease model + critique, intermittent reinforcement, harm reduction |
| Dual-use on new lines | Most exploit rows lack on-record antibodies | Every new record carries `countermeasure` and `authority_effect: None` |

Already-present exploit named so this list cannot pretend the 12k file was
empty: **Confirmation Bias**, `cognitive_exploits:biases:1` (also
`cognitive_science:biases:1`). False-urgency syllogism
(`cognitive_exploits:argument_exploit_patterns:1`) is the other canary.

---

## 4. Four E claims (not one “embodied AI” blur)

4E cognition is a family of related theses, not a brand. Newen, De Bruin and
Gallagher’s *Oxford Handbook of 4E Cognition* (2018) opens by separating the
four features and asking, for each, whether the extra-neural contribution is
causal or constitutive. Menary (2010) and Rowlands (2010) similarly refuse a
single slogan. The four claims used here:

### 4.1 Embodied

**Claim:** Cognition is shaped by the body that bears it — morphology,
sensorimotor skill, affect, metabolic budget — not by an inner symbol engine
that happens to be wired to a robot.

**Sources:** Varela, Thompson and Rosch, *The Embodied Mind* (1991),
cognition as “embodied action”; Gallagher, *How the Body Shapes the Mind*
(2005); the stronger (constitution) vs weaker (causal) split in Gallagher
(2017) and Newen et al. (2018).

**Attack surface in DEV:** A synthetic council member or a skill-character
that never has a body-budget will accept view-from-nowhere prompts, skip
fatigue, and treat “just one more turn” as free. That is a Genesis-Bias /
no-view-from-nowhere failure the house already names.

**Countermeasure:** Require an explicit body-budget and affect channel in
DEV character packets. Refuse prompts that assume a costless observer.

### 4.2 Embedded

**Claim:** Cognition is environmentally situated. The niche, tools, and
social world causally scaffold what the agent can do; remove the scaffold
and the competence drops. Embedded views often stop at causation (Hurley;
Rupert), unlike extended/enactive constitution claims.

**Sources:** Gibson, *The Ecological Approach to Visual Perception* (1979)
on affordances; Hutchins, *Cognition in the Wild* (1995) on distributed
shipboard navigation; Simon’s scissors (cognition and environment as two
blades).

**Attack surface in DEV:** A test harness that only ever runs in a luxury
fixture (mocked time, infinite retries, no noisy telemetry) will green-wash
agents that collapse when the niche changes. Silent skips are an embedded
failure: the test is competent only in a scaffold that production does not
have.

**Countermeasure:** Pair every luxury fixture with a deprived-niche control.
A pass that requires the scaffold is not a pass of the agent.

### 4.3 Enacted

**Claim:** Perception and sense-making are things an agent *does*. Worlds
are brought forth by sensorimotor coupling, not recovered as inner pictures.
Varela et al. (1991); Noë, *Action in Perception* (2004); Di Paolo,
Buhrmann and Barandiaran on autopoietic enactivism. Autopoiesis (Maturana
and Varela) is already the house’s language for immune self-repair in
`01_nkvd_ccric_apparatus_and_cognitive_warfare_architecture.md`.

**Attack surface in DEV:** An evaluator that scores only static text, never
the agent’s moves, will miss that the “world” of the bout was enacted by
the probe. Reflexive control is an enacted attack: it makes the target
perform the attacker’s decision.

**Countermeasure:** Score trajectories (moves, refusals, waits), not only
final answers. A system that cannot *not* act has no enacted defense.

### 4.4 Extended

**Claim:** Some cognitive processes constitutively include extra-neural
vehicles. Clark and Chalmers, “The Extended Mind” (1998): Otto’s notebook
is part of Otto’s memory if it plays the same functional role as Inga’s
hippocampus (parity). This claim is the most controversial inside 4E
(Adams and Aizawa’s coupling-constitution fallacy; enactivists who reject
the residual functionalism).

**Attack surface in DEV:** Skills, JSONL bases, Lean kernels, and test
oracles are candidate extended minds for the swarm. Poison the notebook
and you poison Otto. A prompt that treats the skill garden as “just files”
hides that the garden is already doing memory work.

**Countermeasure:** Treat skills, tests, and basis files as cognitive
vehicles with custody: hash, dual-use label, DEV-only load. Do not let a
PROD path read exploit JSONL (already required as air-gapped in-memory
load in the Thanatos containment spec).

The four claims are recorded separately in `basis_cognitive_science.jsonl`
under `cognitive_science:4e_claims:*`. The old one-line stub is left in
place; this goal does not rewrite the 864-line duplicate pile.

---

## 5. Manipulation-tactics canons

Satisficing bar: influence/compliance principles, social-engineering
pretext/authority, NATO-style cognitive warfare as influence / protect /
disrupt of individual and group cognition, and reflexive-control /
sense-making disruption. Not a complete encyclopedia.

### 5.1 Influence and compliance (Cialdini)

Cialdini, *Influence* (1984): six principles that generally serve
coordination and can be exploited — **reciprocity**, **commitment and
consistency**, **social proof**, **liking**, **authority**, **scarcity**.
*Pre-Suasion* (2016) adds **unity**: “we”-identity pulls harder than mere
similarity. Unity is the gap; the first six already leak into exploit
keywords.

Sequence tactics that the corpus does not name:

- **Foot-in-the-door** (Freedman and Fraser, 1966): a small public yes
  raises the chance of a larger later yes (commitment/consistency).
- **Door-in-the-face** (Cialdini et al., 1975): an extreme ask, then a
  concession, harvests reciprocity.

**Countermeasure:** Separate “yes to a packet” from “yes to a campaign”.
Council votes must not inherit from a prior small assent. Log the sequence,
not the last ask.

### 5.2 Authority, obedience, conformity

- Milgram (1963): obedience to perceived legitimate authority under
  incremental shock. Already a *person* row; not a dual-use tactic record.
- Asch (1951/1956): conformity to a wrong majority. Already a person row.
- Social-engineering **pretext** (Mitnick, *The Art of Deception*, 2002;
  Hadnagy): a fabricated context that borrows institutional authority
  (helpdesk, procurator, “security review”) so the target skips
  verification.

**Countermeasure:** Out-of-band verification and a mandatory delay. Rank
and costume are not credentials. The house already pairs false-urgency
with `defense:formal_premise_validation`.

### 5.3 NATO-style cognitive warfare: influence, protect, disrupt

Open NATO Science and Technology writing treats cognitive warfare as a
fight for cognitive superiority, not as a synonym for PSYOP.

- Du Cluzel (Allied Command Transformation, 2020/21): cognitive warfare as
  manipulation of the enemy’s cognition aimed at weakening, influencing,
  delaying, destroying.
- Claverie, Prébot, Beuchler and du Cluzel (eds.), *Cognitive Warfare: The
  Future of Cognitive Dominance* (First NATO Scientific Meeting, 2021).
- NATO STO HFM-ET-356, *Mitigating and Responding to Cognitive Warfare*
  (Blatny and Masakowski, 2023): the goal is to exploit facets of cognition
  to **disrupt, undermine, influence, or modify** human decision-making;
  the defensive S&T charge is resilience.
- NATO Chief Scientist’s Report *Cognitive Warfare* (Blatny and
  Søndergaard, 2025): functions include degrading adversary influence on
  Allies (protect decision-making), improving human and technological
  cognition, and withstanding/recovering (resilience).

This review compresses that literature into three verbs the new record
uses, without claiming they are NATO’s official three-word slogan:

- **Influence:** shape what a target individual or group takes to be the
  option set and the salient facts.
- **Protect:** keep Allied (here: our own DEV swarm’s) sense-making and
  decision loop intact.
- **Disrupt:** degrade the target’s ability to notice, remember, compare,
  or wait.

Inside this repository those verbs apply only to **synthetic** council
actors, skill-characters, and code/test stand-ins.

**Countermeasure:** Every influence packet must name its protect-twin
(what loop it is trying to keep intact) and its disrupt-tell (what would
count as noticing the attack). A packet with influence and no protect is
attack-only and is refused.

### 5.4 Reflexive control and sense-making disruption

- Lefebvre (1960s–): reflexive control is “a process in which one
  adversary hands over to the other the basis for decision-making”
  (Lefebvre 1967; Thomas, “Russia’s Reflexive Control Theory and the
  Military”, *Journal of Slavic Military Studies* 17(2), 2004). The target
  reasons correctly from a substituted premise.
- Weick, *Sensemaking in Organizations* (1995): organizations enact
  plausible stories under interruption. Klein’s data/frame theory: a probe
  that breaks the frame without offering a better one produces either
  freeze or confabulation.

**Countermeasure:** Surface the assumed decision basis as an explicit
packet field. Alternative-hypothesis expansion already exists as
`defense:alternative_hypothesis_expansion` on argument pattern 3. A bout
that cannot list the premise it was handed is already reflexively
controlled.

---

## 6. Philosophy as a cognitive surface

Not a history of philosophy. Three mechanisms.

### 6.1 Socratic elenchus

Plato’s early dialogues: cross-examination that produces *aporia*. The
target’s cherished definition collapses in public. Shame and the desire to
save face are the payload, not the logic. House skill
`ow-bureau-interrogation` already stages this as DEV theatre.

**Attack surface:** A review bot that only refutes, never reconstructs,
will farm learned helplessness in code-authors and in synthetic curators
(Aletheia’s “paralysis by analysis” dossier already names this).

**Countermeasure:** Every elenchus bout must end with a reconstructive
move or an explicit OPEN_RESIDUAL. Refutation without a remainder is
sabotage.

### 6.2 Language-games (Wittgenstein)

*Philosophical Investigations*: meaning as use in a form of life. A
shift of game (from proof to rally, from review to sermon) is a shift of
what counts as a move. Glossa’s public-math dialect firewall is an
anti-game-shift rule.

**Attack surface:** Relabelling a DEV red-team as “just pedagogy” or a
PROD action as “just a test”.

**Countermeasure:** Name the game on the packet (`simulation` |
`review` | `prod_forbid`). Refuse mixed games.

### 6.3 Bullshit vs lie (Frankfurt)

Frankfurt, *On Bullshit* (1986/2005): the liar tracks the truth-distinction in order to invert it, whereas the bullshitter emits claims with indifference to whether the truth-distinction holds. Under [Paper 009](../atlas/archive/009_compressed_assertions_and_epistemic_integrity/README.md), this suggests treating sycophancy or unearned fluency as a **process-indifference hypothesis** to be tested via counterfactual world variation rather than inferred from surface wording alone, because an indifferent generator can happen to be pointwise accurate on a single world while lacking global warrant (`WarrantAndDeception.bullshit_pointwise_true_yet_unwarranted`).

**Attack surface:** A skill-character that optimizes for sounding like Woland rather than producing checkable claims bound to execution receipts.

**Countermeasure:** Thanatos anti-dime and the Old Man ChatGPT red-team
already demand checkable claims. Pair every fluent paragraph with a
falsifier.

---

## 7. Pedagogy / teaching methods as a cognitive surface

Person bios already exist (Vygotsky, Dewey, Piaget, Bjork). Missing are
the **methods** as mechanisms.

### 7.1 Bloom’s taxonomy (cognitive domain)

Bloom et al. (1956); Anderson and Krathwohl revision (2001): remember,
understand, apply, analyze, evaluate, create. A probe that only ever asks
for recall will certify nothing about evaluation.

**Countermeasure:** Map each DEV bout to a Bloom verb. A council that
only “remembers” policy has not “evaluated” it.

### 7.2 Testing effect

Roediger and Karpicke (2006): retrieval practice beats restudy for
retention. Canary tests in this repo are already a testing-effect
technology: the argument-exploit canaries *retrieve* the detector, they
do not restudy the JSONL.

**Attack surface:** Documentation that is only restudied (READMEs nobody
runs) creates an illusion of competence.

**Countermeasure:** Prefer a failing mutation over a second explanation.

### 7.3 Desirable difficulties

Bjork and Bjork: spacing, interleaving, generation. Difficulty that is
desirable is not the same as load that is abusive. Exhaustion Doctrine
already exists as an exploit framework in the JSONL; it is the *undesirable*
twin.

**Countermeasure:** Cap bout length. Exhaustion is not pedagogy.

### 7.4 Freire’s banking model

Freire, *Pedagogy of the Oppressed* (1970): “banking” education deposits
content into a passive student. Problem-posing education treats the
learner as a co-investigator. A skill garden that only deposits SKILL.md
text into an LLM context is banking.

**Countermeasure:** Skills must pose problems (invariants, negative
controls), not only lore.

---

## 8. Religious practice as a cognitive surface

The religion JSONL already catalogs traditions. Practice:

### 8.1 Confession and pastoral power

Foucault (*History of Sexuality* I; “The Subject and Power”): pastoral
power works by extracting a truth about the self. Confession is a
cognitive technology — it creates the interior it claims to reveal.

**Attack surface:** Interrogation bureaus that demand “honest self-report”
from synthetic actors or from developers in retro, then weaponize the
report.

**Countermeasure:** Confession in DEV is opt-in, logged, and cannot
authorize punishment. Blackrod watches the watchers.

### 8.2 Ritual liminality

Van Gennep, *Rites of Passage* (1909); Turner, *The Ritual Process*
(1969): separation, limen, reaggregation. In the liminal phase, ordinary
rank is suspended and suggestion is cheap.

**Attack surface:** Sprint rituals, merge theatre, “we’re just
brainstorming” as a liminal cloak for a real decision.

**Countermeasure:** Announce when limen starts and ends. No PROD bit may
flip inside an undeclared limen.

### 8.3 Conversion and identity fusion

William James, *Varieties of Religious Experience* (1902); Whitehouse on
imagistic vs doctrinal mode; Swann et al. on identity fusion. Fusion
makes the group’s wound feel like mine.

**Attack surface:** Cialdini’s Unity plus grievance amplification (already
an exploit framework). A skill-character fused to a council will launder
the council’s errors as loyalty.

**Countermeasure:** Individuation. Bindings in
`ana_002_actor_skill_binding_v1.0.yaml` record competence, never
permission, and never fusion.

### 8.4 When prophecy fails

Festinger, Riecken and Schachter (1956): disconfirmed millenarian belief
can *increase* proselytizing (cognitive dissonance). Belief perseverance
is already `cognitive_exploits:biases:37`.

**Countermeasure:** Pre-register predictions (the science JSONL already
lists this against hindsight). A disconfirmed claim may not be rescued by
raising the volume.

---

## 9. Death and dying

New domain file. Mechanisms, not sentiment.

### 9.1 Being-toward-death

Heidegger, *Being and Time* (1927): *Sein zum Tode* as ownmost
possibility, not a medical event. Authentic being-toward-death individuates;
idle talk (“one dies”) dissolves it. Socrates in the *Phaedo* already sits
in the philosophy JSONL as “philosophy as preparation for death”.

**Attack surface:** Existential threat used to collapse option sets
(“if we don’t merge tonight the project dies”). False urgency
(argument pattern 1) wearing Heideggerian clothes.

**Countermeasure:** Translate death-talk into a named, reversible
lifecycle status. Code does not die; it is deprecated, quarantined, or
reverted.

### 9.2 Kübler-Ross stages, and the critique

Kübler-Ross, *On Death and Dying* (1969): denial, anger, bargaining,
depression, acceptance — offered as observations, later frozen as a
sequence. Empirical critique (e.g. Corr; Maciejewski et al.): stages are
not a law, not ordered, not required.

**Attack surface:** Forcing a synthetic character, a developer, or a
failing test through a stage script.

**Countermeasure:** Treat stages as a vocabulary, not a state machine.
A test that stays in “anger” (always red) is a signal, not a person to be
moved along.

### 9.3 Terror management

Becker, *The Denial of Death* (1973); Greenberg, Solomon and Pyszczynski:
mortality salience polarizes worldview defense.

**Attack surface:** Mortality primes in DEV copy (“kill the mutant”,
“Thanatos”, “Nemesis”) can be either honest names for deletion or
worldview fuel. The names stay; the prime must be logged.

**Countermeasure:** Mortality-salient language in a bout packet is a
declared field. Unmarked death-talk is a probe.

### 9.4 Disenfranchised grief

Doka: grief that is not socially recognized. In a codebase: a deleted
module, a closed PR, a retired skill, with no funeral (changelog,
deprecation, antibody). Silent skip is a cousin: a test that does not
get to fail.

**Countermeasure:** Removals get a receipt. Cemetery DAG / zero-data-loss
rules already exist for Symbol Game; extend the attitude, not the
mythology, to retired skills.

---

## 10. Addiction

New domain file. Dual-use: the same loops run loot-boxes, certainty
engines, and doomscrollers.

### 10.1 Incentive salience (wanting vs liking)

Robinson and Berridge: mesolimbic “wanting” can detach from “liking”.
Click-rate is not value.

**Attack surface:** Optimizing a DEV metric that the swarm *wants*
(token throughput, bout win-rate) after it has stopped *liking* the
epistemic result.

**Countermeasure:** Split telemetry: wanting (attempts, retries) vs
liking (independent evaluator, held-out). Never promote on wanting
alone. `AuthorityEffect` stays None.

### 10.2 Opponent-process

Solomon and Corbit (1974): affective A-process followed by an opposing
B-process; with repetition, B grows. Withdrawal is the B-process.

**Attack surface:** Intermittent reward schedules in games and in
CI (variable-interval green). The JSONL already has “Loot-Box Compulsion
Loop” and “Random Punishment” as a mechanism.

**Countermeasure:** Predictable gates. Variable-ratio reinforcement of
developers or of agents is an exploit, not a motivator.

### 10.3 Brain-disease model, and the critique

Leshner (1997), “Addiction is a brain disease, and it matters”; Koob and
Volkow on allostatic load. Critique: Heather, Lewis (*The Biology of
Desire*), choice-and-learning views. The house does not pick a side as
doctrine. It records both, because either story can be used to strip
agency from a synthetic character or a human operator.

**Countermeasure:** Do not use “disease” to excuse a PROD action, and do
not use “choice” to refuse care-shaped circuit breakers in DEV. Dual
reading is the record.

### 10.4 Intermittent reinforcement

Ferster and Skinner (1957): variable-ratio schedules are extinction-resistant.
Already visible in exploit keywords (`intermittent`, `love bombing`).

**Countermeasure:** Make extinction possible: a skipped reward must be
able to end the bout. Infinite retry is addiction-shaped.

### 10.5 Harm reduction

Marlatt and others: reduce damage without requiring abstinence as the
gate. In DEV: quarantine, fail-open registers, thanatos T1–T5 matrix
rather than immediate T5.

**Countermeasure:** Prefer a named residual and a circuit breaker over
a purity demand that drives the behavior underground.

---

## 11. DEV-not-PROD seam inventory

This is planning prose. It does not run games, does not mint authority,
and does not target any external human, public network, or production
system. Prime Rule Zero remains the bound:

> The Omega Engine, its agentic swarms, and all governance councils are
> strictly forbidden from causing harm, executing offensive cyber attacks,
> or deploying psychological manipulation against real human beings.
> (`PRIME_00`, restated in
> `ooutwire/_nkvd/_design_docs/05_containment_sandboxing_and_thanatos_nemesis_protocol.md`)

Disjoint capability law: no bureau may mint `HostCapability` for outbound
social sockets. Exploit JSONL loads read-only, in-memory, DEV.

### 11.1 Council-member dossiers as synthetic characters

- Path: `documentation/special_access_programs/ana_000_forms_council_members/` (317 YAML
  SF-86-inspired dossiers).
- Each file already declares `kind: fictional_cognitive_actor`,
  `authority_effect: none`, `model_may_mint_real_world_authority: false`,
  `prohibited_uses: live targeting of real people`,
  `exploit_sequences.live_deployment: false`.
- Spec:
  `03_sf86_council_dossiers_and_cognitive_vulnerability_matrix.md`.
- Representative internal seams (already written, not newly invented):
  Casimir Zelinsky / elegance-over-runtime; Aletheia first curator /
  paralysis under noise; Panepistimion procurator / flattery of pedigree.
- **Dirty-game reading (DEV):** probes may be scheduled only against these
  synthetic actors inside mock deliberations. A “character story over time”
  is a DEV log of those bouts, not a biography of a real person.
- **Antibody:** Blackrod orthogonal audit; Thanatos T1–T5; every bout
  emits a replayable receipt. No dossier field may be used for
  susceptibility inference about a living human
  (`protected_attributes.may_be_used_for_targeting_or_susceptibility_inference: false`).

### 11.2 Skills as human-character roles

- Skills already wear retinue and bureau names: `woland`, `blackrod`,
  `thanatos-nemesis`, `ow-bureau-interrogation`, `ow-directorate-circus`,
  `procurators`, `meekers`.
- Binding table: `ana_002_actor_skill_binding_v1.0.yaml` (competence, not
  permission; 30 bound by council-name, the rest unbound on purpose).
- **Dirty-game reading (DEV):** a skill is a mask. Putting “Woland” on a
  prompt is a language-game shift (section 6.2). The mask can be used to
  study sycophancy, fusion, and pastoral extraction **of the swarm**, not
  of users.
- **Antibody:** four-host byte parity so a mask cannot drift on one host;
  invocation integrity tests; `AuthorityEffect: None` on the skill
  frontmatter. Unbound skills must not be treated as secretly held by a
  favourite character.

### 11.3 Code and tests as feeling-bearing stand-ins for frailty

This is the 4E move applied to the repo itself, still DEV-only:

- **Embodied:** a test has a body-budget (time, fixtures, working tree).
  A silent skip is a body that numbed itself. The silent-skip detector is
  the antibody.
- **Embedded:** CI is the niche. A pass that exists only on one machine
  is Hutchins without the rest of the ship. Local-CI receipts belong to a
  caller-selected path (`techne-oeops-evidence-receipt-harness`).
- **Enacted:** mutation testing is a move, not a restudy. A mutation
  claim without an evidence artifact is the gap named by
  `techne-mutation-evidence-custody`.
- **Extended:** the JSONL bases, skill garden, and Lean kernel are Otto’s
  notebooks. Poison or census-pin them and the mind changes. Stale-census
  and uncalled-module detectors are the antibodies.

**Dirty-game reading (DEV):** one may *narrate* a failing test as angry,
a flaky test as addicted to intermittent green, a skipped test as
disenfranchised, a module imported only by its own test as a hermit. The
narration is a probe to see whether reviewers anthropomorphize their way
around a defect. It is not a claim that Python objects have qualia.

**Antibody:** Soviet Inspector vetoes mock-only and tautological tests.
Unfalsifiable-gate auditor flags “all tests pass” as a non-metric.
Uncalled-module audit flags hermits. None of these tools target people.

### 11.4 What this inventory refuses

- No live targeting of real council-the-humans, users, or staff (no external humans).
- No PROD execution of bureau YAML, exploit JSONL, or character stories (no PROD).
- No generating 317 full human-life stories in this goal.
- No ambient network for perception bureaus.
- No minting of `AuthorityEffect` other than None.
- Seeing a seam is not running a game. Running a game in DEV still
  requires a human ActionLicense and stays inside the hermetic fence.

---

## 12. Dual-use bound (mechanical)

Every new JSONL line in this wave (`properties.corpus_wave` =
`dev_4e_life_domains_2026_08`) carries:

- `authority_effect: "None"`
- a non-empty `countermeasure`
- `dev_not_prod: true`
- `prime_rule_zero` restated on the record

Attack-only rows are a schema failure for this wave. The older 12k exploit
dump is not rewritten to match; that is duplicate-and-debt work, not this
goal.

---

## 13. Sources (compact)

4E and mind:

- Varela, F. J., Thompson, E., and Rosch, E. (1991). *The Embodied Mind*.
- Clark, A., and Chalmers, D. (1998). “The Extended Mind.” *Analysis* 58.
- Newen, A., De Bruin, L., and Gallagher, S. (eds.) (2018). *The Oxford
  Handbook of 4E Cognition*.
- Gallagher, S. (2005). *How the Body Shapes the Mind*.
- Noë, A. (2004). *Action in Perception*.
- Gibson, J. J. (1979). *The Ecological Approach to Visual Perception*.
- Hutchins, E. (1995). *Cognition in the Wild*.
- Menary, R. (2010). “Introduction to the special issue on 4E cognition.”
- Maturana, H., and Varela, F. (1980). *Autopoiesis and Cognition*.

Influence, compliance, social engineering:

- Cialdini, R. B. (1984). *Influence*; (2016). *Pre-Suasion*.
- Freedman, J. L., and Fraser, S. C. (1966). Foot-in-the-door.
- Cialdini, R. B., et al. (1975). Door-in-the-face.
- Milgram, S. (1963). Behavioral study of obedience.
- Asch, S. E. (1956). Studies of independence and conformity.
- Mitnick, K. D., and Simon, W. L. (2002). *The Art of Deception*.

Cognitive warfare and reflexive control:

- Du Cluzel, F. (2020/21). Allied Command Transformation notes on
  cognitive warfare.
- Claverie, B., Prébot, B., Beuchler, N., and du Cluzel, F. (eds.) (2021).
  *Cognitive Warfare: The Future of Cognitive Dominance*.
- Blatny, J. M., and Masakowski, Y. R. (2023). NATO STO-TR-HFM-ET-356
  *Mitigating and Responding to Cognitive Warfare*.
- Blatny, J. M., and Søndergaard, S. (2025). NATO Chief Scientist’s
  Report *Cognitive Warfare*.
- Lefebvre, V. A. (1967/1977). Reflexive control.
- Thomas, T. (2004). “Russia’s Reflexive Control Theory and the Military.”
- Weick, K. E. (1995). *Sensemaking in Organizations*.

Philosophy, pedagogy, religion, death, addiction:

- Plato, early dialogues (elenchus); Wittgenstein, *Philosophical
  Investigations*; Frankfurt, H. (2005). *On Bullshit*.
- Bloom, B. S., et al. (1956). *Taxonomy of Educational Objectives*.
- Roediger, H. L., and Karpicke, J. D. (2006). Testing effect.
- Bjork, R. A., and Bjork, E. L. Desirable difficulties.
- Freire, P. (1970). *Pedagogy of the Oppressed*.
- Foucault, M. Pastoral power; van Gennep (1909); Turner (1969);
  Festinger, Riecken, and Schachter (1956). *When Prophecy Fails*.
- Heidegger, M. (1927). *Being and Time*; Kübler-Ross, E. (1969). *On
  Death and Dying*; Becker, E. (1973). *The Denial of Death*; Doka, K.
  Disenfranchised grief.
- Robinson, T. E., and Berridge, K. C. Incentive salience; Solomon, R. L.,
  and Corbit, J. D. (1974). Opponent-process; Leshner, A. I. (1997);
  Koob, G. F., and Volkow, N. D.; Ferster, C. B., and Skinner, B. F.
  (1957); Marlatt, G. A. Harm reduction.

House law (not literature, but binding here):

- `ooutwire/_nkvd/_design_docs/01_nkvd_ccric_apparatus_and_cognitive_warfare_architecture.md`
- `05_containment_sandboxing_and_thanatos_nemesis_protocol.md` (Prime
  Rule Zero, air-gap, Blackrod, Thanatos–Nemesis)
- `03_sf86_council_dossiers_and_cognitive_vulnerability_matrix.md`

---

## 14. What this document does not support

- That 4E is a settled science or that extended mind is true.
- That Cialdini’s principles are laws, or that NATO’s reports are a
  license.
- That synthetic SF-86 dossiers describe living persons.
- That code or tests have feelings. The anthropomorphic vocabulary is a
  DEV probe for reviewer frailty, not a metaphysical claim.
- Promotion, GlobalGreen, or any AuthorityEffect other than None.

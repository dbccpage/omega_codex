//! # L034_6 — Russian Literature as Categorical Morphisms
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Literary Topos Theory
//! substrate: Rust
//!
//! # Problem 21: Literary Narrative Functor
//! Model the narrative arc of Russian novels as morphisms in a category
//! of plot states. Each great work defines a functor from its opening
//! conditions to its dénouement. We encode the canonical arcs of Pushkin,
//! Dostoevsky, Tolstoy, Chekhov, and Bulgakov.
//!
//! # Problem 22: Intertextual Sheaf — the "Russian Canon Nerve"
//! Build a simplicial complex whose vertices are the great works,
//! edges are shared motifs (двойник, лишний человек, маленький человек),
//! and verify the Čech cohomology: H⁰ counts connected literary traditions,
//! H¹ detects irreducible thematic cycles.
//!
//! # Problem 23: Pushkin's Onegin Stanza as a Formal Grammar
//! The Onegin stanza (14 lines, rhyme scheme AbAb CCdd EfEf gg) is a
//! context-free language. Build a recognizer for its meter and rhyme.
//!
//! # Problem 24: Dostoevsky's Polyphony as a Product Category
//! Bakhtin's polyphonic novel: each character voice is an independent
//! object in a product category, and the novel is their limit (meeting).
//!
//! Tower bridges:
//!   down → L034 (syntax trees: narrative structure)
//!   down → L034_5 (Russian morphology: character name declension)
//!   down → L034_7 (prosody: verse meter analysis)
//!   up   → L035 (epistemic topoi: unreliable narration)
//!   up   → L072 (∞-groupoids: intertextual homotopy)

use std::collections::{BTreeMap, BTreeSet};

// ═══════════════════════════════════════════════════════════════════
// Core Types: Literary Category
// ═══════════════════════════════════════════════════════════════════

/// A narrative state in a Russian literary work.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NarrativeState {
    /// Экспозиция — introduction of world and characters
    Exposition,
    /// Завязка — the inciting incident
    Complication,
    /// Развитие действия — rising action
    RisingAction,
    /// Кульминация — the crisis / climax
    Climax,
    /// Развязка — resolution or dénouement
    Denouement,
    /// Эпилог — coda or epilogue
    Epilogue,
}

/// A literary motif shared across works.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LiteraryMotif {
    /// Лишний человек — the superfluous man (Onegin, Pechorin, Oblomov)
    SuperfluousMan,
    /// Маленький человек — the little man (Akaky Akakievich, Devushkin)
    LittleMan,
    /// Двойник — the double / doppelgänger (Golyadkin, Ivan/Devil)
    Double,
    /// Искупление через страдание — redemption through suffering (Raskolnikov, Myshkin)
    RedemptionThroughSuffering,
    /// Дуэль — the duel (Onegin–Lensky, Pechorin–Grushnitsky)
    Duel,
    /// Лишняя женщина — the constrained woman (Tatyana, Anna, Natasha)
    ConstrainedWoman,
    /// Юродивый — the holy fool (Myshkin, Yeshua)
    HolyFool,
    /// Петербургский миф — the Petersburg myth (Медный всадник, Нос, Преступление)
    PetersburgMyth,
    /// Чеховское ружьё — Chekhov's gun (economy of narrative means)
    ChekhovsGun,
    /// Булгаковская сатира — Bulgakovian satirical otherworld
    SatiricalOtherworld,
}

/// A canonical Russian literary work.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LiteraryWork {
    /// Title in Russian
    pub title_ru: &'static str,
    /// Title in English
    pub title_en: &'static str,
    /// Author surname in Russian
    pub author_ru: &'static str,
    /// Year of publication
    pub year: u16,
    /// Motifs present in this work
    pub motifs: Vec<LiteraryMotif>,
    /// Narrative arc: sequence of states
    pub arc: Vec<NarrativeState>,
}

/// An author in the Russian literary tradition.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RussianAuthor {
    /// Full name in Russian
    pub name_ru: &'static str,
    /// Full name in English
    pub name_en: &'static str,
    /// Birth year
    pub born: u16,
    /// Death year
    pub died: u16,
    /// Primary literary movement
    pub movement: &'static str,
}

// ═══════════════════════════════════════════════════════════════════
// Problem 21: Narrative Arc Functor
// ═══════════════════════════════════════════════════════════════════

/// A morphism in the narrative category: a transition between states.
#[derive(Debug, Clone)]
pub struct NarrativeMorphism {
    pub source: NarrativeState,
    pub target: NarrativeState,
    /// Description of the transition in Russian
    pub description_ru: String,
    /// The causal mechanism
    pub mechanism: String,
}

/// A narrative functor: maps one work's structure onto another.
/// Isomorphic arcs share the same functor image; distinct arcs
/// reveal structural divergence.
#[derive(Debug, Clone)]
pub struct NarrativeFunctor {
    pub source_work: &'static str,
    pub target_work: &'static str,
    /// Mapping of states from source to target
    pub state_map: BTreeMap<NarrativeState, NarrativeState>,
    /// Whether the functor is faithful (injective on morphisms)
    pub is_faithful: bool,
    /// Structural similarity score [0, 1]
    pub similarity: f64,
}

/// Build the canonical Russian literary works.
pub fn canonical_works() -> Vec<LiteraryWork> {
    vec![
        LiteraryWork {
            title_ru: "Евгений Онегин",
            title_en: "Eugene Onegin",
            author_ru: "Пушкин",
            year: 1833,
            motifs: vec![
                LiteraryMotif::SuperfluousMan,
                LiteraryMotif::Duel,
                LiteraryMotif::ConstrainedWoman,
            ],
            arc: vec![
                NarrativeState::Exposition,
                NarrativeState::Complication,
                NarrativeState::RisingAction,
                NarrativeState::Climax,
                NarrativeState::Denouement,
            ],
        },
        LiteraryWork {
            title_ru: "Преступление и наказание",
            title_en: "Crime and Punishment",
            author_ru: "Достоевский",
            year: 1866,
            motifs: vec![
                LiteraryMotif::RedemptionThroughSuffering,
                LiteraryMotif::Double,
                LiteraryMotif::PetersburgMyth,
                LiteraryMotif::LittleMan,
            ],
            arc: vec![
                NarrativeState::Exposition,
                NarrativeState::Climax, // crime at the start!
                NarrativeState::RisingAction,
                NarrativeState::Climax,
                NarrativeState::Denouement,
                NarrativeState::Epilogue,
            ],
        },
        LiteraryWork {
            title_ru: "Война и мир",
            title_en: "War and Peace",
            author_ru: "Толстой",
            year: 1869,
            motifs: vec![
                LiteraryMotif::ConstrainedWoman,
                LiteraryMotif::Duel,
                LiteraryMotif::RedemptionThroughSuffering,
            ],
            arc: vec![
                NarrativeState::Exposition,
                NarrativeState::Complication,
                NarrativeState::RisingAction,
                NarrativeState::Climax,
                NarrativeState::Denouement,
                NarrativeState::Epilogue,
            ],
        },
        LiteraryWork {
            title_ru: "Анна Каренина",
            title_en: "Anna Karenina",
            author_ru: "Толстой",
            year: 1877,
            motifs: vec![
                LiteraryMotif::ConstrainedWoman,
                LiteraryMotif::Double,
                LiteraryMotif::SuperfluousMan,
            ],
            arc: vec![
                NarrativeState::Exposition,
                NarrativeState::Complication,
                NarrativeState::RisingAction,
                NarrativeState::Climax,
                NarrativeState::Denouement,
            ],
        },
        LiteraryWork {
            title_ru: "Идиот",
            title_en: "The Idiot",
            author_ru: "Достоевский",
            year: 1869,
            motifs: vec![
                LiteraryMotif::HolyFool,
                LiteraryMotif::Double,
                LiteraryMotif::RedemptionThroughSuffering,
            ],
            arc: vec![
                NarrativeState::Exposition,
                NarrativeState::Complication,
                NarrativeState::RisingAction,
                NarrativeState::Climax,
                NarrativeState::Denouement,
            ],
        },
        LiteraryWork {
            title_ru: "Вишнёвый сад",
            title_en: "The Cherry Orchard",
            author_ru: "Чехов",
            year: 1904,
            motifs: vec![LiteraryMotif::SuperfluousMan, LiteraryMotif::ChekhovsGun],
            arc: vec![
                NarrativeState::Exposition,
                NarrativeState::Complication,
                NarrativeState::RisingAction,
                // Chekhov: no classical climax; anti-climactic
                NarrativeState::Denouement,
            ],
        },
        LiteraryWork {
            title_ru: "Три сестры",
            title_en: "Three Sisters",
            author_ru: "Чехов",
            year: 1901,
            motifs: vec![
                LiteraryMotif::SuperfluousMan,
                LiteraryMotif::ConstrainedWoman,
                LiteraryMotif::ChekhovsGun,
            ],
            arc: vec![
                NarrativeState::Exposition,
                NarrativeState::Complication,
                NarrativeState::RisingAction,
                NarrativeState::Denouement,
            ],
        },
        LiteraryWork {
            title_ru: "Мастер и Маргарита",
            title_en: "The Master and Margarita",
            author_ru: "Булгаков",
            year: 1967,
            motifs: vec![
                LiteraryMotif::SatiricalOtherworld,
                LiteraryMotif::HolyFool,
                LiteraryMotif::PetersburgMyth, // Moscow myth, structurally parallel
                LiteraryMotif::Double,
            ],
            arc: vec![
                NarrativeState::Exposition,
                NarrativeState::Complication,
                NarrativeState::RisingAction,
                NarrativeState::Climax,
                NarrativeState::Denouement,
                NarrativeState::Epilogue,
            ],
        },
        LiteraryWork {
            title_ru: "Мёртвые души",
            title_en: "Dead Souls",
            author_ru: "Гоголь",
            year: 1842,
            motifs: vec![
                LiteraryMotif::LittleMan,
                LiteraryMotif::SatiricalOtherworld,
                LiteraryMotif::SuperfluousMan,
            ],
            arc: vec![
                NarrativeState::Exposition,
                NarrativeState::Complication,
                NarrativeState::RisingAction,
                NarrativeState::Climax,
                NarrativeState::Denouement,
            ],
        },
        LiteraryWork {
            title_ru: "Шинель",
            title_en: "The Overcoat",
            author_ru: "Гоголь",
            year: 1842,
            motifs: vec![
                LiteraryMotif::LittleMan,
                LiteraryMotif::PetersburgMyth,
                LiteraryMotif::SatiricalOtherworld,
            ],
            arc: vec![
                NarrativeState::Exposition,
                NarrativeState::Complication,
                NarrativeState::RisingAction,
                NarrativeState::Climax,
                NarrativeState::Denouement,
                NarrativeState::Epilogue,
            ],
        },
    ]
}

/// Compute narrative arc similarity between two works.
///
/// This is a morphism in the category of narrative structures:
/// two works are isomorphic iff their arcs are identical;
/// the similarity score is the Jaccard coefficient on arc states.
pub fn arc_similarity(a: &LiteraryWork, b: &LiteraryWork) -> f64 {
    let set_a: BTreeSet<&NarrativeState> = a.arc.iter().collect();
    let set_b: BTreeSet<&NarrativeState> = b.arc.iter().collect();
    let intersection = set_a.intersection(&set_b).count();
    let union = set_a.union(&set_b).count();
    match union {
        0 => 0.0,
        _ => intersection as f64 / union as f64,
    }
}

/// Build all pairwise narrative functors.
pub fn pairwise_narrative_functors() -> Vec<NarrativeFunctor> {
    let works = canonical_works();
    works
        .iter()
        .enumerate()
        .flat_map(|(i, a)| {
            works
                .iter()
                .enumerate()
                .filter(move |(j, _)| *j > i)
                .map(move |(_, b)| {
                    let sim = arc_similarity(a, b);
                    let state_map: BTreeMap<NarrativeState, NarrativeState> = a
                        .arc
                        .iter()
                        .zip(b.arc.iter())
                        .map(|(sa, sb)| (sa.clone(), sb.clone()))
                        .collect();
                    let is_faithful = a.arc.len() == b.arc.len();
                    NarrativeFunctor {
                        source_work: a.title_ru,
                        target_work: b.title_ru,
                        state_map,
                        is_faithful,
                        similarity: sim,
                    }
                })
        })
        .collect()
}

// ═══════════════════════════════════════════════════════════════════
// Problem 22: Intertextual Sheaf — Shared Motifs as Nerve
// ═══════════════════════════════════════════════════════════════════

/// An edge in the intertextual nerve: two works sharing a motif.
#[derive(Debug, Clone)]
pub struct IntertextualEdge {
    pub work_a: &'static str,
    pub work_b: &'static str,
    pub shared_motifs: Vec<LiteraryMotif>,
}

/// Build the intertextual nerve: vertices = works, edges = shared motifs.
pub fn intertextual_nerve() -> Vec<IntertextualEdge> {
    let works = canonical_works();
    works
        .iter()
        .enumerate()
        .flat_map(|(i, a)| {
            works
                .iter()
                .enumerate()
                .filter(move |(j, _)| *j > i)
                .filter_map(move |(_, b)| {
                    let shared: Vec<LiteraryMotif> = a
                        .motifs
                        .iter()
                        .filter(|m| b.motifs.contains(m))
                        .cloned()
                        .collect();
                    match shared.is_empty() {
                        true => None,
                        false => Some(IntertextualEdge {
                            work_a: a.title_ru,
                            work_b: b.title_ru,
                            shared_motifs: shared,
                        }),
                    }
                })
        })
        .collect()
}

/// Compute H⁰ of the intertextual nerve (connected components = literary traditions).
///
/// Uses union-find on the motif-adjacency graph.
pub fn h0_literary_traditions() -> usize {
    let works = canonical_works();
    let n = works.len();
    // Union-Find
    let mut parent: Vec<usize> = (0..n).collect();

    // Find with path compression (functional style via recursion)
    fn find(parent: &mut Vec<usize>, x: usize) -> usize {
        match parent[x] == x {
            true => x,
            false => {
                let root = find(parent, parent[x]);
                parent[x] = root;
                root
            }
        }
    }

    let edges = intertextual_nerve();
    edges.iter().for_each(|edge| {
        let idx_a = works.iter().position(|w| w.title_ru == edge.work_a);
        let idx_b = works.iter().position(|w| w.title_ru == edge.work_b);
        if let (Some(a), Some(b)) = (idx_a, idx_b) {
            let ra = find(&mut parent, a);
            let rb = find(&mut parent, b);
            parent[ra] = rb;
        }
    });

    // Count distinct roots
    let roots: BTreeSet<usize> = (0..n).map(|i| find(&mut parent, i)).collect();
    roots.len()
}

/// Compute H¹ indicator: number of independent thematic cycles.
///
/// H¹ = |edges| - |vertices| + |H⁰|  (Euler characteristic for 1-skeleton).
pub fn h1_thematic_cycles() -> i64 {
    let works = canonical_works();
    let edges = intertextual_nerve();
    let v = works.len() as i64;
    let e = edges.len() as i64;
    let h0 = h0_literary_traditions() as i64;
    // For a graph: H¹ = E - V + connected_components
    e - v + h0
}

// ═══════════════════════════════════════════════════════════════════
// Problem 23: Onegin Stanza Recognizer
// ═══════════════════════════════════════════════════════════════════

/// Rhyme type in the Onegin stanza.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RhymeType {
    /// Женская рифма (feminine rhyme, stressed penultimate)
    Feminine,
    /// Мужская рифма (masculine rhyme, stressed final)
    Masculine,
}

/// The Onegin stanza: 14 lines of iambic tetrameter.
///
/// Rhyme scheme: AbAb CCdd EfEf gg
///   A = feminine, b = masculine, C = feminine, d = masculine,
///   E = feminine, f = masculine, g = masculine
///
/// Uppercase = feminine rhyme, lowercase = masculine rhyme.
pub const ONEGIN_RHYME_SCHEME: [char; 14] = [
    'A', 'b', 'A', 'b', // cross rhyme (перекрёстная)
    'C', 'C', // paired feminine (парная)
    'd', 'd', // paired masculine
    'E', 'f', 'E', 'f', // cross rhyme
    'g', 'g', // paired masculine (couplet)
];

/// Classify rhyme type from the scheme character.
pub fn rhyme_type_from_scheme(c: char) -> RhymeType {
    match c.is_uppercase() {
        true => RhymeType::Feminine,
        false => RhymeType::Masculine,
    }
}

/// Validate that a sequence of 14 rhyme-type annotations matches the Onegin stanza.
pub fn is_valid_onegin_stanza(rhymes: &[(char, RhymeType)]) -> bool {
    rhymes.len() == 14
        && rhymes
            .iter()
            .zip(ONEGIN_RHYME_SCHEME.iter())
            .all(|((label, rtype), &scheme)| {
                // Check: same rhyme group (label matches scheme letter ignoring case)
                // and rhyme type matches
                label.to_ascii_lowercase() == scheme.to_ascii_lowercase()
                    && *rtype == rhyme_type_from_scheme(scheme)
            })
}

/// Build the Onegin stanza structure with the first stanza of the novel.
///
/// «Мой дядя самых честных правил...»
pub fn onegin_first_stanza() -> Vec<(&'static str, char, RhymeType)> {
    vec![
        ("Мой дядя самых честных правил,", 'A', RhymeType::Feminine),
        ("Когда не в шутку занемог,", 'b', RhymeType::Masculine),
        ("Он уважать себя заставил", 'A', RhymeType::Feminine),
        ("И лучше выдумать не мог.", 'b', RhymeType::Masculine),
        ("Его пример другим наука;", 'C', RhymeType::Feminine),
        ("Но, боже мой, какая скука", 'C', RhymeType::Feminine),
        ("С больным сидеть и день и ночь,", 'd', RhymeType::Masculine),
        ("Не отходя ни шагу прочь!", 'd', RhymeType::Masculine),
        ("Какое низкое коварство", 'E', RhymeType::Feminine),
        ("Полуживого забавлять,", 'f', RhymeType::Masculine),
        ("Ему подушки поправлять,", 'f', RhymeType::Masculine),
        ("Печально подносить лекарство,", 'E', RhymeType::Feminine),
        ("Вздыхать и думать про себя:", 'g', RhymeType::Masculine),
        ("Когда же чёрт возьмёт тебя!", 'g', RhymeType::Masculine),
    ]
}

// ═══════════════════════════════════════════════════════════════════
// Problem 24: Dostoevsky's Polyphony — Product Category
// ═══════════════════════════════════════════════════════════════════

/// A character voice in a polyphonic novel (Bakhtin's theory).
///
/// Each voice is an independent object with its own worldview.
/// The novel is the categorical product (limit) of all voices.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PolyphonicVoice {
    /// Character name (Russian)
    pub name_ru: &'static str,
    /// Character's worldview / идеология
    pub ideology: &'static str,
    /// Whether this voice has "equal rights" with the author (Bakhtin's criterion)
    pub is_autonomous: bool,
    /// Key utterances / quotes
    pub key_utterances: Vec<&'static str>,
}

/// Build the polyphonic voices of «Преступление и наказание».
pub fn crime_and_punishment_voices() -> Vec<PolyphonicVoice> {
    vec![
        PolyphonicVoice {
            name_ru: "Раскольников",
            ideology: "Теория «необыкновенного человека» — право на преступление ради высшей цели",
            is_autonomous: true,
            key_utterances: vec![
                "Тварь ли я дрожащая или право имею?",
                "Я не старушонку убил — я себя убил!",
            ],
        },
        PolyphonicVoice {
            name_ru: "Соня Мармеладова",
            ideology: "Христианское самопожертвование — искупление через любовь и страдание",
            is_autonomous: true,
            key_utterances: vec![
                "Встань! Поди сейчас, сию же минуту, стань на перекрёстке, поклонись...",
            ],
        },
        PolyphonicVoice {
            name_ru: "Свидригайлов",
            ideology: "Нигилизм и гедонизм — отсутствие моральных границ, бездна как притяжение",
            is_autonomous: true,
            key_utterances: vec!["А что, если там одни пауки?"],
        },
        PolyphonicVoice {
            name_ru: "Порфирий Петрович",
            ideology: "Разум закона и психологическая проницательность — через диалог к раскаянию",
            is_autonomous: true,
            key_utterances: vec![
                "Страдание — великая вещь.",
                "Станьте солнцем — вас все и увидят.",
            ],
        },
        PolyphonicVoice {
            name_ru: "Мармеладов",
            ideology:
                "Жертвенная пассивность — «маленький человек», утопающий в сознании своего падения",
            is_autonomous: true,
            key_utterances: vec![
                "Понимаете ли, понимаете ли вы, что значит, когда уже некуда больше идти?",
            ],
        },
    ]
}

/// Check if a set of voices forms a polyphonic novel (Bakhtin's criterion):
/// all voices must be autonomous (no single authorial "monologic" truth).
pub fn is_polyphonic(voices: &[PolyphonicVoice]) -> bool {
    voices.len() >= 2 && voices.iter().all(|v| v.is_autonomous)
}

/// Compute the "dialogic tension" between two voices:
/// 1.0 if ideologies are maximally opposed, 0.0 if identical.
///
/// Simplified: uses character-level string distance normalized to [0,1].
pub fn dialogic_tension(a: &PolyphonicVoice, b: &PolyphonicVoice) -> f64 {
    let a_chars: BTreeSet<char> = a.ideology.chars().collect();
    let b_chars: BTreeSet<char> = b.ideology.chars().collect();
    let intersection = a_chars.intersection(&b_chars).count();
    let union = a_chars.union(&b_chars).count();
    match union {
        0 => 0.0,
        _ => 1.0 - (intersection as f64 / union as f64),
    }
}

/// Build the master report for Russian literature analysis.
pub fn russian_literature_report() -> String {
    let works = canonical_works();
    let edges = intertextual_nerve();
    let h0 = h0_literary_traditions();
    let h1 = h1_thematic_cycles();
    let voices = crime_and_punishment_voices();
    let stanza = onegin_first_stanza();

    let mut r = String::new();

    r.push_str("═══════════════════════════════════════════════════════════════════\n");
    r.push_str("      РУССКАЯ ЛИТЕРАТУРА КАК КАТЕГОРНЫЕ МОРФИЗМЫ (L034_6)\n");
    r.push_str("═══════════════════════════════════════════════════════════════════\n\n");

    // Problem 21: Narrative arcs
    r.push_str("ЗАДАЧА 21: НАРРАТИВНЫЕ ДУГИ\n");
    r.push_str("─────────────────────────────────────────────────────────────────\n");
    works.iter().for_each(|w| {
        let arc_str: Vec<&str> = w
            .arc
            .iter()
            .map(|s| match s {
                NarrativeState::Exposition => "Экспозиция",
                NarrativeState::Complication => "Завязка",
                NarrativeState::RisingAction => "Развитие",
                NarrativeState::Climax => "Кульминация",
                NarrativeState::Denouement => "Развязка",
                NarrativeState::Epilogue => "Эпилог",
            })
            .collect();
        r.push_str(&format!(
            "  {} ({}, {}): {} → {}\n",
            w.title_ru,
            w.author_ru,
            w.year,
            arc_str.first().unwrap_or(&"?"),
            arc_str.last().unwrap_or(&"?"),
        ));
    });

    // Problem 22: Intertextual nerve
    r.push_str("\nЗАДАЧА 22: ИНТЕРТЕКСТУАЛЬНЫЙ НЕРВ\n");
    r.push_str("─────────────────────────────────────────────────────────────────\n");
    r.push_str(&format!("  Вершины (произведения): {}\n", works.len()));
    r.push_str(&format!("  Рёбра (общие мотивы):   {}\n", edges.len()));
    r.push_str(&format!("  H⁰ (литературные традиции): {}\n", h0));
    r.push_str(&format!("  H¹ (тематические циклы):    {}\n\n", h1));

    edges.iter().take(5).for_each(|e| {
        let motif_names: Vec<&str> = e
            .shared_motifs
            .iter()
            .map(|m| match m {
                LiteraryMotif::SuperfluousMan => "лишний человек",
                LiteraryMotif::LittleMan => "маленький человек",
                LiteraryMotif::Double => "двойник",
                LiteraryMotif::RedemptionThroughSuffering => "искупление",
                LiteraryMotif::Duel => "дуэль",
                LiteraryMotif::ConstrainedWoman => "лишняя женщина",
                LiteraryMotif::HolyFool => "юродивый",
                LiteraryMotif::PetersburgMyth => "петербургский миф",
                LiteraryMotif::ChekhovsGun => "чеховское ружьё",
                LiteraryMotif::SatiricalOtherworld => "сатирический потусторонний мир",
            })
            .collect();
        r.push_str(&format!(
            "  {} ↔ {}: [{}]\n",
            e.work_a,
            e.work_b,
            motif_names.join(", ")
        ));
    });

    // Problem 23: Onegin stanza
    r.push_str("\nЗАДАЧА 23: ОНЕГИНСКАЯ СТРОФА\n");
    r.push_str("─────────────────────────────────────────────────────────────────\n");
    r.push_str("  Схема рифмовки: AbAb CCdd EfEf gg\n");
    r.push_str("  Метр: четырёхстопный ямб (4-стопный Я)\n\n");
    stanza.iter().for_each(|(line, label, rtype)| {
        let rtype_str = match rtype {
            RhymeType::Feminine => "жен.",
            RhymeType::Masculine => "муж.",
        };
        r.push_str(&format!("  {} [{}] {}\n", label, rtype_str, line));
    });

    // Problem 24: Polyphony
    r.push_str("\nЗАДАЧА 24: ПОЛИФОНИЯ ДОСТОЕВСКОГО\n");
    r.push_str("─────────────────────────────────────────────────────────────────\n");
    r.push_str(&format!(
        "  Полифонический роман: {}\n",
        is_polyphonic(&voices)
    ));
    r.push_str(&format!("  Число автономных голосов: {}\n\n", voices.len()));
    voices.iter().for_each(|v| {
        r.push_str(&format!("  {} — {}\n", v.name_ru, v.ideology));
        v.key_utterances.iter().for_each(|u| {
            r.push_str(&format!("    «{}»\n", u));
        });
    });

    r.push_str("\n═══════════════════════════════════════════════════════════════════\n");
    r
}

#[cfg(test)]
mod tests {
    use super::*;

    // ═══ Problem 21: Narrative Arc ═══

    #[test]
    fn test_canonical_works_count() {
        let works = canonical_works();
        assert!(works.len() >= 8, "Should have at least 8 canonical works");
    }

    #[test]
    fn test_dostoevsky_double_climax() {
        // Crime and Punishment: crime happens early → two climax states
        let works = canonical_works();
        let cp = works
            .iter()
            .find(|w| w.title_ru == "Преступление и наказание")
            .unwrap();
        let climax_count = cp
            .arc
            .iter()
            .filter(|s| **s == NarrativeState::Climax)
            .count();
        assert_eq!(
            climax_count, 2,
            "Crime and Punishment has a double climax: the crime and the confession"
        );
    }

    #[test]
    fn test_chekhov_no_classical_climax() {
        // Chekhov's plays often lack a classical climax
        let works = canonical_works();
        let cherry = works.iter().find(|w| w.title_ru == "Вишнёвый сад").unwrap();
        let has_climax = cherry.arc.iter().any(|s| *s == NarrativeState::Climax);
        assert!(
            !has_climax,
            "The Cherry Orchard has no classical climax — Chekhov's anti-dramatic structure"
        );
    }

    #[test]
    fn test_arc_similarity_self_is_one() {
        let works = canonical_works();
        works.iter().for_each(|w| {
            let sim = arc_similarity(w, w);
            assert!(
                (sim - 1.0).abs() < f64::EPSILON,
                "Self-similarity must be 1.0 for {}",
                w.title_ru
            );
        });
    }

    #[test]
    fn test_arc_similarity_symmetric() {
        let works = canonical_works();
        works.iter().zip(works.iter().skip(1)).for_each(|(a, b)| {
            let sim_ab = arc_similarity(a, b);
            let sim_ba = arc_similarity(b, a);
            assert!(
                (sim_ab - sim_ba).abs() < f64::EPSILON,
                "Similarity must be symmetric: {} ↔ {}",
                a.title_ru,
                b.title_ru
            );
        });
    }

    // ═══ Problem 22: Intertextual Nerve ═══

    #[test]
    fn test_intertextual_edges_exist() {
        let edges = intertextual_nerve();
        assert!(!edges.is_empty(), "Russian canon is richly interconnected");
    }

    #[test]
    fn test_h0_single_tradition() {
        // The Russian canon should be a single connected component
        let h0 = h0_literary_traditions();
        assert_eq!(
            h0, 1,
            "The Russian literary canon forms one connected tradition, got H⁰ = {}",
            h0
        );
    }

    #[test]
    fn test_h1_thematic_cycles() {
        let h1 = h1_thematic_cycles();
        assert!(
            h1 > 0,
            "There should be irreducible thematic cycles (H¹ > 0), got H¹ = {}",
            h1
        );
    }

    #[test]
    fn test_dostoevsky_gogol_petersburg_link() {
        let edges = intertextual_nerve();
        let has_petersburg = edges
            .iter()
            .any(|e| e.shared_motifs.contains(&LiteraryMotif::PetersburgMyth));
        assert!(
            has_petersburg,
            "Dostoevsky and Gogol share the Petersburg myth"
        );
    }

    // ═══ Problem 23: Onegin Stanza ═══

    #[test]
    fn test_onegin_stanza_14_lines() {
        let stanza = onegin_first_stanza();
        assert_eq!(stanza.len(), 14, "Onegin stanza must have exactly 14 lines");
    }

    #[test]
    fn test_onegin_rhyme_scheme() {
        let stanza = onegin_first_stanza();
        let rhymes: Vec<(char, RhymeType)> = stanza.iter().map(|(_, l, r)| (*l, *r)).collect();
        assert!(
            is_valid_onegin_stanza(&rhymes),
            "First stanza must match the Onegin scheme: AbAb CCdd EfEf gg"
        );
    }

    #[test]
    fn test_onegin_feminine_masculine_pattern() {
        // Lines 1,3: feminine (A); lines 2,4: masculine (b)
        let stanza = onegin_first_stanza();
        assert_eq!(
            stanza[0].2,
            RhymeType::Feminine,
            "Line 1 should be feminine (правил)"
        );
        assert_eq!(
            stanza[1].2,
            RhymeType::Masculine,
            "Line 2 should be masculine (занемог)"
        );
        assert_eq!(
            stanza[12].2,
            RhymeType::Masculine,
            "Line 13 should be masculine (себя)"
        );
        assert_eq!(
            stanza[13].2,
            RhymeType::Masculine,
            "Line 14 should be masculine (тебя)"
        );
    }

    // ═══ Problem 24: Dostoevsky's Polyphony ═══

    #[test]
    fn test_crime_and_punishment_is_polyphonic() {
        let voices = crime_and_punishment_voices();
        assert!(
            is_polyphonic(&voices),
            "Crime and Punishment is a polyphonic novel per Bakhtin"
        );
    }

    #[test]
    fn test_voices_have_autonomous_ideologies() {
        let voices = crime_and_punishment_voices();
        voices.iter().for_each(|v| {
            assert!(
                v.is_autonomous,
                "Voice {} must be autonomous in Bakhtin's sense",
                v.name_ru
            );
            assert!(
                !v.ideology.is_empty(),
                "Voice {} must have an ideology",
                v.name_ru
            );
        });
    }

    #[test]
    fn test_dialogic_tension_raskolnikov_sonya() {
        let voices = crime_and_punishment_voices();
        let rask = voices.iter().find(|v| v.name_ru == "Раскольников").unwrap();
        let sonya = voices
            .iter()
            .find(|v| v.name_ru == "Соня Мармеладова")
            .unwrap();
        let tension = dialogic_tension(rask, sonya);
        assert!(
            tension > 0.1,
            "Raskolnikov and Sonya have significant dialogic tension: {:.3}",
            tension
        );
    }

    #[test]
    fn test_report_contains_all_sections() {
        let report = russian_literature_report();
        assert!(report.contains("НАРРАТИВНЫЕ ДУГИ"));
        assert!(report.contains("ИНТЕРТЕКСТУАЛЬНЫЙ НЕРВ"));
        assert!(report.contains("ОНЕГИНСКАЯ СТРОФА"));
        assert!(report.contains("ПОЛИФОНИЯ ДОСТОЕВСКОГО"));
        assert!(report.contains("Раскольников"));
        assert!(report.contains("Пушкин"));
    }
}

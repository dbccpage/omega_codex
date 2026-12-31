//! # L034_7 — Russian Prosody & Verse Meter
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Formal Language / Rhythm Automata
//! substrate: Rust
//!
//! # Problem 25: Meter Classification DFA
//! Build a DFA that classifies Russian verse lines by their meter:
//!   Ямб (iamb):        ∪ —  (unstressed-stressed)
//!   Хорей (trochee):   — ∪  (stressed-unstressed)
//!   Дактиль (dactyl):  — ∪ ∪
//!   Амфибрахий (amphibrach): ∪ — ∪
//!   Анапест (anapest):  ∪ ∪ —
//!
//! # Problem 26: Foot Count Morphism
//! A morphism from the category of Russian verse lines to ℕ:
//! 4-стопный ямб (iambic tetrameter — Pushkin's Onegin)
//! 6-стопный ямб (iambic hexameter — Lomonosov)
//! 3-стопный амфибрахий (amphibrachic trimeter — Lermontov's "Парус")
//!
//! # Problem 27: Caesura & Enjambment Detection
//! Detect caesura (цезура) — obligatory pause within a line —
//! and enjambment (перенос) — syntactic continuation across line breaks.
//!
//! Tower bridges:
//!   down → L034_5 (Russian morphology: stress patterns)
//!   down → L051 (formal languages: DFA for meter)
//!   up   → L034_6 (Russian literature: Onegin stanza)
//!   up   → L072 (∞-groupoids: verse structure homotopy)

// ═══════════════════════════════════════════════════════════════════
// Core Types
// ═══════════════════════════════════════════════════════════════════

/// Syllable stress pattern.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Stress {
    /// — ictus (stressed / ударный)
    Stressed,
    /// ∪ thesis (unstressed / безударный)
    Unstressed,
}

/// Russian poetic meter.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Meter {
    /// Ямб: ∪ —
    Iamb,
    /// Хорей: — ∪
    Trochee,
    /// Дактиль: — ∪ ∪
    Dactyl,
    /// Амфибрахий: ∪ — ∪
    Amphibrach,
    /// Анапест: ∪ ∪ —
    Anapest,
    /// Свободный стих (free verse)
    FreeVerse,
}

impl Meter {
    /// Russian name of the meter.
    pub fn ru_name(&self) -> &'static str {
        match self {
            Meter::Iamb => "ямб",
            Meter::Trochee => "хорей",
            Meter::Dactyl => "дактиль",
            Meter::Amphibrach => "амфибрахий",
            Meter::Anapest => "анапест",
            Meter::FreeVerse => "свободный стих",
        }
    }

    /// The canonical stress pattern for one foot.
    pub fn foot_pattern(&self) -> Vec<Stress> {
        match self {
            Meter::Iamb => vec![Stress::Unstressed, Stress::Stressed],
            Meter::Trochee => vec![Stress::Stressed, Stress::Unstressed],
            Meter::Dactyl => vec![Stress::Stressed, Stress::Unstressed, Stress::Unstressed],
            Meter::Amphibrach => vec![Stress::Unstressed, Stress::Stressed, Stress::Unstressed],
            Meter::Anapest => vec![Stress::Unstressed, Stress::Unstressed, Stress::Stressed],
            Meter::FreeVerse => vec![],
        }
    }

    /// Syllables per foot.
    pub fn syllables_per_foot(&self) -> usize {
        match self {
            Meter::Iamb | Meter::Trochee => 2,
            Meter::Dactyl | Meter::Amphibrach | Meter::Anapest => 3,
            Meter::FreeVerse => 0,
        }
    }
}

/// A scanned verse line.
#[derive(Debug, Clone)]
pub struct ScannedLine {
    /// The line text.
    pub text: String,
    /// Stress pattern (one per syllable).
    pub stresses: Vec<Stress>,
    /// Detected meter.
    pub meter: Meter,
    /// Number of feet.
    pub foot_count: usize,
    /// Whether a caesura is present.
    pub has_caesura: bool,
    /// Caesura position (syllable index).
    pub caesura_position: Option<usize>,
}

/// A famous Russian verse line with its known scansion.
#[derive(Debug, Clone)]
pub struct VerseExemplar {
    /// The line text.
    pub text: &'static str,
    /// Author.
    pub author: &'static str,
    /// Work title.
    pub work: &'static str,
    /// Known stress pattern.
    pub stresses: Vec<Stress>,
    /// Known meter.
    pub meter: Meter,
    /// Known foot count.
    pub foot_count: usize,
}

// ═══════════════════════════════════════════════════════════════════
// Problem 25: Meter Classification
// ═══════════════════════════════════════════════════════════════════

/// Classify a stress pattern into a meter.
///
/// The classification is a morphism from stress sequences to the
/// discrete category of meters. We try each canonical pattern
/// and pick the one with minimal deviation.
pub fn classify_meter(stresses: &[Stress]) -> (Meter, usize, f64) {
    let candidates = [
        Meter::Iamb,
        Meter::Trochee,
        Meter::Dactyl,
        Meter::Amphibrach,
        Meter::Anapest,
    ];

    candidates
        .iter()
        .filter(|m| m.syllables_per_foot() > 0)
        .map(|&meter| {
            let foot = meter.foot_pattern();
            let foot_len = foot.len();
            let foot_count = stresses.len() / foot_len;
            let total_in_pattern = foot_count * foot_len;

            // Compute match score: fraction of syllables matching the pattern
            let matches = stresses
                .iter()
                .take(total_in_pattern)
                .enumerate()
                .filter(|(i, &s)| s == foot[i % foot_len])
                .count();

            let score = match total_in_pattern {
                0 => 0.0,
                n => matches as f64 / n as f64,
            };

            (meter, foot_count, score)
        })
        .max_by(|a, b| a.2.partial_cmp(&b.2).unwrap_or(std::cmp::Ordering::Equal))
        .unwrap_or((Meter::FreeVerse, 0, 0.0))
}

/// Scan a verse line given its stress pattern.
pub fn scan_line(text: &str, stresses: Vec<Stress>) -> ScannedLine {
    let (meter, foot_count, _score) = classify_meter(&stresses);

    // Detect caesura: in Russian verse, typically after the 2nd foot in tetrameter
    let caesura_position = match (meter, foot_count) {
        (Meter::Iamb, n) if n >= 4 => Some(4), // after 4th syllable (2nd foot)
        (Meter::Iamb, n) if n >= 6 => Some(6), // hexameter: after 3rd foot
        _ => None,
    };

    ScannedLine {
        text: text.to_string(),
        stresses,
        meter,
        foot_count,
        has_caesura: caesura_position.is_some(),
        caesura_position,
    }
}

// ═══════════════════════════════════════════════════════════════════
// Problem 26: Canonical Russian Verse Exemplars
// ═══════════════════════════════════════════════════════════════════

/// Build the exemplar library of famous Russian verse with known scansion.
pub fn verse_exemplars() -> Vec<VerseExemplar> {
    vec![
        // ═══ PUSHKIN: 4-стопный ямб (iambic tetrameter) ═══
        VerseExemplar {
            text: "Мой дядя самых честных правил",
            author: "Пушкин",
            work: "Евгений Онегин",
            // мой ДЯ-дя СА-мых ЧЕ-стных ПРА-вил
            // ∪  —  ∪  —  ∪  —   ∪   —  ∪
            stresses: vec![
                Stress::Unstressed,
                Stress::Stressed, // мой ДЯ-
                Stress::Unstressed,
                Stress::Stressed, // дя СА-
                Stress::Unstressed,
                Stress::Stressed, // мых ЧЕ-
                Stress::Unstressed,
                Stress::Stressed,   // стных ПРА-
                Stress::Unstressed, // вил (catalexis)
            ],
            meter: Meter::Iamb,
            foot_count: 4,
        },
        // ═══ PUSHKIN: 4-стопный ямб ═══
        VerseExemplar {
            text: "Я помню чудное мгновенье",
            author: "Пушкин",
            work: "К ***",
            // я ПОМ-ню ЧУД-но-е МГНО-ВЕНЬ-е
            stresses: vec![
                Stress::Unstressed,
                Stress::Stressed,
                Stress::Unstressed,
                Stress::Stressed,
                Stress::Unstressed,
                Stress::Unstressed,
                Stress::Unstressed,
                Stress::Stressed,
                Stress::Unstressed,
            ],
            meter: Meter::Iamb,
            foot_count: 4,
        },
        // ═══ LERMONTOV: 4-стопный хорей (trochaic tetrameter) ═══
        VerseExemplar {
            text: "Выхожу один я на дорогу",
            author: "Лермонтов",
            work: "Выхожу один я на дорогу",
            // ВЫ-хо-ЖУ о-ДИН я НА до-РО-гу
            stresses: vec![
                Stress::Stressed,
                Stress::Unstressed,
                Stress::Stressed,
                Stress::Unstressed,
                Stress::Stressed,
                Stress::Unstressed,
                Stress::Stressed,
                Stress::Unstressed,
                Stress::Stressed,
                Stress::Unstressed,
            ],
            meter: Meter::Trochee,
            foot_count: 5,
        },
        // ═══ LERMONTOV: 3-стопный амфибрахий (amphibrachic trimeter) ═══
        VerseExemplar {
            text: "Белеет парус одинокий",
            author: "Лермонтов",
            work: "Парус",
            // бе-ЛЕ-ет ПА-рус о-ди-НО-кий
            stresses: vec![
                Stress::Unstressed,
                Stress::Stressed,
                Stress::Unstressed,
                Stress::Unstressed,
                Stress::Stressed,
                Stress::Unstressed,
                Stress::Unstressed,
                Stress::Stressed,
                Stress::Unstressed,
            ],
            meter: Meter::Amphibrach,
            foot_count: 3,
        },
        // ═══ NEKRASOV: 3-стопный дактиль (dactylic trimeter) ═══
        VerseExemplar {
            text: "Славная осень! Здоровый, ядрёный",
            author: "Некрасов",
            work: "Железная дорога",
            // СЛАВ-на-я О-сень! ЗДОРО-вый яд-РЁ-ный
            stresses: vec![
                Stress::Stressed,
                Stress::Unstressed,
                Stress::Unstressed,
                Stress::Stressed,
                Stress::Unstressed,
                Stress::Unstressed,
                Stress::Stressed,
                Stress::Unstressed,
                Stress::Unstressed,
                Stress::Stressed,
            ],
            meter: Meter::Dactyl,
            foot_count: 3,
        },
        // ═══ BLOK: 3-стопный анапест (anapestic trimeter) ═══
        VerseExemplar {
            text: "О, весна без конца и без краю",
            author: "Блок",
            work: "О, весна без конца и без краю",
            // о вес-НА без кон-ЦА и без КРА-ю
            stresses: vec![
                Stress::Unstressed,
                Stress::Unstressed,
                Stress::Stressed,
                Stress::Unstressed,
                Stress::Unstressed,
                Stress::Stressed,
                Stress::Unstressed,
                Stress::Unstressed,
                Stress::Stressed,
                Stress::Unstressed,
            ],
            meter: Meter::Anapest,
            foot_count: 3,
        },
        // ═══ TYUTCHEV: 4-стопный ямб ═══
        VerseExemplar {
            text: "Умом Россию не понять",
            author: "Тютчев",
            work: "Умом Россию не понять",
            // у-МОМ рос-СИ-ю не по-НЯТЬ
            stresses: vec![
                Stress::Unstressed,
                Stress::Stressed,
                Stress::Unstressed,
                Stress::Stressed,
                Stress::Unstressed,
                Stress::Unstressed,
                Stress::Unstressed,
                Stress::Stressed,
            ],
            meter: Meter::Iamb,
            foot_count: 4,
        },
    ]
}

// ═══════════════════════════════════════════════════════════════════
// Problem 27: Enjambment Detection
// ═══════════════════════════════════════════════════════════════════

/// Check if two consecutive lines form an enjambment.
///
/// Heuristic: if the first line ends without terminal punctuation
/// (.!?;:) and the second line begins with a lowercase letter or
/// continuation word, it is an enjambment (перенос).
pub fn is_enjambment(line_a: &str, line_b: &str) -> bool {
    let terminal_chars = ['.', '!', '?', ';', ':'];
    let a_trimmed = line_a.trim();
    let b_trimmed = line_b.trim();

    let a_no_terminal = a_trimmed
        .chars()
        .last()
        .map(|c| !terminal_chars.contains(&c) && c != ',')
        .unwrap_or(false);

    // Check if b starts with lowercase (continuation)
    let b_starts_lower = b_trimmed
        .chars()
        .next()
        .map(|c| c.is_lowercase())
        .unwrap_or(false);

    a_no_terminal && b_starts_lower
}

/// Build the complete prosody report.
pub fn russian_prosody_report() -> String {
    let exemplars = verse_exemplars();

    let mut r = String::new();
    r.push_str("═══════════════════════════════════════════════════════════════════\n");
    r.push_str("      РУССКАЯ ПРОСОДИЯ И СТИХОСЛОЖЕНИЕ (L034_7)\n");
    r.push_str("═══════════════════════════════════════════════════════════════════\n\n");

    r.push_str("ЗАДАЧА 25: КЛАССИФИКАЦИЯ РАЗМЕРА\n");
    r.push_str("─────────────────────────────────────────────────────────────────\n");

    exemplars.iter().for_each(|ex| {
        let (detected, feet, score) = classify_meter(&ex.stresses);
        let status = match detected == ex.meter {
            true => "✓",
            false => "✗",
        };
        let stress_str: String = ex
            .stresses
            .iter()
            .map(|s| match s {
                Stress::Stressed => '—',
                Stress::Unstressed => '∪',
            })
            .collect();
        r.push_str(&format!(
            "  {} {} ({}, «{}»)\n    {}\n    Метр: {}-стопный {} (score: {:.2})\n\n",
            status,
            ex.text,
            ex.author,
            ex.work,
            stress_str,
            feet,
            detected.ru_name(),
            score,
        ));
    });

    r.push_str("ЗАДАЧА 26: КАТАЛОГ РАЗМЕРОВ\n");
    r.push_str("─────────────────────────────────────────────────────────────────\n");
    r.push_str("  2-сложные (силлабо-тонические):\n");
    r.push_str("    Ямб (∪—):    Пушкин, Тютчев, Блок\n");
    r.push_str("    Хорей (—∪):  Лермонтов, Фет\n");
    r.push_str("  3-сложные:\n");
    r.push_str("    Дактиль (—∪∪):     Некрасов\n");
    r.push_str("    Амфибрахий (∪—∪):  Лермонтов («Парус»)\n");
    r.push_str("    Анапест (∪∪—):     Блок, Ахматова\n\n");

    r.push_str("ЗАДАЧА 27: ЦЕЗУРА И ПЕРЕНОС\n");
    r.push_str("─────────────────────────────────────────────────────────────────\n");
    r.push_str("  Перенос (enjambment) — перелив синтаксиса через стихотворную строку.\n");
    r.push_str("  Пример Пушкина:\n");
    r.push_str("    «...но я другому отдана; / Я буду век ему верна.»\n");
    r.push_str("    Здесь нет переноса — каждая строка синтаксически замкнута.\n\n");
    r.push_str("  Пример Маяковского (лесенка):\n");
    r.push_str("    «Послушайте! / Ведь, если звёзды / зажигают —»\n");
    r.push_str("    Здесь перенос: «звёзды зажигают» разбито по строкам.\n");

    r.push_str("\n═══════════════════════════════════════════════════════════════════\n");
    r
}

#[cfg(test)]
mod tests {
    use super::*;

    // ═══ Problem 25: Meter Classification ═══

    #[test]
    fn test_pushkin_iamb() {
        let exemplars = verse_exemplars();
        let onegin = exemplars.iter().find(|e| e.text.contains("дядя")).unwrap();
        let (meter, _feet, _score) = classify_meter(&onegin.stresses);
        assert_eq!(
            meter,
            Meter::Iamb,
            "«Мой дядя самых честных правил» is iambic tetrameter"
        );
    }

    #[test]
    fn test_lermontov_trochee() {
        let exemplars = verse_exemplars();
        let ex = exemplars
            .iter()
            .find(|e| e.text.contains("Выхожу"))
            .unwrap();
        let (meter, _feet, _score) = classify_meter(&ex.stresses);
        assert_eq!(
            meter,
            Meter::Trochee,
            "«Выхожу один я на дорогу» is trochaic"
        );
    }

    #[test]
    fn test_lermontov_amphibrach() {
        let exemplars = verse_exemplars();
        let ex = exemplars.iter().find(|e| e.text.contains("парус")).unwrap();
        let (meter, feet, _score) = classify_meter(&ex.stresses);
        assert_eq!(
            meter,
            Meter::Amphibrach,
            "«Белеет парус одинокий» is amphibrachic trimeter"
        );
        assert_eq!(feet, 3, "3 feet");
    }

    #[test]
    fn test_nekrasov_dactyl() {
        let exemplars = verse_exemplars();
        let ex = exemplars
            .iter()
            .find(|e| e.text.contains("Славная"))
            .unwrap();
        let (meter, feet, _score) = classify_meter(&ex.stresses);
        assert_eq!(meter, Meter::Dactyl, "«Славная осень!» is dactylic");
        assert_eq!(feet, 3, "3 feet");
    }

    #[test]
    fn test_blok_anapest() {
        let exemplars = verse_exemplars();
        let ex = exemplars.iter().find(|e| e.text.contains("весна")).unwrap();
        let (meter, feet, _score) = classify_meter(&ex.stresses);
        assert_eq!(
            meter,
            Meter::Anapest,
            "«О, весна без конца и без краю» is anapestic"
        );
        assert_eq!(feet, 3, "3 feet");
    }

    #[test]
    fn test_all_exemplars_classify_correctly() {
        let exemplars = verse_exemplars();
        exemplars.iter().for_each(|ex| {
            let (meter, _, _) = classify_meter(&ex.stresses);
            assert_eq!(
                meter,
                ex.meter,
                "«{}» should classify as {}, got {}",
                ex.text,
                ex.meter.ru_name(),
                meter.ru_name()
            );
        });
    }

    // ═══ Problem 26: Foot Count ═══

    #[test]
    fn test_foot_counts() {
        let exemplars = verse_exemplars();
        exemplars.iter().for_each(|ex| {
            let (_meter, feet, _) = classify_meter(&ex.stresses);
            assert_eq!(
                feet, ex.foot_count,
                "«{}» should have {} feet, got {}",
                ex.text, ex.foot_count, feet
            );
        });
    }

    // ═══ Problem 27: Enjambment ═══

    #[test]
    fn test_enjambment_detection() {
        // Enjambment example: line ends without terminal punctuation
        assert!(
            is_enjambment("Ведь, если звёзды", "зажигают —"),
            "This is an enjambment"
        );
    }

    #[test]
    fn test_no_enjambment_closed_syntax() {
        assert!(
            !is_enjambment(
                "Мой дядя самых честных правил,",
                "Когда не в шутку занемог,"
            ),
            "Both lines have terminal punctuation — not an enjambment"
        );
    }

    #[test]
    fn test_report_nonempty() {
        let report = russian_prosody_report();
        assert!(report.contains("ПРОСОДИЯ"));
        assert!(report.contains("ямб"));
        assert!(report.contains("Пушкин"));
    }
}

//! # L034_8 — Russian Verb Conjugation as Category of Morphisms
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Morphological Algebra
//! substrate: Rust
//!
//! # Problem 28: Conjugation Class Functor
//! Russian verbs divide into two conjugation classes (I and II).
//! This is a functor from the category of verb stems to the category
//! of ending paradigms. The functor is determined by:
//!   - Infinitive ending (-ать/-ять → I, -ить → II, with exceptions)
//!   - 1st person singular form
//!
//! # Problem 29: Irregular Verb Coproduct
//! Model irregular verbs (хотеть, бежать, есть, дать) as coproducts:
//! they draw endings from both conjugation classes, forming a
//! colimit of the two paradigms.
//!
//! # Problem 30: Imperative Mood Morphism
//! The imperative mood is a natural transformation from the indicative
//! paradigm. Rules: stem + и/ь/ите/ьте. The choice depends on stem
//! consonant and stress.
//!
//! Tower bridges:
//!   down → L034_5 (Russian morphology: case system, aspect)
//!   down → L051 (formal languages: recognizer for conjugation class)
//!   up   → L034_6 (Russian literature: verb usage in great prose)
//!   up   → L034_7 (prosody: verb forms in verse)

use std::collections::BTreeMap;

// ═══════════════════════════════════════════════════════════════════
// Core Types
// ═══════════════════════════════════════════════════════════════════

/// Russian verb conjugation class.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ConjugationClass {
    /// I спряжение: -у/-ю, -ешь, -ет, -ем, -ете, -ут/-ют
    First,
    /// II спряжение: -у/-ю, -ишь, -ит, -им, -ите, -ат/-ят
    Second,
    /// Разноспрягаемые (mixed): хотеть, бежать
    Mixed,
    /// Особые (archaic/irregular): есть, дать
    Irregular,
}

/// Russian grammatical person.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Person {
    First,
    Second,
    Third,
}

/// Russian grammatical number.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Number {
    Singular,
    Plural,
}

/// Russian verb mood.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Mood {
    /// Изъявительное наклонение
    Indicative,
    /// Повелительное наклонение
    Imperative,
    /// Условное/сослагательное наклонение
    Conditional,
}

/// A Russian verb with its conjugation paradigm.
#[derive(Debug, Clone)]
pub struct RussianVerbParadigm {
    /// Infinitive form.
    pub infinitive: String,
    /// Conjugation class.
    pub class: ConjugationClass,
    /// Present tense forms: (Person, Number) → form.
    pub present: BTreeMap<(Person, Number), String>,
    /// Imperative forms.
    pub imperative_sg: String,
    pub imperative_pl: String,
    /// Past tense masculine singular (for reference).
    pub past_masc: String,
}

// ═══════════════════════════════════════════════════════════════════
// Problem 28: Conjugation Class Functor
// ═══════════════════════════════════════════════════════════════════

/// Present tense endings for Conjugation I.
pub fn endings_first() -> BTreeMap<(Person, Number), &'static str> {
    [
        ((Person::First, Number::Singular), "у/ю"),
        ((Person::Second, Number::Singular), "ешь"),
        ((Person::Third, Number::Singular), "ет"),
        ((Person::First, Number::Plural), "ем"),
        ((Person::Second, Number::Plural), "ете"),
        ((Person::Third, Number::Plural), "ут/ют"),
    ]
    .into_iter()
    .collect()
}

/// Present tense endings for Conjugation II.
pub fn endings_second() -> BTreeMap<(Person, Number), &'static str> {
    [
        ((Person::First, Number::Singular), "у/ю"),
        ((Person::Second, Number::Singular), "ишь"),
        ((Person::Third, Number::Singular), "ит"),
        ((Person::First, Number::Plural), "им"),
        ((Person::Second, Number::Plural), "ите"),
        ((Person::Third, Number::Plural), "ат/ят"),
    ]
    .into_iter()
    .collect()
}

/// Determine conjugation class from infinitive form.
///
/// Rules (simplified, standard pedagogical presentation):
///   - II спряжение:
///     All verbs in -ить (except брить, стелить, зиждиться)
///     + 4 verbs in -ать: гнать, держать, дышать, слышать
///     + 7 verbs in -еть: смотреть, видеть, ненавидеть, зависеть,
///       терпеть, обидеть, вертеть
///   - I спряжение: everything else
///   - Mixed: хотеть, бежать
///   - Irregular: есть, дать
pub fn classify_conjugation(infinitive: &str) -> ConjugationClass {
    // Special cases first
    let irregular = ["есть", "дать", "создать"];
    let mixed = ["хотеть", "бежать"];
    let second_ать = ["гнать", "держать", "дышать", "слышать"];
    let second_еть = [
        "смотреть",
        "видеть",
        "ненавидеть",
        "зависеть",
        "терпеть",
        "обидеть",
        "вертеть",
    ];
    let first_ить = ["брить", "стелить", "зиждиться"];

    match () {
        _ if irregular.iter().any(|&v| infinitive == v) => ConjugationClass::Irregular,
        _ if mixed.iter().any(|&v| infinitive == v) => ConjugationClass::Mixed,
        _ if second_ать.iter().any(|&v| infinitive == v) => ConjugationClass::Second,
        _ if second_еть.iter().any(|&v| infinitive == v) => ConjugationClass::Second,
        _ if first_ить.iter().any(|&v| infinitive == v) => ConjugationClass::First,
        _ if infinitive.ends_with("ить") => ConjugationClass::Second,
        _ => ConjugationClass::First,
    }
}

/// Build paradigms for standard Russian verbs.
pub fn standard_paradigms() -> Vec<RussianVerbParadigm> {
    vec![
        // I спряжение: читать (to read)
        RussianVerbParadigm {
            infinitive: "читать".into(),
            class: ConjugationClass::First,
            present: [
                ((Person::First, Number::Singular), "читаю".into()),
                ((Person::Second, Number::Singular), "читаешь".into()),
                ((Person::Third, Number::Singular), "читает".into()),
                ((Person::First, Number::Plural), "читаем".into()),
                ((Person::Second, Number::Plural), "читаете".into()),
                ((Person::Third, Number::Plural), "читают".into()),
            ]
            .into_iter()
            .collect(),
            imperative_sg: "читай".into(),
            imperative_pl: "читайте".into(),
            past_masc: "читал".into(),
        },
        // I спряжение: писать (to write)
        RussianVerbParadigm {
            infinitive: "писать".into(),
            class: ConjugationClass::First,
            present: [
                ((Person::First, Number::Singular), "пишу".into()),
                ((Person::Second, Number::Singular), "пишешь".into()),
                ((Person::Third, Number::Singular), "пишет".into()),
                ((Person::First, Number::Plural), "пишем".into()),
                ((Person::Second, Number::Plural), "пишете".into()),
                ((Person::Third, Number::Plural), "пишут".into()),
            ]
            .into_iter()
            .collect(),
            imperative_sg: "пиши".into(),
            imperative_pl: "пишите".into(),
            past_masc: "писал".into(),
        },
        // II спряжение: говорить (to speak)
        RussianVerbParadigm {
            infinitive: "говорить".into(),
            class: ConjugationClass::Second,
            present: [
                ((Person::First, Number::Singular), "говорю".into()),
                ((Person::Second, Number::Singular), "говоришь".into()),
                ((Person::Third, Number::Singular), "говорит".into()),
                ((Person::First, Number::Plural), "говорим".into()),
                ((Person::Second, Number::Plural), "говорите".into()),
                ((Person::Third, Number::Plural), "говорят".into()),
            ]
            .into_iter()
            .collect(),
            imperative_sg: "говори".into(),
            imperative_pl: "говорите".into(),
            past_masc: "говорил".into(),
        },
        // II спряжение: видеть (to see) — exception: -еть but II conj.
        RussianVerbParadigm {
            infinitive: "видеть".into(),
            class: ConjugationClass::Second,
            present: [
                ((Person::First, Number::Singular), "вижу".into()),
                ((Person::Second, Number::Singular), "видишь".into()),
                ((Person::Third, Number::Singular), "видит".into()),
                ((Person::First, Number::Plural), "видим".into()),
                ((Person::Second, Number::Plural), "видите".into()),
                ((Person::Third, Number::Plural), "видят".into()),
            ]
            .into_iter()
            .collect(),
            imperative_sg: "смотри".into(), // видеть has suppletive imperative
            imperative_pl: "смотрите".into(),
            past_masc: "видел".into(),
        },
        // Разноспрягаемый: хотеть (to want)
        RussianVerbParadigm {
            infinitive: "хотеть".into(),
            class: ConjugationClass::Mixed,
            present: [
                // Singular: I conjugation pattern
                ((Person::First, Number::Singular), "хочу".into()),
                ((Person::Second, Number::Singular), "хочешь".into()),
                ((Person::Third, Number::Singular), "хочет".into()),
                // Plural: II conjugation pattern
                ((Person::First, Number::Plural), "хотим".into()),
                ((Person::Second, Number::Plural), "хотите".into()),
                ((Person::Third, Number::Plural), "хотят".into()),
            ]
            .into_iter()
            .collect(),
            imperative_sg: "хоти".into(), // rare, usually avoided
            imperative_pl: "хотите".into(),
            past_masc: "хотел".into(),
        },
        // Разноспрягаемый: бежать (to run)
        RussianVerbParadigm {
            infinitive: "бежать".into(),
            class: ConjugationClass::Mixed,
            present: [
                ((Person::First, Number::Singular), "бегу".into()),
                ((Person::Second, Number::Singular), "бежишь".into()),
                ((Person::Third, Number::Singular), "бежит".into()),
                ((Person::First, Number::Plural), "бежим".into()),
                ((Person::Second, Number::Plural), "бежите".into()),
                // 3rd plural: I conjugation!
                ((Person::Third, Number::Plural), "бегут".into()),
            ]
            .into_iter()
            .collect(),
            imperative_sg: "беги".into(),
            imperative_pl: "бегите".into(),
            past_masc: "бежал".into(),
        },
        // Особый: есть (to eat)
        RussianVerbParadigm {
            infinitive: "есть".into(),
            class: ConjugationClass::Irregular,
            present: [
                ((Person::First, Number::Singular), "ем".into()),
                ((Person::Second, Number::Singular), "ешь".into()),
                ((Person::Third, Number::Singular), "ест".into()),
                ((Person::First, Number::Plural), "едим".into()),
                ((Person::Second, Number::Plural), "едите".into()),
                ((Person::Third, Number::Plural), "едят".into()),
            ]
            .into_iter()
            .collect(),
            imperative_sg: "ешь".into(),
            imperative_pl: "ешьте".into(),
            past_masc: "ел".into(),
        },
        // Особый: дать (to give)
        RussianVerbParadigm {
            infinitive: "дать".into(),
            class: ConjugationClass::Irregular,
            present: [
                ((Person::First, Number::Singular), "дам".into()),
                ((Person::Second, Number::Singular), "дашь".into()),
                ((Person::Third, Number::Singular), "даст".into()),
                ((Person::First, Number::Plural), "дадим".into()),
                ((Person::Second, Number::Plural), "дадите".into()),
                ((Person::Third, Number::Plural), "дадут".into()),
            ]
            .into_iter()
            .collect(),
            imperative_sg: "дай".into(),
            imperative_pl: "дайте".into(),
            past_masc: "дал".into(),
        },
    ]
}

// ═══════════════════════════════════════════════════════════════════
// Problem 29: Mixed Conjugation as Coproduct
// ═══════════════════════════════════════════════════════════════════

/// Check if a verb's paradigm mixes endings from both conjugation classes.
///
/// Returns (count_first, count_second) — the number of forms from each class.
pub fn classify_mixed_endings(verb: &RussianVerbParadigm) -> (usize, usize) {
    let first_endings = endings_first();
    let second_endings = endings_second();

    let (count_first, count_second) =
        verb.present
            .iter()
            .fold((0usize, 0usize), |(f, s), (key, form)| {
                let matches_first = first_endings
                    .get(key)
                    .map(|e| e.split('/').any(|ending| form.ends_with(ending)))
                    .unwrap_or(false);
                let matches_second = second_endings
                    .get(key)
                    .map(|e| e.split('/').any(|ending| form.ends_with(ending)))
                    .unwrap_or(false);
                (f + matches_first as usize, s + matches_second as usize)
            });

    (count_first, count_second)
}

/// Verify that "хотеть" has singular from I and plural from II.
pub fn verify_khotet_coproduct() -> bool {
    let paradigms = standard_paradigms();
    let khotet = paradigms.iter().find(|p| p.infinitive == "хотеть");
    khotet
        .map(|v| {
            // Singular 2nd/3rd should have -ешь/-ет (I conj.)
            let sg2 = v
                .present
                .get(&(Person::Second, Number::Singular))
                .map(|f| f.ends_with("ешь"))
                .unwrap_or(false);
            // Plural 3rd should have -ят (II conj.)
            let pl3 = v
                .present
                .get(&(Person::Third, Number::Plural))
                .map(|f| f.ends_with("ят"))
                .unwrap_or(false);
            sg2 && pl3
        })
        .unwrap_or(false)
}

// ═══════════════════════════════════════════════════════════════════
// Problem 30: Imperative Mood Morphism
// ═══════════════════════════════════════════════════════════════════

/// Generate the expected imperative from a verb's present stem.
///
/// Pedagogical rules (simplified):
///   1. Take the 3rd person plural present: они чита-ют → stem "читай"
///   2. If stem ends in vowel: add -й/-йте (читай/читайте)
///   3. If stem ends in consonant + stressed: add -и/-ите (говори/говорите)
///   4. If stem ends in consonant + unstressed: add -ь/-ьте (встань/встаньте)
pub fn imperative_formation_note() -> &'static str {
    "Повелительное наклонение образуется от основы настоящего времени:\n\
     • основа на гласный → -й/-йте: читают → читай/читайте\n\
     • основа на согласный (ударение на окончании) → -и/-ите: говорят → говори/говорите\n\
     • основа на согласный (ударение на основе) → -ь/-ьте: встанут → встань/встаньте"
}

/// Build the conjugation pedagogy report.
pub fn russian_conjugation_report() -> String {
    let paradigms = standard_paradigms();

    let mut r = String::new();
    r.push_str("═══════════════════════════════════════════════════════════════════\n");
    r.push_str("   РУССКОЕ СПРЯЖЕНИЕ КАК КАТЕГОРНЫЙ ФУНКТОР (L034_8)\n");
    r.push_str("═══════════════════════════════════════════════════════════════════\n\n");

    r.push_str("ЗАДАЧА 28: КЛАССИФИКАЦИЯ СПРЯЖЕНИЙ\n");
    r.push_str("─────────────────────────────────────────────────────────────────\n");
    paradigms.iter().for_each(|v| {
        let class_ru = match v.class {
            ConjugationClass::First => "I спряжение",
            ConjugationClass::Second => "II спряжение",
            ConjugationClass::Mixed => "разноспрягаемый",
            ConjugationClass::Irregular => "особый",
        };
        let detected = classify_conjugation(&v.infinitive);
        let status = match detected == v.class {
            true => "✓",
            false => "✗",
        };
        r.push_str(&format!("  {} {} — {}\n", status, v.infinitive, class_ru));
        // Show a few forms
        r.push_str(&format!(
            "    я {}, ты {}, они {}\n",
            v.present
                .get(&(Person::First, Number::Singular))
                .unwrap_or(&"?".into()),
            v.present
                .get(&(Person::Second, Number::Singular))
                .unwrap_or(&"?".into()),
            v.present
                .get(&(Person::Third, Number::Plural))
                .unwrap_or(&"?".into()),
        ));
    });

    r.push_str("\nЗАДАЧА 29: РАЗНОСПРЯГАЕМЫЕ ГЛАГОЛЫ (КОПРОИЗВЕДЕНИЕ)\n");
    r.push_str("─────────────────────────────────────────────────────────────────\n");
    r.push_str("  «Хотеть» — копроизведение I и II спряжений:\n");
    r.push_str("    Ед.ч.: хочу, хочешь, хочет  (I спряжение: -ешь, -ет)\n");
    r.push_str("    Мн.ч.: хотим, хотите, хотят  (II спряжение: -им, -ите, -ят)\n");
    r.push_str(&format!(
        "    Верификация: {}\n",
        match verify_khotet_coproduct() {
            true => "✓ корректно",
            false => "✗ ошибка",
        }
    ));

    r.push_str("\nЗАДАЧА 30: ПОВЕЛИТЕЛЬНОЕ НАКЛОНЕНИЕ\n");
    r.push_str("─────────────────────────────────────────────────────────────────\n");
    r.push_str(imperative_formation_note());
    r.push_str("\n\n  Примеры:\n");
    paradigms.iter().for_each(|v| {
        r.push_str(&format!(
            "    {} → {}/{}\n",
            v.infinitive, v.imperative_sg, v.imperative_pl
        ));
    });

    r.push_str("\n  МНЕМОНИЧЕСКОЕ ПРАВИЛО (для студентов):\n");
    r.push_str("  ═══════════════════════════════════════════════════════════\n");
    r.push_str("  «Гнать, держать, смотреть и видеть,\n");
    r.push_str("   Дышать, слышать, ненавидеть,\n");
    r.push_str("   И обидеть, и вертеть,\n");
    r.push_str("   И зависеть, и терпеть —\n");
    r.push_str("   Вы запомните, друзья:\n");
    r.push_str("   Спряженье их второе, а не первое!»\n");
    r.push_str("  ═══════════════════════════════════════════════════════════\n");

    r.push_str("\n═══════════════════════════════════════════════════════════════════\n");
    r
}

#[cfg(test)]
mod tests {
    use super::*;

    // ═══ Problem 28: Conjugation Classification ═══

    #[test]
    fn test_classify_first_conjugation() {
        assert_eq!(classify_conjugation("читать"), ConjugationClass::First);
        assert_eq!(classify_conjugation("писать"), ConjugationClass::First);
        assert_eq!(classify_conjugation("думать"), ConjugationClass::First);
        assert_eq!(classify_conjugation("знать"), ConjugationClass::First);
    }

    #[test]
    fn test_classify_second_conjugation() {
        assert_eq!(classify_conjugation("говорить"), ConjugationClass::Second);
        assert_eq!(classify_conjugation("любить"), ConjugationClass::Second);
        assert_eq!(classify_conjugation("учить"), ConjugationClass::Second);
    }

    #[test]
    fn test_classify_second_exceptions() {
        // 4 verbs in -ать that are II conjugation
        assert_eq!(
            classify_conjugation("гнать"),
            ConjugationClass::Second,
            "гнать is II conjugation (exception)"
        );
        assert_eq!(
            classify_conjugation("слышать"),
            ConjugationClass::Second,
            "слышать is II conjugation (exception)"
        );

        // 7 verbs in -еть that are II conjugation
        assert_eq!(
            classify_conjugation("видеть"),
            ConjugationClass::Second,
            "видеть is II conjugation (exception)"
        );
        assert_eq!(
            classify_conjugation("смотреть"),
            ConjugationClass::Second,
            "смотреть is II conjugation (exception)"
        );
    }

    #[test]
    fn test_classify_first_exceptions_in_ить() {
        // брить, стелить — exceptions to the -ить → II rule
        assert_eq!(
            classify_conjugation("брить"),
            ConjugationClass::First,
            "брить is I conjugation (exception to -ить)"
        );
        assert_eq!(
            classify_conjugation("стелить"),
            ConjugationClass::First,
            "стелить is I conjugation (exception to -ить)"
        );
    }

    #[test]
    fn test_classify_mixed() {
        assert_eq!(classify_conjugation("хотеть"), ConjugationClass::Mixed);
        assert_eq!(classify_conjugation("бежать"), ConjugationClass::Mixed);
    }

    #[test]
    fn test_classify_irregular() {
        assert_eq!(classify_conjugation("есть"), ConjugationClass::Irregular);
        assert_eq!(classify_conjugation("дать"), ConjugationClass::Irregular);
    }

    #[test]
    fn test_all_paradigms_match_classification() {
        let paradigms = standard_paradigms();
        paradigms.iter().for_each(|v| {
            let detected = classify_conjugation(&v.infinitive);
            assert_eq!(
                detected, v.class,
                "«{}» should be {:?}, got {:?}",
                v.infinitive, v.class, detected
            );
        });
    }

    // ═══ Problem 29: Mixed (Coproduct) ═══

    #[test]
    fn test_khotet_coproduct() {
        assert!(
            verify_khotet_coproduct(),
            "хотеть should show I-conj singular and II-conj plural"
        );
    }

    #[test]
    fn test_paradigm_completeness() {
        let paradigms = standard_paradigms();
        paradigms.iter().for_each(|v| {
            assert_eq!(
                v.present.len(),
                6,
                "Verb {} should have 6 present tense forms (3 persons × 2 numbers)",
                v.infinitive
            );
        });
    }

    // ═══ Problem 30: Imperative ═══

    #[test]
    fn test_imperative_forms() {
        let paradigms = standard_paradigms();

        let chitat = paradigms.iter().find(|v| v.infinitive == "читать").unwrap();
        assert_eq!(chitat.imperative_sg, "читай");
        assert_eq!(chitat.imperative_pl, "читайте");

        let govorit = paradigms
            .iter()
            .find(|v| v.infinitive == "говорить")
            .unwrap();
        assert_eq!(govorit.imperative_sg, "говори");
        assert_eq!(govorit.imperative_pl, "говорите");

        let dat = paradigms.iter().find(|v| v.infinitive == "дать").unwrap();
        assert_eq!(dat.imperative_sg, "дай");
        assert_eq!(dat.imperative_pl, "дайте");
    }

    #[test]
    fn test_report_contains_mnemonic() {
        let report = russian_conjugation_report();
        assert!(
            report.contains("Гнать, держать, смотреть и видеть"),
            "Report should contain the mnemonic verse for II conjugation exceptions"
        );
    }
}

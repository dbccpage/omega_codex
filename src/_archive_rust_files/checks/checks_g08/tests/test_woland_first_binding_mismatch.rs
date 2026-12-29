//! Finite mirror of the two ordered diagnostics in Woland's verdict rule.

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Field {
    Checker,
    Command,
    Task,
    Source,
}

#[derive(Clone, Copy)]
struct Binding {
    checker: u8,
    command: &'static [&'static str],
    task: u8,
    source: Option<&'static str>,
}

fn acceptance(action: Binding, current: Binding) -> Option<Field> {
    if action.checker != current.checker {
        Some(Field::Checker)
    } else if action.command != current.command {
        Some(Field::Command)
    } else if action.source.unwrap_or("") != current.source.unwrap_or("") {
        Some(Field::Source)
    } else {
        None
    }
}

fn receipt(action: Binding, observed: Binding) -> Option<Field> {
    if action.checker != observed.checker {
        Some(Field::Checker)
    } else if action.command != observed.command {
        Some(Field::Command)
    } else if action.task != observed.task {
        Some(Field::Task)
    } else if !action.source.unwrap_or("").is_empty() && action.source != observed.source {
        Some(Field::Source)
    } else {
        None
    }
}

const BOUND: Binding = Binding {
    checker: 1,
    command: &["a", "b"],
    task: 3,
    source: Some("pin"),
};

fn fixture(mask: u8, source: Option<&'static str>) -> Binding {
    Binding {
        checker: if mask & 1 == 0 { 1 } else { 2 },
        command: if mask & 2 == 0 {
            &["a", "b"]
        } else {
            &["b", "a"]
        },
        task: if mask & 4 == 0 { 3 } else { 4 },
        source,
    }
}

const SOURCES: [Option<&str>; 4] = [None, Some(""), Some("pin"), Some("different")];

fn acceptance_source_differs(expected: usize, actual: usize) -> bool {
    const RANKS: [usize; 4] = [0, 0, 1, 2];
    RANKS[expected] != RANKS[actual]
}

#[test]
fn acceptance_checks_all_128_combinations() {
    let first = [
        None,
        Some(Field::Checker),
        Some(Field::Command),
        Some(Field::Checker),
        Some(Field::Source),
        Some(Field::Checker),
        Some(Field::Command),
        Some(Field::Checker),
    ];
    for (i, expected) in SOURCES.into_iter().enumerate() {
        for (j, actual) in SOURCES.into_iter().enumerate() {
            for mask in 0..8 {
                let index = (mask & 3) as usize + 4 * usize::from(acceptance_source_differs(i, j));
                assert_eq!(
                    acceptance(
                        Binding {
                            source: expected,
                            ..BOUND
                        },
                        fixture(mask, actual)
                    ),
                    first[index],
                    "{i}, {j}, {mask}"
                );
            }
        }
    }
}

#[test]
fn receipt_checks_all_128_combinations() {
    let order = [Field::Checker, Field::Command, Field::Task, Field::Source];
    for (i, expected) in SOURCES.into_iter().enumerate() {
        for (j, actual) in SOURCES.into_iter().enumerate() {
            for mask in 0..8 {
                let source_bit = u8::from(i >= 2 && i != j) << 3;
                let first = order
                    .get((mask | source_bit).trailing_zeros() as usize)
                    .copied();
                assert_eq!(
                    receipt(
                        Binding {
                            source: expected,
                            ..BOUND
                        },
                        fixture(mask, actual)
                    ),
                    first,
                    "{i}, {j}, {mask}"
                );
            }
        }
    }
}

#[test]
fn acceptance_and_receipt_source_rules_are_distinct() {
    for unbound in [None, Some("")] {
        let action = Binding {
            source: unbound,
            ..BOUND
        };
        assert_eq!(acceptance(action, BOUND), Some(Field::Source));
        assert_eq!(receipt(action, BOUND), None);
        assert_eq!(receipt(BOUND, action), Some(Field::Source));
    }
}

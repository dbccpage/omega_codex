//! Finite replay of the standing-commitment runs at 19L57G1 217130a.
//! In round j the new label j pairs with earlier labels. The budget pays
//! outstanding demands after generation, including demands from this round.
#[derive(Clone, Copy, Debug)]
enum Commitment {
    Total,
    SharedParity,
    Adjacent,
    Empty,
    Bounded,
}

impl Commitment {
    fn generates(self, new: usize, old: usize) -> bool {
        match self {
            Self::Total => new != old,
            Self::SharedParity => new != old && new % 2 == old % 2,
            Self::Adjacent => new.abs_diff(old) == 1,
            Self::Empty => false,
            Self::Bounded => new != old && new < 4 && old < 4,
        }
    }

    fn generation(self, rounds: usize) -> Vec<usize> {
        (0..rounds)
            .map(|new| (0..new).filter(|&old| self.generates(new, old)).count())
            .collect()
    }
}

fn final_backlog(generation: &[usize], budget: usize) -> usize {
    generation.iter().fold(0, |backlog, &added| {
        (backlog + added).saturating_sub(budget)
    })
}

fn least_clearing_budget(generation: &[usize]) -> usize {
    (0..=generation.len())
        .find(|&budget| final_backlog(generation, budget) == 0)
        .expect("one new label creates at most one demand per earlier label")
}

fn main() {
    use Commitment::*;
    for rounds in [8, 12, 16, 24, 32, 40, 48] {
        let frozen = [(Total, 23), (SharedParity, 11), (Adjacent, 1), (Empty, 0)];
        for (commitment, threshold_at_24) in frozen {
            let generation = commitment.generation(rounds);
            let least = least_clearing_budget(&generation);
            assert_eq!(
                Some(&least),
                generation.iter().max(),
                "{commitment:?} at {rounds}"
            );
            if rounds == 24 {
                assert_eq!(least, threshold_at_24, "{commitment:?}");
            }
        }
        let bounded = Bounded.generation(rounds);
        assert_eq!(&bounded[..4], &[0, 1, 2, 3]);
        assert!(bounded[4..].iter().all(|&n| n == 0));
        assert_eq!(least_clearing_budget(&bounded), 1);
    }
    for (rounds, expected) in [(24, 253), (48, 1081)] {
        assert_eq!(final_backlog(&Total.generation(rounds), 1), expected);
    }
    for rounds in [24, 48, 96] {
        assert_eq!(final_backlog(&Bounded.generation(rounds), 1), 0);
    }
    println!("28 frozen threshold comparisons, seven bounded counterexamples and five budget-one checkpoints passed");
}

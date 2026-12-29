//! Filled-mark swap and record on one list. Standard library only.
//! Pin: github.com/dbccpage/H3V7N5QF commit e38945d146faaa2c60dcae96cb6b6c6c5123bf38.
//! Reading C-I3 is not rechecked here.

pub fn swap01(x: usize) -> usize {
    if x == 0 {
        1
    } else if x == 1 {
        0
    } else {
        x
    }
}

pub fn map_marks(marks: &[bool]) -> Vec<bool> {
    (0..marks.len()).map(|i| marks[swap01(i)]).collect()
}

pub fn filled_count(marks: &[bool]) -> usize {
    marks.iter().filter(|b| **b).count()
}

pub fn record_of(n: u32, atoms: &[(bool, u32, u32)]) -> (u32, u32, u32) {
    let r_count = atoms.iter().filter(|a| a.0).count() as u32;
    let s_count = atoms.iter().filter(|a| !a.0).count() as u32;
    (n, r_count, s_count)
}

fn loop_excess(atoms: &[(bool, u32, u32)], x: u32) -> i32 {
    let r = atoms.iter().filter(|a| a.0 && a.1 == x && a.2 == x).count() as i32;
    let s = atoms.iter().filter(|a| !a.0 && a.1 == x && a.2 == x).count() as i32;
    r - s
}

pub fn balance_bit(marks: &[bool], atoms: &[(bool, u32, u32)], x: usize) -> bool {
    marks.get(x).copied().unwrap_or(false) && loop_excess(atoms, x as u32) == 0
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn map_record_rename_and_swap_on_one_list() {
        let one = [true, false];
        let renamed = map_marks(&one);
        assert_eq!(renamed, vec![false, true]);
        assert!(one[0]);
        assert_eq!(swap01(0), 1);
        assert_eq!(renamed[swap01(0)], one[0]);
        assert_eq!(renamed[0], one[swap01(0)]);
        assert_eq!(renamed[1], one[swap01(1)]);
        assert_eq!(filled_count(&renamed), filled_count(&one));
        assert_eq!(filled_count(&one), 1);
        assert_eq!(renamed.len(), one.len());

        let twice = map_marks(&renamed);
        assert_eq!(twice, one.to_vec());
        assert_eq!(swap01(swap01(0)), 0);
        assert_eq!(swap01(swap01(1)), 1);
        assert_eq!(balance_bit(&renamed, &[], swap01(0)), balance_bit(&one, &[], 0));
        assert_eq!(balance_bit(&renamed, &[], swap01(1)), balance_bit(&one, &[], 1));
        assert!(balance_bit(&one, &[], 0));
        assert!(!balance_bit(&one, &[], 1));

        let r = true;
        let loop_a = [(r, 0, 0)];
        let pair_a = [(r, 0, 1)];
        assert_eq!(record_of(2, &loop_a), (2, 1, 0));
        assert_eq!(record_of(2, &pair_a), (2, 1, 0));
        let marks_loop = [true, false];
        let marks_pair = [true, true];
        assert!(!balance_bit(&marks_loop, &loop_a, 0));
        assert!(!balance_bit(&marks_loop, &loop_a, 1));
        assert!(balance_bit(&marks_pair, &pair_a, 0));
        assert!(balance_bit(&marks_pair, &pair_a, 1));
    }
}

//! TFQ-1185: in the increasing occupation ordering on 6 modes, the sign of the hop
//! c_target^dagger c_source on every occupation bitmask equals the product of the Jordan-Wigner
//! parities of the annihilation step and the creation step; checked over all 2^6 masks and all
//! ordered mode pairs. Replaces the retired Python check of exact_models.hop_sign.
use tfqm_fsp::fock::{car_hop, jordan_wigner_hop_sign, FockState, Spin};

const MODES: usize = 6;

/// (-1)^(number of occupied modes strictly below `mode`).
fn parity_below(mask: u32, mode: usize) -> i64 {
    if (mask & ((1u32 << mode) - 1)).count_ones() % 2 == 1 { -1 } else { 1 }
}

#[test]
fn hop_sign_is_the_product_of_the_two_car_parities_on_six_modes() {
    let mut checked = 0;
    for mask in 0u32..(1 << MODES) {
        for source in 0..MODES {
            for target in 0..MODES {
                let state = FockState::new(mask, 0);
                let hop = car_hop(state, source, target, Spin::Up);
                let occupied = mask & (1 << source) != 0;
                let free_after = (mask ^ (1 << source)) & (1 << target) == 0;
                if !occupied || !free_after {
                    assert_eq!(hop, None, "mask {mask:06b} {source}->{target}");
                    continue;
                }
                let middle = mask ^ (1 << source);
                let expected = parity_below(mask, source) * parity_below(middle, target);
                let (sign, out) = hop.unwrap();
                assert_eq!(sign, expected, "mask {mask:06b} {source}->{target}");
                assert_eq!(out, FockState::new(middle | (1 << target), 0));
                // For a genuine hop the product equals the parity of the modes strictly between.
                if source != target {
                    assert_eq!(sign, jordan_wigner_hop_sign(middle, source, target));
                }
                checked += 1;
            }
        }
    }
    // Ordered pairs with the source occupied and the target free after it is emptied.
    assert_eq!(checked, (0..(1u32 << MODES)).map(|m| { let k = m.count_ones() as usize; k * (MODES - k) + k }).sum::<usize>());
}

mod mub;
mod wdp;

fn main() {
    wdp::exact_priced_queries_replay_and_reject_a_changed_value();
    println!("PASS exact_priced_queries_replay_and_reject_a_changed_value");
    wdp::overlapping_closed_intervals_keep_the_endpoint_signature();
    println!("PASS overlapping_closed_intervals_keep_the_endpoint_signature");
    wdp::source25_partitions_cover_and_clipped_reports_round_trip();
    println!("PASS source25_partitions_cover_and_clipped_reports_round_trip");
    wdp::repair_quotient_norm_six_does_not_determine_the_cokernel_dimension();
    println!("PASS repair_quotient_norm_six_does_not_determine_the_cokernel_dimension");
    wdp::vector_cycle_and_column_norm_replay_the_named_inputs();
    println!("PASS vector_cycle_and_column_norm_replay_the_named_inputs");
    wdp::v6_cyclotomic_rows_match_the_domination_census();
    println!("PASS v6_cyclotomic_rows_match_the_domination_census");
    wdp::open_ising_chain_has_the_factored_characteristic_polynomial();
    println!("PASS open_ising_chain_has_the_factored_characteristic_polynomial");
    wdp::cycle_loads_and_harmonic_selection_use_the_exact_owners();
    println!("PASS cycle_loads_and_harmonic_selection_use_the_exact_owners");
    mub::taylor_remainders_use_the_two_frequency_derivative_bounds();
    println!("PASS taylor_remainders_use_the_two_frequency_derivative_bounds");
    mub::synthetic_hyper_gramians_replay_the_psd_witness_against_the_input();
    println!("PASS synthetic_hyper_gramians_replay_the_psd_witness_against_the_input");
}

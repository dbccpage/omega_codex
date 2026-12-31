import Gln.GaussianModel.RankTwo.MainComponent.Pencil.HallCondition
import Gln.GaussianModel.RankTwo.MainComponent.Lines.Defs
import Gln.GaussianModel.RankTwo.MainComponent.Basic.Multiplication
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Mean

noncomputable section
namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Filter Topology Column

variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {𝓢 : Surface K P} {𝒰 : Ultrafilter I} [Rows 𝓢 𝒰]

theorem Column.determined {N : Fam K P I} {a b Θ} (h : 𝓢.Rect 𝒰 N.familySample a b) (p : 0 ≤ Θ) : 𝓢.grids.swap.Determined 𝒰 N N.lat Θ (Θ + a) := by
  simpa using Rows.columns h (Surface.has_zero le_rfl) le_rfl p

theorem Column.large {X : I → Samp K P} {A n} (h : 𝓢.Rect 𝒰 X A 0) (A0 : 0 < A) (n0 : 0 < n) : ∀ᶠ i in 𝒰, n * 𝓢.w (X i).rank ≤ (X i).size := by
  obtain ⟨V, T, cT, -, oV, -, rfl⟩ := Fam.exists_fresh X fun _ => Set.countable_empty
  obtain ⟨N, S, cS, dj, oN, -, e⟩ := Fam.exists_fresh V.familySample cT
  replace dj (i) : Disjoint (S i) (T i) := Set.subset_compl_iff_disjoint_right.1 (dj i)
  have hN := e ▸ h
  by_contra small
  have det (j : ℕ) : 𝓢.grids.swap.Determined 𝒰 N N.lat 1 (1 + A - j * (A / 2 / n)) := by
    induction j with
    | zero => simpa using determined hN zero_le_one
    | succ j ih =>
      refine determined_iff.2 fun ε ε0 => ?_
      filter_upwards [Ultrafilter.eventually_not.2 small, hall_condition (w := A / 2 / n) ih hN.toEven h cS cT oN oV dj zero_le_one n0 (by positivity)
        (by field_simp; simp) ε ε0] with i small hall
      filter_upwards [hall, 𝓢.grids.off (cT i)] with C hall off c s heavy
      obtain ⟨u, -, hall⟩ := hall c s (by push_cast at heavy; linarith)
      have o (ω) := lies_column (Θ := 1) oN (dj i) off ω c s
      refine hall _ (fun _ => le_rfl) o fun ω Y _ w oY => ?_
      have a := Lies.apart (oV.lies i) (o ω) disjoint_compl_right; have b := Lies.apart (oV.lies i) oY disjoint_compl_right
      refine (len_mono_right _ le_sup_left (Within.rfl.smul w a b b)).trans ?_
      rw [len_smul_right _ _ _ w a b]
      exact mul_le_mul_of_nonneg_right (by simpa [Fam.lat, Fam.familySample] using le_of_not_ge small) (len_nonneg ..)
  obtain ⟨j, big⟩ := exists_nat_ge ((1 + A) / (A / 2 / n))
  rw [div_le_iff₀ (by positivity)] at big
  obtain ⟨i, det, fills⟩ := ((determined_iff.1 (det j) (A / 8) (by positivity)).and (hN.fills (min (A / 4) (1 / 2)) (by positivity))).exists
  obtain ⟨C, det, fills, ⟨fine, -⟩, long, wide⟩ := (det.and ((fills_column fills).and ((𝓢.grids.fine (η := A / 4) (by positivity)).and (𝓢.grids.long A)))).exists
  have e0 := C.ρ.pos; have u0 := mul_pos C.pos (hN.rank_pos i)
  obtain ⟨c, -⟩ := card_pos.1 (Nat.cast_pos.1 (pos_of_mul_pos_left (A0.trans_le wide) C.γ.pos.le))
  obtain ⟨p, lo, hi⟩ := exists_round fine (half_pos A0).le
  unfold Axis.mass at long fills det
  obtain ⟨t, -, rfl⟩ := exists_subset_card_eq (s := (univ : Finset C.ρ)) (n := p) (Nat.cast_le.1 (le_of_mul_le_mul_right (by linarith) e0))
  replace det := det c ∅ (by simpa)
  replace fills := (fills c t (by linarith [min_le_left (A / 4) (1 / 2)])).trans <| 𝓢.grids.mean.mono
    (fun ω => len_mono_right _ (van_mono (fun _ => le_rfl) (subset_univ t)) ((lat_within_ball ..).trans_le (ball_le_van ..)))
    (bdd_len_van (fun _ => lat_le_ball _) ..) (bdd_len_van (fun _ => lat_le_ball _) ..)
  simp only [van.eq_1 _ _ ∅, inf_empty, inf_top_eq] at det
  grw [← fills, min_le_right] at det
  nlinarith [mul_le_mul_of_nonneg_right lo u0.le, mul_pos A0 u0]

instance [Unbounded (𝒰 : Filter I)] : Pencils 𝓢 𝒰 where
  exists_pencil {N V S a b A n w} hN hV cS oN oV n0 w0 lt := by
    have this (i) : ∃ T : Set Site, T.Countable ∧ Disjoint (S i) T ∧ On T (V.source i) ∧ ∀ z, On T (V.kernel i z) :=
      let ⟨T, c, o, o'⟩ := exists_common_sites (V.source i) (V.kernel i)
      ⟨T \ S i, c.mono Set.sdiff_subset, Set.disjoint_sdiff_right, On.inter o (oV.source i), fun z => On.inter (o' z) (oV.kernel i z)⟩
    choose T cT dj o o' using this
    obtain ⟨δ, δ0, lim, -⟩ := exists_slow_pos (l := (𝒰 : Filter I)) (p := fun _ _ => True) (by simp)
    have x0 (i) : 0 < min (n * 𝓢.w (V.familySample i).rank) (V.familySample i).size :=
      lt_min (mul_pos n0 (hV.rank_pos i)) ((hV.rank_pos i).trans_le (by simpa using 𝓢.w.mono (V.familySample i).rank_le_size))
    have this (i) : 𝓢.w.IsMeanExchangeable (V.ker i) := Samp.sampled_old_iff_old_inf.1 (hV.points_condition i)
    choose E Q β cQ dQ oE le rE bβ small hall using fun i => exists_hall_mean 𝓢.w (V.ker i) (o i) (fun z => Class.inf _ (o i) (o' i z)) (cT i) (cS i)
      (x0 i).le (by simp [Fam.familySample]) (mul_pos (δ0 i) (mul_pos (x0 i) (hN.rank_pos i)))
    simp only [← rE] at x0 small hall
    have offE (i) : On (S i)ᶜ (E i) := by sites [oE i, dQ i, dj i]
    replace rE : ∀ᶠ i in 𝒰, rk (E i) = n * 𝓢.w (V.familySample i).rank := (large hV (lt.trans' (by positivity)) n0).mono fun i h => by rw [rE, min_eq_left h]
    refine ⟨E, ⟨le, offE, x0, rE⟩, fun Θ Θ0 ε ε0 => ?_⟩
    filter_upwards [rE, hall_condition (determined hN Θ0) hN.toEven hV cS cT oN ⟨o, o'⟩ dj Θ0 n0 w0 lt _ (half_pos ε0),
      (lim.const_mul (Θ * (A + w + 1))).eventually_le_const (v := _) (u := ε / 2) (by simpa)] with i rE cond tiny
    refine eventually_map.2 ?_
    filter_upwards [cond, 𝓢.grids.off ((cT i).union (cQ i)), 𝓢.grids.law] with C cond off law c s heavy
    obtain ⟨u, light, cond⟩ := cond c s (by rw [add_sub_assoc]; exact heavy)
    have dS : Disjoint (S i) (T i ∪ Q i) := Set.disjoint_union_right.2 ⟨dj i, (Set.disjoint_union_left.1 (dQ i)).2⟩
    have this (ω) : ∃ Y, IsHallMin (T i) (V.lat i) (rk (E i)) (N.lat i ⊓ van (col C (N.ker i) ω c) Θ s)
        (van (fun r => col C (N.ker i) ω c r ⊔ V.ker i (C.pt ω r c)) Θ u) Y ∧
        len ((N.times E).lat i ⊓ van (col C ((N * V).ker i) ω c) Θ univ ⊓ van (col C (N.ker i) ω c) Θ s) (van (col C (N.ker i) ω c) Θ univ) ≤
          rk (E i) * len Y (van (col C (N.ker i) ω c) Θ univ) + Θ * C.μ * ∑ r ∈ u, β i (C.pt ω r c) := by
      have oD := on_col oN dS off ω c
      have oX := lies_column (Θ := Θ) oN dS off ω c s
      have bX : N.lat i ⊓ van (col C (N.ker i) ω c) Θ s ≤ ball 0 := inf_le_of_left_le (lat_le_ball _)
      refine len_kernel_le (cT i) (o i) (oE i) oX (lies_van _ _ oD) bX (ball_le_van ..) (van_mono (fun _ => le_sup_left) (subset_univ u)) ?_
        (hall i u (C.pt ω · c) _ _ Θ C.μ Θ0 bX oX oD fun r => by rw [← (C.cone ω).exc_ker r c, col]; gcongr; simp)
      have := van_mono (Θ := Θ) (D := col C ((N * V).ker i) ω c) (D' := fun r => col C (N.ker i) ω c r ⊔ V.ker i (C.pt ω r c)) (fun r => by
        rw [col, col, sup_assoc]
        exact sup_le_sup_left ((inf_inf_sup (oN.source i) (oN.kernel i _) (oV.source i) (oV.kernel i _)).ge.trans inf_le_right) _) (subset_univ u)
      simp only [Fam.lat, Fam.times_source, ← lat_inf_sub]; clear * - this; order
    choose Y min bound using this
    replace cond := cond Y (min · |>.le) (min · |>.off) fun ω => rE ▸ (min ω).hasRatio
    replace bound := 𝓢.grids.mean.mono bound (bdd_len_van (fun _ => inf_le_of_left_le (inf_le_of_left_le (lat_le_ball _))) ..)
      (.add (.mul (.const _) (bdd_len_van (fun ω => (min ω).le.trans (inf_le_of_left_le (lat_le_ball _))) ..)) (.mul (.const _) (.sum _ fun _ => (bβ i).comp _)))
    simp only [Weight.map_add, Weight.const_mul, Weight.map_sum, law _ _ _ (bβ i), sum_const, nsmul_eq_mul] at bound
    have e0 := C.ρ.pos; have μ0 := C.pos; have N0 := hN.rank_pos i; have E0 := x0 i; have := δ0 i
    simp only [swap_van, mean_swap_len, Surface.rank_times x0 oN offE]
    grw [bound, small i]; rw [Axis.mass] at light
    linear_combination rk (E i) * cond + C.μ * (rk (E i) * 𝓢.w (N.familySample i).rank) * (Θ * δ i * light + tiny)

end RankTwoForms.Component

import Gln.GaussianModel.RankTwo.Points.Cuts.Yomdin
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.SampledSystems
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Length

namespace RankTwoForms.Samp
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} {X V : Samp K P} {d v θ Λ Λ' ν γ : ℝ}

theorem _root_.RankTwoForms.ValuedField.len_sup_sub_of_apart {S} {M J : K.Mod Unit} {B : K.Sub Unit} (m : Lies S M) (j : Lies S J) (b : On Sᶜ B) (v : M ≲ J) :
    len M (J ⊔ sub B) = exc ⊤ B * len M J := by
  have e := len_mul_right (lat B) (M ⊔ J) J
  have s := len_split (sub B) (le_sup_right : J ≤ M ⊔ J)
  rw [lat_mul, lat_mul, inf_comm, inf_comm _ J, len_inf_of_le inf_le_right, fibreRank_lat, len_sup] at e
  rw [e, len_sup_of_le le_sup_left, len_sup] at s
  rw [excess_of_ge₂ le_top]; simp; linarith

theorem exists_flat_near (X : Samp K P) (size : V.size = 1) (rank : ∀ z, V.rank z = v) (t : 0 < θ) (l0 : 0 ≤ Λ') (l : Λ' < Λ) (n0 : 0 ≤ ν) (v0 : 0 ≤ v) :
    ∃ Y, X.Iso Y ∧ (∀ s > 0, X.hullAt w θ Λ' ≤ Y.hullAt w s Λ') ∧
      (Y * V).hullAt w θ ν ≤ (X * V).hullAt w θ ν + ν * v * ((Λ * w X.rank - X.hullAt w θ Λ) / (Λ - Λ')) := by
  have l1 := l0.trans l.le
  obtain ⟨T, cT, -, b⟩ := exists_common_sites ⊤ V.kernel
  obtain ⟨N, A, S, cS, apart, n, a, i, rfl⟩ := X.exists_off cT
  have := HasLim.of_on cS a
  obtain ⟨J, m, j⟩ : ∃ J, w.IsLenMinimiser Λ' (lat N) (vanish (lat N) A fun _ => θ) J ∧ Lies S J :=
    ⟨_, w.isLenMinimiser Λ' (lat N) (vanish (lat N) A fun _ => θ),
      w.lies_lenMinimiser (M := lat N) (B := vanish (lat N) A fun _ => θ) Λ' cS (by sites) fun z => by have := a z; unfold vanish; sites⟩
  have le := m.le; have wi := m.within
  have sp : span J = N := by simpa using m.span_eq
  obtain ⟨e, o⟩ := exists_basis_off (M := J) (E := N) (by rw [freeRk_eq J, sp]) cT (by sites) (by sites)
  have mul (A : P → K.Sub Unit) [HasLim A] (a : ∀ z, On Tᶜ (A z)) : sampledSystem₂ N A * V = sampledSystem₂ N fun z => A z ⊔ V.kernel z := by
    simpa only [samp_top_kernel size, inf_top_eq] using sampled_mul_of_disjoint (N := N) disjoint_compl_left (by sites) a (On T).top b
  have iso := core_eq_bot (show J ≲ ball 0 by within) ▸ e.iso.symm
  have down := w.hullAt_down e
  rw [sp] at iso
  obtain ⟨R, r, iso, down⟩ : ∃ R, On Tᶜ R ∧ GraphIso R ⊥ N ⊥ N ∧ ∀ θ Λ (A : P → K.Sub Unit),
    w.hullAt θ Λ (lat N) (fun z => R.relImage (A z)) = w.hullAt θ Λ J A := ⟨_, Class.relSymm _ o, iso, by simpa using down⟩
  refine ⟨_, iso_sampled_relImage iso A, fun s p => by rw [hullAt_sampled, hullAt_sampled, down]; exact m.le_hullAt s, ?_⟩
  have same (z) : N ⊓ (R.relImage (A z) ⊔ V.kernel z) = R.relImage (A z ⊔ V.kernel z) := by
    have e := relImage_inf_pow iso (On.indep r (b z) disjoint_compl_left) ⊤
    rw [pow_unit, top_inf_eq, relImage_top, iso.target] at e
    rw [iso.relImage_sup (i z), e, inf_comm, sup_inf_assoc_of_le _ iso.relImage_le, inf_comm]
  have a' (z) := On.mono (a z) apart.subset_compl_left
  rw [mul _ fun z => Class.relImage _ r (a' z), mul _ a', hullAt_sampled, hullAt_sampled, hullAt_sampled, ← w.hullAt_inf_kernel θ ν (M := lat N) (N := N) inf_le_left,
    funext same, down, mean_rank_sampled]
  let D z := A z ⊔ V.kernel z
  let c := w.lenShare (fun z => J ⊔ sub (A z)) (lat N)
  have near : c / θ ≤ (Λ * w.share A N - w.hullAt θ Λ (lat N) A) / (Λ - Λ') := by
    have k := w.gain_le Λ A m.twist_le
    have z := m.gain_eq
    rw [← w.mul_deficitAt θ] at k z
    rw [w.deficitAt_eq θ Λ (lat N), span_lat] at k
    rw [div_le_div_iff₀ t (sub_pos.2 l)]; unfold Weight.gain at k z
    linarith [mul_nonneg t.le (w.deficitAt_nonneg θ Λ' (lat N) A)]
  have product : w.lenShare (fun z => J ⊔ sub (D z)) (lat N) ≤ v * c := by
    refine le_of_eq ((congr_arg w (funext fun z => ?_)).trans (w.const_mul ..))
    have := a z; have := b z
    rw [← rank z, Samp.rank, source_eq_top size]; simp only [D, Hom.map_sup, ← sup_assoc]
    exact len_sup_sub_of_apart (S := S) (by sites) (by sites) (by sites) (by within)
  obtain ⟨I, k, -⟩ := w.exists_isLenMinimiser ν (lat N) (vanish (lat N) D fun _ => θ)
  have le' := k.le; have wi' := k.within
  have split := w.gain_add ν D (le_sup_right : I ≤ J ⊔ I) (sup_le le le')
  have lower := (w.gain_sup_le ν D J I).trans (w.gain_le ν D (le_inf (twist_le J t.le) (((twist θ).mono le).trans k.twist_le)))
  have upper : w.gain ν D (lat N) (J ⊔ I) ≤ ν * (v * c) := by
    have add := w.lenShare_target_add D (le_sup_left : J ≤ J ⊔ I) (sup_le le le')
    have : 0 ≤ w.lenShare (fun z => J ⊔ sub (D z)) (J ⊔ I) := w.lenShare_nonneg _ _
    unfold Weight.gain; nlinarith [len_nonneg (lat N) (J ⊔ I)]
  rw [k.gain_eq, ← w.mul_deficitAt θ, w.deficitAt_eq θ ν (lat N), span_lat] at split
  rw [← w.mul_deficitAt θ, w.deficitAt_eq θ ν J, sp] at lower
  grw [← near]; refine le_of_mul_le_mul_left ?_ t
  rw [mul_add, show θ * (ν * v * (c / θ)) = ν * (v * c) by field_simp]; linarith

theorem Steady.yomdin (s : X.Steady w) (rank : ∀ z, V.rank z = v) (h : ∀ Y, X.Iso Y → (Y.map red).SampledCutSharesBounded w (V.map red) d (γ ^ 4))
    (low : (1 - γ ^ 3) * (d * ν) * w X.rank ≤ X.hullAt w θ (d * ν)) (high : (X * V).hull w (2 * ν) ≤ (1 + γ ^ 3) * ν * w (X * V).rank)
    (g : 0 < γ := by positivity) (d0 : 0 < d := by positivity) (n0 : 0 < ν := by positivity) (t : 0 < θ := by positivity) (v0 : 0 ≤ v := by positivity) :
    (1 - 11 * γ) * ν * w (X * V).rank ≤ (X * V).hullAt w θ ν := by
  have x0 : 0 ≤ w X.rank := w.share_nonneg ..
  have e : w (X * V).rank = w X.rank * v := by simp [rank_mul', rank]
  have p : 0 ≤ ν * w (X * V).rank := by rw [e]; positivity
  obtain large | small := le_or_gt 1 (11 * γ)
  · exact le_trans (by nlinarith) (w.hullAt_nonneg ..)
  have g2 : γ ^ 2 ≤ γ / 11 := by nlinarith
  obtain ⟨u, hu⟩ : ∃ u, u = 1 - γ ^ 2 / 2 := ⟨_, rfl⟩
  have u0 : 0 < u := by linarith
  have u1 : u < 1 := by nlinarith
  obtain ⟨Y, i, flat, near⟩ := X.exists_flat_near (w := w) (V := V) (Λ := d * ν) (Λ' := d * (u * ν)) (ν := u * ν) (by simpa using (h X (.refl X)).1) rank t
    (by positivity) (by nlinarith [mul_pos d0 n0]) (by positivity) v0
  have concave : u * X.hullAt w θ (d * ν) ≤ X.hullAt w θ (d * (u * ν)) := by
    simp only [hullAt, Weight.hullAt, ← mul_div_assoc, mul_left_comm d]; gcongr; exact w.mul_lenHull_le _ _ _ u1.le
  have main := (h Y i).yomdin (v := v) (ν := u * ν) (by simpa using rank)
    (le_trans (by
      grw [← concave, ← low, rank_map, ← i.rank_eq, show γ ^ 3 ≤ γ ^ 2 by nlinarith]; apply le_of_eq; ring) ((s.iso i).le_hull_fibre flat)) (by
      rw [← Samp.map_mul, rank_map, ← (i.mul_right V).rank_eq]
      refine (hull_map_le ..).trans (((i.mul_right V).hull_eq w).ge.trans (le_trans (w.hull_mono_left _ (by nlinarith) le_rfl) (high.trans ?_)))
      have : 1 + γ ^ 3 ≤ (1 + γ ^ 2) * u := by rw [hu]; nlinarith [sq_pos_of_pos g]
      linear_combination mul_le_mul_of_nonneg_right this p)
  rw [← Samp.map_mul, rank_map, ← (i.mul_right V).rank_eq] at main
  have error : (d * ν * w X.rank - X.hullAt w θ (d * ν)) / (d * ν - d * (u * ν)) ≤ 2 * γ * w X.rank := by
    rw [div_le_iff₀ (by nlinarith [mul_pos d0 n0]), hu]; linarith
  grw [error, (X * V).hullAt_mono w le_rfl (mul_le_of_le_one_left n0.le u1.le)] at near
  have := main.trans (((Y * V).hull_fibre_le_hullAt w θ _).trans near)
  rw [e] at this p ⊢
  linear_combination this + mul_le_mul_of_nonneg_right (show 1 - 11 * γ ≤ (1 - 10 * γ) * u by nlinarith) p

end RankTwoForms.Samp

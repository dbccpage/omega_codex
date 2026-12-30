import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Smoothing.FixedTerm
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.SectionDescent.Jets
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.CommonClass.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.Smoothing.VariationBound
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.Smoothing.SubsheafSumLevel

noncomputable section
namespace RankTwoForms.Hybrid.Smoothing
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Norms Lin.Sub Surf Filter Topology Nagata Finset

variable {K : Ground} {O : Origin₃ K} {E : Multiset Member} {C s b δ : ℝ} {Z : Finset ℕ} {α : K.S.SystemClass₂} {N A : (Fun K.k).Sub Unit}

theorem exists_seed_of_terms₃ {u : ℕ → ℕ} {G} (top : Tendsto u 𝒩 atTop) (conv : (fam K u).Converges G) (norm : (fam K u).NormLe G (C * s)) (c0 : 0 < C) (s0 : 0 < s) (d0 : 0 < δ)
    (near : ∀ᶠ n in 𝒩, ‖s⁻¹ • Nagata.old u G n - α‖ ≤ δ) (var : ∀ z ∈ Z, ∀ p : 0 < (z : ℝ)⁻¹, O.Small ⟨E, _, p⟩ ∧ O.variation ⟨E, _, p⟩ u G ≤ C / z) :
    ∃ μ, Nef μ ∧ ‖μ - α‖ ≤ δ + δ ∧ Nonempty (Seed₃ O E (seedConst * C) Z s μ) := by
  obtain ⟨N, A, rfl⟩ := exists_reps G
  obtain ⟨B, le, t, i, j, conv', tame⟩ := norm.exists_tame_terms (by positivity)
  have e := (i.cls_le conv.rational.over conv'.rational).antisymm (j.cls_le conv'.rational.over conv.rational)
  have close := ((tendsto_sub_terms top (.cls conv') (e ▸ HasTerms.cls conv)).const_smul s⁻¹).norm.eventually_le_const (u := δ) (by simpa)
  have share := (eventually_all_finset Z).2 fun z m => eventually_all.2 fun p : 0 < (z : ℝ)⁻¹ =>
    ((O.tendsto_error K.centre ⟨E, _, p⟩ u (K.centre.overSub_vanishing conv'.rational.over)).eventually_le_const (u := C / z + C / z) <| by
      refine lt_add_of_le_of_pos ((Label.variation_move₃ conv.rational.over conv'.rational.over fun θ p => ?_).trans (var z m p).2) (mul_pos c0 p)
      filter_upwards [t.eventually_le_const p, conv.rational.over] with n l o
      exact ⟨_, _, _, rfl, rfl, by rwa [inf_of_le_right (le n), dist_comm, ← div_le_iff₀ (Sys.over_sys.1 o).2.2]⟩).and
    (top.eventually (eventually_motion₃ (t := (· + 1)) (var z m p).1 K.centre (mul_pos c0 p) ((tendsto_add_atTop_nat 1).mono_left Nat.hyperfilter_le_atTop)))
  obtain ⟨n, near, close, share, tame, pos⟩ := (near.and (close.and (share.and (tame.and (top.eventually_gt_atTop 0))))).exists
  obtain ⟨Y, y, cls, above, less⟩ := exists_filled (K := K) tame (le n)
  refine ⟨s⁻¹ • Nagata.old u (fun n => sys (N n) (B n)) n, (nef_term_class n).smul (by positivity),
    (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add (by rwa [← smul_sub]) near), u n, pos, Y, y, ?_, fun i => (above i).mono ?_, fun {z} p m => ?_⟩
  · rw [cls, Nagata.old]; match_scalars; field_simp
  · refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 (rk_le_one Y))
    rw [show (fam K u).unit n = u n by simpa using! pos]
    calc _ ≤ (2 * √(32 * Varieties.heightsConst) * C * s * u n) ^ 2 := by linarith [sq_nonneg (√(32 * Varieties.heightsConst) * C * s * u n)]
      _ ≤ _ := by gcongr; simp [seedConst]
  filter_upwards [(share z m p).2 Y y] with k ⟨Λ, len, h⟩
  refine ⟨Λ, len, h.trans ?_⟩
  grw [less, (share z m p).1, ← show 7 ≤ seedConst from le_add_of_nonneg_right (by positivity)]
  exact le_of_eq (by ring)

variable (O) in
theorem exists_seed₃ {D : K.S.Prim} (n : Nef (1 / 2, D)) (n' : Nef (1 / 2, -D)) (p : 0 < δ) : ∀ᶠ E in atTop, ∃ C : ℕ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ Z ⊆ Icc C k,
    ∃ s ∈ Set.Ioc (0 : ℝ) (2 * k ^ C), ∃ μ, Nef μ ∧ ‖μ - (1, D)‖ ≤ δ + δ ∧ Nonempty (Seed₃ O E (seedConst * C) Z s μ) := by
  have twice {D : K.S.Prim} (n : Nef (1 / 2, D)) : Nef (1, (2 : ℝ) • D) := by convert n.smul zero_le_two using 1; ext <;> simp
  obtain ⟨B, small⟩ := O.eventually_small.exists
  obtain ⟨c, large⟩ := exists_nat_ge B.radius⁻¹
  filter_upwards [exists_shared₃ O K.id (twice n) (by simpa using twice n') p, eventually_ge_atTop B.members] with E ⟨C, c0, h⟩ sub
  refine ⟨C + 1 + c, by omega, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0, tendsto_one_div_atTop_nhds_zero_nat.eventually_le_const p] with k ⟨ε, e, h⟩ k0 fine Z range
  have id (α) : K.id.cl α = α := Prod.ext rfl (IsChange.prim_id ..)
  obtain ⟨u, -, top, s, lo, hi, G, conv, -, norm, var, far⟩ := h ⟨K, K, K.id, K.id, K.id, rfl⟩ _ (twice n) ((dist_self _).trans_le e.le)
  have s0 := k0.trans_le lo
  refine ⟨2 * s, ⟨by positivity, by norm_cast; grw [hi]; gcongr <;> omega⟩,
    exists_seed_of_terms₃ top conv (norm.mono (by norm_cast; gcongr <;> omega)) (by positivity) (by positivity) p (far.mono fun n ⟨P, _, a, b⟩ => ?_) fun z m q => ?_⟩
  · simp only [id] at b
    calc _ = ‖(2⁻¹ : ℝ) • (((s * u n : ℝ)⁻¹ • K.S.cls (G n) - P) + (P - (1 + 1, (2 : ℝ) • D)))‖ := by
          rw [show ((1 + 1, (2 : ℝ) • D) : K.S.SystemClass₂) = (2 : ℝ) • (1, D) by simp [two_smul], Nagata.old]; congr 1; module
      _ ≤ _ := by grw [norm_smul_of_nonneg (by simp), norm_add_le, a, b]; linarith
  obtain ⟨a, b⟩ : (C + 1 + c : ℝ) ≤ z ∧ (z : ℝ) ≤ k := mod_cast mem_Icc.1 (range m)
  have z0 := inv_pos.1 q
  have ⟨_, _⟩ := And.intro (c.cast_nonneg (α := ℝ)) (C.cast_nonneg (α := ℝ))
  refine ⟨small.mono ⟨sub, inv_le_of_inv_le₀ B.pos (by linarith)⟩, (var q (div_le_one_of_le₀ (by linarith) z0.le)).trans ?_⟩
  grw [← b, ← div_eq_mul_inv, ← add_div]
  gcongr; simp

end RankTwoForms.Hybrid.Smoothing

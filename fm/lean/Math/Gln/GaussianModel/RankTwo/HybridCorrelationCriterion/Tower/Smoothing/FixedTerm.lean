import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Smoothing.SubsheafSumLevel
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Smoothing.VariationBound
import Gln.GaussianModel.RankTwo.Multipliers.IdealMultipliers.Jets
import Gln.GaussianModel.RankTwo.Multipliers.SharedClass.Main

noncomputable section
namespace RankTwoForms.Hybrid.Smoothing
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Norms Lin.Sub Surf Filter Topology Nagata Finset

variable {K : Ground} {O : Origin K} {E : Multiset Member} {C s b δ : ℝ} {Z : Finset ℕ} {α : K.S.SystemClass₂} {N A : (Fun K.k).Sub Unit}

theorem exists_filled (x : K.S.V.family.NormLe (fun _ => sys N A) b) (l : A ≤ N) : ∃ Y, K.S.Fixed (sys ⊤ Y) ∧ K.S.cls (sys ⊤ Y) = K.S.cls (sys N A) ∧
    (∀ i, Above (saving ((K.S.V.height i).emb Y)) 0 ((1 - rk Y) * (2 * b ^ 2))) ∧
    ∀ {L : Ground} (z : Centre K L) (ψ : L.S.AnySpot), ψ.spot.share (z.vanishing (sys ⊤ Y)) ≤ ψ.spot.share (z.vanishing (sys N A)) := by
  obtain ⟨n, -, pos, a⟩ := (fixed_sys (S := K.S)).1 x.rational
  obtain ⟨Z, kz, c⟩ := K.S.rich.exists_isCompl (le_baseConstantPart n)
  have e := Cut.excess_top_inf_sup_of_isCompl (A := A) c
  have chern := Chern.kernel n (fixed_sys.1 x.rational).2.1
  rw [inf_of_le_right l] at a e chern
  have sub := Class.sup _ a (subsheaf_const kz)
  have y : K.S.Fixed (sys ⊤ (A ⊔ Z)) := fixed_sys.2 ⟨Class.top _, sub.1, e ▸ pos, by simpa⟩
  refine ⟨_, y, smul_right_injective _ pos.ne' ?_, fun i δ d k => ?_, fun z ψ => ?_⟩
  · beta_reduce
    rw [← chern, ← e, ← chern_eq, ← one_smul ℝ (K.S.chern A)]
    exact chern_eq_of_height fun _ _ => by simp [Gauss.height_sup a (subsheaf_const kz) n kz l le_rfl c.disjoint, Gauss.height_const kz]
  · rw [← div_le_iff₀' (by simpa [exc] using pos.trans_eq e.symm), ← riemannSum_div]
    refine (x.rational.isTail_tail.squaresLe_iff.1 x.squaresLe_tail).of_le le_rfl (fun u p => ?_) δ d k
    refine le_trans ?_ (single_le_sum (fun i _ => (x.rational.upper_nonneg i p).trans (x.rational.upper_le_sub i p)) (mem_univ i))
    have := (Varieties.Limit.fill n kz c a.1 l).2 i
    rw [← deg_sub_tilt y, ← Varieties.Limit.family_tilt]
    exact (congrArg₂ (· - ·) (iSup_congr fun _ => this _ (by simp)) (this u p)).le
  obtain ⟨T, t, oa, on, oz⟩ := SubsystemClass.exists_sites A N Z
  obtain ⟨φ, d, -, same⟩ := ψ.spot.exists_copy t
  replace oa := On.compl oa d; replace on := On.compl on d; replace oz := On.compl oz d
  have fz := K.S.V.le kz
  have off {X : (Fun K.k).Sub Unit} (x : K.S.V.field X) (o : On φ.sitesᶜ X) := (Fun.const _).on (z.value.toPPoint.on x o)
  have field {X : (Fun K.k).Sub Unit} (x : K.S.V.field X) : (Ground.S _).V.field (Fun.map z.emb X) := by obtain ⟨e, q⟩ := z.change; simpa [q] using e.field x
  have p := z.over_vanishing y.isOver
  have q := z.over_vanishing (Fixed.isOver x.rational)
  rw [← same _ p, ← same _ q]
  simp only [z.vanishing_sys (Class.top _) sub.1, z.vanishing_sys (K.S.V.le n) a.1, top_inf_eq, inf_of_le_right l] at p q ⊢
  rw [φ.share_subsys p (off sub.1 (by sites)) (by simp) ((Fun.map z.emb).on (by sites)), φ.share_subsys q (off a.1 oa) (by simpa) (by simpa),
    ← Hom.map_inf, ← Hom.map_inf, Emb.excess_hom_eq, Emb.excess_hom_eq, e, top_inf_eq, inf_of_le_right l, z.value.map_sup a.1 fz, Hom.map_sup, Hom.map_sup]
  have const (X : Lin.Sub _ Unit) : (Ground.S _).V.const (Fun.const _ X) := (Ground.S ‹_›).const_eq ▸ SitedFieldEmbedding.range_self ..
  rw [φ.base.map_sup (const _) (const _), ← φ.const (const (z.value Z)) (off fz oz), z.const_value kz]
  refine div_le_div_of_nonneg_right ((excess_mono₃ le_rfl (φ.spec.sup_le ⟨field a.1, (Fun.map z.emb).on oa⟩ ⟨field fz, (Fun.map z.emb).on oz⟩)).trans ?_) pos.le
  exact (excess_sup_sup ..).trans (by simp)

def seedConst : ℝ := 7 + 2 * √(32 * Varieties.heightsConst)

theorem exists_seed_of_terms {u : ℕ → ℕ} {G} (top : Tendsto u 𝒩 atTop) (conv : (fam K u).Converges G) (norm : (fam K u).NormLe G (C * s)) (c0 : 0 < C) (s0 : 0 < s) (d0 : 0 < δ)
    (near : ∀ᶠ n in 𝒩, ‖s⁻¹ • Nagata.old u G n - α‖ ≤ δ) (var : ∀ z ∈ Z, ∀ p : 0 < (z : ℝ)⁻¹, O.Small ⟨E, _, p⟩ ∧ O.variation ⟨E, _, p⟩ u G ≤ C / z) :
    ∃ μ, Nef μ ∧ ‖μ - α‖ ≤ δ + δ ∧ Nonempty (Seed O E (seedConst * C) Z s μ) := by
  obtain ⟨N, A, rfl⟩ := exists_reps G
  obtain ⟨B, le, t, i, j, conv', tame⟩ := norm.exists_tame_terms (by positivity)
  have e := (i.cls_le conv.rational.over conv'.rational).antisymm (j.cls_le conv'.rational.over conv.rational)
  have close := ((tendsto_sub_terms top (.cls conv') (e ▸ HasTerms.cls conv)).const_smul s⁻¹).norm.eventually_le_const (u := δ) (by simpa)
  have share := (eventually_all_finset Z).2 fun z m => eventually_all.2 fun p : 0 < (z : ℝ)⁻¹ =>
    ((O.tendsto_error K.centre ⟨E, _, p⟩ u (K.centre.overSub_vanishing conv'.rational.over)).eventually_le_const (u := C / z + C / z) <| by
      refine lt_add_of_le_of_pos ((Label.variation_move conv.rational.over conv'.rational.over fun θ p => ?_).trans (var z m p).2) (mul_pos c0 p)
      filter_upwards [t.eventually_le_const p, conv.rational.over] with n l o
      exact ⟨_, _, _, rfl, rfl, by rwa [inf_of_le_right (le n), dist_comm, ← div_le_iff₀ (Sys.over_sys.1 o).2.2]⟩).and
    (top.eventually (eventually_motion (t := (· + 1)) (var z m p).1 K.centre (mul_pos c0 p) ((tendsto_add_atTop_nat 1).mono_left Nat.hyperfilter_le_atTop)))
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
theorem exists_seed {D : K.S.Prim} (n : Nef (1 / 2, D)) (n' : Nef (1 / 2, -D)) (p : 0 < δ) : ∀ᶠ E in atTop, ∃ C : ℕ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ Z ⊆ Icc C k,
    ∃ s ∈ Set.Ioc (0 : ℝ) (2 * k ^ C), ∃ μ, Nef μ ∧ ‖μ - (1, D)‖ ≤ δ + δ ∧ Nonempty (Seed O E (seedConst * C) Z s μ) := by
  have twice {D : K.S.Prim} (n : Nef (1 / 2, D)) : Nef (1, (2 : ℝ) • D) := by convert n.smul zero_le_two using 1; ext <;> simp
  obtain ⟨B, small⟩ := O.eventually_small.exists
  obtain ⟨c, large⟩ := exists_nat_ge B.radius⁻¹
  filter_upwards [exists_shared O K.id (twice n) (by simpa using twice n') p, eventually_ge_atTop B.members] with E ⟨C, c0, h⟩ sub
  refine ⟨C + 1 + c, by omega, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0, tendsto_one_div_atTop_nhds_zero_nat.eventually_le_const p] with k ⟨ε, e, h⟩ k0 fine Z range
  have id (α) : K.id.cl α = α := Prod.ext rfl (IsChange.prim_id ..)
  obtain ⟨u, -, top, s, lo, hi, G, conv, -, norm, var, far⟩ := h ⟨K, K, K.id, K.id, K.id, rfl⟩ _ (twice n) ((dist_self _).trans_le e.le)
  have s0 := k0.trans_le lo
  refine ⟨2 * s, ⟨by positivity, by norm_cast; grw [hi]; gcongr <;> omega⟩,
    exists_seed_of_terms top conv (norm.mono (by norm_cast; gcongr <;> omega)) (by positivity) (by positivity) p (far.mono fun n ⟨P, _, a, b⟩ => ?_) fun z m q => ?_⟩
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

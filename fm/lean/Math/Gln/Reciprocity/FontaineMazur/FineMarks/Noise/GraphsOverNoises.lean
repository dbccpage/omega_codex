import Gln.Reciprocity.FontaineMazur.FineMarks.Noise.LinesBarycentre
import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.Shear

noncomputable section

open Function Finset Real CatZeroCone EuclideanCone FontaineMazurTheory.Traces
open scoped NNReal RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.Fine.FibrePointBoxesNoise

variable {Ω V R : Type} [AddCommGroup Ω] [AddCommGroup V] [AddCommGroup R]

structure IsGraph (C : AddSubgroup V) (f : Ω →+ V) (ρ : V →+ R) (j : R → Ω) : Prop where
  coord : ∀ c, ρ (f (j c)) = c
  mem : ∀ c, f (j c) ∈ C
  eq_zero : ∀ x ∈ C, ρ x = 0 → x = 0

theorem isFrame_sub (ρ : Ω →+ R) {j : R → Ω} (h : ∀ c, ρ (j c) = c) : IsFrame ρ fun x => x - j (ρ x) :=
  ⟨fun x y => ⟨y - j (ρ y) + j (ρ x), by simp [h]⟩, fun x y e e' => by simpa [e] using e'⟩

variable [Finite Ω] [Finite V] (P : Points)

theorem norm_infoSubWhole_sub_section_sq (ρ : Ω →+ R) {j : R → Ω} (h : ∀ c, ρ (j c) = c) :
    ‖P.noise fun x => x - j (ρ x)‖ ^ 2 = log (Nat.card R) := by
  rw [P.norm_noise_sq (isFrame_sub ρ h).right, ← (isFrame_sub ρ h).logRange_add,
    logRange_of_surjective (Z := ρ) (LeftInverse.surjective h), add_sub_cancel_right]

theorem mass_infoSubWhole_sub_section (ρ : Ω →+ R) {j : R → Ω} (h : ∀ c, ρ (j c) = c) :
    P.mass (P.noise fun x => x - j (ρ x)) = -log (Nat.card R) := by
  rw [← norm_infoSubWhole_sub_section_sq P ρ h, P.norm_noise_sq (isFrame_sub ρ h).right,
    P.mass_noise (isFrame_sub ρ h).right, neg_sub]

theorem pair_info_le_of_shear {A : Type} [Finite A] [Nonempty A] (β : P.Pairing)
    (add : ∀ (Z W : A × Ω → V) x, β.pair (P.info Z) x + β.pair (P.info W) x ≤ β.pair (P.info Z ∔ P.info W) x)
    (f : Ω →+ V) (θ : A → Ω) (uniform : IsUniform fun x => f (θ x)) (onto : Surjective fun x => f (θ x))
    (x : P.Point A) (y : P.Point Ω) : β.pair (P.info f) y ≤
      β.pair (P.info fun x => f (θ x)) x + √(log (Nat.card V)) * P.shearDist θ x y := by
  have hf := isUniform_addMonoidHom f
  have same (w w' : A × Ω) : (f (θ w.1), f w.2) = (f (θ w'.1), f w'.2) ↔
      f (w.2 - θ w.1) = f (w'.2 - θ w'.1) ∧ f w.2 = f w'.2 := by
    rw [Prod.mk.injEq, map_sub, map_sub]
    exact and_congr_left fun e => by rw [e, sub_right_inj]
  have indep : IsIndependent (fun w : A × Ω => f (w.2 - θ w.1)) fun w => f w.2 :=
    ⟨fun w w' => let ⟨a, ha⟩ := onto (f w'.2 - f (w.2 - θ w.1))
      ⟨(a, w'.2), by dsimp only at ha ⊢; rw [map_sub, ha, sub_sub_cancel], rfl⟩,
      (uniform.prodMap hf).congr fun w w' => (same w w').trans Prod.mk_inj.symm⟩
  have key := add (fun w => f (w.2 - θ w.1)) (fun w => f w.2) (P.sum x y)
  have moved : (P.info fun w : A × Ω => f (w.2 - θ w.1)) = P.relabel (shearBy θ) (P.sum 0 (P.info f)) := by
    rw [← P.info_comp_snd, P.relabel_info]; rfl
  rw [← P.info_eq_coneAdd indep same, P.info_prodMap uniform hf, P.info_comp_snd f, moved] at key
  have near := (abs_le.1 (β.abs_pair_sub_le_right (P.relabel (shearBy θ) (P.sum 0 (P.info f)))
    (P.relabel (shearBy θ) (P.sum x y)) (P.sum x y))).2
  simp only [Points.Pairing.pair_relabel, Points.Pairing.pair_sum, Points.Pairing.zero_pair,
    Points.norm_relabel, Points.norm_zero_sum, P.norm_info hf,
    logRange_of_surjective (Surjective.of_comp (f := f) onto), ← P.shearDist_eq] at key near
  linarith

namespace IsGraph

variable {C : AddSubgroup V} {f : Ω →+ V} {ρ : V →+ R} {j : R → Ω} (h : IsGraph C f ρ j)
include h

omit [Finite Ω] [Finite V] in
theorem isFrame : IsFrame (fun x => ρ (f x)) fun x => x - j (ρ (f x)) := isFrame_sub (ρ.comp f) h.coord

omit [Finite Ω] [Finite V] in
theorem mk_eq (x y : Ω) (e : x - j (ρ (f x)) = y - j (ρ (f y))) : (f x : V ⧸ C) = f y := by
  simpa [(QuotientAddGroup.eq_zero_iff _).2 (h.mem _)] using congrArg (fun z => (f z : V ⧸ C)) e

omit [Finite Ω] [Finite V] in
theorem card_eq : Nat.card C = Nat.card R :=
  Nat.card_eq_of_bijective (fun x => ρ x) ⟨fun x y e => Subtype.ext <| sub_eq_zero.1 <|
    h.eq_zero _ (C.sub_mem x.2 y.2) (by simpa [sub_eq_zero] using e), fun c => ⟨⟨_, h.mem c⟩, h.coord c⟩⟩

omit [Finite V] in
theorem infoSubWhole_coneAdd_info_eq_info_quotient : (P.noise fun x => x - j (ρ (f x))) ∔ P.info f = P.info fun x => (f x : V ⧸ C) := by
  rw [← P.noise_info_pair_coneAdd_infoSubWhole (Z := fun x => (f x : V ⧸ C)) h.isFrame.symm
    (isUniform_addMonoidHom ((QuotientAddGroup.mk' C).comp f)) h.mk_eq, coneAdd_comm]
  refine congrArg (· ∔ _) (P.info_congr fun x y => ⟨fun e => by rw [e], fun e => ?_⟩)
  rw [Prod.mk.injEq, QuotientAddGroup.eq_iff_sub_mem] at e
  exact sub_eq_zero.1 (h.eq_zero _ e.1 (by simp [e.2]))

theorem shearDist_eq_zero :
    P.shearDist f (P.noise fun x => x - j (ρ (f x))) (P.noise (QuotientAddGroup.mk : V → V ⧸ C)) = 0 :=
  (P.shearDist_coneAdd_neg ..).trans (P.shearDist_info_info _ h.isFrame.right (QuotientAddGroup.mk' C) h.mk_eq)

end IsGraph

variable {M : Model} {s : Finset ℕ} {a : ∀ p, M.Place p → ℝ≥0} {f : Ω →+ V}
  {x : ∀ p, M.Place p → M.Point Ω} {B B' : ℝ} {η η' : M.Point Ω}

variable (M R) in
structure AreGraphs (s : Finset ℕ) (a : ∀ p, M.Place p → ℝ≥0) (f : Ω →+ V) (x : ∀ p, M.Place p → M.Point Ω) :
    Prop where
  onto : Surjective f
  exists_lines : ∃ C, IsSemistable M s a C ∧ ∀ p ∈ s, ∀ v, ∃ (ρ : V →+ R) (j : R → Ω),
    IsGraph (C p v) f ρ j ∧ x p v = M.noise fun x => x - j (ρ (f x))

namespace AreGraphs

variable (h : AreGraphs R M s a f x)
include h

theorem norm_info_sq : ‖M.info f‖ ^ 2 = log (Nat.card V) :=
  (M.norm_info_sq (isUniform_addMonoidHom f)).trans (logRange_of_surjective h.onto)

theorem total_mul : (M.integral s fun p v => a p v) * log (Nat.card R) = log (Nat.card V) := by
  obtain ⟨C, stable, graph⟩ := h.exists_lines
  rw [← neg_inj, ← M.mass_neg, (stable 1 one_pos).mass_eq, ← mul_neg, ← M.integral_mul_const]
  refine M.integral_congr fun p hp v => ?_
  obtain ⟨ρ, j, g, -⟩ := graph p hp v
  rw [M.mass_smul, M.mass_noise (isUniform_mk _), logRange_mk, logIndex_eq, g.card_eq]
  ring

variable (hη : M.IsBarycentre s B (fun p v => a p v • x p v) η)
include hη

theorem norm_sq_add_inner_nonpos : ‖η‖ ^ 2 + ⟪M.info f, η⟫ ≤ 0 := by
  obtain ⟨C, stable, graph⟩ := h.exists_lines
  obtain ⟨n, e, he⟩ : ∃ (n : ℕ) (e : V × Fin (n + 1) ≃ Ω), ∀ w, f (e w) = w.1 := by
    obtain ⟨n, e, he⟩ := (isUniform_addMonoidHom f).exists_equiv
    exact ⟨n, ((Equiv.subtypeUnivEquiv h.onto).symm.prodCongr (.refl _)).trans e, fun w => he _⟩
  have pull {α : Type} (Z : V → α) : M.relabel e (M.sum (M.info Z) 0) = M.info fun x => Z (f x) := by
    rw [← M.info_comp_fst]
    exact M.relabel_info_eq e fun _ _ => by rw [he, he]
  have top : M.relabel e (M.sum (M.whole V) 0) = M.info f := by simpa using pull fun x => x
  have scale (c : ℝ≥0) (y : M.Point V) : M.relabel e (M.sum (c • y) 0) = c • M.relabel e (M.sum y 0) := by
    simp [← M.relabel_smul, M.smul_sum]
  obtain ⟨t, total⟩ : ∃ t : ℝ≥0, (M.integral s fun p v => a p v) = t :=
    ⟨⟨_, M.integral_nonneg fun p _ v => (a p v).2⟩, rfl⟩
  have lines := isBarycentre_coneAdd_smul (stable B hη.pos) (M.height_whole V)
    (by simp only [Points.whole_inner, (stable B hη.pos).mass_eq, le_rfl]) a total
  have key := norm_sq_add_le_inner (a := a) (u := M.info f) hη (fun p hp v => by
    obtain ⟨ρ, j, -, eq⟩ := graph p hp v
    simpa [eq] using M.height_smul (M.noise_heightLE_infoSubWhole _) (a p v)) (M.height_info _)
    ((lines.sum_zero.relabel e).congr fun p hp v => by
      obtain ⟨ρ, j, g, eq⟩ := graph p hp v
      simp only [← smul_coneAdd, Points.noise_infoSubWhole_coneAdd_whole, scale, pull, eq, g.infoSubWhole_coneAdd_info_eq_info_quotient])
  have sum := inner_add_inner_le η (M.relabel e (M.sum (M.neg V ∔ t • M.whole V) 0))
    (M.relabel e (M.sum (M.whole V) 0))
  rw [← M.relabel_coneAdd, M.sum_coneAdd_sum, coneAdd_comm _ (t • _), M.coneAdd_neg_whole,
    show (0 : M.Point (Fin (n + 1))) ∔ 0 = 0 by simp, scale, top, EuclideanCone.inner_smul_right] at sum
  rw [total, coneAdd_comm] at key
  linarith [EuclideanCone.inner_comm η (M.info f)]

theorem norm_sq_add_norm_sq_le : ‖η‖ ^ 2 + ‖η ∔ M.info f‖ ^ 2 ≤ log (Nat.card V) := by
  linarith [norm_coneAdd_sq η (M.info f), h.norm_info_sq, h.norm_sq_add_inner_nonpos hη,
    EuclideanCone.inner_comm η (M.info f)]

theorem norm_sq_le : ‖η‖ ^ 2 ≤ log (Nat.card V) :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans (h.norm_sq_add_norm_sq_le hη)

theorem shearDist_neg : M.shearDist f η (M.neg V) = 0 := by
  obtain ⟨C, stable, graph⟩ := h.exists_lines
  have both := hη.sum (stable B hη.pos)
  refine dist_eq_zero.2 (((both.relabel _).congr fun p hp v => dist_eq_zero.1 ?_).unique both)
  obtain ⟨ρ, j, g, eq⟩ := graph p hp v
  rw [← M.shearDist_eq, M.shearDist_smul, eq, g.shearDist_eq_zero, mul_zero]

variable [Finite R]

theorem gain_le (B' : ℝ) : M.gain s B' (fun p v => a p v • x p v) η ≤ log (Nat.card V) := by
  rw [← h.total_mul, ← M.integral_mul_const]
  refine M.integral_mono fun p hp v => ?_
  obtain ⟨C, -, graph⟩ := h.exists_lines
  obtain ⟨ρ, j, g, eq⟩ := graph p hp v
  have onto : Surjective fun x => ρ (f x) := LeftInverse.surjective g.coord
  have image := pair_info_le_of_shear M.toPoints M.innerPairing (fun Z W x => by
    simpa [EuclideanCone.inner_comm x] using inner_add_inner_le x (M.info Z) (M.info W))
    ρ f g.isFrame.left onto η (M.neg V)
  simp only [h.shearDist_neg hη, Points.innerPairing_pair, Points.inner_neg,
    M.mass_info (isUniform_addMonoidHom ρ), logRange_of_surjective (Surjective.of_comp (f := ρ) onto)] at image
  have opposite := M.le_pair_coneAdd v (a p v * (B' / p)) (M.noise_heightLE_infoSubWhole fun x => x - j (ρ (f x)))
    (M.height_info fun x => ρ (f x)) η
  rw [(M.isOpposite_info_infoSubWhole_for_noise g.isFrame).symm, Points.Pairing.pair_zero, EuclideanCone.inner_comm] at opposite
  rw [M.pair_smul, eq]
  exact mul_le_mul_of_nonneg_left (by linarith) (a p v).2

theorem heightLE : M.HeightLE η (B * (log (Nat.card V) - ‖η‖ ^ 2)) :=
  M.height_mono hη.height (mul_le_mul_of_nonneg_left (by linarith [h.gain_le hη B]) hη.pos.le)

theorem dist_sq_le (hη' : M.IsBarycentre s B' (fun p v => a p v • x p v) η') (le : B' ≤ B) :
    dist η η' ^ 2 ≤ 2 * (B / B') * (log (Nat.card V) - ‖η‖ ^ 2) := by
  have pos := hη'.pos
  have deeper : M.gain s B (fun p v => a p v • x p v) η ≤ M.gain s B' (fun p v => a p v • x p v) η :=
    M.integral_mono fun p hp v => by
      have := (hη.prime p hp).pos
      exact M.pair_anti v (by positivity) (by gcongr) _ _
  have test := hη'.gain_le hη.height
  rw [mul_div_right_comm] at test
  have one : 1 ≤ B / B' := (one_le_div pos).2 le
  nlinarith [dist_sq_eq η η', h.norm_sq_le hη', h.norm_sq_le hη, h.gain_le hη B]

end AreGraphs

end FontaineMazurTheory.Fine.FibrePointBoxesNoise

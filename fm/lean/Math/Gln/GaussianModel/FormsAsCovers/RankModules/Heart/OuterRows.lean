import Gln.GaussianModel.FormsAsCovers.RankModules.Heart.RegularObjects

noncomputable section
namespace FormsAsCovers.Labels
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing FormsAsCovers.Shear

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D]

namespace Twists
variable {σ : Stability D} {J : Type} {β : ℝ} {size : ℝ → ℕ} (W : Twists σ J β size)

theorem exists_gen (a : J) : ∃ s : Fin (size (margin β)) → (W.T W.first ⟶ W.T a), (∀ i, s i ∈ W.sec W.first a) ∧
    ∀ {M} (C : W.Good M), ∃ C' : W.Good M, ∀ l ≤ 4, ∀ {Q} (q : (W.T a).obj C.obj ⟶ Q),
      margin β * ((σ.rankFn 0).r q - ∑ i, (σ.rankFn 0).r ((s i).app C.obj ≫ q)) ≤ W.tilt l C.obj - W.tilt l C'.obj := by
  obtain ⟨p, b⟩ := W.small
  obtain ⟨p', b'⟩ := W.margin_mem
  have := two_le_pi
  obtain ⟨s, mem, gen⟩ := W.gen a p'
  refine ⟨s, mem, fun {M} C => ?_⟩
  obtain ⟨A, N, f, g, t, lo, hi⟩ := σ.exists_isCut (π / 2 - margin β) C.obj
  have n : σ.Between (π / 2 - margin β) (π / 2) N := ⟨hi, t.isExt.below₃ lo C.below⟩
  obtain ⟨S, c, t'⟩ := IsTri.cone (f ≫ C.ι)
  obtain ⟨_, _, o, -⟩ := t.exists_octahedron C.tri t'
  refine ⟨⟨_, _, t', lo.mono, (o.isExt.map (W.T W.last)).above₂ (W.above_last hi).mono C.above⟩, fun l hl Q q => ?_⟩
  grw [r_le_left _ (t.map (W.T a)) q, r_le_sum_left (fun q => gen q lo) ((W.T a).map f ≫ q), (σ.rankFn 0).le_tgt ((W.T a).map g),
    Finset.sum_le_sum (f := fun i => (σ.rankFn 0).r ((s i).app A ≫ (W.T a).map f ≫ q)) (g := fun i => (σ.rankFn 0).r ((s i).app C.obj ≫ q))
      fun i _ => by rw [← NatTrans.naturality_assoc]; exact (σ.rankFn 0).right ..]
  rw [W.tilt_additive l t.isExt, add_sub_cancel_left, add_sub_cancel_left, tilt]
  have m := σ.mass_nonneg N
  have e : margin β ≤ β ^ 2 / 2 := by unfold margin; nlinarith [pow_le_pow_left₀ p.le b 2, sq_nonneg β]
  linarith [W.steep n.mono, rank_le_of_edge (w := margin β) n.mono cos_pi_div_two (by linarith), mul_nonneg p.le m,
    mul_le_mul_of_nonneg_right hl (rank_nonneg_of_heart (σ := σ) n.mono), mul_le_mul_of_nonneg_right b' m,
    mul_le_mul_of_nonneg_left (W.dim_twist a N) p.le, mul_le_mul_of_nonneg_right e ((σ.rankFn 0).dim_nonneg ((W.T a).obj N))]

theorem exists_cogen (a : J) : ∃ s : Fin (size (margin β)) → (W.T a ⟶ W.T W.last), (∀ i, s i ∈ W.sec a W.last) ∧
    ∀ {M} (C : W.Good M), ∃ C' : W.Good M, ∀ l ≥ 1 / 4, ∀ {Y} (y : Y ⟶ (W.T a).obj C.quot),
      margin β * ((σ.rankFn 0).r y - ∑ i, (σ.rankFn 0).r (y ≫ (s i).app C.quot)) ≤ W.tilt l C.obj - W.tilt l C'.obj := by
  obtain ⟨p, b⟩ := W.small
  obtain ⟨p', b'⟩ := W.margin_mem
  have := two_le_pi
  obtain ⟨s, mem, cogen⟩ := W.cogen a p'
  refine ⟨s, mem, fun {M} C => ?_⟩
  obtain ⟨N, Q, f, g, t, lo, hi⟩ := W.exists_cut (-(π / 2) + margin β) C.quot
  have n : W.Regular N := ⟨(W.below_of_twist lo).mono, (t.isExt.map (W.T W.last)).above₁ C.above hi⟩
  obtain ⟨S, c, t'⟩ := IsTri.cocone (C.p ≫ g)
  obtain ⟨_, _, o, -⟩ := C.tri.octahedral_cocone t t'
  refine ⟨⟨_, _, t', o.isExt.below₂ C.below n.below, hi.mono⟩, fun l hl Y y => ?_⟩
  grw [r_le_right _ (t.map (W.T a)) y, r_le_sum_right (fun y => cogen y hi) (y ≫ (W.T a).map g), (σ.rankFn 0).le_src ((W.T a).map f),
    Finset.sum_le_sum (f := fun i => (σ.rankFn 0).r ((y ≫ (W.T a).map g) ≫ (s i).app Q)) (g := fun i => (σ.rankFn 0).r (y ≫ (s i).app C.quot))
      fun i _ => by rw [Category.assoc, NatTrans.naturality, ← Category.assoc]; exact (σ.rankFn 0).left ..]
  rw [add_sub_cancel_left, show W.tilt l S = _ from W.tilt_additive l o.isExt, sub_add_cancel_left, tilt]
  have m := σ.mass_nonneg N
  have e := rank_le_of_edge (θ := -(π / 2)) (w := margin β) ⟨n.above.mono, lo⟩ (by simp) (by linarith)
  have c : 0 ≤ β ^ 3 := by positivity
  unfold margin at e ⊢
  linarith [n.mass_le, mul_le_mul_of_nonneg_right hl (rank_nonneg_of_heart n.heart), mul_nonneg c m,
    mul_le_mul_of_nonneg_left (W.dim_twist a N) c, mul_le_mul_of_nonneg_left (W.mass_twist W.last N) c]

end Twists
end FormsAsCovers.Labels

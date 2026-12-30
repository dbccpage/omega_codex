import Gln.Reciprocity.FontaineMazur.MonodromyGroup.RandomBranchSample.Defs
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Family.Lattice
import Gln.Reciprocity.FontaineMazur.Ground.Product.DisjointFactors
import Gln.Reciprocity.FontaineMazur.LinearSystem.LocalPermutations

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {σ σ' τ τ' t ε : ℝ} {y A A' R R' : ℝ → G.Sub}

namespace Sample

theorem val_le_one (S : G.Sub) : val S ≤ 1 := (val_mono le_top).trans G.dim_eq.le

theorem both_left (f g : ℕ ↪ ℕ) (S : G.Sub) :
    (G.rename (Move.both f g)).sub (G.tensor.left S) = G.tensor.left ((G.rename f).sub S) := by
  simp only [G.left_eq, G.rename_rename_sub, Move.even_trans_both]

theorem both_right (f g : ℕ ↪ ℕ) (S : G.Sub) :
    (G.rename (Move.both f g)).sub (G.tensor.right S) = G.tensor.right ((G.rename g).sub S) := by
  simp only [G.right_eq, G.rename_rename_sub, Move.odd_trans_both]

variable (G) in
theorem exists_rename_eq_left (f : ℕ ↪ ℕ) : ∃ g, ∀ S, (G.rename g).sub ((G.rename f).sub S) = G.tensor.left S := by
  obtain ⟨g, h, -⟩ := IndexRelabelling.exists_glue f.injective IndexRelabelling.even.injective IndexRelabelling.odd Move.even_ne_odd
  exact ⟨g, fun S => by rw [G.rename_rename_sub, G.left_eq, show f.trans g = IndexRelabelling.even from DFunLike.ext _ _ h]⟩

end Sample

open Sample

namespace IsSample

variable (hy : IsSample P σ t y)
include hy

theorem nonneg : 0 ≤ σ := nonneg_of_mul_nonneg_left hy.height.exists.choose_spec.nonneg hy.pos

theorem mono (le : σ ≤ σ') : IsSample P σ' t y :=
  have pos := hy.pos
  ⟨pos, hy.tame, hy.height.mono fun _ h => h.mono (by gcongr) (by gcongr),
    hy.le_val.mono fun _ h => le_trans (by gcongr) h, fun R hR => (hy.semistable R hR).mono fun _ h => h.trans (by gcongr)⟩

theorem val_le : ∀ᶠ u in atTop, val (y u) ≤ t * (1 + σ) := by
  filter_upwards [hy.semistable _ .top] with u h
  rwa [inf_top_eq, G.left_eq, Embedding.val_sub, show val (⊤ : G.Sub) = 1 from G.dim_eq] at h

theorem semistable_rename (f : ℕ ↪ ℕ) (hR : Rational P atTop R) :
    ∀ᶠ u in atTop, val ((G.rename f).sub (y u) ⊓ R u) ≤ t * (val (R u) + σ) := by
  obtain ⟨g, hg⟩ := exists_rename_eq_left G f
  filter_upwards [hy.semistable _ (hR.map (G.rename g))] with u h
  rwa [← hg, ← InfHomClass.map_inf, Embedding.val_sub, Embedding.val_sub] at h

theorem val_le_of_relVal_le (hR : Rational P atTop R) : ∀ᶠ u in atTop, ∀ (S : G.Sub) (τ : ℝ),
    relVal (G.tensor.left (y u) ⊓ G.tensor.right S) (R u) ≤ τ * t → val S ≤ val (R u) + τ + 2 * σ := by
  filter_upwards [hy.semistable R hR, hy.le_val] with u semi large S τ h
  have le : val (G.tensor.left (y u) ⊓ G.tensor.right S ⊓ R u) ≤ val (G.tensor.left (y u) ⊓ R u) :=
    val_mono (inf_le_inf_right _ inf_le_left)
  rw [relVal, Tensor.val_inf] at h
  refine le_of_mul_le_mul_left ?_ hy.pos
  linarith [mul_le_mul_of_nonneg_right large (CompleteMetricLattice.val_nonneg S),
    mul_le_mul_of_nonneg_left (val_le_one S) (mul_nonneg hy.nonneg hy.pos.le)]

end IsSample

namespace Closes

theorem nonneg (h : Closes P τ t y A R) (pos : 0 < t) : 0 ≤ τ :=
  nonneg_of_mul_nonneg_left ((relVal_nonneg ..).trans h.relVal_le.exists.choose_spec) pos

theorem mono (h : Closes P τ t y A R) (pos : 0 < t) (le : τ ≤ τ') : Closes P τ' t y A R :=
  ⟨h.rational, h.relVal_le.mono fun _ h => h.trans (by gcongr), h.val_le.mono fun _ h => h.trans (by gcongr)⟩

theorem le_val (h : Closes P τ t y A R) (hy : IsSample P σ t y) : ∀ᶠ u in atTop, val (A u) ≤ val (R u) + τ + 2 * σ := by
  filter_upwards [hy.val_le_of_relVal_le h.rational, h.relVal_le] with u k h using k _ _ h

theorem abs_val_sub_le (h : Closes P τ t y A R) (hy : IsSample P σ t y) :
    ∀ᶠ u in atTop, |val (R u) - val (A u)| ≤ τ + 2 * σ := by
  filter_upwards [h.le_val hy, h.val_le] with u ge le using abs_le.2 ⟨by linarith, by linarith [hy.nonneg]⟩

theorem of_rational (hA : Rational P atTop A) (t : ℝ) (y : ℝ → G.Sub) : Closes P 0 t y A fun u => G.tensor.right (A u) :=
  ⟨hA.right, .of_forall fun _ => by rw [zero_mul]; exact relVal_nonpos_iff.2 inf_le_right, .of_forall fun _ => by simp⟩

theorem rename_of_eq (h : Closes P τ t y A R) {f g : ℕ ↪ ℕ} (left : IndexRelabelling.even.trans g = IndexRelabelling.even)
    (right : IndexRelabelling.odd.trans g = f.trans IndexRelabelling.odd) :
    Closes P τ t y (fun u => (G.rename f).sub (A u)) fun u => (G.rename g).sub (R u) := by
  refine ⟨h.rational.map _, h.relVal_le.mono fun u h => ?_, by simpa only [Embedding.val_sub] using h.val_le⟩
  rw [← (G.rename g).relVal_sub] at h
  simpa only [InfHomClass.map_inf, G.left_eq, G.right_eq, G.rename_rename_sub, left, right] using h

protected theorem rename (h : Closes P τ t y A R) (f : ℕ ↪ ℕ) :
    Closes P τ t y (fun u => (G.rename f).sub (A u)) fun u => (G.rename (Move.both (.refl ℕ) f)).sub (R u) :=
  h.rename_of_eq (Move.even_trans_both ..) (Move.odd_trans_both ..)

theorem shift (h : Closes P τ t y A R) (c : ℝ) :
    Closes P τ t (fun u => y (u + c)) (fun u => A (u + c)) fun u => R (u + c) :=
  ⟨h.rational.shift c, (IsRange.tendsto_add atTop c).eventually h.relVal_le, (IsRange.tendsto_add atTop c).eventually h.val_le⟩

theorem sup_and_inf (h : Closes P τ t y A R) (h' : Closes P τ' t y A' R') (hy : IsSample P σ t y) :
    Closes P (2 * (τ + τ' + σ)) t y (fun u => A u ⊔ A' u) (fun u => R u ⊔ R' u) ∧
      Closes P (2 * (τ + τ' + σ)) t y (fun u => A u ⊓ A' u) fun u => R u ⊓ R' u := by
  have holds : ∀ᶠ u in atTop,
      relVal (G.tensor.left (y u) ⊓ G.tensor.right (A u ⊔ A' u)) (R u ⊔ R' u) ≤ (τ + τ') * t ∧
      relVal (G.tensor.left (y u) ⊓ G.tensor.right (A u ⊓ A' u)) (R u ⊓ R' u) ≤ (τ + τ') * t := by
    filter_upwards [h.relVal_le, h'.relVal_le] with u k k'
    have key := (relVal_inf_add_relVal_sup_le ..).trans (add_le_add k k')
    rw [Tensor.left_inf_right_sup, InfHomClass.map_inf, inf_inf_distrib_left, add_mul]
    exact ⟨(le_add_of_nonneg_left (relVal_nonneg ..)).trans key, (le_add_of_nonneg_right (relVal_nonneg ..)).trans key⟩
  have le : (τ + τ') * t ≤ 2 * (τ + τ' + σ) * t :=
    mul_le_mul_of_nonneg_right (by linarith [h.nonneg hy.pos, h'.nonneg hy.pos, hy.nonneg]) hy.pos.le
  have sup := h.rational.sup h'.rational
  have inf := h.rational.inf h'.rational
  refine ⟨⟨sup, holds.mono fun _ k => k.1.trans le, ?_⟩, inf, holds.mono fun _ k => k.2.trans le, ?_⟩ <;>
    filter_upwards [holds, h.val_le, h'.val_le, hy.val_le_of_relVal_le sup, hy.val_le_of_relVal_le inf] with u k _ _ s i <;>
    linarith [s _ _ k.1, i _ _ k.2, val_sup_add_val_inf (R u) (R' u), val_sup_add_val_inf (A u) (A' u)]

protected theorem sup (h : Closes P τ t y A R) (h' : Closes P τ' t y A' R') (hy : IsSample P σ t y) :
    Closes P (2 * (τ + τ' + σ)) t y (fun u => A u ⊔ A' u) fun u => R u ⊔ R' u := (h.sup_and_inf h' hy).1

protected theorem inf (h : Closes P τ t y A R) (h' : Closes P τ' t y A' R') (hy : IsSample P σ t y) :
    Closes P (2 * (τ + τ' + σ)) t y (fun u => A u ⊓ A' u) fun u => R u ⊓ R' u := (h.sup_and_inf h' hy).2

theorem dist_le (h : Closes P τ t y A R) (h' : Closes P τ' t y A' R') (hy : IsSample P σ t y) :
    ∀ᶠ u in atTop, dist (R u) (R' u) ≤ dist (A u) (A' u) + 4 * (τ + τ') + 6 * σ := by
  filter_upwards [(h.sup h' hy).val_le, (h.inf h' hy).le_val hy] with u s i
  rw [MetricLattice.dist_eq, MetricLattice.dist_eq]
  linarith

theorem of_dist_le (h : Closes P τ t y A R) (hy : IsSample P σ t y) (near : ∀ᶠ u in atTop, dist (A u) (A' u) ≤ ε) :
    Closes P (τ + (1 + σ) * ε) t y A' R := by
  refine ⟨h.rational, ?_, ?_⟩
  · filter_upwards [h.relVal_le, near, hy.val_le] with u k near le
    have move := G.tensor.dist_inf_right (y u) (A u) (A' u)
    rw [dist_eq_relVal_add_relVal] at move
    generalize G.tensor.left (y u) ⊓ G.tensor.right (A u) = X, G.tensor.left (y u) ⊓ G.tensor.right (A' u) = X' at *
    linarith [relVal_triangle X' X (R u), relVal_nonneg X X',
      mul_le_mul le near dist_nonneg ((CompleteMetricLattice.val_nonneg _).trans le)]
  · filter_upwards [h.val_le, near] with u k near
    linarith [(abs_le.1 (abs_val_sub_val_le (A u) (A' u))).2, mul_nonneg hy.nonneg (dist_nonneg.trans near)]

end Closes

end FontaineMazurTheory.Monodromy

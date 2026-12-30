import Gln.GaussianModel.SteinbergRankThree.Lamination.Cells.Defs
import Gln.GaussianModel.SteinbergRankThree.Lamination.Functions.Main
import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.Lemmas
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Main

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter Topology MeasureTheory Function Set
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {x : Point} {ψ φ : Gt → ℝ} {u : Gt} {z : Hs} {t t' : ℝ}
  {Z Z' : Set G} {α : Type*}

namespace Cuts

variable {L : Cuts K Hs G} {s : L.Fun}

theorem jetsOn_apply (Z z t) (s : L.Fun) : L.jetsOn Z z t s = L.only Z (L.app (fun i => taylorPoly (expo t i) z) s) := rfl

@[simp] theorem jetsOn_empty (z t) : L.jetsOn ∅ z t = 0 := by simp [jetsOn]

theorem jetsOn_of_nonpos (h : t ≤ 0) : L.jetsOn Z z t = 0 := by
  simp [jetsOn, exponent_eq_zero_of_nonpos h, funext (taylorPoly_zero z)]

theorem jetsOn_jetsOn (m : MeasurableSet Z) (m' : MeasurableSet Z') (a : Z ⊆ Z') (b : t ≤ t') (s) :
    L.jetsOn Z z t (L.jetsOn Z' z t' s) = L.jetsOn Z z t s := by
  have o (t) := isOper_taylorPoly (σ := σ) (.expo t) z
  simp only [jetsOn_apply]
  rw [← only_app _ (o t), only_only m m', inter_eq_left.2 a, ← Module.End.mul_apply (L.app _), ← Jets.app_comp (o t) (o t'),
    Jets.app_congr ((o t).comp (o t')) (o t) ((scaledExponent_mono b).mono fun i l => by simp [l])]

theorem jetsOn_mono (m : MeasurableSet Z) (m' : MeasurableSet Z') (a : Z ⊆ Z') (b : t ≤ t') (h : L.jetsOn Z' z t' s = 0) :
    L.jetsOn Z z t s = 0 := by rw [← jetsOn_jetsOn m m' a b, h, map_zero]

theorem jetsOn_split (m : MeasurableSet Z) (m' : MeasurableSet Z') (a : L.jetsOn (Z ∩ Z') z t s = 0) (b : L.jetsOn (Z \ Z') z t s = 0) :
    L.jetsOn Z z t s = 0 := by
  rw [jetsOn_apply, ← inter_union_sdiff Z Z', only_union (m.inter m') (m.diff m') disjoint_inf_sdiff]
  exact (congrArg₂ (· + ·) a b).trans (add_zero 0)

theorem mem_cellKer : s ∈ L.cellKer x ψ ↔
    ∀ u z, u • x = point z → ∀ t Z, MeasurableSet Z → (∀ g ∈ Z, t ≤ ψ (onLeaf u g)) → L.jetsOn Z z t s = 0 := by
  simp only [cellKer, Submodule.mem_iInf, LinearMap.mem_ker]

theorem cellKer_anti (h : ψ ≤ φ) : L.cellKer x φ ≤ L.cellKer x ψ := fun _ k =>
  mem_cellKer.2 fun u z e t Z m l => mem_cellKer.1 k u z e t Z m fun g a => (l g a).trans (h _)

@[simp] theorem cellKer_zero (x) : L.cellKer x 0 = ⊤ := top_unique fun s _ => mem_cellKer.2 fun u z _ t Z _ l => by
  obtain rfl | ⟨g, a⟩ := Z.eq_empty_or_nonempty
  · simp
  · simp [jetsOn_of_nonpos (l g a)]

theorem cellKer_sup (a : Measurable ψ) (x φ) : L.cellKer x (ψ ⊔ φ) = L.cellKer x ψ ⊓ L.cellKer x φ := by
  refine le_antisymm (le_inf (cellKer_anti le_sup_left) (cellKer_anti le_sup_right)) fun s h => mem_cellKer.2 fun u z e t Z m l => ?_
  have n : MeasurableSet {g | t ≤ ψ (onLeaf u g)} := measurableSet_le measurable_const (by fun_prop)
  exact jetsOn_split m n (mem_cellKer.1 h.1 u z e t _ (m.inter n) fun _ k => k.2)
    (mem_cellKer.1 h.2 u z e t _ (m.diff n) fun g k => (le_sup_iff.1 (l g k.1)).resolve_left k.2)

theorem cellKer_smul (g : Gt) (x ψ) : L.cellKer (g • x) ψ = L.cellKer x fun u => ψ (u * g⁻¹) := by
  ext; simp only [mem_cellKer]
  exact (Equiv.mulRight g).forall_congr fun u => by simp [mul_smul, onLeaf, mul_assoc]

theorem full_cellKer (x ψ) : Full (L.cellKer x ψ) := by
  iterate 7 refine .iInf fun _ => ?_
  exact .ker _

theorem mem_cellKer_of_cover (F : Finset α) {φ : α → Gt → ℝ} (m : ∀ k, Measurable (φ k)) (h : ∀ k ∈ F, s ∈ L.cellKer x (φ k))
    (l : ∀ u, 0 < ψ u → ∃ k ∈ F, ψ u ≤ φ k u) : s ∈ L.cellKer x ψ := by
  suffices ∃ χ, s ∈ L.cellKer x χ ∧ 0 ≤ χ ∧ ∀ k ∈ F, φ k ≤ χ by
    obtain ⟨χ, a, b, c⟩ := this
    exact cellKer_anti (fun u => (le_or_gt (ψ u) 0).elim (·.trans (b u)) fun p => let ⟨k, m, e⟩ := l u p; e.trans (c k m u)) a
  clear l
  induction F using Finset.cons_induction with
  | empty => exact ⟨0, by simp⟩
  | cons k F _ ih =>
    simp only [Finset.forall_mem_cons] at h ⊢
    obtain ⟨χ, a, b, c⟩ := ih h.2
    exact ⟨φ k ⊔ χ, (cellKer_sup (m k) ..).ge ⟨h.1, a⟩, le_sup_of_le_right b, le_sup_left, fun k m => le_sup_of_le_right (c k m)⟩

theorem mem_cellKer_iff_thickness (h : IsSimple ψ) :
    s ∈ L.cellKer x ψ ↔ ∀ z t Z, MeasurableSet Z → (∀ g ∈ Z, t ≤ thickness x ψ (place g z)) → L.jetsOn Z z t s = 0 := by
  refine ⟨fun k z t Z m l => ?_, fun k => mem_cellKer.2 fun u z e t Z m l => k z t Z m fun g a => (l g a).trans (h.le_thickness (onLeaf_smul e g))⟩
  obtain p | p := le_or_gt t 0
  · simp [jetsOn_of_nonpos p]
  have key {U : Set Gt} (f : U.Finite) : (∀ u ∈ U, u • x = point z) → ∀ Z, MeasurableSet Z → (∀ g ∈ Z, ∃ u ∈ U, t ≤ ψ (onLeaf u g)) →
      L.jetsOn Z z t s = 0 := by
    refine f.induction_on _ (fun _ Z _ l => by simp [eq_empty_of_forall_notMem (s := Z) (by simpa using l)]) fun {u U} _ _ ih e Z m l => ?_
    have n : MeasurableSet {g | t ≤ ψ (onLeaf u g)} := measurableSet_le measurable_const (h.measurable.comp (by fun_prop))
    exact jetsOn_split m n (mem_cellKer.1 k u z (e u (.inl rfl)) t _ (m.inter n) fun _ k => k.2)
      (ih (fun u a => e u (.inr a)) _ (m.diff n) fun g a => (exists_mem_insert.1 (l g a.1)).resolve_left a.2)
  obtain ⟨R, r⟩ := exists_region z
  have n := m.inter L.isOpen_window.measurableSet
  rw [jetsOn, only_congr m n fun g a => by simp [a]]
  refine key (((finite_reps x h.compact L.bounded R).image Prod.fst).inter_of_left {u | u • x = point z}) (fun _ a => a.2) _ n fun g a => ?_
  obtain ⟨u, e, b⟩ := (mem_cellPoints (S := {u | t ≤ ψ u})).1 ((h.le_thickness_iff p).1 (l g a.1))
  exact ⟨u, ⟨⟨(u, z), ⟨e, r, g, subset_closure a.2, subset_closure (p.trans_le b).ne'⟩, rfl⟩, e⟩, b⟩

end Cuts

namespace Label

open Cuts

variable (L : Label K Hs Γ G) {j : Cocycle σ Hs Γ} {s : L.Fun}

theorem jetsOn_smul (h : s ∈ L.sections j) (m : MeasurableSet Z) (l : Z ⊆ L.window) (e : L.jetsOn Z z t s = 0) (γ : Γ) :
    L.jetsOn (γ • Z) (γ • z) t s = 0 := by
  refine only_app_eq_zero_of_mem h γ (isOper_taylorPoly (.expo t) z) (isOper_taylorPoly (.expo t) _) ?_ m l e
  filter_upwards [Coef.eventually_has z] with 𝕜 k
  refine .of_forall fun i f g a b => ?_
  have n := isLinear_taylorPoly k (expo t i)
  have c : IsFn 𝕜 (f - taylorPoly (expo t i) z f) := a.sub (n.isFn a)
  have d := (LeafAction.isFn (P := Hs) γ⁻¹).mono (bot_le (a := 𝕜))
  have o (z : Hs) : taylorPoly (expo t i) z 0 = 0 := (Coef.eventually_has z).exists.elim fun _ k => (isLinear_taylorPoly k _).zero
  have e := taylorPoly_comp c d (expo t i) (γ • z)
  simp only [inv_smul_smul, n.sub a (n.isFn a), taylorPoly_taylorPoly, min_self, sub_self, Pi.zero_comp, o] at e
  exact (taylorPoly_mul b (c.comp d) _ _).symm.trans (by rw [comp_def] at e; rw [← e, mul_zero, o])

theorem mem_cellKer_indicator (h : s ∈ L.sections j) (e : u • x = point z) (m : MeasurableSet Z) (l : Z ⊆ L.window) :
    s ∈ L.cellKer x ((onLeaf u '' Z).indicator fun _ => t) ↔ L.jetsOn Z z t s = 0 := by
  rw [mem_cellKer]
  refine ⟨fun k => k u z e t Z m fun g a => by rw [indicator_of_mem (mem_image_of_mem _ a)], fun k v y f t' Z' m' b => ?_⟩
  obtain p | p := le_or_gt t' 0
  · simp [jetsOn_of_nonpos p]
  obtain rfl | ⟨g', a⟩ := Z'.eq_empty_or_nonempty
  · simp
  have c (g a) := mem_of_indicator_ne_zero (p.trans_le (b g a)).ne'
  obtain ⟨g, -, d⟩ := c g' a
  obtain ⟨γ, rfl, rfl⟩ := place_eq_iff.1 (show place g z = place g' y by rw [← onLeaf_smul e, d, onLeaf_smul f])
  obtain rfl : v = toGt γ * u := by simpa [onLeaf, Γ.smul_G, mul_assoc, eq_inv_mul_iff_mul_eq, eq_comm] using d
  refine jetsOn_mono m' (m.const_smul γ) (fun g' a => ?_) ((b _ a).trans_eq (indicator_of_mem (c _ a) _)) (L.jetsOn_smul h m l k γ)
  obtain ⟨g, a, d⟩ := c g' a
  exact ⟨g, a, (isOpenEmbedding_onLeaf _).injective (Eq.trans (by simp [onLeaf, Γ.smul_G, mul_assoc]) d)⟩

end Label

end SteinbergRankThree.Lam

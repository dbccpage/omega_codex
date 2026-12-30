import Gln.GaussianModel.QuaternionForms.Walls.Brackets.TentFunctions
import Gln.GaussianModel.QuaternionForms.Walls.Brackets.IntersectionNumbers

namespace QuaternionForms.Walls.Brackets
open Set Filter Topology MeasureTheory
open scoped ENNReal
set_option linter.unusedSectionVars false

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] (H : Set (X → ℝ≥0∞)) [Boxed H]
  (μ : Multiset (X → ℝ) → Measure X)

def HessianOn (B : Set X) (q : Form X) : Prop := ∃ f k, PolyhedralLimitOn H k B ∧ PolyhedralLimitOn H (f + k) B ∧ ∀ φ c, TestOn {y | B ∈ boxes H y} φ →
  (∀ q ∈ c, ∀ x ∈ tsupport φ, Fits H q x) → bracket H μ φ (q ::ₘ c) = bracket H μ φ (.hess f ::ₘ c)

variable {H μ} {B S : Set X} {φ f g k : X → ℝ} {x : X} {d : ℕ} {q : Form X} {c : Multiset (Form X)} {m : Multiset (X → ℝ)} (W : IsWalls H d μ)

theorem fits_concave (s : S ⊆ concaveSet H m) : ∀ q ∈ m.map fun f => Form.hess (-f), ∀ x ∈ S, Fits H q x :=
  Multiset.forall_mem_map_iff.2 fun f m _ h => DiffAt.neg ⟨0, splits_zero (s h f m)⟩

include W

theorem eventually_hessianOn (a : q.HessianAt H x) : ∀ᶠ B in (boxes H x).smallSets, HessianOn H μ B q := by
  cases q with
  | hess f => exact (eventually_diff (diffAt a)).mono fun _ ⟨k, a, b⟩ => ⟨f, k, a, b, fun _ _ _ _ => rfl⟩
  | mul f g =>
    filter_upwards [eventually_diff (f := (2⁻¹ : ℝ) • (f * g)) (diffAt (smoothAt_const.mul (a.1.smoothAt.mul a.2.smoothAt))),
      affineAt_iff.1 a.1, affineAt_iff.1 a.2] with B ⟨k, a, b⟩ F G
    exact ⟨_, k, a, b, fun φ c t e => bracket_mul W (testOn_self t.1) e (fun _ h => ⟨B, t.2 h, F⟩) fun _ h => ⟨B, t.2 h, G⟩⟩

theorem bracket_splits (t : TestOn S φ) (a : ∀ q ∈ c, ∀ x ∈ S, Fits H q x) (s : ∀ x ∈ S, Splits H f k x) :
    bracket H μ φ (.hess f ::ₘ c) = bracket H μ φ (.hess (-k) ::ₘ c) - bracket H μ φ (.hess (-(f + k)) ::ₘ c) := by
  rw [eq_sub_iff_add_eq, ← bracket_add W t a (fun x h => ⟨k, s x h⟩) fun x h => .neg ⟨0, splits_zero (s x h).2⟩]; simp

theorem bracket_eq_sub (t : TestOn S φ) (a : S ⊆ concaveSet H m) (s : ∀ x ∈ S, Splits H f k x) :
    bracket H μ φ (.hess f ::ₘ m.map fun f => .hess (-f)) = pair μ φ (k ::ₘ m) - pair μ φ ((f + k) ::ₘ m) := by
  rw [bracket_splits W t (fits_concave a) s, ← bracket_eq W (t.mono fun x h => mem_concaveSet_cons.2 ⟨(s x h).1, a h⟩),
    ← bracket_eq W (t.mono fun x h => mem_concaveSet_cons.2 ⟨(s x h).2, a h⟩), Multiset.map_cons, Multiset.map_cons]

theorem parts_box {l} (t : TestOn S φ) (u : TestOn S f) (b : S ⊆ {y | B ∈ boxes H y}) (s : ∀ x ∈ S, Splits H f k x) (l₁ : PolyhedralLimitOn H l B)
    (l₂ : PolyhedralLimitOn H (g + l) B) (a : ∀ q ∈ c, ∀ x ∈ S, Fits H q x) (h : ∀ q ∈ c, HessianOn H μ B q)
    (r : ∀ g m, PolyhedralLimitOn H g B → (∀ k ∈ m, PolyhedralLimitOn H k B) → pair μ f (g ::ₘ m) = pair μ (φ * g) ((f + k) ::ₘ m) - pair μ (φ * g) (k ::ₘ m)) :
    bracket H μ f (.hess g ::ₘ c) = bracket H μ (φ * g) (.hess f ::ₘ c) := by
  suffices ∀ m : Multiset (X → ℝ), (∀ k ∈ m, PolyhedralLimitOn H k B) →
      bracket H μ f (c + .hess g ::ₘ m.map fun f => .hess (-f)) = bracket H μ (φ * g) (c + .hess f ::ₘ m.map fun f => .hess (-f)) by
    simpa only [Multiset.map_zero, Multiset.add_cons, add_zero] using this 0 (by simp)
  have G x (h : x ∈ S) : Splits H g l x := ⟨⟨B, b h, l₁⟩, B, b h, l₂⟩
  have M {m} (p : ∀ k ∈ m, PolyhedralLimitOn H k B) : S ⊆ concaveSet H m := fun x h k i => ⟨B, b h, p k i⟩
  induction c using Multiset.induction with
  | empty =>
    intro m p
    have v {g} (p : PolyhedralLimitOn H g B) := t.mul (p.continuousOn.mono fun _ h => mem_of_mem_boxes (b h))
    have e : φ * g = φ * (g + l) - φ * l := by ring
    rw [zero_add, zero_add, e, bracket_eq_sub W u (M p) G, bracket_eq_sub W ((v l₂).diff (v l₁)) (M p) s, r _ m l₁ p, r _ m l₂ p,
      apply_sub (pair_measure_cons W (M p) fun x h => (s x h).1) (v l₂) (v l₁), apply_sub (pair_measure_cons W (M p) fun x h => (s x h).2) (v l₂) (v l₁)]
    ring
  | cons q c ih =>
    intro m p
    obtain ⟨⟨F, K, k₁, k₂, e⟩, h⟩ := Multiset.forall_mem_cons.1 h
    have a := (Multiset.forall_mem_cons.1 a).2
    have A {f k} (s : ∀ x ∈ S, Splits H f k x) : ∀ q ∈ c + .hess f ::ₘ m.map fun f => .hess (-f), ∀ x ∈ S, Fits H q x := fun q i =>
      (Multiset.mem_add.1 i).elim (a q) fun i => (Multiset.mem_cons.1 i).elim (fun e x h => e ▸ ⟨k, s x h⟩) (fits_concave (M p) q)
    have E {φ f k} (t : TestOn S φ) (s : ∀ x ∈ S, Splits H f k x) := (e φ _ (t.mono b) fun q i x h => A s q i x (t.2 h)).trans
      (bracket_splits W t (A s) fun x h => ⟨⟨B, b h, k₁⟩, B, b h, k₂⟩)
    rw [Multiset.cons_add, Multiset.cons_add, E u G, E (t.mul fun x h => (DiffAt.continuousAt ⟨l, G x h⟩).continuousWithinAt) s]
    have ih {k} (i : PolyhedralLimitOn H k B) := ih a h (k ::ₘ m) (Multiset.forall_mem_cons.2 ⟨i, p⟩)
    simp only [Multiset.map_cons, Multiset.add_cons] at ih ⊢
    congr 1 <;> rw [Multiset.cons_swap, ih ‹_›, Multiset.cons_swap]

theorem bracket_parts (k : Carries H φ f) (G : SmoothOn H g (tsupport φ)) (h : AreHessians H c (tsupport φ)) :
    bracket H μ f (.hess g ::ₘ c) = bracket H μ (φ * g) (.hess f ::ₘ c) := by
  have one {x} (i : x ∈ core H f) : φ x = 1 := not_not.1 (mt k.zero i)
  have s : core H f ⊆ tsupport φ := fun x i => subset_closure (by simp [one i])
  have t := testOn_self k.1
  have v := t.mul (continuousOn G)
  have a q m x i := fits (h q m x i).smoothAt
  have K {F} (z : core H F ⊆ core H f) : IsCompact (core H F) := k.compact.of_isClosed_subset isClosed_core (z.trans s)
  have T {F} (D : ∀ x, DiffAt H F x) (z : core H F ⊆ core H f) : TestOn (core H F) F :=
    ⟨.of_continuous (continuous_iff_continuousAt.2 fun x => (D x).continuousAt) ((K z).of_isClosed_subset isClosed_closure tsupport_subset_core),
      tsupport_subset_core⟩
  refine cut_induction (fun x => diffAt ((em (x ∈ core H f)).elim (fun i => k.smooth x (s i)) fun i => smoothAt_const.congr (not_not.1 i))) (K subset_rfl)
    (fun F => bracket H μ F (.hess g ::ₘ c) = bracket H μ (φ * g) (.hess F ::ₘ c)) ?_ (fun F F' D D' z z' e e' => ?_) fun x hx => ?_
  any_goals have M := bracket_measure W (c := .hess g ::ₘ c) (Multiset.forall_mem_cons.2 ⟨fun x i => diffAt (G x i), a⟩)
  · exact M.apply_zero.trans (bracket_affine W v a fun _ _ => affineAt_const).symm
  · rw [bracket_add W v a (fun x _ => D x) fun x _ => D' x, apply_add M ((T D z).mono (z.trans s)) ((T D' z').mono (z'.trans s)), e, e']
  filter_upwards [eventually_diff (diffAt (G x (s hx))), c.finite_toSet.eventually_all.2 fun q m => eventually_hessianOn W (h q m x (s hx))]
    with B ⟨l, l₁, l₂⟩ h b
  obtain ⟨B', b', r⟩ := W.reciprocity b
  obtain ⟨L, b, sL, cL, -⟩ := exists_box (isRegion_interior x b)
  refine ⟨_, inter_mem b' (isRegion_interior x b), fun F D ⟨k, k₁, k₂⟩ z u => ?_⟩
  have i : core H F ⊆ interior L := fun y m => mem_interior_iff_mem_nhds.2 (nhds_le_boxes (u m).2)
  have w := v.indicator cL.measurableSet.compl
  rw [← indicator_self_add_compl L (φ * g), apply_add (bracket_measure W (c := .hess F ::ₘ c) (Multiset.forall_mem_cons.2 ⟨fun x _ => D x, a⟩))
    (v.indicator cL.measurableSet) w, bracket_affine W (f := F) (testOn_self w.1) (fun q m x i => a q m x (w.2 i)) fun y m => (affineAt_const (r := 0)).congr
      (not_not.1 fun n => (closure_compl (s := L)).subset (closure_mono support_indicator_subset m) (i n)),
    add_zero, show L.indicator (φ * g) = L.indicator φ * g from funext fun _ => indicator_mul_left ..]
  have w := t.indicator cL.measurableSet
  have w : TestOn (tsupport φ ∩ L) (L.indicator φ) := ⟨w.1, subset_inter w.2 (closure_minimal support_indicator_subset cL.isClosed)⟩
  refine parts_box W w ((T D z).mono (subset_inter (z.trans s) (i.trans interior_subset))) (fun _ m => sL m.2)
    (fun _ m => ⟨concaveAt_of_tented k₁ (sL m.2), concaveAt_of_tented k₂ (sL m.2)⟩) l₁ l₂ (fun q m x i => a q m x i.1) h fun g m p q => ?_
  have r := r _ (fun _ m => (u m).1) (K z) _ _ g m k₂ k₁ (Multiset.forall_mem_cons.2 ⟨p, q⟩)
  have e y (n : y ∉ core H F) : F + k =ᶠ[boxes H y] k := by simpa using EventuallyEq.add (f' := k) (not_not.1 n) .rfl
  have J {k} (j : Tented H B k) : pair μ (L.indicator φ * g) (k ::ₘ m) =
      (∫ y in core H F, g y ∂μ (k ::ₘ m)) + ∫ y in (core H F)ᶜ, (L.indicator φ * g) y ∂μ (k ::ₘ m) := by
    rw [pair, ← integral_add_compl (K z).measurableSet (integrable W ((w.mul (p.continuousOn.mono fun _ m => mem_of_mem_boxes (sL m.2))).mono
      fun y m => mem_concaveSet_cons.2 ⟨concaveAt_of_tented j (sL m.2), fun k i => ⟨B, sL m.2, q k i⟩⟩)), add_left_inj]
    exact setIntegral_congr_fun (K z).measurableSet fun y m => by simp [interior_subset (i m), one (z m)]
  rw [J k₁, J k₂, restrict_congr W (K z).measurableSet.compl e, pair_eq_setIntegral (T D z).2]
  simpa using r e

end QuaternionForms.Walls.Brackets

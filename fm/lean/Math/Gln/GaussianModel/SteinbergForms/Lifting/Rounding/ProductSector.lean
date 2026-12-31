import Gln.GaussianModel.SteinbergForms.Lifting.Rounding.FreeModuleCohomology
import Gln.GaussianModel.SteinbergForms.Lifting.Rounding.InfiniteRelationSums
import Gln.GaussianModel.SteinbergForms.Lifting.Rounding.ApproximateResolution
import Gln.GaussianModel.Ramanujan.Module.Large.Koszul

noncomputable section

namespace SteinbergForms.Lifting.OnLines
open CategoryTheory Limits RamanujanBound Axes Large RamanujanBound.Lines RamanujanBound.Symmetric Slicing Finset
open scoped ENNReal

variable {r k : ℕ} [NeZero r] {R : Type} [Ring R] [BigLength R] {η : ℝ}

def scale (r : ℕ) : Scale r := ⟨1 / 100, by norm_num, by norm_num, 0, 1⟩

theorem scale_ε (r) : (scale r).ε = 1 / 100 := rfl

instance instIsEquivalenceFinPartLargeForallFinIntMvPolynomialProdOfNatNatSubmoduleLinesMapTwist (g) : (FinPart.map ((lines r).twist R g)).IsEquivalence where
  essSurj := ⟨fun E => ⟨(FinPart.map ((lines r).twist R (-g))).obj E,
    ⟨ObjectProperty.isoMk _ (((lines r).twistAdd R (-g) g 0 (by simp) ≪≫ (lines r).twistZero R).app E.obj)⟩⟩⟩

variable (r R) in
@[simps -isSimp σ] def sector {u : ℝ} (pos : 0 < u) : Sector ((lines r).Mod R) (r + 1) where
  σ := ((scale r).lines R).scale u pos
  reflective := reflective (σ := (scale r).lines R)
    ⟨stab_milnor _, ⟨_, zero_le_one.trans (scale r).one_le_C, (scale r).norm_le_mass_lines⟩, _, (scale r).mass_lines_le⟩
  τ := FinPart.map ((lines r).twist R (lines r).h)
  turns := by have := (scale r).turns_lines R (n := 1) le_rfl; rw [one_smul] at this; exact this
  x i E := ObjectProperty.homMk (E.obj.times ((lines r).cen i) _)
  comp_x _ _ _ f := ObjectProperty.hom_ext _ (comp_times f.hom)
  x_twist i E := ObjectProperty.hom_ext _ ((cancel_mono _).1 (((lines r).toTwist_twist R ((lines r).cen i) E.obj rfl).trans
    ((lines r).twist_map_toTwist R _ E.obj (g := (lines r).h) (a := (lines r).h) rfl).symm))
  isZero {E} h := .of_full_of_faithful_of_isZero (isFin _).ι _ <| isZero_of_nil (E := E.obj) (s := .range (lines r).x)
    (fun i => ⟨1, Ideal.subset_span ⟨i, (pow_one _).symm⟩⟩) <| Set.forall_mem_range.2 fun i =>
      ⟨.of ((lines r).cen i) ((lines r).mem i), rfl, 1, by rw [one_smul, pow_one]; exact congr($(h i).hom)⟩

variable (r)

theorem exists_untwist : ∃ K ≥ (0 : ℝ), ∀ (R : Type) [Ring R] [BigLength R] E,
    ((scale r).lines R).mass E ≤ K * ((scale r).lines R).mass ((FinPart.map ((lines r).twist R (lines r).h)).obj E) := by
  obtain ⟨K, l⟩ := (lines r).exists_esize_twist_le (-(lines r).h)
  refine ⟨(scale r).K * (K * (scale r).K), by positivity, fun R _ _ E => ?_⟩
  set X := (FinPart.map ((lines r).twist R (lines r).h)).obj E
  have : ‖E‖ ≤ K * ‖X‖ := by
    simpa [FinPart.norm_def] using ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) X.2.ne)
      ((esize_iso (((lines r).twistAdd R _ _ 0 (add_neg_cancel _) ≪≫ (lines r).twistZero R).app E.obj)).ge.trans (l R X.obj))
  grw [((scale r).mass_le_K E).1, this, ((scale r).mass_le_K X).2, mul_assoc, mul_assoc]

theorem exists_bound (c : ℤ) : ∃ K ≥ (0 : ℝ), ∀ {R : Type} [Ring R] [BigLength R] {X : (lines r).Large R} {k : ℕ} {η : ℝ}, 0 ≤ η →
    (∀ a ∈ box r c, ∀ j, X.hl a j ≤ if j ∈ Icc (-k : ℤ) 0 then .ofReal η else 0) → ∃ f, ((scale r).lines R).mass ⟨X, f⟩ ≤ K * ((k + 1) * η) := by
  obtain ⟨K, l⟩ := exists_esize_le r c
  refine ⟨(scale r).K * (K * #(box r c)), by positivity, fun {R _ _ X k η} pos h => ?_⟩
  have : esize X ≤ K * (#(box r c) * ((k + 1) * .ofReal η)) := by
    grw [l R X (-k) 0 (fun a m j l => by simpa [l.not_ge] using h a m j) fun a m j l => by simpa [l.not_ge] using h a m j,
      sum_le_sum fun a m => ENNReal.tsum_le_tsum (h a m), tsum_eq_sum fun _ => (ite_eq_right ·), sum_ite_mem]
    simp [add_comm]
  have f : isFin _ X := this.trans_lt (by finiteness)
  refine ⟨f, ?_⟩
  grw [((scale r).mass_le_K _).1, FinPart.norm_def, ENNReal.toReal_mono (by finiteness) this]
  simp [ENNReal.toReal_add, pos, mul_assoc]

theorem exists_low : ∃ K ≥ (0 : ℝ), ∀ {R : Type} [Ring R] [BigLength R] {X : (lines r).Mod R} {k : ℕ} {η : ℝ}, 0 ≤ η →
    (∀ a ∈ box r (scale r).far, ∃ x, Pure (fun j => (X.obj.hl a j).toReal) x k η) →
      ((scale r).lines R).mass (((scale r).lines R).lo (-(1 / 50)) X) ≤ K * ((k + 1) * η) := by
  obtain ⟨K, _, l⟩ := exists_bound r (scale r).far
  have := (scale r).cost_one_le_constant
  refine ⟨(scale r).cost * K, by positivity, fun {R _ _ X k η} pos h => ?_⟩
  obtain ⟨A, V, _, _, t, le, ge⟩ := exists_trunc (scale r).far (-1) X.obj
  obtain ⟨f, m⟩ := l (X := A) (k := k) pos fun a m j => by
    obtain ⟨x, p⟩ := h a m
    rw [cohomologyLength_trunc_left t.isExt le ge m]
    by_cases n : j ≤ -1
    · have := ENNReal.ofReal_le_ofReal (p j)
      simpa [n, show j ≠ 0 by omega, cohomologyLength_ne_top₂ X.2, apply_ite ENNReal.ofReal] using this
    · simp [n]
  let V' : (lines r).Mod R := ⟨V, t.isExt.fin₃ f X.2⟩
  grw [(scale r).mass_lo_ext (τ := (scale r).lines R) (A := ⟨A, f⟩) (C := V') (FinPart.isExt_iff.2 t.isExt) (-(1 / 100)) (-(1 / 50))
    (by norm_num [scale_ε]), Stability.mass_lo_le _ _ (⟨A, f⟩ : (lines r).Mod R), m,
    (Stability.mass_lo_eq_zero _).2 (upper_obj.1 ((scale r).upper_of_box (X := V'.obj) ge (by norm_num [scale_ε]))), add_zero, mul_assoc]

variable {r}

omit [NeZero r] in
theorem abs_chi_sub_le {X : (lines r).Large R} {a x} (h : Pure (fun j => (X.hl a j).toReal) x k η) : |X.chi a - x| ≤ (k + 1) * η := by
  have : X.chi a - x = ∑ j ∈ Icc (-k : ℤ) 0, (-1) ^ j * ((X.hl a j).toReal - if j = 0 then x else 0) := by
    rw [chi, finsum_eq_sum_of_support_subset (s := Icc (-k : ℤ) 0) _ (Function.support_subset_iff'.2 fun j n => ?_)]
    · simp [mul_sub]
    · have := h j
      rw [ite_eq_right (mem_coe.not.1 n), ite_eq_right (by rintro rfl; simp at n), sub_zero, abs_nonpos_iff] at this
      exact mul_eq_zero_of_right _ this
  grw [this, abs_sum_le_sum_abs, sum_le_sum (g := fun _ => η) fun j m => by simpa [m, -mem_Icc] using h j]
  simp [add_comm]

variable (r R) in
def sheaf : GrMod (spaceDeg r) (ModuleCat.{0} R) ⥤ (lines r).Large R := (space r).of R ⋙ (space r).twist R (r + 1) ⋙ up r R

instance : (sheaf r R).Additive := inferInstanceAs (_ ⋙ _).Additive

variable {M N : GrMod (spaceDeg r) (ModuleCat.{0} R)} {e : Fin r → ℤ}

theorem isTri_sheaf {T : ShortComplex _} (h : T.ShortExact) : IsTri ((sheaf r R).map T.f) ((sheaf r R).map T.g) :=
  (((space r).isTri_of h).map ((space r).twist R (r + 1))).map (up r R)

def place (e : Fin r → ℤ) (a : ℕ) (i : Fin r) : ℤ := a - (r + 1) + e i

theorem hrank_sheaf (u : M ⟶ N) (m : e ∈ box r 0) (a j) :
    hrank ((sheaf r R).map u) (place e a) j = ∑ b : Descent e, hrank (((space r).of R).map u) (a + b.deg.toNat : ℕ) j :=
  (hrank_up_eq_sum _ m (a - (r + 1)) j fun _ => rfl).trans (sum_congr rfl fun b _ => (hrank_twist ..).trans (by have := b.mem.1; congr 1; omega))

theorem homologyLength_sheaf (h : ∀ a : ℕ, (space r).Good M a) (m : e ∈ box r 0) (a j) :
    ((sheaf r R).obj M).hl (place e a) j = if j = 0 then ∑ b : Descent e, elen (M.obj (a + b.deg.toNat : ℕ)) else 0 := by
  rw [hl, ← (sheaf r R).map_id, hrank_sheaf _ m, CategoryTheory.Functor.map_id]
  exact (sum_congr rfl fun b _ => cohomologyLength_of_good₂ (h _) j).trans (by simp)

omit [NeZero r] in
theorem exists_place {c : ℤ} (l : 0 ≤ c) {a} (m : a ∈ box r c) : ∃ e ∈ box r 0, place e (c.toNat + (r + 1)) = a :=
  ⟨(a · - c), mem_box.2 fun i => by have := mem_box.1 m i; omega, funext fun i => by simp only [place]; omega⟩

theorem between_sheaf (h : ∀ a : ℕ, (space r).Good M a) (f) : ((scale r).lines R).Between (-(1 / 100)) (1 / 100) ⟨(sheaf r R).obj M, f⟩ := by
  have z {c : ℤ} (l : 0 ≤ c) a (m : a ∈ box r c) j (n : j ≠ 0) : ((sheaf r R).obj M).hl a j = 0 := by
    obtain ⟨e, k, rfl⟩ := exists_place l m; rw [homologyLength_sheaf h k, ite_eq_right n]
  exact ⟨upper_obj.1 ((scale r).upper_of_box (j := 0) (fun a m j l => z (scale r).le_far a m j l.ne) (by norm_num [scale_ε])),
    (scale r).below_of_box (j := 0) (fun a m j l => z le_rfl a m j l.ne') (by norm_num [scale_ε])⟩

theorem exists_times (M) : ∃ β, ∀ i, ((sheaf r R).obj M).times ((lines r).cen i) (lines r).h ≫ β =
    (sheaf r R).map ((toTwistF _ _ ((space r).cen i) 1).app M) := by
  have a (E : (space r).Large R) : ∃ β, ∀ i, ((up r R).obj E).times ((lines r).cen i) (lines r).h ≫ β = (up r R).map (E.times ((space r).cen i) 1) := by
    refine ⟨(upAdj r R).homEquiv _ _ (((lines r).toSpace.pushTwist R 1 _ (one_smul ..)).hom.app _ ≫ ((space r).twist R 1).map ((upAdj r R).counit.app E)),
      fun i => ?_⟩
    rw [← Adjunction.homEquiv_naturality_left]
    refine (congrArg _ (((lines r).toSpace.push_toTwist_assoc R _ (x := (space r).cen i) (y := (lines r).cen i) ((space r).mem i) (by simp [cen]) _ _).trans
      (comp_times (g := 1) ((upAdj r R).counit.app E)).symm)).trans ?_
    simp [Adjunction.homEquiv_unit]
  have b (E : (space r).Large R) : ∃ β, ∀ x, (((space r).twist R (r + 1)).obj E).times x 1 ≫ β = ((space r).twist R (r + 1)).map (E.times x 1) :=
    ⟨((space r).twistAdd R _ _ _ rfl).hom.app E ≫ ((space r).twistAdd R 1 (r + 1) _ (add_comm ..)).inv.app E, fun x => by
      rw [toTwist_twist_assoc, ← twist_map_toTwist_assoc _ _ _ _ (add_comm 1 (r + 1 : ℤ))]; simp⟩
  obtain ⟨α, p⟩ := a (((space r).twist R (r + 1)).obj (((space r).of R).obj M))
  obtain ⟨β, q⟩ := b (((space r).of R).obj M)
  refine ⟨α ≫ (up r R).map (β ≫ ((space r).twist R (r + 1)).map (((space r).twistOf R 1).hom.app M)), fun i => ((reassoc_of% p i) _).trans ?_⟩
  exact (Functor.map_comp ..).symm.trans <| (up r R).congr_map <| ((reassoc_of% q _) _).trans <| (Functor.map_comp ..).symm.trans <|
    Functor.congr_map _ (toTwist_of ..)

end SteinbergForms.Lifting.OnLines

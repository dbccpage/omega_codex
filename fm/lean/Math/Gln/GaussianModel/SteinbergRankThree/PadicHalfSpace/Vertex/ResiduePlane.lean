import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Functions
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Vertex.Volume
import Mathlib.RingTheory.Valuation.LocalSubring

noncomputable section
namespace SteinbergRankThree.Half.Vertex
open scoped NNReal
open Function Set MvPolynomial

variable [Datum] {𝕜 : Coef} {b c : Cl} {a : Fin 3 → ℚ_[ℓ]}

def ellAdicClosureIntegers : ValuationSubring Cl := (Valued.v (R := Cl)).valuationSubring

def κ : Type := IsLocalRing.ResidueField ellAdicClosureIntegers
deriving Field

def residue : ellAdicClosureIntegers →+* κ := IsLocalRing.residue _

instance : IsAlgClosed κ := .of_exists_root _ fun p m i => by
  obtain ⟨q, rfl, d, n⟩ := Polynomial.lifts_and_degree_eq_and_monic (Polynomial.mem_lifts_of_surjective (f := residue) IsLocalRing.residue_surjective p) m
  obtain ⟨x, e⟩ := IsAlgClosed.exists_aeval_eq_zero Cl q (d ▸ (Polynomial.degree_pos_of_irreducible i).ne')
  obtain ⟨x, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ellAdicClosureIntegers)).1 ⟨q, n, e⟩
  rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, FaithfulSMul.algebraMap_eq_zero_iff] at e
  exact ⟨residue x, by simp [e]⟩

def res (c : Cl) : κ := if h : ‖c‖₊ ≤ 1 then residue ⟨c, h⟩ else 0

theorem res_coe (c : ellAdicClosureIntegers) : res c = residue c := dite_eq_left c.2

theorem exists_res (y : κ) : ∃ c, ‖c‖₊ ≤ 1 ∧ res c = y := let ⟨c, e⟩ := IsLocalRing.residue_surjective y; ⟨c, c.2, (res_coe c).trans e⟩

theorem res_eq_zero (h : ‖c‖₊ ≤ 1) : res c = 0 ↔ ‖c‖₊ < 1 := by
  rw [res_coe ⟨c, h⟩]; exact (IsLocalRing.residue_eq_zero_iff _).trans (Valuation.mem_maximalIdeal_iff ..)

theorem res_ne_zero : res c ≠ 0 ↔ ‖c‖₊ = 1 := by
  obtain h | h := le_or_gt ‖c‖₊ 1
  · rw [Ne, res_eq_zero h, h.not_lt_iff_eq]
  · simp [res, h.not_ge, h.ne']

@[simp] theorem res_zero : res 0 = 0 := (res_coe 0).trans (map_zero _)
@[simp] theorem res_one : res 1 = 1 := (res_coe 1).trans (map_one _)
theorem res_add (h : ‖b‖₊ ≤ 1) (k : ‖c‖₊ ≤ 1) : res (b + c) = res b + res c := by rw [res_coe ⟨b, h⟩, res_coe ⟨c, k⟩, ← map_add, ← res_coe]; rfl
theorem res_mul (h : ‖b‖₊ ≤ 1) (k : ‖c‖₊ ≤ 1) : res (b * c) = res b * res c := by rw [res_coe ⟨b, h⟩, res_coe ⟨c, k⟩, ← map_mul, ← res_coe]; rfl

def resHom (𝕜 : Coef) : 𝕜.int →+* κ where
  toFun c := res c
  map_one' := res_one
  map_zero' := res_zero
  map_add' a b := res_add a.2.2 b.2.2
  map_mul' a b := res_mul a.2.2 b.2.2

theorem resHom_apply (c : 𝕜.int) : resHom 𝕜 c = res c := rfl

theorem ell_eq_zero : (ℓ : κ) = 0 := by
  rw [← map_natCast (resHom ⊥), ← not_ne_iff, resHom_apply, res_ne_zero]; simpa using one_lt_ell.ne'

theorem res_aeval {x : Fin 2 → Cl} (h : ∀ i, ‖x i‖₊ ≤ 1) (P : MvPolynomial (Fin 2) 𝕜.int) :
    ‖aeval x P‖₊ ≤ 1 ∧ res (aeval x P) = aeval (fun i => res (x i)) (map (resHom 𝕜) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [aeval_C, map_C]; exact ⟨c.2.2, rfl⟩
  | add _ _ p q => simp only [map_add, res_add p.1 q.1, p.2, q.2, and_true]; exact (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le p.1 q.1)
  | mul_X _ i p => simp only [map_mul, aeval_X, map_X, res_mul p.1 (h i), p.2, and_true, nnnorm_mul]; exact mul_le_one' p.1 (h i)

theorem exists_lines : ∃ s : Finset (Fin 3 → ℚ_[ℓ]), (∀ a ∈ s, ‖a‖ = 1) ∧ ∀ a, ‖a‖ = 1 → ∃ b ∈ s, ‖a - b‖₊ ≤ (ℓ : ℝ≥0)⁻¹ := by
  obtain ⟨s, l, f, k⟩ := (isCompact_sphere (0 : Fin 3 → ℚ_[ℓ]) 1).finite_cover_balls (NNReal.coe_pos.2 (inv_pos.2 ell_pos))
  refine ⟨f.toFinset, fun a m => by simpa using l (f.mem_toFinset.1 m), fun a h => ?_⟩
  obtain ⟨b, m, d⟩ := mem_iUnion₂.1 (k (mem_sphere_zero_iff_norm.2 h))
  exact ⟨b, by simpa, (mem_ball_iff_norm.1 d).le⟩

def lines : Finset (Fin 3 → ℚ_[ℓ]) := exists_lines.choose

theorem norm_lines (h : a ∈ lines) : ‖a‖ = 1 := exists_lines.choose_spec.1 a h
theorem near_lines (h : ‖a‖ = 1) : ∃ b ∈ lines, ‖a - b‖₊ ≤ (ℓ : ℝ≥0)⁻¹ := exists_lines.choose_spec.2 a h

def line (a : Fin 3 → ℚ_[ℓ]) : MvPolynomial (Fin 2) κ := ∑ i, res (algebraMap _ _ (a i)) • ![X 0, X 1, 1] i

theorem entry_le (h : ‖a‖ = 1) (i) : ‖algebraMap _ Cl (a i)‖₊ ≤ 1 := by rw [nnnorm_algebraMap']; exact (norm_le_pi_norm a i).trans h.le

theorem exists_line_eq (h : ‖a‖ = 1) : ∃ b ∈ lines, line a = line b := by
  refine (near_lines h).imp fun b k => ⟨k.1, Finset.sum_congr rfl fun i _ => ?_⟩
  have l : ‖algebraMap _ Cl (a i - b i)‖₊ < 1 := by
    rw [nnnorm_algebraMap']; exact ((nnnorm_le_pi_nnnorm (a - b) i).trans k.2).trans_lt (inv_lt_one_of_one_lt₀ one_lt_ell)
  rw [← sub_add_cancel (a i) (b i), map_add, res_add l.le (entry_le (norm_lines k.1) i), (res_eq_zero l.le).2 l, zero_add]

theorem line_ne_zero (h : ‖a‖ = 1) : line a ≠ 0 := fun e => by
  refine h.not_lt ((pi_norm_lt_iff one_pos).2 fun i => ?_)
  rw [← norm_algebraMap' Cl]; refine (res_eq_zero (entry_le h i)).1 ?_
  have k (x y) := congr(eval ![x, y] $e)
  simp [line, Fin.sum_univ_three] at k
  have := k 0 0; have := k 1 0; have := k 0 1
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  all_goals grind

theorem exists_wall (𝕜 : Coef) (h : ‖a‖ = 1) : ∃ Q, map (resHom 𝕜) Q = line a ∧ ∀ x, aeval x Q = Hs.wall a x :=
  ⟨∑ i, C ⟨_, 𝕜.algebraMap_mem _, entry_le h i⟩ * ![X 0, X 1, 1] i, by simp [line, Fin.sum_univ_three, resHom_apply, smul_eq_C_mul],
    fun x => by simp [Hs.wall, Fin.sum_univ_three, Algebra.smul_def]; rfl⟩

theorem res_wall {x : Fin 2 → Cl} (k : ∀ i, ‖x i‖₊ ≤ 1) (h : ‖a‖ = 1) :
    ‖Hs.wall a x‖₊ ≤ 1 ∧ res (Hs.wall a x) = aeval (fun i => res (x i)) (line a) := by
  obtain ⟨Q, p, q⟩ := exists_wall ⊥ h
  rw [← p, ← q]; exact res_aeval k Q

def poles : Submonoid (MvPolynomial (Fin 2) κ) := .closure (line '' {a | ‖a‖ = 1})

theorem poles_le {S} : poles ≤ S ↔ ∀ a, ‖a‖ = 1 → line a ∈ S := Submonoid.closure_le.trans image_subset_iff
theorem poles_regular : poles ≤ nonZeroDivisors _ := poles_le.2 fun _ h => mem_nonZeroDivisors_of_ne_zero (line_ne_zero h)

def Plane : Type := Localization poles
deriving CommRing, Algebra κ, Algebra (MvPolynomial (Fin 2) κ)

instance : IsScalarTower κ (MvPolynomial (Fin 2) κ) Plane := inferInstanceAs (IsScalarTower κ _ (Localization poles))
instance : IsLocalization poles Plane := inferInstanceAs (IsLocalization poles (Localization poles))
instance : IsDomain Plane := IsLocalization.isDomain_of_le_nonZeroDivisors _ poles_regular

def xy (i : Fin 2) : Plane := algebraMap (MvPolynomial (Fin 2) κ) _ (X i)

theorem aeval_xy (P) : aeval xy P = algebraMap (MvPolynomial (Fin 2) κ) _ P := congr($(aeval_unique (IsScalarTower.toAlgHom κ _ Plane)) P).symm

theorem isUnit_line (h : ‖a‖ = 1) : IsUnit (aeval xy (line a)) := aeval_xy _ ▸ IsLocalization.map_units Plane ⟨_, poles_le.1 le_rfl a h⟩

theorem chart : Chart κ xy where
  indep P Q h := IsLocalization.injective Plane poles_regular (by simpa only [aeval_xy] using h)
  frac φ := by
    obtain ⟨p, e⟩ := IsLocalization.surj poles φ
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, ⟨p.2.1, aeval_xy _⟩, IsLocalization.map_units _ _, p.1, (aeval_xy _).trans (by rw [← e, mul_comm])⟩

theorem exists_lift {B : Type} [CommRing B] [Algebra κ B] {y : Fin 2 → B} (h : ∀ a, ‖a‖ = 1 → IsUnit (aeval y (line a))) :
    ∃ φ : Plane →ₐ[κ] B, ∀ i, φ (xy i) = y i :=
  ⟨IsLocalization.liftAlgHom (M := poles) (f := aeval y) fun q => (poles_le (S := (IsUnit.submonoid B).comap (aeval y))).2 h q.2,
    fun i => (IsLocalization.lift_eq ..).trans (aeval_X ..)⟩

theorem point_ext {φ ψ : Plane →ₐ[κ] κ} (h : ∀ i, φ (xy i) = ψ (xy i)) : φ = ψ := IsLocalization.algHom_ext poles (algHom_ext h)

theorem subalgebra_eq_top {S : Subalgebra κ Plane} (h : ∀ i, xy i ∈ S) (k : ∀ a ∈ lines, ∃ φ ∈ S, aeval xy (line a) * φ = 1) : S = ⊤ := by
  refine Algebra.eq_top_iff.2 fun φ => ?_
  obtain ⟨⟨P, Q, m⟩, e⟩ := IsLocalization.surj poles φ
  replace e : φ * aeval xy Q ∈ S := by
    rw [aeval_xy, e, ← aeval_xy]; exact eval₂_mem (fun _ _ => S.algebraMap_mem _) h
  induction m using Submonoid.closure_induction generalizing φ with
  | mem _ m =>
    obtain ⟨a, m, rfl⟩ := m
    obtain ⟨b, m, l⟩ := exists_line_eq m
    obtain ⟨ψ, m, u⟩ := k b m
    simpa only [l, mul_assoc, u, mul_one] using mul_mem e m
  | one => simpa using e
  | mul _ _ _ _ p q => exact p _ (q _ (by rwa [mul_assoc, ← map_mul]))

variable {z : Hs}

theorem coord_le (m : z ∈ region Hs 0) (i) : ‖coord z i‖₊ ≤ 1 := m.1 i

theorem nnnorm_form (m : z ∈ region Hs 0) (h : ‖a‖ = 1) : ‖z.form a‖₊ = 1 := by
  have w : Hs.wall a ∈ walls (P := Hs) := ⟨a, h, rfl⟩
  rw [← Hs.wall_coord']
  exact (res_wall (coord_le m) h).1.antisymm ((inv_le_one₀ (nnnorm_pos.2 (wall_ne_zero w z))).1 (by simpa using m.2 _ w))

theorem exists_ev (z : region Hs 0) : ∃ φ : Plane →ₐ[κ] κ, ∀ i, φ (xy i) = res (coord z.1 i) := exists_lift fun a h => by
  rw [← (res_wall (coord_le z.2) h).2, isUnit_iff_ne_zero, res_ne_zero, Hs.wall_coord', nnnorm_form z.2 h]

def ev (z : region Hs 0) : Plane →ₐ[κ] κ := (exists_ev z).choose

@[simp] theorem ev_xy (z i) : ev z (xy i) = res (coord z.1 i) := (exists_ev z).choose_spec i

theorem ev_aeval (z) (P : MvPolynomial (Fin 2) κ) : ev z (aeval xy P) = aeval (fun i => res (coord z.1 i)) P := by simp only [comp_aeval_apply, ev_xy]

theorem ev_surjective : Surjective ev := fun φ => by
  choose x l e using fun i => exists_res (φ (xy i))
  have k : ∀ w ∈ walls (P := Hs), ‖w x‖₊ = 1 := forall_mem_image.2 fun a h => by
    rw [← res_ne_zero, (res_wall l h).2]; simpa only [comp_aeval_apply, e] using ((isUnit_line h).map φ).ne_zero
  obtain ⟨z, rfl⟩ := (exists_coord (P := Hs) x).2 fun w m c => by simpa [c] using k w m
  exact ⟨⟨z, l, fun w m => by simp [k w m]⟩, point_ext fun i => by simp [e]⟩

theorem plane_ext {φ ψ : Plane} (h : ∀ z, ev z φ = ev z ψ) : φ = ψ := by
  obtain ⟨⟨P, Q⟩, e⟩ := IsLocalization.surj poles (φ - ψ)
  have : P * ∏ a ∈ lines, line a = 0 := MvPolynomial.funext fun y => by
    rw [map_mul, map_prod, map_zero, mul_eq_zero, or_iff_not_imp_right]; intro n
    obtain ⟨π, k⟩ := exists_lift (y := y) fun a h => let ⟨b, m, e⟩ := exists_line_eq h; e ▸ (Finset.prod_ne_zero_iff.1 n b m).isUnit
    obtain ⟨z, rfl⟩ := ev_surjective π
    simpa only [map_mul, map_sub, h, sub_self, zero_mul, ← aeval_xy, comp_aeval_apply, k, aeval_eq_eval] using congr(ev z $e).symm
  obtain rfl := eq_zero_of_ne_zero_of_mul_right_eq_zero (Finset.prod_ne_zero_iff.2 fun a m => line_ne_zero (norm_lines m)) this
  rwa [map_zero, (IsLocalization.map_units Plane Q).mul_left_eq_zero, sub_eq_zero] at e

end SteinbergRankThree.Half.Vertex

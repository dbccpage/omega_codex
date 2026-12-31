import Gln.GaussianModel.SteinbergForms.HalfSpace.Vertex.Volume
import Gln.GaussianModel.SteinbergForms.HalfSpace.Defs
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Vertex.ResiduePlane

noncomputable section
namespace SteinbergForms.Lam.Vertex
open SteinbergRankThree.Half SteinbergRankThree.Half.Vertex
open scoped NNReal
open Function Set MvPolynomial

variable [SteinbergRankThree.Datum] {𝔪 : ℕ} {𝕜 : Coef} {b c : Cl} {a : Fin (𝔪 + 1) → ℚ_[ℓ]}

theorem res_aeval {x : Fin 𝔪 → Cl} (h : ∀ i, ‖x i‖₊ ≤ 1) (P : MvPolynomial (Fin 𝔪) 𝕜.int) :
    ‖aeval x P‖₊ ≤ 1 ∧ res (aeval x P) = aeval (fun i => res (x i)) (map (resHom 𝕜) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [aeval_C, map_C]; exact ⟨c.2.2, rfl⟩
  | add _ _ p q => simp only [map_add, res_add p.1 q.1, p.2, q.2, and_true]; exact (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le p.1 q.1)
  | mul_X _ i p => simp only [map_mul, aeval_X, map_X, res_mul p.1 (h i), p.2, and_true, nnnorm_mul]; exact mul_le_one' p.1 (h i)

theorem exists_lines (𝔪 : ℕ) : ∃ s : Finset (Fin (𝔪 + 1) → ℚ_[ℓ]), (∀ a ∈ s, ‖a‖ = 1) ∧ ∀ a, ‖a‖ = 1 → ∃ b ∈ s, ‖a - b‖₊ ≤ (ℓ : ℝ≥0)⁻¹ := by
  obtain ⟨s, l, f, k⟩ := (isCompact_sphere (0 : Fin (𝔪 + 1) → ℚ_[ℓ]) 1).finite_cover_balls (NNReal.coe_pos.2 (inv_pos.2 ell_pos))
  refine ⟨f.toFinset, fun a m => by simpa using l (f.mem_toFinset.1 m), fun a h => ?_⟩
  obtain ⟨b, m, d⟩ := mem_iUnion₂.1 (k (mem_sphere_zero_iff_norm.2 h))
  exact ⟨b, by simpa, (mem_ball_iff_norm.1 d).le⟩

def lines (𝔪 : ℕ) : Finset (Fin (𝔪 + 1) → ℚ_[ℓ]) := (exists_lines 𝔪).choose

theorem norm_lines (h : a ∈ lines 𝔪) : ‖a‖ = 1 := (exists_lines 𝔪).choose_spec.1 a h
theorem near_lines (h : ‖a‖ = 1) : ∃ b ∈ lines 𝔪, ‖a - b‖₊ ≤ (ℓ : ℝ≥0)⁻¹ := (exists_lines 𝔪).choose_spec.2 a h

def line (a : Fin (𝔪 + 1) → ℚ_[ℓ]) : MvPolynomial (Fin 𝔪) κ := ∑ i, res (algebraMap _ _ (a i)) • Fin.snoc (α := fun _ => MvPolynomial (Fin 𝔪) _) X 1 i

theorem entry_le (h : ‖a‖ = 1) (i) : ‖algebraMap _ Cl (a i)‖₊ ≤ 1 := by rw [nnnorm_algebraMap']; exact (norm_le_pi_norm a i).trans h.le

theorem exists_line_eq (h : ‖a‖ = 1) : ∃ b ∈ lines 𝔪, line a = line b := by
  refine (near_lines h).imp fun b k => ⟨k.1, Finset.sum_congr rfl fun i _ => ?_⟩
  have l : ‖algebraMap _ Cl (a i - b i)‖₊ < 1 := by
    rw [nnnorm_algebraMap']; exact ((nnnorm_le_pi_nnnorm (a - b) i).trans k.2).trans_lt (inv_lt_one_of_one_lt₀ one_lt_ell)
  rw [← sub_add_cancel (a i) (b i), map_add, res_add l.le (entry_le (norm_lines k.1) i), (res_eq_zero l.le).2 l, zero_add]

theorem line_ne_zero (h : ‖a‖ = 1) : line a ≠ 0 := fun e => by
  refine h.not_lt ((pi_norm_lt_iff one_pos).2 fun i => ?_)
  rw [← norm_algebraMap' Cl]; refine (res_eq_zero (entry_le h i)).1 ?_
  have k (x) := congr(eval x $e)
  simp [line, Fin.sum_univ_castSucc] at k
  have l : res (algebraMap _ Cl (a (.last 𝔪))) = 0 := by simpa using k 0
  induction i using Fin.lastCases with
  | last => exact l
  | cast i => simpa [l, Pi.single_apply] using k (Pi.single i 1)

theorem exists_wall (𝕜 : Coef) (h : ‖a‖ = 1) : ∃ Q, map (resHom 𝕜) Q = line a ∧ ∀ x, aeval x Q = Hs.wall a x :=
  ⟨∑ i, C ⟨_, 𝕜.algebraMap_mem _, entry_le h i⟩ * Fin.snoc (α := fun _ => MvPolynomial (Fin 𝔪) _) X 1 i, by simp [line, Fin.sum_univ_castSucc, resHom_apply, smul_eq_C_mul],
    fun x => by simp [Hs.wall, Fin.sum_univ_castSucc, Algebra.smul_def]; rfl⟩

theorem res_wall {x : Fin 𝔪 → Cl} (k : ∀ i, ‖x i‖₊ ≤ 1) (h : ‖a‖ = 1) :
    ‖Hs.wall a x‖₊ ≤ 1 ∧ res (Hs.wall a x) = aeval (fun i => res (x i)) (line a) := by
  obtain ⟨Q, p, q⟩ := exists_wall ⊥ h
  rw [← p, ← q]; exact res_aeval k Q

def poles (𝔪 : ℕ) : Submonoid (MvPolynomial (Fin 𝔪) κ) := .closure (line '' {a | ‖a‖ = 1})

theorem poles_le {S} : poles 𝔪 ≤ S ↔ ∀ a, ‖a‖ = 1 → line a ∈ S := Submonoid.closure_le.trans image_subset_iff
theorem poles_regular : poles 𝔪 ≤ nonZeroDivisors _ := poles_le.2 fun _ h => mem_nonZeroDivisors_of_ne_zero (line_ne_zero h)

def Plane (𝔪 : ℕ) : Type := Localization (poles 𝔪)
deriving CommRing, Algebra κ, Algebra (MvPolynomial (Fin 𝔪) κ)

instance : IsScalarTower κ (MvPolynomial (Fin 𝔪) κ) (Plane 𝔪) := inferInstanceAs (IsScalarTower κ _ (Localization (poles 𝔪)))
instance : IsLocalization (poles 𝔪) (Plane 𝔪) := inferInstanceAs (IsLocalization (poles 𝔪) (Localization (poles 𝔪)))
instance : IsDomain (Plane 𝔪) := IsLocalization.isDomain_of_le_nonZeroDivisors _ (poles_regular (𝔪 := 𝔪))

def xy (i : Fin 𝔪) : Plane 𝔪 := algebraMap (MvPolynomial (Fin 𝔪) κ) _ (X i)

theorem aeval_xy (P) : aeval xy P = algebraMap (MvPolynomial (Fin 𝔪) κ) _ P := congr($(aeval_unique (IsScalarTower.toAlgHom κ _ (Plane 𝔪))) P).symm

theorem isUnit_line (h : ‖a‖ = 1) : IsUnit (aeval xy (line a)) := aeval_xy _ ▸ IsLocalization.map_units (Plane 𝔪) ⟨_, poles_le.1 le_rfl a h⟩

theorem chart : Chart κ (xy (𝔪 := 𝔪)) where
  indep P Q h := IsLocalization.injective (Plane 𝔪) poles_regular (by simpa only [aeval_xy] using h)
  frac φ := by
    obtain ⟨p, e⟩ := IsLocalization.surj (poles 𝔪) φ
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, ⟨p.2.1, aeval_xy _⟩, IsLocalization.map_units _ _, p.1, (aeval_xy _).trans (by rw [← e, mul_comm])⟩

theorem exists_lift {B : Type} [CommRing B] [Algebra κ B] {y : Fin 𝔪 → B} (h : ∀ a, ‖a‖ = 1 → IsUnit (aeval y (line a))) :
    ∃ φ : Plane 𝔪 →ₐ[κ] B, ∀ i, φ (xy i) = y i :=
  ⟨IsLocalization.liftAlgHom (M := poles 𝔪) (f := aeval y) fun q => (poles_le (S := (IsUnit.submonoid B).comap (aeval y))).2 h q.2,
    fun i => (IsLocalization.lift_eq ..).trans (aeval_X ..)⟩

theorem point_ext {φ ψ : Plane 𝔪 →ₐ[κ] κ} (h : ∀ i, φ (xy i) = ψ (xy i)) : φ = ψ := IsLocalization.algHom_ext (poles 𝔪) (algHom_ext h)

theorem subalgebra_eq_top {S : Subalgebra κ (Plane 𝔪)} (h : ∀ i, xy i ∈ S) (k : ∀ a ∈ lines 𝔪, ∃ φ ∈ S, aeval xy (line a) * φ = 1) : S = ⊤ := by
  refine Algebra.eq_top_iff.2 fun φ => ?_
  obtain ⟨⟨P, Q, m⟩, e⟩ := IsLocalization.surj (poles 𝔪) φ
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

variable {z : Hs 𝔪}

theorem coord_le (m : z ∈ region (Hs 𝔪) 0) (i) : ‖coord z i‖₊ ≤ 1 := m.1 i

theorem nnnorm_form (m : z ∈ region (Hs 𝔪) 0) (h : ‖a‖ = 1) : ‖z.form a‖₊ = 1 := by
  have w : Hs.wall a ∈ walls (P := Hs 𝔪) := ⟨a, h, rfl⟩
  rw [← Hs.wall_coord']
  exact (res_wall (coord_le m) h).1.antisymm ((inv_le_one₀ (nnnorm_pos.2 (wall_ne_zero w z))).1 (by simpa using m.2 _ w))

theorem exists_ev (z : region (Hs 𝔪) 0) : ∃ φ : Plane 𝔪 →ₐ[κ] κ, ∀ i, φ (xy i) = res (coord z.1 i) := exists_lift fun a h => by
  rw [← (res_wall (coord_le z.2) h).2, isUnit_iff_ne_zero, res_ne_zero, Hs.wall_coord', nnnorm_form z.2 h]

def ev (z : region (Hs 𝔪) 0) : Plane 𝔪 →ₐ[κ] κ := (exists_ev z).choose

@[simp] theorem ev_xy (z) (i : Fin 𝔪) : ev z (xy i) = res (coord z.1 i) := (exists_ev z).choose_spec i

theorem ev_aeval (z) (P : MvPolynomial (Fin 𝔪) κ) : ev z (aeval xy P) = aeval (fun i => res (coord z.1 i)) P := by simp only [comp_aeval_apply, ev_xy]

theorem ev_surjective : Surjective (ev (𝔪 := 𝔪)) := fun φ => by
  choose x l e using fun i => exists_res (φ (xy i))
  have k : ∀ w ∈ walls (P := Hs 𝔪), ‖w x‖₊ = 1 := forall_mem_image.2 fun a h => by
    rw [← res_ne_zero, (res_wall l h).2]; simpa only [comp_aeval_apply, e] using ((isUnit_line h).map φ).ne_zero
  obtain ⟨z, rfl⟩ := (exists_coord (P := Hs 𝔪) x).2 fun w m c => by simpa [c] using k w m
  exact ⟨⟨z, l, fun w m => by simp [k w m]⟩, point_ext fun i => by simp [e]⟩

theorem plane_ext {φ ψ : Plane 𝔪} (h : ∀ z, ev z φ = ev z ψ) : φ = ψ := by
  obtain ⟨⟨P, Q⟩, e⟩ := IsLocalization.surj (poles 𝔪) (φ - ψ)
  have : P * ∏ a ∈ lines 𝔪, line a = 0 := MvPolynomial.funext fun y => by
    rw [map_mul, map_prod, map_zero, mul_eq_zero, or_iff_not_imp_right]; intro n
    obtain ⟨π, k⟩ := exists_lift (y := y) fun a h => let ⟨b, m, e⟩ := exists_line_eq h; e ▸ (Finset.prod_ne_zero_iff.1 n b m).isUnit
    obtain ⟨z, rfl⟩ := ev_surjective π
    simpa only [map_mul, map_sub, h, sub_self, zero_mul, ← aeval_xy, comp_aeval_apply, k, aeval_eq_eval] using congr(ev z $e).symm
  obtain rfl := eq_zero_of_ne_zero_of_mul_right_eq_zero (Finset.prod_ne_zero_iff.2 fun a m => line_ne_zero (norm_lines m)) this
  rwa [map_zero, (IsLocalization.map_units (Plane 𝔪) Q).mul_left_eq_zero, sub_eq_zero] at e

end SteinbergForms.Lam.Vertex

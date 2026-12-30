import Gln.GaussianModel.QuaternionForms.Spectral.Points.Defs
import Gln.GaussianModel.QuaternionForms.ValuedField.Main
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Theorems

noncomputable section
namespace QuaternionForms.Pt
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal

variable {E E' R R' R'' : Type} [VField E] [VField E'] [NRing R] [NRing R'] [NRing R''] {x x' : Pt R} {a b : R} {s s' c c' : ℝ} {α : Type*}

theorem dvd_of_rks_eq {a d : 𝒪 E} (h : d ∣ a) (e : ∀ s, rks s (a : E) = rks s (d : E)) : a ∣ d := by
  obtain ⟨q, hq⟩ : (a : E) ∣ d := by obtain ⟨c, rfl⟩ := h; exact mul_dvd_of_rank (rank_le_of_rks fun s => (e s).ge)
  rw [← 𝒪.coe_divides] at h ⊢
  refine (isClosed_divides (a : E)).closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_)
  obtain ⟨s, l, n⟩ := (((tendsto_rks_atTop (a : E)).eventually_const_lt (sub_lt_self _ p)).and (eventually_ge_atTop 0)).exists
  obtain ⟨τ, w, t⟩ := exists_within_apart E (lt_add_one s) ((a : E), (d : E))
  obtain ⟨a', ra⟩ := exists_isRow (a : E) τ
  obtain ⟨d', rd⟩ := exists_isRow (d : E) τ
  have wd : Within 0 (s + 1) d' := by simpa [n] using rd.within (r := 0) d.v_nonneg w
  have k : QuaternionForms.len a' = QuaternionForms.len d' := by simp only [QuaternionForms.len, ra.rks_eq (apart_prod.1 t).1.symm, rd.rks_eq (apart_prod.1 t).2.symm, e]
  obtain ⟨c, i, rfl⟩ := ra.divides (rd.left.trans h) rd.right
  lift c to 𝒪 E using i
  rw [QuaternionForms.len_mul wd.le c.v_nonneg] at k
  obtain ⟨u, i⟩ := (𝒪.len_eq_zero.1 ((ENNReal.add_right_inj wd.hasMean.len).1 (k.trans (add_zero _).symm))).exists_right_inv
  obtain ⟨z, vz, hz⟩ : d' * c ∣ᵥ d := Divides.trans ⟨u, u.v_nonneg, by rw [mul_assoc, ← 𝒪.coe_mul, i]; simp⟩ rd.left
  obtain ⟨x, y, vx, vy, f⟩ := ra.span
  obtain ⟨b, sp⟩ := exists_splits s (a : E)
  have m : a * (q - x * z) = τ * (y * z) := by rw [mul_sub, ← hq, hz, f]; noncomm_ring
  have : 0 ≤ v (b * (a * (q - x * z))) :=
    m ▸ le_v_mul_of_le (r := 0) sp.inv (w.le.trans (v_le_mul_right (v_mul_nonneg vy vz) τ)) (by simp)
  refine ⟨_, ⟨_, le_v_add (v_mul_nonneg vx vz) this, rfl⟩, ?_⟩
  rw [dist_eq_norm, show (d : E) - a * (x * z + b * (a * (q - x * z))) = (a - a * b * a) * (q - x * z) by rw [hq]; noncomm_ring]
  grw [rank_mul_le_left, sp.rank_rest]; linarith

theorem exists_row [HasConst R] (a b : R) : ∃ γ, ∀ (E : Type) [VField E] (y : R →ᵣ 𝒪 E), y (a + b * γ) ∣ y a ∧ y (a + b * γ) ∣ y b :=
  let ⟨_, _, c, s⟩ := HasConst.out (R := R)
  let ⟨γ, g⟩ := s.exists_generic (toFinite {a, b}).countable
  ⟨c γ, fun _ _ y => ⟨𝒪.coe_divides.1 (g.isRow_point y).left, 𝒪.coe_divides.1 (g.isRow_point y).right⟩⟩

theorem exists_lowest [HasConst R] (a : R) {r : ℝ} (p : 0 ≤ r) (l : r ≤ 1) :
    ∃ b : R, ∀ (x : Pt R) s, 0 ≤ s → rks s (x b) = min r (rks s (x a)) + (1 - r) := by
  obtain ⟨k, _, c, h⟩ := HasConst.out (R := R)
  obtain ⟨e, i, rfl⟩ := exists_idempotent (R := k) p l
  obtain ⟨γ, g⟩ := h.exists_generic (toFinite {c e, a}).countable
  obtain ⟨δ, d⟩ := h.exists_generic (toFinite {c e * c γ * a, c e}).countable
  refine ⟨c e * c γ * a * c δ * c e + (1 - c e), fun x s n => ?_⟩
  have j : x (c e) * x (c e) = x (c e) := by simpa using congrArg (fun e => x (c e)) i
  have r : ‖x (c e)‖ = ‖e‖ := (x.hom.comp c).rank_coe_map e
  have g := (g.point x.hom (A' := {x (c e), x a}) (by simp [image_pair])).rks_idem_mul j (𝒪.v_nonneg _) s
  have d := (d.point x.hom (A' := {x (c e) * x (c γ) * x a, x (c e)}) (by simp [image_pair])).rks_mul_idem j (𝒪.v_nonneg _) s
  have o := rks_add_of_blocks (a := x (c e)) (b := 1 - x (c e)) (𝒪.v_nonneg _) (𝒪.v_nonneg _) j (by simp [mul_sub, j]) j (by simp [sub_mul, j]) s
  simp only [add_sub_cancel, rks_one, n, ite_true, rks_idem j n, r] at o
  simp only [map_add, map_sub, map_mul, map_one]; push_cast
  rw [rks_add_of_blocks (x.hom (c e)).v_nonneg (x.hom (c e)).v_nonneg (by simp [← mul_assoc, j]) (by simp [mul_sub, j])
    (by simp [mul_assoc, j]) (by simp [sub_mul, j]), d, g, r, ← min_assoc, min_self]
  linarith

theorem exists_complete (x : Pt R) : ∃ (E : Type) (_ : VField E) (_ : VComplete E) (y : R →ᵣ 𝒪 E), y.pt = x :=
  ⟨_, _, inferInstance, (Completed.of x.Field).int.comp x.hom, by simp⟩

instance complete (x : Pt R) : VComplete x.Field := by obtain ⟨E, _, _, y, rfl⟩ := x.exists_complete; exact complete_field y

theorem ext_rks (h : ∀ s a, 0 ≤ s → rks s (x a) = rks s (x' a)) : x = x' := by
  ext s a
  simp only [← lenTo_hom]
  exact setIntegral_congr_fun measurableSet_Ioc fun r m => by simp only [h r a m.1.le]

@[simp] theorem len_hom (x : Pt R) (a) : QuaternionForms.len (x a) = x.len a := by rw [← NHom.len_pt, pt_hom]

section
variable (y : R →ᵣ 𝒪 E)

@[simp] theorem len_pt : y.pt.len a = QuaternionForms.len (y a : E) := y.len_pt a
@[simp] theorem rks_pt : rks s (y.pt a) = rks s (y a : E) := rks_eq_of_lenTo (by simp) (by simp) (by simp) s
@[simp] theorem v_pt : v (y.pt a) = v (y a : E) := (v_le_v_of_rks (by simp)).antisymm (v_le_v_of_rks (by simp))
@[simp] theorem rank_pt : ‖y.pt a‖ = ‖(y a : E)‖ := (rank_le_of_rks (by simp)).antisymm (rank_le_of_rks (by simp))
@[simp] theorem within_pt : Within s s' (y.pt a) ↔ Within s s' (y a : E) := by simp [within_iff_rks]

@[simp] theorem hom_pt_eq_zero : y.pt.hom a = 0 ↔ y a = 0 := by simp only [𝒪.ext_iff, 𝒪.coe_zero, ← v_eq_top, v_pt]
@[simp] theorem hom_pt_inj : y.pt.hom a = y.pt.hom b ↔ y a = y b := by simpa only [map_sub, sub_eq_zero] using hom_pt_eq_zero y (a := a - b)
@[simp] theorem isUnit_hom_pt : IsUnit (y.pt.hom a) ↔ IsUnit (y a) := by simp only [𝒪.isUnit_iff_within, within_pt]

@[simp] theorem hom_pt_dvd [HasConst R] : y.pt.hom a ∣ y.pt.hom b ↔ y a ∣ y b := by
  obtain ⟨γ, h⟩ := exists_row a b
  have (E : Type) [VField E] (y : R →ᵣ 𝒪 E) : y a ∣ y b ↔ ∀ s, rks s (y a : E) = rks s (y (a + b * γ) : E) :=
    ⟨fun d s => ((𝒪.coe_divides.2 (h E y).1).rks_le s).antisymm ((𝒪.coe_divides.2 (by simpa using d.mul_right (y γ))).rks_le s),
      fun e => (dvd_of_rks_eq (h E y).1 e).trans (h E y).2⟩
  simp only [this, rks_pt]

@[simp] theorem pt_int_comp (j : E →ᵥ E') : (j.int.comp y).pt = y.pt := j.pt_comp y

end

section
variable (φ : R →ᵣ R') (x : Pt R')

theorem comap_eq : x.comap φ = (x.hom.comp φ).pt := by rw [← comap_pt, pt_hom]
@[simp] theorem comap_id : x.comap (.id R') = x := (rfl)
@[simp] theorem comap_comap (ψ : R'' →ᵣ R) : (x.comap φ).comap ψ = x.comap (φ.comp ψ) := (rfl)
@[simp] theorem rks_comap : rks s (x.comap φ a) = rks s (x (φ a)) := by rw [comap_eq]; simp
@[simp] theorem v_comap : v (x.comap φ a) = v (x (φ a)) := by rw [comap_eq]; simp
@[simp] theorem rank_comap : ‖x.comap φ a‖ = ‖x (φ a)‖ := by rw [comap_eq]; simp
@[simp] theorem within_comap : Within s s' (x.comap φ a) ↔ Within s s' (x (φ a)) := by rw [comap_eq]; simp
@[simp] theorem hom_comap_inj : (x.comap φ).hom a = (x.comap φ).hom b ↔ x.hom (φ a) = x.hom (φ b) := by rw [comap_eq]; simp
@[simp] theorem hom_comap_dvd [HasConst R] : (x.comap φ).hom a ∣ (x.comap φ).hom b ↔ x.hom (φ a) ∣ x.hom (φ b) := by rw [comap_eq]; simp

theorem comap_injective (h : Surjective φ) : Injective (comap φ) := fun x y e => by
  ext s a; obtain ⟨b, rfl⟩ := h a; exact congrArg (·.lenTo s b) e

end

@[simp] theorem lenTo_nonneg (x : Pt R) (s a) : 0 ≤ x.lenTo s a := x.lenTo_hom s a ▸ QuaternionForms.lenTo_nonneg ..
theorem lenTo_le (x : Pt R) (p : 0 ≤ s) (a) : x.lenTo s a ≤ s := x.lenTo_hom s a ▸ QuaternionForms.lenTo_le p _
theorem lenTo_zero (x : Pt R) (p : 0 ≤ s) : x.lenTo s 0 = s := by simp only [← lenTo_hom, map_zero]; simpa
theorem lenTo_mono (x : Pt R) (a) : Monotone (x.lenTo · a) := fun _ _ l => by simpa using QuaternionForms.lenTo_mono (x a) l
theorem lenTo_le_len (x : Pt R) (s a) : ENNReal.ofReal (x.lenTo s a) ≤ x.len a := by simpa using QuaternionForms.lenTo_le_len s (x a)
@[simp] theorem lenTo_smul (x : Pt R) (g : 𝔖) : x.lenTo s (g • a) = x.lenTo s a := by simp only [← lenTo_hom, map_smul]; simp
@[simp] theorem len_smul (x : Pt R) (g : 𝔖) : x.len (g • a) = x.len a := by simp [Pt.len]
@[simp] theorem len_one (x : Pt R) : x.len 1 = 0 := by simp only [← len_hom, map_one]; simp
@[simp] theorem len_zero (x : Pt R) : x.len 0 = ∞ := by simp only [← len_hom, map_zero]; simp
@[simp] theorem len_mul (x : Pt R) (a b) : x.len (a * b) = x.len a + x.len b := by simp only [← len_hom, map_mul]; simp [QuaternionForms.len_mul]
theorem len_isPow (x : Pt R) {n : ℕ} (p : IsPow a n b) : x.len b = n * x.len a := by induction p <;> simp [add_mul, *]

end QuaternionForms.Pt

import Gln.GaussianModel.RationalPoints.Construction.Family.LinearSystem.Dimension

noncomputable section
namespace GaussianFoundations.Points.Construction
open Finsupp Module Filter Roch
variable {k : Type} [Field k] [Ground k]

def IsSystem (U : Submodule k (M k → k)) (a : ℤ) : Prop :=
  ∃ (m : M k → k) (D : M k →₀ ℤ), (∀ p, m p ≠ 0) ∧ D.degree = a ∧ U = scaled m (Sec D)

variable {D E : M k →₀ ℤ} {U U' W : Submodule k (M k → k)} {a b : ℤ} {S : Finset (M k)} {f g m : M k → k} {u : M k}

theorem isSystem_sec (D : M k →₀ ℤ) : IsSystem (Sec D) D.degree := ⟨1, D, by simp⟩

theorem forms_eq_sec (d : Idx (M k) →₀ ℕ) : ∃ m : M k → k, (∀ p, m p ≠ 0) ∧ Points.forms d = scaled m (Sec (single 0 (2 * d ()))) :=
  ⟨1, by simp, by rw [scaled_one, forms_eq]⟩

theorem isSystem_forms (d : Idx (M k) →₀ ℕ) : IsSystem (Points.forms d) (2 * d ()) := (forms_eq_sec d).imp fun _ h => ⟨_, h.1, degree_single .., h.2⟩

namespace IsSystem

protected theorem finite (h : IsSystem U a) : FiniteDimensional k U := by obtain ⟨m, D, -, -, rfl⟩ := h; exact Module.Finite.map ..

theorem finrank_eq (h : IsSystem U a) (n : 0 < a) : (finrank k U : ℤ) = a := by
  obtain ⟨m, D, z, rfl, rfl⟩ := h; rw [finrank_scaled_sec (.of_forall z), finrank_sec n]

theorem eq_bot (h : IsSystem U a) (n : a < 0) : U = ⊥ := by obtain ⟨m, D, -, rfl, rfl⟩ := h; simp [sec_eq_bot_of_neg n, scaled]

theorem finrank_le_one (h : IsSystem U 0) : finrank k U ≤ 1 := by
  obtain ⟨m, D, z, d, rfl⟩ := h
  have e := finrank_vanishing_sec (D + divOf {0}) {0}
  rw [add_sub_cancel_right] at e
  rw [finrank_scaled_sec (.of_forall z), ← e]
  exact (Submodule.finrank_mono inf_le_left).trans (by zify; rw [finrank_sec] <;> simp [d])

theorem interpolates (h : IsSystem U a) (n : S.card < a) : Interpolates U S := fun v => by
  obtain ⟨m, D, z, rfl, rfl⟩ := h
  obtain ⟨f, a, e⟩ := interpolates_sec n (v / m)
  exact ⟨m * f, ⟨f, a, rfl⟩, fun p h => by simp [e p h, mul_div_cancel₀ _ (z p)]⟩

theorem eventually_ne_zero (h : IsSystem U a) (hf : f ∈ U) (n : f ≠ 0) : ∀ᶠ p in cofinite, f p ≠ 0 := by
  obtain ⟨m, D, z, -, rfl⟩ := h
  obtain ⟨f, a, rfl⟩ := mem_scaled.1 hf
  exact (eventually_ne_zero_of_mem_sec a (right_ne_zero_of_mul n)).mono fun p => mul_ne_zero (z p)

theorem determined (h : IsSystem U a) (n : a < S.card) : Determined U S := by
  obtain ⟨m, D, z, rfl, rfl⟩ := h; rw [determined_iff, vanishing_scaled z, determined_iff.1 (determined_sec n), scaled, Submodule.map_bot]

protected theorem scaled (h : IsSystem U a) (n : ∀ p, m p ≠ 0) : IsSystem (scaled m U) a :=
  let ⟨m', D, z, d, e⟩ := h; ⟨m * m', D, fun p => mul_ne_zero (n p) (z p), d, by rw [e, scaled_scaled]⟩

theorem exists_mul_le (h : IsSystem U a) (h' : IsSystem U' b) : ∃ W, IsSystem W (a + b) ∧ U * U' ≤ W := by
  obtain ⟨m, D, z, rfl, rfl⟩ := h
  obtain ⟨m', E, z', rfl, rfl⟩ := h'
  exact ⟨_, ⟨m * m', D + E, by simp [*], map_add .., rfl⟩, scaled_mul_scaled.trans_le (Submodule.map_mono (sec_mul_le D E))⟩

protected theorem vanishing (h : IsSystem U a) (S : Finset (M k)) : ∃ W, IsSystem W (a - S.card) ∧ vanishing U S = scaled (theta S) W := by
  obtain ⟨m, D, z, rfl, rfl⟩ := h
  exact ⟨_, ⟨m, D - divOf S, z, by simp, rfl⟩, by rw [vanishing_scaled z, vanishing_sec, scaled_scaled, scaled_scaled, mul_comm]⟩

protected theorem add (h : IsSystem U a) (c : M k) : IsSystem (composed (· + c) U) a := by
  obtain ⟨m, D, z, rfl, rfl⟩ := h
  rw [composed_scaled, composed_add_sec_eq]; exact ⟨_, _, fun _ => z _, by simp, rfl⟩

protected theorem neg (h : IsSystem U a) : IsSystem (composed (-·) U) a := by
  obtain ⟨m, D, z, rfl, rfl⟩ := h
  obtain ⟨m', z', e⟩ := composed_neg_sec D
  rw [composed_scaled]; exact .scaled ⟨m', _, z', by simp, e⟩ fun _ => z _

theorem exists_translate (h : IsSystem U a) (h' : IsSystem U' a) (n : a ≠ 0) :
    ∃ (c : M k) (m : M k → k), (∀ p, m p ≠ 0) ∧ U' = scaled m (composed (· + c) U) := by
  obtain ⟨m, D, z, rfl, rfl⟩ := h
  obtain ⟨m', E, z', d, rfl⟩ := h'
  obtain ⟨c, e : D.degree • c = _⟩ := zsmul_surjective n (divSum D - divSum E)
  obtain ⟨r, h, w⟩ := exists_unit_sec (E := E - D.mapDomain (· - c)) (by simp [d]) (by simp [divSum_translate, e])
  refine ⟨c, fun p => m' p * r p / m (p + c), by simp [*], ?_⟩
  rw [composed_scaled, composed_add_sec_eq, ← add_sub_cancel (D.mapDomain (· - c)) E, ← scaled_sec h w, scaled_scaled, scaled_scaled]
  congr 1; ext p; simp [z]

theorem pencil (h : IsSystem U a) (h' : IsSystem U' b) (le : W ≤ U) (free : ∀ p, ∃ f ∈ W, f p ≠ 0) (n : a < b) :
    IsSystem (W * U') (a + b) := by
  obtain ⟨m, D, z, rfl, rfl⟩ := h
  obtain ⟨m', E, z', rfl, rfl⟩ := h'
  refine ⟨m * m', D + E, by simp [*], map_add .., ?_⟩
  rw [← scaled_inv_scaled (U := W) (m := m⁻¹) (by simpa), inv_inv, scaled_mul_scaled, mul_sec_eq _ _ n]
  · exact (Submodule.map_mono le).trans (scaled_inv_scaled z).le
  · exact fun p => let ⟨f, a, n⟩ := free p; ⟨m⁻¹ * f, ⟨f, a, rfl⟩, by simp [z, n]⟩

theorem regularAt (h : IsSystem U a) (hf : f ∈ U) (hg : g ∈ U) (n : g u ≠ 0) : RegularAt (fun p => f p / g p) u := by
  obtain ⟨m, D, z, -, rfl⟩ := h
  obtain ⟨f, a, rfl⟩ := mem_scaled.1 hf
  obtain ⟨g, b, rfl⟩ := mem_scaled.1 hg
  simpa [mul_div_mul_left _ _ (z _)] using (pole_zero.1 (sub_self (D u) ▸ (mem_sec.1 a u).div (mem_sec.1 b u) (right_ne_zero_of_mul n))).regularAt

end IsSystem

theorem exists_free_sec {ι : Type*} {r : ι → M k → k} (h : ∀ i, r i ∈ Sec D) (n : ∃ i, r i ≠ 0) :
    ∃ E ≤ D, ∃ f : ι → M k → k, (∀ i, f i ∈ Sec E) ∧ (∀ p, ∃ i, f i p ≠ 0) ∧ ∀ᶠ p in cofinite, ∀ i, r i p = f i p := by
  induction d : (D.degree + 1).toNat generalizing D r with
  | zero => exact n.elim fun i n => (n ((sec_eq_bot_of_neg (by omega)).le (h i))).elim
  | succ j ih =>
    by_cases! z : ∀ p, ∃ i, r i p ≠ 0
    · exact ⟨D, le_rfl, r, h, z, by simp⟩
    obtain ⟨p, z⟩ := z
    choose g a e using fun i => mem_scaled.1 ((vanishing_sec D {p}).le (mem_vanishing.2 ⟨h i, by simp [z]⟩))
    obtain ⟨E, l, f, b, c, q⟩ := ih a (n.imp fun i n => right_ne_zero_of_mul (e i ▸ n)) (by simp; omega)
    exact ⟨E, l.trans (by simp), f, b, c, by filter_upwards [q, eventually_theta {p}] with p q t i; simp [← e, t, q]⟩

theorem exists_sec_of_le (h : f ∈ Sec D) (l : D ≤ E) : ∃ g ∈ Sec E, ∀ᶠ p in cofinite, g p = f p :=
  ⟨_, add_sub_cancel D E ▸ mul_mem_sec h (theta_support_mem_sec (sub_nonneg.2 l)), (eventually_theta (E - D).support).mono fun p e => by simp [e]⟩

theorem RegularAt.exists_sec (h : RegularAt f u) : ∃ D, ∃ g ∈ Sec D, ∀ᶠ p in cofinite, f p = g p := by
  obtain ⟨d, b, B, n, A⟩ := h
  obtain ⟨E, -, g, a, z, e⟩ := exists_free_sec (fun _ : Unit => form_mem_sec B) ⟨(), Function.ne_iff.2 ⟨u, n⟩⟩
  replace z (p) : g () p ≠ 0 := (z p).choose_spec
  exact ⟨_, _, mul_mem_sec (inv_mem_sec (a ()) z) (form_mem_sec A), e.mono fun p e => by simp [e (), z]⟩

theorem exists_common_sec {ι : Type*} [Finite ι] {r : ι → M k → k} (h : ∀ i, ∃ u, RegularAt (r i) u) :
    ∃ D ≥ 0, ∃ f : ι → M k → k, (∀ i, f i ∈ Sec D) ∧ ∀ᶠ p in cofinite, ∀ i, r i p = f i p := by
  choose D g a e using fun i => (h i).choose_spec.exists_sec
  obtain ⟨E, l⟩ := Finite.exists_le D
  choose f b q using fun i => exists_sec_of_le (a i) (le_sup_of_le_left (b := 0) (l i))
  exact ⟨_, le_sup_right, f, b, eventually_all.2 fun i => EventuallyEq.trans (e i) (.symm (q i))⟩

theorem exists_denominator {ι : Type} [Finite ι] {r : ι → M k → k} (h : ∀ i, ∃ u, RegularAt (r i) u) :
    ∃ (D : M k →₀ ℤ) (f : ι → M k → k), ∃ g ∈ Sec D, g ≠ 0 ∧ (∀ i, f i ∈ Sec D) ∧ ∀ᶠ p in cofinite, g p ≠ 0 ∧ ∀ i, r i p = f i p / g p := by
  obtain ⟨D, l, f, a, e⟩ := exists_common_sec h
  have t := eventually_theta D.support
  exact ⟨D, f, _, theta_support_mem_sec l, fun z => by simpa [z] using t.exists, a, by filter_upwards [e, t] with p e t; simp [e, t]⟩

theorem exists_free_system {ι : Type} [Finite ι] {r : ι → M k → k} (h : ∀ i, ∃ u, RegularAt (r i) u) (n : ∃ᶠ p in cofinite, ∃ i, r i p ≠ 0) :
    ∃ (D : M k →₀ ℤ) (f : ι → M k → k), (∀ i, f i ∈ Sec D) ∧ (∀ p, ∃ i, f i p ≠ 0) ∧ ∀ᶠ p in cofinite, ∀ i, r i p = f i p := by
  obtain ⟨D, -, g, a, e⟩ := exists_common_sec h
  obtain ⟨p, ⟨i, n⟩, q⟩ := (n.and_eventually e).exists
  obtain ⟨E, -, f, b, z, e'⟩ := exists_free_sec a ⟨i, Function.ne_iff.2 ⟨p, q i ▸ n⟩⟩
  exact ⟨E, f, b, z, by filter_upwards [e, e'] with p e e' i using (e i).trans (e' i)⟩

end GaussianFoundations.Points.Construction

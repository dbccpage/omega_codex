import Gln.GaussianModel.RationalPoints.Construction.Family.LinearSystem.Local

noncomputable section
namespace GaussianFoundations.Points.Construction
open Finsupp Filter Roch
variable {k : Type} [Field k] [Ground k] {D E : M k →₀ ℤ} {a b : ℤ} {S : Finset (M k)} {f g m : M k → k} {u : M k} {c c' : k}

namespace Roch

def Pole (f : M k → k) (u : M k) (a : ℤ) (c : k) : Prop := Lim (fun p => f p * unif (p - u) ^ a) u c

theorem pole_zero : Pole f u 0 c ↔ Lim f u c := by simp [Pole]
theorem pole_one (n : ℕ) : Pole (fun _ => 1) u n (0 ^ n) := by simpa [Pole] using (lim_unif_sub u).pow n

namespace Pole
theorem congr (h : Pole f u a c) (e : ∀ᶠ p in cofinite, g p = f p) : Pole g u a c := Lim.congr h (e.mono fun _ e => by rw [e])
theorem mul (h : Pole f u a c) (h' : Pole g u b c') : Pole (fun p => f p * g p) u (a + b) (c * c') :=
  (Lim.mul h h').congr ((unif_sub_ne_zero u).mono fun p n => by rw [zpow_add₀ n]; ring)
theorem inv (h : Pole f u a c) (n : c ≠ 0) : Pole (fun p => (f p)⁻¹) u (-a) c⁻¹ := by simpa only [Pole, zpow_neg, mul_inv] using Lim.inv h n
theorem div (h : Pole f u a c) (h' : Pole g u b c') (n : c' ≠ 0) : Pole (fun p => f p / g p) u (a - b) (c / c') := by
  simpa only [div_eq_mul_inv, sub_eq_add_neg] using h.mul (h'.inv n)
theorem lower (h : Pole f u a 0) : ∃ c, Pole f u (a - 1) c :=
  (Lim.div_unif h).imp fun _ h => h.congr ((unif_sub_ne_zero u).mono fun p n => by rw [zpow_sub_one₀ n]; ring)

theorem eventually (h : Pole f u a c) : ∀ᶠ p in cofinite, Lim f p (f p) := by
  filter_upwards [Lim.eventually h, (lim_unif_sub u).eventually, unif_sub_ne_zero u] with p l l' n
  have : Lim (fun p => unif (p - u) ^ a) p (unif (p - u) ^ a) := by
    obtain ⟨a, rfl | rfl⟩ := a.eq_nat_or_neg
    exacts [by simpa using l'.pow a, by simpa using (l'.pow a).inv (pow_ne_zero _ n)]
  exact ((l.div this (zpow_ne_zero _ n)).cast (by field_simp)).congr ((unif_sub_ne_zero u).mono fun p n => by field_simp)
end Pole
end Roch

@[irreducible] def Sec {k : Type} [Field k] [Ground k] (D : M k →₀ ℤ) : Submodule k (M k → k) where
  carrier := {f | ∀ u, Pole f u (D u) (f u)}
  zero_mem' u := by simpa [Pole] using .const 0
  add_mem' h h' u := by simpa [Pole, add_mul] using Lim.add (h u) (h' u)
  smul_mem' c _ h u := by simpa [Pole, mul_assoc] using (Lim.const c).mul (h u)

theorem mem_sec : f ∈ Sec D ↔ ∀ u, Pole f u (D u) (f u) := by unfold Sec; rfl

theorem Roch.of_poles (h : ∀ u, Pole f u (D u) (g u)) : g ∈ Sec D ∧ ∀ᶠ p in cofinite, g p = f p := by
  have : ∀ᶠ p in cofinite, g p = f p := by
    filter_upwards [(h 0).eventually, D.support.eventually_cofinite_notMem] with p l z using (pole_zero.1 (notMem_support_iff.1 z ▸ h p)).unique l
  exact ⟨mem_sec.2 fun u => (h u).congr this, this⟩

theorem eventually_ne_zero_of_mem_sec (h : f ∈ Sec D) (n : f ≠ 0) : ∀ᶠ p in cofinite, f p ≠ 0 :=
  let ⟨u, n⟩ := Function.ne_iff.1 n; (Lim.ne_zero (mem_sec.1 h u) n).mono fun _ => left_ne_zero_of_mul

theorem sec_ext (h : f ∈ Sec D) (h' : g ∈ Sec D) (e : ∃ᶠ p in cofinite, f p = g p) : f = g :=
  by_contra fun n => e ((eventually_ne_zero_of_mem_sec (sub_mem h h') (sub_ne_zero.2 n)).mono fun _ => sub_ne_zero.1)

theorem const_mem_sec (c : k) : (fun _ : M k => c) ∈ Sec 0 := mem_sec.2 fun _ => pole_zero.2 (.const c)
theorem mul_mem_sec (h : f ∈ Sec D) (h' : g ∈ Sec E) : f * g ∈ Sec (D + E) := mem_sec.2 fun u => (mem_sec.1 h u).mul (mem_sec.1 h' u)
theorem sec_mul_le (D E : M k →₀ ℤ) : Sec D * Sec E ≤ Sec (D + E) := Submodule.mul_le.2 fun _ h _ => mul_mem_sec h

theorem prod_mem_sec {ι : Type*} {s : Finset ι} {f : ι → M k → k} {D : ι → M k →₀ ℤ} (h : ∀ i ∈ s, f i ∈ Sec (D i)) :
    ∏ i ∈ s, f i ∈ Sec (∑ i ∈ s, D i) := by
  induction s using Finset.cons_induction with
  | empty => exact const_mem_sec 1
  | cons i s _ ih => rw [Finset.prod_cons, Finset.sum_cons]; rw [Finset.forall_mem_cons] at h; exact mul_mem_sec h.1 (ih h.2)

theorem inv_mem_sec (h : m ∈ Sec E) (n : ∀ p, m p ≠ 0) : m⁻¹ ∈ Sec (-E) := mem_sec.2 fun u => (mem_sec.1 h u).inv (n u)

theorem scaled_sec_le (h : m ∈ Sec E) (D) : scaled m (Sec D) ≤ Sec (D + E) := by rintro _ ⟨f, a, rfl⟩; exact add_comm E D ▸ mul_mem_sec h a

theorem scaled_sec (h : m ∈ Sec E) (n : ∀ p, m p ≠ 0) (D) : scaled m (Sec D) = Sec (D + E) :=
  (scaled_sec_le h D).antisymm fun f a => mem_scaled.2 ⟨f * m⁻¹, by simpa using mul_mem_sec a (inv_mem_sec h n), by ext p; have := n p; simp [field]⟩

theorem eventually_theta (S : Finset (M k)) : ∀ᶠ p in cofinite, theta S p = 1 := S.eventually_cofinite_notMem.mono fun _ => theta_eq_one

theorem theta_support_mem_sec (h : 0 ≤ D) : theta D.support ∈ Sec D := mem_sec.2 fun u => by
  obtain ⟨n, e⟩ := Int.eq_ofNat_of_zero_le (h u)
  convert (pole_one n).congr (eventually_theta D.support)
  by_cases z : n = 0 <;> simp [theta, e, z]

theorem theta_mem_sec (S : Finset (M k)) : theta S ∈ Sec (divOf S) := by
  rw [theta_eq_prod]; exact prod_mem_sec fun p _ => by simpa using theta_support_mem_sec (D := single p 1) (by simp)

theorem vanishing_sec (D : M k →₀ ℤ) (S) : vanishing (Sec D) S = scaled (theta S) (Sec (D - divOf S)) := by
  classical
  ext f; rw [mem_vanishing, mem_scaled]; constructor
  · rintro ⟨h, z⟩
    have (u : M k) : ∃ c, Pole f u ((D - divOf S) u) c ∧ theta S u * c = f u := by
      by_cases m : u ∈ S <;> simp [divOf_apply, theta, m]
      exacts [⟨(z u m ▸ mem_sec.1 h u).lower, (z u m).symm⟩, mem_sec.1 h u]
    choose g a e using this
    exact ⟨g, (of_poles a).1, funext e⟩
  · rintro ⟨g, h, rfl⟩; exact ⟨by simpa using mul_mem_sec (theta_mem_sec S) h, by simp +contextual⟩

omit [Ground k] in
theorem divSum_translate (D : M k →₀ ℤ) (c : M k) : divSum (D.mapDomain (· - c)) = divSum D - D.degree • c := by
  induction D using induction_linear <;> simp [mapDomain_add, smul_sub, add_smul, *]; abel

theorem add_mem_sec (h : f ∈ Sec D) (c : M k) : (fun p => f (p + c)) ∈ Sec (D.mapDomain (· - c)) := mem_sec.2 fun u => by
  obtain ⟨u, rfl⟩ := (Equiv.subRight c).surjective u
  rw [Equiv.subRight_apply, mapDomain_apply_of_injective (f := (· - c)) sub_left_injective]
  simpa [Pole, sub_sub_eq_add_sub] using Lim.comp (mem_sec.1 h u) (· + c) (sub_add_cancel u c) (add_left_injective c)

theorem composed_add_sec_eq (D : M k →₀ ℤ) (c : M k) : composed (· + c) (Sec D) = Sec (D.mapDomain (· - c)) :=
  le_antisymm (by rintro _ ⟨f, h, rfl⟩; exact add_mem_sec h c) fun f h => mem_composed.2
    ⟨fun p => f (p + -c), by simpa [← mapDomain_comp, Function.comp_def, ← Function.id_def] using add_mem_sec h (-c), by simp⟩

theorem composed_add_sec (D : M k →₀ ℤ) (c : M k) :
    ∃ m : M k → k, (∀ p, m p ≠ 0) ∧ composed (· + c) (Sec D) = scaled m (Sec (D.mapDomain (· - c))) := ⟨1, by simp [composed_add_sec_eq]⟩

theorem Roch.neg_mem_sec (h : f ∈ Sec D) (e : ∀ p, E p = D (-p)) : (fun p => f (-p) * (-1) ^ E p) ∈ Sec E :=
  (of_poles (f := fun p => f (-p)) fun u => ((Lim.comp (mem_sec.1 h (-u)) (-·) rfl neg_injective).mul (.const ((-1) ^ E u))).congr <|
    .of_forall fun p => by rw [← e, mul_assoc, ← mul_zpow, ← neg_sub', unif_neg]; simp).1

theorem composed_neg_sec (D : M k →₀ ℤ) :
    ∃ m : M k → k, (∀ p, m p ≠ 0) ∧ composed (-·) (Sec D) = scaled m (Sec (D.mapDomain (-·))) := by
  have e (p) : D.mapDomain (-·) p = D (-p) := by simpa using mapDomain_apply_of_injective (f := fun p : M k => -p) neg_injective D (-p)
  refine ⟨fun p => (-1) ^ D (-p), fun p => zpow_ne_zero _ (by simp), le_antisymm ?_ ?_⟩ <;> rintro _ ⟨f, h, rfl⟩
  · exact ⟨_, neg_mem_sec h e, by ext p; simp [e, mul_left_comm _ (f _), ← mul_zpow]⟩
  · exact ⟨_, neg_mem_sec (E := D) h (by simp [e]), by ext p; simp [mul_comm]⟩

open Classical in
theorem Roch.form_mem_sec {d} (h : IsForm d f) : f ∈ Sec (single 0 (2 * d ())) := mem_sec.2 fun u => by
  by_cases z : u = 0
  · subst z
    refine (((lim_form h).mul (lim_x.pow (d ()))).cast (by simp)).congr (eventually_mk 0 fun x y _ _ n _ => ?_)
    simp [zpow_mul, mul_pow]; field_simp
  · simpa [single_apply, Ne.symm z, pole_zero] using lim_affine h z

end GaussianFoundations.Points.Construction

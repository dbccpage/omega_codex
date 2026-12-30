import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.TwistedDatum
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.LocalDatum
import Gln.Reciprocity.RegularWeight.Families.Classicality.CentralElements
section

open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace AntitoneExponentSums
variable {V : Type} {N : ℕ}
def sums (V : Type) (N : ℕ) : AddSubmonoid (V × Bool → Fin N → ℤ) where
  carrier := {y | ∃ l : List (IxG V N), y = (l.map exG).sum}
  zero_mem' := ⟨[], rfl⟩
  add_mem' := by
    rintro _ _ ⟨l, rfl⟩ ⟨l', rfl⟩
    exact ⟨l ++ l', by simp⟩
theorem gen_mem (b : IxG V N) : exG b ∈ sums V N := ⟨[b], by simp⟩
theorem bdd_mem (v : V × Bool) : ∀ (n : ℕ) (z : Fin N → ℤ), Antitone z → (∀ i, 0 ≤ z i) → (∀ i, z i ≤ n) →
    (Pi.single v z : V × Bool → Fin N → ℤ) ∈ sums V N
  | 0, z, _, h0, h1 => by
    have : z = 0 := funext fun i => le_antisymm (by simpa using h1 i) (h0 i)
    rw [this, Pi.single_zero]; exact zero_mem _
  | n + 1, z, ha, h0, h1 => by
    have hk : (Finset.univ.filter fun i => (n : ℤ) < z i).card < N + 1 :=
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))
    have hi : ∀ j : Fin N, j.val < (Finset.univ.filter fun i => (n : ℤ) < z i).card ↔ (n : ℤ) < z j := fun j =>
      Fin.lt_card_filter_univ_iff_apply_of_imp _ fun i j h h' => h'.trans_le (ha h)
    have e : (Pi.single v z : V × Bool → Fin N → ℤ) = Pi.single v (fun i => min (z i) n) + exG (.inr (.inl (v, ⟨_, hk⟩))) := by
      funext w i
      by_cases hw : w = v
      · subst hw
        have := h1 i
        simp only [Pi.add_apply, Pi.single_eq_same, exG, true_and, hi]
        push_cast at this
        split_ifs <;> omega
      · simp [exG, hw]
    rw [e]
    exact add_mem (bdd_mem v n _ (fun i j h => min_le_min_right _ (ha h)) (fun i => le_min (h0 i) (by positivity))
      fun i => min_le_right _ _) (gen_mem _)
theorem exists_nat_bound_of_finite {ι : Type} [Finite ι] (z : ι → ℤ) : ∃ c : ℕ, ∀ i, -(c : ℤ) ≤ z i ∧ z i ≤ c := by
  obtain ⟨c, hc⟩ := Finite.exists_le fun i => (z i).natAbs
  exact ⟨c, fun i => by have := hc i; omega⟩
theorem single_mem (v : V × Bool) (z : Fin N → ℤ) (ha : Antitone z) : (Pi.single v z : V × Bool → Fin N → ℤ) ∈ sums V N := by
  obtain ⟨c, hc⟩ := exists_nat_bound_of_finite z
  have e : (Pi.single v z : V × Bool → Fin N → ℤ) = Pi.single v (fun i => z i + c) + c • exG (.inr (.inr v)) := by
    funext w i
    by_cases hw : w = v
    · subst hw; simp [exG]
    · simp [exG, hw]
  rw [e]
  exact add_mem (bdd_mem v (c + c) _ (fun i j h => by have := ha h; omega) (fun i => by have := hc i; omega)
    fun i => by have := hc i; push_cast; omega) (nsmul_mem (gen_mem _) c)
theorem gen [Fintype V] (y : V × Bool → Fin N → ℤ) (h : ∀ v, Antitone (y v)) : ∃ l : List (IxG V N), y = (l.map exG).sum := by
  show y ∈ sums V N
  rw [← Finset.univ_sum_single y]
  exact sum_mem fun v _ => single_mem v _ (h v)
theorem antitone_generatorExponent (b : IxG V N) (v : V × Bool) : Antitone (exG b v) := by
  intro i j h
  have h' : i.val ≤ j.val := h
  rcases b with b | b | b <;> simp only [exG]
  · split_ifs <;> omega
  · by_cases hv : v = b.1
    · simp only [hv, true_and]; split_ifs <;> omega
    · simp [hv]
  · exact le_rfl
def fwd {W : Type} (e : V × Bool ≃ W) (x : W → Fin N → ℤ) : V × Bool → Fin N → ℤ :=
  fun v i => if v.2 = true then -x (e v) i.rev else x (e v) i
theorem fwd_anti {W : Type} (e : V × Bool ≃ W) (x : W → Fin N → ℤ) (h : ∀ w, Antitone (x w)) (v) : Antitone (fwd e x v) := by
  intro i j hij
  unfold fwd
  split_ifs
  · exact neg_le_neg (h _ (Fin.rev_le_rev.2 hij))
  · exact h _ hij
theorem fwd_surj {W : Type} (e : V × Bool ≃ W) (y : V × Bool → Fin N → ℤ) (h : ∀ v, Antitone (y v)) :
    ∃ x : W → Fin N → ℤ, (∀ w, Antitone (x w)) ∧ fwd e x = y := by
  refine ⟨fun w => fwd (Equiv.refl _) y (e.symm w), fun w => fwd_anti _ y h _, ?_⟩
  funext v i
  by_cases hv : v.2 = true <;> simp [fwd, hv]
theorem fwd_t0 {W : Type} (e : V × Bool ≃ W) : fwd e (fun _ (k : Fin N) => (N : ℤ) - 1 - k.val) = exG (.inl ()) := by
  funext v i
  have := i.2
  simp only [fwd, exG, Fin.val_rev]
  split_ifs <;> omega
theorem fwd_ind {W : Type} (e : V × Bool ≃ W) (v : V) (k : Fin (N + 1)) :
    fwd e (fun v' (x : Fin N) => if v' = e (v, false) ∧ x.val < k.val then (1 : ℤ) else 0) = exG (.inr (.inl ((v, false), k))) := by
  funext w i
  obtain ⟨w, b⟩ := w
  cases b <;> simp [fwd, exG]
section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)
theorem tor_sum {ι : Type} (x : ι → L.V → Fin N → ℤ) (l : List ι) : L.tor (l.map x).sum = (l.map fun b => L.tor (x b)).prod := by
  induction l with
  | nil => exact PhiModuleTheory.IwahoriTorusMembership.tor_zero L
  | cons b l ih => rw [List.map_cons, List.sum_cons, PhiModuleTheory.IwahoriTorusMembership.tor_add, ih, List.map_cons, List.prod_cons]
end
end AntitoneExponentSums
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace TorusPolynomialInduction
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ)

theorem functorMap_add_of_additive [F.Additive] {M : Type} [AddCommGroup M] [Module A M] (φ ψ : M →ₗ[A] M) (v) :
    fm F (φ + ψ) v = fm F φ v + fm F ψ v := by
  unfold fm
  have e : ModuleCat.ofHom (φ + ψ) = ModuleCat.ofHom φ + ModuleCat.ofHom ψ := rfl
  rw [e, F.map_add]; rfl

theorem functorMap_zero_of_additive [F.Additive] {M : Type} [AddCommGroup M] [Module A M] (v) : fm F (0 : M →ₗ[A] M) v = 0 := by
  have h := functorMap_add_of_additive F (0 : M →ₗ[A] M) 0 v
  rw [add_zero] at h
  exact left_eq_add.mp h

variable (M : FiniteCoefficientModule A P.Δ)

theorem cC_smul (r : R) (f : (indRep P F M).V) (g : 𝒢) :
    Subtype.val ((C r : MvPolynomial σ R) • f : (indRep P F M).V) g = r • Subtype.val f g := by
  show (indA P F M (C r) f).1 g = _
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl

theorem step (γ : Γ) (c : R) (h : P.ι γ ∈ P.K) (hc : ∀ g, Commute (P.ι γ) g)
    (hv : ∀ v : FX P F M, c • (F.obj (ModuleCat.of A M.X)).ρ γ v = v) (f : (indRep P F M).V) (g : 𝒢) :
    Subtype.val (((C c : MvPolynomial σ R) • (indRep P F M).ρ γ : Module.End (MvPolynomial σ R) (indRep P F M).V) f) g =
      fm F (M.act ⟨_, P.le _ h⟩) (Subtype.val f g) := by
  rw [LinearMap.smul_apply, cC_smul]
  show c • (F.obj (ModuleCat.of A M.X)).ρ γ (Subtype.val f (P.ι γ⁻¹ * g)) = _
  rw [hv, ← f.2 _ h (P.ι γ⁻¹ * g), mul_assoc, ← (hc g).eq, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

theorem poly [F.Additive] (s : A →+* R)
    (hs : ∀ (a : A) v, fm F (a • LinearMap.id : M.X →ₗ[A] M.X) v = s a • v)
    (E : Module.End (MvPolynomial σ R) (indRep P F M).V) (e : Module.End A M.X)
    (hE : ∀ f g, Subtype.val (E f) g = fm F e (Subtype.val f g)) (Φ : Polynomial A) (f : (indRep P F M).V) (g : 𝒢) :
    Subtype.val (Polynomial.aeval E (Φ.map ((C : R →+* MvPolynomial σ R).comp s)) f) g =
      fm F (Polynomial.aeval e Φ) (Subtype.val f g) := by
  induction Φ using Polynomial.induction_on generalizing f with
  | C a =>
    rw [Polynomial.map_C, Polynomial.aeval_C, Polynomial.aeval_C, Module.algebraMap_end_apply, RingHom.comp_apply, cC_smul, ← hs]
    rfl
  | add p q hp hq =>
    rw [Polynomial.map_add, map_add, map_add, functorMap_add_of_additive, ← hp, ← hq]; rfl
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, Polynomial.map_mul, map_mul, map_mul, Polynomial.map_X, Polynomial.aeval_X, Polynomial.aeval_X,
      Module.End.mul_apply, ih, hE, functorMap_comp₂]
    rfl
end TorusPolynomialInduction

theorem centralActsByCoefficients_holds : Classicality.T.CentralActsByCoefficients := by
  intro A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ n γ c M h Φ h1 h2 h3 h4 h5 j x
  haveI := 𝒳.add n
  have H := CentralElementTrivialAction.central_element_acts_trivially (MvPolynomial σ (R n)) Γ Y 𝒜 ℬ (indRep P (𝒳.F n) M) γ (C c)
    (Φ.map ((C : R n →+* MvPolynomial σ (R n)).comp (𝒳.s n))) h1 h3 (by
      refine LinearMap.ext fun f => Subtype.ext (funext fun g => ?_)
      refine (TorusPolynomialInduction.poly P (𝒳.F n) M (𝒳.s n) (𝒳.smul n M.X) _ _
        (TorusPolynomialInduction.step P (𝒳.F n) M γ c h h2 h4) Φ f g).trans ?_
      rw [h5, TorusPolynomialInduction.functorMap_zero_of_additive]; rfl) j x
  rw [Polynomial.eval_map, ← Polynomial.hom_eval₂] at H
  exact H
end Classicality
end

end

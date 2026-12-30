import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
import Gln.Reciprocity.RegularWeight.Families.Classicality.StrictMapsAndIsogenies
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.Statements
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace FreeActionCochainLift

section cy
variable {T Γ Y : Type} [CommRing T] [Group Γ] [MulAction Γ Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)

theorem coefficientChangeMap_val {N N' : Rep.{0} T Γ} (u : N ⟶ N') (j : ℕ) (c : IntegralDuality.coch 𝒜.fr ℬ.fr N j) (y : Fin (j + 1) → Γ × Y) :
    (show IntegralDuality.coch 𝒜.fr ℬ.fr N' j from (coefficientChangeMap 𝒜 ℬ u).f j c).1 y = u.hom (c.1 y) := by
  show (if 𝒜.fr.mem (Set.range y) then u.hom (c.1 fun i => Prod.map (MonoidHom.id Γ) id (y i)) else 0) = _
  split_ifs with h
  · rfl
  · rw [c.2.2 y (Or.inl h), map_zero]

theorem free {j : ℕ} (γ γ' : Γ) (y : Fin (j + 1) → Γ × Y) (h : γ • y = γ' • y) : γ = γ' := by
  have := congrArg (fun z => (z 0).1) h
  simpa using this

def rp {j : ℕ} (y : Fin (j + 1) → Γ × Y) : Fin (j + 1) → Γ × Y := (Quotient.mk (MulAction.orbitRel Γ _) y).out

theorem exists_smul_orbitRep_eq {j : ℕ} (y : Fin (j + 1) → Γ × Y) : ∃ γ : Γ, γ • rp y = y := by
  have h : MulAction.orbitRel Γ _ (rp y) y := Quotient.mk_out (s := MulAction.orbitRel Γ _) y
  rw [MulAction.orbitRel_apply] at h
  obtain ⟨γ, e⟩ := h
  exact ⟨γ⁻¹, by rw [← e]; simp⟩

theorem orbitRep_smul {j : ℕ} (γ : Γ) (y : Fin (j + 1) → Γ × Y) : rp (γ • y) = rp y := by
  unfold rp
  congr 1
  exact Quotient.sound ((MulAction.orbitRel_apply).2 (MulAction.mem_orbit _ _))

def gm {j : ℕ} (y : Fin (j + 1) → Γ × Y) : Γ := (exists_smul_orbitRep_eq y).choose
theorem gm_spec {j : ℕ} (y : Fin (j + 1) → Γ × Y) : gm y • rp y = y := (exists_smul_orbitRep_eq y).choose_spec
theorem gm_smul {j : ℕ} (γ : Γ) (y : Fin (j + 1) → Γ × Y) : gm (γ • y) = γ * gm y := by
  refine free _ _ (rp y) ?_
  rw [← orbitRep_smul γ y, gm_spec, orbitRep_smul, mul_smul, gm_spec]

def sec {V W : Type} [Zero V] [Zero W] (u : V → W) (x : W) : V :=
  if x = 0 then 0 else if h : ∃ z, u z = x then h.choose else 0
theorem sec_spec {V W : Type} [Zero V] [Zero W] (u : V → W) (hu : u 0 = 0) (x : W) (hx : ∃ z, u z = x) : u (sec u x) = x := by
  unfold sec
  split_ifs with h0
  · rw [hu, h0]
  · exact hx.choose_spec
theorem sec_zero {V W : Type} [Zero V] [Zero W] (u : V → W) : sec u (0 : W) = (0 : V) := if_pos rfl

theorem coefficientChangeMap_lift {N N' : Rep.{0} T Γ} (u : N ⟶ N') (j : ℕ) (c : IntegralDuality.coch 𝒜.fr ℬ.fr N' j)
    (hc : ∀ y, ∃ z, u.hom z = c.1 y) : ∃ c' : IntegralDuality.coch 𝒜.fr ℬ.fr N j, (coefficientChangeMap 𝒜 ℬ u).f j c' = c := by
  let s : N'.V → N.V := sec (fun z => u.hom z)
  have hs : ∀ y, u.hom (s (c.1 y)) = c.1 y := fun y => sec_spec _ (map_zero _) _ (hc y)
  refine ⟨⟨fun y => N.ρ (gm y) (s (c.1 (rp y))), fun γ y => ?_, fun y hy => ?_⟩, ?_⟩
  · show N.ρ (gm (γ • y)) (s (c.1 (rp (γ • y)))) = N.ρ γ (N.ρ (gm y) (s (c.1 (rp y))))
    rw [gm_smul, orbitRep_smul, map_mul, Module.End.mul_apply]
  · show N.ρ (gm y) (s (c.1 (rp y))) = 0
    have e : c.1 (rp y) = 0 := by
      refine c.2.2 _ ?_
      have h1 := 𝒜.fr.smul_iff (gm y) (rp y)
      have h2 := ℬ.fr.smul_iff (gm y) (rp y)
      rw [gm_spec] at h1 h2
      rw [← h1, ← h2]; exact hy
    rw [e]; show N.ρ (gm y) (sec _ 0) = 0; rw [sec_zero, map_zero]
  · refine Subtype.ext (funext fun y => ?_)
    rw [coefficientChangeMap_val 𝒜 ℬ u j _ y]
    show u.hom (N.ρ (gm y) (s (c.1 (rp y)))) = c.1 y
    rw [Rep.hom_comm_apply, hs, ← c.2.1, gm_spec]
end cy

end FreeActionCochainLift
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CoefficientFunctorKernelLift
open FreeActionCochainLift

section ind
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ)

theorem functorMap_act_act (M : FiniteCoefficientModule A P.Δ) (a b : P.Δ) (v) : fm F (M.act a) (fm F (M.act b) v) = fm F (M.act (a * b)) v := by
  rw [functorMap_comp₂, ← Module.End.mul_eq_comp, ← map_mul]

theorem functorMap_hom_act {M M' : FiniteCoefficientModule A P.Δ} (φ : FiniteCoefficientModule.Hom M M') (a : P.Δ) (v) :
    fm F φ.1 (fm F (M.act a) v) = fm F (M'.act a) (fm F φ.1 v) := by
  rw [functorMap_comp₂, functorMap_comp₂]; congr 2; exact LinearMap.ext fun w => φ.2 a w

theorem functorMap_zero₂ [F.Additive] {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (v) :
    fm F (0 : M →ₗ[A] N) v = 0 := by
  unfold fm
  rw [show ModuleCat.ofHom (0 : M →ₗ[A] N) = 0 from rfl, F.map_zero]; rfl

def hk (g : 𝒢) : 𝒢 := g⁻¹ * (QuotientGroup.mk g : 𝒢 ⧸ P.K).out
theorem hk_mem (g : 𝒢) : hk P g ∈ P.K := by
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul P.K g
  unfold hk; rw [e]; simp
theorem mk_mul (g k : 𝒢) (h : k ∈ P.K) : (QuotientGroup.mk (g * k) : 𝒢 ⧸ P.K) = QuotientGroup.mk g :=
  QuotientGroup.eq.2 (by simpa using inv_mem h)
theorem levelComponent_mul (g k : 𝒢) (h : k ∈ P.K) : hk P (g * k) = k⁻¹ * hk P g := by
  unfold hk; rw [mk_mul P g k h, mul_inv_rev, mul_assoc]
def hd (g : 𝒢) : P.Δ := ⟨hk P g, P.le _ (hk_mem P g)⟩

theorem ind_lift {M M' : FiniteCoefficientModule A P.Δ} (φ : FiniteCoefficientModule.Hom M M') (v' : IndS P F M') (hv : ∀ g, ∃ x, fm F φ.1 x = v'.1 g) :
    ∃ v : IndS P F M, ∀ g, fm F φ.1 (v.1 g) = v'.1 g := by
  let s := sec (fun x => fm F φ.1 x)
  have hs : ∀ g, fm F φ.1 (s (v'.1 g)) = v'.1 g := fun g => sec_spec _ (map_zero _) _ (hv g)
  refine ⟨⟨fun g => fm F (M.act (hd P g)) (s (v'.1 (QuotientGroup.mk g : 𝒢 ⧸ P.K).out)), fun k hk' g => ?_⟩, fun g => ?_⟩
  · show fm F (M.act ⟨k, P.le k hk'⟩) (fm F (M.act (hd P (g * k))) (s (v'.1 (QuotientGroup.mk (g * k) : 𝒢 ⧸ P.K).out))) =
      fm F (M.act (hd P g)) (s (v'.1 (QuotientGroup.mk g : 𝒢 ⧸ P.K).out))
    rw [functorMap_act_act, mk_mul P g k hk']
    congr 3
    exact Subtype.ext (by simp [hd, levelComponent_mul P g k hk'])
  · show fm F φ.1 (fm F (M.act (hd P g)) (s (v'.1 (QuotientGroup.mk g : 𝒢 ⧸ P.K).out))) = v'.1 g
    rw [functorMap_hom_act, hs]
    have := v'.2 (hk P g) (hk_mem P g) g
    rwa [show g * hk P g = (QuotientGroup.mk g : 𝒢 ⧸ P.K).out from mul_inv_cancel_left g _] at this

theorem induced_C_smul_apply₂ (M : FiniteCoefficientModule A P.Δ) (r : R) (f : Ind P F M) (g : 𝒢) :
    (show IndS P F M from (MvPolynomial.C (σ := σ) r • f : Ind P F M)).1 g = r • (show IndS P F M from f).1 g := by
  show (indA P F M (MvPolynomial.C r) f).1 g = _
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  rfl
end ind

section ex
variable {A Γ : Type} [CommRing A] [Group Γ] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R)
  (n : ℕ) {X Z : Type} [AddCommGroup X] [Module A X] [AddCommGroup Z] [Module A Z]
def IsFiniteKilledByIdealPow (𝒳 : PrimeToPFunctor A Γ U R) (n : ℕ) (X : Type) [AddCommGroup X] [Module A X] : Prop :=
  Finite X ∧ (𝒳.I ^ 𝒳.κ n • ⊤ : Submodule A X) = ⊥
theorem ex_surj (ψ : X →ₗ[A] Z) (hX : IsFiniteKilledByIdealPow 𝒳 n X) (hs : Function.Surjective ψ) : Function.Surjective (fm (𝒳.F n) ψ) :=
  (𝒳.exact n (LinearMap.ker ψ) X Z (LinearMap.ker ψ).subtype ψ hX.1 hX.2 Subtype.val_injective hs
    (LinearMap.exact_subtype_ker_map ψ)).2.1
theorem ex_inj (φ : X →ₗ[A] Z) (hZ : IsFiniteKilledByIdealPow 𝒳 n Z) (hi : Function.Injective φ) : Function.Injective (fm (𝒳.F n) φ) :=
  (𝒳.exact n X Z (Z ⧸ LinearMap.range φ) φ (LinearMap.range φ).mkQ hZ.1 hZ.2 hi (Submodule.mkQ_surjective _)
    (LinearMap.exact_map_mkQ_range φ)).1
theorem ex_ker (ψ : X →ₗ[A] Z) (hX : IsFiniteKilledByIdealPow 𝒳 n X) (hZ : IsFiniteKilledByIdealPow 𝒳 n Z) (x) (hx : fm (𝒳.F n) ψ x = 0) :
    ∃ y, fm (𝒳.F n) (LinearMap.ker ψ).subtype y = x := by
  have hr : Function.Exact (LinearMap.ker ψ).subtype ψ.rangeRestrict := fun y => by
    rw [← LinearMap.mem_ker, LinearMap.ker_rangeRestrict]
    constructor
    · intro h; exact ⟨⟨y, h⟩, rfl⟩
    · rintro ⟨z, rfl⟩; exact z.2
  have h3 := (𝒳.exact n (LinearMap.ker ψ) X (LinearMap.range ψ) (LinearMap.ker ψ).subtype ψ.rangeRestrict hX.1 hX.2
    Subtype.val_injective (LinearMap.surjective_rangeRestrict ψ) hr).2.2
  have h0 : fm (𝒳.F n) ψ.rangeRestrict x = 0 := by
    refine ex_inj 𝒳 n (LinearMap.range ψ).subtype hZ Subtype.val_injective ?_
    rw [functorMap_comp₂, map_zero]
    exact hx
  exact (h3 x).1 h0
theorem kl_q {Δ : Type} [Monoid Δ] (M : ProfiniteCoefficientModule A Δ) (h : 𝒳.Sees M) (i : ℕ) :
    ∀ᶠ n in (U : Filter ℕ), IsFiniteKilledByIdealPow 𝒳 n (M.X ⧸ M.F i) := by
  obtain ⟨k, hk⟩ := h i
  filter_upwards [tendsto_atTop.1 𝒳.lim k] with n hn
  refine ⟨M.fin i, eq_bot_iff.2 (Submodule.smul_le.2 fun r hr v _ => ?_)⟩
  induction v using Submodule.Quotient.induction_on with
  | H v =>
    rw [← Submodule.Quotient.mk_smul, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    exact hk r (Ideal.pow_le_pow_right hn hr) v
end ex

end CoefficientFunctorKernelLift
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace InducedCochainLift
open FreeActionCochainLift CoefficientFunctorKernelLift

section g
variable {A R Γ 𝒢 σ Y : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [MulAction Γ Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)
  (P : HeckeMonoidDatum Γ 𝒢 σ) (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ)
theorem ind_ext {M : FiniteCoefficientModule A P.Δ} (a b : Ind P F M) (h : ∀ g, (show IndS P F M from a).1 g = (show IndS P F M from b).1 g) :
    a = b := Subtype.ext (funext h)
theorem ci_lift {M M' : FiniteCoefficientModule A P.Δ} (φ : FiniteCoefficientModule.Hom M M') (u : indRep P F M ⟶ indRep P F M')
    (hu : ∀ v g, (show IndS P F M' from u.hom v).1 g = fm F φ.1 ((show IndS P F M from v).1 g)) (j : ℕ)
    (c : IntegralDuality.coch 𝒜.fr ℬ.fr (indRep P F M') j)
    (hc : ∀ y g, ∃ x, fm F φ.1 x = (show IndS P F M' from c.1 y).1 g) : ∃ c', (coefficientChangeMap 𝒜 ℬ u).f j c' = c :=
  coefficientChangeMap_lift 𝒜 ℬ u j c fun y => by
    obtain ⟨v, hv⟩ := ind_lift P F φ _ (hc y)
    exact ⟨(show Ind P F M from v), ind_ext P F _ _ fun g => (hu _ g).trans (hv g)⟩
theorem ind_lift' {M M' : FiniteCoefficientModule A P.Δ} (φ : FiniteCoefficientModule.Hom M M') (u : indRep P F M ⟶ indRep P F M')
    (hu : ∀ v g, (show IndS P F M' from u.hom v).1 g = fm F φ.1 ((show IndS P F M from v).1 g))
    (hs : Function.Surjective (fm F φ.1)) : Function.Surjective u.hom := fun c => by
  obtain ⟨v, hv⟩ := ind_lift P F φ (show IndS P F M' from c) fun g => hs _
  exact ⟨(show Ind P F M from v), ind_ext P F _ _ fun g => (hu _ g).trans (hv g)⟩
end g

section
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)

theorem qTr_surj (M : ProfiniteCoefficientModule A P.Δ) {i i' : ℕ} (h : i ≤ i') : Function.Surjective (quotientTransition M h).1 := fun x =>
  Submodule.Quotient.induction_on _ x fun v => ⟨Submodule.Quotient.mk v, rfl⟩

theorem eventually_surjective_quotientTransition (M : ProfiniteCoefficientModule A P.Δ) (hS : 𝒳.Sees M) {i i' : ℕ} (h : i ≤ i') :
    ∀ᶠ n in (U : Filter ℕ), Function.Surjective (fm (𝒳.F n) (quotientTransition M h).1) :=
  (kl_q 𝒳 M hS i').mono fun n hn => ex_surj 𝒳 n _ hn (qTr_surj P M h)

theorem tr_onto (M : ProfiniteCoefficientModule A P.Δ) (hS : 𝒳.Sees M) {i i' : ℕ} (h : i ≤ i') :
    ∀ᶠ n in (U : Filter ℕ), Function.Surjective ((𝒳.tw P M).tr n h).hom :=
  (eventually_surjective_quotientTransition 𝒳 P M hS h).mono fun n hn => ind_lift' P (𝒳.F n) (quotientTransition M h) _ (fun v g => rfl) hn

theorem onto (M : ProfiniteCoefficientModule A P.Δ) (hS : 𝒳.Sees M) : ((𝒳.tw P M).cy 𝒜 ℬ).Onto U := fun i i' h =>
  (eventually_surjective_quotientTransition 𝒳 P M hS h).mono fun n hn j c => ci_lift 𝒜 ℬ P (𝒳.F n) (quotientTransition M h) _ (fun v g => rfl) j c fun y g => hn _

theorem nil (M : ProfiniteCoefficientModule A P.Δ) (hS : 𝒳.Sees M) (x : A) (hx : x ∈ 𝒳.I) : ((𝒳.tw P M).cy 𝒜 ℬ).Nil U (𝒳.cA σ x) := fun i => by
  obtain ⟨k, hk⟩ := hS i
  refine ⟨k, Eventually.of_forall fun n j v => Subtype.ext (funext fun y => ?_)⟩
  have := 𝒳.add n
  have hz : (x ^ k) • (LinearMap.id (R := A) (M := (M.q i).X)) = 0 := LinearMap.ext fun w => by
    induction w using Submodule.Quotient.induction_on with
    | H w =>
      show x ^ k • (Submodule.Quotient.mk w : M.X ⧸ M.F i) = 0
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact hk _ (Ideal.pow_mem_pow hx k) w
  have hc : 𝒳.cA σ x n ^ k = MvPolynomial.C (𝒳.s n (x ^ k)) := by simp [PrimeToPFunctor.cA, map_pow]
  show (𝒳.cA σ x n ^ k • v.1 y : Ind P (𝒳.F n) (M.q i)) = 0
  rw [hc]
  refine ind_ext P (𝒳.F n) _ _ fun g => ?_
  refine (induced_C_smul_apply₂ P (𝒳.F n) (M.q i) _ _ g).trans ?_
  exact ((𝒳.smul n (M.q i).X (x ^ k) _).symm).trans ((congrArg (fun φ => fm (𝒳.F n) φ _) hz).trans (functorMap_zero₂ _ _))

theorem hom_transition_eq_smul (M : ProfiniteCoefficientModule A P.Δ) (x : A) (φ : (𝒳.tw P M).Hom (𝒳.tw P M))
    (hφ : IsTowerHomOfModuleMap 𝒳 P (x • LinearMap.id : M.X →ₗ[A] M.X) φ) (i i' : ℕ) (h₁ : φ.σ i ≤ i') (h₂ : i ≤ i') (n : ℕ) (v) :
    (φ.f n i).hom (((𝒳.tw P M).tr n h₁).hom v) = 𝒳.cA σ x n • ((𝒳.tw P M).tr n h₂).hom v := by
  obtain ⟨hh, hf⟩ := hφ.2 i
  refine ind_ext P (𝒳.F n) _ _ fun g => ?_
  refine (hf n _ g).trans (Eq.trans ?_ (induced_C_smul_apply₂ P (𝒳.F n) (M.q i) (𝒳.s n x) _ g).symm)
  show fm (𝒳.F n) _ (fm (𝒳.F n) (quotientTransition M h₁).1 _) = 𝒳.s n x • fm (𝒳.F n) (quotientTransition M h₂).1 _
  have E : (Submodule.mapQ _ _ (x • LinearMap.id) hh).comp (quotientTransition M h₁).1 =
      (x • LinearMap.id (R := A) (M := (M.q i).X)).comp (quotientTransition M h₂).1 := Submodule.linearMap_qext _ (LinearMap.ext fun w => rfl)
  exact (functorMap_comp₂ _ _ _ _).trans ((congrArg (fun ψ => fm (𝒳.F n) ψ _) E).trans
    ((functorMap_comp₂ _ _ _ _).symm.trans (𝒳.smul n (M.q i).X x _)))
end

end InducedCochainLift
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CoefficientFunctorMiddleExact
open CoefficientFunctorKernelLift

section
variable {A Γ : Type} [CommRing A] [Group Γ] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R)
  (n : ℕ) {Nb Lb Mb Nn : Type} [AddCommGroup Nb] [Module A Nb] [AddCommGroup Lb] [Module A Lb] [AddCommGroup Mb]
  [Module A Mb] [AddCommGroup Nn] [Module A Nn]

theorem exists_preimage_of_map_eq_zero (gb : Nb →ₗ[A] Lb) (fb : Mb →ₗ[A] Nn) (t : Nb →ₗ[A] Nn) (hN : IsFiniteKilledByIdealPow 𝒳 n Nb) (hL : IsFiniteKilledByIdealPow 𝒳 n Lb) (hM : IsFiniteKilledByIdealPow 𝒳 n Mb)
    (hsub : ∀ x, gb x = 0 → t x ∈ LinearMap.range fb) (x) (hx : fm (𝒳.F n) gb x = 0) :
    ∃ z, fm (𝒳.F n) fb z = fm (𝒳.F n) t x := by
  obtain ⟨y, rfl⟩ := ex_ker 𝒳 n gb hN hL x hx
  let t' : LinearMap.ker gb →ₗ[A] LinearMap.range fb :=
    LinearMap.codRestrict _ (t ∘ₗ (LinearMap.ker gb).subtype) fun v => hsub v.1 v.2
  obtain ⟨z, hz⟩ := ex_surj 𝒳 n fb.rangeRestrict hM (LinearMap.surjective_rangeRestrict fb) (fm (𝒳.F n) t' y)
  refine ⟨z, ?_⟩
  have e1 : fb = (LinearMap.range fb).subtype ∘ₗ fb.rangeRestrict := rfl
  have e2 : t ∘ₗ (LinearMap.ker gb).subtype = (LinearMap.range fb).subtype ∘ₗ t' := rfl
  calc fm (𝒳.F n) fb z = fm (𝒳.F n) (LinearMap.range fb).subtype (fm (𝒳.F n) fb.rangeRestrict z) := by
        rw [functorMap_comp₂, ← e1]
    _ = fm (𝒳.F n) (LinearMap.range fb).subtype (fm (𝒳.F n) t' y) := by rw [hz]
    _ = fm (𝒳.F n) t (fm (𝒳.F n) (LinearMap.ker gb).subtype y) := by rw [functorMap_comp₂, functorMap_comp₂, e2]

theorem finj (fb : Mb →ₗ[A] Nn) (t : Mb →ₗ[A] Nb) (hM : IsFiniteKilledByIdealPow 𝒳 n Mb) (hN : IsFiniteKilledByIdealPow 𝒳 n Nn)
    (hsub : ∀ x, fb x = 0 → t x = 0) (x) (hx : fm (𝒳.F n) fb x = 0) : fm (𝒳.F n) t x = 0 := by
  obtain ⟨y, rfl⟩ := ex_ker 𝒳 n fb hM hN x hx
  have := 𝒳.add n
  have e : t ∘ₗ (LinearMap.ker fb).subtype = 0 := LinearMap.ext fun v => hsub v.1 v.2
  rw [functorMap_comp₂, e, functorMap_zero₂]
end

end CoefficientFunctorMiddleExact
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CoefficientClauses
def C1 : Prop := T.ForallTowerSetting fun A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ =>
  ∀ M₁ M₂ M₃ : ProfiniteCoefficientModule A P.Δ, 𝒳.Sees M₂ → FilteredShortExact M₁ M₂ M₃ → 𝒳.Sees M₁ ∧ 𝒳.Sees M₃ ∧
    HasStrictShortExact U ((𝒳.tw P M₁).cy 𝒜 ℬ) ((𝒳.tw P M₂).cy 𝒜 ℬ) ((𝒳.tw P M₃).cy 𝒜 ℬ)
def C2 : Prop := T.ForallTowerSetting fun A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ =>
  ∀ M M' : ProfiniteCoefficientModule A P.Δ, FilteredModuleIsomorphic M M' → (𝒳.Sees M → 𝒳.Sees M') ∧
    ∃ f : StrictTowerHom ((𝒳.tw P M).cy 𝒜 ℬ) ((𝒳.tw P M').cy 𝒜 ℬ), f.hom.IsEventualQuasiIso U
def C3 : Prop := T.ForallTowerSetting fun A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ =>
  ∀ (M : ProfiniteCoefficientModule A P.Δ) (a : σ) (ϖ : A) (v : Aˣ) (k h : ℕ), h < k → SmP P a ϖ k M → NilpotentOnQuotients ϖ M → ∀ j,
    (((𝒳.tw P M).cy 𝒜 ℬ).cone (uX R a - 𝒳.cA σ (ϖ ^ h * v))).KillsCohomology₂ U j (𝒳.cA σ ϖ ^ (2 * h))
def C4 : Prop := T.ForallTowerSetting fun A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ =>
  ∀ D, FinAll 𝒳 P 𝒜 ℬ D → ∀ M : ProfiniteCoefficientModule A P.Δ, 𝒳.Sees M → ((𝒳.tw P M).cy 𝒜 ℬ).Bdd U ∧ ((𝒳.tw P M).cy 𝒜 ℬ).Top U D
theorem coef_of (h1 : C1) (h2 : C2) (h3 : C3) (h4 : C4) : T.Coef := by
  intro A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ
  exact ⟨h1 A Γ 𝒢 σ Y U R 𝒳 P 𝒜 ℬ, h2 A Γ 𝒢 σ Y U R 𝒳 P 𝒜 ℬ, h3 A Γ 𝒢 σ Y U R 𝒳 P 𝒜 ℬ, h4 A Γ 𝒢 σ Y U R 𝒳 P 𝒜 ℬ⟩
end CoefficientClauses
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CoefficientCohomologyEquiv
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)]

def hcEquiv {S S' : Type} [CommRing S] [CommRing S'] (C : NonnegCochainComplex S) (C' : NonnegCochainComplex S') (e : ∀ j, C.X j ≃+ C'.X j)
    (he : ∀ j v, e (j + 1) (C.d j v) = C'.d j (e j v)) (j : ℕ) : ComplexCohomology C j ≃ ComplexCohomology C' j := by
  have hB : ∀ v, v ∈ C.B j ↔ e j v ∈ C'.B j := by
    intro v
    cases j with
    | zero =>
      show v ∈ (⊥ : Submodule S (C.X 0)) ↔ e 0 v ∈ (⊥ : Submodule S' (C'.X 0))
      rw [Submodule.mem_bot, Submodule.mem_bot, map_eq_zero_iff _ (e 0).injective]
    | succ k =>
      show v ∈ LinearMap.range (C.d k) ↔ e (k + 1) v ∈ LinearMap.range (C'.d k)
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨e k u, (he k u).symm⟩
      · rintro ⟨u, hu⟩
        refine ⟨(e k).symm u, (e (k + 1)).injective ?_⟩
        rw [he, AddEquiv.apply_symm_apply, hu]
  have hK : ∀ v, v ∈ LinearMap.ker (C.d j) ↔ e j v ∈ LinearMap.ker (C'.d j) := by
    intro v
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← he, map_eq_zero_iff _ (e (j + 1)).injective]
  let eK : LinearMap.ker (C.d j) ≃ LinearMap.ker (C'.d j) :=
    { toFun := fun v => ⟨e j v.1, (hK v.1).1 v.2⟩
      invFun := fun w => ⟨(e j).symm w.1, (hK _).2 (by rw [AddEquiv.apply_symm_apply]; exact w.2)⟩
      left_inv := fun v => Subtype.ext ((e j).symm_apply_apply v.1)
      right_inv := fun w => Subtype.ext ((e j).apply_symm_apply w.1) }
  refine (Quotient.congr eK fun a b => ?_ : Quotient (Submodule.quotientRel ((C.B j).submoduleOf (LinearMap.ker (C.d j)))) ≃
    Quotient (Submodule.quotientRel ((C'.B j).submoduleOf (LinearMap.ker (C'.d j)))))
  rw [Submodule.quotientRel_def, Submodule.quotientRel_def, Submodule.submoduleOf, Submodule.submoduleOf,
    Submodule.mem_comap, Submodule.mem_comap]
  show (a.1 - b.1) ∈ C.B j ↔ (e j a.1 - e j b.1) ∈ C'.B j
  rw [← map_sub]
  exact hB _

def incl (P : HeckeMonoidDatum Γ 𝒢 σ) : P.bare.Δ →* P.Δ := Submonoid.inclusion fun k hk => P.le k hk

def eqT (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (M : ProfiniteCoefficientModule A P.Δ) (n i j : ℕ) :
    (((𝒳.tw P M).cy 𝒜 ℬ).X n i).X j ≃+ (((𝒳.tw P.bare (resP (incl P) M)).cy 𝒜 ℬ).X n i).X j := AddEquiv.refl _

theorem towerCochainEquiv_d (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (M : ProfiniteCoefficientModule A P.Δ) (n i j : ℕ) (v) :
    eqT 𝒳 P 𝒜 ℬ M n i (j + 1) ((((𝒳.tw P M).cy 𝒜 ℬ).X n i).d j v) =
      (((𝒳.tw P.bare (resP (incl P) M)).cy 𝒜 ℬ).X n i).d j (eqT 𝒳 P 𝒜 ℬ M n i j v) := rfl

theorem c4 : CoefficientClauses.C4 := by
  intro A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ D hFin M hS
  obtain ⟨hB, hT⟩ := hFin (resP (incl P) M) hS
  have e : ∀ n i j, ComplexCohomology ((((𝒳.tw P M).cy 𝒜 ℬ).X n i)) j ≃ ComplexCohomology ((((𝒳.tw P.bare (resP (incl P) M)).cy 𝒜 ℬ).X n i)) j :=
    fun n i j => hcEquiv _ _ (eqT 𝒳 P 𝒜 ℬ M n i) (towerCochainEquiv_d 𝒳 P 𝒜 ℬ M n i) j
  refine ⟨fun i j => ?_, fun i j hj => ?_⟩
  · obtain ⟨c, hc⟩ := hB i j
    refine ⟨c, hc.mono fun n hn => ?_⟩
    have := hn.1
    exact ⟨Finite.of_equiv _ (e n i j).symm, (Nat.card_congr (e n i j)).trans_le hn.2⟩
  · filter_upwards [hT i j hj] with n hn
    exact (e n i j).subsingleton
end CoefficientCohomologyEquiv
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CoefficientQuotientIsomorphism
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)]

def qMap {Δ : Type} [Monoid Δ] {M M' : ProfiniteCoefficientModule A Δ} (e : M.X →ₗ[A] M'.X) (he : ∀ δ v, e (M.act δ v) = M'.act δ (e v))
    (hF : ∀ i, ∀ v ∈ M.F i, e v ∈ M'.F i) (i : ℕ) : FiniteCoefficientModule.Hom (M.q i) (M'.q i) :=
  ⟨Submodule.mapQ (M.F i) (M'.F i) e fun v hv => hF i v hv, fun δ v => by
    induction v using Submodule.Quotient.induction_on with
    | H v => exact congrArg Submodule.Quotient.mk (he δ v)⟩

def shL (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) {M M' : ProfiniteCoefficientModule A P.Δ} (e : M.X →ₗ[A] M'.X)
    (he : ∀ δ v, e (M.act δ v) = M'.act δ (e v)) (hF : ∀ i, ∀ v ∈ M.F i, e v ∈ M'.F i) :
    StrictTowerHom ((𝒳.tw P M).cy 𝒜 ℬ) ((𝒳.tw P M').cy 𝒜 ℬ) where
  f n i := coefficientChangeMap 𝒜 ℬ (indMap P (𝒳.F n) (qMap e he hF i))
  comm n i i' h j v := Subtype.ext (funext fun y => by
    show (if 𝒜.fr.mem (Set.range y) then (indMap P (𝒳.F n) (qMap e he hF i)).hom
        (if 𝒜.fr.mem (Set.range y) then (indMap P (𝒳.F n) (quotientTransition M h)).hom (v.1 y) else 0) else 0) =
      if 𝒜.fr.mem (Set.range y) then (indMap P (𝒳.F n) (quotientTransition M' h)).hom
        (if 𝒜.fr.mem (Set.range y) then (indMap P (𝒳.F n) (qMap e he hF i')).hom (v.1 y) else 0) else 0
    split_ifs
    · refine Subtype.ext (funext fun g => ?_)
      show fm (𝒳.F n) (qMap e he hF i).1 (fm (𝒳.F n) (quotientTransition M h).1 ((v.1 y).1 g)) =
        fm (𝒳.F n) (quotientTransition M' h).1 (fm (𝒳.F n) (qMap e he hF i').1 ((v.1 y).1 g))
      rw [functorMap_comp₂, functorMap_comp₂]
      congr 2
      exact Submodule.linearMap_qext _ rfl
    · rfl)

theorem bijective_cohomologyMap_of_inverse {S : Type} [CommRing S] {C C' : NonnegCochainComplex S} (f : NonnegCochainMap C C') (g : NonnegCochainMap C' C) (j : ℕ)
    (h1 : ∀ v, g.f j (f.f j v) = v) (h2 : ∀ v, f.f j (g.f j v) = v) : Function.Bijective (hm f j) := by
  refine Function.bijective_iff_has_inverse.2 ⟨hm g j, fun x => ?_, fun x => ?_⟩
  · rw [cohomologyMap_comp₅]
    induction x using Submodule.Quotient.induction_on with
    | H v => exact congrArg Submodule.Quotient.mk (Subtype.ext (h1 v.1))
  · rw [cohomologyMap_comp₅]
    induction x using Submodule.Quotient.induction_on with
    | H v => exact congrArg Submodule.Quotient.mk (Subtype.ext (h2 v.1))

theorem towerMap_comp_apply_of_leftInverse (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) {M M' : ProfiniteCoefficientModule A P.Δ} (e : M.X →ₗ[A] M'.X)
    (he : ∀ δ v, e (M.act δ v) = M'.act δ (e v)) (hF : ∀ i, ∀ v ∈ M.F i, e v ∈ M'.F i) (e' : M'.X →ₗ[A] M.X)
    (he' : ∀ δ v, e' (M'.act δ v) = M.act δ (e' v)) (hF' : ∀ i, ∀ v ∈ M'.F i, e' v ∈ M.F i) (hid : ∀ v, e' (e v) = v)
    (n i j : ℕ) (v) : ((shL 𝒳 P 𝒜 ℬ e' he' hF').f n i).f j (((shL 𝒳 P 𝒜 ℬ e he hF).f n i).f j v) = v :=
  Subtype.ext (funext fun y => by
    show (if 𝒜.fr.mem (Set.range y) then (indMap P (𝒳.F n) (qMap e' he' hF' i)).hom
        (if 𝒜.fr.mem (Set.range y) then (indMap P (𝒳.F n) (qMap e he hF i)).hom (v.1 y) else 0) else 0) = v.1 y
    split_ifs with hy
    · refine Subtype.ext (funext fun g => ?_)
      show fm (𝒳.F n) (qMap e' he' hF' i).1 (fm (𝒳.F n) (qMap e he hF i).1 ((v.1 y).1 g)) = (v.1 y).1 g
      rw [functorMap_comp₂]
      have : (qMap e' he' hF' i).1 ∘ₗ (qMap e he hF i).1 = LinearMap.id :=
        Submodule.linearMap_qext _ (LinearMap.ext fun w => congrArg Submodule.Quotient.mk (hid w))
      rw [this]; unfold fm; rw [ModuleCat.ofHom_id, CategoryTheory.Functor.map_id]; rfl
    · exact (v.2.2 y (Or.inl hy)).symm)

theorem c2 : CoefficientClauses.C2 := by
  intro A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ M M' ⟨e, he, hF⟩
  have hF1 : ∀ i, ∀ v ∈ M.F i, e.toLinearMap v ∈ M'.F i := fun i v hv => hF i ▸ Submodule.mem_map_of_mem hv
  have hF2 : ∀ i, ∀ v ∈ M'.F i, e.symm.toLinearMap v ∈ M.F i := fun i v hv => by
    rw [← hF i] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    simpa using hw
  have he1 : ∀ δ v, e.toLinearMap (M.act δ v) = M'.act δ (e.toLinearMap v) := he
  have he2 : ∀ δ v, e.symm.toLinearMap (M'.act δ v) = M.act δ (e.symm.toLinearMap v) := fun δ v => by
    apply e.injective
    simp only [LinearEquiv.coe_toLinearMap]
    rw [he]
    simp
  refine ⟨fun hS i => ?_, shL 𝒳 P 𝒜 ℬ e.toLinearMap he1 hF1, rfl, fun i => Filter.Eventually.of_forall fun n j =>
    bijective_cohomologyMap_of_inverse _ ((shL 𝒳 P 𝒜 ℬ e.symm.toLinearMap he2 hF2).f n i) j
      (towerMap_comp_apply_of_leftInverse 𝒳 P 𝒜 ℬ _ he1 hF1 _ he2 hF2 (fun v => e.symm_apply_apply v) n i j)
      (towerMap_comp_apply_of_leftInverse 𝒳 P 𝒜 ℬ _ he2 hF2 _ he1 hF1 (fun v => e.apply_symm_apply v) n i j)⟩
  obtain ⟨k, hk⟩ := hS i
  refine ⟨k, fun x hx v => ?_⟩
  have := hF1 i _ (hk x hx (e.symm v))
  simpa using this
end CoefficientQuotientIsomorphism
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace QuotientMapExactness
variable {A Δ : Type} [CommRing A] [Monoid Δ] {M₁ M₂ M₃ : ProfiniteCoefficientModule A Δ} (f : M₁.X →ₗ[A] M₂.X) (g : M₂.X →ₗ[A] M₃.X)
  (hf : ∀ δ v, f (M₁.act δ v) = M₂.act δ (f v)) (hg : ∀ δ v, g (M₂.act δ v) = M₃.act δ (g v))
  (hF1 : ∀ i, ∀ v ∈ M₁.F i, f v ∈ M₂.F i) (hF2 : ∀ i, ∀ v ∈ M₂.F i, g v ∈ M₃.F i)

theorem qInj (i : ℕ) (hF : (M₂.F i).comap f = M₁.F i) : Function.Injective (CoefficientQuotientIsomorphism.qMap f hf hF1 i).1 := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  induction a using Submodule.Quotient.induction_on with
  | H v =>
    change Submodule.Quotient.mk (f v) = 0 at ha
    rw [Submodule.Quotient.mk_eq_zero] at ha
    show (Submodule.Quotient.mk v : M₁.X ⧸ M₁.F i) = 0
    rw [Submodule.Quotient.mk_eq_zero, ← hF]
    exact ha

theorem qSurj (i : ℕ) (hgs : Function.Surjective g) : Function.Surjective (CoefficientQuotientIsomorphism.qMap g hg hF2 i).1 := by
  intro a
  induction a using Submodule.Quotient.induction_on with
  | H v =>
    obtain ⟨w, rfl⟩ := hgs v
    exact ⟨Submodule.Quotient.mk w, rfl⟩

theorem qExact (i : ℕ) (hex : Function.Exact f g) (hF : (M₂.F i).map g = M₃.F i) :
    Function.Exact (CoefficientQuotientIsomorphism.qMap f hf hF1 i).1 (CoefficientQuotientIsomorphism.qMap g hg hF2 i).1 := by
  intro a
  induction a using Submodule.Quotient.induction_on with
  | H v =>
    constructor
    · intro h
      change (Submodule.Quotient.mk (g v) : M₃.X ⧸ M₃.F i) = 0 at h
      rw [Submodule.Quotient.mk_eq_zero, ← hF] at h
      obtain ⟨w, hw, hgw⟩ := h
      obtain ⟨u, hu⟩ := (hex (v - w)).1 (by rw [map_sub, hgw, sub_self])
      refine ⟨Submodule.Quotient.mk u, ?_⟩
      change (Submodule.Quotient.mk (f u) : M₂.X ⧸ M₂.F i) = Submodule.Quotient.mk v
      rw [Submodule.Quotient.eq, hu, sub_sub_cancel_left]
      exact neg_mem hw
    · rintro ⟨b, hb⟩
      rw [← hb]
      induction b using Submodule.Quotient.induction_on with
      | H u =>
        change (Submodule.Quotient.mk (g (f u)) : M₃.X ⧸ M₃.F i) = 0
        rw [hex.apply_apply_eq_zero]
        rfl

theorem qBot (I : Ideal A) (i k m : ℕ) (hkm : k ≤ m) (hk : ∀ x ∈ I ^ k, ∀ v, x • v ∈ M₂.F i) :
    (I ^ m • ⊤ : Submodule A (M₂.q i).X) = ⊥ := by
  refine eq_bot_iff.2 (Submodule.smul_le.2 fun x hx w _ => ?_)
  rw [Submodule.mem_bot]
  induction w using Submodule.Quotient.induction_on with
  | H w =>
    change (Submodule.Quotient.mk (x • w) : M₂.X ⧸ M₂.F i) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact hk x (Ideal.pow_le_pow_right hkm hx) w
end QuotientMapExactness
end Classicality
end
end

import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.CongruenceGeometricDatum
open CategoryTheory groupCohomology
open ArithmeticGroupCohomology (Level IsCoc IsCob)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace CocycleLevelKilling
section coc
variable {T Γ : Type} [CommRing T] [Group Γ]
def KillsCohomologyOnCocycles (M : Rep T Γ) (n : ℕ) (u : M.V → M.V) : Prop := ∀ z : (Fin n → Γ) → M.V, IsCoc M n z → IsCob M n (fun γ => u (z γ))

theorem kills_iff (M : Rep T Γ) (n : ℕ) (t : T) :
    (∀ x : groupCohomology M n, t • x = 0) ↔ KillsCohomologyOnCocycles M n (fun v => t • v) := by
  constructor
  · intro h z hz
    have hc := h (π M n (cocyclesMk z hz))
    rw [← map_smul] at hc
    have := (ArithmeticGroupCohomology.CupProductInjectivity₂.pi_zero_iff M n _).1 hc
    have e : (iCocycles M n) (cocyclesMk z hz) = z := iCocycles_mk z hz
    rw [map_smul, e] at this
    exact this
  · intro h x
    obtain ⟨c, rfl⟩ := ArithmeticGroupCohomology.CupProductInjectivity₂.pi_surj M n x
    rw [← map_smul]
    refine (ArithmeticGroupCohomology.CupProductInjectivity₂.pi_zero_iff M n _).2 ?_
    rw [map_smul]
    exact h _ (ArithmeticGroupCohomology.CupProductInjectivity₂.d_cocycle M n c)

theorem cob_map {T' : Type} [CommRing T'] (A : Rep T Γ) (B : Rep T' Γ) (e : A.V →+ B.V)
    (he : ∀ g x, e (A.ρ g x) = B.ρ g (e x)) {n : ℕ} {f : (Fin n → Γ) → A.V} (h : IsCob A n f) :
    IsCob B n (fun γ => e (f γ)) :=
  ArithmeticGroupCohomology.PolynomialOperatorMap₂.pull_cob (MonoidHom.id Γ) (M' := A) (M := B) (b := e) (fun g x => he g x) h

theorem isCoc_map_equivariant {T' : Type} [CommRing T'] (A : Rep T Γ) (B : Rep T' Γ) (e : A.V →+ B.V)
    (he : ∀ g x, e (A.ρ g x) = B.ρ g (e x)) {n : ℕ} {f : (Fin n → Γ) → A.V} (h : IsCoc A n f) :
    IsCoc B n (fun γ => e (f γ)) :=
  ArithmeticGroupCohomology.PolynomialOperatorMap₂.isCoc_pull (MonoidHom.id Γ) (M' := A) (M := B) (b := e) (fun g x => he g x) h

theorem killsCohomologyOnCocycles_of_retract {T' : Type} [CommRing T'] {A : Rep T Γ} {B : Rep T' Γ} (e : A.V →+ B.V) (r : B.V →+ A.V)
    (he : ∀ g x, e (A.ρ g x) = B.ρ g (e x)) (hr : ∀ g x, r (B.ρ g x) = A.ρ g (r x)) (hre : ∀ x, r (e x) = x)
    {n : ℕ} (u : A.V → A.V) (u' : B.V → B.V) (hu : ∀ x, e (u x) = u' (e x)) (h : KillsCohomologyOnCocycles B n u') : KillsCohomologyOnCocycles A n u := by
  intro z hz
  have h1 := h _ (isCoc_map_equivariant A B e he hz)
  have h2 := cob_map B A r hr h1
  simpa [← hu, hre] using h2

theorem cob_add (M : Rep T Γ) {n : ℕ} {f g : (Fin n → Γ) → M.V} (hf : IsCob M n f) (hg : IsCob M n g) :
    IsCob M n (f + g) := by
  cases n with
  | zero =>
    have e1 : f = 0 := hf
    have e2 : g = 0 := hg
    show f + g = 0
    rw [e1, e2, add_zero]
  | succ n =>
    obtain ⟨a, rfl⟩ := hf
    obtain ⟨b, rfl⟩ := hg
    exact ⟨a + b, map_add _ a b⟩

theorem cob_zero (M : Rep T Γ) (n : ℕ) : IsCob M n (0 : (Fin n → Γ) → M.V) := by
  cases n with
  | zero => rfl
  | succ n => exact ⟨0, map_zero _⟩
end coc

section grp
variable {T T' Γ Γ' : Type} [CommRing T] [CommRing T'] [Group Γ] [Group Γ']
theorem killsCohomologyOnCocycles_of_group_iso {A : Rep T Γ} {A' : Rep T' Γ'} (p : Γ →* Γ') (q : Γ' →* Γ) (hpq : ∀ x, p (q x) = x)
    (b : A'.V →+ A.V) (c : A.V →+ A'.V) (hb : ∀ γ x, b (A'.ρ (p γ) x) = A.ρ γ (b x))
    (hc : ∀ γ x, c (A.ρ (q γ) x) = A'.ρ γ (c x)) (hcb : ∀ x, c (b x) = x) {n : ℕ}
    (u : A.V → A.V) (u' : A'.V → A'.V) (hu : ∀ x, b (u' x) = u (b x)) (h : KillsCohomologyOnCocycles A n u) : KillsCohomologyOnCocycles A' n u' := by
  intro z hz
  have h1 := h _ (ArithmeticGroupCohomology.PolynomialOperatorMap₂.isCoc_pull p (M' := A') (M := A) (b := b) hb hz)
  have h2 := ArithmeticGroupCohomology.PolynomialOperatorMap₂.pull_cob q (M' := A) (M := A') (b := c) hc h1
  convert h2 using 1
  funext γ
  simp only [ArithmeticGroupCohomology.PolynomialOperatorMap₂.pull]
  rw [← hu, hcb]
  congr 2
  funext i
  rw [hpq]
end grp

section spart
open scoped Classical
variable {S 𝒢 Γ : Type} [CommRing S] [Group 𝒢] [Group Γ] {ι : Γ →* 𝒢} {K Kp : Subgroup 𝒢} {Γ' : Subgroup Γ}
  {e : 𝒢 →* 𝒢}
def fS (hS : SPartProjection ι K Kp Γ' e) : 𝒢 →* 𝒢 where
  toFun g := (e g)⁻¹ * g
  map_one' := by simp
  map_mul' g h := by
    have h1 : e ((e g)⁻¹ * g) = 1 := by rw [map_mul, map_inv, hS.idem, inv_mul_cancel]
    have h2 := hS.comm h ((e g)⁻¹ * g) h1
    rw [map_mul, mul_inv_rev]
    calc (e h)⁻¹ * (e g)⁻¹ * (g * h) = (e h)⁻¹ * ((e g)⁻¹ * g) * h := by group
      _ = (e h)⁻¹ * ((e g)⁻¹ * g * e h) * (e h)⁻¹ * h := by group
      _ = (e h)⁻¹ * (e h * ((e g)⁻¹ * g)) * (e h)⁻¹ * h := by rw [h2]
      _ = (e g)⁻¹ * g * ((e h)⁻¹ * h) := by group

theorem fS_ker (hS : SPartProjection ι K Kp Γ' e) (g : 𝒢) : e (fS hS g) = 1 := by
  show e ((e g)⁻¹ * g) = 1
  rw [map_mul, map_inv, hS.idem, inv_mul_cancel]

theorem fS_fix (hS : SPartProjection ι K Kp Γ' e) {g : 𝒢} (hg : e g = 1) : fS hS g = g := by
  show (e g)⁻¹ * g = g
  rw [hg, inv_one, one_mul]

def OnKer (e : 𝒢 →* 𝒢) (x : MonoidAlgebra S 𝒢) : Prop := ∀ g ∈ x.coeff.support, e g = 1

theorem onKer_mul {x y : MonoidAlgebra S 𝒢} (hx : OnKer e x) (hy : OnKer e y) : OnKer e (x * y) := by
  intro g hg
  obtain ⟨g₁, h₁, g₂, h₂, rfl⟩ := Finset.mem_mul.1 (MonoidAlgebra.support_coeff_mul_subset _ _ hg)
  rw [map_mul, hx g₁ h₁, hy g₂ h₂, one_mul]

theorem onKer_sub {x y : MonoidAlgebra S 𝒢} (hx : OnKer e x) (hy : OnKer e y) : OnKer e (x - y) := by
  intro g hg
  rw [MonoidAlgebra.coeff_sub] at hg
  rcases Finset.mem_union.1 (Finsupp.support_sub hg) with h | h
  exacts [hx g h, hy g h]

theorem map_fix (hS : SPartProjection ι K Kp Γ' e) {x : MonoidAlgebra S 𝒢} (hx : OnKer e x) :
    MonoidAlgebra.mapDomainRingHom S (fS hS) x = x := by
  apply MonoidAlgebra.coeff_injective
  show Finsupp.mapDomain (fS hS) x.coeff = x.coeff
  have := Finsupp.mapDomain_congr (v := x.coeff) (f := fS hS) (g := id) (fun g hg => fS_fix hS (hx g hg))
  rw [this, Finsupp.mapDomain_id]

theorem onKer_single {g : 𝒢} (hg : e g = 1) (c : S) : OnKer e (MonoidAlgebra.single g c) := by
  intro g' hg'
  rw [MonoidAlgebra.coeff_single] at hg'
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hg')]; exact hg

theorem onKer_one : OnKer (S := S) e 1 := by
  rw [MonoidAlgebra.one_def]; exact onKer_single (map_one e) 1

theorem gen_mem {K' : Subgroup 𝒢} {k : 𝒢} (hk : k ∈ K') :
    MonoidAlgebra.single k (1 : S) - 1 ∈ (Level.triv S K').ideal := by
  refine Ideal.subset_span ⟨⟨k, hk⟩, ?_⟩
  show MonoidAlgebra.single k 1 - MonoidAlgebra.single 1 (((1 : K' →* Sˣ) ⟨k, hk⟩ : Sˣ) : S) = _
  rw [MonoidHom.one_apply, Units.val_one, MonoidAlgebra.one_def]

theorem ideal_of (hS : SPartProjection ι K Kp Γ' e) {x : MonoidAlgebra S 𝒢} (hx : OnKer e x)
    (hi : x ∈ (Level.triv S Kp).ideal) : x ∈ (Level.triv S K).ideal := by
  have key : ∀ y ∈ (Level.triv S Kp).ideal,
      MonoidAlgebra.mapDomainRingHom S (fS hS) y ∈ (Level.triv S K).ideal := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨k, hk⟩, rfl⟩ := hy
      have hk' : fS hS k ∈ K := (hS.memP k).1 hk
      have e1 : MonoidAlgebra.mapDomainRingHom S (fS hS) (MonoidAlgebra.single k 1) =
          MonoidAlgebra.single (fS hS k) 1 := MonoidAlgebra.mapDomain_single
      have e2 : MonoidAlgebra.mapDomainRingHom S (fS hS)
          (MonoidAlgebra.single 1 (((Level.triv S Kp).χ ⟨k, hk⟩ : Sˣ) : S)) = 1 := by
        show MonoidAlgebra.mapDomain _ (MonoidAlgebra.single 1 (((1 : (Level.triv S Kp).K →* Sˣ) ⟨k, hk⟩ : Sˣ) : S)) = 1
        rw [MonoidAlgebra.mapDomain_single, map_one, MonoidHom.one_apply, Units.val_one, MonoidAlgebra.one_def]
      rw [map_sub, e1, e2]; exact gen_mem hk'
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul r y _ hy => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hy
  rw [← map_fix hS hx]; exact key x hi

theorem single_comm (hS : SPartProjection ι K Kp Γ' e) {x : MonoidAlgebra S 𝒢} (hx : OnKer e x) {a : 𝒢} (ha : e a = a) :
    MonoidAlgebra.single a 1 * x = x * MonoidAlgebra.single a 1 := by
  have key : ∀ y, e y = 1 → a * y = y * a := fun y hy => by
    have := hS.comm a y hy; rwa [ha] at this
  ext g
  rw [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply, one_mul, mul_one]
  by_cases h1 : a⁻¹ * g ∈ x.coeff.support
  · have := key _ (hx _ h1)
    have e2 : g * a⁻¹ = a⁻¹ * g := by
      calc g * a⁻¹ = a * (a⁻¹ * g) * a⁻¹ := by group
        _ = (a⁻¹ * g) * a * a⁻¹ := by rw [this]
        _ = a⁻¹ * g := by group
    rw [e2]
  · by_cases h2 : g * a⁻¹ ∈ x.coeff.support
    · have := key _ (hx _ h2)
      have e2 : a⁻¹ * g = g * a⁻¹ := by
        calc a⁻¹ * g = a⁻¹ * (g * a⁻¹ * a) := by group
          _ = a⁻¹ * (a * (g * a⁻¹)) := by rw [this]
          _ = g * a⁻¹ := by group
      rw [e2]
    · rw [Finsupp.notMem_support_iff.1 h1, Finsupp.notMem_support_iff.1 h2]

theorem hecke_of (hS : SPartProjection ι K Kp Γ' e) {x : MonoidAlgebra S 𝒢} (hx : OnKer e x)
    (hh : x ∈ (Level.triv S Kp).hecke) : x ∈ (Level.triv S K).hecke := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨k, hk⟩, rfl⟩ := hy
    show (MonoidAlgebra.single k 1 - MonoidAlgebra.single 1 (((1 : K →* Sˣ) ⟨k, hk⟩ : Sˣ) : S)) * x ∈ _
    rw [MonoidHom.one_apply, Units.val_one, ← MonoidAlgebra.one_def]
    set A := MonoidAlgebra.single (e k) (1 : S)
    set B := MonoidAlgebra.single (fS hS k) (1 : S)
    have hAB : MonoidAlgebra.single k (1 : S) = A * B := by
      rw [MonoidAlgebra.single_mul_single, one_mul]; congr 1; show k = e k * ((e k)⁻¹ * k); group
    have hc : A * x = x * A := single_comm hS hx (hS.idem k)
    have e1 : (MonoidAlgebra.single k (1 : S) - 1) * x = A * ((B - 1) * x) + x * (A - 1) := by
      rw [hAB, sub_mul, mul_sub, sub_mul, mul_sub, one_mul, mul_one, ← hc, ← mul_assoc]; abel
    rw [e1]
    have hfk : fS hS k ∈ Kp := by
      rw [hS.memP, fS_ker, inv_one, one_mul]; exact K.mul_mem (K.inv_mem (hS.eK k hk)) hk
    have h1 : (B - 1) * x ∈ (Level.triv S Kp).ideal := hh _ (gen_mem hfk)
    have h2 : OnKer e ((B - 1) * x) := onKer_mul (onKer_sub (onKer_single (fS_ker hS k) 1) onKer_one) hx
    exact add_mem (Ideal.mul_mem_left _ _ (ideal_of hS h2 h1)) (Ideal.mul_mem_left _ _ (gen_mem (hS.eK k hk)))
  | zero => rw [zero_mul]; exact zero_mem _
  | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
  | smul r y _ hy => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hy
end spart

section two
open ArithmeticGroupCohomology (Level)
open scoped Classical
variable {S 𝒢 I : Type} [CommRing S] [Group 𝒢]
theorem two_levels (L L' : Level S 𝒢) (a : L.Act (MvPolynomial I S)) (a' : L'.Act (MvPolynomial I S))
    (o : I → MonoidAlgebra S 𝒢) (ha : ∀ i, a.op (MvPolynomial.X i) - o i ∈ L.ideal)
    (ha' : ∀ i, a'.op (MvPolynomial.X i) - o i ∈ L'.ideal) (H : Submonoid 𝒢) (hX : ∀ i, ∀ g ∈ (o i).coeff.support, g ∈ H)
    (t : MvPolynomial I S) :
    ∃ x : MonoidAlgebra S 𝒢, (∀ g ∈ x.coeff.support, g ∈ H) ∧ a.op t - x ∈ L.ideal ∧ a'.op t - x ∈ L'.ideal := by
  classical
  induction t using MvPolynomial.induction_on with
  | C c =>
    refine ⟨algebraMap S _ c, fun g hg => ?_, ?_, ?_⟩
    · rw [MonoidAlgebra.coe_algebraMap, Function.comp_apply, MonoidAlgebra.coeff_single] at hg
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hg)]; exact H.one_mem
    · have := a.alg c; rwa [MvPolynomial.algebraMap_eq] at this
    · have := a'.alg c; rwa [MvPolynomial.algebraMap_eq] at this
  | add p q hp hq =>
    obtain ⟨x, hx1, hx2, hx3⟩ := hp
    obtain ⟨y, hy1, hy2, hy3⟩ := hq
    refine ⟨x + y, fun g hg => ?_, ?_, ?_⟩
    · rw [MonoidAlgebra.coeff_add] at hg
      rcases Finset.mem_union.1 (Finsupp.support_add hg) with h | h
      exacts [hx1 g h, hy1 g h]
    · have := add_mem (add_mem (a.add p q) hx2) hy2
      convert this using 1; abel
    · have := add_mem (add_mem (a'.add p q) hx3) hy3
      convert this using 1; abel
  | mul_X p i hp =>
    obtain ⟨x, hx1, hx2, hx3⟩ := hp
    refine ⟨x * o i, fun g hg => ?_, ?_, ?_⟩
    · obtain ⟨g₁, h₁, g₂, h₂, rfl⟩ := Finset.mem_mul.1 (MonoidAlgebra.support_coeff_mul_subset _ _ hg)
      exact H.mul_mem (hx1 g₁ h₁) (hX i g₂ h₂)
    · have := add_mem (a.mul p (MvPolynomial.X i)) (ProjectionToPlacesOverL.mul_mod L hx2 (ha i) (a.mem _))
      convert this using 1; abel
    · have := add_mem (a'.mul p (MvPolynomial.X i)) (ProjectionToPlacesOverL.mul_mod L' hx3 (ha' i) (a'.mem _))
      convert this using 1; abel

theorem dbl_supp {H : Type} [Group H] (j : H →* 𝒢) (K : Subgroup H) (δ : H) :
    ∀ g ∈ (ArithmeticGroupCohomology.dbl S j K δ).coeff.support, ∃ h, g = j h := by
  refine finsum_mem_induction (fun x : MonoidAlgebra S 𝒢 => ∀ g ∈ x.coeff.support, ∃ h, g = j h) ?_ ?_ ?_
  · intro g hg; simp at hg
  · intro x y hx hy g hg
    rw [MonoidAlgebra.coeff_add] at hg
    rcases Finset.mem_union.1 (Finsupp.support_add hg) with h | h
    exacts [hx g h, hy g h]
  · intro c _ g hg
    rw [MonoidAlgebra.coeff_single] at hg
    exact ⟨c.out, Finset.mem_singleton.1 (Finsupp.support_single_subset hg)⟩
end two
end CocycleLevelKilling
end IntegralDuality

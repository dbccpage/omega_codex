import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
section
open CategoryTheory
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace DoubleCosetComparison
variable {S T 𝒢 Γ N : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] [Group Γ] [AddCommGroup N] [Module S N]
theorem y_eq (y : MonoidAlgebra S 𝒢) : y = ∑ h ∈ y.coeff.support, MonoidAlgebra.single h (y.coeff h) := by
  apply MonoidAlgebra.coeff_injective
  rw [MonoidAlgebra.coeff_sum]
  simp only [MonoidAlgebra.coeff_single]
  exact (Finsupp.sum_single y.coeff).symm
theorem comm_fin (P : Subgroup 𝒢) (F : 𝒢 → N) (c : 𝒢) (p : P) (s : Finset P) (w : P → S)
    (hs : ∀ h ∈ s, h.1 * c = c * h.1) :
    ArithmeticGroupCohomology.transl N (MonoidAlgebra.mapDomain P.subtype (∑ h ∈ s, MonoidAlgebra.single h (w h))) F (p.1 * c) =
      ArithmeticGroupCohomology.transl N (∑ h ∈ s, MonoidAlgebra.single h (w h)) (fun q : P => F (q.1 * c)) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert h s hn ih =>
    rw [Finset.sum_insert hn, MonoidAlgebra.mapDomain_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      Pi.add_apply, Pi.add_apply, ih fun x hx => hs x (Finset.mem_insert_of_mem hx), MonoidAlgebra.mapDomain_single,
      ArithmeticGroupCohomology.transl_single, ArithmeticGroupCohomology.transl_single]
    congr 2
    have := hs h (Finset.mem_insert_self _ _)
    show F (p.1 * c * h.1) = F (p.1 * h.1 * c)
    rw [mul_assoc, mul_assoc, this]
theorem comm_tr (P : Subgroup 𝒢) (F : 𝒢 → N) (c : 𝒢) (p : P) (y : MonoidAlgebra S P)
    (hy : ∀ h, y.coeff h ≠ 0 → h.1 * c = c * h.1) :
    ArithmeticGroupCohomology.transl N (MonoidAlgebra.mapDomain P.subtype y) F (p.1 * c) = ArithmeticGroupCohomology.transl N y (fun q : P => F (q.1 * c)) p := by
  rw [y_eq y]
  exact comm_fin P F c p _ _ fun h hh => hy h (Finsupp.mem_support_iff.1 hh)
variable {P J : Subgroup 𝒢}
theorem fn_inv {A : (Level.triv S J).Act T} (f : ArithmeticGroupCohomology.Fn A N) {u : 𝒢} (hu : u ∈ J) (g : 𝒢) : f.val (g * u) = f.val g := by
  exact (f.2 ⟨u, hu⟩ g).trans (one_smul S _)
variable (A : (Level.triv S J).Act T) (a₁ : (Level.triv S (J.comap P.subtype)).Act T)
def restrictTranslate (c : 𝒢) (hc : ∀ u ∈ J, c * u * c⁻¹ ∈ J ∧ c⁻¹ * u * c ∈ J) (f : ArithmeticGroupCohomology.Fn A N) : ArithmeticGroupCohomology.Fn a₁ N :=
  ⟨fun p => f.val (p.1 * c), fun k g => by
    have h := fn_inv f (hc k.1.1 k.2).2 (g.1 * c)
    have e : g.1 * c * (c⁻¹ * k.1.1 * c) = (g * k.1).1 * c := by
      show _ = g.1 * k.1.1 * c
      group
    rw [e] at h
    show f.val ((g * k.1).1 * c) = _
    rw [h]
    exact (one_smul S _).symm⟩
def Off (C : Set 𝒢) : Prop := ∀ s, ∃ y : MonoidAlgebra S P, a₁.op s - y ∈ (Level.triv S (J.comap P.subtype)).ideal ∧
  A.op s - MonoidAlgebra.mapDomain P.subtype y ∈ (Level.triv S J).ideal ∧ ∀ h, y.coeff h ≠ 0 → ∀ c ∈ C, h.1 * c = c * h.1
variable {A a₁}
def restrictTranslateLinear {C : Set 𝒢} (hO : Off A a₁ C) {c : 𝒢} (hcC : c ∈ C) (hc : ∀ u ∈ J, c * u * c⁻¹ ∈ J ∧ c⁻¹ * u * c ∈ J) :
    ArithmeticGroupCohomology.Fn A N →ₗ[T] ArithmeticGroupCohomology.Fn a₁ N where
  toFun := restrictTranslate A a₁ c hc
  map_add' _ _ := ArithmeticGroupCohomology.Fn.ext fun _ => rfl
  map_smul' t f := ArithmeticGroupCohomology.Fn.ext fun p => by
    obtain ⟨y, h1, h2, h3⟩ := hO t
    show ArithmeticGroupCohomology.transl N (A.op t) f.val (p.1 * c) = ArithmeticGroupCohomology.transl N (a₁.op t) (restrictTranslate A a₁ c hc f).val p
    rw [Level.Act.congr N h2 (f := f.val) f.2, Level.Act.congr N h1 (f := (restrictTranslate A a₁ c hc f).val) (restrictTranslate A a₁ c hc f).2]
    exact comm_tr P f.val c p y fun h hh => h3 h hh c hcC
variable {ρ : Representation S Γ N} {ι : Γ →* P} {ι₀ : Γ →* 𝒢}
def restrictTranslateRepHom {C : Set 𝒢} (hO : Off A a₁ C) {c : 𝒢} (hcC : c ∈ C) (hc : ∀ u ∈ J, c * u * c⁻¹ ∈ J ∧ c⁻¹ * u * c ∈ J)
    (hι : ∀ q, (ι q).1 = ι₀ q) : coefficientModule A ρ ι₀ ⟶ coefficientModule a₁ ρ ι :=
  Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (restrictTranslateLinear (N := N) hO hcC hc) fun γ f => ArithmeticGroupCohomology.Fn.ext fun p => by
    show ρ γ (f.val ((ι₀ γ)⁻¹ * (p.1 * c))) = ρ γ (f.val (((ι γ)⁻¹ * p).1 * c))
    have e : ((ι γ)⁻¹ * p).1 = (ι₀ γ)⁻¹ * p.1 := by rw [Subgroup.coe_mul, Subgroup.coe_inv, hι]
    rw [e, mul_assoc])
variable (P J) in
def dc : Setoid 𝒢 where
  r g g' := ∃ p ∈ P, ∃ u ∈ J, g' = p * g * u
  iseqv := ⟨fun g => ⟨1, one_mem _, 1, one_mem _, by simp⟩,
    fun ⟨p, hp, u, hu, e⟩ => ⟨p⁻¹, inv_mem hp, u⁻¹, inv_mem hu, by rw [e]; group⟩,
    fun ⟨p, hp, u, hu, e⟩ ⟨p', hp', u', hu', e'⟩ => ⟨p' * p, mul_mem hp' hp, u * u', mul_mem hu hu', by rw [e', e]; group⟩⟩
theorem bij {C : Set 𝒢} (hO : Off A a₁ C) (rep : Quotient (dc P J) → 𝒢) (hC : ∀ d, rep d ∈ C)
    (hr : ∀ d, Quotient.mk (dc P J) (rep d) = d) (hc : ∀ d, ∀ u ∈ J, rep d * u * (rep d)⁻¹ ∈ J ∧ (rep d)⁻¹ * u * rep d ∈ J) :
    Function.Bijective fun (x : ArithmeticGroupCohomology.Fn A N) d => restrictTranslateLinear (N := N) hO (hC d) (hc d) x := by
  have hg : ∀ g, ∃ p : P, ∃ u ∈ J, g = p.1 * rep (Quotient.mk (dc P J) g) * u := fun g => by
    obtain ⟨p, hp, u, hu, e⟩ := Quotient.exact (hr (Quotient.mk (dc P J) g))
    exact ⟨⟨p, hp⟩, u, hu, e⟩
  constructor
  · intro f f' h
    refine ArithmeticGroupCohomology.Fn.ext fun g => ?_
    obtain ⟨p, u, hu, e⟩ := hg g
    have := congrArg (fun x : ArithmeticGroupCohomology.Fn a₁ N => x.val p) (congrFun h (Quotient.mk (dc P J) g))
    exact ((congrArg f.val e).trans (fn_inv f hu _)).trans (this.trans ((congrArg f'.val e).trans (fn_inv f' hu _)).symm)
  · intro F
    choose π υ hυ e using hg
    have key : ∀ d (p p' : P) (u u' : 𝒢), u ∈ J → u' ∈ J → p.1 * rep d * u = p'.1 * rep d * u' → (F d).val p = (F d).val p' := by
      intro d p p' u u' hu hu' e'
      have hq : (p'⁻¹ * p).1 ∈ J := by
        have : (p'⁻¹ * p).1 = rep d * (u' * u⁻¹) * (rep d)⁻¹ := by
          rw [Subgroup.coe_mul, Subgroup.coe_inv]
          have h1 : p.1 = p'.1 * rep d * u' * u⁻¹ * (rep d)⁻¹ := by rw [← e']; group
          rw [h1]; group
        rw [this]; exact (hc d _ (mul_mem hu' (inv_mem hu))).1
      have h3 : (F d).val (p' * (p'⁻¹ * p)) = (F d).val p' := ((F d).2 ⟨p'⁻¹ * p, hq⟩ p').trans (one_smul S _)
      rwa [mul_inv_cancel_left] at h3
    let f0 : 𝒢 → N := fun g => (F (Quotient.mk (dc P J) g)).val (π g)
    have val_eq : ∀ g d (p : P) u, Quotient.mk (dc P J) g = d → u ∈ J → g = p.1 * rep d * u → f0 g = (F d).val p := by
      intro g d p u hd hu eg
      subst hd
      exact key _ _ _ _ _ (hυ g) hu ((e g).symm.trans eg)
    have hmem : f0 ∈ (Level.triv S J).sub N := fun k g => by
      have h1 : Quotient.mk (dc P J) (g * k.1) = Quotient.mk (dc P J) g :=
        Quotient.sound ⟨1, one_mem _, k.1⁻¹, inv_mem k.2, by group⟩
      have h2 := val_eq (g * k.1) _ (π g) (υ g * k.1) h1 (mul_mem (hυ g) k.2) (by
        conv_lhs => rw [e g]
        group)
      exact h2.trans (one_smul S _).symm
    refine ⟨⟨f0, hmem⟩, funext fun d => ArithmeticGroupCohomology.Fn.ext fun p => ?_⟩
    refine val_eq (p.1 * rep d) d p 1 ?_ (one_mem _) (by simp)
    have h4 : Quotient.mk (dc P J) (p.1 * rep d) = Quotient.mk (dc P J) (rep d) :=
      Quotient.sound ⟨p.1⁻¹, inv_mem p.2, 1, one_mem _, by group⟩
    exact h4.trans (hr d)
theorem kill (hCoh : CohIso) {C : Set 𝒢} (hO : Off A a₁ C) (hc : ∀ c ∈ C, ∀ u ∈ J, c * u * c⁻¹ ∈ J ∧ c⁻¹ * u * c ∈ J)
    (hd : ∀ g, ∃ p ∈ P, ∃ c ∈ C, ∃ u ∈ J, g = p * c * u) (hι : ∀ q, (ι q).1 = ι₀ q) (t : T) (n : ℕ)
    (hk : ∀ x : coefficientCohomology a₁ ρ ι n, t • x = 0) (x : coefficientCohomology A ρ ι₀ n) : t • x = 0 := by
  have hrep : ∀ d : Quotient (dc P J), ∃ c ∈ C, Quotient.mk (dc P J) c = d := fun d => by
    induction d using Quotient.inductionOn with
    | h g =>
      obtain ⟨p, hp, c, hcC, u, hu, e⟩ := hd g
      exact ⟨c, hcC, Quotient.sound ⟨p, hp, u, hu, e⟩⟩
  choose rep hC hr using hrep
  have hb := bij (N := N) hO rep hC hr fun d => hc _ (hC d)
  obtain ⟨e⟩ := hCoh.2.2 T Γ (Quotient (dc P J)) (coefficientModule A ρ ι₀) (fun _ => coefficientModule a₁ ρ ι)
    (fun d => restrictTranslateRepHom hO (hC d) (hc _ (hC d)) hι) hb n
  apply e.injective
  rw [map_smul, map_zero]
  funext d
  exact hk _
end DoubleCosetComparison
end AutomorphicCohomology
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ParabolicCohomologyProof
theorem lvCoh_holds : ParabolicLevelStatements.ParabolicCohomologyComparison := by
  intro hC E _ _ S m a b σ A a₁ ι δ _ _ W hm hι hO t n hk x
  refine DoubleCosetComparison.kill (P := parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a) (J := ArithmeticGroupCohomology.prodGL fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (a + b) (m w)) hC
    (C := AdelicIwasawaDecomposition.SupportedMaximalCompact S) (fun s => ?_) (fun c hc u hu => AdelicIwasawaDecomposition.conj_Cs S m hc hu)
    (fun g => AdelicIwasawaDecomposition.dec S m hm a g) hι t n hk x
  obtain ⟨y, h1, h2, h3⟩ := hO s
  exact ⟨y, h1, h2, fun h hh c hc => AdelicIwasawaDecomposition.comm_Cs hc (h3 h hh)⟩
end ParabolicCohomologyProof
end AutomorphicCohomology
end
end

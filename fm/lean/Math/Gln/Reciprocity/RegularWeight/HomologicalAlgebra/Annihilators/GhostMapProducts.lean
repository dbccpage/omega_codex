import Gln.Reciprocity.RegularWeight.Algebra.Patching.LimitOfModels
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.ChangeOfRing
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.FunctionSpaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.PatchedHeckeAlgebra
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.InducedModules.LevelChangedAtSplitPlaces
import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.ComplexBaseChange
import Gln.Reciprocity.RegularWeight.Algebra.Patching.TruncatedPowerSeries
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Annihilators.QuotientOfProduct
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
section

open DerivedPatching DerivedPatching.MinimalModelAnnihilator IsLocalRing

namespace IntegralDuality.GhostProductAnnihilators
theorem act_prodF {A B P : Type} [CommRing A] [CommRing B] [CommRing P] {σ : B →+* P} {s : B →+* A} {n : ℕ} {dg : Fin n → ℕ} {d : SquareMatrix₉ n A}
    {τ : P → SquareMatrix₉ n A} (h : Act σ s dg d τ) : ∀ (k : ℕ) (f : Fin k → P),
    IsMatrixNullHomotopic dg d (τ (∏ i, f i) - (List.ofFn fun i => τ (f i)).prod)
  | 0, f => by simpa using GradedMatrixComplexes.act_one h
  | k + 1, f => by
    have ih := act_prodF h k fun i => f (Fin.succ i)
    have h1 := GradedMatrixComplexes.isMatrixNullHomotopic_add (h.mul (f 0) (∏ i, f (Fin.succ i))) (GradedMatrixComplexes.isMatrixNullHomotopic_mul_left (h.chn (f 0)) ih)
    rw [Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons]
    convert h1 using 1
    noncomm_ring

open NormFunctor.KilledComplexFreeness NormFunctor.MinimalModelFiniteLocal in
theorem ghostP (A T : Type) [CommRing A] [CommRing T] [IsLocalRing A] [Finite A] (s : A →+* T) (C : Cx T)
    (c : ℕ → ℕ) (D : ℕ) (hF : C.Fr s) (hC : NormFunctor.Card C ((maximalIdeal A).map s) c D) (f : Fin (D + 1) → T)
    (hf : ∀ k j, f k ∈ C.QuotientCohomologyAnnihilator ⊥ j) (𝔟 : Ideal A) (j : ℕ) : ∏ k, f k ∈ C.QuotientCohomologyAnnihilator (𝔟.map s) j := by
  obtain ⟨r, hr⟩ := max_nil A
  have hq : 1 < Nat.card (A ⧸ maximalIdeal A) := by
    have : Finite (A ⧸ maximalIdeal A) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
    have : Nontrivial (A ⧸ maximalIdeal A) := Ideal.Quotient.nontrivial_iff.2 (maximalIdeal.isMaximal A).ne_top
    exact Finite.one_lt_card
  choose e he using fun j => pow_card C s (maximalIdeal A) j (hC.1 j).1
  obtain ⟨n, dg, hD, hcnt⟩ := exists_grading_card_fiber_eq D e fun j hj => by
    have h1 := (he j).symm.trans ((hC.1 j).2.trans (hC.2 j hj))
    exact Nat.pow_right_injective hq (by simpa using h1)
  obtain ⟨d, τ, hA, -, -, hAnn⟩ := DerivedPatching.C.minimal_model_exists A T s ⊥ (maximalIdeal A) (fun _ => C) n dg
    (maximalIdeal.isMaximal A) ‹_› bot_le ⟨r, hr⟩ (fun _ => hF) (eqv_self _ Ideal.map_bot)
    (fun j => ⟨(hC.1 j).1, by rw [he j, hcnt j]⟩)
  have hb : Function.Bijective (Ideal.Quotient.mk (⊥ : Ideal A)) :=
    ⟨(RingHom.injective_iff_ker_eq_bot _).2 (Ideal.mk_ker), Ideal.Quotient.mk_surjective⟩
  have hk : ∀ k j, KillsCohomology₃ dg (d true) (τ true (f k)) j := fun k j => by
    have h1 := hf k j
    rw [← Ideal.map_bot (f := s), ← hAnn true ⊥ j] at h1
    exact GradedMatrixComplexes.kil_of_kil_map_of_bijective hb h1
  have hg := DerivedPatching.C.ghostM A n D dg (d true) (fun k => τ true (f k)) (hA true).dif hD
    fun k => ⟨(hA true).chn _, hk k⟩
  have hn : IsMatrixNullHomotopic dg (d true) (τ true (∏ k, f k)) := GradedMatrixComplexes.isMatrixNullHomotopic_of_sub hg (act_prodF (hA true) (D + 1) f)
  rw [← hAnn true 𝔟 j]
  exact GradedMatrixComplexes.killsCohomology_of_isMatrixNullHomotopic (GradedMatrixComplexes.isMatrixNullHomotopic_map _ hn) j
end IntegralDuality.GhostProductAnnihilators
end
section

open IsLocalRing NormFunctor

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace IntegralDuality.ReductionAnnihilatorProduct
variable {A T T₀ Γ N : Type} [CommRing A] [IsLocalRing A] [Finite A] [CommRing T] [CommRing T₀] [Group Γ]
  [AddCommGroup N] [Module T N] [Module T₀ N]

structure Red (s : A →+* T) (ρ : Representation T Γ N) (𝔟 : Ideal A) {T' N' : Type} [CommRing T'] [AddCommGroup N']
    [Module T' N'] (ρ' : Representation T' Γ N') (u : N →+ N') : Prop where
  sur : Function.Surjective u
  ker : ∀ x, u x = 0 ↔ x ∈ ((𝔟.map s) • ⊤ : Submodule T N)
  eqv : ∀ γ x, u (ρ γ x) = ρ' γ (u x)

theorem mem_annihilator_iff_smul_cohomology_eq_zero (s : A →+* T) (ρ : Representation T Γ N) (𝔟 : Ideal A) {T' N' : Type} [CommRing T'] [AddCommGroup N']
    [Module T' N'] (ρ' : Representation T' Γ N') (u : N →+ N') (h : Red s ρ 𝔟 ρ' u) (j : ℕ) (f : T) (f' : T')
    (hu : ∀ x, u (f • x) = f' • u x) :
    (f ∈ (inhomogeneousCochainComplex ρ).QuotientCohomologyAnnihilator (𝔟.map s) j ↔ ∀ y : groupCohomology (Rep.of ρ') j, f' • y = 0) :=
  (NormFunctor.C.coRedM T T' Γ N N' ρ ρ' (𝔟.map s) u (Ideal.FG.map (IsNoetherian.noetherian 𝔟) s) h.sur h.ker h.eqv j).2 f f' hu

theorem card_red (s : A →+* T) (ρ : Representation T Γ N) (𝔟 : Ideal A) {T' N' : Type} [CommRing T'] [AddCommGroup N']
    [Module T' N'] (ρ' : Representation T' Γ N') (u : N →+ N') (h : Red s ρ 𝔟 ρ' u) (j : ℕ) :
    Nonempty ((inhomogeneousCochainComplex ρ).H (𝔟.map s) j ≃ groupCohomology (Rep.of ρ') j) :=
  (NormFunctor.C.coRedM T T' Γ N N' ρ ρ' (𝔟.map s) u (Ideal.FG.map (IsNoetherian.noetherian 𝔟) s) h.sur h.ker h.eqv j).1

theorem killProd (s : A →+* T) (π : T₀ →+* T) (hπ : ∀ (t : T₀) (v : N), t • v = π t • v) (ρ : Representation T Γ N)
    (ρ₀ : Representation T₀ Γ N) (hρ : ∀ γ v, ρ₀ γ v = ρ γ v) (hP : IsProductOfCopies s N) (D : ℕ)
    {T₁ N₁ : Type} [CommRing T₁] [AddCommGroup N₁] [Module T₁ N₁] (ρ₁ : Representation T₁ Γ N₁) (u₁ : N →+ N₁)
    (h₁ : Red s ρ (maximalIdeal A) ρ₁ u₁) (hfin : ∀ j, Finite (groupCohomology (Rep.of ρ₁) j))
    (htop : ∀ j, D < j → Subsingleton (groupCohomology (Rep.of ρ₁) j))
    (f : Fin (D + 1) → T₀) (hf : ∀ k j (y : groupCohomology (Rep.of ρ₀) j), f k • y = 0)
    (𝔟 : Ideal A) {T' N' : Type} [CommRing T'] [AddCommGroup N'] [Module T' N'] (ρ' : Representation T' Γ N')
    (u : N →+ N') (h : Red s ρ 𝔟 ρ' u) (f' : T') (hu : ∀ x, u ((∏ k, π (f k)) • x) = f' • u x) (j : ℕ)
    (y : groupCohomology (Rep.of ρ') j) : f' • y = 0 := by
  have hid : Red s ρ ⊥ ρ₀ (AddMonoidHom.id N) := ⟨Function.surjective_id, fun x => by
      rw [Ideal.map_bot, Submodule.bot_smul, Submodule.mem_bot]; rfl, fun γ x => (hρ γ x).symm⟩
  have hk : ∀ k j, π (f k) ∈ (inhomogeneousCochainComplex ρ).QuotientCohomologyAnnihilator ⊥ j := fun k j => by
    have := (mem_annihilator_iff_smul_cohomology_eq_zero s ρ ⊥ ρ₀ _ hid j (π (f k)) (f k) fun x => (hπ (f k) x).symm).2 (hf k j)
    rwa [Ideal.map_bot] at this
  have hC : NormFunctor.Card (inhomogeneousCochainComplex ρ) ((maximalIdeal A).map s) (fun j => Nat.card ((inhomogeneousCochainComplex ρ).H ((maximalIdeal A).map s) j)) D := by
    refine ⟨fun j => ⟨?_, rfl⟩, fun j hj => ?_⟩
    · obtain ⟨e⟩ := card_red s ρ _ ρ₁ u₁ h₁ j
      haveI := hfin j; exact Finite.of_equiv _ e.symm
    · obtain ⟨e⟩ := card_red s ρ _ ρ₁ u₁ h₁ j
      haveI := htop j hj
      haveI : Subsingleton ((inhomogeneousCochainComplex ρ).H ((maximalIdeal A).map s) j) := e.injective.subsingleton
      exact Nat.card_unique
  have hg := IntegralDuality.GhostProductAnnihilators.ghostP A T s (inhomogeneousCochainComplex ρ) _ D (NormFunctor.LevelCochainFreeness.fr_zero ρ s hP) hC (fun k => π (f k)) hk 𝔟 j
  exact (mem_annihilator_iff_smul_cohomology_eq_zero s ρ 𝔟 ρ' u h j _ f' hu).1 hg y

section sum
open NormFunctor.CochainChangeOfRing NormFunctor.ChangeOfRingAnnihilation DerivedPatching.PrimaryPartComplex
theorem killSum {T T' Γ N : Type} [CommRing T] [CommRing T'] [Group Γ] [AddCommGroup N] [Module T N]
    (ρ : Representation T Γ N) (r : ℕ) (N' : Fin r → Type) [∀ i, AddCommGroup (N' i)] [∀ i, Module T' (N' i)]
    (ρ' : ∀ i, Representation T' Γ (N' i)) (u : N ≃+ (∀ i, N' i)) (f : T) (f' : T')
    (he : ∀ γ x i, u (ρ γ x) i = ρ' i γ (u x i)) (hf : ∀ x i, u (f • x) i = f' • u x i) (j : ℕ)
    (hy : ∀ i (y : groupCohomology (Rep.of (ρ' i)) j), f' • y = 0) (y : groupCohomology (Rep.of ρ) j) : f • y = 0 := by
  revert y
  rw [gc_kill]
  intro v hv
  let q : ∀ i, N →+ N' i := fun i => (Pi.evalAddMonoidHom _ i).comp u.toAddMonoidHom
  have hd : ∀ i, _ := fun i => pX_comm_differential (ρ := ρ) (ρ' := ρ' i) (q i) (fun γ x => he γ x i)
  have hz : ∀ i, pX (ρ := ρ) (ρ' := ρ' i) (q i) j v ∈ (inhomogeneousCochainComplex (ρ' i)).Z ⊥ j := fun i =>
    (mem_Z_bot _ _ _).2 (by rw [← hd, (mem_Z_bot _ _ _).1 hv, map_zero])
  have hB := fun i => (gc_kill (ρ' i) j f').1 (hy i) _ (hz i)
  have hval : ∀ i g, (f' • pX (ρ := ρ) (ρ' := ρ' i) (q i) j v : (Fin j → Γ) → N' i) g = u (f • (v : (Fin j → Γ) → N) g) i :=
    fun i g => (hf _ i).symm
  cases j with
  | zero =>
    refine (show f • v = 0 from funext fun g => u.injective (funext fun i => ?_))
    have h0 : f' • pX (ρ := ρ) (ρ' := ρ' i) (q i) 0 v = 0 := hB i
    have := hval i g
    rw [h0] at this
    have e0 : u (0 : N) i = 0 := by simp
    exact this.symm.trans e0.symm
  | succ j =>
    choose w hw using hB
    let x : (inhomogeneousCochainComplex ρ).X j := fun g => u.symm fun i => (w i : (Fin j → Γ) → N' i) g
    have hx : ∀ i, pX (ρ := ρ) (ρ' := ρ' i) (q i) j x = w i := fun i => funext fun g => by
      show u (u.symm _) i = _
      rw [AddEquiv.apply_symm_apply]
    refine ⟨x, funext fun g => u.injective (funext fun i => ?_)⟩
    have h1 := hd i j x
    rw [hx, hw] at h1
    exact (congrFun h1 g).trans (hval i g)
end sum
end IntegralDuality.ReductionAnnihilatorProduct
end
end
section

open ArithmeticGroupCohomology
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace IntegralDuality.ReductionTrivialCoefficients
variable {S 𝒢 : Type} [CommRing S] [Group 𝒢] {K' : Subgroup 𝒢}

theorem mem_triv {N : Type} [AddCommGroup N] [Module S N] (f : 𝒢 → N) :
    f ∈ (Level.triv S K').sub N ↔ ∀ k ∈ K', ∀ g, f (g * k) = f g :=
  ⟨fun h k hk g => (h ⟨k, hk⟩ g).trans (one_smul S _), fun h k g => (h k.1 k.2 g).trans (one_smul S _).symm⟩

theorem transl_comp {M M' : Type} [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M'] (φ : M →ₗ[S] M')
    (x : MonoidAlgebra S 𝒢) (f : 𝒢 → M) : transl M' x (φ ∘ f) = φ ∘ transl M x f := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => funext g; simp
  | add x y hx hy => funext g; simp only [map_add, LinearMap.add_apply, Pi.add_apply, hx, hy, Function.comp_apply]
  | single h c => funext g; simp [transl_single]

variable {T₀ : Type} [CommRing T₀] [Algebra S T₀] (a : (Level.triv S K').Act T₀)

def mapValues₂ {M M' : Type} [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M'] (φ : M →ₗ[S] M') :
    Fn a M →+ Fn a M' where
  toFun f := ⟨φ ∘ f.val, (mem_triv _).2 fun k hk g => by
    simp only [Function.comp_apply]; rw [(mem_triv f.val).1 f.2 k hk g]⟩
  map_zero' := Fn.ext fun g => map_zero φ
  map_add' f f' := Fn.ext fun g => map_add φ _ _

theorem mapValues_val {M M' : Type} [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M'] (φ : M →ₗ[S] M')
    (f : Fn a M) (g : 𝒢) : (mapValues₂ a φ f).val g = φ (f.val g) := rfl

theorem mapValues_smul {M M' : Type} [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M'] (φ : M →ₗ[S] M')
    (t : T₀) (f : Fn a M) : mapValues₂ a φ (t • f) = t • mapValues₂ a φ f :=
  Fn.ext fun g => by
    show φ (transl M (a.op t) f.val g) = transl M' (a.op t) (φ ∘ f.val) g
    rw [transl_comp]; rfl

theorem mapValues_rho {Γ : Type} [Group Γ] (ι : Γ →* 𝒢) {M M' : Type} [AddCommGroup M] [Module S M] [AddCommGroup M']
    [Module S M'] (ρ : Representation S Γ M) (ρ' : Representation S Γ M') (φ : M →ₗ[S] M')
    (hφ : ∀ γ v, φ (ρ γ v) = ρ' γ (φ v)) (γ : Γ) (f : Fn a M) :
    mapValues₂ a φ (AutomorphicCohomology.coefficientRepresentation a ρ ι γ f) = AutomorphicCohomology.coefficientRepresentation a ρ' ι γ (mapValues₂ a φ f) := Fn.ext fun g => hφ γ _

theorem mapF_surjective {M M' : Type} [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M'] (φ : M →ₗ[S] M')
    (hφ : Function.Surjective φ) : Function.Surjective (mapValues₂ a φ) := fun f' => by
  choose s hs using hφ
  refine ⟨⟨fun g => s (f'.val g), (mem_triv _).2 fun k hk g => ?_⟩, Fn.ext fun g => hs _⟩
  show s (f'.val (g * k)) = s (f'.val g)
  rw [(mem_triv f'.val).1 f'.2 k hk g]

section prof
variable {A : Type} [CommRing A] [Algebra S A] {d : ℕ}
def cosetFunAddEquiv : Fn a (Fin d → A) ≃+ ((𝒢 ⧸ K') × Fin d → A) where
  toFun f p := f.val p.1.out p.2
  invFun h := ⟨fun g i => h (QuotientGroup.mk g, i), (mem_triv _).2 fun k hk g => by
    funext i; simp only [QuotientGroup.mk_mul_of_mem g hk]⟩
  left_inv f := Fn.ext fun g => funext fun i => by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K' g
    show f.val (QuotientGroup.mk g : 𝒢 ⧸ K').out i = f.val g i
    rw [hk, (mem_triv f.val).1 f.2 k k.2 g]
  right_inv h := funext fun p => by
    show h (QuotientGroup.mk p.1.out, p.2) = h p
    rw [QuotientGroup.out_eq']
  map_add' f f' := rfl

theorem proF {T : Type} [CommRing T] [Module T (Fn a (Fin d → A))] (s : A →+* T)
    (hs : ∀ x (v : Fn a (Fin d → A)), (s x • v).val = x • v.val) : NormFunctor.IsProductOfCopies s (Fn a (Fin d → A)) :=
  ⟨_, cosetFunAddEquiv a, fun x v => funext fun p => by
    show (s x • v).val p.1.out p.2 = x * v.val p.1.out p.2
    rw [hs]; rfl⟩
end prof

section quot
variable {Γ N : Type} [Group Γ] [AddCommGroup N] [Module T₀ N] (𝔦 : Ideal T₀) (h𝔦 : ∀ t ∈ 𝔦, ∀ v : N, t • v = 0)
include h𝔦
abbrev modQ : Module (T₀ ⧸ 𝔦) N := Module.IsTorsionBySet.module fun v t => h𝔦 t.1 t.2 v

theorem quotient_module_smul (t : T₀) (v : N) : (letI := modQ 𝔦 h𝔦; (Ideal.Quotient.mk 𝔦 t • v)) = t • v := by
  letI := modQ 𝔦 h𝔦
  exact Module.IsTorsionBySet.mk_smul _ t v

def quotientScalarsMap (ρ : Representation T₀ Γ N) (γ : Γ) : (letI := modQ 𝔦 h𝔦; N →ₗ[T₀ ⧸ 𝔦] N) :=
  letI := modQ 𝔦 h𝔦
  { toFun := ρ γ
    map_add' := map_add _
    map_smul' := fun c v => by
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective c
      simp only [RingHom.id_apply]
      rw [quotient_module_smul 𝔦 h𝔦, quotient_module_smul 𝔦 h𝔦, map_smul] }

def quotientScalarsRep (ρ : Representation T₀ Γ N) : (letI := modQ 𝔦 h𝔦; Representation (T₀ ⧸ 𝔦) Γ N) :=
  letI := modQ 𝔦 h𝔦
  { toFun := quotientScalarsMap 𝔦 h𝔦 ρ
    map_one' := LinearMap.ext fun v => by simp [quotientScalarsMap]
    map_mul' := fun x y => LinearMap.ext fun v => by simp [quotientScalarsMap] }

theorem quotientScalarsRep_apply (ρ : Representation T₀ Γ N) (γ : Γ) (v : N) : quotientScalarsRep 𝔦 h𝔦 ρ γ v = ρ γ v := rfl
end quot

section red
variable {A Q : Type} [CommRing A] [Algebra S A] [CommRing Q] [Algebra S Q] {d : ℕ}
def reduceValues (q : A →ₐ[S] Q) : Fn a (Fin d → A) →+ Fn a (Fin d → Q) := mapValues₂ a (q.toLinearMap.compLeft (Fin d))

theorem reduceValues_val (q : A →ₐ[S] Q) (f : Fn a (Fin d → A)) (g : 𝒢) (i : Fin d) : (reduceValues a q f).val g i = q (f.val g i) := rfl

theorem reduceValues_eq_zero_iff {T : Type} [CommRing T] [Module T (Fn a (Fin d → A))] (s : A →+* T)
    (hs : ∀ x (v : Fn a (Fin d → A)), (s x • v).val = x • v.val) (q : A →ₐ[S] Q) (c : A)
    (hq : ∀ x, q x = 0 ↔ x ∈ Ideal.span {c}) (hT : ∀ (t : T) (m : Fn a (Fin d → A)), reduceValues a q m = 0 → reduceValues a q (t • m) = 0)
    (x : Fn a (Fin d → A)) : reduceValues a q x = 0 ↔ x ∈ ((Ideal.span {c}).map s • ⊤ : Submodule T _) := by
  constructor
  · intro hx
    have hv : ∀ g i, x.val g i ∈ Ideal.span {c} := fun g i => (hq _).1 (by
      have := congrArg (fun f : Fn a (Fin d → Q) => f.val g i) hx
      exact this)
    let ch : A → A := fun v => if h : v ∈ Ideal.span {c} then (Ideal.mem_span_singleton'.1 h).choose else 0
    have hch : ∀ v ∈ Ideal.span {c}, ch v * c = v := fun v h => by
      show (if h : v ∈ Ideal.span {c} then (Ideal.mem_span_singleton'.1 h).choose else 0) * c = v
      rw [dif_pos h]
      exact (Ideal.mem_span_singleton'.1 h).choose_spec
    let w : Fn a (Fin d → A) := ⟨fun g i => ch (x.val g i), (mem_triv _).2 fun k hk g => by
      funext i; simp only [(mem_triv x.val).1 x.2 k hk g]⟩
    have hxw : x = s c • w := Fn.ext fun g => by
      rw [hs]; funext i
      show x.val g i = c * ch (x.val g i)
      rw [mul_comm, hch _ (hv g i)]
    rw [hxw]
    exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem s (Ideal.mem_span_singleton_self c)) trivial
  · intro hx
    let J : Ideal T := { carrier := {r | ∀ n : Fn a (Fin d → A), reduceValues a q (r • n) = 0}
                         add_mem' := fun {r r'} hr hr' n => by rw [add_smul, map_add, hr, hr', add_zero]
                         zero_mem' := fun n => by rw [zero_smul, map_zero]
                         smul_mem' := fun t r hr n => by rw [smul_eq_mul, mul_smul]; exact hT t _ (hr n) }
    have hJ : (Ideal.span {c}).map s ≤ J := Ideal.map_le_iff_le_comap.2 fun y hy n => Fn.ext fun g => by
      funext i
      show q ((s y • n).val g i) = 0
      rw [hs]; show q (y * n.val g i) = 0
      rw [map_mul, (hq y).2 hy, zero_mul]
    refine Submodule.smul_induction_on hx (fun r hr n _ => hJ hr n) fun m m' hm hm' => ?_
    rw [map_add, hm, hm', add_zero]
end red
end IntegralDuality.ReductionTrivialCoefficients
end
end
section

open ChangeOfWeight ArithmeticGroupCohomology Classicality

set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.TranslationHeckeCompatibility

theorem transl_eq_multiset_sum {S G N : Type} [CommRing S] [Group G] [AddCommGroup N] [Module S N] (X : Multiset G) (φ : G → N)
    (g : G) : transl N (NormFunctor.opS S X) φ g = (X.map fun h => φ (g * h)).sum := by
  induction X using Multiset.induction_on with
  | empty => simp [NormFunctor.opS]
  | cons h X ih =>
    have : NormFunctor.opS S (h ::ₘ X) = MonoidAlgebra.single h 1 + NormFunctor.opS S X := by simp [NormFunctor.opS]
    rw [this, map_add, LinearMap.add_apply, Pi.add_apply, transl_single, one_smul, ih, Multiset.map_cons,
      Multiset.sum_cons]

theorem sum_congr {G N : Type} [Group G] [AddCommGroup N] {K0 : Subgroup G} (X X' : Multiset G)
    (hX : NormFunctor.opS ℤ X - NormFunctor.opS ℤ X' ∈ (Level.triv ℤ K0).ideal) (φ : G → N) (hφ : ∀ k ∈ K0, ∀ g, φ (g * k) = φ g)
    (g : G) : (X.map fun h => φ (g * h)).sum = (X'.map fun h => φ (g * h)).sum := by
  have hs : φ ∈ (Level.triv ℤ K0).sub N := (IntegralDuality.ReductionTrivialCoefficients.mem_triv φ).2 hφ
  rw [← transl_eq_multiset_sum (S := ℤ), ← transl_eq_multiset_sum (S := ℤ), Level.Act.congr N hX hs]

section ind
variable {A R Γ Gq 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group Gq] [Group 𝒢] [Algebra A R]
  {P : HeckeMonoidDatum Γ 𝒢 σ} {F : CategoryTheory.Functor (ModuleCat.{0} A) (Rep.{0} R Γ)} {a : FiniteCoefficientModule A P.Δ} {ι : Γ →* Gq}
  {K' : Subgroup Gq} {e : FX P F a →+ (Gq → a.X)} {jp : Gq →* 𝒢} {sp : 𝒢 →* Gq}

theorem b_op (he : IntegralDuality.FunctionModelKernelOperator.FnId P F a ι K' e) (hs : IntegralDuality.FunctionModelKernelOperator.SecD P ι K' jp sp) (pr : Gq →* Gq)
    (bf : (indRep P F a).V → Gq → a.X) (hb : ∀ x g, bf x g = IntegralDuality.FunctionModelKernelOperator.ev P F a e jp x ((pr g)⁻¹ * g))
    (t : R) (X : Multiset Gq) (hX : ∀ h ∈ X, jp h = 1 ∧ pr h = 1)
    (ht : ∀ x z, e (t • x) z = (X.map fun h => e x (z * h)).sum) (x : (indRep P F a).V) (g : Gq) :
    bf ((MvPolynomial.C t : MvPolynomial σ R) • x) g = (X.map fun h => bf x (g * h)).sum := by
  rw [hb, IntegralDuality.FunctionModelKernelOperator.kerOp_one he hs t X (fun h hh => (hX h hh).1) ht x, IntegralDuality.FunctionModelKernelOperator.multiset_sum_single_one_apply]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun h hh => ?_)
  rw [hb, map_mul, (hX h hh).2, mul_one, mul_assoc]
end ind

section compat
variable {S Gq ι₁ Γ T : Type} [CommRing S] [Group Gq] [Group Γ] [CommRing T] {Kp : Subgroup Gq}
  (a : (Level.triv S Kp).Act (MvPolynomial ι₁ S)) {M : Type} [AddCommGroup M] [Module S M] (𝓜 : Rep.{0} T Γ)
  (ψ : MvPolynomial ι₁ S →+* T) (b : 𝓜.V →+ Fn a M)

theorem compat (hC : ∀ (o : S) x, b (ψ (MvPolynomial.C o) • x) = o • b x)
    (hX : ∀ v : ι₁, ∃ X : Multiset Gq, a.op (MvPolynomial.X v) - NormFunctor.opS S X ∈ (Level.triv S Kp).ideal ∧
      ∀ x g, (b (ψ (MvPolynomial.X v) • x)).val g = (X.map fun h => (b x).val (g * h)).sum)
    (f : MvPolynomial ι₁ S) (x : 𝓜.V) : b (ψ f • x) = f • b x := by
  induction f using MvPolynomial.induction_on generalizing x with
  | C o => rw [hC, ← MvPolynomial.algebraMap_eq, algebraMap_smul]
  | add p q hp hq => rw [map_add, add_smul, map_add, hp, hq, add_smul]
  | mul_X p v hp =>
    obtain ⟨X, hXi, hXs⟩ := hX v
    have h1 : b (ψ (MvPolynomial.X v) • x) = MvPolynomial.X v • b x := Fn.ext fun g => by
      rw [hXs, Fn.smul_val]
      exact ((congrFun (Level.Act.congr M hXi (b x).2) g).trans (transl_eq_multiset_sum X _ g)).symm
    rw [map_mul, mul_smul, hp, h1, ← mul_smul]
end compat
end IntegralDuality.TranslationHeckeCompatibility
end
end
section

open IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NormFunctor
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace IntegralDuality.TruncatedLocalRing
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem l_max (fd : FiniteDimensional ℚ_[l] E) : (l : OE E) ∈ maximalIdeal (OE E) := by
  obtain ⟨-, ϖ, hmax, -, hlam⟩ := IntegralDuality.IntegerRingTorsionBound.facts fd
  rw [← hlam]
  exact Ideal.subset_span ⟨(l : OE E), LocalLiftingRing.norm_natCast_coefficientRing_lt_one, by simp⟩

theorem lb_ne (fd : FiniteDimensional ℚ_[l] E) (b : ℕ) : ((l : OE E) ^ b) ≠ 0 := by
  have := IntegralDuality.IntegerRingTorsionBound.isDiscreteValuationRing_coeffIntegers fd
  exact pow_ne_zero _ fun h => LocalLiftingRing.l_ne (l := l) (by simpa using congrArg Subtype.val h)

theorem finite_truncation₂ (fd : FiniteDimensional ℚ_[l] E) (b : ℕ) : Finite (IntegersModPrimePow E b) := NormFunctor.FiniteLevelQuotient.fin_quot fd (lb_ne fd b)

theorem ne_top (fd : FiniteDimensional ℚ_[l] E) {b : ℕ} (hb : 1 ≤ b) : Ideal.span {(l : OE E) ^ b} ≠ ⊤ := fun h => by
  have h1 : (l : OE E) ^ b ∈ maximalIdeal (OE E) := Ideal.pow_mem_of_mem _ (l_max fd) _ (by omega)
  exact (maximalIdeal.isMaximal (OE E)).ne_top (Ideal.eq_top_of_isUnit_mem _ h1
    ((Ideal.span_singleton_eq_top).1 h))

theorem isLocalRing_tru (fd : FiniteDimensional ℚ_[l] E) {b : ℕ} (hb : 1 ≤ b) : IsLocalRing (IntegersModPrimePow E b) := by
  haveI : Nontrivial (IntegersModPrimePow E b) := Ideal.Quotient.nontrivial_iff.2 (ne_top fd hb)
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

theorem maximalIdeal_tru_eq_span (fd : FiniteDimensional ℚ_[l] E) {b : ℕ} (hb : 1 ≤ b) {ϖ : OE E}
    (hmax : maximalIdeal (OE E) = Ideal.span {ϖ}) :
    @maximalIdeal (IntegersModPrimePow E b) _ (isLocalRing_tru fd hb) = Ideal.span {Ideal.Quotient.mk _ ϖ} := by
  letI := isLocalRing_tru fd hb
  have hϖ : ϖ ∈ maximalIdeal (OE E) := hmax ▸ Ideal.mem_span_singleton_self ϖ
  refine le_antisymm (fun x hx => ?_) ((Ideal.span_singleton_le_iff_mem _).2 ?_)
  · obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective x
    have ho : o ∈ maximalIdeal (OE E) := by
      by_contra h
      exact hx ((IsLocalRing.notMem_maximalIdeal.1 h).map _)
    rw [hmax] at ho
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ho
    rw [map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · intro hu
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq] at hy
    have h1 : ϖ * o - 1 ∈ maximalIdeal (OE E) := by
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hy
      rw [← hr]
      exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ (l_max fd) _ (by omega))
    have h2 : ϖ * o ∈ maximalIdeal (OE E) := Ideal.mul_mem_right _ _ hϖ
    have := sub_mem h2 h1
    rw [sub_sub_cancel] at this
    exact (maximalIdeal.isMaximal (OE E)).ne_top ((Ideal.eq_top_iff_one _).2 this)
end IntegralDuality.TruncatedLocalRing
end
end
section

open IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NormFunctor ArithmeticGroupCohomology
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace IntegralDuality.CyclicModuleAnnihilation
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem compLeft_matrix_rep {Γ : Type} [Group Γ] {d : ℕ} (W : Γ →* Matrix (Fin d) (Fin d) (OE E)) {A Q : Type} [CommRing A]
    [Algebra (OE E) A] [CommRing Q] [Algebra (OE E) Q] (q : A →ₐ[OE E] Q) (γ : Γ) (v : Fin d → A) :
    q.toLinearMap.compLeft (Fin d) (latticeRepBaseChange W A γ v) = latticeRepBaseChange W Q γ (q.toLinearMap.compLeft (Fin d) v) := by
  funext i
  simp [latticeRepBaseChange, Matrix.mulVec, dotProduct, map_sum, LinearMap.compLeft]

theorem ker_factor (𝔞 𝔠 : Ideal (OE E)) (h : 𝔞 ≤ 𝔠) (c : OE E) (hc : 𝔠 = Ideal.span {c}) (x : OE E ⧸ 𝔞) :
    Ideal.Quotient.factorₐ (OE E) h x = 0 ↔ x ∈ Ideal.span {Ideal.Quotient.mk 𝔞 c} := by
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective x
  have e : Ideal.span {Ideal.Quotient.mk 𝔞 c} = 𝔠.map (Ideal.Quotient.mk 𝔞) := by
    rw [hc, Ideal.map_span, Set.image_singleton]
  rw [e, Ideal.mem_quotient_iff_mem h]
  show Ideal.Quotient.factor h (Ideal.Quotient.mk 𝔞 o) = 0 ↔ _
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]

theorem killCyc (fd : FiniteDimensional ℚ_[l] E) {𝒢 Γ T₀ : Type} [Group 𝒢] [Group Γ] [CommRing T₀] [Algebra (OE E) T₀]
    {K' : Subgroup 𝒢} (a : (Level.triv (OE E) K').Act T₀) (ι : Γ →* 𝒢) {d : ℕ} (W : Γ →* Matrix (Fin d) (Fin d) (OE E))
    (D b : ℕ) (hb : 1 ≤ b) (hF : FinAt E ι W K' D) (f : Fin (D + 1) → T₀) (hf : ∀ k j, AnnihilatesLatticeCohomology a ι W (IntegersModPrimePow E b) j (f k))
    (c : OE E) (hc : (l : OE E) ^ b ∈ Ideal.span {c}) (j : ℕ)
    (y : AutomorphicCohomology.coefficientCohomology a (latticeRepBaseChange W (OE E ⧸ Ideal.span {c})) ι j) : (∏ k, f k) • y = 0 := by
  obtain ⟨-, ϖ, hmax, -, hlam⟩ := IntegralDuality.IntegerRingTorsionBound.facts fd
  letI := IntegralDuality.TruncatedLocalRing.isLocalRing_tru fd hb
  haveI := IntegralDuality.TruncatedLocalRing.finite_truncation₂ fd b
  let 𝔦 : Ideal T₀ := Ideal.span {algebraMap (OE E) T₀ ((l : OE E) ^ b)}
  have hkill : ∀ v : Fn a (Fin d → IntegersModPrimePow E b), ((l : OE E) ^ b) • v = 0 := fun v => Fn.ext fun g => funext fun i => by
    show ((l : OE E) ^ b) • v.val g i = 0
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), zero_mul]
  have h𝔦 : ∀ t ∈ 𝔦, ∀ v : Fn a (Fin d → IntegersModPrimePow E b), t • v = 0 := fun t ht v => by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ht
    rw [mul_smul, algebraMap_smul, hkill, smul_zero]
  letI := IntegralDuality.ReductionTrivialCoefficients.modQ 𝔦 h𝔦
  let s : IntegersModPrimePow E b →+* T₀ ⧸ 𝔦 := Ideal.quotientMap 𝔦 (algebraMap (OE E) T₀)
    ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton_self _))
  have hs : ∀ x (v : Fn a (Fin d → IntegersModPrimePow E b)), (s x • v).val = x • v.val := fun x v => by
    obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective x
    have e : s (Ideal.Quotient.mk _ o) = Ideal.Quotient.mk 𝔦 (algebraMap _ T₀ o) := Ideal.quotientMap_mk
    rw [e, IntegralDuality.ReductionTrivialCoefficients.quotient_module_smul, algebraMap_smul]
    funext g i
    show o • v.val g i = Ideal.Quotient.mk _ o * v.val g i
    rw [Algebra.smul_def]; rfl
  have hT : ∀ {Q : Type} [CommRing Q] [Algebra (OE E) Q] (q : IntegersModPrimePow E b →ₐ[OE E] Q) (t : T₀ ⧸ 𝔦)
      (m : Fn a (Fin d → IntegersModPrimePow E b)), IntegralDuality.ReductionTrivialCoefficients.reduceValues a q m = 0 → IntegralDuality.ReductionTrivialCoefficients.reduceValues a q (t • m) = 0 := by
    intro Q _ _ q t m hm
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
    rw [IntegralDuality.ReductionTrivialCoefficients.quotient_module_smul]
    show IntegralDuality.ReductionTrivialCoefficients.mapValues₂ a _ (t • m) = 0
    rw [IntegralDuality.ReductionTrivialCoefficients.mapValues_smul]
    exact (congrArg (t • ·) hm).trans (smul_zero t)
  have hsur : ∀ {Q : Type} [CommRing Q] [Algebra (OE E) Q] (q : IntegersModPrimePow E b →ₐ[OE E] Q), Function.Surjective q →
      Function.Surjective (IntegralDuality.ReductionTrivialCoefficients.reduceValues (d := d) a q) := fun q hq =>
    IntegralDuality.ReductionTrivialCoefficients.mapF_surjective a _ fun v => ⟨fun i => (hq (v i)).choose, funext fun i => (hq (v i)).choose_spec⟩
  have hlb : Ideal.span {(l : OE E) ^ b} ≤ DerivedPatching.maximalIdealExtension₂ E (OE E) ^ 1 := by
    rw [pow_one, hlam, Ideal.span_singleton_le_iff_mem]
    exact Ideal.pow_mem_of_mem _ (IntegralDuality.TruncatedLocalRing.l_max fd) _ (by omega)
  let q₁ := Ideal.Quotient.factorₐ (OE E) hlb
  have h₁ : IntegralDuality.ReductionAnnihilatorProduct.Red s (IntegralDuality.ReductionTrivialCoefficients.quotientScalarsRep 𝔦 h𝔦 (AutomorphicCohomology.coefficientRepresentation a (latticeRepBaseChange W (IntegersModPrimePow E b)) ι)) (maximalIdeal (IntegersModPrimePow E b))
      (AutomorphicCohomology.coefficientRepresentation (Level.triv (OE E) K').scalarHeckeAction (latticeRepBaseChange W (IntegersModMaximalPow E 1)) ι)
      (IntegralDuality.ReductionTrivialCoefficients.reduceValues a q₁ : Fn a (Fin d → IntegersModPrimePow E b) →+ Fn (Level.triv (OE E) K').scalarHeckeAction (Fin d → IntegersModMaximalPow E 1)) :=
    ⟨hsur q₁ (Ideal.Quotient.factor_surjective hlb), fun x => by
      rw [IntegralDuality.TruncatedLocalRing.maximalIdeal_tru_eq_span fd hb hmax]
      exact IntegralDuality.ReductionTrivialCoefficients.reduceValues_eq_zero_iff a s hs q₁ _ (ker_factor _ _ hlb ϖ (by rw [pow_one, hlam, hmax])) (hT q₁) x,
      fun γ x => Fn.ext fun g => compLeft_matrix_rep W q₁ γ _⟩
  have hc' : Ideal.span {(l : OE E) ^ b} ≤ Ideal.span {c} := (Ideal.span_singleton_le_iff_mem _).2 hc
  let q := Ideal.Quotient.factorₐ (OE E) hc'
  have h : IntegralDuality.ReductionAnnihilatorProduct.Red s (IntegralDuality.ReductionTrivialCoefficients.quotientScalarsRep 𝔦 h𝔦 (AutomorphicCohomology.coefficientRepresentation a (latticeRepBaseChange W (IntegersModPrimePow E b)) ι)) (Ideal.span {Ideal.Quotient.mk _ c})
      (AutomorphicCohomology.coefficientRepresentation a (latticeRepBaseChange W (OE E ⧸ Ideal.span {c})) ι) (IntegralDuality.ReductionTrivialCoefficients.reduceValues a q) :=
    ⟨hsur q (Ideal.Quotient.factor_surjective hc'), fun x =>
      IntegralDuality.ReductionTrivialCoefficients.reduceValues_eq_zero_iff a s hs q _ (ker_factor _ _ hc' c rfl) (hT q) x,
      fun γ x => Fn.ext fun g => compLeft_matrix_rep W q γ _⟩
  refine IntegralDuality.ReductionAnnihilatorProduct.killProd s (Ideal.Quotient.mk 𝔦) (fun t v => (IntegralDuality.ReductionTrivialCoefficients.quotient_module_smul 𝔦 h𝔦 t v).symm)
    (IntegralDuality.ReductionTrivialCoefficients.quotientScalarsRep 𝔦 h𝔦 (AutomorphicCohomology.coefficientRepresentation a (latticeRepBaseChange W (IntegersModPrimePow E b)) ι)) (AutomorphicCohomology.coefficientRepresentation a (latticeRepBaseChange W (IntegersModPrimePow E b)) ι) (fun γ v => rfl)
    (IntegralDuality.ReductionTrivialCoefficients.proF a s hs) D _ _ h₁ (fun j => (hF j).1) (fun j hj => (hF j).2 hj) f (fun k j => hf k j)
    _ _ _ h (∏ k, f k) (fun x => ?_) j y
  rw [← map_prod, IntegralDuality.ReductionTrivialCoefficients.quotient_module_smul]
  exact IntegralDuality.ReductionTrivialCoefficients.mapValues_smul a _ _ x
end IntegralDuality.CyclicModuleAnnihilation
end
end
section

open IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NormFunctor ArithmeticGroupCohomology
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace IntegralDuality.FiniteSumAnnihilation
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

def componentLinearMap {M M₀ : Type} [AddCommGroup M] [Module (OE E) M] [AddCommGroup M₀] [Module (OE E) M₀] {d r : ℕ}
    {Q : Fin r → Type} [∀ k, AddCommGroup (Q k)] [∀ k, Module (OE E) (Q k)] (e : M ≃ₗ[OE E] (Fin d → M₀))
    (ψ : M₀ ≃ₗ[OE E] (∀ k, Q k)) (k : Fin r) : M →ₗ[OE E] (Fin d → Q k) :=
  LinearMap.pi fun i => (LinearMap.proj k).comp (ψ.toLinearMap.comp ((LinearMap.proj i).comp e.toLinearMap))

variable {𝒢 Γ T₀ : Type} [Group 𝒢] [Group Γ] [CommRing T₀] [Algebra (OE E) T₀] {K' : Subgroup 𝒢}
  (a : (Level.triv (OE E) K').Act T₀)

def funPiAddEquiv {M M₀ : Type} [AddCommGroup M] [Module (OE E) M] [AddCommGroup M₀] [Module (OE E) M₀] {d r : ℕ}
    {Q : Fin r → Type} [∀ k, AddCommGroup (Q k)] [∀ k, Module (OE E) (Q k)] (e : M ≃ₗ[OE E] (Fin d → M₀))
    (ψ : M₀ ≃ₗ[OE E] (∀ k, Q k)) : Fn a M ≃+ (∀ k, Fn a (Fin d → Q k)) where
  toFun f k := IntegralDuality.ReductionTrivialCoefficients.mapValues₂ a (componentLinearMap e ψ k) f
  invFun h := ⟨fun g => e.symm fun i => ψ.symm fun k => (h k).val g i, (IntegralDuality.ReductionTrivialCoefficients.mem_triv _).2 fun k' hk g => by
    simp only [fun k => (IntegralDuality.ReductionTrivialCoefficients.mem_triv (h k).val).1 (h k).2 k' hk g]⟩
  left_inv f := Fn.ext fun g => by
    show e.symm (fun i => ψ.symm fun k => ψ (e (f.val g) i) k) = f.val g
    simp
  right_inv h := funext fun k => Fn.ext fun g => funext fun i => by
    show ψ (e (e.symm fun i => ψ.symm fun k => (h k).val g i) i) k = (h k).val g i
    simp
  map_add' f f' := funext fun k => map_add _ f f'

theorem killFin (fd : FiniteDimensional ℚ_[l] E) (ι : Γ →* 𝒢) {d : ℕ} (W : Γ →* Matrix (Fin d) (Fin d) (OE E))
    (D b : ℕ) (hb : 1 ≤ b) (hF : FinAt E ι W K' D) (f : Fin (D + 1) → T₀) (hf : ∀ k j, AnnihilatesLatticeCohomology a ι W (IntegersModPrimePow E b) j (f k))
    {M M₀ : Type} [AddCommGroup M] [Module (OE E) M] (ρ : Representation (OE E) Γ M) [AddCommGroup M₀]
    [Module (OE E) M₀] [Finite M₀] (hM : ∀ v : M₀, ((l : OE E) ^ b) • v = 0) (e : M ≃ₗ[OE E] (Fin d → M₀))
    (he : ∀ γ v i, e (ρ γ v) i = ∑ i', W γ i i' • e v i') (j : ℕ) (y : AutomorphicCohomology.coefficientCohomology a ρ ι j) : (∏ k, f k) • y = 0 := by
  haveI := IntegralDuality.IntegerRingTorsionBound.isDiscreteValuationRing_coeffIntegers fd
  haveI : Module.Finite (OE E) M₀ := Module.Finite.of_finite
  have hT : Module.IsTorsion (OE E) M₀ := fun {x} =>
    ⟨⟨_, mem_nonZeroDivisors_of_ne_zero (IntegralDuality.TruncatedLocalRing.lb_ne fd b)⟩, hM x⟩
  obtain ⟨ι', _, p, -, ex, ⟨φ⟩⟩ := Module.equiv_directSum_of_isTorsion hT
  let σ := Fintype.equivFin ι'
  let c : Fin (Fintype.card ι') → OE E := fun k => p (σ.symm k) ^ ex (σ.symm k)
  let ψ : M₀ ≃ₗ[OE E] (∀ k, OE E ⧸ Ideal.span {c k}) :=
    φ.trans ((DirectSum.linearEquivFunOnFintype _ _ _).trans (LinearEquiv.piCongrLeft' (OE E) _ σ))
  have hc : ∀ k, (l : OE E) ^ b ∈ Ideal.span {c k} := fun k => by
    have h0 := congrArg (fun v => ψ v k) (hM (ψ.symm (Pi.single k 1)))
    simp only [map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply, Pi.single_eq_same, map_zero,
      Pi.zero_apply] at h0
    rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem] at h0
    exact h0
  refine IntegralDuality.ReductionAnnihilatorProduct.killSum (AutomorphicCohomology.coefficientRepresentation a ρ ι) _ (fun k => Fn a (Fin d → OE E ⧸ Ideal.span {c k}))
    (fun k => AutomorphicCohomology.coefficientRepresentation a (latticeRepBaseChange W (OE E ⧸ Ideal.span {c k})) ι) (funPiAddEquiv a e ψ) (∏ k, f k) (∏ k, f k)
    (fun γ x k => Fn.ext fun g => funext fun i => ?_) (fun x k => IntegralDuality.ReductionTrivialCoefficients.mapValues_smul a _ _ x) j
    (fun k => IntegralDuality.CyclicModuleAnnihilation.killCyc fd a ι W D b hb hF f hf (c k) (hc k) j) y
  show ψ (e (ρ γ (x.val ((ι γ)⁻¹ * g))) i) k = ∑ i', algebraMap (OE E) _ (W γ i i') * ψ (e (x.val ((ι γ)⁻¹ * g)) i') k
  rw [he, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [map_smul, Pi.smul_apply, Algebra.smul_def]
end IntegralDuality.FiniteSumAnnihilation
end
end
section

open ChangeOfWeight CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NormFunctor

set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.CoefficientAnnihilator

theorem act_eq_sum_matrix_smul {l : ℕ} [Fact l.Prime] {E : Cf l} {A B : Type} [CommRing A] [CommRing B] [Algebra (OE E) A] [Algebra A B]
    {Δ : Type} [Monoid Δ] (V : ProfiniteCoefficientModule A Δ) (I : Ideal A) (hF : ∀ i, V.F i = I ^ i • ⊤) {d : ℕ}
    (eV : V.X ≃ₗ[A] (Fin d → B)) (i : ℕ) (hd : 0 < d) (hlI : (l : A) ∈ I) (bb : ℕ) (hib : i ≤ bb)
    [Module (OE E) (V.q i).X] (hX : ∀ (o : OE E) (v : (V.q i).X), o • v = algebraMap (OE E) A o • v) :
    ∃ (M₀ : Type) (_ : AddCommGroup M₀) (_ : Module (OE E) M₀) (_ : Finite M₀) (e' : (V.q i).X ≃ₗ[OE E] (Fin d → M₀)),
      (∀ v : M₀, ((l : OE E) ^ bb) • v = 0) ∧ ∀ (δ : Δ) (Wm : Matrix (Fin d) (Fin d) (OE E)),
        (∀ x, eV (V.act δ x) = (Wm.map ((algebraMap A B).comp (algebraMap (OE E) A))).mulVec (eV x)) →
        ∀ v k, e' ((V.q i).act δ v) k = ∑ k', Wm k k' • e' v k' := by
  let M₀ := B ⧸ (I ^ i • ⊤ : Submodule A B)
  letI iOM : Module (OE E) M₀ := Module.compHom M₀ (algebraMap (OE E) A)
  let eA : (V.q i).X ≃ₗ[A] (Fin d → M₀) := (Submodule.quotEquivOfEq _ _ (hF i)).trans (IntegralDuality.PiQuotientSMulTop.quotPiE eV (I ^ i))
  let e' : (V.q i).X ≃ₗ[OE E] (Fin d → M₀) :=
    { eA.toAddEquiv with map_smul' := fun o v => (congrArg eA (hX o v)).trans (eA.map_smul _ v) }
  haveI : Finite M₀ := by
    haveI : Finite (V.q i).X := (V.q i).fin
    exact Finite.of_surjective (fun v : (V.q i).X => eA v ⟨0, hd⟩) fun z => ⟨eA.symm fun _ => z, by simp⟩
  refine ⟨M₀, inferInstance, iOM, inferInstance, e', fun v => ?_, fun δ Wm hW v k => ?_⟩
  · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    show algebraMap (OE E) A ((l : OE E) ^ bb) • (Submodule.Quotient.mk v : M₀) = 0
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    have hl : algebraMap (OE E) A ((l : OE E) ^ bb) ∈ I ^ i := by
      rw [map_pow, map_natCast, ← Nat.sub_add_cancel hib, pow_add]
      exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hlI i)
    exact Submodule.smul_mem_smul hl trivial
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    show (Submodule.Quotient.mk (eV (V.act δ x) k) : M₀) = ∑ k', Wm k k' • (Submodule.Quotient.mk (eV x k') : M₀)
    rw [hW x]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, RingHom.comp_apply]
    rw [← Submodule.mkQ_apply, map_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Submodule.mkQ_apply]
    show _ = algebraMap (OE E) A (Wm k k') • (Submodule.Quotient.mk (eV x k') : M₀)
    rw [← Submodule.Quotient.mk_smul, Algebra.smul_def (algebraMap (OE E) A (Wm k k')) (eV x k')]

theorem killer {l : ℕ} [Fact l.Prime] {E : Cf l} (fd : FiniteDimensional ℚ_[l] E) {𝒢 Γ T₀ : Type} [Group 𝒢] [Group Γ]
    [CommRing T₀] [Algebra (OE E) T₀] {K' : Subgroup 𝒢} (a : (ArithmeticGroupCohomology.Level.triv (OE E) K').Act T₀) (ι : Γ →* 𝒢) {d : ℕ}
    (W : Γ →* Matrix (Fin d) (Fin d) (OE E)) (D bb : ℕ) (hb : 1 ≤ bb) (hFin : FinAt E ι W K' D)
    (f : Fin (D + 1) → T₀) (hf : ∀ k j, AnnihilatesLatticeCohomology a ι W (IntegersModPrimePow E bb) j (f k)) {A B : Type} [CommRing A] [CommRing B]
    [Algebra (OE E) A] [Algebra A B] {Δ : Type} [Monoid Δ] (V : ProfiniteCoefficientModule A Δ) (I : Ideal A) (hF : ∀ i, V.F i = I ^ i • ⊤)
    (eV : V.X ≃ₗ[A] (Fin d → B)) (i : ℕ) (hlI : (l : A) ∈ I) (hib : i ≤ bb) [Module (OE E) (V.q i).X]
    (hX : ∀ (o : OE E) (v : (V.q i).X), o • v = algebraMap (OE E) A o • v) (ρ : Representation (OE E) Γ (V.q i).X)
    (act : Γ → Δ) (hρ : ∀ γ v, ρ γ v = (V.q i).act (act γ) v)
    (hW : ∀ γ x, eV (V.act (act γ) x) = ((W γ).map ((algebraMap A B).comp (algebraMap (OE E) A))).mulVec (eV x))
    (j : ℕ) (y : AutomorphicCohomology.coefficientCohomology a ρ ι j) : (∏ k, f k) • y = 0 := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    haveI : Subsingleton V.X := eV.toEquiv.subsingleton
    haveI : Subsingleton (V.q i).X := ⟨fun u v => by
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ u
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      rw [Subsingleton.elim u v]⟩
    exact IntegralDuality.FiniteSumAnnihilation.killFin a fd ι W D bb hb hFin f hf ρ (M₀ := PUnit) (fun v => Subsingleton.elim _ _)
      (LinearEquiv.ofSubsingleton _ _) (fun γ v k => k.elim0) j y
  · obtain ⟨M₀, _, _, _, e', hM, hact⟩ := act_eq_sum_matrix_smul V I hF eV i hd hlI bb hib hX
    exact IntegralDuality.FiniteSumAnnihilation.killFin a fd ι W D bb hb hFin f hf ρ hM e'
      (fun γ v k => by rw [hρ]; exact hact (act γ) (W γ) (hW γ) v k) j y
end IntegralDuality.CoefficientAnnihilator
end
end

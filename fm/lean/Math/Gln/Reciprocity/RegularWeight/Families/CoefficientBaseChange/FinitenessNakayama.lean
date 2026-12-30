import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
import Gln.Reciprocity.RegularWeight.Families.Classicality.ChangeOfCoefficients
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Gln.Reciprocity.RegularWeight.Families.CoefficientBaseChange.LimitCohomologyAdditive
import Mathlib.RingTheory.Filtration
section

open ChangeOfWeight Classicality
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace FiniteUpToPowersNakayama
section
variable {A T : Type} [CommRing A] [CommRing T]
def IsFiniteAway (α : A →+* T) (p : ℕ) (N : Type) [AddCommGroup N] [Module T N] : Prop :=
  ∃ (r : ℕ) (y : Fin r → N), ∀ x : N, ∃ (c : ℕ) (a : Fin r → A), (p : T) ^ c • x = ∑ k, α (a k) • y k
theorem isFiniteAway_of_fintype {α : A →+* T} {p : ℕ} {N : Type} [AddCommGroup N] [Module T N] {ι : Type} [Fintype ι] (y : ι → N)
    (h : ∀ x : N, ∃ (c : ℕ) (a : ι → A), (p : T) ^ c • x = ∑ k, α (a k) • y k) : IsFiniteAway α p N := by
  let e := Fintype.equivFin ι
  refine ⟨_, y ∘ e.symm, fun x => ?_⟩
  obtain ⟨c, a, h⟩ := h x
  exact ⟨c, a ∘ e.symm, h.trans (e.symm.sum_comp fun k => α (a k) • y k).symm⟩
theorem isFiniteAway_of_exact [IsNoetherianRing A] {α : A →+* T} {p : ℕ} {N Q N' : Type} [AddCommGroup N] [Module T N] [AddCommGroup Q] [Module T Q]
    [AddCommGroup N'] [Module T N'] (π : N →ₗ[T] Q) (δ : Q →ₗ[T] N') (hex : LinearMap.range π = LinearMap.ker δ)
    (h : IsFiniteAway α p N) (h' : IsFiniteAway α p N') : IsFiniteAway α p Q := by
  obtain ⟨r, y, h⟩ := h
  obtain ⟨r', y', h'⟩ := h'
  let S : Submodule A (Fin r' → A) :=
    { carrier := {a | ∃ q, δ q = ∑ k, α (a k) • y' k}
      add_mem' := by
        rintro a b ⟨q, hq⟩ ⟨q', hq'⟩
        exact ⟨q + q', by simp only [map_add, hq, hq', Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c a ⟨q, hq⟩
        exact ⟨α c • q, by simp only [map_smul, hq, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, map_mul, mul_smul]⟩ }
  obtain ⟨n, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian S)
  have hm : ∀ i, s i ∈ S := fun i => hs ▸ Submodule.subset_span ⟨i, rfl⟩
  choose q hq using hm
  refine isFiniteAway_of_fintype (ι := Fin r ⊕ Fin n) (Sum.elim (fun k => π (y k)) q) fun x => ?_
  obtain ⟨c, a, ha⟩ := h' (δ x)
  have h1 : a ∈ Submodule.span A (Set.range s) := hs ▸ ⟨(p : T) ^ c • x, by rw [map_smul, ha]⟩
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 h1
  have h2 : (p : T) ^ c • x - ∑ i, α (b i) • q i ∈ LinearMap.range π := by
    rw [hex, LinearMap.mem_ker, map_sub, map_smul, ha, map_sum, ← hb, sub_eq_zero]
    simp only [map_smul, hq, Finset.smul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Finset.sum_smul, mul_smul]
    exact Finset.sum_comm
  obtain ⟨w, hw⟩ := h2
  obtain ⟨c', a', ha'⟩ := h w
  refine ⟨c' + c, Sum.elim a' fun i => (p : A) ^ c' * b i, ?_⟩
  have h3 := congrArg π ha'
  rw [map_smul, hw, map_sum, smul_sub, sub_eq_iff_eq_add] at h3
  rw [pow_add, mul_smul, h3, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, map_smul, Finset.smul_sum, map_mul, map_pow, map_natCast, mul_smul]
theorem zeroAt_of_nakayama {α : A →+* T} {p : ℕ} {N : Type} [AddCommGroup N] [Module T N] (h : IsFiniteAway α p N) (z : Ideal T) [hz : z.IsPrime]
    (hp : (p : T) ∉ z) (s : T) (hs : s ∈ z) (hq : ∀ x : N, ∃ b ∉ z, ∃ w, b • x = s • w) : ZeroAt z N := by
  obtain ⟨r, y, h⟩ := h
  let N₀ : Submodule T N := Submodule.span T (Set.range y)
  have : Module.Finite T N₀ := Module.Finite.span_of_finite T (Set.finite_range y)
  have hN : ∀ x : N, ∃ c : ℕ, (p : T) ^ c • x ∈ N₀ := fun x => by
    obtain ⟨c, a, ha⟩ := h x
    exact ⟨c, ha ▸ Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)⟩
  have h1 : ∀ k, ∃ b ∈ z.primeCompl, ∃ w ∈ N₀, b • y k = s • w := fun k => by
    obtain ⟨b, hb, w, hw⟩ := hq (y k)
    obtain ⟨c, hc⟩ := hN w
    exact ⟨(p : T) ^ c * b, mul_mem (pow_mem hp c) hb, _, hc, by rw [mul_smul, hw, smul_comm]⟩
  choose b hb w hw hbw using h1
  have hB : ∏ k, b k ∈ z.primeCompl := prod_mem fun k _ => hb k
  have h2 : LinearMap.range (algebraMap T (Module.End T N₀) (∏ k, b k)) ≤ z • ⊤ := by
    rintro _ ⟨⟨v, hv⟩, rfl⟩
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      have : algebraMap T (Module.End T N₀) (∏ k, b k) ⟨y k, Submodule.subset_span ⟨k, rfl⟩⟩ =
          s • (∏ i ∈ Finset.univ.erase k, b i) • (⟨w k, hw k⟩ : N₀) := Subtype.ext (by
        show (∏ k, b k) • y k = s • (∏ i ∈ Finset.univ.erase k, b i) • w k
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k), mul_smul, hbw, smul_comm])
      rw [this]
      exact Submodule.smul_mem_smul hs Submodule.mem_top
    | zero => exact (map_zero (algebraMap T (Module.End T N₀) (∏ k, b k))).symm ▸ zero_mem _
    | add x x' hx hx' ih ih' =>
      exact (map_add (algebraMap T (Module.End T N₀) (∏ k, b k)) ⟨x, hx⟩ ⟨x', hx'⟩).symm ▸ add_mem ih ih'
    | smul a x hx ih =>
      exact (map_smul (algebraMap T (Module.End T N₀) (∏ k, b k)) a ⟨x, hx⟩).symm ▸ Submodule.smul_mem _ a ih
  obtain ⟨P, hP, -, hc, h0⟩ := LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero T _ z h2
  rw [Polynomial.aeval_algebraMap_apply] at h0
  have h3 : Polynomial.aeval (∏ k, b k) P ∉ z := fun hh => by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_smul] at hh
    refine pow_mem hB P.natDegree ((Ideal.add_mem_iff_right z (Ideal.sum_mem _ fun i hi => ?_)).1 hh)
    have hi' := Finset.mem_range.1 hi
    exact Ideal.mul_mem_right _ _ (Ideal.pow_le_self (by omega) (hc i))
  intro x
  obtain ⟨c, hc⟩ := hN x
  refine ⟨Polynomial.aeval (∏ k, b k) P * (p : T) ^ c, z.primeCompl.mul_mem h3 (z.primeCompl.pow_mem hp c), ?_⟩
  rw [mul_smul]
  exact congrArg Subtype.val (LinearMap.congr_fun h0 ⟨_, hc⟩)
end
theorem ptS {T T₁ A₁ K N : Type} [CommRing T] [CommRing T₁] [CommRing A₁] [Field K] [AddCommGroup N] [Module T₁ N] (ρ : T →+* T₁)
    (β : A₁ →+* T₁) (κ : A₁ →+* K) (ζ : T →+* K) {d : ℕ} (e : Fin d → A₁) (hS : CoefficientChangeSpanning.Spn ρ fun k => β (e k))
    (hu : ∀ u, ∃ a : Fin d → T, β u = ∑ k, β (e k) * ρ (a k) ∧ κ u = ∑ k, κ (e k) * ζ (a k)) (x : N)
    (hx : ∀ b : Fin d → T, (∑ k, β (e k) * ρ (b k)) • x = 0 → ∀ k, ζ (b k) = 0) :
    ∃ ζ₁ : T₁ →+* K, ζ₁.comp ρ = ζ ∧ ζ₁.comp β = κ ∧ ¬ ZeroAt (RingHom.ker ζ₁) N := by
  let ψ : MvPolynomial A₁ T →+* T₁ := MvPolynomial.eval₂Hom ρ β
  let χ : MvPolynomial A₁ T →+* K := MvPolynomial.eval₂Hom ζ κ
  have key : ∀ P, ∃ b : Fin d → T, ψ P = ∑ k, β (e k) * ρ (b k) ∧ χ P = ∑ k, κ (e k) * ζ (b k) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C t =>
      obtain ⟨a, h1, h2⟩ := hu 1
      rw [map_one] at h1 h2
      refine ⟨fun k => a k * t, ?_, ?_⟩
      · simp only [ψ, MvPolynomial.eval₂Hom_C, map_mul, ← mul_assoc, ← Finset.sum_mul, ← h1, one_mul]
      · simp only [χ, MvPolynomial.eval₂Hom_C, map_mul, ← mul_assoc, ← Finset.sum_mul, ← h2, one_mul]
    | add P Q hP hQ =>
      obtain ⟨a, h1, h2⟩ := hP
      obtain ⟨b, h3, h4⟩ := hQ
      exact ⟨a + b, by simp only [map_add, h1, h3, Pi.add_apply, mul_add, Finset.sum_add_distrib],
        by simp only [map_add, h2, h4, Pi.add_apply, mul_add, Finset.sum_add_distrib]⟩
    | mul_X P u hP =>
      obtain ⟨b, h1, h2⟩ := hP
      choose a h3 h4 using fun k => hu (e k * u)
      refine ⟨fun j => ∑ k, a k j * b k, ?_, ?_⟩
      · rw [map_mul, h1, show ψ (MvPolynomial.X u) = β u from MvPolynomial.eval₂Hom_X' _ _ _, Finset.sum_mul]
        simp only [map_sum, map_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_right_comm, ← map_mul, h3, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
      · rw [map_mul, h2, show χ (MvPolynomial.X u) = κ u from MvPolynomial.eval₂Hom_X' _ _ _, Finset.sum_mul]
        simp only [map_sum, map_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_right_comm, ← map_mul, h4, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  have h0 : ∀ P, ψ P • x = 0 → χ P = 0 := fun P hP => by
    obtain ⟨b, h1, h2⟩ := key P
    rw [h2]
    exact Finset.sum_eq_zero fun k _ => by rw [hx b (h1 ▸ hP) k, mul_zero]
  have hsur : Function.Surjective ψ := fun y => by
    obtain ⟨b, rfl⟩ := hS y
    exact ⟨∑ k, MvPolynomial.X (e k) * MvPolynomial.C (b k), by simp [ψ]⟩
  let ζ₁ : T₁ →+* K := ψ.liftOfSurjective hsur ⟨χ, fun P hP => h0 P (by rw [RingHom.mem_ker.1 hP, zero_smul])⟩
  have h1 : ∀ P, ζ₁ (ψ P) = χ P := fun P => RingHom.liftOfSurjective_comp_apply _ _ _ P
  refine ⟨ζ₁, RingHom.ext fun t => ?_, RingHom.ext fun u => ?_, fun hz => ?_⟩
  · simpa [ψ, χ] using h1 (MvPolynomial.C t)
  · simpa [ψ, χ] using h1 (MvPolynomial.X u)
  · obtain ⟨b, hb, hbx⟩ := hz x
    obtain ⟨P, rfl⟩ := hsur b
    exact hb ((h1 P).trans (h0 P hbx))
end FiniteUpToPowersNakayama
end NonPolarizableAndCovers
end
end
section

open ChangeOfWeight Classicality Filter Matrix
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace MatrixPresentationFibre
open LimitCohomologyAdditive FiniteUpToPowersNakayama
section
variable {A B B' Δ : Type} [CommRing A] [CommRing B] [CommRing B'] [Monoid Δ] {r : ℕ}
structure IsAdicMatrixModule (J : Ideal B) (a : Δ → Matrix (Fin r) (Fin r) A) (π : A →+* B) (M : ProfiniteCoefficientModule A Δ) (ε : M.X ≃+ (Fin r → B)) : Prop where
  smul : ∀ x v k, ε (x • v) k = π x * ε v k
  act : ∀ δ v k, ε (M.act δ v) k = ∑ i, π (a δ k i) * ε v i
  fil : ∀ i v, v ∈ M.F i ↔ ∀ k, ε v k ∈ J ^ i
variable {J : Ideal B} {J' : Ideal B'} {a : Δ → Matrix (Fin r) (Fin r) A} {π : A →+* B} {π' : A →+* B'} {M N : ProfiniteCoefficientModule A Δ}
  {ε : M.X ≃+ (Fin r → B)} {ε' : N.X ≃+ (Fin r → B')}
theorem homOf (h : IsAdicMatrixModule J a π M ε) (h' : IsAdicMatrixModule J' a π' N ε') (φ : B →+ B') (hφ : ∀ x y, φ (π x * y) = π' x * φ y)
    (hc : ∀ i, ∃ n, ∀ y ∈ J ^ n, φ y ∈ J' ^ i) : ∃ f : ProfiniteCoefficientModule.Hom M N, ∀ v k, ε' (f.1 v) k = φ (ε v k) := by
  let f : M.X →ₗ[A] N.X :=
    { toFun := fun v => ε'.symm fun k => φ (ε v k)
      map_add' := fun v w => ε'.injective (funext fun k => by simp)
      map_smul' := fun x v => ε'.injective (funext fun k => by simp [h.smul, h'.smul, hφ]) }
  have hf : ∀ v k, ε' (f v) k = φ (ε v k) := fun v k => congrFun (ε'.apply_symm_apply _) k
  refine ⟨⟨f, fun δ v => ε'.injective (funext fun k => ?_), fun i => ?_⟩, hf⟩
  · simp only [hf, h.act, h'.act, map_sum, hφ]
  · obtain ⟨n, hn⟩ := hc i
    exact ⟨n, fun v hv => (h'.fil i _).2 fun k => by rw [hf]; exact hn _ ((h.fil n v).1 hv k)⟩
theorem nilOf (h : IsAdicMatrixModule J a π M ε) (I : Ideal A) (hI : I ≤ J.comap π) : IsTopologicallyNilpotentOn I M := fun i => ⟨i, by
  refine Submodule.smul_le.2 fun x hx v _ => (h.fil i _).2 fun k => ?_
  rw [h.smul]
  refine Ideal.mul_mem_right _ _ ?_
  have := Ideal.mem_map_of_mem π hx
  rw [Ideal.map_pow] at this
  exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 hI) i this⟩
def RestrictScalarsFreeModule (π : A →+* B) (r : ℕ) : Type := Fin r → B
instance : AddCommGroup (RestrictScalarsFreeModule π r) := inferInstanceAs (AddCommGroup (Fin r → B))
instance : Module A (RestrictScalarsFreeModule π r) := Module.compHom (Fin r → B) π
theorem matEx (J : Ideal B) (a : Δ →* Matrix (Fin r) (Fin r) A) (π : A →+* B) (hf : ∀ i, Finite (B ⧸ J ^ i)) :
    ∃ (M : ProfiniteCoefficientModule A Δ) (ε : M.X ≃+ (Fin r → B)), IsAdicMatrixModule J a π M ε := by
  let ac : Δ → RestrictScalarsFreeModule π r →ₗ[A] RestrictScalarsFreeModule π r := fun δ =>
    { toFun := fun v => (a δ).map π *ᵥ (show Fin r → B from v)
      map_add' := fun v w => Matrix.mulVec_add _ _ _
      map_smul' := fun x v => Matrix.mulVec_smul _ (π x) (show Fin r → B from v) }
  let F : ℕ → Submodule A (RestrictScalarsFreeModule π r) := fun i =>
    { carrier := {v | ∀ k, (show Fin r → B from v) k ∈ J ^ i}
      add_mem' := fun ha hb k => add_mem (ha k) (hb k)
      zero_mem' := fun k => zero_mem _
      smul_mem' := fun x v hv k => Ideal.mul_mem_left _ (π x) (hv k) }
  refine ⟨{ X := RestrictScalarsFreeModule π r
            act := { toFun := ac
                     map_one' := LinearMap.ext fun v => ?_
                     map_mul' := fun δ δ' => LinearMap.ext fun v => ?_ }
            F := F
            anti := fun i j hij v hv k => Ideal.pow_le_pow_right hij (hv k)
            stab := fun i δ v hv k => (show ∑ j, π (a δ k j) * (show Fin r → B from v) j ∈ J ^ i from
              Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hv j))
            fin := fun i => ?_ }, AddEquiv.refl _, ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => Iff.rfl⟩⟩
  · show (a 1).map π *ᵥ (show Fin r → B from v) = v
    rw [map_one, Matrix.map_one _ (map_zero π) (map_one π), Matrix.one_mulVec]
  · show (a (δ * δ')).map π *ᵥ (show Fin r → B from v) = (a δ).map π *ᵥ ((a δ').map π *ᵥ (show Fin r → B from v))
    rw [map_mul, Matrix.map_mul, Matrix.mulVec_mulVec]
  · have := hf i
    refine Finite.of_injective (β := Fin r → B ⧸ J ^ i) (fun y => Quotient.liftOn' y (fun v k => Ideal.Quotient.mk _ ((show Fin r → B from v) k))
      fun v w h => funext fun k => Ideal.Quotient.eq.2 ((Submodule.quotientRel_def _).1 h k)) fun y y' h => ?_
    induction y using Submodule.Quotient.induction_on
    induction y' using Submodule.Quotient.induction_on
    exact (Submodule.Quotient.eq _).2 fun k => Ideal.Quotient.eq.1 (congrFun h k)
theorem isAdicMatrixModule_restrict {Δ' : Type} [Monoid Δ'] (h : IsAdicMatrixModule J a π M ε) (θ : Δ' →* Δ) : IsAdicMatrixModule J (fun δ => a (θ δ)) π (resP θ M) ε :=
  ⟨h.smul, fun δ => h.act (θ δ), h.fil⟩
theorem artin [IsNoetherianRing B] (J : Ideal B) (x : B) (hx : ∀ y, x * y = 0 → y = 0) (i : ℕ) : ∃ k, ∀ y, x * y ∈ J ^ k → y ∈ J ^ i := by
  obtain ⟨c, hc⟩ := J.exists_pow_inf_eq_pow_smul (Ideal.span {x} : Submodule B B)
  refine ⟨i + c, fun y hy => ?_⟩
  have h1 : x * y ∈ (J ^ (i + c) • ⊤ ⊓ Ideal.span {x} : Submodule B B) :=
    ⟨by simpa using hy, Ideal.mem_span_singleton.2 (dvd_mul_right _ _)⟩
  rw [hc _ (Nat.le_add_left _ _), Nat.add_sub_cancel] at h1
  have h2 : x * y ∈ Ideal.span {x} * J ^ i := by
    rw [mul_comm (Ideal.span {x})]
    exact Submodule.smul_mono le_rfl inf_le_right h1
  obtain ⟨w, hw, e⟩ := Ideal.mem_span_singleton_mul.1 h2
  have : y - w = 0 := hx _ (by rw [mul_sub, e, sub_self])
  rwa [sub_eq_zero.1 this]
end
section
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
  (𝒳 : PrimeToPFunctor A Γ U R) {P : HeckeMonoidDatum Γ 𝒢 σ} (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)
def Good (p : ℕ) (z : Ideal (∀ n, MvPolynomial σ (R n))) (M : ProfiniteCoefficientModule A P.Δ) : Prop :=
  (∀ j, IsFiniteAway (𝒳.al σ) p (LimitCohomology 𝒳 𝒜 ℬ M j)) ∧ ∃ j, ¬ ZeroAt z (LimitCohomology 𝒳 𝒜 ℬ M j)
theorem step [IsNoetherianRing A] (hO : T.TwOf) (hLes : T.TowerLongExactSequence) (hL : T.TwLaw) {D : ℕ} (hB : 𝒳.HasBoundedCohomology P 𝒜 ℬ D) {M N : ProfiniteCoefficientModule A P.Δ}
    (f : ProfiniteCoefficientModule.Hom M M) (g : ProfiniteCoefficientModule.Hom M N) (x : A) (hf : ∀ v, f.1 v = x • v) (nM : IsTopologicallyNilpotentOn 𝒳.I M) (nN : IsTopologicallyNilpotentOn 𝒳.I N)
    (hs : Function.Surjective g.1) (he : Function.Exact f.1 g.1) (c1 : ∀ i, ∃ k, (M.F k).comap f.1 ≤ M.F i)
    (c2 : ∀ i, ∃ k, N.F k ≤ (M.F i).map g.1) (p : ℕ) (z : Ideal (∀ n, MvPolynomial σ (R n))) [z.IsPrime]
    (hp : (p : ∀ n, MvPolynomial σ (R n)) ∉ z) (hx : 𝒳.al σ x ∈ z) (h : Good 𝒳 𝒜 ℬ p z M) : Good 𝒳 𝒜 ℬ p z N := by
  obtain ⟨h1, h2, -⟩ := hO A Γ 𝒢 σ Y U R 𝒳 P 𝒜 ℬ D hB
  obtain ⟨τ, m1, l1, t1⟩ := ex_tau f
  obtain ⟨τ', m2, l2, t2⟩ := ex_tau g
  have hS := h2 M M N f.1 f.2.1 τ m1 t1 g.1 g.2.1 τ' m2 t2 nM nM (tendsto_atTop_mono l1 tendsto_id) (tendsto_atTop_mono l2 tendsto_id)
    hs he c1 c2
  obtain ⟨δ, -, H⟩ := hLes _ U _ _ _ _ _ hS (h1 M nM).1 (h1 M nM).1 (h1 N nN).1 (h1 M nM).2.2.1 (h1 M nM).2.2.1 (h1 N nN).2.2.1
  refine ⟨fun j => isFiniteAway_of_exact _ (δ j) (H j).2.1 (h.1 j) (h.1 (j + 1)), ?_⟩
  obtain ⟨j, hj⟩ := h.2
  refine ⟨j, fun hz => hj (zeroAt_of_nakayama (h.1 j) z hp _ hx fun v => ?_)⟩
  obtain ⟨b, hb, hb0⟩ := hz ((𝒳.hom P 𝒜 ℬ (M := M) (N := N) g.1 g.2.1 τ' m2 t2).lm U j v)
  rw [← map_smul, ← LinearMap.mem_ker, ← (H j).1] at hb0
  obtain ⟨w, hw⟩ := hb0
  exact ⟨b, hb, w, by rw [← hw, ← limitCohomologyMap_eq 𝒳 𝒜 ℬ f τ m1 t1, limitCohomologyMap_smul 𝒳 𝒜 ℬ hL f x hf]⟩
variable {B B' : Type} [CommRing B] [CommRing B'] {r : ℕ} {a : P.Δ → Matrix (Fin r) (Fin r) A}
theorem stepM [IsNoetherianRing A] [IsNoetherianRing B] (hO : T.TwOf) (hLes : T.TowerLongExactSequence) (hL : T.TwLaw) {D : ℕ} (hB : 𝒳.HasBoundedCohomology P 𝒜 ℬ D)
    {M N : ProfiniteCoefficientModule A P.Δ} {π : A →+* B} {ε ε'} (φ : B →+* B') (hM : IsAdicMatrixModule (𝒳.I.map π) a π M ε) (hN : IsAdicMatrixModule (𝒳.I.map (φ.comp π)) a (φ.comp π) N ε')
    (hφ : Function.Surjective φ) (x : A) (hk : ∀ y, φ y = 0 ↔ π x ∣ y) (hr : ∀ y, π x * y = 0 → y = 0)
    (p : ℕ) (z : Ideal (∀ n, MvPolynomial σ (R n))) [z.IsPrime]
    (hp : (p : ∀ n, MvPolynomial σ (R n)) ∉ z) (hx : 𝒳.al σ x ∈ z) (h : Good 𝒳 𝒜 ℬ p z M) : Good 𝒳 𝒜 ℬ p z N := by
  have hJ : ∀ i, 𝒳.I.map (φ.comp π) ^ i = ((𝒳.I.map π) ^ i).map φ := fun i => by rw [Ideal.map_pow, Ideal.map_map]
  obtain ⟨f, hf⟩ := homOf hM hM (AddMonoidHom.mulLeft (π x)) (fun u y => mul_left_comm _ _ _)
    fun i => ⟨i, fun y hy => Ideal.mul_mem_left _ _ hy⟩
  obtain ⟨g, hg⟩ := homOf hM hN φ.toAddMonoidHom (fun u y => map_mul φ _ _)
    fun i => ⟨i, fun y hy => by rw [hJ]; exact Ideal.mem_map_of_mem φ hy⟩
  have hf' : ∀ v k, ε (f.1 v) k = π x * ε v k := hf
  have hg' : ∀ v k, ε' (g.1 v) k = φ (ε v k) := hg
  refine step 𝒳 𝒜 ℬ hO hLes hL hB f g x (fun v => ε.injective (funext fun k => by rw [hf', hM.smul])) (nilOf hM _ Ideal.le_comap_map)
    (nilOf hN _ Ideal.le_comap_map) (fun w => ?_) (fun v => ⟨fun hv => ?_, ?_⟩) (fun i => ?_) (fun i => ⟨i, fun w hw => ?_⟩) p z hp hx h
  · choose u hu using fun k => hφ (ε' w k)
    exact ⟨ε.symm u, ε'.injective (funext fun k => by rw [hg', ε.apply_symm_apply, hu])⟩
  · choose u hu using fun k => (hk (ε v k)).1 (by rw [← hg', hv, map_zero]; rfl)
    exact ⟨ε.symm u, ε.injective (funext fun k => by rw [hf', ε.apply_symm_apply, hu])⟩
  · rintro ⟨u, rfl⟩
    exact ε'.injective (funext fun k => by rw [hg', hf', map_zero]; exact (hk _).2 (dvd_mul_right _ _))
  · obtain ⟨k, hk⟩ := artin (𝒳.I.map π) (π x) hr i
    exact ⟨k, fun v hv => (hM.fil i v).2 fun j => hk _ (by rw [← hf']; exact (hM.fil k _).1 hv j)⟩
  · choose u hu hu' using fun k => (Ideal.mem_map_iff_of_surjective φ hφ).1 (hJ i ▸ (hN.fil i w).1 hw k)
    exact ⟨ε.symm u, (hM.fil i _).2 fun k => by rw [ε.apply_symm_apply]; exact hu k,
      ε'.injective (funext fun k => by rw [hg', ε.apply_symm_apply, hu'])⟩
theorem fib [IsNoetherianRing A] (hO : T.TwOf) (hLes : T.TowerLongExactSequence) (hL : T.TwLaw) {D : ℕ} (hB : 𝒳.HasBoundedCohomology P 𝒜 ℬ D)
    (a : P.Δ →* Matrix (Fin r) (Fin r) A) (hfin : ∀ i, Finite (A ⧸ 𝒳.I ^ i))
    (p : ℕ) (z : Ideal (∀ n, MvPolynomial σ (R n))) [z.IsPrime] (hp : (p : ∀ n, MvPolynomial σ (R n)) ∉ z)
    {M : ProfiniteCoefficientModule A P.Δ} {ε} (hM : IsAdicMatrixModule 𝒳.I a (RingHom.id A) M ε) (h : Good 𝒳 𝒜 ℬ p z M) (ls : List A)
    (hreg : ∀ l₁ x l₂, ls = l₁ ++ x :: l₂ → ∀ y, x * y ∈ Ideal.ofList l₁ → y ∈ Ideal.ofList l₁) (hz : ∀ x ∈ ls, 𝒳.al σ x ∈ z) :
    ∀ (B : Type) [CommRing B] (π : A →+* B) (N : ProfiniteCoefficientModule A P.Δ) ε', Function.Surjective π → RingHom.ker π = Ideal.ofList ls →
      IsAdicMatrixModule (𝒳.I.map π) a π N ε' → Good 𝒳 𝒜 ℬ p z N := by
  induction ls using List.reverseRecOn with
  | nil =>
    intro B _ π N ε' hs hk hN
    have hN' : IsAdicMatrixModule (𝒳.I.map (π.comp (RingHom.id A))) a (π.comp (RingHom.id A)) N ε' := hN
    have hM' : IsAdicMatrixModule (𝒳.I.map (RingHom.id A)) a (RingHom.id A) M ε := by rwa [Ideal.map_id]
    have hi : ∀ y, π y = 0 → y = 0 := fun y hy => by simpa using hk.le hy
    obtain ⟨f, hf⟩ := homOf hM' hN' π.toAddMonoidHom (fun u y => map_mul π _ _)
      fun i => ⟨i, fun y hy => by rw [Ideal.map_id] at hy; rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hy⟩
    let e := RingEquiv.ofBijective π ⟨(injective_iff_map_eq_zero π).2 hi, hs⟩
    obtain ⟨g, hg⟩ := homOf hN' hM' e.symm.toRingHom.toAddMonoidHom
      (fun u y => (map_mul e.symm _ _).trans (congrArg (· * e.symm y) (e.symm_apply_apply u)))
      fun i => ⟨i, fun y hy => by
        rw [← Ideal.map_pow] at hy
        obtain ⟨u, hu, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hs).1 hy
        rw [Ideal.map_id]
        exact (e.symm_apply_apply u).symm ▸ hu⟩
    have e1 : ∀ j x, hmL 𝒳 𝒜 ℬ g j (hmL 𝒳 𝒜 ℬ f j x) = x := fun j x => by
      rw [← limitCohomologyMap_comp 𝒳 𝒜 ℬ f g (profiniteModuleHomComp f g) (fun _ => rfl)]
      exact limitCohomologyMap_id 𝒳 𝒜 ℬ hL _ (fun v => ε.injective (funext fun k => ((hg _ k).trans (congrArg e.symm (hf v k))).trans
        (e.symm_apply_apply _))) j x
    have e2 : ∀ j x, hmL 𝒳 𝒜 ℬ f j (hmL 𝒳 𝒜 ℬ g j x) = x := fun j x => by
      rw [← limitCohomologyMap_comp 𝒳 𝒜 ℬ g f (profiniteModuleHomComp g f) (fun _ => rfl)]
      exact limitCohomologyMap_id 𝒳 𝒜 ℬ hL _ (fun v => ε'.injective (funext fun k => ((hf _ k).trans (congrArg e (hg v k))).trans
        (e.apply_symm_apply _))) j x
    refine ⟨fun j => ?_, ?_⟩
    · obtain ⟨r, y, hy⟩ := h.1 j
      refine ⟨r, fun k => hmL 𝒳 𝒜 ℬ f j (y k), fun x => ?_⟩
      obtain ⟨c, b, hb⟩ := hy (hmL 𝒳 𝒜 ℬ g j x)
      refine ⟨c, b, ?_⟩
      have := congrArg (hmL 𝒳 𝒜 ℬ f j) hb
      simpa only [map_smul, map_sum, e2] using this
    · obtain ⟨j, hj⟩ := h.2
      refine ⟨j, fun hz => hj fun x => ?_⟩
      obtain ⟨b, hb, h0⟩ := hz (hmL 𝒳 𝒜 ℬ f j x)
      exact ⟨b, hb, by rw [← e1 j x, ← map_smul, h0, map_zero]⟩
  | append_singleton l x ih =>
    intro B _ π N ε' hs hk hN
    have ih' := ih (fun l₁ y l₂ e => hreg l₁ y (l₂ ++ [x]) (by rw [e]; simp)) fun y hy => hz y (List.mem_append_left _ hy)
    let π₀ := Ideal.Quotient.mk (Ideal.ofList l)
    have hle : Ideal.ofList l ≤ RingHom.ker π := by rw [hk, Ideal.ofList_append]; exact le_sup_left
    let φ : A ⧸ Ideal.ofList l →+* B := Ideal.Quotient.lift _ π fun y hy => hle hy
    obtain ⟨M₀, ε₀, h₀⟩ := matEx (𝒳.I.map π₀) a π₀ fun i => by
      have := hfin i
      refine Finite.of_surjective (Ideal.quotientMap (I := 𝒳.I ^ i) (𝒳.I.map π₀ ^ i) π₀ (by rw [← Ideal.map_pow]; exact Ideal.le_comap_map)) ?_
      exact Ideal.quotientMap_surjective Ideal.Quotient.mk_surjective
    refine stepM 𝒳 𝒜 ℬ hO hLes hL hB φ h₀ (N := N) (ε' := ε') hN (fun y => ?_) x (fun y => ?_) (fun y => ?_) p z hp
      (hz x (by simp)) (ih' _ π₀ M₀ ε₀ Ideal.Quotient.mk_surjective Ideal.mk_ker h₀)
    · obtain ⟨u, rfl⟩ := hs y
      exact ⟨π₀ u, rfl⟩
    · obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective y
      show u ∈ RingHom.ker π ↔ _
      rw [hk, Ideal.ofList_append, Ideal.ofList_singleton, ← Ideal.mem_span_singleton, ← Set.image_singleton, ← Ideal.map_span,
        ← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_comm]
    · obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective y
      intro hy
      rw [← map_mul] at hy
      exact Ideal.Quotient.eq_zero_iff_mem.2 (hreg l x [] rfl u (Ideal.Quotient.eq_zero_iff_mem.1 hy))
end
end MatrixPresentationFibre
end NonPolarizableAndCovers
end
end

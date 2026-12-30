import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.GroupCohomology.PolynomialResolution
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.FunctionComparison
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Satake.RamificationBound
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.TensorDecomposition
import Gln.Reciprocity.RegularWeight.RepresentationTheory.HighestWeight.AdjointCompatibility
section
open CategoryTheory
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CoefficientShortComplex
open FunctionModuleMaps
variable {S T 𝒢 Γ N N' N'' : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] [Group Γ] [AddCommGroup N] [Module S N]
  [AddCommGroup N'] [Module S N'] [AddCommGroup N''] [Module S N''] {K : Subgroup 𝒢}
theorem comp_zero (a : (Level.triv S K).Act T) (ι : Γ →* 𝒢) (ρ : Representation S Γ N) (ρ' : Representation S Γ N')
    (ρ'' : Representation S Γ N'') (f : N →ₗ[S] N') (g : N' →ₗ[S] N'') (hf : ∀ γ x, f (ρ γ x) = ρ' γ (f x))
    (hg : ∀ γ x, g (ρ' γ x) = ρ'' γ (g x)) (w : ∀ x, g (f x) = 0) :
    fnHom a ι ρ ρ' f hf ≫ fnHom a ι ρ' ρ'' g hg = 0 := by
  ext F
  exact ArithmeticGroupCohomology.Fn.ext (a := a) fun x => w _
def sc (a : (Level.triv S K).Act T) (ι : Γ →* 𝒢) (ρ : Representation S Γ N) (ρ' : Representation S Γ N')
    (ρ'' : Representation S Γ N'') (f : N →ₗ[S] N') (g : N' →ₗ[S] N'') (hf : ∀ γ x, f (ρ γ x) = ρ' γ (f x))
    (hg : ∀ γ x, g (ρ' γ x) = ρ'' γ (g x)) (w : ∀ x, g (f x) = 0) : ShortComplex (Rep T Γ) :=
  ShortComplex.mk _ _ (comp_zero a ι ρ ρ' ρ'' f g hf hg w)
theorem sc_exact (a : (Level.triv S K).Act T) (ι : Γ →* 𝒢) (ρ : Representation S Γ N) (ρ' : Representation S Γ N')
    (ρ'' : Representation S Γ N'') (f : N →ₗ[S] N') (g : N' →ₗ[S] N'') (hf : ∀ γ x, f (ρ γ x) = ρ' γ (f x))
    (hg : ∀ γ x, g (ρ' γ x) = ρ'' γ (g x)) (w : ∀ x, g (f x) = 0) (hi : Function.Injective f)
    (hex : ∀ y, g y = 0 ↔ ∃ x, f x = y) (hs : Function.Surjective g) : (sc a ι ρ ρ' ρ'' f g hf hg w).ShortExact := by
  obtain ⟨h1, h2⟩ := PolynomialPoincareLemma.fnEx_holds S T 𝒢 N N' N'' K a f g hi hex hs
  refine FunctionModuleExactness.shortExact_of _ (fun F F' h => ArithmeticGroupCohomology.Fn.ext (a := a) fun x => hi ?_) (fun F hF => ?_) (fun F => ?_)
  · exact congrArg (fun E : ArithmeticGroupCohomology.Fn a N' => E.val x) h
  · obtain ⟨E, hE⟩ := h1 F (fun x => congrArg (fun E : ArithmeticGroupCohomology.Fn a N'' => E.val x) hF)
    exact ⟨E, ArithmeticGroupCohomology.Fn.ext (a := a) hE⟩
  · obtain ⟨E, hE⟩ := h2 F
    exact ⟨E, ArithmeticGroupCohomology.Fn.ext (a := a) hE⟩
end CoefficientShortComplex
end AutomorphicCohomology
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace QuotientCoefficientAnnihilation
open FunctionModuleMaps CoefficientShortComplex
variable {Λ : Type} [CommRing Λ] [IsDomain Λ]
abbrev QuotientByPower (p : Λ) (m : ℕ) : Type := Λ ⧸ Ideal.span {p ^ m}
def inc (p : Λ) (m d : ℕ) : QuotientByPower p m →ₗ[Λ] QuotientByPower p (m + d) :=
  Submodule.mapQ _ _ (LinearMap.mulLeft Λ (p ^ d)) (fun x hx => by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    exact Submodule.mem_comap.2 (Ideal.mem_span_singleton'.2 ⟨y, by simp only [LinearMap.mulLeft_apply]; ring⟩))
def prj (p : Λ) (m d : ℕ) : QuotientByPower p (m + d) →ₗ[Λ] QuotientByPower p d :=
  Submodule.mapQ _ _ LinearMap.id (fun x hx => by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    exact Submodule.mem_comap.2 (Ideal.mem_span_singleton'.2 ⟨y * p ^ m, by simp only [LinearMap.id_apply]; ring⟩))
theorem inc_mk (p : Λ) (m d : ℕ) (z : Λ) :
    inc p m d (Submodule.Quotient.mk z) = Submodule.Quotient.mk (p ^ d * z) := rfl
theorem prj_mk (p : Λ) (m d : ℕ) (z : Λ) : prj p m d (Submodule.Quotient.mk z) = Submodule.Quotient.mk z := rfl
theorem inc_inj (p : Λ) (hp : p ≠ 0) (m d : ℕ) : Function.Injective (inc p m d) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    rw [inc_mk, Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hx
    rw [Submodule.Quotient.mk_eq_zero]
    refine Ideal.mem_span_singleton'.2 ⟨c, mul_left_cancel₀ (pow_ne_zero d hp) ?_⟩
    rw [← hc]; ring
theorem prj_inc (p : Λ) (m d : ℕ) (x : QuotientByPower p m) : prj p m d (inc p m d x) = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H c =>
    rw [inc_mk, prj_mk, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mem_span_singleton'.2 ⟨c, mul_comm _ _⟩
theorem prj_ex (p : Λ) (m d : ℕ) (y : QuotientByPower p (m + d)) : prj p m d y = 0 ↔ ∃ x, inc p m d x = y := by
  refine ⟨fun h => ?_, fun ⟨x, hx⟩ => hx ▸ prj_inc p m d x⟩
  induction y using Submodule.Quotient.induction_on with
  | H z =>
    rw [prj_mk, Submodule.Quotient.mk_eq_zero] at h
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 h
    exact ⟨Submodule.Quotient.mk c, by rw [inc_mk, mul_comm]⟩
theorem prj_surj (p : Λ) (m d : ℕ) : Function.Surjective (prj p m d) := by
  intro y
  induction y using Submodule.Quotient.induction_on with
  | H z => exact ⟨Submodule.Quotient.mk z, rfl⟩
section ind
variable {T 𝒢 Γ : Type} [CommRing T] [Algebra Λ T] [Group 𝒢] [Group Γ] {K : Subgroup 𝒢}
theorem killAll (a : (Level.triv Λ K).Act T) (ι : Γ →* 𝒢) (p : Λ) (hp : p ≠ 0) (k q : ℕ) (t : T)
    (h : ∀ j ≤ q, ∀ x : coefficientCohomology a (1 : Representation Λ Γ (QuotientByPower p k)) ι j, t • x = 0) :
    ∀ j ≤ q, ∀ m ≤ k, ∀ x : coefficientCohomology a (1 : Representation Λ Γ (QuotientByPower p m)) ι j, t ^ (j + 1) • x = 0 := by
  intro j
  induction j with
  | zero =>
    intro _ m hm x
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact (DimensionShifting.dimShift_holds T Γ _ (sc_exact a ι 1 1 1 (inc p m d) (prj p m d) (fun _ _ => rfl) (fun _ _ => rfl)
      (prj_inc p m d) (inc_inj p hp m d) (prj_ex p m d) (prj_surj p m d)) t).1 1
      (fun y => by rw [pow_one]; exact h 0 (Nat.zero_le _) y) x
  | succ j ih =>
    intro hj m hm x
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact (DimensionShifting.dimShift_holds T Γ _ (sc_exact a ι 1 1 1 (inc p m d) (prj p m d) (fun _ _ => rfl) (fun _ _ => rfl)
      (prj_inc p m d) (inc_inj p hp m d) (prj_ex p m d) (prj_surj p m d)) t).2 j 1 (j + 1)
      (fun y => by rw [pow_one]; exact h (j + 1) hj y) (fun y => ih (by omega) d (by omega) y) x
end ind
end QuotientCoefficientAnnihilation
end AutomorphicCohomology
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ScalarReductionEquivariance
open FunctionModuleMaps CoefficientShortComplex QuotientCoefficientAnnihilation
variable {Λ δ : Type} [CommRing Λ] [IsDomain Λ] [Fintype δ] [DecidableEq δ]
def scalarMulPi (c : Λ) : (δ → Λ) →ₗ[Λ] (δ → Λ) := c • LinearMap.id
def red (p : Λ) (e : ℕ) : (δ → Λ) →ₗ[Λ] (δ → QuotientByPower p e) := LinearMap.pi fun i => (Submodule.mkQ _).comp (LinearMap.proj i)
theorem red_apply (p : Λ) (e : ℕ) (v : δ → Λ) (i : δ) : red p e v i = Submodule.Quotient.mk (v i) := rfl
theorem mulc_apply_eq_mul (c : Λ) (v : δ → Λ) (i : δ) : scalarMulPi c v i = c * v i := rfl
theorem mulc_injective (c : Λ) (hc : c ≠ 0) : Function.Injective (scalarMulPi (δ := δ) c) := fun v w h =>
  funext fun i => mul_left_cancel₀ hc (by have := congrFun h i; rwa [mulc_apply_eq_mul, mulc_apply_eq_mul] at this)
theorem red_mulc_pow_eq_zero (p : Λ) (e : ℕ) (v : δ → Λ) : red p e (scalarMulPi (p ^ e) v) = 0 := by
  funext i
  rw [red_apply, mulc_apply_eq_mul, Pi.zero_apply, Submodule.Quotient.mk_eq_zero]
  exact Ideal.mem_span_singleton'.2 ⟨v i, mul_comm _ _⟩
theorem red_ex (p : Λ) (e : ℕ) (y : δ → Λ) : red p e y = 0 ↔ ∃ x, scalarMulPi (p ^ e) x = y := by
  refine ⟨fun h => ?_, fun ⟨x, hx⟩ => hx ▸ red_mulc_pow_eq_zero p e x⟩
  have hi : ∀ i, ∃ c, c * p ^ e = y i := fun i => by
    have := congrFun h i
    rw [red_apply, Pi.zero_apply, Submodule.Quotient.mk_eq_zero] at this
    exact Ideal.mem_span_singleton'.1 this
  choose c hc using hi
  exact ⟨c, funext fun i => by rw [mulc_apply_eq_mul, mul_comm, hc]⟩
theorem red_surj (p : Λ) (e : ℕ) : Function.Surjective (red (δ := δ) p e) := fun y =>
  ⟨fun i => Quotient.out (y i), funext fun i => by rw [red_apply]; exact Quotient.out_eq (y i)⟩
variable {Γ : Type} [Group Γ]
theorem matRep_apply (W : Γ →* Matrix δ δ Λ) (γ : Γ) (v : δ → Λ) : matRep W γ v = Matrix.mulVec (W γ) v := rfl
theorem mulc_matRep_comm (W : Γ →* Matrix δ δ Λ) (c : Λ) (γ : Γ) (v : δ → Λ) :
    scalarMulPi c (matRep W γ v) = matRep W γ (scalarMulPi c v) := by
  show c • matRep W γ v = matRep W γ (c • v)
  rw [map_smul]
theorem red_eqv (W : Γ →* Matrix δ δ Λ) (p : Λ) (e : ℕ) (hW : ∀ γ i j, (W γ - 1) i j ∈ Ideal.span {p ^ e}) (γ : Γ)
    (v : δ → Λ) : red p e (matRep W γ v) = (1 : Representation Λ Γ (δ → QuotientByPower p e)) γ (red p e v) := by
  funext i
  show Submodule.Quotient.mk ((Matrix.mulVec (W γ) v) i) = Submodule.Quotient.mk (v i)
  rw [Submodule.Quotient.eq]
  have : Matrix.mulVec (W γ) v i - v i = Matrix.mulVec (W γ - 1) v i := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]; rfl
  rw [this]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (hW γ i j)
end ScalarReductionEquivariance
end AutomorphicCohomology
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ProductAnnihilationDevissage
open FunctionModuleMaps CoefficientShortComplex QuotientCoefficientAnnihilation ScalarReductionEquivariance
variable {Λ T 𝒢 Γ δ : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [Group 𝒢] [Group Γ] [Fintype δ] [DecidableEq δ]
  {K : Subgroup 𝒢}
theorem prodKill (hC : CohIso) (a : (Level.triv Λ K).Act T) (ι : Γ →* 𝒢) (N : Type) [AddCommGroup N] [Module Λ N]
    (j : ℕ) (s : T) (h : ∀ x : coefficientCohomology a (1 : Representation Λ Γ N) ι j, s • x = 0) :
    ∀ x : coefficientCohomology a (1 : Representation Λ Γ (δ → N)) ι j, s • x = 0 := by
  obtain ⟨E⟩ := hC.2.2 T Γ δ (coefficientModule a (1 : Representation Λ Γ (δ → N)) ι) (fun _ => coefficientModule a (1 : Representation Λ Γ N) ι)
    (fun i => fnHom a ι 1 1 (LinearMap.proj i) (fun _ _ => rfl))
    ⟨fun F F' hFF => ArithmeticGroupCohomology.Fn.ext (a := a) fun x => funext fun i =>
      congrArg (fun E : ArithmeticGroupCohomology.Fn a N => E.val x) (congrFun hFF i),
     fun G => ⟨⟨fun x i => (show ArithmeticGroupCohomology.Fn a N from G i).val x, fun k g => funext fun i => (show ArithmeticGroupCohomology.Fn a N from G i).2 k g⟩,
      funext fun i => ArithmeticGroupCohomology.Fn.ext (a := a) fun x => rfl⟩⟩ j
  intro x
  apply E.injective
  rw [map_smul, map_zero]
  funext i
  exact h _
variable [IsDomain Λ]
theorem fnHom_mulc_eq_smul (a : (Level.triv Λ K).Act T) (ι : Γ →* 𝒢) (W : Γ →* Matrix δ δ Λ) (c : Λ) (F : ArithmeticGroupCohomology.Fn a (δ → Λ)) :
    (fnHom a ι (matRep W) (matRep W) (scalarMulPi c) (mulc_matRep_comm W c)).hom F = algebraMap Λ T c • F := by
  rw [algebraMap_smul]
  exact ArithmeticGroupCohomology.Fn.ext (a := a) fun x => rfl
theorem key (a : (Level.triv Λ K).Act T) (ι : Γ →* 𝒢) (p : Λ) (hp : p ≠ 0) (W : Γ →* Matrix δ δ Λ) (e : ℕ)
    (hW : ∀ γ i j, (W γ - 1) i j ∈ Ideal.span {p ^ e}) (j : ℕ) (s : T)
    (hs : ∀ x : coefficientCohomology a (1 : Representation Λ Γ (δ → QuotientByPower p e)) ι j, s • x = 0) :
    ∀ x : coefficientCohomology a (matRep W) ι j, ∃ x', s • x = algebraMap Λ T (p ^ e) • x' := by
  intro x
  have hX := sc_exact a ι (matRep W) (matRep W) 1 (scalarMulPi (p ^ e)) (red p e) (mulc_matRep_comm W _) (red_eqv W p e hW)
    (red_mulc_pow_eq_zero p e) (mulc_injective _ (pow_ne_zero e hp)) (red_ex p e) (red_surj p e)
  have hS := groupCohomology.mapShortComplex₂_exact hX j
  rw [ShortComplex.moduleCat_exact_iff] at hS
  have hS' : ∀ x₂ : coefficientCohomology a (matRep W) ι j,
      (groupCohomology.map (MonoidHom.id Γ) (fnHom a ι (matRep W) 1 (red p e) (red_eqv W p e hW)) j).hom x₂ = 0 →
      ∃ x₁ : coefficientCohomology a (matRep W) ι j,
        (groupCohomology.map (MonoidHom.id Γ) (fnHom a ι (matRep W) (matRep W) (scalarMulPi (p ^ e)) (mulc_matRep_comm W _)) j).hom x₁
          = x₂ := hS
  obtain ⟨x', hx'⟩ := hS' (s • x) (by rw [map_smul]; exact hs _)
  refine ⟨x', ?_⟩
  rw [← hx']
  exact mapSmul _ _ _ (fun v => fnHom_mulc_eq_smul a ι W (p ^ e) v) j x'
end ProductAnnihilationDevissage
theorem devis_holds : SphericalLevelStatements.Devis := by
  intro hC Λ T Γ 𝒢 δ _ _ _ _ _ _ _ _ K a ι p W e k q t hp hek hW ht j hj x
  have hK := QuotientCoefficientAnnihilation.killAll a ι p hp k q t ht j hj e hek
  have hP := ProductAnnihilationDevissage.prodKill (δ := δ) hC a ι (QuotientCoefficientAnnihilation.QuotientByPower p e) j _ hK
  obtain ⟨x', hx'⟩ := ProductAnnihilationDevissage.key a ι p hp W e hW j _ hP x
  refine ⟨t ^ (q - j) • x', ?_⟩
  rw [smul_comm (algebraMap Λ T (p ^ e)) (t ^ (q - j)) x', ← hx', ← mul_smul, ← pow_add,
    show q - j + (j + 1) = q + 1 by omega]
end AutomorphicCohomology
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace HeckeGeneratorCommutation
open ArithmeticGroupCohomology QuotientByGenerators QuotientSectionReflection
variable {𝒢 : Type} [Group 𝒢]
theorem hecke_mul {R : Type} [CommRing R] {L : Level R 𝒢} {t x : MonoidAlgebra R 𝒢} (ht : t ∈ L.hecke)
    (hx : x ∈ L.ideal) : x * t ∈ L.ideal := ht x hx
theorem ideal_le_hecke {R : Type} [CommRing R] {L : Level R 𝒢} {t : MonoidAlgebra R 𝒢} (ht : t ∈ L.ideal) :
    t ∈ L.hecke := fun x _ => L.ideal.mul_mem_left x ht
theorem hecke_of {R : Type} [CommRing R] {K : Subgroup 𝒢} {t : MonoidAlgebra R 𝒢}
    (h : ∀ k ∈ K, gen R k * t ∈ (Level.triv R K).ideal) : t ∈ (Level.triv R K).hecke := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    exact h k.1 k.2
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul b x _ hx => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hx
theorem map_gen (R : Type) [CommRing R] (k : 𝒢) :
    MonoidAlgebra.mapRingHom 𝒢 (Int.castRingHom R) (gen ℤ k) = gen R k := by
  simp [gen, map_sub, MonoidAlgebra.mapRingHom, MonoidAlgebra.map_single]
theorem comm_of {R : Type} [CommRing R] {L : Level R 𝒢} {A B Z W : MonoidAlgebra R 𝒢}
    (hAB : A * B - B * A ∈ L.ideal) (hZ : A - Z ∈ L.ideal) (hW : B - W ∈ L.ideal) (hZh : Z ∈ L.hecke)
    (hWh : W ∈ L.hecke) : Z * W - W * Z ∈ L.ideal := by
  have e : Z * W - W * Z = -((A - Z) * W) - A * (B - W) + (B - W) * Z + B * (A - Z) + (A * B - B * A) := by
    noncomm_ring
  rw [e]
  refine add_mem (add_mem (add_mem (sub_mem (neg_mem (hecke_mul hWh hZ)) (L.ideal.mul_mem_left _ hW))
    (hecke_mul hZh hW)) (L.ideal.mul_mem_left _ hZ)) hAB
end HeckeGeneratorCommutation
open ArithmeticGroupCohomology QuotientByGenerators QuotientSectionReflection HeckeGeneratorCommutation in
theorem actDesc_holds : LocalEigenvalueStatements.ActDesc := by
  intro Λ Λ' 𝒢 T X _ _ _ _ _ _ K a s z hz
  have hk' : ∀ x, MonoidAlgebra.mapRingHom 𝒢 (Int.castRingHom Λ') (z x) ∈ (Level.triv Λ' K).hecke := by
    intro x
    rw [← sub_sub_cancel (a.op (s x)) (MonoidAlgebra.mapRingHom 𝒢 (Int.castRingHom Λ') (z x))]
    exact Subalgebra.sub_mem _ (a.mem _) (ideal_le_hecke (hz x))
  have hk : ∀ x, MonoidAlgebra.mapRingHom 𝒢 (Int.castRingHom Λ) (z x) ∈ (Level.triv Λ K).hecke := by
    intro x
    refine hecke_of fun k hkK => ?_
    have := refl Λ Λ' (K := K) (w := gen ℤ k * z x) (by rw [map_mul, map_gen]; exact hk' x _ (gen_mem hkK))
    rwa [map_mul, map_gen] at this
  have hc : ∀ x y, MonoidAlgebra.mapRingHom 𝒢 (Int.castRingHom Λ) (z x) * MonoidAlgebra.mapRingHom 𝒢 (Int.castRingHom Λ) (z y)
      - MonoidAlgebra.mapRingHom 𝒢 (Int.castRingHom Λ) (z y) * MonoidAlgebra.mapRingHom 𝒢 (Int.castRingHom Λ) (z x)
      ∈ (Level.triv Λ K).ideal := by
    intro x y
    have hAB : a.op (s x) * a.op (s y) - a.op (s y) * a.op (s x) ∈ (Level.triv Λ' K).ideal := by
      have := sub_mem (a.mul (s y) (s x)) (a.mul (s x) (s y))
      rw [mul_comm (s y) (s x)] at this
      convert this using 1
      abel
    have := refl Λ Λ' (K := K) (w := z x * z y - z y * z x) (by
      rw [map_sub, map_mul, map_mul]
      exact comm_of hAB (hz x) (hz y) (hk' x) (hk' y))
    rwa [map_sub, map_mul, map_mul] at this
  obtain ⟨b, -, hb⟩ := (ArithmeticGroupCohomology.actMk Λ 𝒢 X (Level.triv Λ K)).1 _ hk hc
  exact ⟨b, fun x => by rw [hb x, sub_self]; exact zero_mem _⟩
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL dbl IsLev)
open WeightedShifting (cong)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace HeckeEvaluationDescent
open MvPolynomial
theorem ev_zero {Λ X : Type} [CommRing Λ] {p : ℕ} [Fact p.Prime] [Algebra Λ (Ql p)] (ι : Ql p ≃+* ℂ) (θ : X → Ql p)
    (t : MvPolynomial X Λ) (h : eval₂ (ι.toRingHom.comp (algebraMap Λ (Ql p))) (fun x => ι (θ x)) t = 0) :
    aeval θ t = 0 := by
  apply ι.injective
  rw [map_zero, ← h, aeval_def]
  exact eval₂_comp_left ι.toRingHom (algebraMap Λ (Ql p)) θ t
theorem alg_o (hO : SphericalLevelStatements.AlgO) {p : ℕ} [Fact p.Prime] {T H X : Type} [CommRing T] [Algebra (Ol p) T] [AddCommGroup H]
    [Module T H] (s : X → T) (θ : X → Ql p) (c : Ol p) (Q : MvPolynomial X (Ol p))
    (fin : Module.Finite (Ol p) (RestrictScalars (Ol p) T H))
    (kill : ∀ Q' : MvPolynomial X (Ol p), (∀ x : H, aeval s Q' • x = 0) → aeval θ Q' = 0)
    (dv : ∀ x : H, ∃ x' : H, aeval s Q • x = algebraMap (Ol p) T c • x') : ∃ o : Ol p, aeval θ Q = (c : Ql p) * (o : Ql p) := by
  let _ : Module (MvPolynomial X (Ol p)) H := Module.compHom H (aeval s).toRingHom
  let f : RestrictScalars (Ol p) T H →ₗ[Ol p] RestrictScalars (Ol p) (MvPolynomial X (Ol p)) H :=
    { toFun := fun h => h
      map_add' := fun _ _ => rfl
      map_smul' := fun r h => by
        show @HSMul.hSMul T H H instHSMul (algebraMap (Ol p) T r) h =
          @HSMul.hSMul T H H instHSMul (aeval s (algebraMap (Ol p) (MvPolynomial X (Ol p)) r)) h
        rw [AlgHom.commutes] }
  have fin' : Module.Finite (Ol p) (RestrictScalars (Ol p) (MvPolynomial X (Ol p)) H) :=
    Module.Finite.of_surjective f fun h => ⟨h, rfl⟩
  exact hO p (MvPolynomial X (Ol p)) H (aeval θ) c Q fin' (fun Q' h => kill Q' h) fun x => by
    obtain ⟨x', hx'⟩ := dv x
    refine ⟨x', ?_⟩
    show aeval s Q • x = (aeval s (algebraMap (Ol p) (MvPolynomial X (Ol p)) c)) • x'
    rw [AlgHom.commutes]
    exact hx'
theorem map_comm {G H Λ : Type} [Group G] [Group H] [CommRing Λ] (g : G →* H) (v : MonoidAlgebra ℤ G) :
    MonoidAlgebra.mapDomain g (MonoidAlgebra.mapRingHom G (Int.castRingHom Λ) v) =
      MonoidAlgebra.mapRingHom H (Int.castRingHom Λ) (MonoidAlgebra.mapDomain g v) := by
  have : (MonoidAlgebra.mapDomainRingHom Λ g).comp (MonoidAlgebra.mapRingHom G (Int.castRingHom Λ)) =
      (MonoidAlgebra.mapRingHom H (Int.castRingHom Λ)).comp (MonoidAlgebra.mapDomainRingHom ℤ g) := by
    apply MonoidAlgebra.ringHom_ext <;> intros <;> simp
  exact congrArg (fun f => f v) this
theorem desc (hA : LocalEigenvalueStatements.ActDesc) {F : Fld} [NumberField F] {n : ℕ} (Λ Λ' T X : Type) [CommRing Λ] [CommRing Λ']
    [CharZero Λ'] [CommRing T] [Algebra Λ' T] (K : Subgroup (GLa F n)) (a : (Level.triv Λ' K).Act T) (s : X → T)
    (pl : X → Pl F) (z : ∀ x, MonoidAlgebra ℤ (GL (Fin n) (Fv F (pl x))))
    (h : ∀ x, a.op (s x) - MonoidAlgebra.mapDomain (localToAdelicGL (pl x))
      (MonoidAlgebra.mapRingHom _ (Int.castRingHom Λ') (z x)) ∈ (Level.triv Λ' K).ideal) :
    ∃ b : (Level.triv Λ K).Act (MvPolynomial X Λ), ∀ x, b.op (MvPolynomial.X x) - MonoidAlgebra.mapDomain (localToAdelicGL (pl x))
      (MonoidAlgebra.mapRingHom _ (Int.castRingHom Λ) (z x)) ∈ (Level.triv Λ K).ideal := by
  obtain ⟨b, hb⟩ := hA Λ Λ' (GLa F n) T X K a s (fun x => MonoidAlgebra.mapDomain (localToAdelicGL (pl x)) (z x))
    fun x => by rw [← map_comm]; exact h x
  exact ⟨b, fun x => by rw [map_comm]; exact hb x⟩
end HeckeEvaluationDescent
end AutomorphicCohomology
end
end
section
set_option linter.unusedVariables false
noncomputable section
open scoped Matrix
namespace AutomorphicCohomology
namespace TensorProductIrreducibleStatements
open AutomorphicCohomology.HighestWeightReduction
def tp {T : Type} [Fintype T] {n : ℕ} (X : T → HighestWeightModel n) (x : T → GL (Fin n) ℂ) : Matrix (∀ t, Fin (X t).e) (∀ t, Fin (X t).e) ℂ :=
  Matrix.of fun u v => ∏ t, (X t).ξ (x t) (u t) (v t)
def TtIrr : Prop := ∀ (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) (X : T → HighestWeightModel n) (U : Submodule ℂ ((∀ t, Fin (X t).e) → ℂ)),
  (∀ x : T → GL (Fin n) ℂ, ∀ v ∈ U, tp X x *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤
def RationalRepTensorDecomposition : Prop := ∀ (T : Type) [Fintype T] [DecidableEq T] (n d : ℕ) (R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ), RationalRepDecomposition₂.IsRationalProductRep R →
  ∃ (I : Type) (_ : Fintype I) (X : I → T → HighestWeightModel n) (q : ∀ j, Matrix (∀ t, Fin (X j t).e) (Fin d) ℂ),
    Function.Bijective (fun (v : Fin d → ℂ) j => q j *ᵥ v) ∧ ∀ j x, q j * R x = tp (X j) x * q j
def HighestWeightTorusBound : Prop := ∀ (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) (δ : Type) [Fintype δ] [DecidableEq δ]
  (R : (T → GL (Fin n) ℂ) →* Matrix δ δ ℂ) (B : ℕ), WeightedShifting.RationalRepresentationStatements.HasBoundedWeightBasis R B → ∀ (X : T → HighestWeightModel n) (q : Matrix (∀ t, Fin (X t).e) δ ℂ),
    Function.Surjective (fun v => q *ᵥ v) → (∀ x, q * R x = tp X x * q) → ∀ t i, |(X t).a i| ≤ B
theorem asm (hD : RationalRepTensorDecomposition) (hW : HighestWeightTorusBound) : WeightedShifting.RationalRepresentationStatements.PolDec := by
  classical
  intro T _ _ n δ _ _ R B hR hB
  let ν := Fintype.equivFin δ
  let R' : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat (Fintype.card δ) ℂ :=
    { toFun := fun x => (R x).submatrix ν.symm ν.symm, map_one' := by rw [map_one, Matrix.submatrix_one_equiv],
      map_mul' := fun x y => by rw [map_mul, Matrix.submatrix_mul_equiv] }
  have pR : RationalRepDecomposition₂.IsRationalProductRep R' := by
    obtain ⟨m, P, e⟩ := hR
    exact ⟨m, fun p q => P (ν.symm p) (ν.symm q), fun x p q => e x _ _⟩
  obtain ⟨I, fI, X, q, hb, hi⟩ := hD T n _ R' pR
  have eR : ∀ x, R x = (R' x).submatrix ν ν := fun x => by ext a b; simp [R']
  have hbij : Function.Bijective (fun (v : δ → ℂ) j => (q j).submatrix id ν *ᵥ v) := by
    have e : (fun (v : δ → ℂ) j => (q j).submatrix id ν *ᵥ v) =
        (fun (w : Fin (Fintype.card δ) → ℂ) j => q j *ᵥ w) ∘ (Equiv.arrowCongr ν (Equiv.refl ℂ)) := by
      funext v j c
      simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id]
      refine Eq.trans ?_ (Equiv.sum_comp ν (fun k => q j c k * (Equiv.arrowCongr ν (Equiv.refl ℂ)) v k))
      simp [Equiv.arrowCongr_apply]
    rw [e]
    exact hb.comp (Equiv.bijective _)
  have hint : ∀ j x, (q j).submatrix id ν * R x = tp (X j) x * (q j).submatrix id ν := fun j x => by
    rw [eR, Matrix.submatrix_mul_equiv, hi]
    ext a b
    simp [Matrix.mul_apply]
  refine ⟨I, fI, X, fun j => (q j).submatrix id ν, hbij, hint, fun j => hW T n δ R B hB (X j) _ (fun w => ?_) (hint j)⟩
  obtain ⟨v, hv⟩ := hbij.2 (Pi.single j w)
  exact ⟨v, by simpa using congrFun hv j⟩
end TensorProductIrreducibleStatements
end AutomorphicCohomology
end
end
section
open scoped Matrix
open Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace TensorProductWeights
open AutomorphicCohomology.HighestWeightReduction AutomorphicCohomology.TensorProductIrreducibleStatements
variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}
def dg (d : T → Fin n → ℂˣ) : T → GL (Fin n) ℂ := fun t =>
  ⟨diagonal fun i => (d t i : ℂ), diagonal fun i => (((d t i)⁻¹ : ℂˣ) : ℂ), by simp [diagonal_mul_diagonal],
    by simp [diagonal_mul_diagonal]⟩
theorem diagonalElement_isDiag (d : T → Fin n → ℂˣ) (t : T) : (dg d t).val.IsDiag := isDiag_diagonal _
theorem dg_apply_diag (d : T → Fin n → ℂˣ) (t : T) (i : Fin n) : (dg d t).val i i = d t i := by simp [dg]
def ch (μ : T → Fin n → ℤ) : (T → Fin n → ℂˣ) →* ℂ where
  toFun d := ∏ t, ∏ i, (((d t i) ^ μ t i : ℂˣ) : ℂ)
  map_one' := by simp
  map_mul' x y := by simp [mul_zpow, Finset.prod_mul_distrib]
theorem torusCharacter_eq_prod (μ : T → Fin n → ℤ) (d) : ch μ d = ∏ t, ∏ i, (dg d t).val i i ^ μ t i := by
  simp [ch, dg_apply_diag, Units.val_zpow_eq_zpow_val]
theorem torusCharacter_injective : Function.Injective (ch (T := T) (n := n)) := by
  intro μ μ' h
  funext t i
  let d : T → Fin n → ℂˣ := fun t' i' => if t' = t ∧ i' = i then Units.mk0 2 two_ne_zero else 1
  have e : ∀ ν : T → Fin n → ℤ, ch ν d = (((2 : ℝ) ^ ν t i : ℝ) : ℂ) := fun ν => by
    show ∏ t', ∏ i', _ = _
    rw [Finset.prod_eq_single t (fun b _ hb => Finset.prod_eq_one fun i' _ => by simp [d, hb]) (by simp)]
    rw [Finset.prod_eq_single i (fun b _ hb => by simp [d, hb]) (by simp)]
    simp [d, Units.val_zpow_eq_zpow_val]
  have h2 := congrArg (fun f => f d) h
  simp only [e] at h2
  exact zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) (Complex.ofReal_injective h2)
variable (X : T → HighestWeightModel n)
theorem exists_highestWeightVector_family : ∃ v : ∀ t, Fin (X t).e → ℂ, (∀ t, v t ≠ 0) ∧ ∀ t (b : GL (Fin n) ℂ), b.val.BlockTriangular id →
    (X t).ξ b *ᵥ v t = (∏ i, b.val i i ^ (X t).a i) • v t := by
  choose v hv h using fun t => (X t).hw.2.2
  exact ⟨v, hv, h⟩
def tv (v : ∀ t, Fin (X t).e → ℂ) : (∀ t, Fin (X t).e) → ℂ := fun u => ∏ t, v t (u t)
theorem tensorVector_ne_zero {v : ∀ t, Fin (X t).e → ℂ} (h : ∀ t, v t ≠ 0) : tv X v ≠ 0 := by
  have : ∀ t, ∃ k, v t k ≠ 0 := fun t => by
    by_contra hc; push Not at hc; exact h t (funext hc)
  choose u hu using this
  intro h0
  have := congrFun h0 u
  simp [tv, Finset.prod_eq_zero_iff, hu] at this
theorem tp_mulVec_tv (v : ∀ t, Fin (X t).e → ℂ) (x : T → GL (Fin n) ℂ) :
    tp X x *ᵥ tv X v = tv X (fun t => (X t).ξ (x t) *ᵥ v t) := by
  funext u
  simp only [mulVec, dotProduct, tp, of_apply, tv]
  rw [Fintype.prod_sum]
  simp [Finset.prod_mul_distrib]
theorem tensorProduct_diagonal_mulVec {v : ∀ t, Fin (X t).e → ℂ} (hv : ∀ t (b : GL (Fin n) ℂ), b.val.BlockTriangular id →
    (X t).ξ b *ᵥ v t = (∏ i, b.val i i ^ (X t).a i) • v t) (d : T → Fin n → ℂˣ) :
    tp X (dg d) *ᵥ tv X v = ch (fun t i => (X t).a i) d • tv X v := by
  rw [tp_mulVec_tv]
  have e : ∀ t, (X t).ξ (dg d t) *ᵥ v t = (∏ i, (dg d t).val i i ^ (X t).a i) • v t :=
    fun t => hv t _ fun i j hij => diagonalElement_isDiag d t hij.ne'
  simp only [e]
  funext u
  simp [tv, torusCharacter_eq_prod, Finset.prod_mul_distrib]
theorem wtP : HighestWeightTorusBound := by
  classical
  intro T _ _ n δ _ _ R B hB X q hs hq t0 i0
  choose μ hμ hR using hB
  obtain ⟨v, hv0, hv⟩ := exists_highestWeightVector_family X
  obtain ⟨y, hy⟩ := hs (tv X v)
  simp only at hy
  let a : T → Fin n → ℤ := fun t i => (X t).a i
  suffices h : ∃ p, μ p = a by
    obtain ⟨p, hp⟩ := h
    have := hμ p t0 i0
    rwa [hp] at this
  by_contra hna
  push Not at hna
  have key : ∀ d, ∑ p, (y p * ch (μ p) d) • (q *ᵥ Pi.single p 1) = ch a d • tv X v := fun d => by
    rw [← tensorProduct_diagonal_mulVec X hv d, ← hy, mulVec_mulVec, ← hq, ← mulVec_mulVec]
    have ey : y = ∑ p, y p • Pi.single p (1 : ℂ) := by
      funext c
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [ey]
    simp only [mulVec_sum, mulVec_smul, hR _ (dg d) (diagonalElement_isDiag d), torusCharacter_eq_prod, smul_smul]
  have hw0 := tensorVector_ne_zero X hv0
  obtain ⟨c, hc⟩ : ∃ c, tv X v c ≠ 0 := by
    by_contra h
    push Not at h
    exact hw0 (funext h)
  have hli := linearIndependent_monoidHom (T → Fin n → ℂˣ) ℂ
  let S := Finset.univ.image (fun p => ch (μ p))
  have haS : ch a ∉ S := by
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun p hp => hna p (torusCharacter_injective hp)
  let z : δ → ℂ := fun p => y p * (q *ᵥ Pi.single p 1) c
  let g : ((T → Fin n → ℂˣ) →* ℂ) → ℂ := fun f =>
    if f = ch a then -(tv X v c) else ∑ p ∈ Finset.univ.filter (fun p => ch (μ p) = f), z p
  have hsum : ∑ f ∈ insert (ch a) S, g f • (f : (T → Fin n → ℂˣ) → ℂ) = 0 := by
    rw [Finset.sum_insert haS]
    funext d
    have hk := congrFun (key d) c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk
    have e2 : ∀ f ∈ S, g f * f d = ∑ p ∈ Finset.univ.filter (fun p => ch (μ p) = f), z p * ch (μ p) d := fun f hf => by
      have hne : f ≠ ch a := fun h => haS (h ▸ hf)
      simp only [g, if_neg hne, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.1 hp).2]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [Finset.sum_congr rfl e2, Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S) (g := fun p => ch (μ p))
      (fun p _ => Finset.mem_image_of_mem _ (Finset.mem_univ p))]
    simp only [g, if_pos rfl, z]
    rw [neg_mul, mul_comm (tv X v c), ← hk, neg_add_eq_zero]
    exact Finset.sum_congr rfl fun p _ => by ring
  have := linearIndependent_iff'.1 hli (insert (ch a) S) g hsum (ch a) (Finset.mem_insert_self _ _)
  simp only [g, if_pos rfl, neg_eq_zero] at this
  exact hc this
end TensorProductWeights
end AutomorphicCohomology
end
end
section
open scoped Matrix
namespace AutomorphicCohomology
namespace BurnsideTheorem

theorem burnside {n e : ℕ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat e ℂ} (h : WeilDeligneTheory.Irred ξ) :
    Submodule.span ℂ (Set.range fun g => ξ g) = ⊤ := by
  have : Nonempty (Fin e) := ⟨⟨0, h.1⟩⟩
  let S : Subalgebra ℂ (Module.End ℂ (Fin e → ℂ)) :=
    Algebra.adjoin ℂ (Set.range fun g => Matrix.toLin' (ξ g))
  have hS : ∀ g, Matrix.toLin' (ξ g) ∈ S := fun g => Algebra.subset_adjoin ⟨g, rfl⟩
  have : IsSimpleModule S (Fin e → ℂ) := by
    refine (isSimpleModule_iff _ _).2 ⟨fun V => ?_⟩
    rcases h.2 (V.restrictScalars ℂ) (fun g v hv => V.smul_mem ⟨_, hS g⟩ hv) with h1 | h1
    · left; simpa using h1
    · right; simpa using h1
  have : Module.Finite (Module.End S (Fin e → ℂ)) (Fin e → ℂ) :=
    Module.Finite.of_restrictScalars_finite ℂ _ _
  have key : ∀ f : Module.End ℂ (Fin e → ℂ), f ∈ S := fun f => by
    obtain ⟨s, hs⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := S) (M := Fin e → ℂ)
      { toFun := f, map_add' := f.map_add, map_smul' := fun c v => by
          obtain ⟨a, ha⟩ := AutomorphicCohomology.AlgebraicSchurLemma.schur_c h (C := LinearMap.toMatrix' (c.restrictScalars ℂ)) fun g => by
            apply Matrix.toLin'.injective
            rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
            exact (LinearMap.ext fun v => c.map_smul ⟨_, hS g⟩ v).symm
          have hc : ∀ v, c v = a • v := fun v => by
            have := congrArg (fun Z => Matrix.toLin' Z v) ha
            simpa using this
          simp [hc] }
    have : f = s := LinearMap.ext fun v => (LinearMap.congr_fun hs v).symm
    exact this ▸ s.2
  refine eq_top_iff.2 fun X _ => ?_
  have hmul : ∀ g, ∀ Y ∈ Submodule.span ℂ (Set.range fun g => ξ g),
      ξ g * Y ∈ Submodule.span ℂ (Set.range fun g => ξ g) := fun g Y hY => by
    induction hY using Submodule.span_induction with
    | mem x hx => obtain ⟨g', rfl⟩ := hx
                  exact Submodule.subset_span ⟨g * g', by simp [map_mul]⟩
    | zero => simp
    | add x y _ _ a b => rw [mul_add]; exact add_mem a b
    | smul a x _ b => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ b
  have h1 : (1 : Matrix (Fin e) (Fin e) ℂ) ∈ Submodule.span ℂ (Set.range fun g => ξ g) :=
    Submodule.subset_span ⟨1, by simp⟩
  have h2 : ∀ f ∈ S, ∀ Y ∈ Submodule.span ℂ (Set.range fun g => ξ g),
      LinearMap.toMatrix' f * Y ∈ Submodule.span ℂ (Set.range fun g => ξ g) := fun f hf => by
    induction hf using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨g, rfl⟩ := hx; simpa using hmul g
    | algebraMap a => intro Y hY; simpa [Algebra.algebraMap_eq_smul_one] using Submodule.smul_mem _ a hY
    | add x y _ _ a b => intro Y hY; rw [map_add, add_mul]; exact add_mem (a Y hY) (b Y hY)
    | mul x y _ _ a b => intro Y hY; rw [LinearMap.toMatrix'_mul, mul_assoc]; exact a _ (b Y hY)
  simpa using h2 _ (key (Matrix.toLin' X)) 1 h1

end BurnsideTheorem
end AutomorphicCohomology
end
section
open scoped Matrix
namespace AutomorphicCohomology
namespace MatrixCoefficientSpan
open AutomorphicCohomology.HighestWeightReduction

theorem coef {n : ℕ} (Y : HighestWeightModel n) (i j : Fin Y.e) : ∃ c : GL (Fin n) ℂ →₀ ℂ, ∀ a b,
    ∑ g ∈ c.support, c g * Y.ξ g a b = if a = i ∧ b = j then 1 else 0 := by
  have hm : (Matrix.of fun a b => if a = i ∧ b = j then (1 : ℂ) else 0) ∈
      Submodule.span ℂ (Set.range fun g => Y.ξ g) := by
    rw [AutomorphicCohomology.BurnsideTheorem.burnside Y.hw.2.1]; exact Submodule.mem_top
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hm
  obtain ⟨c, hc⟩ := hm
  refine ⟨c, fun a b => ?_⟩
  have := congrFun (congrFun hc a) b
  simpa [Finsupp.sum, Matrix.sum_apply] using this

theorem single_mem {T : Type} [Fintype T] [DecidableEq T] {n : ℕ} (X : T → HighestWeightModel n)
    (U : Submodule ℂ ((∀ t, Fin (X t).e) → ℂ)) (hU : ∀ x : T → GL (Fin n) ℂ, ∀ v ∈ U, TensorProductIrreducibleStatements.tp X x *ᵥ v ∈ U)
    (u v : ∀ t, Fin (X t).e) (w : (∀ t, Fin (X t).e) → ℂ) (hw : w ∈ U) : Pi.single u (w v) ∈ U := by
  classical
  choose c hc using fun t => coef (X t) (u t) (v t)
  let P : Finset (T → GL (Fin n) ℂ) := Fintype.piFinset fun t => (c t).support
  let k : (T → GL (Fin n) ℂ) → ℂ := fun f => ∏ t, c t (f t)
  have hB : ∀ a b, (∑ f ∈ P, k f * TensorProductIrreducibleStatements.tp X f a b) = if a = u ∧ b = v then 1 else 0 := fun a b => by
    have e1 : (if a = u ∧ b = v then (1 : ℂ) else 0) = ∏ t, (if a t = u t ∧ b t = v t then 1 else 0) := by
      by_cases h : a = u ∧ b = v
      · obtain ⟨rfl, rfl⟩ := h; simp
      · rw [if_neg h]
        have : ∃ t, ¬ (a t = u t ∧ b t = v t) := by
          by_contra hc'
          push Not at hc'
          exact h ⟨funext fun t => (hc' t).1, funext fun t => (hc' t).2⟩
        obtain ⟨t, ht⟩ := this
        exact (Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)).symm
    rw [e1]
    simp_rw [← hc, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [k, TensorProductIrreducibleStatements.tp, Matrix.of_apply, ← Finset.prod_mul_distrib]
  have hE : (Pi.single u (w v) : (∀ t, Fin (X t).e) → ℂ) = ∑ f ∈ P, k f • (TensorProductIrreducibleStatements.tp X f *ᵥ w) := by
    funext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ b, (∑ f ∈ P, k f * (TensorProductIrreducibleStatements.tp X f a b * w b)) = (if a = u ∧ b = v then 1 else 0) * w b := fun b => by
      rw [← hB, Finset.sum_mul]; exact Finset.sum_congr rfl fun f _ => by ring
    simp_rw [this]
    by_cases ha : a = u
    · subst ha; simp
    · simp [ha]
  rw [hE]
  exact Submodule.sum_mem _ fun f _ => Submodule.smul_mem _ _ (hU f w hw)

end MatrixCoefficientSpan
end AutomorphicCohomology
end
section
namespace AutomorphicCohomology
namespace TensorProductIrreducibility

theorem ttIrr_holds : AutomorphicCohomology.TensorProductIrreducibleStatements.TtIrr := by
  classical
  intro T _ _ n X U hU
  by_cases h0 : U = ⊥
  · exact Or.inl h0
  right
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff U).1 h0
  obtain ⟨v, hv⟩ : ∃ v, w v ≠ 0 := by
    by_contra hc
    exact hw0 (funext fun v => not_not.1 fun h => hc ⟨v, h⟩)
  refine eq_top_iff.2 fun z _ => ?_
  have hz : z = ∑ a, (z a / w v) • (Pi.single a (w v) : (∀ t, Fin (X t).e) → ℂ) := by
    funext b
    simp [Finset.sum_apply, Pi.single_apply, div_mul_cancel₀ _ hv]
  rw [hz]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (AutomorphicCohomology.MatrixCoefficientSpan.single_mem X U hU a v w hw)

end TensorProductIrreducibility
end AutomorphicCohomology

end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.IsotypicTensorInjectivity
open AutomorphicCohomology.AlgebraicSchurLemma AutomorphicCohomology.HighestWeightReduction AutomorphicCohomology.TensorProductIrreducibleStatements
variable {n d : ℕ} {T : Type} [Fintype T] [DecidableEq T]
theorem exists_intertwiners_tp {R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ} {M : WeilDeligneTheory.Mat d ℂ} (h : FactorsThroughTensorProduct R M) :
    ∃ (X : T → HighestWeightModel n) (p : Matrix (∀ t, Fin (X t).e) (Fin d) ℂ) (s : Matrix (Fin d) (∀ t, Fin (X t).e) ℂ),
      (∀ x, p * R x = tp X x * p) ∧ (∀ x, R x * s = s * tp X x) ∧ s * p = M := by
  obtain ⟨ι, fi, X, ε, p, s, hp, hs, rfl⟩ := h
  refine ⟨X, p.submatrix ε.symm id, s.submatrix id ε.symm, fun x => ?_, fun x => ?_, ?_⟩
  · ext a c
    have := congrFun (congrFun (hp x) (ε.symm a)) c
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id] at this ⊢
    rw [this]
    refine Fintype.sum_equiv ε _ _ (fun b => ?_)
    simp [tt, tp]
  · ext c a
    have := congrFun (congrFun (hs x) c) (ε.symm a)
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id] at this ⊢
    rw [this]
    refine Fintype.sum_equiv ε _ _ (fun b => ?_)
    simp [tt, tp]
  · ext a c
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
    exact (Fintype.sum_equiv ε _ _ (fun b => by simp)).symm
theorem eq_zero_of_pieces_vanish {R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ} {M : WeilDeligneTheory.Mat d ℂ} (hM : M ∈ DS R)
    (h0 : ∀ (X : T → HighestWeightModel n) (p : Matrix (∀ t, Fin (X t).e) (Fin d) ℂ) (s : Matrix (Fin d) (∀ t, Fin (X t).e) ℂ),
      (∀ x, p * R x = tp X x * p) → (∀ x, R x * s = s * tp X x) → s * p = 0) : M = 0 := by
  induction hM using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨X, p, s, hp, hs, rfl⟩ := exists_intertwiners_tp hx
    exact h0 X p s hp hs
  | zero => rfl
  | add x y _ _ hx hy => rw [hx, hy, add_zero]
theorem inj (hT : TtIrr) {R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ} {X : T → HighestWeightModel n} {s : Matrix (Fin d) (∀ t, Fin (X t).e) ℂ}
    (hs : ∀ x, R x * s = s * tp X x) (s0 : s ≠ 0) : Function.Injective s.mulVec := by
  rcases hT T n X (LinearMap.ker s.mulVecLin) (fun x v hv => by
    simp only [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
    rw [mulVec_mulVec, ← hs, ← mulVec_mulVec, hv, mulVec_zero]) with h | h
  · exact LinearMap.ker_eq_bot.1 h
  · exfalso
    apply s0
    refine Matrix.mulVec_injective (funext fun u => ?_)
    have m : u ∈ LinearMap.ker s.mulVecLin := h ▸ Submodule.mem_top
    simpa using m
end AutomorphicCohomology.IsotypicTensorInjectivity
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.DirectFactorGluing
open AutomorphicCohomology.HighestWeightReduction AutomorphicCohomology.TensorProductIrreducibleStatements
variable {n d : ℕ} {T : Type} [Fintype T] [DecidableEq T]
def IsSumOfTensorProducts (R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (X : I → T → HighestWeightModel n) (q : ∀ j, Matrix (∀ t, Fin (X j t).e) (Fin d) ℂ),
    Function.Bijective (fun (v : Fin d → ℂ) j => q j *ᵥ v) ∧ ∀ j x, q j * R x = tp (X j) x * q j
theorem df_zero (R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat 0 ℂ) : IsSumOfTensorProducts R :=
  ⟨Empty, inferInstance, Empty.elim, fun j => j.elim,
    ⟨fun v w _ => Subsingleton.elim _ _, fun f => ⟨0, funext fun j => j.elim⟩⟩, fun j => j.elim⟩
theorem glue {m : ℕ} {R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ} {R2 : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat m ℂ} {X : T → HighestWeightModel n}
    {P : Matrix (∀ t, Fin (X t).e) (Fin d) ℂ} {s : Matrix (Fin d) (∀ t, Fin (X t).e) ℂ} {B2 : Matrix (Fin d) (Fin m) ℂ}
    (hP : ∀ x, P * R x = tp X x * P) (h2 : ∀ x, B2ᴴ * R x = R2 x * B2ᴴ)
    (e1 : P * s = 1) (e2 : P * B2 = 0) (e3 : B2ᴴ * s = 0) (e4 : B2ᴴ * B2 = 1) (e5 : s * P + B2 * B2ᴴ = 1)
    (hD : IsSumOfTensorProducts R2) : IsSumOfTensorProducts R := by
  obtain ⟨I, fI, Y, q, hb, hi⟩ := hD
  refine ⟨Option I, inferInstance, fun o => o.elim X Y,
    fun o => match o with | none => P | some j => q j * B2ᴴ, ⟨fun v v' h => ?_, fun f => ?_⟩, fun o x => ?_⟩
  · have a : P *ᵥ v = P *ᵥ v' := congrFun h none
    have b : B2ᴴ *ᵥ v = B2ᴴ *ᵥ v' := hb.1 (funext fun j => by
      have t : (q j * B2ᴴ) *ᵥ v = (q j * B2ᴴ) *ᵥ v' := congrFun h (some j)
      rw [← mulVec_mulVec, ← mulVec_mulVec] at t
      exact t)
    have e : ∀ w, w = s *ᵥ (P *ᵥ w) + B2 *ᵥ (B2ᴴ *ᵥ w) := fun w => by
      rw [mulVec_mulVec, mulVec_mulVec, ← add_mulVec, e5, one_mulVec]
    rw [e v, e v', a, b]
  · obtain ⟨w, hw⟩ := hb.2 (fun j => f (some j))
    let a : (∀ t, Fin (X t).e) → ℂ := f none
    have k1 : P *ᵥ (s *ᵥ a + B2 *ᵥ w) = a := by
      rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, e1, e2, one_mulVec, zero_mulVec, add_zero]
    have k2 : B2ᴴ *ᵥ (s *ᵥ a + B2 *ᵥ w) = w := by
      rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, e3, e4, zero_mulVec, one_mulVec, zero_add]
    refine ⟨s *ᵥ a + B2 *ᵥ w, funext fun o => ?_⟩
    cases o with
    | none => exact k1
    | some j =>
      show (q j * B2ᴴ) *ᵥ _ = _
      rw [← mulVec_mulVec, k2]
      exact congrFun hw j
  · cases o with
    | none => exact hP x
    | some j =>
      show q j * B2ᴴ * R x = tp (Y j) x * (q j * B2ᴴ)
      rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, hi, Matrix.mul_assoc]
end AutomorphicCohomology.DirectFactorGluing
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.SummandProjection
open AutomorphicCohomology.AlgebraicSchurLemma AutomorphicCohomology.HighestWeightReduction AutomorphicCohomology.DecompositionInduction AutomorphicCohomology.TensorProductIrreducibleStatements AutomorphicCohomology.DirectFactorGluing
variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]
theorem piece {d : ℕ} {R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ} (hR : Gd R) (hd : 0 < d) :
    ∃ (X : T → HighestWeightModel n) (p : Matrix (∀ t, Fin (X t).e) (Fin d) ℂ) (s : Matrix (Fin d) (∀ t, Fin (X t).e) ℂ),
      (∀ x, p * R x = tp X x * p) ∧ (∀ x, R x * s = s * tp X x) ∧ s * p ≠ 0 := by
  by_contra hn
  have h0 := IsotypicTensorInjectivity.eq_zero_of_pieces_vanish (dec_all T d R hR) (fun X p s hp hs => by
    by_contra h
    exact hn ⟨X, p, s, hp, hs, h⟩)
  have := congrFun (congrFun h0 ⟨0, hd⟩) ⟨0, hd⟩
  simp at this
theorem proj (hT : TtIrr) {d : ℕ} {R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ} (hR : Gd R) {X : T → HighestWeightModel n}
    {s : Matrix (Fin d) (∀ t, Fin (X t).e) ℂ} (hs : ∀ x, R x * s = s * tp X x) (s0 : s ≠ 0) :
    ∃ (m : ℕ) (_ : m < d) (B2 : Matrix (Fin d) (Fin m) ℂ) (P : Matrix (∀ t, Fin (X t).e) (Fin d) ℂ)
      (hB2 : B2ᴴ * B2 = 1) (hc2 : ∀ h, R h * B2 = B2 * (B2ᴴ * R h * B2)),
      (∀ x, P * R x = tp X x * P) ∧ P * s = 1 ∧ P * B2 = 0 ∧ B2ᴴ * s = 0 ∧ s * P + B2 * B2ᴴ = 1 := by
  have si := IsotypicTensorInjectivity.inj hT hs s0
  obtain ⟨B, hB, hv⟩ := frame (LinearMap.range s.mulVecLin)
  obtain ⟨B2, hB2, hv2⟩ := frame (LinearMap.ker Bᴴ.mulVecLin)
  have inV : ∀ u, ∃ w, s *ᵥ u = B *ᵥ w := fun u => (hv _).1 (LinearMap.mem_range.2 ⟨u, rfl⟩)
  have ofV : ∀ w, ∃ u, B *ᵥ w = s *ᵥ u := fun w => by
    obtain ⟨u, hu⟩ := LinearMap.mem_range.1 ((hv _).2 ⟨w, rfl⟩)
    exact ⟨u, hu.symm⟩
  have hs1 : ∀ g u, ∃ w, R g *ᵥ (B *ᵥ u) = B *ᵥ w := fun g u => by
    obtain ⟨u', hu⟩ := ofV u
    rw [hu, mulVec_mulVec, hs, ← mulVec_mulVec]
    exact inV _
  have hc := col_of R hB hs1
  have hs2 : ∀ g u, ∃ w, R g *ᵥ (B2 *ᵥ u) = B2 *ᵥ w := fun g u => (hv2 _).1 (by
    have m : B2 *ᵥ u ∈ LinearMap.ker Bᴴ.mulVecLin := (hv2 _).2 ⟨u, rfl⟩
    simp only [LinearMap.mem_ker, mulVecLin_apply] at m ⊢
    rw [mulVec_mulVec, cmp_l hB hc hR.2, ← mulVec_mulVec, m, mulVec_zero])
  have hc2 := col_of R hB2 hs2
  have m2 : Module.finrank ℂ (LinearMap.ker Bᴴ.mulVecLin) < d := by
    have : LinearMap.ker Bᴴ.mulVecLin ≠ ⊤ := fun zt => s0 (Matrix.mulVec_injective (funext fun u => by
      obtain ⟨w, hw⟩ := inV u
      have : B *ᵥ w ∈ LinearMap.ker Bᴴ.mulVecLin := zt ▸ Submodule.mem_top
      simp only [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, hB, one_mulVec] at this
      simp [hw, this]))
    simpa using Submodule.finrank_lt this
  have zt : Bᴴ * B2 = 0 := Matrix.mulVec_injective (funext fun u => by
    have m : B2 *ᵥ u ∈ LinearMap.ker Bᴴ.mulVecLin := (hv2 _).2 ⟨u, rfl⟩
    simp only [LinearMap.mem_ker, mulVecLin_apply] at m
    rw [← mulVec_mulVec, m, zero_mulVec])
  have z : B2ᴴ * B = 0 := by simpa [conjTranspose_mul] using congrArg conjTranspose zt
  have sum : B * Bᴴ + B2 * B2ᴴ = 1 := Matrix.mulVec_injective (funext fun v => by
    have w : v - B *ᵥ (Bᴴ *ᵥ v) ∈ LinearMap.ker Bᴴ.mulVecLin := by
      simp only [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub]
      rw [mulVec_mulVec (Bᴴ *ᵥ v) Bᴴ B, hB, one_mulVec, sub_self]
    obtain ⟨u, hu⟩ := (hv2 _).1 w
    have e : v = B *ᵥ (Bᴴ *ᵥ v) + B2 *ᵥ u := by rw [← hu]; abel
    have e2 : B2ᴴ *ᵥ v = u := by
      conv_lhs => rw [e]
      rw [mulVec_add, mulVec_mulVec (Bᴴ *ᵥ v) B2ᴴ B, z, zero_mulVec, mulVec_mulVec u B2ᴴ B2, hB2, one_mulVec, zero_add]
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e2, one_mulVec, ← e])
  have bs : B * (Bᴴ * s) = s := Matrix.mulVec_injective (funext fun u => by
    obtain ⟨w, hw⟩ := inV u
    rw [← mulVec_mulVec, ← mulVec_mulVec, hw, mulVec_mulVec w Bᴴ B, hB, one_mulVec])
  have k : ∀ u, s *ᵥ u = B *ᵥ ((Bᴴ * s) *ᵥ u) := fun u => by rw [mulVec_mulVec, bs]
  have bij : Function.Bijective (Bᴴ * s).mulVecLin := ⟨fun u u' h => si (by
      have h' : (Bᴴ * s) *ᵥ u = (Bᴴ * s) *ᵥ u' := h
      rw [k, k u', h']), fun w => by
      obtain ⟨u, hu⟩ := ofV w
      exact ⟨u, by rw [mulVecLin_apply, ← mulVec_mulVec, ← hu, mulVec_mulVec, hB, one_mulVec]⟩⟩
  let E := LinearEquiv.ofBijective (Bᴴ * s).mulVecLin bij
  let L0 : Matrix (∀ t, Fin (X t).e) (Fin (Module.finrank ℂ (LinearMap.range s.mulVecLin))) ℂ :=
    LinearMap.toMatrix' E.symm.toLinearMap
  have li : ∀ u, L0 *ᵥ ((Bᴴ * s) *ᵥ u) = u := fun u => by
    simp only [L0, LinearMap.toMatrix'_mulVec]
    exact E.symm_apply_apply u
  have ri : ∀ w, (Bᴴ * s) *ᵥ (L0 *ᵥ w) = w := fun w => by
    simp only [L0, LinearMap.toMatrix'_mulVec]
    exact E.apply_symm_apply w
  have hv0 : ∀ x, cmp R hB hc x * (Bᴴ * s) = (Bᴴ * s) * tp X x := fun x => by
    rw [cmp_ap]
    calc Bᴴ * R x * B * (Bᴴ * s) = Bᴴ * (R x * (B * (Bᴴ * s))) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [bs, hs, Matrix.mul_assoc]
  have sl : (Bᴴ * s) * L0 = 1 := Matrix.mulVec_injective (funext fun w => by rw [← mulVec_mulVec, ri, one_mulVec])
  refine ⟨_, m2, B2, L0 * Bᴴ, hB2, hc2, fun x => Matrix.mulVec_injective (funext fun v => ?_), ?_, ?_, ?_, ?_⟩
  · have e : Bᴴ *ᵥ v = (Bᴴ * s) *ᵥ (L0 *ᵥ (Bᴴ *ᵥ v)) := (ri _).symm
    calc (L0 * Bᴴ * R x) *ᵥ v = L0 *ᵥ (cmp R hB hc x *ᵥ (Bᴴ *ᵥ v)) := by
          rw [Matrix.mul_assoc, cmp_l hB hc hR.2, ← mulVec_mulVec, ← mulVec_mulVec]
      _ = L0 *ᵥ ((cmp R hB hc x * (Bᴴ * s)) *ᵥ (L0 *ᵥ (Bᴴ *ᵥ v))) := by rw [← mulVec_mulVec, ← e]
      _ = tp X x *ᵥ (L0 *ᵥ (Bᴴ *ᵥ v)) := by rw [hv0, ← mulVec_mulVec, li]
      _ = (tp X x * (L0 * Bᴴ)) *ᵥ v := by rw [← mulVec_mulVec, ← mulVec_mulVec]
  · exact Matrix.mulVec_injective (funext fun u => by rw [Matrix.mul_assoc, ← mulVec_mulVec, li, one_mulVec])
  · rw [Matrix.mul_assoc, zt, Matrix.mul_zero]
  · calc B2ᴴ * s = B2ᴴ * (B * (Bᴴ * s)) := by rw [bs]
      _ = 0 := by rw [← Matrix.mul_assoc, z, Matrix.zero_mul]
  · have : s * (L0 * Bᴴ) = B * Bᴴ := by
      calc s * (L0 * Bᴴ) = B * (Bᴴ * s) * (L0 * Bᴴ) := by rw [bs]
        _ = B * Bᴴ := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Bᴴ * s) L0 Bᴴ, sl, Matrix.one_mul]
    rw [this, sum]
theorem decomposition_of_tensorIrreducible (hT : TtIrr) (d : ℕ) : ∀ R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ, Gd R → IsSumOfTensorProducts R := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro R hR
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact df_zero R
  obtain ⟨X, p, s, hp, hs, hsp⟩ := piece hR hd
  have s0 : s ≠ 0 := fun h => hsp (by rw [h, Matrix.zero_mul])
  obtain ⟨m, hm, B2, P, hB2, hc2, hP, e1, e2, e3, e5⟩ := proj hT hR hs s0
  exact glue hP (cmp_l hB2 hc2 hR.2) e1 e2 e3 hB2 e5 (ih m hm _ (good_compression hR hB2 hc2))
end AutomorphicCohomology.SummandProjection
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace DecompositionConjugation
open AutomorphicCohomology.AlgebraicSchurLemma AutomorphicCohomology.HighestWeightReduction AutomorphicCohomology.DecompositionBaseCase AutomorphicCohomology.DecompositionInduction AutomorphicCohomology.RationalRepDecomposition₂
variable {n d : ℕ} {T : Type} [Fintype T]
theorem exists_conj_of_rational {R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ} (h : IsRationalProductRep R) :
    ∃ (C C' : WeilDeligneTheory.Mat d ℂ) (h1 : C * C' = 1) (h2 : C' * C = 1), Gd (conjugateRepresentation₂ R h1 h2) := by
  let ρ : (T → LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n) →* WeilDeligneTheory.Mat d ℂ :=
    { toFun := fun k => R fun τ => (k τ).1, map_one' := map_one R, map_mul' := fun x y => by rw [← map_mul]; rfl }
  obtain ⟨C, C', h1, h2, hu⟩ := WeylUnitaryTrick.ex_P (ρ := ρ) (continuous_rationalRep_on_compact h)
  let R1 := conjugateRepresentation₂ R h1 h2
  have a1 : ∀ τ, UnitaryTraceComparison.Wt.Alg (R1.comp (sg τ)) := fun τ =>
    alg_cmp (ξ := R.comp (sg τ)) (ξ' := R1.comp (sg τ)) C C' (fun g => rfl) (algebraic_comp_singleFactor h τ)
  have u1 : ∀ τ, ∀ k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n), ((R1.comp (sg τ)) k)ᴴ * (R1.comp (sg τ)) k = 1 := fun τ k hk => by
    classical
    have := hu (Pi.mulSingle τ ⟨k, hk⟩)
    have e : ρ (Pi.mulSingle τ ⟨k, hk⟩) = R (sg τ k) := by
      show R _ = R _
      congr 1
      funext t
      by_cases ht : t = τ
      · subst ht; simp [singleFactor_same]
      · simp [factorEmbedding_apply_of_ne ht, ht]
    rwa [e] at this
  exact ⟨C, C', h1, h2, a1, st_all fun τ g => UnitaryStarCompatibility.star_of_unit (ξ := R1.comp (sg τ)) (a1 τ) (u1 τ) g⟩
end DecompositionConjugation
namespace TensorProductDecomposition
open AutomorphicCohomology.RationalRepDecomposition₂
theorem rationalRepTensorDecomposition_holds (hT : TensorProductIrreducibleStatements.TtIrr) : TensorProductIrreducibleStatements.RationalRepTensorDecomposition := by
  intro T _ _ n d R h
  obtain ⟨C, C', h1, h2, g1⟩ := DecompositionConjugation.exists_conj_of_rational h
  obtain ⟨I, fI, X, q, hb, hi⟩ := SummandProjection.decomposition_of_tensorIrreducible hT d _ g1
  have r1 : ∀ x, conjugateRepresentation₂ R h1 h2 x * C = C * R x := fun x => by
    show C * R x * C' * C = _
    rw [Matrix.mul_assoc, h2, Matrix.mul_one]
  refine ⟨I, fI, X, fun j => q j * C, ?_, fun j x => ?_⟩
  · have e : (fun (v : Fin d → ℂ) j => (q j * C) *ᵥ v) = (fun v j => q j *ᵥ v) ∘ (fun v => C *ᵥ v) := by
      funext v j
      simp only [Function.comp_apply, mulVec_mulVec]
    rw [e]
    refine hb.comp ⟨fun v w hvw => ?_, fun w => ⟨C' *ᵥ w, by simp only [mulVec_mulVec, h1, one_mulVec]⟩⟩
    have := congrArg (fun u => C' *ᵥ u) hvw
    simpa only [mulVec_mulVec, h2, one_mulVec] using this
  · rw [Matrix.mul_assoc, ← r1, ← Matrix.mul_assoc, hi, Matrix.mul_assoc]
end TensorProductDecomposition
end AutomorphicCohomology
end
end
section
namespace AutomorphicCohomology
theorem polDec_holds : WeightedShifting.RationalRepresentationStatements.PolDec :=
  TensorProductIrreducibleStatements.asm (TensorProductDecomposition.rationalRepTensorDecomposition_holds TensorProductIrreducibility.ttIrr_holds) TensorProductWeights.wtP
end AutomorphicCohomology
end

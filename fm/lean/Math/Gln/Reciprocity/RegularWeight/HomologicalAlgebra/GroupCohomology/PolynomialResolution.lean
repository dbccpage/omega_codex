import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.PairMorphismsTransfer
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.GroupCohomology.CochainMaps
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
section
open CategoryTheory
open ArithmeticGroupCohomology (Level LocalisationVanishes)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace PolynomialResolutionStatements
def DimShift : Prop := ∀ (T Γ : Type) [CommRing T] [Group Γ] (X : ShortComplex (Rep T Γ)), X.ShortExact → ∀ t : T,
  (∀ e, (∀ x : groupCohomology X.X₂ 0, t ^ e • x = 0) → ∀ x : groupCohomology X.X₁ 0, t ^ e • x = 0) ∧
  ∀ k e f, (∀ x : groupCohomology X.X₂ (k + 1), t ^ e • x = 0) → (∀ x : groupCohomology X.X₃ k, t ^ f • x = 0) →
    ∀ x : groupCohomology X.X₁ (k + 1), t ^ (f + e) • x = 0
def PolAcyc : Prop := ∀ (T Q M 𝒬 ℳ κ δ : Type) [CommRing T] [Algebra ℂ T] [Group Q] [Group M] [Group 𝒬] [Group ℳ] [Fintype κ]
  [LinearOrder κ] [Fintype δ] [DecidableEq δ] (ι : Q →* 𝒬) (ι' : M →* ℳ) (π : Q →* M) (σ : M →* Q) (p : 𝒬 →* ℳ) (K : Subgroup 𝒬)
  (W : Q →* Matrix δ δ ℂ) (ad : M →* Matrix κ κ ℝ) u U (W' : M →* Matrix (Finset κ × δ) (Finset κ × δ) ℂ)
  (a : (Level.triv ℂ K).Act T) (a' : (Level.triv ℂ (K.map p)).Act T), AbPar ι ι' π σ p K W ad u U →
  (∀ m, W' m = Matrix.kroneckerMap (· * ·) (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam (ad m⁻¹).transpose)) (W (σ m))) →
  (∀ s, a'.op s - MonoidAlgebra.mapDomain p (a.op s) ∈ (Level.triv ℂ (K.map p)).ideal) →
  ∃ (Z R : ℕ → Rep T Q) (i : ∀ j, Z j ⟶ R j) (q : ∀ j, R j ⟶ Z (j + 1)) (w : ∀ j, i j ≫ q j = 0),
    Z 0 = coefficientModule a (matRep W) ι ∧ (∀ j, (ShortComplex.mk (i j) (q j) (w j)).ShortExact) ∧
    ∀ (t : T) j k, (∀ x : coefficientCohomology a' (matRep W') ι' k, t • x = 0) → ∀ x : groupCohomology (R j) k, t • x = 0
theorem polRes_of (hD : DimShift) (hP : PolAcyc) : PolRes := by
  intro T Q M 𝒬 ℳ κ δ _ _ _ _ _ _ _ _ _ _ ι ι' π σ p K W ad u U W' a a' t n hA hW' ha hk
  obtain ⟨Z, R, i, q, w, h0, hex, hac⟩ := hP T Q M 𝒬 ℳ κ δ ι ι' π σ p K W ad u U W' a a' hA hW' ha
  have key : ∀ k ≤ n, ∀ j, ∀ x : groupCohomology (Z j) k, t ^ (k + 1) • x = 0 := by
    intro k
    induction k with
    | zero =>
      intro _ j x
      have := (hD T Q _ (hex j) t).1 1 (fun y => by rw [pow_one]; exact hac t j 0 (hk 0 (Nat.zero_le _)) y) x
      exact this
    | succ k ih =>
      intro hkn j x
      have := (hD T Q _ (hex j) t).2 k 1 (k + 1) (fun y => by rw [pow_one]; exact hac t j (k + 1) (hk (k + 1) hkn) y)
        (ih (Nat.le_of_succ_le hkn) (j + 1)) x
      exact this
  intro x
  have := key n le_rfl 0
  rw [h0] at this
  exact this x
end PolynomialResolutionStatements
end AutomorphicCohomology
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace DimensionShifting
theorem dimShift_holds : PolynomialResolutionStatements.DimShift := by
  intro T Γ _ _ X hX t
  refine ⟨fun e he x => ?_, fun k e f he hf x => ?_⟩
  · have hinj : Function.Injective (groupCohomology.map (MonoidHom.id Γ) X.f 0).hom :=
      (ModuleCat.mono_iff_injective _).1 (by have := hX.mono_f; infer_instance)
    apply hinj
    rw [map_smul, he, map_zero]
  · have hS := (groupCohomology.mapShortComplex₁_exact hX (i := k) (j := k + 1) rfl)
    rw [ShortComplex.moduleCat_exact_iff] at hS
    have hS' : ∀ x₂ : groupCohomology X.X₁ (k + 1), (groupCohomology.map (MonoidHom.id Γ) X.f (k + 1)).hom x₂ = 0 →
        ∃ y : groupCohomology X.X₃ k, (groupCohomology.δ hX k (k + 1) rfl).hom y = x₂ := hS
    obtain ⟨y, hy⟩ := hS' (t ^ e • x) (by rw [map_smul]; exact he _)
    rw [pow_add, mul_smul, ← hy, ← map_smul, hf y, map_zero]
end DimensionShifting
end AutomorphicCohomology
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level LocalisationVanishes)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace PolynomialFormStatements
abbrev PolynomialForms (κ δ : Type) (j : ℕ) : Type := {s : Finset κ // s.card = j} × δ → MvPolynomial κ ℂ
variable {κ δ : Type} [Fintype κ] [LinearOrder κ] [Fintype δ] [DecidableEq δ]
def aff (A : Matrix κ κ ℝ) (v : κ → ℝ) : MvPolynomial κ ℂ →ₐ[ℂ] MvPolynomial κ ℂ :=
  MvPolynomial.aeval fun i => ∑ l, ((A i l : ℝ) : ℂ) • (MvPolynomial.X l - MvPolynomial.C ((v l : ℝ) : ℂ))
def act (A : Matrix κ κ ℝ) (v : κ → ℝ) (Wg : Matrix δ δ ℂ) (j : ℕ) : PolynomialForms κ δ j →ₗ[ℂ] PolynomialForms κ δ j where
  toFun φ := fun P => ∑ P' : {s : Finset κ // s.card = j} × δ,
    (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam A.transpose) P.1.1 P'.1.1 * Wg P.2 P'.2) • aff A v (φ P')
  map_add' φ ψ := funext fun P => by simp [Finset.sum_add_distrib, smul_add]
  map_smul' c φ := funext fun P => by simp [Finset.smul_sum, smul_comm c]
def ext (j : ℕ) (φ : PolynomialForms κ δ j) (s : Finset κ) (b : δ) : MvPolynomial κ ℂ := if h : s.card = j then φ (⟨s, h⟩, b) else 0
def dP (j : ℕ) : PolynomialForms κ δ j →ₗ[ℂ] PolynomialForms κ δ (j + 1) where
  toFun φ := fun P => ∑ i, ∑ s : Finset κ, UnitaryBaseChange.eps ℂ i P.1.1 s • MvPolynomial.pderiv i (ext j φ s P.2)
  map_add' φ ψ := funext fun P => by
    simp only [ext, Pi.add_apply]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp
  map_smul' c φ := funext fun P => by
    simp only [ext, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp [smul_comm c]
def incl : (δ → ℂ) →ₗ[ℂ] PolynomialForms κ δ 0 where
  toFun v := fun P => MvPolynomial.C (v P.2)
  map_add' _ _ := funext fun _ => by simp
  map_smul' _ _ := funext fun _ => by simp [MvPolynomial.smul_eq_C_mul]
def PolynomialPoincare : Prop := ∀ (κ δ : Type) [Fintype κ] [LinearOrder κ] [Fintype δ] [DecidableEq δ],
  Function.Injective (incl (κ := κ) (δ := δ)) ∧ (∀ φ : PolynomialForms κ δ 0, dP 0 φ = 0 ↔ ∃ v, incl v = φ) ∧
  ∀ j (φ : PolynomialForms κ δ (j + 1)), dP (j + 1) φ = 0 ↔ ∃ ψ, dP j ψ = φ
def PolEqv : Prop := ∀ (κ δ : Type) [Fintype κ] [LinearOrder κ] [Fintype δ] [DecidableEq δ] (A : Matrix κ κ ℝ) (v : κ → ℝ)
  (Wg : Matrix δ δ ℂ), (∀ j φ, dP j (act A v Wg j φ) = act A v Wg (j + 1) (dP j φ)) ∧ ∀ x, incl (Wg.mulVec x) = act A v Wg 0 (incl x)
def Split {Q M : Type} [Group Q] [Group M] (π : Q →* M) (σ : M →* Q) (u : π.ker → κ → ℝ) (v : Q → κ → ℝ) : Prop :=
  ∀ g, ∃ n : π.ker, n.1 = g * (σ (π g))⁻¹ ∧ u n = v g
def PolMul : Prop := ∀ (Q M 𝒬 ℳ κ δ : Type) [Group Q] [Group M] [Group 𝒬] [Group ℳ] [Fintype κ] [LinearOrder κ] [Fintype δ]
  [DecidableEq δ] (ι : Q →* 𝒬) (ι' : M →* ℳ) (π : Q →* M) (σ : M →* Q) (p : 𝒬 →* ℳ) (K : Subgroup 𝒬)
  (W : Q →* Matrix δ δ ℂ) (ad : M →* Matrix κ κ ℝ) u U v, AbPar ι ι' π σ p K W ad u U → Split π σ u v → ∀ j,
  ∃ ρ : Representation ℂ Q (PolynomialForms κ δ j), ∀ g, ρ g = act (ad (π g)⁻¹) (v g) (W g) j
def FnEx : Prop := ∀ (S T 𝒢 N N' N'' : Type) [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] [AddCommGroup N] [Module S N]
  [AddCommGroup N'] [Module S N'] [AddCommGroup N''] [Module S N''] (K : Subgroup 𝒢) (a : (Level.triv S K).Act T)
  (f : N →ₗ[S] N') (g : N' →ₗ[S] N''), Function.Injective f → (∀ y, g y = 0 ↔ ∃ x, f x = y) → Function.Surjective g →
  (∀ F : ArithmeticGroupCohomology.Fn a N', (∀ x, g (F.val x) = 0) → ∃ E : ArithmeticGroupCohomology.Fn a N, ∀ x, f (E.val x) = F.val x) ∧
  ∀ F : ArithmeticGroupCohomology.Fn a N'', ∃ E : ArithmeticGroupCohomology.Fn a N', ∀ x, g (E.val x) = F.val x
def PolAc : Prop := ∀ (T Q M 𝒬 ℳ κ δ : Type) [CommRing T] [Algebra ℂ T] [Group Q] [Group M] [Group 𝒬] [Group ℳ] [Fintype κ]
  [LinearOrder κ] [Fintype δ] [DecidableEq δ] (ι : Q →* 𝒬) (ι' : M →* ℳ) (π : Q →* M) (σ : M →* Q) (p : 𝒬 →* ℳ) (K : Subgroup 𝒬)
  (W : Q →* Matrix δ δ ℂ) (ad : M →* Matrix κ κ ℝ) u U v (W' : M →* Matrix (Finset κ × δ) (Finset κ × δ) ℂ)
  (a : (Level.triv ℂ K).Act T) (a' : (Level.triv ℂ (K.map p)).Act T), AbPar ι ι' π σ p K W ad u U → Split π σ u v →
  (∀ m, W' m = Matrix.kroneckerMap (· * ·) (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam (ad m⁻¹).transpose)) (W (σ m))) →
  (∀ s, a'.op s - MonoidAlgebra.mapDomain p (a.op s) ∈ (Level.triv ℂ (K.map p)).ideal) →
  ∀ j (ρ : Representation ℂ Q (PolynomialForms κ δ j)), (∀ g, ρ g = act (ad (π g)⁻¹) (v g) (W g) j) →
  ∀ (t : T) k, (∀ x : coefficientCohomology a' (matRep W') ι' k, t • x = 0) → ∀ x : coefficientCohomology a ρ ι k, t • x = 0
end PolynomialFormStatements
end AutomorphicCohomology
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level LocalisationVanishes)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace FunctionModuleExactness
theorem shortExact_of {T Γ : Type} [CommRing T] [Group Γ] (X : ShortComplex (Rep T Γ)) (hf : Function.Injective X.f.hom)
    (hex : ∀ y, X.g.hom y = 0 → ∃ x, X.f.hom x = y) (hg : Function.Surjective X.g.hom) : X.ShortExact where
  exact := by
    rw [← ShortComplex.exact_map_iff_of_faithful X (forget₂ (Rep T Γ) (ModuleCat T)), ShortComplex.moduleCat_exact_iff]
    exact hex
  mono_f := (Rep.mono_iff_injective _).2 hf
  epi_g := (Rep.epi_iff_surjective _).2 hg
variable {T 𝒢 Γ N N' : Type} [CommRing T] [Algebra ℂ T] [Group 𝒢] [Group Γ] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup N'] [Module ℂ N'] {L : Level ℂ 𝒢}
theorem transl_comp (φ : N →ₗ[ℂ] N') (t : MonoidAlgebra ℂ 𝒢) (f : 𝒢 → N) (g : 𝒢) :
    ArithmeticGroupCohomology.transl N' t (fun y => φ (f y)) g = φ (ArithmeticGroupCohomology.transl N t f g) := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single h c => simp [ArithmeticGroupCohomology.transl_single]
def fnLin (a : L.Act T) (φ : N →ₗ[ℂ] N') : ArithmeticGroupCohomology.Fn a N →ₗ[T] ArithmeticGroupCohomology.Fn a N' where
  toFun F := ⟨fun x => φ (F.val x), fun k g => by
    show φ (F.val _) = _ • φ (F.val _)
    rw [← map_smul]; exact congrArg φ (F.2 k g)⟩
  map_add' F F' := ArithmeticGroupCohomology.Fn.ext fun g => map_add φ _ _
  map_smul' t F := ArithmeticGroupCohomology.Fn.ext fun g => by
    show φ (ArithmeticGroupCohomology.transl N (a.op t) F.val g) = ArithmeticGroupCohomology.transl N' (a.op t) (fun y => φ (F.val y)) g
    exact (transl_comp φ (a.op t) F.val g).symm
theorem fnLin_val (a : L.Act T) (φ : N →ₗ[ℂ] N') (F : ArithmeticGroupCohomology.Fn a N) (x : 𝒢) : (fnLin a φ F).val x = φ (F.val x) := rfl
def fnHom (a : L.Act T) (ι : Γ →* 𝒢) (ρ : Representation ℂ Γ N) (ρ' : Representation ℂ Γ N') (φ : N →ₗ[ℂ] N')
    (hφ : ∀ γ x, φ (ρ γ x) = ρ' γ (φ x)) : coefficientModule a ρ ι ⟶ coefficientModule a ρ' ι :=
  Rep.ofHom { toLinearMap := fnLin a φ, isIntertwining' := fun γ => LinearMap.ext fun F => ArithmeticGroupCohomology.Fn.ext fun g => hφ γ _ }
end FunctionModuleExactness
end AutomorphicCohomology
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level LocalisationVanishes)
open AutomorphicCohomology.PolynomialFormStatements (PolynomialForms dP incl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace KernelShortExactSequence
variable {T 𝒢 Γ V : Type} [CommRing T] [Algebra ℂ T] [Group 𝒢] [Group Γ] [AddCommGroup V] [Module ℂ V]
def subRep (ρ : Representation ℂ Γ V) (S : Submodule ℂ V) (h : ∀ g, ∀ x ∈ S, ρ g x ∈ S) : Representation ℂ Γ S where
  toFun g := (ρ g).restrict (h g)
  map_one' := LinearMap.ext fun x => Subtype.ext (by simp)
  map_mul' g g' := LinearMap.ext fun x => Subtype.ext (by simp)
variable {κ δ : Type} [Fintype κ] [LinearOrder κ] [Fintype δ] [DecidableEq δ]
variable (κ δ) in
def ClosedPolynomialForms (j : ℕ) : Submodule ℂ (PolynomialForms κ δ (j + 1)) := LinearMap.ker (dP (κ := κ) (δ := δ) (j + 1))
variable {L : Level ℂ 𝒢} (a : L.Act T) (ι : Γ →* 𝒢) (W : Γ →* Matrix δ δ ℂ) (ρ : ∀ j, Representation ℂ Γ (PolynomialForms κ δ j))
def dimensionShiftModule (hinv : ∀ j g, ∀ x ∈ ClosedPolynomialForms κ δ j, ρ (j + 1) g x ∈ ClosedPolynomialForms κ δ j) : ℕ → Rep T Γ
  | 0 => coefficientModule a (matRep W) ι
  | j + 1 => coefficientModule a (subRep (ρ (j + 1)) (ClosedPolynomialForms κ δ j) (hinv j)) ι
def ii (hinv : ∀ j g, ∀ x ∈ ClosedPolynomialForms κ δ j, ρ (j + 1) g x ∈ ClosedPolynomialForms κ δ j) (hinc : ∀ g x, incl (matRep W g x) = ρ 0 g (incl x)) :
    ∀ j, dimensionShiftModule a ι W ρ hinv j ⟶ coefficientModule a (ρ j) ι
  | 0 => FunctionModuleExactness.fnHom a ι _ _ incl hinc
  | j + 1 => FunctionModuleExactness.fnHom a ι _ _ (ClosedPolynomialForms κ δ j).subtype fun g x => rfl
def qq (hinv : ∀ j g, ∀ x ∈ ClosedPolynomialForms κ δ j, ρ (j + 1) g x ∈ ClosedPolynomialForms κ δ j) (hdd : ∀ j (x : PolynomialForms κ δ j), dP (j + 1) (dP j x) = 0)
    (hdq : ∀ j g x, dP j (ρ j g x) = ρ (j + 1) g (dP j x)) (j : ℕ) : coefficientModule a (ρ j) ι ⟶ dimensionShiftModule a ι W ρ hinv (j + 1) :=
  FunctionModuleExactness.fnHom a ι _ _ ((dP j).codRestrict (ClosedPolynomialForms κ δ j) (hdd j)) fun g x => Subtype.ext (hdq j g x)
variable {N N' N'' : Type} [AddCommGroup N] [Module ℂ N] [AddCommGroup N'] [Module ℂ N'] [AddCommGroup N''] [Module ℂ N'']
theorem comp_zero (a : L.Act T) (ρ : Representation ℂ Γ N) (ρ' : Representation ℂ Γ N') (ρ'' : Representation ℂ Γ N'')
    (φ : N →ₗ[ℂ] N') (ψ : N' →ₗ[ℂ] N'') hφ hψ (h : ∀ x, ψ (φ x) = 0) :
    FunctionModuleExactness.fnHom a ι ρ ρ' φ hφ ≫ FunctionModuleExactness.fnHom a ι ρ' ρ'' ψ hψ = 0 :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun F => ArithmeticGroupCohomology.Fn.ext (a := a) (N := N'') fun g => h _))
theorem function_module_shortExact (hF : PolynomialFormStatements.FnEx) {K : Subgroup 𝒢} (a : (Level.triv ℂ K).Act T) (ρ : Representation ℂ Γ N)
    (ρ' : Representation ℂ Γ N') (ρ'' : Representation ℂ Γ N'') (φ : N →ₗ[ℂ] N') (ψ : N' →ₗ[ℂ] N'') hφ hψ w
    (hi : Function.Injective φ) (hx : ∀ y, ψ y = 0 ↔ ∃ x, φ x = y) (hs : Function.Surjective ψ) :
    (ShortComplex.mk (FunctionModuleExactness.fnHom a ι ρ ρ' φ hφ) (FunctionModuleExactness.fnHom a ι ρ' ρ'' ψ hψ) w).ShortExact := by
  have h := hF ℂ T 𝒢 N N' N'' K a φ ψ hi hx hs
  refine FunctionModuleExactness.shortExact_of _ (fun F F' hFF => ArithmeticGroupCohomology.Fn.ext (a := a) (N := N) fun g => hi ?_) (fun y hy => ?_) (fun F => ?_)
  · exact congrArg (fun E : ArithmeticGroupCohomology.Fn a N' => E.val g) hFF
  · obtain ⟨E, hE⟩ := h.1 y fun x => congrArg (fun E : ArithmeticGroupCohomology.Fn a N'' => E.val x) hy
    exact ⟨E, ArithmeticGroupCohomology.Fn.ext hE⟩
  · obtain ⟨E, hE⟩ := h.2 F
    exact ⟨E, ArithmeticGroupCohomology.Fn.ext hE⟩
end KernelShortExactSequence
end AutomorphicCohomology
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level LocalisationVanishes)
open AutomorphicCohomology.PolynomialFormStatements (PolynomialForms dP incl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace PolynomialAcyclicity
theorem polAcyc_of (hPo : PolynomialFormStatements.PolynomialPoincare) (hE : PolynomialFormStatements.PolEqv) (hM : PolynomialFormStatements.PolMul) (hF : PolynomialFormStatements.FnEx)
    (hA : PolynomialFormStatements.PolAc) : PolynomialResolutionStatements.PolAcyc := by
  intro T Q M 𝒬 ℳ κ δ _ _ _ _ _ _ _ _ _ _ ι ι' π σ p K W ad u U W' a a' hP hW' ha
  classical
  let v : Q → κ → ℝ := fun g => if h : g * (σ (π g))⁻¹ ∈ π.ker then u ⟨_, h⟩ else 0
  have hv : PolynomialFormStatements.Split π σ u v := fun g => by
    have h : g * (σ (π g))⁻¹ ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, hP.sec, mul_inv_cancel]
    exact ⟨⟨_, h⟩, rfl, by simp only [v, dif_pos h]⟩
  choose ρ hρ using hM Q M 𝒬 ℳ κ δ ι ι' π σ p K W ad u U v hP hv
  have hdq : ∀ j g (x : PolynomialForms κ δ j), dP j (ρ j g x) = ρ (j + 1) g (dP j x) := fun j g x => by
    rw [hρ, hρ]; exact (hE κ δ _ _ _).1 j x
  have hdd : ∀ j (x : PolynomialForms κ δ j), dP (j + 1) (dP j x) = 0 := fun j x => ((hPo κ δ).2.2 j _).2 ⟨x, rfl⟩
  have hinv : ∀ j g, ∀ x ∈ KernelShortExactSequence.ClosedPolynomialForms κ δ j, ρ (j + 1) g x ∈ KernelShortExactSequence.ClosedPolynomialForms κ δ j := fun j g x hx => by
    have hx' : dP (j + 1) x = 0 := hx
    show dP (j + 1) _ = 0
    rw [hdq, hx', map_zero]
  have hinc : ∀ g x, incl (matRep W g x) = ρ 0 g (incl x) := fun g x => by
    rw [hρ]; exact (hE κ δ _ _ _).2 x
  have w : ∀ j, KernelShortExactSequence.ii a ι W ρ hinv hinc j ≫ KernelShortExactSequence.qq a ι W ρ hinv hdd hdq j = 0 := by
    intro j
    cases j with
    | zero => exact KernelShortExactSequence.comp_zero ι a _ _ _ _ _ hinc (fun g x => Subtype.ext (hdq 0 g x)) fun x => Subtype.ext (((hPo κ δ).2.1 _).2 ⟨x, rfl⟩)
    | succ j => exact KernelShortExactSequence.comp_zero ι a _ _ _ _ _ (fun g x => rfl) (fun g x => Subtype.ext (hdq (j + 1) g x)) fun x => Subtype.ext x.2
  refine ⟨KernelShortExactSequence.dimensionShiftModule a ι W ρ hinv, fun j => coefficientModule a (ρ j) ι, KernelShortExactSequence.ii a ι W ρ hinv hinc, KernelShortExactSequence.qq a ι W ρ hinv hdd hdq,
    w, rfl, fun j => ?_, fun t j k ht x => hA T Q M 𝒬 ℳ κ δ ι ι' π σ p K W ad u U v W' a a' hP hv hW' ha j (ρ j) (hρ j) t k ht x⟩
  cases j with
  | zero =>
    refine KernelShortExactSequence.function_module_shortExact ι hF a _ _ _ _ _ hinc (fun g x => Subtype.ext (hdq 0 g x)) (w 0) (hPo κ δ).1 (fun y => ?_) (fun z => ?_)
    · rw [← (hPo κ δ).2.1 y]
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    · obtain ⟨y, hy⟩ := ((hPo κ δ).2.2 0 z.1).1 z.2
      exact ⟨y, Subtype.ext hy⟩
  | succ j =>
    refine KernelShortExactSequence.function_module_shortExact ι hF a _ _ _ _ _ (fun g x => rfl) (fun g x => Subtype.ext (hdq (j + 1) g x)) (w (j + 1)) Subtype.val_injective (fun y => ?_) (fun z => ?_)
    · exact ⟨fun h => ⟨⟨y, congrArg Subtype.val h⟩, rfl⟩, fun ⟨x, hx⟩ => Subtype.ext (hx ▸ x.2)⟩
    · obtain ⟨y, hy⟩ := ((hPo κ δ).2.2 (j + 1) z.1).1 z.2
      exact ⟨y, Subtype.ext hy⟩
end PolynomialAcyclicity
end AutomorphicCohomology
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level LocalisationVanishes)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace LatticeVanishingStatements
def KernelCohomologyVanishing : Prop := ∀ (T Q M 𝒬 ℳ κ δ : Type) [CommRing T] [Algebra ℂ T] [Group Q] [Group M] [Group 𝒬] [Group ℳ] [Fintype κ]
  [LinearOrder κ] [Fintype δ] [DecidableEq δ] (ι : Q →* 𝒬) (ι' : M →* ℳ) (π : Q →* M) (σ : M →* Q) (p : 𝒬 →* ℳ) (K : Subgroup 𝒬)
  (W : Q →* Matrix δ δ ℂ) (ad : M →* Matrix κ κ ℝ) u U v (W' : M →* Matrix (Finset κ × δ) (Finset κ × δ) ℂ)
  (a : (Level.triv ℂ K).Act T) (a' : (Level.triv ℂ (K.map p)).Act T), AbPar ι ι' π σ p K W ad u U → PolynomialFormStatements.Split π σ u v →
  (∀ m, W' m = Matrix.kroneckerMap (· * ·) (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam (ad m⁻¹).transpose)) (W (σ m))) →
  (∀ s, a'.op s - MonoidAlgebra.mapDomain p (a.op s) ∈ (Level.triv ℂ (K.map p)).ideal) →
  ∀ j (ρ : Representation ℂ Q (PolynomialFormStatements.PolynomialForms κ δ j)), (∀ g, ρ g = PolynomialFormStatements.act (ad (π g)⁻¹) (v g) (W g) j) →
  ∀ b (x : groupCohomology (Rep.res π.ker.subtype (coefficientModule a ρ ι)) (b + 1)), x = 0
def KernelInvariantsCohomology : Prop := ∀ (T Q M 𝒬 ℳ κ δ : Type) [CommRing T] [Algebra ℂ T] [Group Q] [Group M] [Group 𝒬] [Group ℳ] [Fintype κ]
  [LinearOrder κ] [Fintype δ] [DecidableEq δ] (ι : Q →* 𝒬) (ι' : M →* ℳ) (π : Q →* M) (σ : M →* Q) (p : 𝒬 →* ℳ) (K : Subgroup 𝒬)
  (W : Q →* Matrix δ δ ℂ) (ad : M →* Matrix κ κ ℝ) u U v (W' : M →* Matrix (Finset κ × δ) (Finset κ × δ) ℂ)
  (a : (Level.triv ℂ K).Act T) (a' : (Level.triv ℂ (K.map p)).Act T), AbPar ι ι' π σ p K W ad u U → PolynomialFormStatements.Split π σ u v →
  (∀ m, W' m = Matrix.kroneckerMap (· * ·) (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam (ad m⁻¹).transpose)) (W (σ m))) →
  (∀ s, a'.op s - MonoidAlgebra.mapDomain p (a.op s) ∈ (Level.triv ℂ (K.map p)).ideal) →
  ∀ j (ρ : Representation ℂ Q (PolynomialFormStatements.PolynomialForms κ δ j)), (∀ g, ρ g = PolynomialFormStatements.act (ad (π g)⁻¹) (v g) (W g) j) →
  ∀ (t : T) k, (∀ x : coefficientCohomology a' (matRep W') ι' k, t • x = 0) →
  ∀ x : groupCohomology (ArithmeticGroupCohomology.HochschildSerrePairMaps.cohomologyQuotientRep π.ker (coefficientModule a ρ ι) 0) k, t • x = 0
end LatticeVanishingStatements
end AutomorphicCohomology
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level LocalisationVanishes)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace PolynomialCohomologyVanishing
theorem coh_zero {T Γ : Type} [CommRing T] [Group Γ] (A : Rep T Γ) (h : ∀ v : A.V, v = 0) (c : ℕ)
    (z : groupCohomology A c) : z = 0 := by
  have hA : Limits.IsZero A := (Rep.isZero_iff (M := A)).2 ⟨fun x y => (h x).trans (h y).symm⟩
  have hz : Limits.IsZero (groupCohomology A c) := (groupCohomology.functor T Γ c).map_isZero hA
  exact (ModuleCat.isZero_iff_subsingleton.1 hz).elim _ _
theorem polAc_of (hN : LatticeVanishingStatements.KernelCohomologyVanishing) (hI : LatticeVanishingStatements.KernelInvariantsCohomology) : PolynomialFormStatements.PolAc := by
  intro T Q M 𝒬 ℳ κ δ _ _ _ _ _ _ _ _ _ _ ι ι' π σ p K W ad u U v W' a a' hP hv hW' ha j ρ hρ t k ht x
  obtain ⟨G, h0, hn, hG⟩ := ArithmeticGroupCohomology.HochschildSerrePairMaps.filt π.ker k (coefficientModule a ρ ι)
  have hle : ∀ b, b + 1 ≤ k → G (b + 1) ≤ G b := fun b hb y hy => by
    obtain ⟨R, hR, hR'⟩ := hG b (k - (b + 1)) (by omega)
    obtain ⟨a0, ha0⟩ := hR y hy
    have : a0 = 0 := coh_zero _ (fun w => hN T Q M 𝒬 ℳ κ δ ι ι' π σ p K W ad u U v W' a a' hP hv hW' ha j ρ hρ b w) _ a0
    subst this
    exact hR' y ha0
  have hall : ∀ b, b ≤ k → G b ≤ G 0 := by
    intro b
    induction b with
    | zero => intro _; exact le_rfl
    | succ b ih => intro hb; exact (hle b hb).trans (ih (by omega))
  have hx : x ∈ G 0 := hall k le_rfl (hn ▸ Submodule.mem_top)
  rw [h0] at hx
  obtain ⟨y, rfl⟩ := hx
  rw [← map_smul, hI T Q M 𝒬 ℳ κ δ ι ι' π σ p K W ad u U v W' a a' hP hv hW' ha j ρ hρ t k ht y, map_zero]
end PolynomialCohomologyVanishing
end AutomorphicCohomology
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level LocalisationVanishes)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace OrbitShapiroStatements
def stab {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (g : 𝒢) : Subgroup Γ :=
  K.comap ((MulAut.conj g⁻¹).toMonoidHom.comp ι)
def OrbSh : Prop := ∀ (T Γ 𝒢 N : Type) [CommRing T] [Algebra ℂ T] [Group Γ] [Group 𝒢] [AddCommGroup N] [Module ℂ N]
  (K : Subgroup 𝒢) (a : (Level.triv ℂ K).Act T) (ι : Γ →* 𝒢) (ρ : Representation ℂ Γ N) (b : ℕ),
  (∀ g : 𝒢, ∀ x : groupCohomology (Rep.of (ρ.comp (stab ι K g).subtype)) (b + 1), x = 0) →
  ∀ x : groupCohomology (coefficientModule a ρ ι) (b + 1), x = 0
def LatPol : Prop := ∀ (T Q M 𝒬 ℳ κ δ : Type) [CommRing T] [Algebra ℂ T] [Group Q] [Group M] [Group 𝒬] [Group ℳ] [Fintype κ]
  [LinearOrder κ] [Fintype δ] [DecidableEq δ] (ι : Q →* 𝒬) (ι' : M →* ℳ) (π : Q →* M) (σ : M →* Q) (p : 𝒬 →* ℳ) (K : Subgroup 𝒬)
  (W : Q →* Matrix δ δ ℂ) (ad : M →* Matrix κ κ ℝ) u U v (W' : M →* Matrix (Finset κ × δ) (Finset κ × δ) ℂ)
  (a : (Level.triv ℂ K).Act T) (a' : (Level.triv ℂ (K.map p)).Act T), AbPar ι ι' π σ p K W ad u U → PolynomialFormStatements.Split π σ u v →
  (∀ m, W' m = Matrix.kroneckerMap (· * ·) (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam (ad m⁻¹).transpose)) (W (σ m))) →
  (∀ s, a'.op s - MonoidAlgebra.mapDomain p (a.op s) ∈ (Level.triv ℂ (K.map p)).ideal) →
  ∀ j (ρ : Representation ℂ Q (PolynomialFormStatements.PolynomialForms κ δ j)), (∀ g, ρ g = PolynomialFormStatements.act (ad (π g)⁻¹) (v g) (W g) j) →
  ∀ (g : 𝒬) b (x : groupCohomology (Rep.of ((ρ.comp π.ker.subtype).comp (stab (ι.comp π.ker.subtype) K g).subtype)) (b + 1)),
  x = 0
end OrbitShapiroStatements
end AutomorphicCohomology
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace NormalSubgroupVanishing
theorem nVan_of (hO : OrbitShapiroStatements.OrbSh) (hL : OrbitShapiroStatements.LatPol) : LatticeVanishingStatements.KernelCohomologyVanishing := by
  intro T Q M 𝒬 ℳ κ δ _ _ _ _ _ _ _ _ _ _ ι ι' π σ p K W ad u U v W' a a' hP hv hW' ha j ρ hρ b x
  exact hO T π.ker 𝒬 (PolynomialFormStatements.PolynomialForms κ δ j) K a (ι.comp π.ker.subtype) (ρ.comp π.ker.subtype) b
    (fun g => hL T Q M 𝒬 ℳ κ δ ι ι' π σ p K W ad u U v W' a a' hP hv hW' ha j ρ hρ g b) x
end NormalSubgroupVanishing
end AutomorphicCohomology
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level LocalisationVanishes)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace LatticeIsomorphismStatements
def translatePolynomial {κ : Type} (n : Multiplicative (κ → ℤ)) : MvPolynomial κ ℂ →ₐ[ℂ] MvPolynomial κ ℂ :=
  MvPolynomial.aeval fun i => MvPolynomial.X i - MvPolynomial.C ((Multiplicative.toAdd n i : ℤ) : ℂ)
def TranslationPolynomialAcyclic : Prop := ∀ (κ E : Type) [Fintype κ] [Fintype E],
  (∃ ρ : Representation ℂ (Multiplicative (κ → ℤ)) (E → MvPolynomial κ ℂ), ∀ n φ e, ρ n φ e = translatePolynomial n (φ e)) ∧
  ∀ (ρ : Representation ℂ (Multiplicative (κ → ℤ)) (E → MvPolynomial κ ℂ)), (∀ n φ e, ρ n φ e = translatePolynomial n (φ e)) →
    ∀ b (x : groupCohomology (Rep.of ρ) (b + 1)), x = 0
def LatIso : Prop := ∀ (T Q M 𝒬 ℳ κ δ : Type) [CommRing T] [Algebra ℂ T] [Group Q] [Group M] [Group 𝒬] [Group ℳ] [Fintype κ]
  [LinearOrder κ] [Fintype δ] [DecidableEq δ] (ι : Q →* 𝒬) (ι' : M →* ℳ) (π : Q →* M) (σ : M →* Q) (p : 𝒬 →* ℳ) (K : Subgroup 𝒬)
  (W : Q →* Matrix δ δ ℂ) (ad : M →* Matrix κ κ ℝ) u U v (W' : M →* Matrix (Finset κ × δ) (Finset κ × δ) ℂ)
  (a : (Level.triv ℂ K).Act T) (a' : (Level.triv ℂ (K.map p)).Act T), AbPar ι ι' π σ p K W ad u U → PolynomialFormStatements.Split π σ u v →
  (∀ m, W' m = Matrix.kroneckerMap (· * ·) (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam (ad m⁻¹).transpose)) (W (σ m))) →
  (∀ s, a'.op s - MonoidAlgebra.mapDomain p (a.op s) ∈ (Level.triv ℂ (K.map p)).ideal) →
  ∀ j (ρ : Representation ℂ Q (PolynomialFormStatements.PolynomialForms κ δ j)), (∀ g, ρ g = PolynomialFormStatements.act (ad (π g)⁻¹) (v g) (W g) j) →
  ∀ (g : 𝒬) (ρ' : Representation ℂ (Multiplicative (κ → ℤ)) ({s : Finset κ // s.card = j} × δ → MvPolynomial κ ℂ)),
  (∀ n φ e, ρ' n φ e = translatePolynomial n (φ e)) →
  ∃ (e : OrbitShapiroStatements.stab (ι.comp π.ker.subtype) K g ≃* Multiplicative (κ → ℤ))
    (φ : PolynomialFormStatements.PolynomialForms κ δ j ≃ₗ[ℂ] ({s : Finset κ // s.card = j} × δ → MvPolynomial κ ℂ)),
    ∀ (n : OrbitShapiroStatements.stab (ι.comp π.ker.subtype) K g) x, φ (ρ n.1.1 x) = ρ' (e n) (φ x)
end LatticeIsomorphismStatements
end AutomorphicCohomology
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace LatticePolynomialVanishing
theorem latPol_of (hZ : LatticeIsomorphismStatements.TranslationPolynomialAcyclic) (hI : LatticeIsomorphismStatements.LatIso) : OrbitShapiroStatements.LatPol := by
  intro T Q M 𝒬 ℳ κ δ _ _ _ _ _ _ _ _ _ _ ι ι' π σ p K W ad u U v W' a a' hP hv hW' ha j ρ hρ g b x
  obtain ⟨ρ', hρ'⟩ := (hZ κ ({s : Finset κ // s.card = j} × δ)).1
  obtain ⟨e, φ, hφ⟩ := hI T Q M 𝒬 ℳ κ δ ι ι' π σ p K W ad u U v W' a a' hP hv hW' ha j ρ hρ g ρ' hρ'
  obtain ⟨f⟩ := AutomorphicCohomology.cohIso_holds.1 ℂ _ _ e (Rep.of ((ρ.comp π.ker.subtype).comp (OrbitShapiroStatements.stab (ι.comp π.ker.subtype) K g).subtype))
    (Rep.of ρ') φ (fun n y => hφ n y) (b + 1)
  apply f.injective
  rw [map_zero]
  exact (hZ κ _).2 ρ' hρ' b _
end LatticePolynomialVanishing
end AutomorphicCohomology
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace IntegerLatticeInduction
def eIso (r : ℕ) : Multiplicative (Fin r → ℤ) × Multiplicative ℤ ≃* Multiplicative (Fin (r + 1) → ℤ) where
  toFun x := Multiplicative.ofAdd (Fin.snoc (α := fun _ => ℤ) (Multiplicative.toAdd x.1) (Multiplicative.toAdd x.2))
  invFun f := (Multiplicative.ofAdd (Fin.init (Multiplicative.toAdd f)), Multiplicative.ofAdd (Multiplicative.toAdd f (Fin.last r)))
  left_inv x := by ext <;> simp
  right_inv f := by simp
  map_mul' x y := by
    show Multiplicative.ofAdd _ = Multiplicative.ofAdd (_ + _)
    congr 1
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
def TranslationRepExists : Prop := ∀ (κ E : Type) [Fintype κ] [Fintype E],
  ∃ ρ : Representation ℂ (Multiplicative (κ → ℤ)) (E → MvPolynomial κ ℂ), ∀ n φ e, ρ n φ e = LatticeIsomorphismStatements.translatePolynomial n (φ e)
def IntegerFactorCohomologyReduction : Prop := ∀ (Γ V : Type) [Group Γ] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (Γ × Multiplicative ℤ) V)
  (h : ∀ g, ∀ x ∈ LinearMap.ker (ρ (1, Multiplicative.ofAdd 1) - (1 : Module.End ℂ V)), ρ (g, 1) x ∈ LinearMap.ker (ρ (1, Multiplicative.ofAdd 1) - (1 : Module.End ℂ V))),
  Function.Surjective (ρ (1, Multiplicative.ofAdd 1) - (1 : Module.End ℂ V)) →
  (∀ b (x : groupCohomology (Rep.of (KernelShortExactSequence.subRep (ρ.comp (MonoidHom.inl Γ _)) _ h)) (b + 1)), x = 0) →
  ∀ b (x : groupCohomology (Rep.of ρ) (b + 1)), x = 0
def FinalTranslationSurjective : Prop := ∀ (r : ℕ) (E : Type) [Fintype E]
  (ρ : Representation ℂ (Multiplicative (Fin (r + 1) → ℤ)) (E → MvPolynomial (Fin (r + 1)) ℂ))
  (ρr : Representation ℂ (Multiplicative (Fin r → ℤ)) (E → MvPolynomial (Fin r) ℂ)),
  (∀ n φ e, ρ n φ e = LatticeIsomorphismStatements.translatePolynomial n (φ e)) → (∀ n φ e, ρr n φ e = LatticeIsomorphismStatements.translatePolynomial n (φ e)) →
  Function.Surjective (ρ (eIso r (1, Multiplicative.ofAdd 1)) - (1 : Module.End ℂ (E → MvPolynomial (Fin (r + 1)) ℂ))) ∧
  ∀ (h : ∀ g, ∀ x ∈ LinearMap.ker (ρ (eIso r (1, Multiplicative.ofAdd 1)) - (1 : Module.End ℂ (E → MvPolynomial (Fin (r + 1)) ℂ))),
      ρ (eIso r (g, 1)) x ∈ LinearMap.ker (ρ (eIso r (1, Multiplicative.ofAdd 1)) - (1 : Module.End ℂ (E → MvPolynomial (Fin (r + 1)) ℂ)))),
  ∃ ψ : LinearMap.ker (ρ (eIso r (1, Multiplicative.ofAdd 1)) - (1 : Module.End ℂ (E → MvPolynomial (Fin (r + 1)) ℂ))) ≃ₗ[ℂ] (E → MvPolynomial (Fin r) ℂ),
    ∀ n x, ψ (KernelShortExactSequence.subRep ((ρ.comp (eIso r).toMonoidHom).comp (MonoidHom.inl _ _)) _ h n x) = ρr n (ψ x)
def LatticeVariableRenaming : Prop := ∀ (κ E : Type) [Fintype κ] [Fintype E] (ρ : Representation ℂ (Multiplicative (κ → ℤ)) (E → MvPolynomial κ ℂ))
  (ρ' : Representation ℂ (Multiplicative (Fin (Fintype.card κ) → ℤ)) (E → MvPolynomial (Fin (Fintype.card κ)) ℂ)),
  (∀ n φ e, ρ n φ e = LatticeIsomorphismStatements.translatePolynomial n (φ e)) → (∀ n φ e, ρ' n φ e = LatticeIsomorphismStatements.translatePolynomial n (φ e)) →
  ∃ (e : Multiplicative (κ → ℤ) ≃* Multiplicative (Fin (Fintype.card κ) → ℤ))
    (φ : (E → MvPolynomial κ ℂ) ≃ₗ[ℂ] (E → MvPolynomial (Fin (Fintype.card κ)) ℂ)), ∀ n x, φ (ρ n x) = ρ' (e n) (φ x)
end IntegerLatticeInduction
end AutomorphicCohomology
end
end
section
open CategoryTheory
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace LatticeTranslationAcyclicity
open IntegerLatticeInduction in
theorem zPol_of (hR : TranslationRepExists) (hS : IntegerFactorCohomologyReduction) (hL : FinalTranslationSurjective) (hN : LatticeVariableRenaming) : LatticeIsomorphismStatements.TranslationPolynomialAcyclic := by
  have key : ∀ r (E : Type) [Fintype E] (ρ : Representation ℂ (Multiplicative (Fin r → ℤ)) (E → MvPolynomial (Fin r) ℂ)),
      (∀ n φ e, ρ n φ e = LatticeIsomorphismStatements.translatePolynomial n (φ e)) → ∀ b (x : groupCohomology (Rep.of ρ) (b + 1)), x = 0 := by
    intro r
    induction r with
    | zero =>
      intro E _ ρ hρ b x
      have : Subsingleton (Multiplicative (Fin 0 → ℤ)) := ⟨fun a c => funext fun i => i.elim0⟩
      exact (ModuleCat.isZero_iff_subsingleton.1
        (isZero_groupCohomology_succ_of_subsingleton (Rep.of ρ) b)).elim _ _
    | succ r ih =>
      intro E _ ρ hρ b x
      obtain ⟨ρr, hρr⟩ := hR (Fin r) E
      obtain ⟨hsurj, hK⟩ := hL r E ρ ρr hρ hρr
      have h : ∀ g, ∀ y ∈ LinearMap.ker ((ρ.comp (eIso r).toMonoidHom) (1, Multiplicative.ofAdd 1) - 1),
          (ρ.comp (eIso r).toMonoidHom) (g, 1) y ∈
            LinearMap.ker ((ρ.comp (eIso r).toMonoidHom) (1, Multiplicative.ofAdd 1) - 1) := by
        intro g y hy
        have hy' : (ρ.comp (eIso r).toMonoidHom) (1, Multiplicative.ofAdd 1) y = y := sub_eq_zero.1 hy
        have hc : ((1 : Multiplicative (Fin r → ℤ)), Multiplicative.ofAdd (1 : ℤ)) * (g, 1) = (g, 1) * (1, Multiplicative.ofAdd 1) := by
          ext <;> simp
        show (ρ.comp (eIso r).toMonoidHom) (1, Multiplicative.ofAdd 1) ((ρ.comp (eIso r).toMonoidHom) (g, 1) y) -
          (ρ.comp (eIso r).toMonoidHom) (g, 1) y = 0
        rw [← Module.End.mul_apply, ← map_mul, hc, map_mul, Module.End.mul_apply, hy', sub_self]
      obtain ⟨ψ, hψ⟩ := hK h
      have hsub : ∀ c (y : groupCohomology (Rep.of (KernelShortExactSequence.subRep (((ρ.comp (eIso r).toMonoidHom)).comp
          (MonoidHom.inl _ _)) _ h)) (c + 1)), y = 0 := by
        intro c y
        obtain ⟨f⟩ := AutomorphicCohomology.cohIso_holds.1 ℂ _ _ (MulEquiv.refl _) (Rep.of (KernelShortExactSequence.subRep (((ρ.comp (eIso r).toMonoidHom)).comp
          (MonoidHom.inl _ _)) _ h)) (Rep.of ρr) ψ (fun n z => hψ n z) (c + 1)
        apply f.injective
        rw [map_zero]
        exact ih E ρr hρr c _
      have h2 := hS _ _ (ρ.comp (eIso r).toMonoidHom) h hsurj hsub b
      obtain ⟨f⟩ := AutomorphicCohomology.cohIso_holds.1 ℂ _ _ (eIso r) (Rep.of (ρ.comp (eIso r).toMonoidHom)) (Rep.of ρ)
        (LinearEquiv.refl ℂ _) (fun γ y => rfl) (b + 1)
      rw [← f.apply_symm_apply x, h2 (f.symm x), map_zero]
  intro κ E _ _
  refine ⟨hR κ E, fun ρ hρ b x => ?_⟩
  obtain ⟨ρ', hρ'⟩ := hR (Fin (Fintype.card κ)) E
  obtain ⟨e, φ, hφ⟩ := hN κ E ρ ρ' hρ hρ'
  obtain ⟨f⟩ := AutomorphicCohomology.cohIso_holds.1 ℂ _ _ e (Rep.of ρ) (Rep.of ρ') φ hφ (b + 1)
  apply f.injective
  rw [map_zero]
  exact key _ E ρ' hρ' b _
end LatticeTranslationAcyclicity
end AutomorphicCohomology
end
end
section
open MvPolynomial Matrix
open UnitaryBaseChange (eps)
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace EulerHomotopyPolynomial
open PolynomialScalingEuler PolynomialFormHomotopy PolynomialFormStatements
section pol
variable {κ δ : Type} [Fintype κ] [LinearOrder κ] [Fintype δ] [DecidableEq δ]
def eb (j : ℕ) (φ : PolynomialForms κ δ j) (b : δ) : GradedPolynomialForms κ := fun s => PolynomialFormStatements.ext j φ s b
theorem dP_eq (j : ℕ) (φ : PolynomialForms κ δ j) (P : {s : Finset κ // s.card = j + 1} × δ) : dP j φ P = D (eb j φ P.2) P.1.1 := by
  rw [D_apply]; rfl
theorem extendByDegree_apply (j : ℕ) (φ : PolynomialForms κ δ j) (P : {s : Finset κ // s.card = j} × δ) : eb j φ P.2 P.1.1 = φ P := by
  simp [eb, PolynomialFormStatements.ext, P.1.2]
theorem eb_eq_zero_of_card_ne (j : ℕ) (φ : PolynomialForms κ δ j) (b : δ) (s : Finset κ) (h : s.card ≠ j) : eb j φ b s = 0 := by
  simp [eb, PolynomialFormStatements.ext, h]
theorem eb_zero_eq_zero (j : ℕ) (b : δ) : eb j (0 : PolynomialForms κ δ j) b = 0 := by
  funext s
  by_cases h : s.card = j <;> simp [eb, PolynomialFormStatements.ext, h]
theorem eb_dP_eq_D (j : ℕ) (φ : PolynomialForms κ δ j) (b : δ) : eb (j + 1) (dP j φ) b = D (eb j φ b) := by
  funext s
  by_cases h : s.card = j + 1
  · exact (extendByDegree_apply _ _ (⟨s, h⟩, b)).trans (dP_eq _ _ _)
  · rw [eb_eq_zero_of_card_ne _ _ _ _ h, D_apply]
    symm
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun t _ => ?_
    by_cases e : eps ℂ i s t = 0
    · simp [e]
    · have := UnitaryBaseChange.eps_deg i s t e
      rw [eb_eq_zero_of_card_ne _ _ _ _ (by omega)]
      simp
theorem In_deg (j : ℕ) (c : GradedPolynomialForms κ) (h : ∀ s : Finset κ, s.card ≠ j + 1 → c s = 0) (P : Finset κ) (hP : P.card ≠ j) :
    In (HomotopyWeights c) P = 0 := by
  rw [In_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun t _ => ?_
  by_cases e : eps ℂ i t P = 0
  · simp [e]
  · have := UnitaryBaseChange.eps_deg i t P e
    rw [Hm_apply_eq_sc, h t (by omega)]
    simp
theorem In_deg0 (c : GradedPolynomialForms κ) (h : ∀ s : Finset κ, s.card ≠ 0 → c s = 0) (P : Finset κ) : In (HomotopyWeights c) P = 0 := by
  rw [In_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun t _ => ?_
  by_cases e : eps ℂ i t P = 0
  · simp [e]
  · have := UnitaryBaseChange.eps_deg i t P e
    rw [Hm_apply_eq_sc, h t (by omega)]
    simp
end pol
section fn
variable {S T 𝒢 N : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] [AddCommGroup N] [Module S N]
  {K : Subgroup 𝒢} (a : (Level.triv S K).Act T)
theorem fn_right (F : ArithmeticGroupCohomology.Fn a N) (k : K) (x : 𝒢) : F.val (x * k) = F.val x :=
  (F.2 k x).trans (one_smul S _)
def mkF (E : 𝒢 → N) (h : ∀ (k : K) x, E (x * k) = E x) : ArithmeticGroupCohomology.Fn a N :=
  ⟨E, fun k x => (h k x).trans (one_smul S _).symm⟩
end fn
end EulerHomotopyPolynomial
namespace PolynomialPoincareLemma
open EulerHomotopyPolynomial PolynomialScalingEuler PolynomialFormHomotopy PolynomialFormStatements
theorem polynomialPoincare_holds : PolynomialPoincare := by
  intro κ δ _ _ _ _
  refine ⟨fun v w h => funext fun b => ?_, fun φ => ⟨fun h => ?_, ?_⟩, fun j φ => ⟨fun h => ?_, ?_⟩⟩
  · exact MvPolynomial.C_injective κ ℂ (congrFun h (⟨∅, rfl⟩, b))
  · refine ⟨fun b => coeff 0 (φ (⟨∅, rfl⟩, b)), ?_⟩
    funext P
    obtain ⟨⟨s, hs⟩, b⟩ := P
    obtain rfl : s = ∅ := Finset.card_eq_zero.1 hs
    have hD : D (eb 0 φ b) = 0 := by rw [← eb_dP_eq_D, h, eb_zero_eq_zero]
    have k := key_zero (eb 0 φ b)
    have h0 : eb 0 φ b ∅ = φ (⟨∅, rfl⟩, b) := extendByDegree_apply 0 φ (⟨∅, rfl⟩, b)
    rw [hD, map_zero, map_zero, add_zero] at k
    have k' : D (In (HomotopyWeights (eb 0 φ b))) = 0 := by
      have : In (HomotopyWeights (eb 0 φ b)) = 0 := funext fun P => In_deg0 _ (fun s hs => eb_eq_zero_of_card_ne _ _ _ _ hs) P
      rw [this, map_zero]
    rw [k', h0] at k
    exact (sub_eq_zero.1 k.symm).symm
  · rintro ⟨v, rfl⟩
    funext P
    rw [dP_eq, D_apply]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun t _ => ?_
    by_cases ht : t.card = 0
    · have : eb 0 (incl v) P.2 t = C (v P.2) := extendByDegree_apply 0 (incl v) (⟨t, ht⟩, P.2)
      rw [this, pderiv_C, smul_zero]
    · rw [eb_eq_zero_of_card_ne _ _ _ _ ht, map_zero, smul_zero]
  · refine ⟨fun P => In (HomotopyWeights (eb (j + 1) φ P.2)) P.1.1, ?_⟩
    funext P
    obtain ⟨⟨s, hs⟩, b⟩ := P
    have hψ : eb j (fun P => In (HomotopyWeights (eb (j + 1) φ P.2)) P.1.1) b = In (HomotopyWeights (eb (j + 1) φ b)) := by
      funext t
      by_cases ht : t.card = j
      · exact extendByDegree_apply j _ (⟨t, ht⟩, b)
      · rw [eb_eq_zero_of_card_ne _ _ _ _ ht, In_deg j _ (fun s hs => eb_eq_zero_of_card_ne _ _ _ _ hs) t ht]
    have hD : D (eb (j + 1) φ b) = 0 := by rw [← eb_dP_eq_D, h, eb_zero_eq_zero]
    have k := key_pos (eb (j + 1) φ b) (eb_eq_zero_of_card_ne _ _ _ _ (by simp))
    rw [hD, map_zero, map_zero, add_zero] at k
    rw [dP_eq]
    show D (eb j _ b) s = _
    rw [hψ, k]
    exact extendByDegree_apply (j + 1) φ (⟨s, hs⟩, b)
  · rintro ⟨ψ, rfl⟩
    funext P
    rw [dP_eq, eb_dP_eq_D]
    have := LinearMap.congr_fun (D_sq (κ := κ)) (eb j ψ P.2)
    exact congrFun this P.1.1
theorem fnEx_holds : FnEx := by
  intro S T 𝒢 N N' N'' _ _ _ _ _ _ _ _ _ _ K a f g hf hg hs
  refine ⟨fun F hF => ?_, fun F => ?_⟩
  · exact ⟨mkF a (fun x => Function.invFun f (F.val x)) fun k x => by rw [fn_right a F k x],
      fun x => Function.invFun_eq ((hg _).1 (hF x))⟩
  · exact ⟨mkF a (fun x => Function.surjInv hs (F.val x)) fun k x => by rw [fn_right a F k x],
      fun x => Function.surjInv_eq hs _⟩
end PolynomialPoincareLemma
end AutomorphicCohomology
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace PolynomialFormPullback
section sums
variable {a b c d e N : Type} [Fintype a] [Fintype b] [Fintype c] [Fintype d] [Fintype e] [AddCommMonoid N]
theorem sum_comm_rotate_three (F : a → b → c → N) : ∑ x, ∑ y, ∑ z, F x y z = ∑ z, ∑ x, ∑ y, F x y z :=
  (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans Finset.sum_comm
theorem sum_comm_rotate_four (F : a → b → c → d → N) : ∑ x, ∑ y, ∑ z, ∑ w, F x y z w = ∑ w, ∑ x, ∑ y, ∑ z, F x y z w :=
  (Finset.sum_congr rfl fun x _ => sum_comm_rotate_three (F x)).trans Finset.sum_comm
theorem sum_comm_rotate_five (F : a → b → c → d → e → N) :
    ∑ x, ∑ y, ∑ z, ∑ w, ∑ t, F x y z w t = ∑ t, ∑ x, ∑ y, ∑ z, ∑ w, F x y z w t :=
  (Finset.sum_congr rfl fun x _ => sum_comm_rotate_four (F x)).trans Finset.sum_comm
theorem order5 (F : a → b → c → d → e → N) :
    ∑ x, ∑ y, ∑ z, ∑ w, ∑ t, F x y z w t = ∑ t, ∑ z, ∑ w, ∑ y, ∑ x, F x y z w t := by
  rw [sum_comm_rotate_five]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [sum_comm_rotate_three (fun x y z => ∑ w, F x y z w t)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [sum_comm_rotate_three (fun x y w => F x y z w t)]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_comm
theorem order4 (F : a → b → c → d → N) :
    ∑ x, ∑ y, ∑ z, ∑ w, F x y z w = ∑ z, ∑ w, ∑ y, ∑ x, F x y z w := by
  rw [sum_comm_rotate_three (fun x y z => ∑ w, F x y z w)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [sum_comm_rotate_three (fun x y w => F x y z w)]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_comm
end sums
variable {κ δ : Type} [Fintype κ] [LinearOrder κ] [Fintype δ] [DecidableEq δ]
abbrev PolynomialFormsAllDegrees (κ δ : Type) : Type := Finset κ → δ → MvPolynomial κ ℂ
def actF (A : Matrix κ κ ℝ) (v : κ → ℝ) (Wg : Matrix δ δ ℂ) (f : PolynomialFormsAllDegrees κ δ) : PolynomialFormsAllDegrees κ δ := fun s b =>
  ∑ s', ∑ b', (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam A.transpose) s s' * Wg b b') • PolynomialFormStatements.aff A v (f s' b')
def dF (f : PolynomialFormsAllDegrees κ δ) : PolynomialFormsAllDegrees κ δ := fun s b =>
  ∑ i, ∑ s', UnitaryBaseChange.eps ℂ i s s' • MvPolynomial.pderiv i (f s' b)
theorem ext_inj (j : ℕ) : Function.Injective (PolynomialFormStatements.ext (κ := κ) (δ := δ) j) := by
  intro φ ψ h
  funext P
  obtain ⟨⟨s, hs⟩, b⟩ := P
  have := congrFun (congrFun h s) b
  simpa [PolynomialFormStatements.ext, hs] using this
theorem ext_pos (j : ℕ) (φ : PolynomialFormStatements.PolynomialForms κ δ j) (s : Finset κ) (h : s.card = j) (b : δ) :
    PolynomialFormStatements.ext j φ s b = φ (⟨s, h⟩, b) := dif_pos h
theorem ext_neg (j : ℕ) (φ : PolynomialFormStatements.PolynomialForms κ δ j) (s : Finset κ) (h : s.card ≠ j) (b : δ) :
    PolynomialFormStatements.ext j φ s b = 0 := dif_neg h
theorem sum_sub {N : Type} [AddCommMonoid N] (j : ℕ) (g : Finset κ → N) (hg : ∀ s : Finset κ, s.card ≠ j → g s = 0) :
    ∑ x : {s : Finset κ // s.card = j}, g x.1 = ∑ s, g s := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun s : Finset κ => s.card = j) (by simp) g]
  exact Finset.sum_filter_of_ne fun s _ h => by_contra fun h' => h (hg s h')
theorem cpx_Lam_eq_zero_of_card_ne (A : Matrix κ κ ℝ) (s s' : Finset κ) (h : s.card ≠ s'.card) : LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam A) s s' = 0 := by
  simp [Matrix.map_apply, UnitaryBaseChange.Lam_deg A s s' h]
theorem ext_act (j : ℕ) (A : Matrix κ κ ℝ) (v : κ → ℝ) (Wg : Matrix δ δ ℂ) (φ : PolynomialFormStatements.PolynomialForms κ δ j) :
    PolynomialFormStatements.ext j (PolynomialFormStatements.act A v Wg j φ) = actF A v Wg (PolynomialFormStatements.ext j φ) := by
  funext s b
  by_cases h : s.card = j
  · rw [ext_pos j _ s h b]
    change ∑ P' : {s : Finset κ // s.card = j} × δ, _ = _
    rw [Fintype.sum_prod_type, actF, ← sum_sub j]
    · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b' _ => ?_
      rw [ext_pos j φ x.1 x.2 b']
    · intro s' hs'
      simp [ext_neg j φ s' hs']
  · rw [ext_neg j _ s h b]
    symm
    refine Finset.sum_eq_zero fun s' _ => Finset.sum_eq_zero fun b' _ => ?_
    by_cases h' : s'.card = j
    · rw [cpx_Lam_eq_zero_of_card_ne _ s s' (by omega)]; simp
    · rw [ext_neg j φ s' h' b']; simp
theorem ext_d (j : ℕ) (φ : PolynomialFormStatements.PolynomialForms κ δ j) : PolynomialFormStatements.ext (j + 1) (PolynomialFormStatements.dP j φ) = dF (PolynomialFormStatements.ext j φ) := by
  funext s b
  by_cases h : s.card = j + 1
  · rw [ext_pos (j + 1) _ s h b]; rfl
  · rw [ext_neg (j + 1) _ s h b]
    symm
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun s' _ => ?_
    by_cases h' : s'.card = j
    · have : UnitaryBaseChange.eps ℂ i s s' = 0 := by
        by_contra h0
        exact h (by rw [UnitaryBaseChange.eps_deg i s s' h0, h'])
      rw [this]; simp
    · rw [ext_neg j φ s' h' b]; simp
end PolynomialFormPullback
end AutomorphicCohomology
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace AffinePartialDerivative
open PolynomialFormPullback
variable {κ δ : Type} [Fintype κ] [LinearOrder κ] [Fintype δ] [DecidableEq δ]
theorem pderiv_affine_X (A : Matrix κ κ ℝ) (v : κ → ℝ) (i n : κ) :
    MvPolynomial.pderiv i (PolynomialFormStatements.aff A v (MvPolynomial.X n)) = MvPolynomial.C ((A n i : ℝ) : ℂ) := by
  simp only [PolynomialFormStatements.aff, MvPolynomial.aeval_X, map_sum, Derivation.map_smul, map_sub, MvPolynomial.pderiv_C, sub_zero,
    MvPolynomial.pderiv_X, Pi.single_apply]
  simp [MvPolynomial.smul_eq_C_mul]
theorem pderiv_affine_chain_rule (A : Matrix κ κ ℝ) (v : κ → ℝ) (i : κ) (p : MvPolynomial κ ℂ) :
    MvPolynomial.pderiv i (PolynomialFormStatements.aff A v p) = ∑ l, ((A l i : ℝ) : ℂ) • PolynomialFormStatements.aff A v (MvPolynomial.pderiv l p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have : PolynomialFormStatements.aff A v (MvPolynomial.C c) = MvPolynomial.C c := AlgHom.commutes _ c
    simp [this]
  | add p q hp hq =>
    simp only [map_add, hp, hq, smul_add, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, Derivation.leibniz, hp, pderiv_affine_X]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, MvPolynomial.pderiv_X, smul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single n]
      · simp [MvPolynomial.smul_eq_C_mul, mul_comm]
      · intro l _ hl
        simp [hl.symm]
      · simp
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => mul_smul_comm _ _ _
theorem cpx_Lam_eq_Lam_map (A : Matrix κ κ ℝ) : LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam A) = UnitaryBaseChange.Lam (A.map Complex.ofRealHom) := UnitaryBaseChange.Lam_map Complex.ofRealHom A
theorem L_eps (A : Matrix κ κ ℝ) (l : κ) : LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam A.transpose) * UnitaryBaseChange.eps ℂ l =
    (∑ i, ((A l i : ℝ) : ℂ) • UnitaryBaseChange.eps ℂ i) * LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam A.transpose) := by
  rw [cpx_Lam_eq_Lam_map, UnitaryBaseChange.Lam_eps]
  rfl
theorem d_act (A : Matrix κ κ ℝ) (v : κ → ℝ) (Wg : Matrix δ δ ℂ) (f : PolynomialFormsAllDegrees κ δ) :
    dF (actF A v Wg f) = actF A v Wg (dF f) := by
  funext s b
  simp only [dF, actF, map_sum, Derivation.map_smul, map_smul, pderiv_affine_chain_rule, Finset.smul_sum, smul_smul]
  refine (order5 _).trans (Eq.trans ?_ (order4 _).symm)
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b' _ => ?_
  simp only [← Finset.sum_smul]
  congr 1
  have h := congrFun (congrFun (L_eps A l) s) t
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul] at h
  trans Wg b b' * ∑ x, ∑ i, ((A l i : ℝ) : ℂ) * UnitaryBaseChange.eps ℂ i s x * LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam A.transpose) x t
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · rw [← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
theorem aff_aff (A A' : Matrix κ κ ℝ) (v v' w : κ → ℝ) (h : A.mulVec w = A.mulVec v + v') (p : MvPolynomial κ ℂ) :
    PolynomialFormStatements.aff A v (PolynomialFormStatements.aff A' v' p) = PolynomialFormStatements.aff (A' * A) w p := by
  have key : (PolynomialFormStatements.aff A v).comp (PolynomialFormStatements.aff A' v') = PolynomialFormStatements.aff (A' * A) w := by
    apply MvPolynomial.algHom_ext
    intro i
    have hl : ∀ l, PolynomialFormStatements.aff A v (MvPolynomial.X l) - MvPolynomial.C ((v' l : ℝ) : ℂ) =
        ∑ m, ((A l m : ℝ) : ℂ) • (MvPolynomial.X m - MvPolynomial.C ((w m : ℝ) : ℂ)) := by
      intro l
      have hc : ∑ m, ((A l m : ℝ) : ℂ) * ((w m : ℝ) : ℂ) = ∑ m, ((A l m : ℝ) : ℂ) * ((v m : ℝ) : ℂ) + ((v' l : ℝ) : ℂ) := by
        have := congrFun h l
        simp only [Matrix.mulVec, dotProduct, Pi.add_apply] at this
        exact_mod_cast this
      simp only [PolynomialFormStatements.aff, MvPolynomial.aeval_X, smul_sub, Finset.sum_sub_distrib, MvPolynomial.smul_eq_C_mul,
        ← MvPolynomial.C_mul, ← map_sum, hc, map_add]
      ring
    have hX : PolynomialFormStatements.aff A' v' (MvPolynomial.X i) =
        ∑ l, ((A' i l : ℝ) : ℂ) • (MvPolynomial.X l - MvPolynomial.C ((v' l : ℝ) : ℂ)) := by
      simp only [PolynomialFormStatements.aff, MvPolynomial.aeval_X]
    have hX2 : PolynomialFormStatements.aff (A' * A) w (MvPolynomial.X i) =
        ∑ m, (((A' * A) i m : ℝ) : ℂ) • (MvPolynomial.X m - MvPolynomial.C ((w m : ℝ) : ℂ)) := by
      simp only [PolynomialFormStatements.aff, MvPolynomial.aeval_X]
    have hC : ∀ c, PolynomialFormStatements.aff A v (MvPolynomial.C c) = MvPolynomial.C c := fun c => AlgHom.commutes _ c
    rw [AlgHom.comp_apply, hX, hX2]
    simp only [map_sum, map_smul, map_sub, hC, hl, Finset.smul_sum, smul_smul, Matrix.mul_apply, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.sum_smul]
    exact Finset.sum_comm
  exact DFunLike.congr_fun key p
theorem complexExteriorPower_transpose_mul (A A' : Matrix κ κ ℝ) : LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam (A' * A).transpose) =
    LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam A.transpose) * LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam A'.transpose) := by
  rw [Matrix.transpose_mul, UnitaryBaseChange.Lam_mul]
  exact Matrix.map_mul (f := Complex.ofRealHom)
theorem affineFormAction_comp (A A' : Matrix κ κ ℝ) (v v' w : κ → ℝ) (Wg Wg' : Matrix δ δ ℂ) (h : A.mulVec w = A.mulVec v + v') (f : PolynomialFormsAllDegrees κ δ) :
    actF A v Wg (actF A' v' Wg' f) = actF (A' * A) w (Wg * Wg') f := by
  funext s b
  simp only [actF, map_sum, map_smul, aff_aff A A' v v' w h, Finset.smul_sum, smul_smul]
  refine (sum_comm_rotate_three _).trans (Finset.sum_congr rfl fun t _ => (sum_comm_rotate_three _).trans (Finset.sum_congr rfl fun c _ => ?_))
  rw [complexExteriorPower_transpose_mul, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  ring
theorem aff_one (p : MvPolynomial κ ℂ) : PolynomialFormStatements.aff (1 : Matrix κ κ ℝ) 0 p = p := by
  have key : PolynomialFormStatements.aff (1 : Matrix κ κ ℝ) 0 = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [PolynomialFormStatements.aff, Matrix.one_apply]
  rw [key]; rfl
theorem affineFormAction_one (f : PolynomialFormsAllDegrees κ δ) : actF (1 : Matrix κ κ ℝ) 0 (1 : Matrix δ δ ℂ) f = f := by
  funext s b
  have hL : LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam (1 : Matrix κ κ ℝ).transpose) = 1 := by
    rw [Matrix.transpose_one, UnitaryBaseChange.Lam_one]; exact Matrix.map_one _ (by simp) (by simp)
  simp only [actF, hL, aff_one]
  rw [Finset.sum_eq_single s, Finset.sum_eq_single b]
  · simp
  · intro y _ hy; simp [hy.symm]
  · simp
  · intro x _ hx; simp [hx.symm]
  · simp
end AffinePartialDerivative
end AutomorphicCohomology
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace AffineActionCocycle
section cocycle
variable {Q M 𝒬 ℳ κ δ : Type} [Group Q] [Group M] [Group 𝒬] [Group ℳ] [Fintype κ] [LinearOrder κ] [Fintype δ]
  [DecidableEq δ] {ι : Q →* 𝒬} {ι' : M →* ℳ} {π : Q →* M} {σ : M →* Q} {p : 𝒬 →* ℳ} {K : Subgroup 𝒬}
  {W : Q →* Matrix δ δ ℂ} {ad : M →* Matrix κ κ ℝ} {u : π.ker → κ → ℝ} {U : (κ → ℝ) → Matrix δ δ ℂ} {v : Q → κ → ℝ}
theorem v_one (hP : AbPar ι ι' π σ p K W ad u U) (hS : PolynomialFormStatements.Split π σ u v) : v 1 = 0 := by
  obtain ⟨n, hn, hu⟩ := hS 1
  have h1 : n = 1 := Subtype.ext (by simpa using hn)
  have h0 : u 1 = 0 := by
    have := hP.add 1 1
    simpa using this
  rw [← hu, h1, h0]
theorem v_mul (hP : AbPar ι ι' π σ p K W ad u U) (hS : PolynomialFormStatements.Split π σ u v) (g h : Q) :
    v (g * h) = v g + (ad (π g)).mulVec (v h) := by
  obtain ⟨n, hn, hu⟩ := hS g
  obtain ⟨n', hn', hu'⟩ := hS h
  obtain ⟨n'', hn'', hu''⟩ := hS (g * h)
  have hc := hP.cj (σ (π g)) n' (n⁻¹ * n'') (by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, hn, hn', hn'', map_mul, mul_inv_rev, inv_inv]
    group)
  rw [hP.sec] at hc
  have ha := hP.add n (n⁻¹ * n'')
  rw [mul_inv_cancel_left, hc, hu, hu', hu''] at ha
  exact ha
end cocycle
end AffineActionCocycle
namespace PolynomialFormEquivariance
open PolynomialFormPullback AffinePartialDerivative AffineActionCocycle
theorem polEqv_holds : PolynomialFormStatements.PolEqv := by
  intro κ δ _ _ _ _ A v Wg
  refine ⟨fun j φ => ?_, fun x => ?_⟩
  · apply ext_inj (j + 1)
    rw [ext_d, ext_act, ext_act, ext_d, d_act]
  · funext P
    obtain ⟨⟨s, hs⟩, b⟩ := P
    obtain rfl : s = ∅ := Finset.card_eq_zero.1 hs
    have h := congrFun (congrFun (ext_act 0 A v Wg (PolynomialFormStatements.incl x)) ∅) b
    rw [ext_pos 0 _ ∅ hs b] at h
    rw [h, actF, Finset.sum_eq_single ∅]
    · have hL : LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam A.transpose) ∅ ∅ = 1 := by simp [Matrix.map_apply, UnitaryBaseChange.Lam_empty]
      have hC : ∀ c, PolynomialFormStatements.aff A v (MvPolynomial.C c) = MvPolynomial.C c := fun c => AlgHom.commutes _ c
      simp only [hL, one_mul, ext_pos 0 _ ∅ hs]
      change MvPolynomial.C (Wg.mulVec x b) = ∑ b', Wg b b' • PolynomialFormStatements.aff A v (MvPolynomial.C (x b'))
      simp only [hC, Matrix.mulVec, dotProduct, map_sum, MvPolynomial.smul_eq_C_mul, map_mul]
    · intro s' _ hs'
      refine Finset.sum_eq_zero fun b' _ => ?_
      rw [ext_neg 0 _ s' (by simpa using hs') b']; simp
    · simp
theorem polMul_holds : PolynomialFormStatements.PolMul := by
  intro Q M 𝒬 ℳ κ δ _ _ _ _ _ _ _ _ ι ι' π σ p K W ad u U v hP hS j
  refine ⟨{ toFun := fun g => PolynomialFormStatements.act (ad (π g)⁻¹) (v g) (W g) j, map_one' := ?_, map_mul' := ?_ }, fun g => rfl⟩
  · apply LinearMap.ext
    intro φ
    apply ext_inj j
    simp only [map_one, inv_one, v_one hP hS]
    rw [ext_act, affineFormAction_one]
    rfl
  · intro g h
    apply LinearMap.ext
    intro φ
    apply ext_inj j
    have hA : ad (π (g * h))⁻¹ = ad (π h)⁻¹ * ad (π g)⁻¹ := by simp [mul_inv_rev]
    have hv : (ad (π g)⁻¹).mulVec (v (g * h)) = (ad (π g)⁻¹).mulVec (v g) + v h := by
      rw [v_mul hP hS, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
    rw [Module.End.mul_apply, ext_act, ext_act, ext_act, affineFormAction_comp _ _ _ _ _ _ _ hv, hA, map_mul]
end PolynomialFormEquivariance
end AutomorphicCohomology
end
end
section
open CategoryTheory
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CyclicVanishingStatement
def InfiniteCyclicCohomologyVanishing : Prop := ∀ (T : Type) [CommRing T] (X : Rep T (Multiplicative ℤ)),
  Function.Surjective (X.ρ (Multiplicative.ofAdd 1) - (1 : Module.End T X.V)) → ∀ b (x : groupCohomology X (b + 1)), x = 0
end CyclicVanishingStatement
end AutomorphicCohomology
end
end
section
open CategoryTheory
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace LatticeRankInductionStep
variable {Γ : Type} [Group Γ]
def eN : (MonoidHom.fst Γ (Multiplicative ℤ)).ker ≃* Multiplicative ℤ where
  toFun n := n.1.2
  invFun m := ⟨(1, m), MonoidHom.mem_ker.2 rfl⟩
  left_inv n := Subtype.ext (Prod.ext (MonoidHom.mem_ker.1 n.2).symm rfl)
  right_inv m := rfl
  map_mul' _ _ := rfl
def eQ : (Γ × Multiplicative ℤ) ⧸ (MonoidHom.fst Γ (Multiplicative ℤ)).ker ≃* Γ :=
  QuotientGroup.quotientKerEquivOfSurjective _ fun g => ⟨(g, 1), rfl⟩
theorem groupCohomology_ker_fst_succ_eq_zero (hC : CyclicVanishingStatement.InfiniteCyclicCohomologyVanishing) {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (Γ × Multiplicative ℤ) V)
    (hs : Function.Surjective (ρ (1, Multiplicative.ofAdd 1) - (1 : Module.End ℂ V))) (c : ℕ)
    (y : groupCohomology (Rep.res (MonoidHom.fst Γ (Multiplicative ℤ)).ker.subtype (Rep.of ρ)) (c + 1)) : y = 0 := by
  obtain ⟨f⟩ := AutomorphicCohomology.cohIso_holds.1 ℂ _ _ eN (Rep.res (MonoidHom.fst Γ (Multiplicative ℤ)).ker.subtype (Rep.of ρ))
    (Rep.of (ρ.comp (MonoidHom.inr Γ _))) (LinearEquiv.refl ℂ _) (fun n z => by
      show ρ n.1 z = ρ (1, n.1.2) z
      congr 2
      exact Prod.ext (MonoidHom.mem_ker.1 n.2) rfl) (c + 1)
  apply f.injective
  rw [map_zero]
  exact hC ℂ _ hs c _
open ArithmeticGroupCohomology.HochschildSerrePairMaps in
theorem zStep_of (hC : CyclicVanishingStatement.InfiniteCyclicCohomologyVanishing) : IntegerLatticeInduction.IntegerFactorCohomologyReduction := by
  intro Γ V _ _ _ ρ h hs hsub b x
  set N := (MonoidHom.fst Γ (Multiplicative ℤ)).ker with hN
  have memN : ∀ γ : Γ × Multiplicative ℤ, γ ∈ N ↔ γ.1 = 1 := fun γ => MonoidHom.mem_ker
  have hinv : ∀ y : V, ρ (1, Multiplicative.ofAdd 1) y = y → ∀ m : Multiplicative ℤ, ρ (1, m) y = y := by
    intro y hy m
    let H : Subgroup (Γ × Multiplicative ℤ) :=
      { carrier := {γ | ρ γ y = y}
        mul_mem' := fun {c d} hc hd => by
          show ρ (c * d) y = y
          rw [map_mul, Module.End.mul_apply, show ρ d y = y from hd, show ρ c y = y from hc]
        one_mem' := by show ρ 1 y = y; rw [map_one, Module.End.one_apply]
        inv_mem' := fun {c} hc => by
          show ρ c⁻¹ y = y
          conv_lhs => rw [← show ρ c y = y from hc]
          exact ρ.inv_self_apply c y }
    have hm : ((1 : Γ), m) = ((1 : Γ), Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd m) := by
      ext
      · simp
      · simp [← ofAdd_zsmul]
    rw [hm]
    exact H.zpow_mem (show ρ (1, Multiplicative.ofAdd 1) y = y from hy) _
  let A := Rep.res N.subtype (Rep.of ρ)
  have hl : ∀ z, cohomologyZeroIncl A z ∈ LinearMap.ker (ρ (1, Multiplicative.ofAdd 1) - 1) := fun z => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
    exact rho_cohomologyZeroIncl A z ⟨(1, Multiplicative.ofAdd 1), (memN _).2 rfl⟩
  let ψ := LinearEquiv.ofBijective ((cohomologyZeroIncl A).codRestrict _ hl) ⟨fun z z' hz => by
    apply cohomologyZeroIncl_injective A
    have := congrArg (Subtype.val : LinearMap.ker (ρ (1, Multiplicative.ofAdd 1) - (1 : Module.End ℂ V)) → V) hz
    exact this,
    fun y => by
      obtain ⟨z, hz⟩ := exists_cohomologyZeroIncl_eq_of_invariant A y.1 fun n => by
        have hn : n.1 = (1, n.1.2) := Prod.ext ((memN _).1 n.2) rfl
        show ρ n.1 y.1 = y.1
        rw [hn]
        exact hinv y.1 (by have := y.2; rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at this; exact this) _
      exact ⟨z, Subtype.ext hz⟩⟩
  have hint : ∀ q z, ψ ((cohomologyQuotientRep N (Rep.of ρ) 0).ρ q z) =
      (KernelShortExactSequence.subRep (ρ.comp (MonoidHom.inl Γ (Multiplicative ℤ))) _ h) (eQ q) (ψ z) := by
    intro q z
    induction q using QuotientGroup.induction_on with
    | H γ =>
      apply Subtype.ext
      refine ((inflationRepMap N (Rep.of ρ)).h γ z).trans ?_
      show ρ γ (cohomologyZeroIncl A z) = ρ (γ.1, 1) (cohomologyZeroIncl A z)
      have hγ : γ = (γ.1, 1) * (1, γ.2) := by ext <;> simp
      calc ρ γ (cohomologyZeroIncl A z) = ρ ((γ.1, 1) * (1, γ.2)) (cohomologyZeroIncl A z) := by rw [← hγ]
        _ = ρ (γ.1, 1) (ρ (1, γ.2) (cohomologyZeroIncl A z)) := by rw [map_mul, Module.End.mul_apply]
        _ = ρ (γ.1, 1) (cohomologyZeroIncl A z) := by
          rw [show ρ (1, γ.2) (cohomologyZeroIncl A z) = cohomologyZeroIncl A z from rho_cohomologyZeroIncl A z ⟨(1, γ.2), (memN _).2 rfl⟩]
  have hq : ∀ c (y : groupCohomology (cohomologyQuotientRep N (Rep.of ρ) 0) (c + 1)), y = 0 := by
    intro c y
    obtain ⟨f⟩ := AutomorphicCohomology.cohIso_holds.1 ℂ _ _ eQ (cohomologyQuotientRep N (Rep.of ρ) 0)
      (Rep.of (KernelShortExactSequence.subRep (ρ.comp (MonoidHom.inl Γ _)) _ h)) ψ hint (c + 1)
    apply f.injective
    rw [map_zero]
    exact hsub c _
  obtain ⟨G, h0, hn, hG⟩ := filt N (b + 1) (Rep.of ρ)
  have hle : ∀ c, c + 1 ≤ b + 1 → G (c + 1) ≤ G c := fun c hc y hy => by
    obtain ⟨R, hR, hR'⟩ := hG c (b + 1 - (c + 1)) (by omega)
    obtain ⟨a0, ha0⟩ := hR y hy
    have : a0 = 0 := PolynomialCohomologyVanishing.coh_zero _ (fun w => groupCohomology_ker_fst_succ_eq_zero hC ρ hs c w) _ a0
    subst this
    exact hR' y ha0
  have hall : ∀ c, c ≤ b + 1 → G c ≤ G 0 := by
    intro c
    induction c with
    | zero => intro _; exact le_rfl
    | succ c ih => intro hc; exact (hle c hc).trans (ih (by omega))
  have hx : x ∈ G 0 := hall (b + 1) le_rfl (hn ▸ Submodule.mem_top)
  rw [h0] at hx
  obtain ⟨y, rfl⟩ := hx
  rw [hq b y, map_zero]
end LatticeRankInductionStep
end AutomorphicCohomology
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CyclicShiftSurjective
variable {T : Type} [CommRing T]
abbrev gen : Multiplicative ℤ := Multiplicative.ofAdd 1
theorem gen_zpow (g : Multiplicative ℤ) : gen ^ (Multiplicative.toAdd g) = g := by
  induction g using Multiplicative.rec with
  | _ k => simp [gen, ← ofAdd_zsmul]
theorem cocycle_eq_zero_of_generator {V : Type*} [AddCommGroup V] [Module T V] (ρ : Representation T (Multiplicative ℤ) V)
    (F : Multiplicative ℤ → V) (hF : ∀ g h, F (g * h) = ρ g (F h) + F g) (h1 : F gen = 0) (g : Multiplicative ℤ) : F g = 0 := by
  have h0 : F 1 = 0 := by
    have := hF 1 1
    rw [mul_one, map_one, Module.End.one_apply] at this
    exact left_eq_add.1 this
  rw [← gen_zpow g]
  induction Multiplicative.toAdd g using Int.induction_on with
  | zero => simpa using h0
  | succ k ih => rw [zpow_add_one, hF, h1, map_zero, zero_add, ih]
  | pred k ih =>
    have e : gen ^ (-(k : ℤ) - 1) * gen = gen ^ (-(k : ℤ)) := by rw [← zpow_add_one]; congr 1; ring
    have := hF (gen ^ (-(k : ℤ) - 1)) gen
    rw [e, ih, h1, map_zero, zero_add] at this
    exact this.symm
theorem h1_zero (X : Rep T (Multiplicative ℤ)) (hs : Function.Surjective (X.ρ gen - (1 : Module.End T X.V)))
    (x : groupCohomology X 1) : x = 0 := by
  induction x using H1_induction_on with
  | h z =>
    rw [H1π_eq_zero_iff]
    obtain ⟨m, hm⟩ := hs (z gen)
    refine ⟨m, funext fun g => ?_⟩
    rw [d₀₁_hom_apply]
    have hz := (mem_cocycles₁_iff (A := X) z).1 z.2
    have := cocycle_eq_zero_of_generator X.ρ (fun g => (X.ρ g m - m) - z g) (fun g h => by
      rw [hz, map_mul, Module.End.mul_apply, map_sub, map_sub]; abel) (by
      rw [← hm, LinearMap.sub_apply, Module.End.one_apply, sub_self]) g
    exact sub_eq_zero.1 this
def discretePrimitive {V : Type*} [AddCommGroup V] (H : ℤ → V) : ℤ → V
  | Int.ofNat n => ∑ i ∈ Finset.range n, H i
  | Int.negSucc n => -∑ i ∈ Finset.range (n + 1), H (Int.negSucc i)
theorem discretePrimitive_succ_sub {V : Type*} [AddCommGroup V] (H : ℤ → V) (k : ℤ) : discretePrimitive H (k + 1) - discretePrimitive H k = H k := by
  cases k with
  | ofNat n =>
    show discretePrimitive H (Int.ofNat (n + 1)) - discretePrimitive H (Int.ofNat n) = H n
    simp [discretePrimitive, Finset.sum_range_succ]
  | negSucc n =>
    cases n with
    | zero =>
      show discretePrimitive H (Int.ofNat 0) - discretePrimitive H (Int.negSucc 0) = H (Int.negSucc 0)
      simp [discretePrimitive]
    | succ m =>
      rw [show Int.negSucc (m + 1) + 1 = Int.negSucc m by omega]
      simp only [discretePrimitive]
      rw [Finset.sum_range_succ _ (m + 1)]
      abel
open ArithmeticGroupCohomology.HochschildSerrePairMaps in
theorem coind_onto (X : Rep T (Multiplicative ℤ)) :
    Function.Surjective ((coind1 X).ρ gen - (1 : Module.End T (coind1 X).V)) := fun H => by
  let H' : ℤ → X.V := fun k => (H : Multiplicative ℤ → X.V) (Multiplicative.ofAdd k)
  refine ⟨fun x => discretePrimitive H' (Multiplicative.toAdd x), funext fun x => ?_⟩
  show discretePrimitive H' (Multiplicative.toAdd x + 1) - discretePrimitive H' (Multiplicative.toAdd x) = (H : Multiplicative ℤ → X.V) x
  exact discretePrimitive_succ_sub H' _
open ArithmeticGroupCohomology.HochschildSerrePairMaps in
theorem shift_onto (X : Rep T (Multiplicative ℤ)) :
    Function.Surjective ((shift X).ρ gen - (1 : Module.End T (shift X).V)) := fun y => by
  obtain ⟨h, rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨f, hf⟩ := coind_onto X h
  exact ⟨Submodule.mkQ _ f, by rw [← hf]; rfl⟩
open ArithmeticGroupCohomology.HochschildSerrePairMaps in
theorem zCyc_holds : CyclicVanishingStatement.InfiniteCyclicCohomologyVanishing := by
  intro T _ X hs b
  induction b generalizing X with
  | zero => exact h1_zero X hs
  | succ b ih =>
    intro x
    have hc : (dimensionShiftShortExact X).i.coh (b + 2) x = 0 := groupCohomology_coind_succ_eq_zero X (b + 1) _
    obtain ⟨y, hy⟩ := ((dimensionShiftShortExact X).ex1 (b + 1) x).1 hc
    rw [← hy, ih (shift X) (shift_onto X) y, map_zero]
end CyclicShiftSurjective
end AutomorphicCohomology
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level funRep)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicCohomology
namespace OrbitRestrictionBijection
section orbits
variable {R Γ X : Type} [CommRing R] [Group Γ] [MulAction Γ X]
def restrictToOrbit (M : Rep R Γ) (o : MulAction.orbitRel.Quotient Γ X) : funRep X M ⟶ funRep o.orbit M :=
  Rep.ofHom ⟨LinearMap.funLeft R M.V Subtype.val, fun _ => rfl⟩

theorem restrictToOrbit_bijective (M : Rep R Γ) :
    Function.Bijective fun (f : (funRep X M).V) (o : MulAction.orbitRel.Quotient Γ X) => (restrictToOrbit M o).hom f := by
  constructor
  · intro f f' h
    funext x
    have hx : x ∈ MulAction.orbitRel.Quotient.orbit (Quotient.mk'' x : MulAction.orbitRel.Quotient Γ X) :=
      MulAction.orbitRel.Quotient.mem_orbit.2 rfl
    exact congrFun (congrFun h (Quotient.mk'' x)) ⟨x, hx⟩
  · intro F
    refine ⟨fun x => F (Quotient.mk'' x) ⟨x, MulAction.orbitRel.Quotient.mem_orbit.2 rfl⟩, ?_⟩
    funext o
    funext y
    obtain ⟨y, hy⟩ := y
    have e : (Quotient.mk'' y : MulAction.orbitRel.Quotient Γ X) = o := MulAction.orbitRel.Quotient.mem_orbit.1 hy
    subst e
    rfl

theorem funRep_van (M : Rep R Γ) (j : ℕ)
    (h : ∀ x : X, ∃ P : Subgroup Γ, (∀ γ, γ ∈ P ↔ γ • x = x) ∧
      ∀ y : groupCohomology (Rep.res P.subtype M) j, y = 0) (y : groupCohomology (funRep X M) j) : y = 0 := by
  obtain ⟨E⟩ := cohIso_holds.2.2 R Γ (MulAction.orbitRel.Quotient Γ X) (funRep X M)
    (fun o => funRep o.orbit M) (restrictToOrbit M) (restrictToOrbit_bijective M) j
  apply E.injective
  rw [map_zero]
  refine funext fun (o : MulAction.orbitRel.Quotient Γ X) => ?_
  obtain ⟨x0, hx⟩ := Quotient.mk''_surjective o
  have hx0 : x0 ∈ MulAction.orbitRel.Quotient.orbit o := MulAction.orbitRel.Quotient.mem_orbit.2 hx
  obtain ⟨P, hP, hv⟩ := h x0
  obtain ⟨e, -⟩ := ArithmeticGroupCohomology.shapiroLemma_holds R Γ o.orbit ⟨x0, hx0⟩ P M (fun z => by
      obtain ⟨z, hz⟩ := z
      have h2 : MulAction.orbitRel Γ X |>.r z x0 := by
        have e1 := MulAction.orbitRel.Quotient.mem_orbit.1 hz
        have e2 := MulAction.orbitRel.Quotient.mem_orbit.1 hx0
        exact Quotient.exact (e1.trans e2.symm)
      obtain ⟨γ, hγ⟩ := h2
      exact ⟨γ, Subtype.ext hγ⟩)
    (fun γ => by rw [hP]; exact ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩) j
  exact e.injective ((hv _).trans (map_zero e).symm)
end orbits
section fn
variable {T 𝒢 Γ N : Type} [CommRing T] [Algebra ℂ T] [Group 𝒢] [Group Γ] [AddCommGroup N] [Module ℂ N]
  {K : Subgroup 𝒢} (a : (Level.triv ℂ K).Act T)

theorem fn_right (f : ArithmeticGroupCohomology.Fn a N) (g k : 𝒢) (hk : k ∈ K) : f.val (g * k) = f.val g := by
  refine (f.2 ⟨k, hk⟩ g).trans ?_
  show ((1 : K →* ℂˣ) ⟨k, hk⟩).val • f.val g = f.val g
  simp

def fnEquiv : ArithmeticGroupCohomology.Fn a N ≃+ (𝒢 ⧸ K → N) where
  toFun f x := Quotient.liftOn' x f.val fun g g' h => by
    have h' : g⁻¹ * g' ∈ K := QuotientGroup.leftRel_apply.1 h
    rw [← fn_right a f g _ h', mul_inv_cancel_left]
  invFun F := ⟨fun g => F (g : 𝒢 ⧸ K), fun k g => by
    have : ((g * k.1 : 𝒢) : 𝒢 ⧸ K) = g := (QuotientGroup.mk_mul_of_mem g k.2)
    show F _ = _ • F _
    rw [this]
    simp [Level.triv]⟩
  left_inv f := ArithmeticGroupCohomology.Fn.ext fun g => rfl
  right_inv F := by
    funext x
    induction x using QuotientGroup.induction_on
    rfl
  map_add' f f' := by
    funext x
    induction x using QuotientGroup.induction_on
    rfl
end fn
end OrbitRestrictionBijection
namespace OrbitShapiroLemma
open OrbitRestrictionBijection
theorem orbSh_holds : OrbitShapiroStatements.OrbSh := by
  intro T Γ 𝒢 N _ _ _ _ _ _ K a ι ρ b h x
  let _ : MulAction Γ (𝒢 ⧸ K) := MulAction.compHom _ ι
  have hv : ∀ y : groupCohomology (funRep (𝒢 ⧸ K) (Rep.of ρ)) (b + 1), y = 0 := by
    refine funRep_van (Rep.of ρ) (b + 1) fun x => ?_
    refine ⟨OrbitShapiroStatements.stab ι K (Quotient.out x), fun γ => ?_, h _⟩
    have hx : ((Quotient.out x : 𝒢) : 𝒢 ⧸ K) = x := QuotientGroup.out_eq' x
    generalize Quotient.out x = g at hx ⊢
    subst hx
    show (MulAut.conj g⁻¹) (ι γ) ∈ K ↔ ((ι γ * g : 𝒢) : 𝒢 ⧸ K) = g
    rw [QuotientGroup.eq, MulAut.conj_apply, inv_inv, ← K.inv_mem_iff]
    simp [mul_assoc]
  obtain ⟨E, -⟩ := CocycleAdditiveEquivalence.addEquiv_coh (R := T) (R' := ℂ) (G := Γ) (coefficientModule a ρ ι) (funRep (𝒢 ⧸ K) (Rep.of ρ)) (fnEquiv (T := T) (N := N) a) (fun γ f => by
    funext y
    induction y using QuotientGroup.induction_on with
    | H y =>
      show ρ γ (ArithmeticGroupCohomology.Fn.val (a := a) f ((ι γ)⁻¹ * y)) = ρ γ (ArithmeticGroupCohomology.Fn.val (a := a) f (ι γ⁻¹ * y))
      rw [map_inv]) (b + 1)
  apply E.injective
  rw [map_zero]
  exact hv _
end OrbitShapiroLemma
end AutomorphicCohomology
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace PolynomialRealEvaluation
variable {κ δ : Type} [Fintype κ] [LinearOrder κ] [Fintype δ] [DecidableEq δ]
abbrev ev (y : κ → ℝ) (P : MvPolynomial κ ℂ) : ℂ := MvPolynomial.eval (fun i => ((y i : ℝ) : ℂ)) P
theorem real_ext {p q : MvPolynomial κ ℂ} (h : ∀ y : κ → ℝ, ev y p = ev y q) : p = q := by
  refine MvPolynomial.funext_set (fun _ => Set.range ((↑) : ℝ → ℂ))
    (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective) fun x hx => ?_
  choose y hy using fun i => hx i (Set.mem_univ i)
  have : x = fun i => ((y i : ℝ) : ℂ) := funext fun i => (hy i).symm
  rw [this]; exact h y
theorem line_eval (Ψ : MvPolynomial κ ℂ) (y e : κ → ℝ) (s : ℂ) :
    Polynomial.eval s (MvPolynomial.aeval (fun i => Polynomial.C ((y i : ℝ) : ℂ) + Polynomial.C ((e i : ℝ) : ℂ) * Polynomial.X) Ψ)
      = MvPolynomial.eval (fun i => ((y i : ℝ) : ℂ) + ((e i : ℝ) : ℂ) * s) Ψ := by
  induction Ψ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]
theorem line (Ψ : MvPolynomial κ ℂ) (e : κ → ℝ) (h : ∀ z, ev (z - e) Ψ = ev z Ψ) (y : κ → ℝ) (s : ℝ) :
    ev (y + s • e) Ψ = ev y Ψ := by
  set q : Polynomial ℂ := MvPolynomial.aeval (fun i => Polynomial.C ((y i : ℝ) : ℂ) + Polynomial.C ((e i : ℝ) : ℂ) * Polynomial.X) Ψ with hq
  have h1 : ∀ n : ℕ, ev (y - (n : ℝ) • e) Ψ = ev y Ψ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← ih, ← h (y - (n : ℝ) • e)]
      congr 1
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast; ring
  have h2 : q = Polynomial.C (ev y Ψ) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (f := fun n : ℕ => -(n : ℂ)) fun a b hab => by simpa using hab)
    rintro _ ⟨n, rfl⟩
    simp only [Set.mem_ofPred_eq, Polynomial.eval_C]
    rw [hq, line_eval, ← h1 n]
    show MvPolynomial.eval _ Ψ = MvPolynomial.eval _ Ψ
    congr 2
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast; ring
  have h3 := line_eval Ψ y e (s : ℂ)
  rw [← hq, h2, Polynomial.eval_C] at h3
  rw [h3]
  show MvPolynomial.eval _ Ψ = MvPolynomial.eval _ Ψ
  congr 2
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast; ring
theorem const (b : Module.Basis κ ℝ (κ → ℝ)) (Ψ : MvPolynomial κ ℂ) (h : ∀ i z, ev (z - b i) Ψ = ev z Ψ) (y : κ → ℝ) :
    ev y Ψ = ev 0 Ψ := by
  have h1 : ∀ (S : Finset κ) (c : κ → ℝ) (y : κ → ℝ), ev (y + ∑ i ∈ S, c i • b i) Ψ = ev y Ψ := by
    intro S c
    induction S using Finset.induction_on with
    | empty => intro y; simp
    | insert a S ha ih =>
      intro y
      rw [Finset.sum_insert ha, show y + (c a • b a + ∑ i ∈ S, c i • b i) = (y + ∑ i ∈ S, c i • b i) + c a • b a by abel,
        line Ψ (b a) (h a), ih]
  have := h1 Finset.univ (b.repr y) 0
  rwa [zero_add, b.sum_repr] at this
def neg : MvPolynomial κ ℂ →ₐ[ℂ] MvPolynomial κ ℂ := MvPolynomial.aeval fun i => -MvPolynomial.X i
theorem ev_neg (y : κ → ℝ) (P : MvPolynomial κ ℂ) : ev y (neg P) = ev (-y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [neg, ev]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    simp [neg, ev]
def Phi (Pm : δ → δ → MvPolynomial κ ℂ) (j : ℕ) (c : {s : Finset κ // s.card = j} × δ → ℂ) : PolynomialFormStatements.PolynomialForms κ δ j :=
  fun P => ∑ b, Pm P.2 b * MvPolynomial.C (c (P.1, b))
def ev0 {j : ℕ} (φ : PolynomialFormStatements.PolynomialForms κ δ j) : {s : Finset κ // s.card = j} × δ → ℂ := fun P => ev 0 (φ P)
section
variable {U : (κ → ℝ) → Matrix δ δ ℂ} {Pm : δ → δ → MvPolynomial κ ℂ}
theorem ev_Phi (hP : ∀ y a b, U y a b = ev y (Pm a b)) (j : ℕ) (c) (y : κ → ℝ) (s a) :
    ev y (Phi Pm j c (s, a)) = (U y).mulVec (fun b => c (s, b)) a := by
  simp [Phi, Matrix.mulVec, dotProduct, hP]
theorem per (hP : ∀ y a b, U y a b = ev y (Pm a b)) (hom : ∀ y y', U (y + y') = U y * U y') (h0 : U 0 = 1) {j : ℕ}
    (φ : PolynomialFormStatements.PolynomialForms κ δ j) (b : Module.Basis κ ℝ (κ → ℝ))
    (h : ∀ i z s, (U (b i)).mulVec (fun c => ev (z - b i) (φ (s, c))) = fun c => ev z (φ (s, c))) :
    φ = Phi Pm j (ev0 φ) := by
  funext ⟨s, a⟩
  have hm : ∀ y, U (-y) * U y = 1 := fun y => by rw [← hom, neg_add_cancel, h0]
  have hm' : ∀ y, U y * U (-y) = 1 := fun y => by rw [← hom, add_neg_cancel, h0]
  have key : ∀ a', ∀ z, (U (-z)).mulVec (fun c => ev z (φ (s, c))) a' = ev 0 (φ (s, a')) := by
    intro a' z
    set Ψ : MvPolynomial κ ℂ := ∑ c, neg (Pm a' c) * φ (s, c) with hΨ
    have hv : ∀ z, ev z Ψ = (U (-z)).mulVec (fun c => ev z (φ (s, c))) a' := by
      intro z
      simp [hΨ, Matrix.mulVec, dotProduct, hP, ev_neg]
    have hc := const b Ψ (fun i z => by
      rw [hv, hv, ← h i z s, Matrix.mulVec_mulVec, ← hom]
      congr 3
      abel) z
    rw [← hv, hc, hv]
    simp [h0]
  apply real_ext
  intro y
  rw [ev_Phi hP]
  have : (fun b => ev0 φ (s, b)) = (U (-y)).mulVec (fun c => ev y (φ (s, c))) := funext fun a' => (key a' y).symm
  rw [this, Matrix.mulVec_mulVec, hm', Matrix.one_mulVec]
end
end PolynomialRealEvaluation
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
namespace FunctionModuleMaps
variable {S T 𝒢 Γ N N' : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] [Group Γ] [AddCommGroup N] [Module S N]
  [AddCommGroup N'] [Module S N'] {L : Level S 𝒢}
theorem transl_comp (φ : N →ₗ[S] N') (t : MonoidAlgebra S 𝒢) (f : 𝒢 → N) (g : 𝒢) :
    ArithmeticGroupCohomology.transl N' t (fun y => φ (f y)) g = φ (ArithmeticGroupCohomology.transl N t f g) := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single h c => simp [ArithmeticGroupCohomology.transl_single]
def fnLin (a : L.Act T) (φ : N →ₗ[S] N') : ArithmeticGroupCohomology.Fn a N →ₗ[T] ArithmeticGroupCohomology.Fn a N' where
  toFun F := ⟨fun x => φ (F.val x), fun k g => by
    show φ (F.val _) = _ • φ (F.val _)
    rw [← map_smul]; exact congrArg φ (F.2 k g)⟩
  map_add' F F' := ArithmeticGroupCohomology.Fn.ext fun g => map_add φ _ _
  map_smul' t F := ArithmeticGroupCohomology.Fn.ext fun g => by
    show φ (ArithmeticGroupCohomology.transl N (a.op t) F.val g) = ArithmeticGroupCohomology.transl N' (a.op t) (fun y => φ (F.val y)) g
    exact (transl_comp φ (a.op t) F.val g).symm
theorem fnLin_val (a : L.Act T) (φ : N →ₗ[S] N') (F : ArithmeticGroupCohomology.Fn a N) (x : 𝒢) : (fnLin a φ F).val x = φ (F.val x) := rfl
def fnHom (a : L.Act T) (ι : Γ →* 𝒢) (ρ : Representation S Γ N) (ρ' : Representation S Γ N') (φ : N →ₗ[S] N')
    (hφ : ∀ γ x, φ (ρ γ x) = ρ' γ (φ x)) : coefficientModule a ρ ι ⟶ coefficientModule a ρ' ι :=
  Rep.ofHom { toLinearMap := fnLin a φ, isIntertwining' := fun γ => LinearMap.ext fun F => ArithmeticGroupCohomology.Fn.ext fun g => hφ γ _ }
end FunctionModuleMaps
namespace FunctionModuleMaps
section sc
variable {T Γ : Type} [CommRing T] [Group Γ]
set_option backward.isDefEq.respectTransparency false in
theorem mapSmul (M : Rep T Γ) (f : M ⟶ M) (c : T) (hf : ∀ v, f.hom v = c • v) (n : ℕ) (x : groupCohomology M n) :
    (groupCohomology.map (MonoidHom.id Γ) f n).hom x = c • x := by
  refine groupCohomology_induction_on x (fun z => ?_)
  rw [groupCohomology.π_map_apply, ← map_smul]
  congr 1
  apply (ModuleCat.mono_iff_injective (groupCohomology.iCocycles M n)).1 inferInstance
  rw [map_smul]
  have h := congrArg (fun g => g.hom z) (HomologicalComplex.cyclesMap_i (groupCohomology.cochainsMap (MonoidHom.id Γ) f) n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [h]
  funext g
  simp [hf]
end sc
end FunctionModuleMaps
end AutomorphicCohomology
end
end

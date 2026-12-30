import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.ProductPointApproximation
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.Statements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.LongExactSequences
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.KernelMapStatements
section

noncomputable section
namespace Classicality

theorem nuEx_holds : Classicality.T.NuEx := by
  intro L _ _ m hm
  have hr : Fintype.card (AutomorphicRepresentationsGL.CP L) - 1 = NumberField.Units.rank L := by
    rw [NumberField.Units.rank]; congr 1
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun w => NumberField.IsTotallyComplex.isComplex w)
  rw [hr]
  obtain ⟨d, hd⟩ := Classicality.UnitLatticeFiniteIndex.coords (NumberField.Units.basisModTorsion L)
    (fun x => Additive.ofMul (QuotientGroup.mk x : (NumberField.RingOfIntegers L)ˣ ⧸ NumberField.Units.torsion L))
    rfl (fun x y => rfl) (fun y => QuotientGroup.mk_surjective (Additive.toMul y))
  have hh : 0 < Fintype.card (ClassGroup (NumberField.RingOfIntegers L)) := Fintype.card_pos
  let ν₁ := d.comp (Classicality.UnitSpanElements.um (K := L) (NumberField.RingOfIntegers L))
  let Uo := (Units.map (algebraMap (NumberField.RingOfIntegers L) L : NumberField.RingOfIntegers L →* L)).range
  have hp : ∀ y, y ^ Fintype.card (ClassGroup (NumberField.RingOfIntegers L)) ∈ Uo.map ν₁ := by
    intro y
    obtain ⟨ε, rfl⟩ := hd y
    refine ⟨Units.map (algebraMap (NumberField.RingOfIntegers L) L : NumberField.RingOfIntegers L →* L) ε, ⟨ε, rfl⟩, ?_⟩
    simp only [ν₁, MonoidHom.comp_apply, Classicality.UnitSpanElements.um_apply_unit, map_pow]
  obtain ⟨ν₀, hs, hpow⟩ := Classicality.UnitLatticeFiniteIndex.lat _ _ hh ν₁ Uo hp
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine ⟨ν₀, ν₀.comp Matrix.GeneralLinearGroup.det, fun γ => rfl,
    hs.comp Matrix.GeneralLinearGroup.det_surjective, ?_⟩
  apply Classicality.UnitLatticeFiniteIndex.fin_idx _ _ hh
  intro y
  obtain ⟨u, ⟨ε, rfl⟩, hu⟩ := hpow y
  exact ⟨ε, hu⟩

end Classicality

end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace EliminationNormStatements

def ElimSh : Prop := ∀ (A R Γ 𝒢 σ Y ι κ : Type) [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [MulAction Γ Y] [Fintype ι]
  [Fintype κ] (C E : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (Mn : ℕ) (δ : ι → Rˣ) (Pl : ι → R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y)
  (q : ℕ) (g : R) (a : FiniteCoefficientModule A P.Δ) (t : κ → R) (Z : κ → 𝒢 →₀ Module.End A a.X)
  (βC : κ → (indRep P C a ⟶ indRep P C a)) (βE : κ → (indRep P E a ⟶ indRep P E a)),
  E = VanishingShiftDefs.QuotientByRelations C δ Pl Set.univ → CTv C Mn δ Pl →
  (∀ j < q, ∀ x : ComplexCohomology (cyC (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (indRep P C a)) j, (MvPolynomial.C g : MvPolynomial σ R) • x = 0) →
  (∀ k, IsKer P C a (Z k) (βC k) ∧ IsKer P E a (Z k) (βE k)) →
  KillsInteriorClasses 𝒮 q (∑ k, (MvPolynomial.C (t k) : MvPolynomial σ R) • βC k) →
  KillsInteriorClasses 𝒮 q (∑ k, (MvPolynomial.C (g ^ (q + 1) ^ Fintype.card ι * t k) : MvPolynomial σ R) • βE k)

def NormSh : Prop := ∀ (A R Γ 𝒢 σ Y W κ : Type) [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [MulAction Γ Y] [Group W]
  [Fintype W] [MulSemiringAction W R] [Fintype κ] (E : ModuleCat.{0} A ⥤ Rep.{0} R Γ)
  (D : ModuleCat.{0} A ⥤ Rep.{0} (InvariantRing R W) Γ) (s : W → ∀ X, (E.obj X).V →+ (E.obj X).V) (i : ∀ X, (D.obj X).V →+ (E.obj X).V)
  (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y) (q : ℕ) (c : InvariantRing R W) (a : FiniteCoefficientModule A P.Δ) (t : κ → InvariantRing R W)
  (Z : κ → 𝒢 →₀ Module.End A a.X) (βE : κ → (indRep P E a ⟶ indRep P E a)) (βD : κ → (indRep P D a ⟶ indRep P D a)),
  (∀ w {X₁ X₂ : ModuleCat.{0} A} (f : X₁ ⟶ X₂) v, s w X₂ ((E.map f).hom v) = (E.map f).hom (s w X₁ v)) →
  (∀ w X γ v, s w X ((E.obj X).ρ γ v) = (E.obj X).ρ γ (s w X v)) →
  (∀ w X (r : R) v, s w X (r • v) = (w • r) • s w X v) → (∀ X v, s 1 X v = v) →
  (∀ w w' X v, s w X (s w' X v) = s (w * w') X v) →
  (∀ X, Function.Injective (i X)) → (∀ X v, v ∈ Set.range (i X) ↔ ∃ x, ∑ w, s w X x = v) →
  (∀ {X₁ X₂ : ModuleCat.{0} A} (f : X₁ ⟶ X₂) v, i X₂ ((D.map f).hom v) = (E.map f).hom (i X₁ v)) →
  (∀ X γ v, i X ((D.obj X).ρ γ v) = (E.obj X).ρ γ (i X v)) →
  (∀ X (r : InvariantRing R W) v, i X (r • v) = InvariantRing.val _ W r • i X v) →
  (∀ k, IsKer P E a (Z k) (βE k) ∧ IsKer P D a (Z k) (βD k)) →
  KillsInteriorClasses 𝒮 q (∑ k, (MvPolynomial.C (InvariantRing.val _ W (c * t k)) : MvPolynomial σ R) • βE k) →
  KillsInteriorClasses 𝒮 q (∑ k, (MvPolynomial.C ((Fintype.card W : InvariantRing R W) * c * t k) : MvPolynomial σ (InvariantRing R W)) • βD k)

end EliminationNormStatements
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace KernelCosetAdditivity
section
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) [F.Additive] (M : FiniteCoefficientModule A P.Δ)

theorem inducedMap_add₃ {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (φ ψ : M →ₗ[A] N) (v) :
    fm F (φ + ψ) v = fm F φ v + fm F ψ v := by
  unfold fm; rw [ModuleCat.ofHom_add, F.map_add]; rfl
theorem inducedMap_zero₂ {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (v) :
    fm F (0 : M →ₗ[A] N) v = 0 := by
  unfold fm; rw [ModuleCat.ofHom_zero, F.map_zero]; rfl
theorem inducedMap_mul (φ ψ : Module.End A M.X) (v) : fm F (φ * ψ) v = fm F φ (fm F ψ v) := by
  rw [functorMap_comp₂, Module.End.mul_eq_comp]
def fmEvalAddHom (v : FX P F M) : Module.End A M.X →+ FX P F M where
  toFun φ := fm F φ v
  map_zero' := inducedMap_zero₂ F v
  map_add' φ ψ := inducedMap_add₃ F φ ψ v

theorem kerF_add (Z Z' : 𝒢 →₀ Module.End A M.X) (f : 𝒢 → FX P F M) :
    kernelConvolution P F M (Z + Z') f = kernelConvolution P F M Z f + kernelConvolution P F M Z' f := by
  funext g; unfold kernelConvolution
  rw [Finsupp.sum_add_index' (h := fun x φ => fm F φ (f (g * x))) (fun x => inducedMap_zero₂ F _) (fun x φ ψ => inducedMap_add₃ F φ ψ _)]; rfl
theorem kerF_single (x : 𝒢) (φ : Module.End A M.X) (f : 𝒢 → FX P F M) (g : 𝒢) :
    kernelConvolution P F M (Finsupp.single x φ) f g = fm F φ (f (g * x)) := by
  unfold kernelConvolution; rw [Finsupp.sum_single_index (h := fun x φ => fm F φ (f (g * x))) (inducedMap_zero₂ F _)]
theorem kerF_endConvolution (Z Z' : 𝒢 →₀ Module.End A M.X) (f : 𝒢 → FX P F M) :
    kernelConvolution P F M (endConvolution P M Z Z') f = kernelConvolution P F M Z (kernelConvolution P F M Z' f) := by
  funext g; unfold kernelConvolution endConvolution
  rw [Finsupp.sum_sum_index (h := fun x φ => fm F φ (f (g * x))) (fun x => inducedMap_zero₂ F _) (fun x φ ψ => inducedMap_add₃ F φ ψ _)]
  refine Finsupp.sum_congr fun x _ => ?_
  rw [Finsupp.sum_sum_index (h := fun x φ => fm F φ (f (g * x))) (fun x => inducedMap_zero₂ F _) (fun x φ ψ => inducedMap_add₃ F φ ψ _)]
  have : fm F (Z x) (Z'.sum fun y ψ => fm F ψ (f (g * x * y))) = Z'.sum fun y ψ => fm F (Z x) (fm F ψ (f (g * x * y))) :=
    map_finsuppSum (fm F (Z x)) _ _
  rw [this]
  refine Finsupp.sum_congr fun y _ => ?_
  rw [Finsupp.sum_single_index (h := fun x φ => fm F φ (f (g * x))) (inducedMap_zero₂ F _), inducedMap_mul, mul_assoc]
theorem kerF_kerU_eq_sum (a : σ) (f : 𝒢 → FX P F M) (g : 𝒢) :
    kernelConvolution P F M (uOperatorKernel P M a) f g = ∑ x ∈ P.rep a, fm F (M.act x) (f (g * x)) := by
  unfold kernelConvolution uOperatorKernel
  rw [← Finsupp.sum_finsetSum_index (h := fun x φ => fm F φ (f (g * x))) (fun x => inducedMap_zero₂ F _) (fun x φ ψ => inducedMap_add₃ F φ ψ _)]
  exact Finset.sum_congr rfl fun x _ => Finsupp.sum_single_index (h := fun x φ => fm F φ (f (g * x))) (inducedMap_zero₂ F _)
theorem inducedMap_finsupp_sum (v : FX P F M) (W : 𝒢 →₀ Module.End A M.X) (h : 𝒢 → Module.End A M.X → Module.End A M.X) :
    fm F (W.sum h) v = W.sum fun x φ => fm F (h x φ) v := map_finsuppSum (fmEvalAddHom P F M v) W h
theorem cos_iff (x : 𝒢) (c : 𝒢 ⧸ P.K) : x⁻¹ * c.out ∈ P.K ↔ (QuotientGroup.mk x : 𝒢 ⧸ P.K) = c := by
  rw [← QuotientGroup.eq, QuotientGroup.out_eq']
theorem kerF_eq_sum_cosets (Z : 𝒢 →₀ Module.End A M.X) (f : IndS P F M) (g : 𝒢) (S : Finset (𝒢 ⧸ P.K))
    (hS : ∀ x ∈ Z.support, (QuotientGroup.mk x : 𝒢 ⧸ P.K) ∈ S) :
    kernelConvolution P F M Z f.1 g = ∑ c ∈ S, fm F (cosetKernelSum P M Z c) (f.1 (g * c.out)) := by
  have e1 : ∀ (c : 𝒢 ⧸ P.K) x φ, fm F (if h : x⁻¹ * c.out ∈ P.K then φ * M.act ⟨_, P.le _ h⟩ else 0) (f.1 (g * c.out)) =
      if x⁻¹ * c.out ∈ P.K then fm F φ (f.1 (g * x)) else 0 := by
    intro c x φ; split_ifs with h
    · rw [inducedMap_mul]; congr 1
      have := f.2 _ h (g * x)
      rw [show g * x * (x⁻¹ * c.out) = g * c.out by group] at this
      exact this
    · exact inducedMap_zero₂ F _
  symm
  calc _ = ∑ c ∈ S, Z.sum fun x φ => if x⁻¹ * c.out ∈ P.K then fm F φ (f.1 (g * x)) else 0 := by
        refine Finset.sum_congr rfl fun c _ => ?_
        unfold cosetKernelSum; rw [inducedMap_finsupp_sum]; exact Finsupp.sum_congr fun x _ => e1 c x (Z x)
    _ = Z.sum fun x φ => ∑ c ∈ S, if x⁻¹ * c.out ∈ P.K then fm F φ (f.1 (g * x)) else 0 := by
        unfold Finsupp.sum; exact Finset.sum_comm
    _ = _ := by
        unfold kernelConvolution
        refine Finsupp.sum_congr fun x hx => ?_
        simp_rw [cos_iff P x]
        rw [Finset.sum_ite_eq, if_pos (hS x hx)]
theorem kerF_eq_of_kerEq (Z Z' : 𝒢 →₀ Module.End A M.X) (h : KerEq P M Z Z') (f : IndS P F M) :
    kernelConvolution P F M Z f.1 = kernelConvolution P F M Z' f.1 := by
  funext g
  rw [kerF_eq_sum_cosets P F M Z f g (Z.support.image QuotientGroup.mk ∪ Z'.support.image QuotientGroup.mk)
      (fun x hx => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)),
    kerF_eq_sum_cosets P F M Z' f g (Z.support.image QuotientGroup.mk ∪ Z'.support.image QuotientGroup.mk)
      (fun x hx => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))]
  exact Finset.sum_congr rfl fun c _ => by rw [h c]
end
end KernelCosetAdditivity
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CosetKernelConvolution
section
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ) (M : FiniteCoefficientModule A P.Δ)

theorem kernelCosetSum_add (Z Z' : 𝒢 →₀ Module.End A M.X) (c : 𝒢 ⧸ P.K) : cosetKernelSum P M (Z + Z') c = cosetKernelSum P M Z c + cosetKernelSum P M Z' c := by
  unfold cosetKernelSum
  exact Finsupp.sum_add_index' (fun x => by simp) (fun x φ ψ => by split_ifs <;> simp [add_mul])
theorem kernelCosetSum_zero (c : 𝒢 ⧸ P.K) : cosetKernelSum P M 0 c = 0 := by unfold cosetKernelSum; exact Finsupp.sum_zero_index
theorem kernelCosetSum_single (x : 𝒢) (φ : Module.End A M.X) (c : 𝒢 ⧸ P.K) : cosetKernelSum P M (Finsupp.single x φ) c =
    if h : x⁻¹ * c.out ∈ P.K then φ * M.act ⟨_, P.le _ h⟩ else 0 := by
  unfold cosetKernelSum; exact Finsupp.sum_single_index (by simp)
def cosetKernelAddHom (c : 𝒢 ⧸ P.K) : (𝒢 →₀ Module.End A M.X) →+ Module.End A M.X where
  toFun Z := cosetKernelSum P M Z c
  map_zero' := kernelCosetSum_zero P M c
  map_add' Z Z' := kernelCosetSum_add P M Z Z' c
theorem cosK_endConvolution (Z Z' : 𝒢 →₀ Module.End A M.X) (c : 𝒢 ⧸ P.K) : cosetKernelSum P M (endConvolution P M Z Z') c =
    Z.sum fun x φ => Z'.sum fun y ψ => cosetKernelSum P M (Finsupp.single (x * y) (φ * ψ)) c := by
  unfold endConvolution
  rw [show cosetKernelSum P M _ c = cosetKernelAddHom P M c _ from rfl, map_finsuppSum]
  refine Finsupp.sum_congr fun x _ => ?_
  rw [map_finsuppSum]; rfl
theorem kerU_sum {N : Type} [AddCommMonoid N] (a : σ) (h : 𝒢 → Module.End A M.X → N) (h0 : ∀ x, h x 0 = 0)
    (ha : ∀ x φ ψ, h x (φ + ψ) = h x φ + h x ψ) : (uOperatorKernel P M a).sum h = ∑ x ∈ P.rep a, h x (M.act x) := by
  unfold uOperatorKernel
  rw [← Finsupp.sum_finsetSum_index h0 ha]
  exact Finset.sum_congr rfl fun x _ => Finsupp.sum_single_index (h0 _)
def gV (c : 𝒢 ⧸ P.K) (y : P.Δ) : Module.End A M.X := cosetKernelSum P M (Finsupp.single (y : 𝒢) (M.act y)) c
theorem gV_eq_of_inv_mul_mem (c : 𝒢 ⧸ P.K) (y y' : P.Δ) (h : (y : 𝒢)⁻¹ * y' ∈ P.K) : gV P M c y = gV P M c y' := by
  unfold gV; rw [kernelCosetSum_single, kernelCosetSum_single]
  have iff : (y : 𝒢)⁻¹ * c.out ∈ P.K ↔ (y' : 𝒢)⁻¹ * c.out ∈ P.K := by
    rw [show (y' : 𝒢)⁻¹ * c.out = ((y : 𝒢)⁻¹ * y')⁻¹ * ((y : 𝒢)⁻¹ * c.out) by group,
      Subgroup.mul_mem_cancel_left _ (inv_mem h)]
  by_cases h1 : (y : 𝒢)⁻¹ * c.out ∈ P.K
  · rw [dif_pos h1, dif_pos (iff.1 h1), ← map_mul, ← map_mul]
    congr 1; apply Subtype.ext
    show (y : 𝒢) * ((y : 𝒢)⁻¹ * c.out) = (y' : 𝒢) * ((y' : 𝒢)⁻¹ * c.out); group
  · rw [dif_neg h1, dif_neg (mt iff.2 h1)]
theorem sum_shift (a : σ) (G : P.Δ → Module.End A M.X) (hG : ∀ y y' : P.Δ, (y : 𝒢)⁻¹ * y' ∈ P.K → G y = G y')
    (k : 𝒢) (hk : k ∈ P.K) : ∑ x ∈ P.rep a, G (⟨k, P.le k hk⟩ * x) = ∑ x ∈ P.rep a, G x := by
  have key : ∀ x ∈ P.rep a, ∃! y, y ∈ P.rep a ∧ (y : 𝒢)⁻¹ * (k * x) ∈ P.K := fun x hx => by
    obtain ⟨k₁, h₁, k₂, h₂, e⟩ := P.dc a x hx
    have := P.uniq a (k * k₁) (mul_mem hk h₁)
    refine (existsUnique_congr fun y => and_congr_right fun _ => ?_).1 this
    rw [e, show (y : 𝒢)⁻¹ * (k * (k₁ * P.t a * k₂)) = (y : 𝒢)⁻¹ * (k * k₁ * P.t a) * k₂ by group]
    exact (Subgroup.mul_mem_cancel_right _ h₂).symm
  choose! s hs using fun x hx => (key x hx).exists
  have inj : ∀ x ∈ P.rep a, ∀ x' ∈ P.rep a, s x = s x' → x = x' := fun x hx x' hx' e => by
    obtain ⟨k₁, h₁, k₂, h₂, e₁⟩ := P.dc a x hx
    refine (P.uniq a k₁ h₁).unique ⟨hx, ?_⟩ ⟨hx', ?_⟩
    · rw [e₁, show (k₁ * P.t a * k₂ : 𝒢)⁻¹ * (k₁ * P.t a) = k₂⁻¹ by group]; exact inv_mem h₂
    · have h := mul_mem (inv_mem (hs x' hx').2) (hs x hx).2
      rw [e, show ((s x' : 𝒢)⁻¹ * (k * x'))⁻¹ * ((s x' : 𝒢)⁻¹ * (k * x)) = (x' : 𝒢)⁻¹ * x by group, e₁] at h
      rw [show (x' : 𝒢)⁻¹ * (k₁ * P.t a) = (x' : 𝒢)⁻¹ * (k₁ * P.t a * k₂) * k₂⁻¹ by group]
      exact mul_mem h (inv_mem h₂)
  refine Finset.sum_bij (fun x _ => s x) (fun x hx => (hs x hx).1) inj
    (fun y hy => Finset.surj_on_of_inj_on_of_card_le (fun x _ => s x) (fun x hx => (hs x hx).1)
      (fun x x' hx hx' e => inj x hx x' hx' e) le_rfl y hy |>.imp fun x ⟨hx, e⟩ => ⟨hx, e.symm⟩) fun x hx => ?_
  apply hG
  have := inv_mem (hs x hx).2
  rw [show ((s x : 𝒢)⁻¹ * (k * x))⁻¹ = (k * x : 𝒢)⁻¹ * s x by group] at this
  exact this
theorem kernelCosetSum_kerU (a : σ) (c : 𝒢 ⧸ P.K) : cosetKernelSum P M (uOperatorKernel P M a) c = ∑ x ∈ P.rep a, gV P M c x := by
  unfold uOperatorKernel; rw [show cosetKernelSum P M _ c = cosetKernelAddHom P M c _ from rfl, map_sum]; rfl
theorem kernelCosetSum_endConvolution_kerU (b a : σ) (c : 𝒢 ⧸ P.K) : cosetKernelSum P M (endConvolution P M (uOperatorKernel P M b) (uOperatorKernel P M a)) c =
    ∑ x ∈ P.rep b, ∑ y ∈ P.rep a, gV P M c (x * y) := by
  rw [cosK_endConvolution, kerU_sum P M b (fun x φ => (uOperatorKernel P M a).sum fun y ψ => cosetKernelSum P M (Finsupp.single (x * y) (φ * ψ)) c)
    (fun x => by simp [kernelCosetSum_zero]) (fun x φ ψ => by simp [add_mul, kernelCosetSum_add, Finsupp.sum_add])]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [kerU_sum P M a (fun y ψ => cosetKernelSum P M (Finsupp.single ((x : 𝒢) * y) (M.act x * ψ)) c)
    (fun y => by simp [kernelCosetSum_zero]) (fun y φ ψ => by simp [mul_add, kernelCosetSum_add])]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold gV; rw [map_mul]; rfl
theorem isCommutingHeckeKernel_kerU (a : σ) : IsCommutingHeckeKernel P M (uOperatorKernel P M a) := by
  refine ⟨fun k hk c => ?_, fun b c => ?_⟩
  · rw [kernelCosetSum_kerU, cosK_endConvolution, Finsupp.sum_single_index (by simp [kernelCosetSum_zero]),
      kerU_sum P M a (fun y ψ => cosetKernelSum P M (Finsupp.single (k * y) (M.act ⟨k, P.le k hk⟩ * ψ)) c)
        (fun y => by simp [kernelCosetSum_zero]) (fun y φ ψ => by simp [mul_add, kernelCosetSum_add])]
    rw [← sum_shift P M a (gV P M c) (gV_eq_of_inv_mul_mem P M c) k hk]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold gV; rw [map_mul]; rfl
  · rw [kernelCosetSum_endConvolution_kerU, kernelCosetSum_endConvolution_kerU]
    have hp : ∀ a b : σ, ∑ x ∈ P.rep b, ∑ y ∈ P.rep a, gV P M c (x * y) = ∑ z : P.rep b × P.rep a, gV P M c (z.1 * z.2) :=
      fun a b => by
        rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort (P.rep b)]
        exact Finset.sum_congr rfl fun x _ => (Finset.sum_coe_sort (P.rep a) _).symm
    rw [hp, hp]
    obtain ⟨e, he⟩ := P.comm b a
    exact Fintype.sum_equiv e _ _ fun z => gV_eq_of_inv_mul_mem P M c _ _ (he z)
end
end CosetKernelConvolution
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace InducedOperatorKernel
open KernelCosetAdditivity
section
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) [F.Additive] (M : FiniteCoefficientModule A P.Δ)

theorem indU_eq_kerF_kerU (a : σ) (f : IndS P F M) : (indU P F M a f).1 = kernelConvolution P F M (uOperatorKernel P M a) f.1 :=
  funext fun g => (kerF_kerU_eq_sum P F M a f.1 g).symm
def kernelOperator (Z : 𝒢 →₀ Module.End A M.X) (hZ : IsCommutingHeckeKernel P M Z) : IndS P F M →ₗ[R] IndS P F M where
  toFun f := ⟨kernelConvolution P F M Z f.1, fun k hk g => by
    rw [← kerF_single P F M k (M.act ⟨k, P.le k hk⟩) (kernelConvolution P F M Z f.1) g, ← kerF_endConvolution, kerF_eq_of_kerEq P F M _ _ (hZ.1 k hk) f]⟩
  map_add' f f' := Subtype.ext (funext fun g => by
    simp only [kernelConvolution, Submodule.coe_add, Pi.add_apply, map_add, Finsupp.sum_add])
  map_smul' c f := Subtype.ext (funext fun g => by
    simp only [kernelConvolution, Submodule.coe_smul, Pi.smul_apply, map_smul, Finsupp.smul_sum, RingHom.id_apply])
theorem kernelOperator_indU_comm (Z : 𝒢 →₀ Module.End A M.X) (hZ : IsCommutingHeckeKernel P M Z) (a : σ) (f : IndS P F M) :
    kernelOperator P F M Z hZ (indU P F M a f) = indU P F M a (kernelOperator P F M Z hZ f) := by
  apply Subtype.ext
  rw [indU_eq_kerF_kerU]
  show kernelConvolution P F M Z (indU P F M a f).1 = kernelConvolution P F M (uOperatorKernel P M a) (kernelConvolution P F M Z f.1)
  rw [indU_eq_kerF_kerU, ← kerF_endConvolution, ← kerF_endConvolution]
  exact kerF_eq_of_kerEq P F M _ _ (fun c => (hZ.2 a c).symm) f
omit [F.Additive] in
theorem kerF_equivariant (Z : 𝒢 →₀ Module.End A M.X) (γ : Γ) (f : 𝒢 → FX P F M) (g : 𝒢) :
    kernelConvolution P F M Z (fun g => (F.obj (ModuleCat.of A M.X)).ρ γ (f (P.ι γ⁻¹ * g))) g =
      (F.obj (ModuleCat.of A M.X)).ρ γ (kernelConvolution P F M Z f (P.ι γ⁻¹ * g)) := by
  unfold kernelConvolution
  rw [map_finsuppSum]
  exact Finsupp.sum_congr fun x _ => by rw [functorMap_rho, mul_assoc]
def kernelRepHom (Z : 𝒢 →₀ Module.End A M.X) (hZ : IsCommutingHeckeKernel P M Z) : indRep P F M ⟶ indRep P F M :=
  Rep.ofHom ⟨indLin (kernelOperator P F M Z hZ) (kernelOperator_indU_comm P F M Z hZ),
    fun γ => LinearMap.ext fun f => Subtype.ext (funext fun g => kerF_equivariant P F M Z γ f.1 g)⟩
theorem kernelRepHom_isKer (Z : 𝒢 →₀ Module.End A M.X) (hZ : IsCommutingHeckeKernel P M Z) : IsKer P F M Z (kernelRepHom P F M Z hZ) := fun f => rfl
end
end InducedOperatorKernel
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace AdjoinedOperatorTower
open AdjoinedEvaluationRep
section
variable {S Γ ι : Type} [CommRing S] [Group Γ]
def trHom {N N' : Rep.{0} S Γ} (u : ι → (N ⟶ N)) (hu : ∀ a b, u a ≫ u b = u b ≫ u a) (u' : ι → (N' ⟶ N'))
    (hu' : ∀ a b, u' a ≫ u' b = u' b ≫ u' a) (f : N ⟶ N') (hf : ∀ a, u a ≫ f = f ≫ u' a) :
    aRep N u hu ⟶ aRep N' u' hu' :=
  Rep.ofHom ⟨{ toFun := fun v => (f.hom : N.V → N'.V) v
               map_add' := fun v w => map_add f.hom v w
               map_smul' := fun p v => evalCommuting_natural (uE N u) (commute_uE N u hu) (uE N' u') (commute_uE N' u' hu') f.hom.toLinearMap
                 (fun a v => (congrArg (fun g : N ⟶ N' => g.hom v) (hf a) : _)) p v },
    fun γ => LinearMap.ext fun v => Rep.hom_comm_apply f γ v⟩
variable {R : ℕ → Type} [∀ n, CommRing (R n)]
def adjoinOperatorsTower (𝒩 : RepTower R Γ) (Z : ι → ∀ n i, 𝒩.N n i ⟶ 𝒩.N n i) (hc : ∀ a b n i, Z a n i ≫ Z b n i = Z b n i ≫ Z a n i)
    (ht : ∀ a n i i' (h : i ≤ i'), Z a n i' ≫ 𝒩.tr n h = 𝒩.tr n h ≫ Z a n i) : RepTower (fun n => MvPolynomial ι (R n)) Γ where
  N n i := aRep (𝒩.N n i) (fun a => Z a n i) fun a b => hc a b n i
  tr n i i' h := trHom _ _ _ _ (𝒩.tr n h) fun a => ht a n i i' h
  tr_id n i v := 𝒩.tr_id n i v
  tr_tr n _ _ _ h h' v := 𝒩.tr_tr n h h' v
def idE (N : Rep.{0} S Γ) (u : ι → (N ⟶ N)) (hu : ∀ a b, u a ≫ u b = u b ≫ u a) : (aRep N u hu).V ≃+ N.V where
  toFun v := v
  invFun v := v
  left_inv v := rfl
  right_inv v := rfl
  map_add' v w := rfl
theorem adjEx : AdjoinVariableDefs.AdjEx := by
  intro R _ Γ ι _ 𝒩 Z hc ht
  refine ⟨adjoinOperatorsTower 𝒩 Z hc ht, fun n i => idE _ _ _, ⟨fun n i γ x => rfl, fun n i r x => ?_, fun n i a x => ?_,
    fun n i i' h x => rfl⟩⟩
  · exact evalCommuting_C (uE (𝒩.N n i) fun a => Z a n i) (commute_uE _ _ fun a b => hc a b n i) r (show (𝒩.N n i).V from x)
  · exact congrArg (fun f : Module.End (R n) (𝒩.N n i).V => f x) (evalCommuting_X (R := R n) (uE (𝒩.N n i) fun a => Z a n i) (commute_uE _ _ fun a b => hc a b n i) a)
end
end AdjoinedOperatorTower
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace InteriorAdjoinAssembly
open AdjoinVariableDefs
theorem intAdj_of (hEx : AdjEx) (hTw : AdjTw) (hPt : AdjPt) : T.IntAdj := by
  intro hLaw hIP hCI hFQ l _ E h R _ U Γ Y ι _ _ _ α 𝒩 𝒮 Z θ g j y hE0 hZc hZt hB1 hB2 hNil hFin hy hKil hZ
  obtain ⟨𝒩', e, hA⟩ := hEx R Γ ι 𝒩 Z hZc hZt
  obtain ⟨tw, hrg⟩ := hTw hLaw R U Γ Y ι 𝒩 Z 𝒩' e hA
  obtain ⟨b1, -, k1, -, -⟩ := tw IntegralDuality.InvariantDownwardFamily.all 𝒮
  obtain ⟨b2, n2, -, f2, kl2⟩ := tw IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp
  have cone := (hLaw (fun n => MvPolynomial ι (R n)) U).2.2.2.2.1
  have : ∃ x ∈ LinearMap.range (((𝒩.int 𝒮).cone θ).lm U (j + 1)), ∀ b, b • x = 0 → y b = 0 := by
    by_contra hc
    push_neg at hc
    refine hZ fun x => ?_
    obtain ⟨b, hb0, hb⟩ := hc x.1 x.2
    exact ⟨b, hb, Subtype.ext hb0⟩
  obtain ⟨x, hx, hxy⟩ := this
  obtain ⟨x', hx', hxx⟩ := hrg 𝒮 θ (j + 1) x hx
  obtain ⟨y', hy1, hy2, hy3⟩ := hPt hFQ l E h (∀ n, R n) (∀ n, MvPolynomial ι (R n))
    (((𝒩'.cy (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp).cone (levelwiseConstants R ι θ)).L U (j + 1)) α (levelwiseConstants R ι) y x' hE0
    (f2 _ α l θ (j + 1) hFin) hy fun b hb => hxy b (hxx b hb)
  refine ⟨𝒩', e, y', hA, hy1, hy2, fun b hb => hy3 b (kl2 b hb _ _ x'), fun K => ?_⟩
  have hz : ¬ ZeroAt (RingHom.ker y') (LinearMap.range (((𝒩'.int 𝒮).cone (levelwiseConstants R ι θ)).lm U (j + 1))) := fun hz => by
    obtain ⟨b, hb, hb0⟩ := hz ⟨x', hx'⟩
    exact hb (hy3 b (congrArg Subtype.val hb0))
  obtain ⟨i, xx, hxx1, hxx2⟩ := hIP l E h (fun n => MvPolynomial ι (R n)) U ((levelwiseConstants R ι).comp α)
    ((𝒩'.cy IntegralDuality.InvariantDownwardFamily.all 𝒮).cone (levelwiseConstants R ι θ)) ((𝒩'.cy (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp).cone (levelwiseConstants R ι θ))
    ((𝒩'.int 𝒮).cone (levelwiseConstants R ι θ)) (j + 1) y' hE0 ((cone _ _).1 (b1 hB1)) ((cone _ _).1 (b2 hB2)) tendsto_id
    (fun x hx => (cone _ _).2.2.2.1 _ (n2 _ (hNil x hx))) (f2 _ α l θ (j + 1) hFin)
    ⟨fun c => (hy1 _).trans (hy.con c), hy2⟩ hz K
  refine ⟨i, xx, ?_, hxx2⟩
  filter_upwards [hxx1, k1 (j + 1) g hKil i] with n h1 h2
  exact ⟨fun b hb => h1.1 _ (hCI (fun n => MvPolynomial ι (R n)) (𝒩'.cy IntegralDuality.InvariantDownwardFamily.all 𝒮)
    (𝒩'.cy (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp) (𝒩'.int 𝒮) (levelwiseConstants R ι θ) j i n (MvPolynomial.C (g n)) b h2
    fun v => hb _ ⟨v, rfl⟩), h1.2⟩
end InteriorAdjoinAssembly
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
theorem kerLaw_holds : Classicality.T.KerLaw := by
  intro A R Γ 𝒢 σ _ _ _ _ P F _ M
  refine ⟨fun Z hZ => ⟨InducedOperatorKernel.kernelRepHom P F M Z hZ, InducedOperatorKernel.kernelRepHom_isKer P F M Z hZ⟩,
    fun Z Z' β β' hβ hβ' => ⟨fun hE => ?_, fun f => ?_, fun f => ?_⟩, fun a => ⟨CosetKernelConvolution.isCommutingHeckeKernel_kerU P M a, fun β hβ x => ?_⟩⟩
  · exact Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f => Subtype.ext
      ((hβ f).trans ((KernelCosetAdditivity.kerF_eq_of_kerEq P F M Z Z' hE f).trans (hβ' f).symm))))
  · exact (hβ _).trans ((congrArg (kernelConvolution P F M Z) (hβ' f)).trans (KernelCosetAdditivity.kerF_endConvolution P F M Z Z' f.1).symm)
  · exact (congrArg₂ (· + ·) (hβ f) (hβ' f)).trans (KernelCosetAdditivity.kerF_add P F M Z Z' f.1).symm
  · have e : (MvPolynomial.X a : MvPolynomial σ R) • x = (indU P F M a x : Ind P F M) := by
      show indA P F M (MvPolynomial.X a) x = _; rw [indA_X]
    rw [e]
    exact Subtype.ext ((hβ x).trans (InducedOperatorKernel.indU_eq_kerF_kerU P F M a x).symm)
theorem intAdj_holds (hTw : AdjoinVariableDefs.AdjTw) (hPt : AdjoinVariableDefs.AdjPt) : Classicality.T.IntAdj :=
  InteriorAdjoinAssembly.intAdj_of AdjoinedOperatorTower.adjEx hTw hPt
end Classicality
end
end

import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs

open CategoryTheory Classicality ChangeOfWeight
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace CochainCohomologyIso
variable {T : Type} [CommRing T]

def hIso (S : ShortComplex (ModuleCat.{0} T)) (g : S.X₂ →ₗ[T] S.X₃) (B : Submodule T S.X₂) (hg : S.g.hom = g)
    (hB : LinearMap.range S.f.hom = B) : S.homology ≃ₗ[T] (LinearMap.ker g ⧸ B.submoduleOf (LinearMap.ker g)) := by
  subst hg hB
  refine S.moduleCatHomologyIso.toLinearEquiv.trans (Submodule.quotEquivOfEq _ _ ?_)
  ext y
  simp only [LinearMap.mem_range, Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨x, rfl⟩
  · rintro ⟨x, hx⟩; exact ⟨x, Subtype.ext hx⟩

variable {Γ Y : Type} [Group Γ] [MulAction Γ Y]

theorem cyD (𝒜 ℬ : InvariantDownwardFamily Γ Y) (N : Rep.{0} T Γ) (j : ℕ) :
    (EquivariantCochainComplex 𝒜.fr ℬ.fr N).d j (j + 1) = ModuleCat.ofHom (dCo 𝒜.fr ℬ.fr N j) :=
  CochainComplex.of_d (fun n => ModuleCat.of T (coch 𝒜.fr ℬ.fr N n)) (fun n => ModuleCat.ofHom (dCo 𝒜.fr ℬ.fr N n)) j
theorem complexShape_up_prev_zero : (ComplexShape.up ℕ).prev 0 = 0 := CochainComplex.prev_nat_zero
theorem d00 (𝒜 ℬ : InvariantDownwardFamily Γ Y) (N : Rep.{0} T Γ) : LinearMap.range ((EquivariantCochainComplex 𝒜.fr ℬ.fr N).sc' 0 0 1).f.hom = ⊥ := by
  show LinearMap.range ((EquivariantCochainComplex 𝒜.fr ℬ.fr N).d 0 0).hom = ⊥
  rw [HomologicalComplex.shape _ _ _ (by simp)]; simp
theorem g0 (𝒜 ℬ : InvariantDownwardFamily Γ Y) (N : Rep.{0} T Γ) (k : ℕ) :
    ((EquivariantCochainComplex 𝒜.fr ℬ.fr N).sc' k (k + 1) (k + 2)).g.hom = (cyC 𝒜 ℬ N).d (k + 1) := by
  show ((EquivariantCochainComplex 𝒜.fr ℬ.fr N).d (k + 1) (k + 1 + 1)).hom = _
  rw [cyD]; rfl
theorem f0 (𝒜 ℬ : InvariantDownwardFamily Γ Y) (N : Rep.{0} T Γ) (k : ℕ) :
    LinearMap.range ((EquivariantCochainComplex 𝒜.fr ℬ.fr N).sc' k (k + 1) (k + 2)).f.hom = (cyC 𝒜 ℬ N).B (k + 1) := by
  show LinearMap.range ((EquivariantCochainComplex 𝒜.fr ℬ.fr N).d k (k + 1)).hom = _
  rw [cyD]; rfl
theorem gz (𝒜 ℬ : InvariantDownwardFamily Γ Y) (N : Rep.{0} T Γ) :
    ((EquivariantCochainComplex 𝒜.fr ℬ.fr N).sc' 0 0 1).g.hom = (cyC 𝒜 ℬ N).d 0 := by
  show ((EquivariantCochainComplex 𝒜.fr ℬ.fr N).d 0 (0 + 1)).hom = _
  rw [cyD]; rfl
theorem fz (𝒜 ℬ : InvariantDownwardFamily Γ Y) (N : Rep.{0} T Γ) :
    LinearMap.range ((EquivariantCochainComplex 𝒜.fr ℬ.fr N).sc' 0 0 1).f.hom = (cyC 𝒜 ℬ N).B 0 := by
  rw [d00]; rfl

def hc0 (𝒜 ℬ : InvariantDownwardFamily Γ Y) (N : Rep.{0} T Γ) : Hrel 𝒜 ℬ N 0 ≃ₗ[T] ComplexCohomology (cyC 𝒜 ℬ N) 0 :=
  ((EquivariantCochainComplex 𝒜.fr ℬ.fr N).homologyIsoSc' 0 0 1 complexShape_up_prev_zero (by simp)).toLinearEquiv.trans (hIso _ _ _ (gz 𝒜 ℬ N) (fz 𝒜 ℬ N))
def hcS (𝒜 ℬ : InvariantDownwardFamily Γ Y) (N : Rep.{0} T Γ) (k : ℕ) : Hrel 𝒜 ℬ N (k + 1) ≃ₗ[T] ComplexCohomology (cyC 𝒜 ℬ N) (k + 1) :=
  ((EquivariantCochainComplex 𝒜.fr ℬ.fr N).homologyIsoSc' k (k + 1) (k + 2) (by simp) (by simp)).toLinearEquiv.trans
    (hIso _ _ _ (g0 𝒜 ℬ N k) (f0 𝒜 ℬ N k))

end CochainCohomologyIso

def hcRel {T Γ Y : Type} [CommRing T] [Group Γ] [MulAction Γ Y] (𝒜 ℬ : InvariantDownwardFamily Γ Y) (N : Rep.{0} T Γ) :
    ∀ j, ComplexCohomology (cyC 𝒜 ℬ N) j ≃ₗ[T] Hrel 𝒜 ℬ N j
  | 0 => (CochainCohomologyIso.hc0 𝒜 ℬ N).symm
  | k + 1 => (CochainCohomologyIso.hcS 𝒜 ℬ N k).symm

end IntegralDuality

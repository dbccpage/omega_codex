import Gln.GaussianModel.Ramanujan.Module.Large.Hypercohomology
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

noncomputable section
namespace RamanujanBound.Axes
open CategoryTheory Limits Function Pairing

section
variable {A : Type*} [Category A] [Abelian A] {R : Type} [Ring R]

structure Delta (P : ShortComplex A → Prop) (F F' : A ⥤ ModuleCat.{0} R) where
  δ {S} : P S → (F.obj S.X₃ ⟶ F'.obj S.X₁)
  exact₁ {S} (h : P S) : Exact (δ h) (F'.map S.f)
  exact₂ {S} : P S → Exact (F.map S.f) (F.map S.g)
  exact₃ {S} (h : P S) : Exact (F.map S.g) (δ h)
  natural {S S'} (h : P S) (h' : P S') (φ : S ⟶ S') : δ h ≫ F'.map φ.τ₁ = F.map φ.τ₃ ≫ δ h'

structure Nearly (P : ObjectProperty A) (S : ShortComplex A) : Prop where
  ker : P (kernel S.f)
  exact : S.Exact
  epi : Epi S.g

namespace Delta

theorem ladder {X Y Z X' Y' Z' : ModuleCat.{0} R} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} (h : Exact f g) (a : X ≅ X') (b : Y ≅ Y')
    (c : Z ≅ Z') (w : a.hom ≫ f' = f ≫ b.hom) (w' : b.hom ≫ g' = g ≫ c.hom) : Exact f' g' :=
  .of_ladder_linearEquiv_of_exact (e₁ := a.toLinearEquiv) (e₂ := b.toLinearEquiv) (e₃ := c.toLinearEquiv) (f₁₂ := f.hom) (f₂₃ := g.hom)
    congr(($w).hom) congr(($w').hom) h

variable {F F' T T' : A ⥤ ModuleCat.{0} R}

def ofIso {P : ShortComplex A → Prop} (D : Delta P F F') (e : F ≅ T) (e' : F' ≅ T') : Delta P T T' where
  δ h := e.inv.app _ ≫ D.δ h ≫ e'.hom.app _
  exact₁ h := ladder (D.exact₁ h) (e.app _) (e'.app _) (e'.app _) (by simp) (by simp)
  exact₂ h := ladder (D.exact₂ h) (e.app _) (e.app _) (e.app _) (by simp) (by simp)
  exact₃ h := ladder (D.exact₃ h) (e.app _) (e.app _) (e'.app _) (by simp) (by simp)
  natural h h' φ := by
    simp only [Category.assoc, ← e'.hom.naturality, e.inv.naturality_assoc]
    rw [reassoc_of% D.natural h h' φ]

theorem short {P : ObjectProperty A} {S} (h : Nearly P S) : (ShortComplex.mk S.iCycles S.g S.iCycles_g).ShortExact :=
  .mk' (ShortComplex.exact_of_f_is_kernel _ S.cyclesIsKernel) (inferInstanceAs (Mono S.iCycles)) h.epi

theorem isoMod {P : ObjectProperty A} [P.IsSerreClass] {S} (h : Nearly P S) : P.isoModSerre S.toCycles :=
  have := h.exact.epi_toCycles
  ⟨P.prop_of_mono (kernel.lift S.f (kernel.ι S.toCycles) (by rw [← S.toCycles_i, kernel.condition_assoc, zero_comp])) h.ker, P.epiModSerre_of_epi _⟩

def nearly {P : ObjectProperty A} [P.IsSerreClass] (D : Delta (·.ShortExact) F F') (i : P.isoModSerre.IsInvertedBy F)
    (i' : P.isoModSerre.IsInvertedBy F') : Delta (Nearly P) F F' where
  δ {S} h := haveI := i' _ (isoMod h); (D.δ (short h) :) ≫ inv (F'.map S.toCycles)
  exact₁ {S} h := have := i' _ (isoMod h)
    ladder (D.exact₁ (short h)) (.refl _) (asIso (F'.map S.toCycles)).symm (.refl _) (by simp) (by simp [← F'.map_comp])
  exact₂ {S} h := have := i _ (isoMod h)
    ladder (D.exact₂ (short h)) (asIso (F.map S.toCycles)).symm (.refl _) (.refl _) (by simp [← F.map_comp]) (by simp)
  exact₃ {S} h := have := i' _ (isoMod h)
    ladder (D.exact₃ (short h)) (.refl _) (.refl _) (asIso (F'.map S.toCycles)).symm (by simp) (by simp)
  natural {S S'} h h' φ := by
    have := i' _ (isoMod h)
    have := i' _ (isoMod h')
    have w : D.δ (short h) ≫ F'.map (ShortComplex.cyclesMap φ) = F.map φ.τ₃ ≫ (D.δ (short h') :) :=
      D.natural (short h) (short h') ⟨ShortComplex.cyclesMap φ, φ.τ₂, φ.τ₃, ShortComplex.cyclesMap_i φ, φ.comm₂₃⟩
    rw [← reassoc_of% w, Category.assoc]
    congr 1
    rw [IsIso.inv_comp_eq, ← F'.map_comp_assoc, ShortComplex.toCycles_naturality]
    simp

end Delta
end

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {r : ℕ} (𝔸 : Axes 𝒜 r) (R : Type) [Ring R]

abbrev ModuleCohomology (a : G) (j : ℤ) : GrMod 𝒜 (ModuleCat.{0} R) ⥤ ModuleCat.{0} R := HomologicalComplex.single _ (.up ℤ) 0 ⋙ 𝔸.ComplexHypercohomology R a j

attribute [local instance] HasDerivedCategory.standard in
open DerivedCategory in
theorem nonempty_delta (a : G) {j j' : ℤ} (e : j + 1 = j') : Nonempty (Delta (Nearly (𝔸.torsion R)) (𝔸.ModuleCohomology R a j) (𝔸.ModuleCohomology R a j')) := by
  let s := HomologicalComplex.single (GrMod 𝒜 (ModuleCat.{0} R)) (.up ℤ) 0
  let Φ := ((𝔸.sat R).F ⋙ derivedGradedPart 𝒜 R a).mapTriangle
  have t {S : ShortComplex _} (h : S.ShortExact) := ((𝔸.sat R).F ⋙ derivedGradedPart 𝒜 R a).map_distinguished _ (triangleOfSES_distinguished (h.map_of_exact s))
  have ex {S : ShortComplex (ModuleCat.{0} R)} (h : S.Exact) : Exact S.f S.g := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 h
  have i j : (𝔸.torsion R).isoModSerre.IsInvertedBy (𝔸.ModuleCohomology R a j) := fun M N f h => 𝔸.isIso_HC (Serre.isoMod_of_terms fun n => by
    obtain rfl | z := eq_or_ne n 0
    · exact ((𝔸.torsion R).isoModSerre.arrow_mk_iso_iff (Arrow.isoOfNatIso (HomologicalComplex.singleCompEvalIsoSelf _ (.up ℤ) 0) (.mk f))).2 h
    · have := (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M n z).isIso (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 N n z) ((s.map f).f n)
      exact ObjectProperty.isoModSerre_of_isIso _ _) a j
  refine ⟨.nearly (.ofIso ?_ (s.isoWhiskerLeft (𝔸.HypercohomologyIso R a j).symm) (s.isoWhiskerLeft (𝔸.HypercohomologyIso R a j').symm)) (i j) (i j')⟩
  exact ⟨fun h => HomologySequence.δ (Φ.obj (triangleOfSES (h.map_of_exact s))) j j' e, fun h => ex (HomologySequence.exact₁ _ (t h) j j' e),
    fun h => ex (HomologySequence.exact₂ _ (t h) j), fun h => ex (HomologySequence.exact₃ _ (t h) j j' e), fun h h' φ =>
    ((homologyFunctor _ 0).homologySequenceδ_naturality (Φ.map (triangleOfSES.map (h.map_of_exact s) (h'.map_of_exact s) (s.mapShortComplex.map φ))) j j' e).symm⟩

variable {𝔸 R} {M N : GrMod 𝒜 (ModuleCat.{0} R)} {ι : Type} [Fintype ι] {a : G}

theorem good_biproduct {L : ι → GrMod 𝒜 (ModuleCat.{0} R)} [HasBiproduct L] (h : ∀ i, 𝔸.Good (L i) a) : 𝔸.Good (⨁ L) a := fun j => by
  have key {F T : GrMod 𝒜 (ModuleCat.{0} R) ⥤ ModuleCat.{0} R} [F.Additive] [T.Additive] (τ : F ⟶ T) (_ : ∀ i, IsIso (τ.app (L i))) : IsIso (τ.app (⨁ L)) := by
    have t (F : GrMod 𝒜 (ModuleCat.{0} R) ⥤ ModuleCat.{0} R) [F.Additive] : ∑ i, F.map (biproduct.π L i) ≫ F.map (biproduct.ι L i) = 𝟙 _ := by
      simp only [← F.map_comp, ← F.map_sum, biproduct.total, F.map_id]
    refine ⟨∑ i, T.map (biproduct.π L i) ≫ inv (τ.app (L i)) ≫ F.map (biproduct.ι L i), ?_, ?_⟩
    · simp only [Preadditive.comp_sum, ← τ.naturality_assoc, IsIso.hom_inv_id_assoc, t]
    · simp [Preadditive.sum_comp, t]
  exact key ((HomologicalComplex.single _ (.up ℤ) 0).whiskerLeft (𝔸.toH R a j)) fun i => h i j

theorem good_of_inverts (y : Form 𝒜) (irr : ∃ n : ℕ, y.x ^ n ∈ Ideal.span (.range 𝔸.x)) (h : Inverts y.g y.x M) (a) : 𝔸.Good M a :=
  𝔸.saturated_of_inverts y.cen y.mem irr (fun n b c e => by
    obtain rfl | z := eq_or_ne n 0
    · exact h b c e
    · have := GrMod.isZero_iff.1 (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M n z)
      exact (this b).isIso (this c) _) a

attribute [local instance] Abelian.hasFiniteBiproducts

variable (y : ι → Form 𝒜)

abbrev hull (M : GrMod 𝒜 (ModuleCat.{0} R)) : ShortComplex (GrMod 𝒜 (ModuleCat.{0} R)) :=
  .mk _ _ (cokernel.condition (biproduct.lift fun i => (y i).toAway M))

theorem exists_hullMap (f : M ⟶ N) : ∃ φ : hull y M ⟶ hull y N, φ.τ₁ = f :=
  have w : (hull y M).f ≫ biproduct.map (fun i => ((y i).away R).map f) = f ≫ (hull y N).f := biproduct.hom_ext _ _ (by simp)
  ⟨⟨f, _, cokernel.map _ _ _ _ w, w.symm, (cokernel.π_desc ..).symm⟩, rfl⟩

theorem hull_ker {m : Tot M} (h : Tot.map (hull y M).f m = 0) (i) : ∃ n : ℕ, (y i).x ^ n • m = 0 := (y i).toAway_eq_zero.1 <| by
  rw [← biproduct.lift_π (fun i => (y i).toAway M) i, Tot.map_comp, LinearMap.comp_apply, h, map_zero]

theorem nearly_hull (h : 𝔸.NoZero (.range fun i => (y i).x)) (M) : Nearly (𝔸.torsion R) (hull y M) :=
  ⟨fun i => nilp_of_mem (Set.forall_mem_range.2 fun j => (y j).central)
    (Set.forall_mem_range.2 fun j => nilp_kernel _ fun _ z => hull_ker y z j) (h i).choose_spec,
    ShortComplex.exact_cokernel _, inferInstance⟩

end RamanujanBound.Axes

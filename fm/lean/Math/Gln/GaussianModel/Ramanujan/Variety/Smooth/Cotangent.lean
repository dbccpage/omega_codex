import Gln.GaussianModel.Ramanujan.Variety.Smooth.FlatOn
import Gln.GaussianModel.Ramanujan.Variety.Smooth.LaurentChart
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.Basic
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.GradedPieces

noncomputable section
namespace RamanujanBound.Variety
open KaehlerDifferential CategoryTheory
variable {k : Type} [CommRing k] (X : Variety k)

theorem exists_derivation_of_forms {N : Type} [AddCommGroup N] [Module X.A N] [Module k N] [IsScalarTower k X.A N] (u : X.G → X.A →ₗ[k] N)
    (H : ∀ g h, ∀ a ∈ X.deg g, ∀ b ∈ X.deg h, u (g + h) (a * b) = a • u h b + b • u g a) :
    ∃ δ : Derivation k X.A N, ∀ g, ∀ a ∈ X.deg g, δ a = u g a := by
  let v := DirectSum.toModule k _ N (fun g => u g ∘ₗ (X.deg g).subtype) ∘ₗ (DirectSum.decomposeLinearEquiv X.deg).toLinearMap
  have e (g a) (h : a ∈ X.deg g) : v a = u g a :=
    (congrArg (DirectSum.toModule k _ N _) (DirectSum.decompose_of_mem X.deg h)).trans (DirectSum.toModule_lof ..)
  refine ⟨.mk' v fun a b => ?_, e⟩
  refine X.O.induction (fun g a ha => ?_) (fun a c ha hc => by simp only [add_mul, map_add, ha, hc]; module) a
  refine X.O.induction (fun h b hb => ?_) (fun b c hb hc => by simp only [mul_add, map_add, hb, hc]; module) b
  rw [e _ _ ha, e _ _ hb, e _ _ (X.mul_mem ha hb rfl), H g h a ha b hb]

def differentialDeg (l : X.G) : Submodule k Ω[X.A⁄k] := .span k {w | ∃ g h, ∃ a ∈ X.deg g, ∃ b ∈ X.deg h, g + h = l ∧ a • D k X.A b = w}

private def copies : X.Parts fun _ => Ω[X.A⁄k] where
  act _ := (Algebra.lsmul k k Ω[X.A⁄k] (A := X.A)).toLinearMap ∘ₗ Submodule.subtype _
  one_act v := one_smul X.A v
  mul_act _ _ a b v := mul_smul a.1 b.1 v

theorem isInternal_differentialDeg : DirectSum.IsInternal X.differentialDeg := by
  have act {g h l a} (ha : a ∈ X.deg g) (e : g + h = l) (w) : a • X.copies.of h w = X.copies.of l (a • w) := X.copies.smul_of e ha w
  obtain ⟨δ, hδ⟩ := X.exists_derivation_of_forms (fun g => X.copies.of g ∘ₗ (D k X.A).toLinearMap) fun g h a ha b hb => by
    simp [act ha rfl, act hb (add_comm h g)]
  refine isInternal_of_proj (top_unique fun w _ => ?_) fun l =>
    ⟨(X.copies.component l).toAddMonoidHom.comp δ.liftKaehlerDifferential.toAddMonoidHom, fun n w m => ?_⟩
  · obtain ⟨c, rfl⟩ := KaehlerDifferential.linearCombination_surjective k X.A w
    refine Submodule.finsuppSum_mem _ _ _ _ fun b _ => ?_
    refine X.O.induction (P := fun a : X.A => a • D k X.A b ∈ _) (fun g a ha => ?_) (fun _ _ a b => by rw [add_smul]; exact add_mem a b) (c b)
    refine X.O.induction (fun h b hb => ?_) (fun _ _ a b => by rw [map_add, smul_add]; exact add_mem a b) b
    exact Submodule.mem_iSup_of_mem (g + h) (Submodule.subset_span ⟨g, h, a, ha, b, hb, rfl, rfl⟩)
  · have : δ.liftKaehlerDifferential w = X.copies.of n w := LinearMap.eqOn_span (f := δ.liftKaehlerDifferential.restrictScalars k) (by
      rintro _ ⟨g, h, a, ha, b, hb, e, rfl⟩
      simp [hδ h b hb, act ha e]) m
    refine (congrArg (X.copies.component l) this).trans ((DirectSum.component.of k ..).trans ?_)
    simp

abbrev differentials : X.Mod where
  carrier := Ω[X.A⁄k]
  deg := X.differentialDeg
  internal := X.isInternal_differentialDeg
  smul_mem {l n c _} hc m := Submodule.span_le (p := (X.differentialDeg (l + n)).comap (Algebra.lsmul k k _ c)) |>.2 (by
    rintro _ ⟨g, h, a, ha, b, hb, rfl, rfl⟩
    exact Submodule.subset_span ⟨l + g, h, c * a, X.mul_mem hc ha, b, hb, add_assoc .., mul_smul ..⟩) m

theorem D_mem {g : X.G} {a : X.A} (h : a ∈ X.deg g) : D k X.A a ∈ X.differentials.deg g :=
  Submodule.subset_span ⟨0, g, 1, X.one_mem, a, h, zero_add g, one_smul ..⟩

theorem exists_eulerField (χ : X.G →+ ℤ) : ∃ u : X.differentials ⟶ X.O, ∀ g, ∀ a ∈ X.deg g, u.hom (D k X.A a) = χ g * a := by
  obtain ⟨δ, hδ⟩ := X.exists_derivation_of_forms (fun g => χ g • LinearMap.id) fun g h a _ b _ => by simp; ring
  refine ⟨⟨δ.liftKaehlerDifferential, fun {l _} m => Submodule.span_le (p := (X.deg l).comap (δ.liftKaehlerDifferential.restrictScalars k)) |>.2 ?_ m⟩,
    fun g a h => by simp [hδ g a h]⟩
  rintro _ ⟨g, h, a, ha, b, hb, e, rfl⟩
  simpa [hδ h b hb] using X.mul_mem ha (zsmul_mem hb (χ h)) e

def eulerField (χ : X.G →+ ℤ) : X.differentials ⟶ X.O := (X.exists_eulerField χ).choose

theorem eulerField_D (χ : X.G →+ ℤ) {g : X.G} {a : X.A} (h : a ∈ X.deg g) : (X.eulerField χ).hom (D k X.A a) = χ g * a :=
  (X.exists_eulerField χ).choose_spec g a h

abbrev cotangent : X.Mod := X.differentials.sub (⨅ χ, (X.eulerField χ).hom.ker)

variable {X} {I : Ideal X.A}

theorem SmoothAlong.flatOn_differentials (h : X.SmoothAlong I) : X.FlatOn (X.zeros I) X.differentials := fun x hx =>
  have := h x hx
  .of_linearEquiv ((IsLocalizedModule.iso x.ideal.primeCompl (map k k X.A x.Ring)).extendScalarsOfIsLocalization x.ideal.primeCompl x.Ring)

variable [X.Projective] {ι : Type} [Fintype ι]

theorem surjOn_eulerField (γ : Module.Basis ι ℤ X.G) (S : Set X.Point) :
    X.SurjOn S (LinearMap.pi fun j => (X.eulerField (γ.coord j).toAddMonoidHom).hom) := by
  classical
  refine surjOn_iff.2 fun x _ c => ?_
  obtain ⟨h, P⟩ := Projective.exists_polarises (X := X)
  obtain ⟨n, H, b, hb, nb⟩ := ((Filter.eventually_all.2 fun j => P.ample x (γ j)).and (P.ample x 0)).exists
  choose a ha na using H
  choose t ht using fun j => Finset.dvd_prod_of_mem a (Finset.mem_univ j)
  refine ⟨b * ∏ j, a j, x.isPrime.mul_notMem nb (x.ideal.primeCompl.prod_mem fun j _ => na j),
    ∑ j, (t j * c j) • (b • D k X.A (a j) - a j • D k X.A b), funext fun i => ?_⟩
  have (j : ι) : (X.eulerField (γ.coord i).toAddMonoidHom).hom (b • D k X.A (a j) - a j • D k X.A b) = if j = i then b * a j else 0 := by
    rw [map_sub, map_smul, map_smul, X.eulerField_D _ (ha j), X.eulerField_D _ hb]
    split_ifs with e <;> simp [e] <;> ring
  rw [LinearMap.pi_apply, map_sum, Finset.sum_congr rfl fun j _ => by rw [map_smul, this]]
  simp [ht i]; ring

theorem SmoothAlong.flatOn_cotangent (h : X.SmoothAlong I) : X.FlatOn (X.zeros I) X.cotangent := by
  have : Module.Finite ℤ X.G := Module.Finite.iff_addGroup_fg.2 inferInstance
  let γ := Module.finBasis ℤ X.G
  refine (h.flatOn_differentials.ker flatOn_of_flat (surjOn_eulerField γ _)).of_equiv (.ofEq _ _ ?_)
  rw [LinearMap.ker_pi]
  refine le_antisymm (le_iInf fun χ w m => ?_) (le_iInf fun j => iInf_le _ _)
  have : (X.eulerField χ).hom = ∑ j, χ (γ j) • (X.eulerField (γ.coord j).toAddMonoidHom).hom := by
    refine LinearMap.ext_on_range (span_range_derivation k X.A) (X.O.induction (fun g a ha => ?_) fun _ _ a b => by rw [map_add, map_add, map_add, a, b])
    rw [LinearMap.sum_apply, Finset.sum_congr rfl fun j _ => by rw [LinearMap.smul_apply, X.eulerField_D _ ha], X.eulerField_D _ ha]
    conv_lhs => rw [← γ.sum_repr g, map_sum]
    simp [Finset.mul_sum, mul_comm, mul_assoc]
  rw [LinearMap.mem_ker, this, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun j _ => by rw [LinearMap.smul_apply, LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 m j), smul_zero]

end RamanujanBound.Variety

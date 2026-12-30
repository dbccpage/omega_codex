import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.VariableIdeals
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.TorsionAndRegularity
section

open ChangeOfWeight CategoryTheory Filter
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace PatchedFunctorValues
open KernelOperatorConvolution HeckeOperatorOnCochains
section
variable {A R Γ 𝒢 σ Y : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [MulAction Γ Y] {P : HeckeMonoidDatum Γ 𝒢 σ}
  {F : ModuleCat.{0} A ⥤ Rep.{0} R Γ} (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) {M : FiniteCoefficientModule A P.Δ} {j : ℕ}

theorem cochain_ext (v w : (cyC 𝒜 ℬ (indRep P F M)).X j)
    (h : ∀ y, 𝒜.fr.mem (Set.range y) → ∀ g, (v.1 y).1 g = (w.1 y).1 g) : v = w :=
  Subtype.ext (funext fun y => by
    by_cases hy : 𝒜.fr.mem (Set.range y)
    · exact Subtype.ext (funext (h y hy))
    · rw [(v : IntegralDuality.coch 𝒜.fr ℬ.fr _ j).2.2 y (Or.inl hy), (w : IntegralDuality.coch 𝒜.fr ℬ.fr _ j).2.2 y (Or.inl hy)])

theorem val_add (u u' : (cyC 𝒜 ℬ (indRep P F M)).X j) (y) (g : 𝒢) :
    ((u + u').1 y).1 g = (u.1 y).1 g + (u'.1 y).1 g := rfl

theorem val_C (r : R) (u : (cyC 𝒜 ℬ (indRep P F M)).X j) (y) (g : 𝒢) :
    (((MvPolynomial.C r : MvPolynomial σ R) • u).1 y).1 g = r • (u.1 y).1 g := PermutationSumKernel.C_smul (P := P) F r (u.1 y) g

theorem val_X (t : σ) (u : (cyC 𝒜 ℬ (indRep P F M)).X j) (y) :
    ((MvPolynomial.X t : MvPolynomial σ R) • u).1 y = indU P F M t (u.1 y) := by
  show indA P F M (MvPolynomial.X t) (u.1 y) = _
  rw [indA_X]

theorem ind_C (r : R) (f : Ind P F M) :
    @id (IndS P F M) ((MvPolynomial.C r : MvPolynomial σ R) • f : Ind P F M) = r • @id (IndS P F M) f :=
  Subtype.ext (funext fun g => PermutationSumKernel.C_smul (P := P) F r f g)

theorem val_map {b : FiniteCoefficientModule A P.Δ} (φ : FiniteCoefficientModule.Hom M b) (v : (cyC 𝒜 ℬ (indRep P F M)).X j) (y) (hy : 𝒜.fr.mem (Set.range y)) :
    ((coefficientChangeMap 𝒜 ℬ (indMap P F φ)).f j v).1 y = (indMap P F φ).hom (v.1 y) :=
  Subtype.ext (funext fun g => by rw [CochainMapExactness.cv, if_pos hy]; rfl)

theorem kerOp_C [F.Additive] {b : FiniteCoefficientModule A P.Δ} {ψ : 𝒢 → (M.X →ₗ[A] b.X)} (h : KernelOperatorConvolution.BiKern P ψ) (r : R) (f : Ind P F M) (g : 𝒢) :
    (KernelOperatorConvolution.kerOp h ((MvPolynomial.C r : MvPolynomial σ R) • f : Ind P F M)).1 g = r • (KernelOperatorConvolution.kerOp h f).1 g := by
  exact (congrArg (fun w => (KernelOperatorConvolution.kerOp h w).1 g) (ind_C r f)).trans (by rw [map_smul]; rfl)
end
section
variable {A Γ 𝒢 Δ Tp Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [Monoid Δ] [One Tp] [MulAction Γ Y] {U : Ultrafilter ℕ}
  {R : ℕ → Type} [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 Tp) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (e : P.Δ ≃* Δ)
  (hu : ∀ δ : P.Δ, ∃! t, MemDoubleCoset₂ P t δ) (ht : (P.t 1 : 𝒢) = 1)
  (hnil : ∀ a : FiniteCoefficientModule A Δ, ∃ k, (𝒳.I ^ k • ⊤ : Submodule A a.X) = ⊥) (D : ℕ)
  (htop : ∀ n (a : FiniteCoefficientModule A P.Δ) j, (𝒳.I ^ 𝒳.κ n • ⊤ : Submodule A a.X) = ⊥ → D < j →
    Subsingleton (ComplexCohomology (cyC 𝒜 ℬ (indRep P (𝒳.F n) a)) j))
  (hB : 𝒳.HasBoundedCohomology P 𝒜 ℬ D)

abbrev InducedCochainComplex (n : ℕ) (a : FiniteCoefficientModule A Δ) : NonnegCochainComplex (MvPolynomial Tp (R n)) := cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a))

abbrev InducedCochainMap (n : ℕ) {a b : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) : NonnegCochainMap (InducedCochainComplex 𝒳 P 𝒜 ℬ e n a) (InducedCochainComplex 𝒳 P 𝒜 ℬ e n b) :=
  coefficientChangeMap 𝒜 ℬ (indMap P (𝒳.F n) (M := restrictFiniteModule₂ e.toMonoidHom a) (M' := restrictFiniteModule₂ e.toMonoidHom b) ⟨f.1, fun δ w => f.2 _ w⟩)

theorem Mp_val (n : ℕ) {a b : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) {j : ℕ} (v : (InducedCochainComplex 𝒳 P 𝒜 ℬ e n a).X j) (y)
    (hy : 𝒜.fr.mem (Set.range y)) (g : 𝒢) :
    ((((InducedCochainMap 𝒳 P 𝒜 ℬ e n f).f j v).1 y).1 g) = fm (𝒳.F n) f.1 ((v.1 y).1 g) := by
  have := CochainMapExactness.cv P (𝒳.F n) 𝒜 ℬ (⟨f.1, fun δ w => f.2 _ w⟩ : FiniteCoefficientModule.Hom (restrictFiniteModule₂ e.toMonoidHom a) (restrictFiniteModule₂ e.toMonoidHom b)) j v y g
  rw [if_pos hy] at this
  exact this

include hB htop hnil in
theorem eventually_cohomology_card_le (a : FiniteCoefficientModule A Δ) : ∃ c : ℕ → ℕ, ∀ᶠ n in (U : Filter ℕ), ∀ j, Finite ((InducedCochainComplex 𝒳 P 𝒜 ℬ e n a).H j) ∧
    Nat.card ((InducedCochainComplex 𝒳 P 𝒜 ℬ e n a).H j) ≤ c j := by
  obtain ⟨k, hk⟩ := hnil a
  choose c hc using hB (restrictFiniteModule₂ e.toMonoidHom a) ⟨k, hk⟩
  refine ⟨fun j => max (c j) 1, ?_⟩
  have h1 : ∀ᶠ n in (U : Filter ℕ), ∀ j ∈ Finset.range (D + 1), Finite (ComplexCohomology (InducedCochainComplex 𝒳 P 𝒜 ℬ e n a) j) ∧
      Nat.card (ComplexCohomology (InducedCochainComplex 𝒳 P 𝒜 ℬ e n a) j) ≤ c j :=
    (Filter.eventually_all_finset _).2 fun j _ => (hc j).mono fun n h => ⟨h.1, h.2.1⟩
  have h2 : ∀ᶠ n in (U : Filter ℕ), k ≤ 𝒳.κ n := 𝒳.lim.eventually (Filter.eventually_ge_atTop k)
  filter_upwards [h1, h2] with n hn hk' j
  by_cases hj : j ≤ D
  · obtain ⟨f1, f2⟩ := hn j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
    exact ⟨f1, f2.trans (le_max_left _ _)⟩
  · have := htop n (restrictFiniteModule₂ e.toMonoidHom a) j (FunctorExactnessAnnihilation.killed 𝒳 hk hk') (not_le.1 hj)
    have : Subsingleton ((InducedCochainComplex 𝒳 P 𝒜 ℬ e n a).H j) := this
    exact ⟨Finite.of_subsingleton, (Finite.card_le_one_iff_subsingleton.2 this).trans (le_max_right _ _)⟩

theorem genAdj (n : ℕ) : Algebra.adjoin ((MvPolynomial.C : R n →+* MvPolynomial Tp (R n)).range)
    (Set.range (fun t : Tp => (MvPolynomial.X t : MvPolynomial Tp (R n)))) = ⊤ := by
  refine eq_top_iff.2 fun p hp0 => ?_
  clear hp0
  induction p using MvPolynomial.induction_on with
  | C r => exact Subalgebra.algebraMap_mem _ (⟨MvPolynomial.C r, r, rfl⟩ : (MvPolynomial.C : R n →+* MvPolynomial Tp (R n)).range)
  | add p q hp hq => exact add_mem hp hq
  | mul_X p t hp => exact mul_mem hp (Algebra.subset_adjoin ⟨t, rfl⟩)
end
section
variable {A Γ 𝒢 Δ Tp Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [Monoid Δ] [One Tp] [MulAction Γ Y] {U : Ultrafilter ℕ}
  {R : ℕ → Type} [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 Tp) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (e : P.Δ ≃* Δ)
  (hu : ∀ δ : P.Δ, ∃! t, MemDoubleCoset₂ P t δ) (ht : (P.t 1 : 𝒢) = 1)
  (hnil : ∀ a : FiniteCoefficientModule A Δ, ∃ k, (𝒳.I ^ k • ⊤ : Submodule A a.X) = ⊥) (D : ℕ)
  (htop : ∀ n (a : FiniteCoefficientModule A P.Δ) j, (𝒳.I ^ 𝒳.κ n • ⊤ : Submodule A a.X) = ⊥ → D < j →
    Subsingleton (ComplexCohomology (cyC 𝒜 ℬ (indRep P (𝒳.F n) a)) j))
  (hB : 𝒳.HasBoundedCohomology P 𝒜 ℬ D)

def patchedFunctor₂ : PatchedFunctor A Δ Tp U where
  H n := MvPolynomial Tp (R n)
  cr n := inferInstance
  s n := MvPolynomial.C.comp (𝒳.s n)
  H0 n := (MvPolynomial.C : R n →+* MvPolynomial Tp (R n)).range
  s0 n x := ⟨𝒳.s n x, rfl⟩
  ut n t := MvPolynomial.X t
  cls := doubleCosetClass e hu
  I := 𝒳.I
  κ := 𝒳.κ
  lim := 𝒳.lim
  nil := hnil
  D n a := InducedCochainComplex 𝒳 P 𝒜 ℬ e n a
  map n a b f := InducedCochainMap 𝒳 P 𝒜 ℬ e n f
  map_comp n a b c f g j v ha hb hc := cochain_ext 𝒜 ℬ _ _ fun y hy x => by
    refine (Mp_val 𝒳 P 𝒜 ℬ e n (g.comp f) v y hy x).trans ?_
    refine Eq.trans ?_ (Mp_val 𝒳 P 𝒜 ℬ e n g _ y hy x).symm
    exact (functorMap_comp₂ _ _ _ _).symm.trans (congrArg _ (Mp_val 𝒳 P 𝒜 ℬ e n f v y hy x).symm)
  map_add n a b f g j v ha hb := by
    have := 𝒳.add n
    exact cochain_ext 𝒜 ℬ _ _ fun y hy x => by
      refine (Mp_val 𝒳 P 𝒜 ℬ e n (f.add g) v y hy x).trans ?_
      refine (functorMap_add_apply _ _ _ _).trans ?_
      exact (congrArg₂ (· + ·) (Mp_val 𝒳 P 𝒜 ℬ e n f v y hy x) (Mp_val 𝒳 P 𝒜 ℬ e n g v y hy x)).symm
  map_smul n a x j v ha := cochain_ext 𝒜 ℬ _ _ fun y hy g => by
    refine (CochainMapExactness.cv P (𝒳.F n) 𝒜 ℬ _ j v y g).trans ?_
    rw [if_pos hy]
    exact (𝒳.smul n _ x _).trans (val_C 𝒜 ℬ (𝒳.s n x) v y g).symm
  exact n a b c f g ha hb hc hs j := HeckeOperatorOnCochains.range_eq_ker_coefficientChangeMap_indMap 𝒳 P 𝒜 ℬ n
    (⟨f.1, fun δ w => f.2 _ w⟩ : FiniteCoefficientModule.Hom (restrictFiniteModule₂ e.toMonoidHom a) (restrictFiniteModule₂ e.toMonoidHom b))
    (⟨g.1, fun δ w => g.2 _ w⟩ : FiniteCoefficientModule.Hom (restrictFiniteModule₂ e.toMonoidHom b) (restrictFiniteModule₂ e.toMonoidHom c)) hb hs j
  Gp := 𝒢
  gp := inferInstance
  emb := submonoidEquivEmbedding e
  IwG := P.K
  iwahori_emb_mem k hk := cls_mem e hu ht k hk
  iwahori_surjective g hg := ⟨e ⟨g, P.le g hg⟩, cls_K e hu ht g hg, submonoidEquivEmbedding_apply e _⟩
  hk n a b ψ h hf j := heckeOperatorOfKernel 𝒳 𝒜 ℬ e hu ht n a b ψ h hf j
  hecke_comm_differential n a b ψ h hf j v := by
    have := 𝒳.add n
    exact HeckeOperatorOnCochains.complexPointwiseHom_d _ _ _ _ _ _
  hk_lin n a b ψ h hf j x v := by
    have := 𝒳.add n
    rcases x with ⟨_, r, rfl⟩
    exact cochain_ext 𝒜 ℬ _ _ fun y hy g =>
      (kerOp_C (mkBiKern e hu ht ψ h hf) r (v.1 y) g).trans (val_C 𝒜 ℬ r (heckeOperatorOfKernel 𝒳 𝒜 ℬ e hu ht n a b ψ h hf j v) y g).symm
  patchedHeckeKernelAction n a t ψ h hf hψ h0 j v := by
    have := 𝒳.add n
    refine Subtype.ext (funext fun y => ?_)
    refine (KernelOperatorConvolution.kerOp_act t (mkBiKern e hu ht ψ h hf) ?_ ?_ (v.1 y)).trans (val_X 𝒜 ℬ t v y).symm
    · intro x hx
      by_contra hne
      exact hx (h0 x fun δ hδ hδx => hne (by rw [← hδx]; exact (doubleCosetClass_eq_iff_symm e hu δ t).1 hδ))
    · intro x hx
      have := hψ (e x) ((doubleCosetClass_apply_eq_iff e hu x t).2 (P.dc t x hx))
      rw [submonoidEquivEmbedding_apply] at this
      exact this
  hk_add n a b ψ ψ' h hf h' hf' h'' hf'' j v := by
    have := 𝒳.add n
    exact Subtype.ext (funext fun y => Subtype.ext (funext fun g => KernelOperatorConvolution.kerOp_add (mkBiKern e hu ht ψ h hf)
      (mkBiKern e hu ht ψ' h' hf') (mkBiKern e hu ht _ h'' hf'') (v.1 y) g))
  hk_smul n a b ψ h hf c h' hf' j v := by
    have := 𝒳.add n
    exact Subtype.ext (funext fun y => Subtype.ext (funext fun g => (KernelOperatorConvolution.kerOp_smul (mkBiKern e hu ht ψ h hf) c (𝒳.s n c)
      (fun w => 𝒳.smul n _ c w) (mkBiKern e hu ht _ h' hf') (v.1 y) g).trans
      (val_C 𝒜 ℬ (𝒳.s n c) (heckeOperatorOfKernel 𝒳 𝒜 ℬ e hu ht n a b ψ h hf j v) y g).symm))
  hecke_natural n a b c f ψ h hf h' hf' j v := by
    have := 𝒳.add n
    exact cochain_ext 𝒜 ℬ _ _ fun y hy g => (KernelOperatorConvolution.kernelOperator_postcomp_apply
      (⟨f.1, fun δ w => f.2 _ w⟩ : FiniteCoefficientModule.Hom (restrictFiniteModule₂ e.toMonoidHom b) (restrictFiniteModule₂ e.toMonoidHom c))
      (mkBiKern e hu ht ψ h hf) (mkBiKern e hu ht _ h' hf') (v.1 y) g).trans (Mp_val 𝒳 P 𝒜 ℬ e n f (heckeOperatorOfKernel 𝒳 𝒜 ℬ e hu ht n a b ψ h hf j v) y hy g).symm
  hecke_naturality_source n a b c f ψ h hf h' hf' j v := by
    have := 𝒳.add n
    exact cochain_ext 𝒜 ℬ _ _ fun y hy g => (KernelOperatorConvolution.kernelOperator_precomp_apply
      (⟨f.1, fun δ w => f.2 _ w⟩ : FiniteCoefficientModule.Hom (restrictFiniteModule₂ e.toMonoidHom a) (restrictFiniteModule₂ e.toMonoidHom b))
      (mkBiKern e hu ht ψ h hf) (mkBiKern e hu ht _ h' hf') (v.1 y) g).trans
      (congrArg (fun w => (kerOp (F := 𝒳.F n) (mkBiKern e hu ht ψ h hf) w).1 g) (val_map 𝒜 ℬ _ v y hy).symm)
  hk_conv n a b c ψ₁ ψ₂ χ h₁ f₁ h₂ f₂ h₃ f₃ hχ j v := by
    have := 𝒳.add n
    exact Subtype.ext (funext fun y => Subtype.ext (funext fun g => KernelOperatorConvolution.kerOp_conv (mkBiKern e hu ht ψ₁ h₁ f₁)
      (mkBiKern e hu ht ψ₂ h₂ f₂) (mkBiKern e hu ht χ h₃ f₃) hχ (v.1 y) g))
  gen n := genAdj n
  TopDegree := D
  top n a j hk hj := htop n (restrictFiniteModule₂ e.toMonoidHom a) j hk hj
  bnd a := eventually_cohomology_card_le 𝒳 P 𝒜 ℬ e hnil D htop hB a
end
end PatchedFunctorValues
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
open HeckeOperatorOnCochains

theorem toPatched_holds : Classicality.T.PatchedFunctorExists := by
  intro A Γ 𝒢 Δ Tp Y _ _ _ _ _ _ U R _ 𝒳 P 𝒜 ℬ e D hu ht hnil hB htop
  refine ⟨PatchedFunctorValues.patchedFunctor₂ 𝒳 P 𝒜 ℬ e hu ht hnil D htop hB, fun n => RingEquiv.refl _, fun n a j => AddEquiv.refl _, ?_, rfl⟩
  exact {
    s := fun n x => rfl
    ut := fun n t => rfl
    h0 := fun n x => ⟨fun ⟨r, hr⟩ => ⟨r, hr.symm⟩, fun ⟨r, hr⟩ => ⟨r, hr.symm⟩⟩
    I := rfl
    κ := rfl
    cls := fun δ t => doubleCosetClass_apply_eq_iff e hu δ t
    grp := ⟨MulEquiv.refl 𝒢, fun δ => submonoidEquivEmbedding_apply e δ, fun x => Iff.rfl, fun n a b ψ h hf j v y x => rfl⟩
    lin := fun n a j c v => rfl
    dif := fun n a j v => rfl
    nat := fun n a b f j v => rfl }

end Classicality
end

end

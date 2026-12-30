import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Eigenvalues.Defs
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Ultrapower

noncomputable section
namespace SteinbergRankThree.Gauss.MatrixValuedPoint
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Equiv

variable {F E : Lin} [Tensor F] [Tensor E] {k : SubField F} {e : Maass.PPoint k E} {R S : Set Site} {ι κ : Type} [Finite ι] [Finite κ]
  {X : F.Sub ι} {g : Perm Site} (x : MatrixValuedPoint e R)

theorem on_of_subset (c : S.Countable) (l : R ⊆ S) (o : On Rᶜ X) (s : On S X) : On S (x X) :=
  (on_iff c).2 fun g f => by rw [← x.map_perm o fun _ m => f _ (l m), On.fixed s f]

theorem apply_reindex (o : On Rᶜ X) (f : ι ≃ κ) : x (X.reindex f) = (x X).reindex f := by
  have le {ι κ : Type} [Finite ι] [Finite κ] {X : F.Sub ι} (o : On Rᶜ X) (f : ι ≃ κ) : x (X.reindex f) ≤ (x X).reindex f :=
    x.le_comap (Class.comap _ o) o le_rfl
  refine eq_of_le_of_rk_le (le o f) ?_
  simpa using rk_mono (le (X := X.reindex f) (Class.comap _ o) f.symm)

variable (c : R.Countable)
include c

theorem exists_total (h : ∀ {ι : Type} [Finite ι] {X : F.Sub ι} {S}, On Rᶜ X → On S X → On S (x X)) :
    ∃ y : MatrixValuedPoint e ∅, ∀ {ι : Type} [Finite ι] {X : F.Sub ι}, On Rᶜ X → y X = x X := by
  have copy {ι : Type} [Finite ι] {X : F.Sub ι} {g} (o : On Rᶜ X) (p : On Rᶜ (perm g X)) : x (perm g X) = perm g (x X) := by
    obtain ⟨T, l, t, s⟩ := On.exists_countable (On.inter o (on_perm.1 p))
    obtain ⟨f, a, b⟩ := Site.exists_glue₂ c t 1 g (by grind) (by simp; grind)
    rw [← On.congr s b, ← On.congr (h o s) b, x.map_perm o a]
  choose f o using fun (ι : Type) (_ : Finite ι) (X : F.Sub ι) => exists_on_compl c X
  let y {ι : Type} [Finite ι] (X : F.Sub ι) := perm (f _ inferInstance X)⁻¹ (x (perm (f _ inferInstance X) X))
  have eq {ι : Type} [Finite ι] {X : F.Sub ι} {g} (p : On Rᶜ (perm g X)) : y X = perm g⁻¹ (x (perm g X)) := by
    have := copy (g := g * (f _ inferInstance X)⁻¹) (o _ inferInstance X) (by simpa only [perm_mul, perm_inv_perm])
    simp only [perm_mul, perm_inv_perm] at this
    rw [this, perm_inv_perm]
  refine ⟨⟨y, fun {_ _ _ _ m X Y} _ _ l => ?_, fun {_ _ X g} _ _ => ?_, fun {_ _ X} _ m => ?_⟩,
    fun {_ _ X} p => by simpa using eq (X := X) (g := 1) (by simpa using p)⟩
  · obtain ⟨T, t, a, b⟩ := Site.exists_large ((eventually_on X).and (eventually_on Y))
    obtain ⟨g, d⟩ := Site.exists_disjoint t c
    replace a := On.compl (On.image a g) d; replace b := On.compl (On.image b g) d
    rw [eq a, eq b]
    simpa using (perm g⁻¹).mono (x.le_comap (f := m) a b (by simpa using (perm g).mono l))
  · rw [eq (g := f _ inferInstance X * g⁻¹) (by simpa only [perm_mul, perm_inv_perm] using o _ inferInstance X)]
    simp only [mul_inv_rev, inv_inv, perm_mul, perm_inv_perm, y]
  · simpa [e.map_perm _ m] using (perm (f _ inferInstance X)⁻¹).mono (x.const (o _ inferInstance X) (k.perm_mem _ m))

variable {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] {t : ∀ i, Tests (K i)} (V : ValuedLimit 𝒰 K t)
  {e : ∀ i, Maass.PPoint k (K i)} (x : ∀ i, MatrixValuedPoint (e i) R)

theorem hasLim (o : On Rᶜ X) : HasLim fun i => x i X :=
  let ⟨_, s, p⟩ := exists_on X
  .of_on (c.union s) fun i => (x i).on_of_subset (c.union s) Set.subset_union_left o (On.inr p)

@[simps] def lim (e' : Maass.PPoint k V.K) (h : ∀ {ι : Type} [Finite ι] (X : F.Sub ι), e' X = V.lim fun i => e i X) : MatrixValuedPoint e' R where
  toFun X := V.lim fun i => x i X
  le_comap a b l := have := hasLim c x a; have := hasLim c x b; V.lim_le_comap (.of_forall fun i => (x i).le_comap a b l)
  map_perm o f := by have := hasLim c x o; simp only [(x _).map_perm o f, V.lim_perm]
  const {_ _ X} o m := by
    have := hasLim c x o
    have : HasLim fun i => e i X := .of_imp (fun _ => X) fun i _ => (e i).on m
    exact (h X).le.trans (V.lim_le_lim fun i => (x i).const o m)

end SteinbergRankThree.Gauss.MatrixValuedPoint

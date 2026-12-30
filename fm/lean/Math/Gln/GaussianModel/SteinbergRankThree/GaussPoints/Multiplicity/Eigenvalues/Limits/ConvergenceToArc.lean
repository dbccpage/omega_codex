import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Eigenvalues.Limits.MatrixPointLimits
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Constants
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Main

noncomputable section
namespace SteinbergRankThree.Gauss.MatrixValuedPoint
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Equiv

variable {F L E : Lin} [Tensor F] [Tensor L] [Tensor E] {k : SubField F} {R : Set Site} {ι : Type} [Finite ι]

theorem trivial_iff [ValuedField E] {j : SitedFieldEmbedding L E} :
    (Tests.of E).TrivialAlong j ↔ ∀ {ι : Type} [Finite ι] (X Y : L.Sub ι), red (j (X ⊔ Y)) = red (j X) ⊔ red (j Y) := by
  refine ⟨fun h _ _ X Y => (eq_of_le_of_rk_le (by simpa using red.sup_le (j X) (j Y)) ?_).symm, fun h θ p _ _ _ _ f X => ?_⟩
  · rw [red.rk_eq, j.rk_eq, Lin.Sub.sup_eq_map, Lin.Sub.sup_eq_map, ← Lax.map_prod, ← j.map_prod]
    exact ge_of_tendsto (tendsto_test_zero _ _) (eventually_mem_nhdsWithin.mono fun _ p => (h p _ _).ge)
  let σ : SitedFieldEmbedding L E.Res := (Galois.Point.comp red j.toPoint).toSitedFieldEmbedding fun _ _ X Y => by
    change _ ≤ rk (red (j X) ⊔ red (j Y)); rw [← h, red.rk_eq, j.rk_eq]
  refine le_antisymm ((test_le_rk_map _ _ p).trans ?_) (le_trans ?_ (rk_map_red_le_test _ _ p))
  · rw [← j.map_map, j.rk_eq]
  · exact (σ.rk_eq _).ge.trans (congrArg rk (σ.map_map f X)).le

theorem isPacking_red [ValuedField E] {j : SitedFieldEmbedding L E} (h : (Tests.of E).TrivialAlong j) {Φ : L.Sub (ι ⊕ Unit)} (p : IsPacking Φ) :
    IsPacking (red (j Φ)) :=
  p.hom (Galois.Point.toSitedFieldEmbedding (.comp red j.toPoint) fun _ _ X Y => by
    change _ ≤ rk (red (j X) ⊔ red (j Y)); rw [← trivial_iff.1 h, red.rk_eq, j.rk_eq]).toHom

theorem exists_arc {B : Fibre k} {A : F.Sub Unit} {I K : B.κ.Sub Unit} {θ d : ℝ} (c : R.Countable) (p : 0 < θ) (a : On Rᶜ A)
    (h : ∀ (J : Type) [Finite J] (n : J → ℕ) (X : ∀ j, F.Sub (Fin (n j))), (∀ j, On Rᶜ (X j)) →
      ∃ (E : Lin) (_ : Tensor E) (_ : ValuedField E) (j : SitedFieldEmbedding B.κ E) (y : MatrixValuedPoint (B.c.push j) R), (Tests.of E).TrivialAlong j ∧
        (∀ {ι : Type} [Finite ι] {X : F.Sub ι} {S}, On Rᶜ X → On S X → On S (y X)) ∧ (∀ j, rk (y (X j)) = rk (X j)) ∧
          d ≤ excMod θ (j K) (y A) - excMod θ (j I) (y A)) : ∃ w : B.Arc, d ≤ excMod θ (w.j K) (w.x A) - excMod θ (w.j I) (w.x A) := by
  choose g o using fun X : Σ n, F.Sub (Fin n) => exists_on_compl c X.2
  choose E _ _ j y t on r le using fun s : Finset (Σ n, F.Sub (Fin n)) × ℕ => h s.1 _ _ fun X => o X.1
  choose z eq using fun s => (y s).exists_total c (on s)
  obtain ⟨𝒰, top⟩ := Ultrafilter.exists_le (atTop ×ˢ atTop : Filter (Finset (Σ n, F.Sub (Fin n)) × ℕ))
  have : Unbounded 𝒰.toFilter := ⟨_, tendsto_snd.mono_left top⟩
  obtain ⟨V, -⟩ := exists_valuedProd 𝒰 E (θ := fun _ => 1) (.of_forall fun _ => one_pos)
  have triv := Eventually.of_forall (f := 𝒰.toFilter) fun s => (t s).scale one_pos
  let x := lim Set.countable_empty V z (B.c.push (V.base j triv)) fun _ => V.base_apply j triv _
  have _ (ι) [Finite ι] (X : F.Sub ι) := hasLim (X := X) Set.countable_empty z (by simp)
  have _ (Y : B.κ.Sub Unit) : HasLim fun s => j s Y := .point (X := fun _ => Y) fun s => (j s).toPoint
  have rank {ι : Type} [Finite ι] (X : F.Sub ι) : rk (x X) = rk X := by
    let Y : Σ n, F.Sub (Fin n) := ⟨_, X.reindex (Finite.equivFin ι)⟩
    refine V.rk_lim_eq (tendsto_const_nhds.congr' ((tendsto_fst.mono_left top).eventually_ge_atTop {Y} |>.mono fun s m => ?_))
    have := r s ⟨Y, Finset.singleton_subset_iff.1 m⟩
    rw [← eq s (o Y), (z s).map_perm (by simp) (by simp)] at this
    simpa [Y, (z s).apply_reindex] using this.symm
  let w : B.Pt :=
    { κ := V.K, j := V.base j triv
      x := Maass.PPoint.total ⟨⟨fun X => x X, fun _ => rank _, fun _ _ => x.le_comap (by simp) (by simp)⟩, fun _ _ _ => x.map_perm (by simp) (by simp)⟩
      const {_ _ X} m := (eq_of_le_of_rk_le (x.const (by simp) m) ((rank X).trans ((B.c.push _).rk_eq m).symm).le).symm }
  refine ⟨@Fibre.Arc.mk _ _ _ B w V.valued (trivial_iff.1 fun _ q _ _ _ _ f X => V.test_base j triv f X q), ?_⟩
  have lim (Y) := V.tendsto_excMod_lim (.of_forall fun _ => one_pos) (fun s => j s Y) (fun s => z s A) p
  simp only [← V.base_apply j triv] at lim
  exact ge_of_tendsto' ((lim K).sub (lim I)) fun s => by simpa only [mul_one, eq s a] using le s

end SteinbergRankThree.Gauss.MatrixValuedPoint

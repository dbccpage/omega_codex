import Gln.GaussianModel.Foundations.Curve.PurePlaces
import Gln.GaussianModel.Foundations.Ultralimits.Sites
import Gln.GaussianModel.Foundations.Integers.FinitenessCriterion.Defs

namespace GaussianFoundations.Integers
open Lin.Sub Places Filter Topology Galois
variable {K L : Lin} [Tensor K] {δ ε ε' : ℝ}

theorem Controls.map [Tensor L] {D Y X S : K.Sub Unit} (h : Controls D Y X S δ ε) (φ : SitedFieldEmbedding K L) : Controls (φ D) (φ Y) (φ X) (φ S) δ ε :=
  fun Ω _ x P y p => h Ω ⟨⟨x.toLax.comp φ.toLax, by simp⟩, by simp⟩ (P.preimage φ.toHom) (y.comp (φ.toPartialRankEmbedding _) fun _ _ _ => id)
    fun g Z m => show P (φ _) ∧ y (φ _) = perm g (y (φ Z)) by simpa using p g m

theorem Controls.generic [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {D Y X S : L.Sub Unit} (h : Controls D Y X S δ ε)
    (hD : c.Alg D) (hY : c.Alg Y) (hX : c.Alg X) (hS : c.Alg S) (l : ε < ε') :
    ∀ᶠ y : c.Point in c.generic, ∀ v, dist (val v D) (val v (y D)) ≤ δ → exc (val v X) (val v (y S)) ≤ ε' := by
  classical
  by_contra! bad
  choose y k dom using fun s : Finset c.Alg.Members =>
    (bad.and_eventually ((eventually_all_finset s).2 fun X _ => c.eventually_dom X.2.2)).exists
  choose v near far using k
  let 𝒰 : Ultrafilter (Finset c.Alg.Members) := .of atTop
  have d {ι : Type} [Finite ι] {X : L.Sub ι} (a : c.Alg X) : ∀ᶠ s in 𝒰, (y s).Dom X := Ultrafilter.of_le _ <|
    (eventually_ge_atTop {⟨_, X.reindex (Finite.equivFin ι), c.Alg.reindex a⟩}).mono fun s m =>
      (Class.reindex_iff _).1 (dom s _ (Finset.singleton_subset_iff.1 m))
  obtain ⟨Ω, _, Λ, _⟩ := UltraOn.exists_tensor 𝒰 (.supported fun s => Fib (v s))
  have a {ι : Type} [Finite ι] (X : L.Sub ι) : Families.supported _ fun s => val (v s) X :=
    (exists_on X).imp fun _ o => ⟨o.1, fun _ => on_val _ o.2⟩
  have b {ι : Type} [Finite ι] (X : L.Sub ι) : Families.supported _ fun s => val (v s) (y s X) :=
    (exists_on X).imp fun _ o => ⟨o.1, fun s => on_val _ ((y s).on o.2)⟩
  let φ : PartialRankEmbedding c.Alg Ω := {
    toFun X := Λ.lim fun s => val (v s) (y s X)
    map_inf h h' := (Λ.lim_congr (b _) (Families.inf _ (b _) (b _)) (by
      filter_upwards [d h, d h'] with s h h' using by simp [h, h', val_inf])).trans (Λ.lim_inf (b _) (b _))
    map_map f _ h := (Λ.lim_congr (b _) (Families.map _ (b _)) ((d h).mono fun s h => by simp [h, val_map])).trans (Λ.lim_map f (b _))
    map_comap f _ h := (Λ.lim_congr (b _) (Families.comap _ (b _)) ((d h).mono fun s h => by simp [h, val_comap])).trans (Λ.lim_comap f (b _))
    rk_eq h := tendsto_nhds_unique (Λ.tendsto_rk (b _)) (tendsto_nhds_of_eventually_eq ((d h).mono fun s h => by simp [h])) }
  refine l.not_ge ((ge_of_tendsto' (Λ.tendsto_excess₂ (a X) (b S)) fun s => (far s).le).trans ?_)
  exact h Ω ⟨Λ.limSpec (fun s => val (v s)) a, by simp [val_perm, a]⟩ c.Alg φ
    (fun g _ m => ⟨c.alg_perm.2 m, by simp [φ, Curve.Point.map_perm, val_perm, b]⟩) hD hY hX hS (le_of_tendsto' (Λ.tendsto_dist (a D) (b D)) near)

end GaussianFoundations.Integers

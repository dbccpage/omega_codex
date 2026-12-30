import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.GenericMaps
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Ultrapower
import Gln.GaussianModel.Foundations.Laurent.GaloisGroup.ActionComparison

noncomputable section
namespace QuaternionForms.Extend
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology

structure Partial (Λ Ω : Lin) [Sited Λ] [Sited Ω] where
  toFun {ι : Type} [Finite ι] : Λ.Sub ι → Ω.Sub ι
  le_comap {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X : Λ.Sub ι} {Y : Λ.Sub κ} : X ≤ Y.comap f → toFun X ≤ (toFun Y).comap f
  map_perm {ι : Type} [Finite ι] (g) (X : Λ.Sub ι) : toFun (perm g X) = perm g (toFun X)
  rk_le {ι : Type} [Finite ι] (X : Λ.Sub ι) : rk (toFun X) ≤ rk X

namespace Partial
variable {Λ Ω Ω' : Lin} [Sited Λ] [Sited Ω] [Sited Ω'] (y : Partial Λ Ω) {ι κ : Type} [Finite ι] [Finite κ] {X Y : Λ.Sub ι}

instance : CoeFun (Partial Λ Ω) fun _ => ∀ {ι : Type} [Finite ι], Λ.Sub ι → Ω.Sub ι := ⟨fun y => @toFun _ _ _ _ y⟩

theorem mono (h : X ≤ Y) : y X ≤ y Y := fun w m => by simpa using y.le_comap (f := 1) (Y := Y) (fun w m => by simpa using h m) m

theorem on_apply {S} (h : On S X) : On S (y X) := h.imp fun _ ⟨l, c, e⟩ => ⟨l, c, fun g f => by rw [← y.map_perm, e g f]⟩

theorem rk_prod_le (X : Λ.Sub ι) (Y : Λ.Sub κ) : rk (y (X.prod Y)) ≤ rk (y X) + rk (y Y) :=
  (rk_mono (le_inf (y.le_comap inf_le_left) (y.le_comap inf_le_right))).trans (rk_prod ..).le

theorem excess_map_le_excess_add (X Y : Λ.Sub ι) : exc (y X) (y Y) ≤ exc X Y + (rk Y - rk (y Y)) := by
  unfold exc; linarith [rk_mono (sup_le (y.mono le_sup_left) (y.mono (le_sup_right (a := X) (b := Y)))), y.rk_le (X ⊔ Y)]

theorem exists_point [Complete Ω] (h : ∀ {ι : Type} [Finite ι] (X : Λ.Sub ι), ∀ ε > 0, ∃ Y, dist Y X ≤ ε ∧ rk Y - rk (y Y) ≤ ε) :
    ∃ x : Point Λ Ω, ∀ {ι : Type} [Finite ι] (X : Λ.Sub ι), y X ≤ x X := by
  have lim (ι : Type) [Finite ι] (X : Λ.Sub ι) : ∃ (Z : Ω.Sub ι) (Y : ℕ → Λ.Sub ι),
      Tendsto Y atTop (𝓝 X) ∧ Tendsto (fun n => y (Y n)) atTop (𝓝 Z) ∧ rk Z = rk X := by
    choose Y d r using fun n : ℕ => h X (1 / (n + 1)) (by positivity)
    have t := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) d tendsto_one_div_add_atTop_nhds_zero_nat)
    have s := squeeze_zero (fun n => sub_nonneg.2 (y.rk_le _)) r tendsto_one_div_add_atTop_nhds_zero_nat
    have c := cauchySeq_iff_tendsto_dist_atTop_0.1 t.cauchySeq
    obtain ⟨Z, z⟩ := cauchySeq_tendsto_of_complete (u := fun n => y (Y n)) <| cauchySeq_iff_tendsto_dist_atTop_0.2 <| by
      rw [← prod_atTop_atTop_eq] at c ⊢
      have := (c.add (s.comp tendsto_fst)).add (s.comp tendsto_snd)
      simp only [add_zero, Function.comp_apply] at this
      exact squeeze_zero (fun _ => dist_nonneg) (fun n => by simp only [dist_eq_excess_add_excess]; linarith [y.excess_map_le_excess_add (Y n.1) (Y n.2), y.excess_map_le_excess_add (Y n.2) (Y n.1)]) this
    exact ⟨Z, Y, t, z, by linarith [tendsto_nhds_unique s (((continuous_rk.tendsto _).comp t).sub ((continuous_rk.tendsto _).comp z))]⟩
  choose x Y t z r using lim
  have key {ι : Type} [Finite ι] {X : Λ.Sub ι} {Z} {A : ℕ → Λ.Sub ι} {B : ℕ → Ω.Sub ι} {X'} (a : Tendsto A atTop (𝓝 X')) (b : Tendsto B atTop (𝓝 Z))
      (l : X' ≤ X) (k : ∀ n, B n ≤ y (A n)) : Z ≤ x ι X := by
    have := le_of_tendsto_of_tendsto' ((continuous_rk.tendsto _).comp (b.sup_nhds (z ι X))) ((continuous_rk.tendsto _).comp (a.sup_nhds (t ι X)))
      fun n => (rk_mono (sup_le ((k n).trans (y.mono le_sup_left)) (y.mono le_sup_right))).trans (y.rk_le _)
    rw [sup_eq_right.2 l, ← r ι X] at this
    exact sup_eq_right.1 (eq_of_le_of_rk_le le_sup_right this).symm
  refine ⟨⟨⟨⟨x _, eq_of_le_of_rk_le le_top (by simp [r]), rk_eq_zero.1 (by simp [r]), fun {ι κ _ _ f X X'} l => map_le_iff.1 ?_⟩, r _⟩,
    fun g X => (eq_of_le_of_rk_le ?_ (by simp [r])).symm⟩, fun X => key tendsto_const_nhds tendsto_const_nhds le_rfl fun _ => le_rfl⟩
  · exact key (((Lin.Sub.continuous_map f).tendsto _).comp (t ι X)) (((Lin.Sub.continuous_map f).tendsto _).comp (z ι X)) (map_le_iff.2 l)
      fun n => map_le_iff.2 (y.le_comap (map_le_iff.1 le_rfl))
  · exact key (((perm g).continuous.tendsto _).comp (t _ X)) (((perm g).continuous.tendsto _).comp (z _ X)) le_rfl fun n => (y.map_perm ..).ge

open GaussianFoundations.Laurent in
theorem exists_limit {I E : Type} [OpField E] {K : I → Type} [∀ i, OpField (K i)] (j : ∀ i, E →ₒ K i) (y : ∀ i, Partial Λ (lin (K i))) (l : Filter I) [l.NeBot] :
    ∃ (E' : Type) (_ : OpField E') (k : E →ₒ E') (x : Partial Λ (lin E')), ∀ {ι : Type} [Finite ι] (X : Λ.Sub ι),
      (∀ r, (∀ᶠ i in l, r ≤ rk (y i X)) → r ≤ rk (x X)) ∧ ∀ Z, (∀ i, y i X ≤ (j i).toLin Z) → x X ≤ k.toLin Z := by
  obtain ⟨U, le⟩ := exists_ultrafilter_le (l ×ˢ (atTop : Filter ℕ))
  have : Unbounded (U : Filter (I × ℕ)) := ⟨_, tendsto_snd.mono_left le⟩
  obtain ⟨Ω, _, _, M, _⟩ := Nullstellensatz.exists_fUltra U fun i => lin (K i.1)
  obtain ⟨N, _, _, _, ⟨σ⟩⟩ := exists_products (M.rich fun _ => Products.out.rich)
  replace σ := (toOp (Op N)).toSitedFieldEmbedding.comp σ
  obtain ⟨k, e⟩ := OpHom.exists_toLin (σ.comp (M.into fun i => (j i.1).toLin))
  have s {ι : Type} [Finite ι] (X : Λ.Sub ι) : Families.supported (fun i : I × ℕ => lin (K i.1)) fun i => y i.1 X :=
    (Families.supported_const (I := I × ℕ) X).imp fun _ h => ⟨h.1, fun i => on_apply _ (h.2 i)⟩
  refine ⟨_, _, k, ⟨fun X => σ (M.lim fun i => y i.1 X), fun h => σ.le_comap ?_, fun g X => by simp [map_perm, M.lim_perm g (s X)],
    fun X => (σ.rk_eq _).trans_le (le_of_tendsto' (M.tendsto_rk (s X)) fun _ => rk_le ..)⟩, fun X =>
    ⟨fun r h => (ge_of_tendsto (M.tendsto_rk (s X)) ((tendsto_fst.mono_left le).eventually h)).trans (σ.rk_eq _).ge, fun Z h => ?_⟩⟩
  · rw [← M.lim_comap _ (s _)]
    exact M.lim_mono (s _) ((Families.supported _).comap (s _)) (.of_forall fun i => le_comap _ h)
  · rw [e]
    exact σ.mono (M.lim_mono (s X) (Nullstellensatz.supported_fEmb _ (Families.supported_const Z)) (.of_forall fun i => h i.1))

end QuaternionForms.Extend.Partial

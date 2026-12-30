import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.CountableParts
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.ExchangeableFamilies
import Gln.GaussianModel.MaassForms.RichFields.CompositumEmbedding
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields

noncomputable section
namespace RankTwoForms.Integers.Total
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Set

variable {L Ω K : Lin} [World L] [Tensor Ω] [Tensor K] {ι I : Type} [Finite ι] (j : SitedFieldEmbedding L Ω) {E : SubField Ω}

def Exact (σ : PartialFieldEmb E K) (w : Galois.Point L K) (X : L.Sub ι) : Prop := ∀ ⦃Y⦄, E Y → rk (w X ⊓ σ Y) = rk (j X ⊓ Y)

variable {j} in
theorem Exact.of_reindex {κ : Type} [Finite κ] {σ : PartialFieldEmb E K} {w} {X : L.Sub ι} (e : ι ≃ κ) (h : Exact j σ w (X.reindex e)) : Exact j σ w X := fun Y y => by
  have r {K : Lin} [Ranked K] (X Y : K.Sub ι) : rk (X.reindex e ⊓ Y.reindex e) = rk (X ⊓ Y) := rk_reindex e (X ⊓ Y)
  simpa [r, y] using h (E.reindex (e := e) y)

theorem exists_exact [HasCopies L] (e : IsPart E) [Countable I] {s : I → Type} [∀ i, Finite (s i)] (X : ∀ i, L.Sub (s i)) :
    ∃ H, IsPart H ∧ ∀ {K : Lin} [Tensor K] (σ : PartialFieldEmb E K) (w : Galois.Point L K),
      (∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) ⦃X⦄, Neutral X → rk (X.map f) ≤ rk ((w X).map f)) →
        (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, H X → Exact j σ w X) → ∀ i, Exact j σ w (X i) := by
  obtain ⟨R, r, o⟩ := exists_on_family X
  obtain ⟨V, c, v, d⟩ := exists_infinite_off r
  obtain ⟨t, -, new⟩ := Site.exists_new Unit (r.union c)
  have := (countable_ofPred_finite_subset (r.union c)).to_subtype
  choose Θ n off p fin using fun S : {S | S.Finite ∧ S ⊆ R ∪ V} => exists_merge X S.2.1.countable fun m => new () (S.2.2 m)
  let A (k : _ × I) := turn (Θ k.1) (X k.2)
  refine ⟨.gen A, .gen fun k => ⟨_, k.1.2.1.insert _, fin ..⟩, fun σ w const h i => ?_⟩
  refine EqOn.of_subset_closure (s := {Y | E Y ∧ finitary Y}) (t := {Y | E Y}) ?_
    ((by fun_prop : Continuous fun Y => rk (w (X i) ⊓ Y)).comp_continuousOn σ.continuousOn) (by fun_prop) (fun _ => And.left) fun Y y =>
      Metric.mem_closure_iff.2 fun ε pos =>
        have ⟨_, _, a, b, k⟩ := e.exists_dense; have ⟨g, _, z, l⟩ := k y ε pos; ⟨_, ⟨E.perm_mem g (a z), finitary_perm g (b z)⟩, l⟩
  rintro Y ⟨y, S, f, oY⟩; dsimp only
  wlog l : S ⊆ R ∪ V generalizing S Y
  · obtain ⟨u, fix, l⟩ := exists_perm_into r f.countable v d
    have := this (E.perm_mem u y) _ (f.image u) (On.image oY u) l
    rwa [← On.fixed (o i) fix, w.map_perm, j.map_perm, σ.map_perm u y, ← Hom.map_inf, ← Hom.map_inf, Emb.rk_eq, Emb.rk_eq] at this
  let T : {S | S.Finite ∧ S ⊆ R ∪ V} := ⟨S, f, l⟩
  have same {K : Lin} [Tensor K] {Θ} (p : IsPacking Θ) (X) {Y : K.Sub (s i)} (_ : On S Y) (_ : On Sᶜ Θ) : rk (turn Θ X ⊓ Y) = rk (X ⊓ Y) := by
    rw [← (turnEmb p).rk_eq (X ⊓ Y), Hom.map_inf, turnEmb_of_indep p (X := Y) (by sites), turnEmb_apply]
  let ρ := (w.toPPoint (GaussianFoundations.Integers.constants L)).toPartialFieldEmb fun _ _ X Y x y => by
    simpa [sup_eq_map X, sup_eq_map (w X)] using const _ (Class.prod _ x y)
  have k := h (SubField.gen_self A (T, i)) y
  have a : turn (w (Θ T)) (w (X i)) = w (A (T, i)) := turn_value (x := w.toPPoint ⊤) (σ := ρ) ⟨le_top, fun _ => rfl⟩ (n T) (p T) trivial
  have q : IsPacking (ρ (Θ T)) := by
    obtain ⟨Z, e⟩ := (GaussianFoundations.Integers.constants L).exists_incl (n T)
    exact e ▸ (SubField.isPacking_of_emb (SubField.incl _) (e ▸ p T)).hom ρ.toSitedFieldEmbedding.toHom
  rwa [← a, same (Θ := w (Θ T)) q _ (σ.on y oY) (w.on (off T)), map_turn, same ((p T).hom _) _ oY (j.on (off T))] at k

theorem exists_glue {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, Complete (K i)] {σ : ∀ i, PartialFieldEmb E (K i)} {w : ∀ i, Galois.Point L (K i)}
    (h : ∀ ⦃ι : Type⦄ [Finite ι] (X : L.Sub ι), ∀ᶠ i in 𝒰, Exact j (σ i) (w i) X) : ∃ τ : PartialFieldEmb (E ⊔ j.range) (FieldUltraproduct 𝒰 K),
      (∀ {ι : Type} [Finite ι] {Y : Ω.Sub ι}, E Y → τ Y = ulim 𝒰 (σ · Y)) ∧ ∀ {ι : Type} [Finite ι] (X : L.Sub ι), τ (j X) = ulim 𝒰 (w · X) := by
  have r {ι : Type} [Finite ι] (X : L.Sub ι) {Y} (y : E Y) : rk (Point.ulim 𝒰 w X ⊓ PartialFieldEmb.ulim 𝒰 σ Y) = rk (j X ⊓ Y) := by
    have := PartialFieldEmb.hasLim σ y
    simpa using rk_ultralimit_eq (X := fun i => w i X ⊓ σ i Y) (tendsto_nhds_of_eventually_eq ((h X).mono fun _ h => h y))
  let i := (Point.ulim 𝒰 w).toSitedFieldEmbedding fun ι _ X Y => by
    have k (f : Mat (ι ⊕ ι) ι) (X) : rk (X.map f) ≤ rk ((Point.ulim 𝒰 w X).map f) := by
      have := r X (E.comap (f := f) E.bot)
      rw [PHom.map_comap _ _ E.bot, PHom.map_bot] at this
      have a := rk_exact f (j X)
      rw [← Hom.map_map, j.rk_eq, j.rk_eq] at a
      linarith [rk_exact f (Point.ulim 𝒰 w X), (Point.ulim 𝒰 w).rk_eq X]
    rw [Lin.Sub.sup_eq_map, Lin.Sub.sup_eq_map, ← Lax.map_prod]; apply k
  obtain ⟨τ, a, b⟩ := (PartialFieldEmb.ulim 𝒰 σ).exists_sup (j.transfer i) fun _ _ _ Y x y => by
    obtain ⟨X, rfl⟩ := j.range_apply.1 x; rw [j.transfer_apply]; exact r X y
  exact ⟨τ, a, fun X => (b (j.range_self X)).trans (j.transfer_apply i)⟩

end RankTwoForms.Integers.Total

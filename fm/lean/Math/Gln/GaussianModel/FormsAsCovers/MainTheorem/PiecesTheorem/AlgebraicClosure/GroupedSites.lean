import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.GenericBaseChange
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.UltraproductOperators
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.SiteGrouping
import Gln.GaussianModel.FormsAsCovers.HallTheorem.NaturalSubspaces

noncomputable section

namespace FormsAsCovers.Summit.Closed

open GaussianFoundations GaussianFoundations.Galois FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations.Laurent (OpField Op lin toOp ofOp Products UltraPower)
open GaussianFoundations.Nullstellensatz (SeparablyClosed)

theorem exists_glued {A B : Set Site} (a : A.Countable) (b : B.Countable) (d : Disjoint A B) (p q : Laurent.Sym) (h : ∀ x ∈ A, ∀ y ∈ B, p x ≠ q y) :
    ∃ r : Laurent.Sym, (∀ x ∈ A, r x = p x) ∧ ∀ x ∈ B, r x = q x := by
  classical
  obtain ⟨r, e⟩ := Site.exists_extend (f := fun t => if t ∈ A then p t else q t) (a.union b) fun x _ y _ _ => by grind [Equiv.apply_eq_iff_eq]
  exact ⟨r, by grind, by grind⟩

theorem isClosure_bunch {M N : Lin} [Tensor M] [Complete M] [Products M] [Tensor N] [Complete N] [Products N] (e : Emb M N) (f : Emb N M)
    (inv : ∀ X : M.Sub Unit, f (e X) = X) (move : ∀ g (X : M.Sub Unit), e (perm g X) = perm (lift g) (e X))
    (back : ∀ g (X : N.Sub Unit), perm g (f X) = f (perm (lift g) X)) (closed : IsClosure (⊤ : SubField N) ⊤) : IsClosure (⊤ : SubField M) ⊤ := by
  rw [isClosure_self Products.out.rich] at closed ⊢
  intro G _ _ _ _ _ _ _ _ c S g _ ⟨cS, d, o, mul⟩
  have bunched (g t) : bunch (lift g t) = g (bunch t) := by obtain ⟨⟨a, b⟩, rfl⟩ := pair.surjective t; simp
  have same {g h : Laurent.Sym} {t} : g (bunch t) = h (bunch t) → lift g t = lift h t := by obtain ⟨⟨a, b⟩, rfl⟩ := pair.surjective t; simp
  obtain ⟨U, cU, oU⟩ := (c.image e).exists_on
  obtain ⟨T, cT, sub, oT⟩ : ∃ T : Set Site, T.Countable ∧ (∀ t ∈ T, bunch t ∈ S) ∧ (c.image e).In (On (T ∪ lift g '' T)) := by
    refine ⟨(U ∪ lift g ⁻¹' U) ∩ bunch ⁻¹' S, (cU.union (cU.preimage (lift g).injective)).mono Set.inter_subset_left, fun _ => And.right, fun V => ?_⟩
    let _ : MulAction Laurent.Sym (N.Sub Unit) := { smul := (perm · ·), one_smul := perm_one, mul_smul := perm_mul }
    have : Laurent.Nominal (N.Sub Unit) := ⟨fun X => let ⟨_, _, o⟩ := exists_on X; On.mono o (Set.subset_univ _)⟩
    have big : On (bunch ⁻¹' (S ∪ g '' S)) (e (c V)) :=
      Bunch.lies_of (x := e (c V)) (cS.union (cS.image g)) fun h fix => (move h _).symm.trans (congrArg _ (On.fixed (o V) fix))
    refine On.mono (On.inter (oU V) big) fun t ⟨u, m⟩ => m.imp (⟨.inl u, ·⟩) fun m => ?_
    obtain ⟨t, rfl⟩ := (lift g).surjective t
    exact ⟨t, ⟨.inr u, by simpa [bunched] using m⟩, rfl⟩
  have far : Disjoint T (lift g '' T) := Set.disjoint_right.2 (Set.forall_mem_image.2 fun t m n => d.ne_of_mem (sub _ n) ⟨_, sub t m, rfl⟩ (bunched ..))
  obtain ⟨u, -, ou, solves⟩ := closed G (c.image e) T (lift g) (fun _ => trivial) ⟨cT, far, oT, fun h k all => by
    obtain ⟨k₀, fix, new⟩ := GaussianFoundations.exists_copy cS (cS.image g) (cS.union (cS.image g)) d
    obtain ⟨h₀, left, right⟩ := exists_glued cS (cS.image g) d g k₀ fun x m y n => new.ne_of_mem (.inr ⟨x, m, rfl⟩) ⟨y, n, rfl⟩
    obtain ⟨p, keep, third⟩ := exists_glued (cT.union (cT.image (lift g))) ((cT.image (lift g)).image (lift k₀))
      (Set.disjoint_right.2 (by
        rintro _ ⟨_, ⟨t, m, rfl⟩, rfl⟩ n
        exact new.ne_of_mem (n.imp (sub _) fun ⟨s, m, q⟩ => ⟨_, sub s m, q ▸ (bunched ..).symm⟩) ⟨_, ⟨_, sub t m, rfl⟩, rfl⟩ (by simp only [bunched])))
      1 (k * (lift k₀)⁻¹) (by
        rintro x (n | ⟨s, n, rfl⟩) _ ⟨_, ⟨t, m, rfl⟩, rfl⟩ q <;> simp at q
        · exact far.ne_of_mem n ⟨t, m, rfl⟩ (k.injective ((all x n).2.1.trans q))
        · exact far.ne_of_mem n ⟨t, m, rfl⟩ (h.injective (by rw [(all s n).1, (all t m).2.2, q])))
    have fixed t (m : t ∈ T) : lift k₀ t = t := lift_fix (fix _ (sub t m))
    have first t (m : t ∈ T) : lift h₀ t = lift g t := same (left _ (sub t m))
    have second t (m : t ∈ T) : lift h₀ (lift g t) = lift k₀ (lift g t) := same (right _ ⟨_, sub t m, (bunched ..).symm⟩)
    replace third t (m : t ∈ T) : p (lift k₀ (lift g t)) = k (lift g t) := by simpa using third _ ⟨_, ⟨t, m, rfl⟩, rfl⟩
    have agree {a b : Laurent.Sym} (q : ∀ t ∈ T, a t = p (lift b t) ∧ a (lift g t) = p (lift b (lift g t))) :
        (c.image e).image (perm a) = ((c.image (perm b)).image e).image (perm p) := Label.ext fun V _ => by
      simp only [Label.image_apply, move, ← perm_mul]
      exact On.congr (oT V) (by rintro t (m | ⟨t, m, rfl⟩); exacts [(q t m).1, (q t m).2])
    rw [agree (a := h) (b := h₀) fun t m => ⟨by rw [first t m, keep _ (.inr ⟨t, m, rfl⟩), (all t m).1]; rfl, by rw [second t m, third t m, (all t m).2.2]⟩,
      agree (a := k) (b := k₀) fun t m => ⟨by rw [fixed t m, keep t (.inl m), (all t m).2.1]; rfl, (third t m).symm⟩,
      show c.image e = (c.image e).image (perm p) from Label.ext fun V _ => (On.fixed (oT V) keep).symm]
    exact ((mul h₀ k₀ fun s m => ⟨left s m, fix s m, right _ ⟨s, m, rfl⟩⟩).image e).image _⟩
  refine ⟨u.image f, fun _ => trivial, fun V => ⟨S, le_rfl, cS, fun h fix => (back h _).trans (congrArg _ (On.fixed (ou V) fun t m => lift_fix (fix _ (sub t m))))⟩, ?_⟩
  convert solves.image f using 1 <;> exact Label.ext fun V _ => by simp only [Label.image_apply, inv, back]

variable {K E : Type} [OpField K] [OpField E]

theorem closed_bunch (h : SeparablyClosed (lin K)) : SeparablyClosed (lin (Bunch K)) := by
  have emb {K E : Type} [OpField K] [OpField E] (φ : K →+* E) : ∃ e : Emb (lin K) (lin E), ∀ x, e (toOp K x).range = (toOp E (φ x)).range :=
    (FormsAsCovers.Hall.Leibniz.exists_emb ((toOp E).toRingHom.comp (φ.comp (ofOp K).toRingHom))).imp fun e h x => by simp [Op.range, h]
  have all {K : Type} [OpField K] : Function.Surjective fun x => (toOp K x).range := fun X =>
    let ⟨p, _, e⟩ := Tuples.exists_idem X; ⟨ofOp K p, by simpa⟩
  have copy {K : Type} [OpField K] (g) (x : K) : perm g (toOp K x).range = (toOp K (g • x)).range := by simp
  obtain ⟨e, a⟩ := emb (Bunch.of (K := K)).symm.toRingHom
  obtain ⟨f, b⟩ := emb (Bunch.of (K := K)).toRingHom
  exact Maass.Remote.separablyClosed <| isClosure_bunch e f (all.forall.2 fun _ => by rw [a, b]; rfl) (fun _ => all.forall.2 fun _ => by rw [a, copy, copy, a]; rfl)
    (fun _ => all.forall.2 fun _ => by rw [b, copy, copy, b]; rfl) <|
    (top_unique fun _ _ X _ => SitedFieldEmbedding.range_self (.id _) X : (SitedFieldEmbedding.id (lin K)).range = ⊤) ▸ Nullstellensatz.Imaginaries.isClosure_range Products.out.rich h _

theorem closed_of_onto {M : Lin} [Tensor M] [Complete M] [Products M] (h : SeparablyClosed M) (φ : Laurent.OpHom (Op M) K) (onto : Function.Surjective φ) :
    SeparablyClosed (lin K) := by
  let i := ((toOp K).comp φ).toSitedFieldEmbedding
  suffices e : i.range = ⊤ from Maass.Remote.separablyClosed (e ▸ Nullstellensatz.Imaginaries.isClosure_range Products.out.rich h i)
  refine top_unique fun _ _ X _ => Laurent.mem_of_graphs (P := i.range.toClass) ((Laurent.toOp_surjective.comp onto).forall.2 fun a => ?_) X
  exact i.range_apply.2 ⟨_, Laurent.OpHom.toFEmb_graph _ a⟩

theorem closed_ultraPower {I : Type} [Countable I] (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] (h : SeparablyClosed (lin K)) :
    SeparablyClosed (lin (UltraPower K 𝒰)) :=
  closed_of_onto (Nullstellensatz.theorem89Closed 𝒰 _ (fun _ => Products.out.rich) _ (Maass.FieldUltraproduct.ultra 𝒰 fun _ => lin K) fun _ => h)
    ((UltraPower.map 𝒰 (ofOp K)).comp (toUltra 𝒰)) ((UltraPower.mk_surjective 𝒰).forall.2 fun a => ⟨ultraproductOpHom 𝒰 (toOp K <| a ·), by simp [Function.comp_def]⟩)

theorem closed_consts [Grand.Variety.Consts K E] (h : SeparablyClosed (lin K)) :
    IsClosure (Grand.Variety.emb K E).toLin.range (Grand.Variety.emb K E).toLin.range := Nullstellensatz.Imaginaries.isClosure_range Products.out.rich h _

end FormsAsCovers.Summit.Closed

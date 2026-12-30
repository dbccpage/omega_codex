import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.SquareOfCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.GenericBaseChange
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.SmallHeights
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Laurent Maass Lin.Sub Filter Topology Powers Closed
open Grand (Arith thetaCode)
open Grand.Far (Const)
variable {L L' M Ω Ω' : Lin} [World L] [Arith L] [World L'] [Sheaves L'] [Places L'] [Tensor M] [Complete M] [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω']
  {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} (R : Realisation N L') {k : SubField Ω} {i : SitedFieldEmbedding (Const L) M}

def Absorbs (i : SitedFieldEmbedding (Const L) M) : Prop :=
  ∃ j : PartialFieldEmb (scalars R.curve) M, ∀ ⦃ι : Type⦄ [Finite ι] (C : (Const L).Sub ι), j (old R ((CoverField.of N).const C)) = i C

variable {R} in
theorem Absorbs.comp (u : SitedFieldEmbedding M Ω) : Absorbs R i → Absorbs R (u.comp i) | ⟨j, h⟩ => ⟨u.compPartialFieldEmb j, fun _ _ C => congrArg (u ·) (h C)⟩

theorem exists_copies : ∃ (I : Type) (𝒰 : Ultrafilter I) (_ : Unbounded (𝒰 : Filter I)) (p : I → Copy L' L),
    (∀ {ι : Type} [Finite ι] (X : L'.Sub ι), ∀ᶠ i in 𝒰, (p i).dom X) ∧ ∀ {ι : Type} [Finite ι] (X : L.Sub ι), ∀ᶠ i in 𝒰, p i (R.ext X) = X := by
  have := R.ext.neBot_copies R.keeps R.swaps
  let T := Σ n, L'.Sub (Fin n) × L.Sub (Fin n)
  choose p h using fun i : Finset T × ℕ => (i.1.eventually_all.2 fun t _ => (R.ext.eventually_dom t.2.1).and (R.ext.eventually_fix t.2.2)).exists
  let l := (atTop : Filter (Finset T)) ×ˢ (atTop : Filter ℕ)
  have : Unbounded l := ⟨_, tendsto_snd⟩
  have ev (t : T) := (((eventually_ge_atTop {t}).prod_inl _).filter_mono (Ultrafilter.of_le l)).mono fun i m => h i t (Finset.singleton_subset_iff.1 m)
  have dom {ι : Type} [Finite ι] (X : L'.Sub ι) := (ev ⟨_, X.reindex (Finite.equivFin ι), ⊥⟩).mono fun _ m => (Class.reindex_iff _).1 m.1
  exact ⟨_, .of l, inferInstance, p, dom, fun {ι} _ X => ((ev ⟨_, ⊥, X.reindex (Finite.equivFin ι)⟩).and (dom (R.ext X))).mono fun _ m => by simpa [m.2] using m.1.2⟩

theorem exists_absorbs [IsRich M] (i : SitedFieldEmbedding (Const L) M) :
    ∃ (k : Lin) (_ : Tensor k) (_ : Complete k) (_ : Products k) (u : SitedFieldEmbedding M k), Nullstellensatz.SeparablyClosed k ∧ Absorbs R (u.comp i) := by
  classical
  obtain ⟨I, 𝒰, _, p, mem, same⟩ := exists_copies R
  suffices h : Absorbs R ((udiag 𝒰 M).comp i) by
    obtain ⟨k, _, _, _, u, c⟩ := Tuples.exists_closed_extension (FieldUltrapower 𝒰 M)
    exact ⟨k, ‹_›, ‹_›, ‹_›, u.comp (udiag _ M), c, h.comp u⟩
  let e := i.compPartialFieldEmb (constants L).toLin
  let φ (c : Copy L' L) : PartialRankEmbedding (c.dom ⊓ Neutral) M := e.toPartialRankEmbedding.comp (c.emb.restrict fun _ _ _ => And.left) fun _ _ _ h => c.neutral h.1 h.2
  have copy (c : Copy L' L) (g) {ι : Type} [Finite ι] {X : L'.Sub ι} (h : (c.dom ⊓ Neutral) X) : φ c (perm g X) = perm g (φ c X) :=
    (congrArg (e ·) (c.map_perm g h.1)).trans (e.map_perm g (c.neutral h.1 h.2))
  have fix (c : Copy L' L) {ι : Type} [Finite ι] (X : L'.Sub ι) : φ c X = e (c X) := rfl
  let P (c : Copy L' L) {ι : Type} [Finite ι] (X : L'.Sub ι) := (c.dom ⊓ Neutral) X
  have dom {ι : Type} [Finite ι] {X : L'.Sub ι} (x : Neutral X) := (mem X).mono fun c h => show P (p c) X from ⟨h, x⟩
  let f {ι : Type} [Finite ι] (X : L'.Sub ι) (c : I) := if P (p c) X then φ (p c) X else ⊥
  have eq {ι : Type} [Finite ι] {X : L'.Sub ι} {c} (h : P (p c) X) : f X c = φ (p c) X := ite_eq_left h
  have lim {ι : Type} [Finite ι] (X : L'.Sub ι) : HasLim (f X) := by
    obtain ⟨S, s, o⟩ := exists_on X
    refine .of_on s fun c => ?_
    unfold f; split_ifs with m; exacts [(on_iff s).2 fun g fix => by rw [← copy _ g m, On.fixed o fix], Class.bot _]
  let j : PartialFieldEmb (constants L') (FieldUltrapower 𝒰 M) := by
    refine ⟨⟨⟨fun X => ulim _ (f X), fun x y => ?_, fun _ _ x => ?_, fun _ _ x => ?_⟩, fun x => ?_⟩, fun g _ x => ?_⟩
    · exact (ultralimit_congr₄ (((dom x).and (dom y)).mono fun c m => by rw [eq (Class.inf _ m.1 m.2), (φ _).map_inf m.1 m.2, ← eq m.1, ← eq m.2])).trans (ultralimit_inf ..)
    · exact (ultralimit_congr₄ ((dom x).mono fun c m => by rw [eq (Class.map _ m), (φ _).map_map _ m, ← eq m])).trans (ultralimit_map₂ ..)
    · exact (ultralimit_congr₄ ((dom x).mono fun c m => by rw [eq (Class.comap _ m), (φ _).map_comap _ m, ← eq m])).trans (ultralimit_comap ..)
    · exact rk_ultralimit_eq (tendsto_nhds_of_eventually_eq ((dom x).mono fun c m => by rw [eq m, (φ _).rk_eq m]))
    · exact (ultralimit_congr₄ (((dom x).and (dom ((constants L').perm_mem g x))).mono fun c m => by rw [eq m.2, copy _ g m.1, ← eq m.1])).trans (ultralimit_perm ..)
  refine ⟨j.comp ((funs R.curve).incl.toPartialFieldEmb _) fun _ _ _ x => R.curve.C.neutral x, fun ι _ C => ?_⟩
  refine (ultralimit_congr₄ (((dom (R.curve.C.neutral (const_compatibility R C))).and (same ((constants L).incl C))).mono fun c m => ?_)).trans (ulim_const_eq_ultrapowerDiagonal _)
  exact (eq m.1).trans (by rw [fix, incl_eq_ext_incl, CoverField.incl_const, m.2]; exact congrArg (i ·) ((constants L).toLin_incl C))

variable {R} in
theorem Absorbs.nonempty_compositum_over_surface {σ : SitedFieldEmbedding (CoverField.of N).Sq Ω} (a : Absorbs R i) (rich : (Bands.consts R.curve).Rich) (h : Closed.IsGeneric k σ) (u : SitedFieldEmbedding M Ω)
    (le : u.range ≤ k) (e : u.comp i = σ.comp (CoverField.of N).sqConst) : Nonempty (ContainsCurveConstants R h.surface.k h.surface.σ) := by
  obtain ⟨j, eq⟩ := a
  obtain ⟨v, m⟩ : ∃ v : SitedFieldEmbedding M (k ⊔ σ.range).lin, ∀ {ι : Type} [Finite ι] (X : M.Sub ι), (k ⊔ σ.range).incl (v X) = u X :=
    ⟨_, u.incl_codRestrict fun _ _ X => SubField.sup_left (le (u.range_self X))⟩
  exact ⟨rich, h.surface.generic, h.surface.gen, v.compPartialFieldEmb j, fun _ => (congrArg (k ·) (m _)).mpr (le (u.range_self _)),
    fun C => (k ⊔ σ.range).incl.eq_iff.1 ((m _).trans (((congrArg (u ·) (eq C)).trans congr($e C)).trans (h.incl_surface _).symm))⟩

theorem exists_square_emb {F : CoverField L} [IsCover F] {k' : SubField Ω'} {σ : SitedFieldEmbedding F.Sq Ω} {σ' : SitedFieldEmbedding F.Sq Ω'} (h : Closed.IsGeneric k σ) (h' : Closed.IsGeneric k' σ')
    (gen : k ⊔ σ.range = ⊤) (j : PartialFieldEmb k Ω') (le : j.range ≤ k') (e : ∀ ⦃ι : Type⦄ [Finite ι] (C : (Const L).Sub ι), σ' (F.sqConst C) = j (σ (F.sqConst C))) :
    ∃ τ : SitedFieldEmbedding Ω Ω', (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄, k X → τ X = j X) ∧ ∀ ⦃ι : Type⦄ [Finite ι] (A : F.Sq.Sub ι), τ (σ A) = σ' A := by
  obtain ⟨u, a, b, r⟩ := exists_sup (σ.comp (leg F false)) j (σ'.comp (leg F false)) fun _ _ A _ x =>
    (h.isLeg false).unique (by simpa using e) A x ((h'.isLeg false).rk_eq · A (le (j.range_apply.2 ⟨_, x, rfl⟩)))
  obtain ⟨v, c, d, -⟩ := exists_sup (σ.comp (leg F true)) u (σ'.comp (leg F true)) fun _ _ A _ x =>
    (h.isLeg_sup true).unique (j := u) (fun _ _ C => by simpa using (e C).trans (a (h.const C)).symm) A x
      ((h'.isLeg_sup true).rk_eq · A (r.trans_le (sup_le_sup_right le _) (u.range_apply.2 ⟨_, x, rfl⟩)))
  let τ := v.after (.id Ω) fun _ _ _ => ((sup_legs k σ true).trans gen).ge trivial
  refine ⟨τ, fun _ _ _ x => (c (SubField.sup_left x)).trans (a x), fun _ _ A => range_le_of_legs (E := .equalizer (τ.comp σ) σ') (σ := .id F.Sq) ?_ ((SitedFieldEmbedding.id _).range_self A)⟩
  rintro (_ | _) _ _ A
  exacts [(c (SubField.sup_right ((σ.comp _).range_self A))).trans (b A), d A]

end FormsAsCovers.Summit.Prime

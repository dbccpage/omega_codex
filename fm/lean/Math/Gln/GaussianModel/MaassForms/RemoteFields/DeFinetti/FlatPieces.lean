import Gln.GaussianModel.Foundations.Nullstellensatz.DeFinetti.Subquotient
import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Main

noncomputable section
namespace Maass.Remote.DeFinettiTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz GaussianFoundations.Nullstellensatz.DeFinettiTheory Equiv Lin.Sub

variable {K L N H H' : Lin} [Tensor K] [Tensor L] [Sited N] [Sited H] [Sited H'] {α ι : Type} [Finite α] [Finite ι] {R : Set Site}

structure Part (j : SitedFieldEmbedding K N) where
  F : Lin
  [sited : Sited F]
  k : SitedFieldEmbedding K F
  σ : SitedFieldEmbedding F N
  flat : FlatExt k
  comm {ι : Type} [Finite ι] (X : K.Sub ι) : σ (k X) = j X

attribute [instance] Part.sited

namespace Part
variable {j : SitedFieldEmbedding K N} (U : Part j)

def has : Class N where
  Mem X := ∃ Y, U.σ Y = X
  top := ⟨⊤, by simp⟩
  inf := fun ⟨X, x⟩ ⟨Y, y⟩ => ⟨X ⊓ Y, by simp [x, y]⟩
  map {_ _ _ _ f _} := fun ⟨X, x⟩ => ⟨X.map f, by simp [x]⟩
  comap {_ _ _ _ f _} := fun ⟨X, x⟩ => ⟨X.comap f, by simp [x]⟩

theorem has_perm (g) {X : N.Sub ι} : U.has X → U.has (perm g X) := fun ⟨Y, y⟩ => ⟨perm g Y, by simp [y]⟩

theorem exists_le (C : Class N) (st : ∀ {ι : Type} [Finite ι] (g) {X : N.Sub ι}, C X → C (perm g X))
    (m : ∀ {ι : Type} [Finite ι] (X : K.Sub ι), C (j X)) : ∃ V : Part j, ∀ {ι : Type} [Finite ι] {X : N.Sub ι}, V.has X ↔ U.has X ∧ C X := by
  let D : Class U.F := ⟨fun X => C (U.σ X), by simp, fun x y => by simpa using C.inf x y, fun x => by simpa using C.map x, fun x => by simpa using C.comap x⟩
  obtain ⟨F, _, σ, e⟩ := exists_fEmb_class D fun g _ x => by simpa [D] using st g x
  obtain ⟨k, q⟩ := exists_fEmb_lift σ U.k fun _ _ X => e.1 (by simpa [D, U.comm] using m X)
  refine ⟨⟨F, k, U.σ.comp σ, .of_comp σ (q ▸ U.flat), fun X => by simp [← U.comm, ← q]⟩, ?_, ?_⟩
  · rintro ⟨Y, rfl⟩; exact ⟨⟨_, rfl⟩, e.2 ⟨_, rfl⟩⟩
  · rintro ⟨⟨Y, rfl⟩, c⟩; exact (e.1 c).imp fun _ => congrArg (U.σ ·)

end Part

theorem exists_fEmb_hides {F : Lin} [Sited F] (σ : SitedFieldEmbedding F N) (c : R.Countable) {i : SitedFieldEmbedding F H} {i' : SitedFieldEmbedding N H'} {b b'} (h : Hides R i b)
    (h' : Hides R i' b') : ∃ τ : SitedFieldEmbedding H H', ∀ {ι : Type} [Finite ι] (X : F.Sub ι), τ (b X) = b' (σ X) ∧ τ (i X) = i' (σ X) := by
  have inv {ι : Type} [Finite ι] (Y : F.Sub ι) : (b.toPartialRankEmbedding ⊤).symm (b Y) = Y := (b.toPartialRankEmbedding ⊤).symm_apply_apply trivial
  have m ⦃ι : Type⦄ [Finite ι] ⦃X : H.Sub ι⦄ (x : On Rᶜ X) : (b.toPartialRankEmbedding ⊤).range ((Emb.id H).toPartialRankEmbedding (On Rᶜ) X) := (h.onto x).imp fun _ e => ⟨trivial, e⟩
  obtain ⟨τ, q⟩ := exists_fEmb_of_off c ((b'.comp σ.toEmb).compPEmb ((b.toPartialRankEmbedding ⊤).symm.comp _ m)) (fun _ => h'.on (by simp)) fun x f => by
    obtain ⟨X, rfl⟩ := h.onto x
    simp only [Emb.compPEmb_apply, PartialRankEmbedding.comp_apply, Emb.toPEmb_apply, Emb.id_apply, ← h.map_perm X f, inv]; simp [h'.map_perm _ f]
  have e {ι : Type} [Finite ι] (X : F.Sub ι) : τ (b X) = b' (σ X) := (q (h.on (by simp))).trans (congrArg (b' <| σ ·) (inv X))
  refine ⟨τ, fun X => ⟨e X, ?_⟩⟩
  obtain ⟨g, x⟩ := exists_on_compl c X
  have := e (perm g X); rw [h.off x, h'.off (σ.on x)] at this
  simpa using this

theorem exists_emb_subquot (τ : Emb H H') (S : Subquot H α) (T : Subquot H' α) (hb : τ S.bot = T.bot) (ht : τ S.top = T.top) :
    ∃ σ : Emb S.lin T.lin, ∀ {ι : Type} [Finite ι] (Y : S.lin.Sub ι), T.lift (σ Y) = τ (S.lift Y) := by
  have e {ι : Type} [Finite ι] (Y : S.lin.Sub ι) : T.lift (T.induce (τ (S.lift Y))) = τ (S.lift Y) :=
    T.lift_induce_of_le (by simpa [hb] using τ.mono (S.le_lift Y)) (by simpa [ht] using τ.mono (S.lift_le Y))
  exact ⟨⟨.mk' (fun Y => T.induce (τ (S.lift Y))) (fun _ _ => T.lift_inj.1 (by rw [e]; simp [e]))
    (fun _ _ => T.lift_inj.1 (by rw [e]; simp [e, S.lift_map, T.lift_map, hb])) (fun _ _ => T.lift_inj.1 (by rw [e]; simp [e, S.lift_comap, T.lift_comap, ht])),
    fun Y => show rk (T.induce _) = _ by simp [S.rk_eq, T.rk_eq, e, Subquot.size, ← hb, ← ht]⟩, e⟩

theorem exists_piece [Complete K] [Complete L] [Complete N] (e : SitedFieldEmbedding K L) (rK : Rich K) (rL : Rich L) {j : SitedFieldEmbedding L N} (flat : FlatExt j)
    (c : R.Countable) (S : Subquot N α) (ob : On R S.bot) (ot : On R S.top) : ∃ p : Piece j R S,
      (S.bot = ⊥ ∨ S.top = ⊤ → ∀ {ι : Type} [Finite ι] (X Y : N.Sub ι), p.ψ (X ⊓ Y) = p.ψ X ⊓ p.ψ Y ∨ p.ψ (X ⊔ Y) = p.ψ X ⊔ p.ψ Y) ∧
      ∀ U : Part (j.comp e), U.has S.bot → U.has S.top → ∃ V : Part (p.i.comp e), ∀ X, U.has X → V.has (p.χ X) := by
  obtain ⟨H, _, i, b, h⟩ := exists_hides N c
  have := complete_of_hides h c
  let Q : Subquot H α := ⟨b S.bot, b S.top, by simpa [lt_iff_le_not_ge] using S.lt⟩
  have hb : On ∅ Q.bot := h.on (On.inl ob)
  have ht : On ∅ Q.top := h.on (On.inl ot)
  have size : S.size = Q.size := by simp [Subquot.size, Q]
  let _ := subquotSited Q hb ht
  obtain ⟨k, f, ek⟩ := FlatTheory.subquot Q hb ht rL (FlatTheory.hides flat c h)
  have lp {ι : Type} [Finite ι] (g) (Y : Q.lin.Sub ι) : Q.lift (perm g Y) = perm g (Q.lift Y) := lift_induce_perm Q hb ht g Y
  have mp {ι : Type} [Finite ι] (g) (X : H.Sub ι) : Q.lax (perm g X) = perm g (Q.lax X) :=
    Q.lift_inj.1 (by rw [lp]; simp [Q.lax_apply, Q.lift_induce, On.fixed hb, On.fixed ht])
  have r (X : N.Sub Unit) (Z : N.Sub α) : rk ((b X).pow α ⊓ b Z) = rk (X.pow α ⊓ Z) := by rw [← b.rk_eq (_ ⊓ _)]; simp
  have rχ (X : N.Sub Unit) : S.size * rk (Q.lax (b X)) = rk (X.pow α ⊓ S.top) - rk (X.pow α ⊓ S.bot) := by
    rw [size, ← r, ← r]; simpa [Nullstellensatz.DeFinettiTheory.above, reindex_right_unit] using rk_lax_inf Q (b X) ⊤
  obtain ⟨χ, q⟩ : ∃ χ : Flag.Map (N.Sub Unit) (Q.lin.Sub Unit), ∀ X, χ X = Q.lax (b X) := by
    refine ⟨⟨fun X => Q.lax (b X), fun _ _ l => Q.lax.mono (b.mono l), by simp, by simp, S.size⁻¹ * Nat.card α, fun X Y l => ?_⟩, fun _ => rfl⟩
    have l' : X.pow α ≤ Y.pow α := by gcongr
    have := Flag.rectangle l' (le_top (a := S.top)); simp only [inf_top_eq, rk_pow] at this
    rw [mul_assoc, le_inv_mul_iff₀ S.size_pos]; linarith [rχ X, rχ Y, rk_mono (inf_le_inf_right S.bot l')]
  refine ⟨⟨Q.lin, k, f, Q.lax.comp i.toLax, χ, by simp [ek], by simp [mp], fun {ι _ X} o => ?_, by simp +contextual [q, h.off],
    fun X f => by simp [q, h.map_perm X f, mp], fun o => ?_, fun X => q X ▸ rχ X, fun {T Y} t d y => ?_⟩, fun s ι _ X Y => ?_, fun U ⟨A, hA⟩ ⟨B, hB⟩ => ?_⟩
  · rw [size, ← b.rk_eq, ← b.rk_eq (X.tens _)]; refine (Q.rk_induce _).trans ?_
    simp [tens, h.off o, Q]
  · obtain ⟨U, l, u, o⟩ := h.on o
    exact ⟨U, l, u, fun g f => by simp [q, ← mp, o g f]⟩
  · obtain ⟨U, l, u, y⟩ := On.exists_countable y
    replace y : On U (Nullstellensatz.DeFinettiTheory.above Q Y) := (On U).reindex ((on_iff u).2 fun k f => by rw [← lp, On.fixed y f])
    obtain ⟨g, fix, off⟩ := exists_copy t u (c.union t) (disjoint_compl_right.mono_right l)
    rw [Set.disjoint_union_left] at off
    obtain ⟨Z, z⟩ := h.onto (On.compl (On.image y g) off.1)
    refine ⟨Z, On.compl ((h.on_iff c).1 (z ▸ On.image y g)) (d.symm.union_right off.2), b.le_iff.1 ?_, b.le_iff.1 ?_, fun X x => ?_⟩
    · rw [z]; exact (On.fixed hb (by simp)).ge.trans ((perm g).mono ((reindex_right_unit _).ge.trans (Lin.Sub.comap_mono _ (Q.le_lift Y))))
    · rw [z]; exact le_trans ((perm g).mono ((Lin.Sub.comap_mono _ (Q.lift_le Y)).trans (reindex_right_unit _).le)) (On.fixed ht (by simp)).le
    rw [q, size, ← r, ← r, z]; refine (rk_lax_inf Q (b X) Y).trans ?_
    rw [← (perm g).rk_eq (_ ⊓ Nullstellensatz.DeFinettiTheory.above Q Y)]; simp [On.fixed (h.on x) fix, Q]
  · simp only [Lax.comp_apply, Hom.map_inf, Hom.map_sup, Q.lax_apply, left_inf, left_sup]
    exact s.imp (fun s => Q.induce_inf (by simp [Q, s]) _) fun s => Q.induce_sup (by simp [Q, s]) _
  obtain ⟨H₀, _, i₀, b₀, h₀⟩ := exists_hides U.F c
  obtain ⟨τ, t⟩ := exists_fEmb_hides U.σ c h₀ h
  let Q₀ : Subquot H₀ α := ⟨b₀ A, b₀ B, by simpa [lt_iff_le_not_ge, ← hA, ← hB] using S.lt⟩
  have hb₀ : On ∅ Q₀.bot := h₀.on (On.inl (U.σ.on_iff.1 (hA ▸ ob)))
  have ht₀ : On ∅ Q₀.top := h₀.on (On.inl (U.σ.on_iff.1 (hB ▸ ot)))
  let _ := subquotSited Q₀ hb₀ ht₀
  have lp₀ {ι : Type} [Finite ι] (g) (Y : Q₀.lin.Sub ι) : Q₀.lift (perm g Y) = perm g (Q₀.lift Y) := lift_induce_perm Q₀ hb₀ ht₀ g Y
  obtain ⟨k₀, f₀, e₀⟩ := FlatTheory.subquot Q₀ hb₀ ht₀ rK (FlatTheory.hides U.flat c h₀)
  have tb : τ Q₀.bot = Q.bot := by simp [Q₀, Q, t, hA]
  have tt : τ Q₀.top = Q.top := by simp [Q₀, Q, t, hB]
  obtain ⟨σ, s⟩ := exists_emb_subquot τ.toEmb Q₀ Q tb tt
  have l {ι : Type} [Finite ι] (X : H₀.Sub ι) : σ (Q₀.lax X) = Q.lax (τ X) :=
    Q.lift_inj.1 (by rw [s]; simp [Subquot.lax_apply, Subquot.lift_induce, tb, tt])
  exact ⟨⟨Q₀.lin, k₀, ⟨σ, fun g Y => Q.lift_inj.1 (by rw [s, lp, lp₀, s]; simp)⟩, f₀, fun X => by simp [e₀, l, t, U.comm, ek]⟩,
    fun _ ⟨X, x⟩ => ⟨Q₀.lax (b₀ X), by simp [l, t, x, q]⟩⟩

end Maass.Remote.DeFinettiTheory

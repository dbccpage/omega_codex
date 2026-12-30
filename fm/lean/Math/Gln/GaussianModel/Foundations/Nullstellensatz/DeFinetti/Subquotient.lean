import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Defs
import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.MeanField

noncomputable section
namespace GaussianFoundations.Nullstellensatz.DeFinettiTheory
open Galois Equiv Lin.Sub Filter Topology

variable {K L N : Lin} [Tensor K] [Sited L] [Sited N] {α : Type} [Finite α] {R : Set Site} {j : SitedFieldEmbedding K L}

theorem complete_of_hides [Complete L] {i : SitedFieldEmbedding L N} {b} (h : Hides R i b) (c : R.Countable) : Complete N :=
  ⟨Metric.complete_of_cauchySeq_tendsto fun Y y => by
    obtain ⟨S, s, o⟩ := exists_on_family Y
    obtain ⟨g, d⟩ := Site.exists_disjoint s c
    choose X e using fun n => h.onto (On.compl (On.image (o n) g) d)
    obtain rfl : Y = ((perm g⁻¹).comp b ·) ∘ X := by ext1; simp [e]
    obtain ⟨Z, t⟩ := cauchySeq_tendsto_of_complete (u := X) (((perm g⁻¹).comp b).isometry.isUniformInducing.cauchy_map_iff.1 y)
    exact ⟨_, (((perm g⁻¹).comp b).continuous.tendsto Z).comp t⟩⟩

structure Piece (j : SitedFieldEmbedding K L) (R : Set Site) (S : Subquot L α) where
  N : Lin
  [sited : Sited N]
  [complete : Complete N]
  i : SitedFieldEmbedding K N
  flat : FlatExt i
  ψ : Lax L N
  χ : Flag.Map (L.Sub Unit) (N.Sub Unit)
  const {ι : Type} [Finite ι] (X : K.Sub ι) : ψ (j X) = i X
  ψ_perm {ι : Type} [Finite ι] (g) (X : L.Sub ι) : ψ (perm g X) = perm g (ψ X)
  rk_ψ {ι : Type} [Finite ι] {X : L.Sub ι} : On Rᶜ X → S.size * rk (ψ X) = rk (X.tens S.top) - rk (X.tens S.bot)
  off {X} : On Rᶜ X → χ X = ψ X
  χ_perm {g : Perm Site} (X) : (∀ s ∈ R, g s = s) → χ (perm g X) = perm g (χ X)
  «on» {X T} : On (R ∪ T) X → On T (χ X)
  rk_χ (X) : S.size * rk (χ X) = rk (X.pow α ⊓ S.top) - rk (X.pow α ⊓ S.bot)
  lift {T : Set Site} {Y : N.Sub Unit} : T.Countable → Disjoint R T → On Tᶜ Y → ∃ Z, On Tᶜ Z ∧ S.bot ≤ Z ∧ Z ≤ S.top ∧
    ∀ X, On (R ∪ T) X → S.size * rk (χ X ⊓ Y) = rk (X.pow α ⊓ Z) - rk (X.pow α ⊓ S.bot)

attribute [instance] Piece.sited Piece.complete

def above (S : Subquot L α) (Y : S.lin.Sub Unit) : L.Sub α := (S.lift Y).reindex (.punitProd α)

omit [Sited L] in
theorem reindex_right_unit (X : L.Sub α) : (X.right Unit).reindex (.punitProd α) = X := by ext; simp

theorem rk_lax_inf (S : Subquot L α) (X : L.Sub Unit) (Y : S.lin.Sub Unit) :
    S.size * rk (S.lax X ⊓ Y) = rk (X.pow α ⊓ above S Y) - rk (X.pow α ⊓ S.bot) := by
  have h := S.rk_induce (S.lift Y ⊓ X.left α)
  have e : (X.left α).reindex (.punitProd α) = X.pow α := by ext; simp
  rw [S.induce_inf (S.le_lift _), S.induce_lift, ← S.lax_apply, inf_comm, inf_comm (S.lift _), inf_assoc, inf_assoc,
    inf_eq_left.2 (S.lift_le Y), inf_eq_right.2 (S.le_lift Y)] at h
  rw [h, ← rk_reindex (.punitProd α), ← rk_reindex (.punitProd α) (_ ⊓ S.bot.right Unit), reindex_inf, reindex_inf, e, reindex_right_unit, above]

theorem nonempty_piece [FlatTheory] [Complete K] [Complete L] (rich : Rich K) (flat : FlatExt j) (c : R.Countable) (S : Subquot L α)
    (ob : On R S.bot) (ot : On R S.top) : Nonempty (Piece j R S) := by
  obtain ⟨H, _, i, b, h⟩ := exists_hides L c
  have := complete_of_hides h c
  let Q : Subquot H α := ⟨b S.bot, b S.top, by simpa [lt_iff_le_not_ge] using S.lt⟩
  have hb : On ∅ Q.bot := h.on (On.inl ob)
  have ht : On ∅ Q.top := h.on (On.inl ot)
  have size : S.size = Q.size := by simp [Subquot.size, Q]
  let _ := subquotSited Q hb ht
  obtain ⟨k, f, e⟩ := FlatTheory.subquot Q hb ht rich (FlatTheory.hides flat c h)
  have lp {ι : Type} [Finite ι] (g) (Y : Q.lin.Sub ι) : Q.lift (perm g Y) = perm g (Q.lift Y) := lift_induce_perm Q hb ht g Y
  have mp {ι : Type} [Finite ι] (g) (X : H.Sub ι) : Q.lax (perm g X) = perm g (Q.lax X) :=
    Q.lift_inj.1 (by rw [lp]; simp [Q.lax_apply, Q.lift_induce, On.fixed hb, On.fixed ht])
  have r (X : L.Sub Unit) (Z : L.Sub α) : rk ((b X).pow α ⊓ b Z) = rk (X.pow α ⊓ Z) := by rw [← b.rk_eq (_ ⊓ _)]; simp
  have rχ (X : L.Sub Unit) : S.size * rk (Q.lax (b X)) = rk (X.pow α ⊓ S.top) - rk (X.pow α ⊓ S.bot) := by
    rw [size, ← r, ← r]; simpa [above, reindex_right_unit] using rk_lax_inf Q (b X) ⊤
  obtain ⟨χ, q⟩ : ∃ χ : Flag.Map (L.Sub Unit) (Q.lin.Sub Unit), ∀ X, χ X = Q.lax (b X) := by
    refine ⟨⟨fun X => Q.lax (b X), fun _ _ l => Q.lax.mono (b.mono l), by simp, by simp, S.size⁻¹ * Nat.card α, fun X Y l => ?_⟩, fun _ => rfl⟩
    have l' : X.pow α ≤ Y.pow α := by gcongr
    have := Flag.rectangle l' (le_top (a := S.top)); simp only [inf_top_eq, rk_pow] at this
    rw [mul_assoc, le_inv_mul_iff₀ S.size_pos]; linarith [rχ X, rχ Y, rk_mono (inf_le_inf_right S.bot l')]
  refine ⟨Q.lin, k, f, Q.lax.comp i.toLax, χ, by simp [e], by simp [mp], fun {ι _ X} o => ?_, by simp +contextual [q, h.off],
    fun X f => by simp [q, h.map_perm X f, mp], fun o => ?_, fun X => q X ▸ rχ X, fun {T Y} t d y => ?_⟩
  · rw [size, ← b.rk_eq, ← b.rk_eq (X.tens _)]; refine (Q.rk_induce _).trans ?_
    simp [tens, h.off o, Q]
  · obtain ⟨U, l, u, o⟩ := h.on o
    exact ⟨U, l, u, fun g f => by simp [q, ← mp, o g f]⟩
  obtain ⟨U, l, u, y⟩ := On.exists_countable y
  replace y : On U (above Q Y) := (On U).reindex ((on_iff u).2 fun k f => by rw [← lp, On.fixed y f])
  obtain ⟨g, fix, off⟩ := exists_copy t u (c.union t) (disjoint_compl_right.mono_right l)
  rw [Set.disjoint_union_left] at off
  obtain ⟨Z, z⟩ := h.onto (On.compl (On.image y g) off.1)
  refine ⟨Z, On.compl ((h.on_iff c).1 (z ▸ On.image y g)) (d.symm.union_right off.2), b.le_iff.1 ?_, b.le_iff.1 ?_, fun X x => ?_⟩
  · rw [z]; exact (On.fixed hb (by simp)).ge.trans ((perm g).mono ((reindex_right_unit _).ge.trans (Lin.Sub.comap_mono _ (Q.le_lift Y))))
  · rw [z]; exact le_trans ((perm g).mono ((Lin.Sub.comap_mono _ (Q.lift_le Y)).trans (reindex_right_unit _).le)) (On.fixed ht (by simp)).le
  rw [q, size, ← r, ← r, z]; refine (rk_lax_inf Q (b X) Y).trans ?_
  rw [← (perm g).rk_eq (_ ⊓ above Q Y)]; simp [On.fixed (h.on x) fix, Q]

end GaussianFoundations.Nullstellensatz.DeFinettiTheory

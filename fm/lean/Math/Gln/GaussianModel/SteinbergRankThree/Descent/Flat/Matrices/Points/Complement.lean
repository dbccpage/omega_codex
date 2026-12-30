import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.NaturalTests
import Gln.GaussianModel.MaassForms.RichFields.Hall
import Gln.GaussianModel.MaassForms.RichFields.Cancellation
import Gln.GaussianModel.MaassForms.RichFields.CountableSaturation
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

namespace SteinbergRankThree.Descent.Matrices

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Filter Set

variable {L : Lin} {κ : Type} [Finite κ] {U P : Set Site} {X W : L.Sub κ}

theorem isCompl_iff_rk [Ranked L] : IsCompl X W ↔ rk W = Nat.card κ - rk X ∧ rk (X ⊓ W) = 0 := by
  rw [isCompl_iff, _root_.disjoint_iff, codisjoint_iff, ← rk_eq_zero, ← rk_eq_card]
  have := rk_sup_add_inf X W
  grind

@[simp] theorem isCompl_emb [Ranked L] {N : Lin} [Ranked N] (σ : Emb L N) : IsCompl (σ X) (σ W) ↔ IsCompl X W := by
  simp only [isCompl_iff_rk, ← Hom.map_inf, σ.rk_eq]

variable [Tensor L] (u : U.Countable) (p : P.Countable)
include u p

theorem stable_of_isCompl (o : On (U ∪ P) X) (w : On Uᶜ W) (c : IsCompl X W) : Stable P (rk X) 0 X := fun B b => by
  obtain ⟨R, l, r, b⟩ := On.exists_countable b
  obtain ⟨T, l', t, w⟩ := On.exists_countable w
  obtain ⟨g, f, d⟩ := exists_perm_disjoint (u.union p) t (r.mono (sdiff_subset (t := U ∪ P))) disjoint_sdiff_left
  have i : Indep (perm g W) B := On.indep (On.image w g) b <| disjoint_left.2 fun s m k => by
    have : s ∈ U := by have := disjoint_right.1 d m; have := l k; grind
    obtain ⟨a, m, e⟩ := m
    exact l' m (g.injective (e.trans (f s (.inl this)).symm) ▸ this)
  rw [← isCompl_emb (perm g), On.fixed o f] at c
  have e := rk_sup_add_inf (X ⊓ B.pow κ) (perm g W ⊓ B.pow κ)
  have k : rk (X ⊓ B.pow κ ⊔ perm g W ⊓ B.pow κ) ≤ rk (B.pow κ) := rk_mono (by simp)
  rw [(c.1.mono inf_le_left inf_le_left).eq_bot, rk_bot, rk_inf_pow i, (isCompl_iff_rk.1 c).1] at e
  rw [rk_pow] at k; linarith

theorem exists_near_compl [Complete L] [IsRich L] (d : Disjoint U P) (o : On (U ∪ P) X) (h : Stable P (rk X) 0 X) {ε : ℝ} (pos : 0 < ε) :
    ∃ W, On Uᶜ W ∧ rk W = Nat.card κ - rk X ∧ rk (X ⊓ W) < ε := by
  obtain _ | _ := isEmpty_or_nonempty κ
  · have : rk X = 0 := le_antisymm (by simpa using rk_le_card X) (rk_nonneg _)
    exact ⟨⊥, Class.bot _, by simp [rk_bot, this], by simpa [rk_bot]⟩
  have n : (0 : ℝ) < Nat.card κ := mod_cast Nat.card_pos
  obtain ⟨Φ, f, off⟩ : ∃ Φ : L.Sub (κ ⊕ Unit), IsPacking Φ ∧ On (U ∪ P)ᶜ Φ := by
    obtain ⟨Φ, f, -⟩ := (rich_top (Ω := L)).packings κ
    obtain ⟨g, off⟩ := exists_on_compl (u.union p) Φ
    exact ⟨_, f.perm g, off⟩
  obtain ⟨R, l, r, off⟩ := On.exists_countable off
  have base : On R (packBase Φ) := Class.packBase _ off
  have i : Indep X Φ := by sites
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt pos (2 * Nat.card κ)
  have lo : 0 ≤ 1 - rk X / Nat.card κ := sub_nonneg.2 ((div_le_one n).2 (rk_le_card X))
  have hi : 1 - rk X / Nat.card κ ≤ rk (⊤ : L.Sub Unit) := by simpa using div_nonneg (rk_nonneg X) n.le
  obtain ⟨Q, G, C, -, g, d', hall, near⟩ := exists_isHall (J := fun _ : Unit => pack Φ X) rich_top (p.union r) u trivial (Class.top _) lo hi pos (by simp)
  obtain ⟨J, m, near⟩ := (near ()).2
  have key : rk (G ⊓ pack Φ X) ≤ 2 * δ := by
    have k := hall.near (X := ⊤) (Class.top _) m (pack Φ X)
    rw [g, hallRank_eq (Class.top _) (Class.top _) hi] at k
    simp only [pow_unit, top_inf_eq, rk_top, Nat.card_unique, Nat.cast_one, sub_sub_cancel, Hall.surplus, excess_eq_rank_sub_rank_inf₂, g] at k
    have b := Hall.crowd_off (S := P ∪ R) (c := rk X / Nat.card κ) (K := pack Φ X)
    generalize Hall.crowd _ _ (pack Φ X) = B at k b
    have e := f.rk_pack (X := X ⊓ B.pow κ) (by sites)
    rw [f.packs.pack_inf_pow (by sites), pow_unit] at e
    linear_combination k + e + near + h (B := B) (by sites) / (Nat.card κ : ℝ)
  have on := hall.on_sites
  have w : On (P ∪ R ∪ Q) (unpack Φ G) := Class.unpack _ (by sites) on
  obtain ⟨c, new⟩ := exists_cancel f.base_ne_bot.bot_lt r (Class.bot _) base ((u.union p).union hall.countable)
  have down {Y : L.Sub κ} (y : On c.newᶜ Y) : rk (c.down Y) = Nat.card κ * rk (Y ⊓ (packBase Φ).pow κ) := by
    simp [c.rk_down y, f.rk_base, rk_bot, mul_comm]
  have := c.disjoint
  refine ⟨c.down (unpack Φ G), On.mono (c.on_down w) (by sites), ?_, ?_⟩
  · rw [down (by sites), inf_eq_left.2 (f.packs.unpack_le G), f.packs.rk_unpack, g]; field_simp
  rw [inf_comm, ← c.down_inf_off (Y := X) (by sites) (by simp), down (by sites), inf_assoc, ← f.packs.unpack_pack, ← f.packs.unpack_inf,
    f.packs.rk_unpack]
  nlinarith

theorem exists_compl {I : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, Complete (K i)]
    [∀ i, IsRich (K i)] {X : (FieldUltraproduct 𝒰 K).Sub κ} (d : Disjoint U P) (o : On (U ∪ P) X) (h : Stable P (rk X) 0 X) : ∃ W, On Uᶜ W ∧ IsCompl X W := by
  obtain ⟨W, w, e⟩ := FieldUltraproduct.exists_ranks (𝒰 := 𝒰) (K := K) (K' := K) (ι := fun _ : Unit => κ) (κ := fun _ : Bool => κ) (fun _ _ => ⊤) (fun _ => Uᶜ)
    (fun b W => cond b ⊤ X ⊓ W ()) (cond · (Nat.card κ - rk X) 0) (fun _ => by internal) fun _ ε pos => by
      obtain ⟨W, w, r, l⟩ := exists_near_compl u p d o h pos
      exact ⟨fun _ => W, by simpa, fun b _ => by cases b <;> simpa [r, abs_of_nonneg]⟩
  exact ⟨W (), (w ()).2, isCompl_iff_rk.2 ⟨by simpa using e true, e false⟩⟩

end SteinbergRankThree.Descent.Matrices

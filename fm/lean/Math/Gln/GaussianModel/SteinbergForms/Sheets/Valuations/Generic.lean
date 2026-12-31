import Gln.GaussianModel.SteinbergForms.Sheets.Valuations.EqualMassCells
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Points
import Gln.GaussianModel.MaassForms.RichFields.Complement

noncomputable section

namespace SteinbergForms.Sheets.Valuations
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass SteinbergRankThree.Constants Filter Topology
variable {L Ω Ω' k K : Lin} [World L] [Tensor Ω] [Tensor Ω'] [Tensor k] [Complete k] [Tensor K] {Z : GaussianFoundations.Flow} {S : Set Site} {ε : ℝ}
  {Θ : GaussianFoundations.Integers.Theta L} {N : GaussianFoundations.Integers.Cover Θ Z} {X : L.Sub Unit} {ι : Type} [Finite ι] {A : L.Sub ι}

namespace Cell
variable (c : Cell N S X ε) (ξ : PartialFieldEmb N.field Ω)

theorem pos : 0 < 1 - rk c.K := pos_of_mul_pos_right (c.card.symm ▸ one_pos) c.n.cast_nonneg

theorem mul_rk_le {U : Ω.Sub Unit} {d : ℝ} (h : ∀ i, exc U (ξ (N.act (c.z i) c.K)) ≤ d) : (1 - rk c.K) * rk U ≤ d := by
  have (n : ℕ) : exc U ((Finset.range n).inf fun i => ξ (N.act (c.z i) c.K)) ≤ n * d := by
    induction n with
    | zero => simp [exc]
    | succ n i => grw [Finset.range_add_one, Finset.inf_insert, excess_inf_le₂, i, h]; simp; linarith
  have := this c.n
  rw [← ξ.map_finsetInf fun _ _ => N.act.mem _ c.mem, c.inf_eq, ξ.map_bot, excess_bot₂] at this
  linear_combination mul_le_mul_of_nonneg_left this c.pos.le + d * c.card

theorem mul_rank_le_excess_sections {Y : Ω.Sub Unit} (y : On S Y) : (1 - rk c.K) * rk (ξ c.Γ ⊓ Y) ≤ exc (ξ c.Γ ⊓ Y) (ξ c.K) + ε * (1 - rk c.K) := c.mul_rk_le ξ fun i => by
  obtain ⟨P, P', D, m, h⟩ := c.divides i
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [(h.map ξ (N.act.constants_le c.neutral) c.mem (N.act.mem _ c.mem) m).rk_le y]

theorem excess_sections_sup_le₂ (x : N.field X) : exc (ξ c.Γ) (ξ X ⊔ ξ c.K) ≤ ε * (1 - rk c.K) := by
  rw [← ξ.map_sup x c.mem, ξ.exc_apply_apply (N.act.constants_le c.neutral) (N.field.sup x c.mem)]; exact c.values

theorem excess_sections_inf_le (x : N.field X) (o : On S X) {Y : Ω.Sub Unit} (y : On S Y) : exc (ξ c.Γ ⊓ Y) (ξ X ⊓ Y ⊔ ξ c.K) ≤ ε * (1 - rk c.K) := by
  rw [inf_sup_cell (X := ξ X) (K := ξ c.K) (ξ.toPPoint.on x o) y (ξ.toPPoint.on c.mem c.off)]
  exact (excess_inf_inf ..).trans (by simpa [excess_eq_zero₂.2 (le_sup_left (a := Y))] using c.excess_sections_sup_le₂ ξ x)

theorem exc_le_exc_sup_add (U : Ω.Sub Unit) {B : Ω.Sub Unit} (b : On S B) : exc U (ξ c.K) ≤ exc U (B ⊔ ξ c.K) + rk B * (1 - rk c.K) := by
  have := excess_sup_sup_eq_mul_one_sub_rank (K := ξ c.K) b (Class.bot _) (ξ.toPPoint.on c.mem c.off)
  rw [bot_sup_eq, excess_bot₂, ξ.rk_eq c.mem] at this
  exact this ▸ excess_triangle₄ ..
end Cell

variable [GaussianFoundations.Integers.Large L] (𝓔 : Enlargement N k K)

theorem exists_pack [Nonempty ι] (s : S.Countable) : ∃ (Φ : L.Sub (ι ⊕ Unit)) (Ψ : _), IsPacking Ψ ∧ On Sᶜ Ψ ∧ Neutral Φ ∧ 𝓔.base Φ = Ψ :=
  let ⟨Φ, p, b, z, o⟩ := exists_fresh_packing L ι s
  have n : Neutral Φ := ⟨b, z⟩
  ⟨Φ, _, (GaussianFoundations.PPoint.ofPEmb 𝓔.base.toPartialRankEmbedding le_rfl 𝓔.base.map_perm).isPacking n p, 𝓔.base.toPPoint.on n o, n, rfl⟩

theorem map_pack (ξ : PartialFieldEmb N.field Ω) {Φ : L.Sub (ι ⊕ Unit)} (n : Neutral Φ) (a : N.field A) : ξ (pack Φ A) = pack (ξ Φ) (ξ A) := by
  have : N.field Φ := N.act.constants_le n
  simp (disch := in_class) only [pack, ξ.map_map, ξ.map_inf, ξ.map_comap]

theorem Cell.rk_inf_le (c : Cell N S X ε) (x : N.field X) (o : On S X) {Y : k.Sub Unit} (y : On S Y) :
    rk (𝓔.old X ⊓ 𝓔.const Y) ≤ rk (𝓔.base c.Γ ⊓ Y) + 2 * ε := by
  have b := (c.mul_rk_le 𝓔.old (U := 𝓔.const (𝓔.base c.Γ ⊔ Y)) fun i => by
    rw [excess_eq_rank_sub_rank_inf₂, inf_comm, 𝓔.rk_act_inf _ c.mem, inf_comm, ← excess_eq_rank_sub_rank_inf₂]).trans
    (c.exc_le_exc_sup_add 𝓔.old _ (B := 𝓔.old X ⊔ 𝓔.const Y) (Class.sup _ (𝓔.old.toPPoint.on x o) (𝓔.const.on y)))
  grw [Emb.rk_eq, Hom.map_sup, sup_right_comm, excess_sup_right_le, ← 𝓔.eq_const_base c.neutral, c.excess_sections_sup_le₂ 𝓔.old x] at b
  have u := rk_sup_add_inf (𝓔.old X) (𝓔.const Y); have v := rk_sup_add_inf (𝓔.base c.Γ) Y
  rw [𝓔.old.rk_eq x, Emb.rk_eq] at u; rw [𝓔.base.rk_eq c.neutral] at v
  exact le_of_mul_le_mul_left (by linear_combination b + (1 - rk c.K) * (u - v) + mul_le_mul_of_nonneg_left c.large c.pos.le) c.pos

variable {e : PartialFieldEmb N.field Ω} {j : SitedFieldEmbedding k Ω} (h : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, Neutral X → e X = j (𝓔.base X))
include h

theorem le_rk_inf (x : N.field X) (Y : k.Sub Unit) : rk (𝓔.old X ⊓ 𝓔.const Y) ≤ rk (e X ⊓ j Y) := le_of_forall_pos_le_add fun ε p => by
  obtain ⟨S, s, o, y⟩ := Site.exists_large ((eventually_on X).and (eventually_on Y))
  obtain ⟨c⟩ := nonempty_cell N (ε := ε / 4) x s o (by positivity)
  have a := (c.mul_rank_le_excess_sections e (j.on y)).trans (add_le_add_left (c.exc_le_exc_sup_add e _ (B := e X ⊓ j Y) (Class.inf _ (e.toPPoint.on x o) (j.on y))) _)
  grw [c.excess_sections_inf_le e x o (j.on y), h c.neutral, ← Hom.map_inf, Emb.rk_eq] at a
  exact le_of_mul_le_mul_left (by linear_combination a + mul_le_mul_of_nonneg_left (c.rk_inf_le 𝓔 x o y) c.pos.le) c.pos

variable {ρ : Galois.Point Ω Ω'} (flat : ∀ X Y : k.Sub Unit, exc X Y ≤ exc (ρ (j X)) (ρ (j Y)))
  (const : ∀ X : L.Sub Unit, N.field X → ∃ C, Neutral C ∧ ρ (e X) = ρ (e C))
include flat const

theorem one_le_rk_sup (x : N.field X) {Y : k.Sub Unit} (top : 𝓔.old X ⊔ 𝓔.const Y = ⊤) : 1 ≤ rk (e X ⊔ j Y) := by
  by_contra! l
  obtain ⟨δ, p, r⟩ := exists_pos_add_of_lt' l
  obtain ⟨S, s, o, y⟩ := Site.exists_large ((eventually_on X).and (eventually_on Y))
  obtain ⟨ε, z, small⟩ := exists_pos_mul_lt (lt_min p (mul_pos p p)) 24
  rw [lt_min_iff] at small
  obtain ⟨c⟩ := nonempty_cell N x s o z
  have pos := c.pos
  have gen (U : k.Sub Unit) := c.mul_rk_le 𝓔.old (U := 𝓔.const U) fun i => by rw [excess_eq_rank_sub_rank_inf₂, inf_comm, 𝓔.rk_act_inf _ c.mem, inf_comm, ← excess_eq_rank_sub_rank_inf₂]
  obtain ⟨E, large, few⟩ : ∃ E : k.Sub Unit, 1 - 2 * ε ≤ rk E ∧ exc (j E) (e c.K) ≤ (1 - δ + ε) * (1 - rk c.K) := by
    refine ⟨𝓔.base c.Γ ⊔ Y, ?_, (c.exc_le_exc_sup_add e _ (B := e X ⊔ j Y) (Class.sup _ (e.toPPoint.on x o) (j.on y))).trans ?_⟩
    · have b := (gen (𝓔.base c.Γ ⊓ Y)).trans (c.exc_le_exc_sup_add 𝓔.old _ (B := 𝓔.old X ⊓ 𝓔.const Y) (Class.inf _ (𝓔.old.toPPoint.on x o) (𝓔.const.on y)))
      grw [Emb.rk_eq, Hom.map_inf, ← 𝓔.eq_const_base c.neutral, c.excess_sections_inf_le 𝓔.old x o (𝓔.const.on y)] at b
      have u := rk_sup_add_inf (𝓔.old X) (𝓔.const Y); have v := rk_sup_add_inf (𝓔.base c.Γ) Y
      rw [𝓔.old.rk_eq x, Emb.rk_eq, top, rk_top, Nat.card_unique, Nat.cast_one] at u; rw [𝓔.base.rk_eq c.neutral] at v
      exact le_of_mul_le_mul_left (by linear_combination b + (1 - rk c.K) * (u - v) + mul_le_mul_of_nonneg_left c.large pos.le) pos
    · grw [Hom.map_sup, sup_right_comm, excess_sup_right_le, ← h c.neutral, c.excess_sections_sup_le₂ e x]; linear_combination (1 - rk c.K) * r
  have cut {C} (n : Neutral C) : rk (C ⊓ c.K) ≤ rk C - (1 - rk c.K) * rk C := by
    have m := N.act.constants_le n
    have := gen (𝓔.base C)
    rw [← 𝓔.eq_const_base n, 𝓔.old.exc_apply_apply m c.mem, 𝓔.old.rk_eq m, excess_eq_rank_sub_rank_inf₂] at this; linarith
  have thin := c.small
  generalize 1 - rk c.K = m at pos few cut thin
  have (i : ℕ) : ∃ C : L.Sub Unit, Neutral C ∧ rk C * (1 + i * m) ≤ 1 ∧ exc E (𝓔.base C) ≤ i * m * (1 - δ + ε) := by
    induction i with
    | zero => exact ⟨⊤, Class.top _, by simp, by simp [exc]⟩
    | succ i k =>
      obtain ⟨C, n, a, b⟩ := k
      have mem := N.field.inf (N.act.constants_le n) c.mem
      obtain ⟨D, d, eq⟩ := const _ mem
      have r : rk D = rk (C ⊓ c.K) := by simpa only [Spec.rk_eq, e.rk_eq mem, e.rk_eq (N.act.constants_le d)] using congr(rk $eq.symm)
      refine ⟨D, d, ?_, ?_⟩
      · have : 0 ≤ rk C * (i + 1) * m * m := by have := rk_nonneg C; positivity
        grw [r, cut n]; push_cast; linarith
      · grw [flat, ← h d, ← eq, ρ.excess_spec_le, e.map_inf (N.act.constants_le n) c.mem, excess_inf_le₂, few, h n, Emb.excess_hom_eq, b]; push_cast; linarith
  obtain ⟨C, n, a, b⟩ := this ⌈δ / 4 / m⌉₊
  have low := (div_le_iff₀ pos).1 (Nat.le_ceil (δ / 4 / m))
  have up := (lt_div_iff₀ pos).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (a := δ / 4 / m) (by positivity)))
  rw [sub_one_mul] at up
  generalize ⌈δ / 4 / m⌉₊ * m = t at a b low up
  have t0 : 0 < t := by linarith
  have u := rk_le_rk_add_excess E (𝓔.base C)
  rw [𝓔.base.rk_eq n] at u
  have : rk C ≤ 1 - t + t * t := le_of_mul_le_mul_right (a.trans (by linarith [pow_pos t0 3])) (by positivity)
  have := mul_le_mul low (show δ / 2 ≤ δ - ε - t by linarith) (by positivity) t0.le
  linarith

variable [IsRich k] [Complete K]

theorem rk_inf_eq (a : N.field A) (Y : k.Sub ι) : rk (e A ⊓ j Y) = rk (𝓔.old A ⊓ 𝓔.const Y) := by
  have unit {X : L.Sub Unit} (x : N.field X) (Y) : rk (e X ⊓ j Y) = rk (𝓔.old X ⊓ 𝓔.const Y) := by
    have r := 𝓔.const.rich_range
    obtain ⟨_, m, i⟩ := r.exists_isCompl (X := 𝓔.old X ⊔ 𝓔.const Y) (r.swaps_iff_le_exchangeable.1 𝓔.swaps trivial)
    obtain ⟨C, rfl⟩ := 𝓔.const.range_apply.1 m
    have := one_le_rk_sup 𝓔 h flat const x (Y := Y ⊔ C) (by simpa [sup_assoc] using i.sup_eq_top)
    grw [Hom.map_sup, ← sup_assoc, rk_sup_le] at this
    have u := rk_sup_add_inf (𝓔.old X) (𝓔.const Y); have v := rk_sup_add_inf (e X) (j Y); have w := rk_sup_add_inf (𝓔.old X ⊔ 𝓔.const Y) (𝓔.const C)
    rw [i.sup_eq_top, i.inf_eq_bot, rk_bot] at w
    simp only [Emb.rk_eq, 𝓔.old.rk_eq x, e.rk_eq x, rk_top, Nat.card_unique, Nat.cast_one] at this u v w
    linarith [le_rk_inf 𝓔 h x Y]
  cases isEmpty_or_nonempty ι
  · have {F : Lin} [Ranked F] (U : F.Sub ι) : rk U = 0 := le_antisymm (by simpa using rk_le_card U) (rk_nonneg _)
    rw [this, this]
  obtain ⟨S, s, o, y⟩ := Site.exists_large ((eventually_on (e A ⊓ j Y)).and (eventually_on (𝓔.old A ⊓ 𝓔.const Y)))
  obtain ⟨Φ, Ψ, p, off, n, eq⟩ := exists_pack (ι := ι) 𝓔 s
  have := unit (N.field.pack (N.act.constants_le n) a) (pack Ψ Y)
  rwa [map_pack _ n a, map_pack _ n a, h n, 𝓔.eq_const_base n, eq, Hom.map_pack, Hom.map_pack, ← (p.hom _).packs.pack_inf, ← (p.hom _).packs.pack_inf,
    (p.hom _).rk_pack (On.indep_compl o (j.on off)), (p.hom _).rk_pack (On.indep_compl y (𝓔.const.on off)), div_left_inj' (Nat.cast_ne_zero.2 Nat.card_pos.ne')] at this

end SteinbergForms.Sheets.Valuations

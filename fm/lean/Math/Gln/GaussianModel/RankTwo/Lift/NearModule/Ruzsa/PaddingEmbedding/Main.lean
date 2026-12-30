import Gln.GaussianModel.RankTwo.Lift.BoundedHeight.SystemCopies
import Gln.GaussianModel.RankTwo.Lift.NearModule.Ruzsa.PaddingEmbedding.Defs
import Gln.GaussianModel.RankTwo.Lift.NearModule.Ruzsa.PaddingEmbedding.BoxEmbedding
import Gln.GaussianModel.RankTwo.Lift.NearModule.Ruzsa.PaddingEmbedding.NegligibleDefect

noncomputable section
namespace RankTwoForms.Lift.Near
open GaussianFoundations hiding Apart
open GaussianFoundations.Galois Maass Filter Heights ValuedField Lin.Sub

namespace Pads
section
variable {L : Lin} [Tensor L] {M B N A A' Q R : L.Sub Unit} {Θ : L.Sub (Unit ⊕ Unit)} {T : Set Site}

theorem avoids_turn {u} (t : Sites.Avoids u Θ) (n : Sites.Avoids u N) : Sites.Avoids u (turn Θ N) :=
  (Sites.avoiding u).pack ((Sites.avoiding u).packAlong t) ((Sites.avoiding u).left n)

grind_pattern avoids_turn => Sites.Avoids u (turn Θ N)

open Form in
scoped macro "turns" : tactic => `(tactic| sites using [usr avoids_turn, usr avoids_emb])

theorem excess_inf_turn_le (T : Set Site) (p : IsPacking Θ) (l : N ≤ turn Θ Q)
    (o : On T M ∧ On T B ∧ On Tᶜ N ∧ On Tᶜ A ∧ On Tᶜ A' ∧ On Tᶜ Θ ∧ Indep R Q ∧ Indep (B ⊔ A') Q) :
    exc (M ⊓ N ⊓ turn Θ R) (M ⊓ B ⊔ A) ≤ exc R (B ⊔ A') * rk Q + exc M B * exc (N ⊓ turn Θ A') A := by
  obtain ⟨m, b, n, a, a', t, r, q⟩ := o
  refine (Hulls.excess_le_add_inf₂ _ _ (B ⊔ turn Θ A')).trans (add_le_add ?_ ?_)
  · rw [← SysEmbedding.excess_inf_eq_mul_rk r q, ← (turnEmb p).excess_hom_eq (R ⊓ Q), Hom.map_inf, Hom.map_sup, turnEmb_of_indep (X := B) p (by sites)]
    simp only [turnEmb_apply]
    exact excess_mono₃ (le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans l))) le_rfl
  · grw [inf_le_left (b := turn Θ R), kernel_inf_sup m b n (by turns), excess_sup_le₂, excess_eq_zero₂.2 (inf_le_left.trans le_sup_left),
      excess_inf_sup_of_on_compl₂ m (by sites) (by turns) a]
    simp [excess_eq_rank_sub_rank_inf₂]

end

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} (𝓛 : Legs S j)
  {A : (Fun E).Sub Unit} {V : Set Site} {D : Sys (Fun E)} {s : Multiset Member} {e : ℝ}

theorem exists_form (x : D.Over (surface S j).const (surface S j).field) (h : sys ⊤ A = D * prod S j s) (v : V.Countable) (o : On Vᶜ A) :
    ∃ F : Form 𝓛, F.Is D s ∧ Disjoint V F.sites ∧ F.N = ⊤ ∧ F.A = A := by
  obtain ⟨-, a, p⟩ := Sys.over_sys.1 (h ▸ x.mul (over_prod S j s))
  obtain ⟨T, d, t, o⟩ : ∃ T, Disjoint V T ∧ T.Countable ∧ On T A :=
    let ⟨T, t, _⟩ := exists_on A; ⟨T \ V, by sites, t.mono Set.sdiff_subset, by sites⟩
  obtain ⟨R, r, i, _⟩ := exists_infinite (v.union t)
  have this (u) : ∃ B M, 𝓛.Values u A B ∧ (∀ z, On (T ∪ R) (B z) ∧ exc ⊤ (B z) = exc ⊤ A) ∧ 𝓛.IsLattice u D M ∧ sampledSystem₂ ⊤ B = M * 𝓛.plain u s := by
    obtain ⟨X, k, -, red⟩ := 𝓛.exists_holds u x v
    obtain ⟨B, b, eq⟩ := (Huge.reduces_iff (N := ⊤) (A := A)).1 (by simpa only [Lax.map_top, h] using red.mul (𝓛.reduces_plain u s))
    have l := b.hasLim
    obtain ⟨U, c, on⟩ := id l
    obtain ⟨σ, f, m⟩ := exists_perm_image t c i (by sites)
    replace eq : sampledSystem₂ ⊤ (fun z => perm σ (B z)) = X.toSample₂ * 𝓛.plain u s := by simpa using (sampled_perm σ ..).trans eq
    refine ⟨_, _, On.fixed o f ▸ b.perm σ, fun z => ⟨On.mono (On.image (on z) σ) (by grind), ?_⟩, k.lattice, eq⟩
    simpa [k.valid.rank_toSample, k.rank_eq, Points.Sample.rank_plain, ← Sys.rank_sys ⊤ A, h, -Sys.rank_sys] using congr(($eq).rank z)
  choose B M b on l eq using this
  exact ⟨⟨T ∪ R, ⊤, A, neutralLat 𝓛 ⊤, B, sys ⊤ A, exc ⊤ A, 0, 0, 1⟩, ⟨⟨fun u => ⟨t.union r, show Lies (T ∪ R) (neutralLat 𝓛 ⊤) by sites, fun z => (on u z).1,
    inf_le_right, fun z => by simpa using (on u z).2, p, fun _ => le_rfl⟩, Class.top _, a, Class.top _, On.inl o, rfl, b, ⊤, Class.top _,
    by rw [Lax.map_top]; exact (mul_one _).symm⟩, by simpa, fun u => ⟨_, l u, by simpa [Space.toSample₂, Form.space] using eq u⟩⟩, by dsimp; sites, rfl, rfl⟩

theorem embeds (Z : Pad S) {b} (e0 : 0 < e) (e1 : e ≤ 1) (h : ∀ δ > 0, ∃ A s, Degrees S j (fun _ => δ) (sys ⊤ A) ∧ Plain δ δ b s ∧
    Sys.Embeds (surface S j).const (e / 4) (sys (Fun.const E (j Z.N)) (fn S j Z.A)) (sys ⊤ A * prod S j s)) : Z.Embeds 𝓛 b e := fun δ d => by
  obtain ⟨_, s, deg, plain, h⟩ := h δ d
  have z : exc (Fun.const E (j Z.N)) (fn S j Z.A) = Z.rank := by simpa [Pad.rank] using (fn S j).excess_hom_eq (S.const.incl Z.N) Z.A
  generalize j Z.N = N, fn S j Z.A = A at h z ⊢
  obtain ⟨N', A', eq, ⟨h⟩⟩ := h.exists_right Set.countable_empty (by simp) (by simp)
  obtain rfl : N' = ⊤ := eq_of_le_of_rk_le le_top (by simpa using congr(($eq).size).ge)
  have rank := (abs_le.1 h.abs_rank_sub).1
  obtain ⟨Q, Q', Θ, p, const, ⟨q, q'⟩, ⟨n, a, _, a'⟩, _, le, near, _⟩ := h
  dsimp only at rank
  rw [(S.surf.map j).const_eq] at const
  obtain ⟨⟨Q, -, rfl⟩, ⟨Q', -, rfl⟩, Θ, -, rfl⟩ := const
  obtain ⟨_, V', -, v', _, _, o'⟩ := a'.exists_countable
  obtain ⟨F, f, _, top, rfl⟩ := exists_form 𝓛 deg.over eq v' (by sites)
  obtain ⟨V, v, o, _, _⟩ : ∃ V : Set Site, V.Countable ∧ On V (Fun.const E Q) ∧ On Vᶜ N ∧ On Vᶜ A :=
    let ⟨_, V, _, v, _, n, _⟩ := n.exists_countable; let ⟨T, _, _⟩ := a
    ⟨V \ T, v.mono Set.sdiff_subset, by sites, by sites [(Fun.const E).on_iff.1 n], by sites⟩
  obtain ⟨W, w, _, _, _, _⟩ := Site.exists_large ((eventually_on N).and <| (eventually_on A).and <| (eventually_on Θ).and (eventually_on Q'))
  rw [SitedFieldEmbedding.on_iff] at o o'
  have r := f.valid.rank_eq
  rw [top, Lax.map_top] at r
  simp only [r, z, Emb.rk_eq, top_inf_eq] at rank q q' near le
  replace rank : F.rank * rk Q' ≤ (1 + e) * (Z.rank * rk Q) := by nlinarith [mul_nonneg (mul_pos (mul_pos f.valid.rank_pos q') e0).le (sub_nonneg.2 e1)]
  obtain ⟨c, _⟩ := exists_cancel (E := Q) (bot_lt_iff_ne_bot.2 fun h => q.ne' (h ▸ rk_bot)) v (Class.bot _) o (w.union f.valid.countable)
  refine ⟨F, F.sites ∪ (W ∪ (V ∪ c.new)), f.valid.countable.union (w.union (v.union c.countable)), Set.subset_union_left, ⟨_, s, deg, plain, f⟩,
    fun T R t _ (_ : On (T.sites ∪ F.sites) R) (rel : exc _ (T.A ⊔ F.A) ≤ e * (T.rank * F.rank)) => ?_⟩
  have := t.source_on; have := t.kernel_on; have := f.valid.kernel_on; have t0 := t.rank_pos; have f0 := f.valid.rank_pos
  have off : On c.newᶜ (T.N ⊓ (N ⊓ Q) ⊓ turn Θ R) := by turns
  refine ⟨c.down (T.N ⊓ (N ⊓ Q) ⊓ turn Θ R), (c.down_mono (inf_le_of_left_le inf_le_left)).trans (c.down_off (by sites)).le, ?_, fun η η0 => ?_⟩
  · rw [c.map_down, Cancel.excess_down_left_eq_div _ (by simpa using SitedFieldEmbedding.on _ off) (by rw [c.map_new]; turns)]
    simp only [Lax.map_bot, pow_bot, sup_bot_eq, rk_bot, sub_zero, Emb.rk_eq, Hom.map_inf, Galois.map_turn]
    rw [Hulls.dist_inf_eq] at near
    grw [div_le_iff₀ q, inf_le_left (b := Lin.Sub.pow ..), excess_inf_turn_le (A' := F.A) T.sites p le (by and_intros <;> turns), Emb.rk_eq, rel, t.rank_eq,
      (le_add_of_nonneg_left (exc_nonneg ..)).trans near]
    have : 0 ≤ Z.rank * rk Q := mul_nonneg (exc_nonneg ..) q.le
    have : 5 / 4 * (F.rank * rk Q') ≤ 9 * (Z.rank * rk Q) := by nlinarith
    linear_combination e * T.rank * this
  replace le : N ⊓ Q ≤ turn Θ Q' := (Fun.const E).le_iff.1 (by simpa using le)
  replace p := SubField.isPacking_of_emb _ p
  refine (deep_pos.and <| (deep_down 𝓛 (half_pos η0) c off).and <|
    deep_turn 𝓛 (mul_pos (half_pos η0) q) p (T.N ⊓ (N ⊓ Q)) R).curry.mono fun θ h u m Y y _ => ?_
  obtain ⟨θ0, down, carry⟩ := h.self_of_nhdsSet u m
  have fix : turn Θ (Y ⊓ Q') = Y ⊓ turn Θ Q' := by
    simp only [← turnEmb_apply p, Hom.map_inf, turnEmb_of_indep (X := Y) p (by sites)]
  have pos : 0 ≤ excessAt 𝓛 (θ, u) Y R := excMod_nonneg _ _ θ0.le
  rw [top, inf_top_eq]
  change excessAt 𝓛 (θ, u) _ _ ≤ _ * excessAt 𝓛 (θ, u) _ _ + _
  grw [down (by sites), carry (X := Y ⊓ Q') (by rw [fix, inf_assoc]; exact le_inf (by gcongr) (by gcongr)), excessAt_spectator 𝓛 θ0 (by sites) (by sites),
    (le_div_iff₀' f0).2 rank]
  apply le_of_eq; field_simp; ring

end Pads

theorem hasPads {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} (𝓛 : Legs S j) :
    HasPads 𝓛 := fun c c' z e z0 e0 e1 => by
  obtain ⟨η, q, h⟩ := Pads.exists_frame S (.ofLegs c c') j (ε := e / 4) z0 (lt_add_of_pos_right z e0) (by positivity)
  refine ⟨η, q, fun X Z x eq => Pads.embeds 𝓛 Z e0 e1 ?_⟩
  convert h X x using 9
  · ext i; fin_cases i <;> simp
  · simp [← eq]

end RankTwoForms.Lift.Near

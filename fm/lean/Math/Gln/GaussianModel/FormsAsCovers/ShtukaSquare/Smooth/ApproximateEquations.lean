import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.Filtration

noncomputable section
namespace FormsAsCovers.Blur.Diagonal
open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology Image Square
open Grand.Variety (ev od)
open Gens (all)
open scoped ENNReal

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝔎 𝔾 ℒ : Type} [Group 𝔎] [Group 𝔾] [Preorder ℒ] [OrderBot ℒ] {𝓒 : Cells n 𝔎 ℒ}
  {S : Square L n} {K : Space₂ S.sec} {C ρ κ ε x y r : ℝ}

theorem exists_fin_range {α β : Type} {φ : α → β} {A : Set α} {F : Set β} {N : ℕ} (ne : A.Nonempty) (sub : F ⊆ φ '' A) (card : F.encard ≤ N) :
    ∃ f : Fin N → α, (∀ t, f t ∈ A) ∧ F ⊆ .range fun t => φ (f t) := by
  have := (Set.finite_of_encard_le_coe card).fintype
  have := ne.to_subtype
  obtain ⟨e⟩ : Nonempty (F ↪ Fin N) := Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin, ← Nat.cast_le (α := ℕ∞), ← Set.toFinset_card, ← Set.encard_eq_coe_toFinset_card])
  choose g m eq using fun x : F => sub x.2
  exact ⟨fun t => (Function.extend e (fun x => (⟨g x, m x⟩ : A)) (Classical.arbitrary _) t).1, fun _ => Subtype.prop _, fun x k =>
    ⟨e ⟨x, k⟩, by simp [e.injective.extend_apply, eq]⟩⟩

variable (𝓒 S) in
def Cells.near (U : Set (Label n)) (δ ε : ℝ) (E : ℝ × ℝ) (l : ℒ) : Gens S.R := (fun f => (E, od (od (ev f)))) '' {f | f ∈ S.sec E ∧ S.Nearly (𝓒.box (𝓒.cell l) U) δ ε f}

namespace Cells.Action
variable (a : 𝓒.Action S 𝔾)

theorem isLocal_near (U δ ε E) : a.levels.IsLocal (𝓒.near S U δ ε E) where
  subset _ := Set.image_subset_iff.2 fun _ h => move_mem' _ (move_mem' _ (move_mem' _ h.1))
  mono _ _ le := Set.image_mono fun _ h => ⟨h.1, h.2.subset (𝓒.box_mono (𝓒.anti le) subset_rfl)⟩
  stable := by rintro y l c m _ ⟨_, ⟨f, h, rfl⟩, rfl⟩; exact ⟨_, ⟨a.mem _ h.1, a.stable y m h.2⟩, by simp [levels, ev, od, a.move]⟩

variable (pure : S.IsPure) (small : 𝓒.IsSmall S C) (sharp : S.IsSharp K (𝓒.set ⊥) ρ κ)
include a pure small sharp

theorem eventually_colength (px : 0 ≤ x) (py : 0 < y) (h : ρ * (y + x / κ) ^ S.d < r) :
    ∀ᶠ b in atTop, ∀ l, 𝓒.index l * S.colength (𝓒.set l) (x * b, y * b) ≤ .ofReal (r * b ^ S.d) := by
  obtain ⟨ρ', big, h⟩ := ((Continuous.tendsto (f := (· * (y + x / κ) ^ S.d)) (by fun_prop) ρ).eventually_lt_const h).exists_gt
  obtain ⟨x', px', h⟩ := ((Continuous.tendsto (f := fun x => ρ' * (y + x / κ) ^ S.d) (by fun_prop) x).eventually_lt_const h).exists_gt
  have tx := tendsto_id.const_mul_atTop (px.trans_lt px'); have ty := tendsto_id.const_mul_atTop py
  filter_upwards [(tendsto_atTop_add_const_left _ C ty).eventually (sharp.upper ρ' big), tx.eventually_ge_atTop C, ty.eventually_ge_atTop C, eventually_gt_atTop 0,
    ((Continuous.tendsto (f := fun t => ρ' * (C * t + y + (C * t + x') / κ) ^ S.d) (by fun_prop) 0).comp tendsto_inv_atTop_zero).eventually_le_const (u := r) (by simpa)]
    with b up lx ly pb le l
  refine (mul_le_mul_right (pure.mono _ (a := (x * b, y * b)) (b := (x' * b, y * b)) ⟨by dsimp; gcongr, le_rfl⟩) _).trans <| (a.colength_le pure small l ⟨lx, ly⟩).trans <|
    (up (C + x' * b) (add_nonneg small.nonneg (small.nonneg.trans lx))).trans (ENNReal.ofReal_le_ofReal ?_)
  grw [← le]; dsimp; rw [mul_assoc, ← mul_pow]; exact le_of_eq (by congr 2; field_simp)

set_option maxHeartbeats 400000 in
theorem exists_layers (thin : S.HasThinLayers K (𝓒.set ⊥)) (px : 0 < x) (py : 0 < y) (pκ : 0 ≤ κ) (h : ρ * (y + x / κ) ^ S.d < r + ρ * (y + κ * x) ^ S.d) :
    ∀ᶠ b in atTop, ∀ N₀ N : ℕ, ∃ ε > 0, ∀ {I} {V : Fin (I + 1) → _} {colour : _ → Fin N₀}, IsColouring 𝓒.E V colour → ∀ δ > 0,
      ∃ (J : Type) (_ : Fintype J) (_ : LinearOrder J) (𝔪 : J → Gens S.R) (piece : J → Fin (I + 1)), a.levels.IsChain 𝔪 (b, b) ∧
        ∀ E l (F : J → Gens S.R), (∀ j, F j ⊆ 𝓒.near S (V (piece j)) δ ε E l ∧ (F j).encard ≤ N) →
          𝓒.index l * ∑ j, S.space₂.excess ((𝔪 j).mul (F j)) (.after 𝔪 j ∪ S.rels (𝓒.set l)) (x * b, y * b) ≤ .ofReal (r * b ^ S.d) := by
  obtain ⟨ε, pε, h⟩ := ((Continuous.tendsto (f := fun ε => r + (ρ - ε) * (y + κ * x) ^ S.d) (by fun_prop) 0).eventually_const_lt (h.trans_eq (by simp))).exists_gt
  obtain ⟨r', big, h⟩ := exists_between h
  obtain ⟨D₀, p₀, chain⟩ := a.exists_chain small sharp thin pε
  obtain ⟨t, lower⟩ := sharp.lower
  filter_upwards [a.eventually_colength pure small sharp px.le py big, (tendsto_id.const_mul_atTop px).eventually_ge_atTop (t + D₀.1),
    (tendsto_id.const_mul_atTop py).eventually_ge_atTop (|t| + D₀.2), eventually_ge_atTop D₀.1, eventually_ge_atTop D₀.2, eventually_gt_atTop 0,
    ((Continuous.tendsto (f := fun s => r + (ρ - ε) * (y - D₀.2 * s + κ * (x - (t + D₀.1) * s)) ^ S.d) (by fun_prop) 0).comp
      tendsto_inv_atTop_zero).eventually_const_le (u := r') (by simpa)] with b total lx ly l₁ l₂ pb le N₀ N
  refine (chain N₀ N).imp fun ε' ⟨pε', chain⟩ => ⟨pε', fun {I V _} col δ pδ => ?_⟩
  obtain ⟨J, _, _, 𝔪, piece, chain, comm, rank⟩ := chain col δ pδ
  refine ⟨J, ‹_›, ‹_›, 𝔪, piece, ⟨chain.1, chain.2, fun j p m => ⟨(chain.deg j p m).1, (chain.deg j p m).2.trans ⟨l₁, l₂⟩⟩⟩, fun E' l F h => ?_⟩
  dsimp at lx ly le
  replace lower := lower _ (sub_nonneg.2 lx) (y * b - D₀.2) (by linarith [le_abs_self t])
  have pc : 0 ≤ (y * b - D₀.2 + κ * (x * b - (t + D₀.1))) ^ S.d := pow_nonneg (add_nonneg (by linarith [abs_nonneg t]) (mul_nonneg pκ (sub_nonneg.2 lx))) _
  replace le : r' * b ^ S.d ≤ r * b ^ S.d + (y * b - D₀.2 + κ * (x * b - (t + D₀.1))) ^ S.d * (ρ - ε) := by
    grw [le]; rw [add_mul, mul_assoc, ← mul_pow, mul_comm (ρ - ε)]; exact le_of_eq (by congr 3; field_simp)
  replace total := total l
  have deg : D₀ + (t + (x * b - (t + D₀.1)), y * b - D₀.2) = (x * b, y * b) := by ext <;> dsimp <;> ring
  generalize (y * b - D₀.2 + κ * (x * b - (t + D₀.1))) ^ S.d = c, (x * b, y * b) = D at lower pc le total deg ⊢
  have secs (j) := (chain.isLocal j).subset ⊥
  have after (j) : .after 𝔪 j ⊆ all S.sec := Set.iUnion₂_subset fun i _ => secs i
  have mults (j) := (h j).1.trans ((a.isLocal_near ..).subset l)
  choose f near sub using fun j => exists_fin_range (by exact ⟨0, zero_mem _, nearly_zero.mono le_rfl pε'.le⟩) (h j).1 (h j).2
  obtain ⟨k, γ, index, cover, disj⟩ := a.exists_pieces (bot_le (a := l)) true
  obtain ⟨E, -, σ, χ, part⟩ := small.partition cover disj
  replace part : S.IsPartition _ _ E (od σ) fun i => od (χ i) := part.move _
  let f' (j i t) := ev (a.act (onSide true (γ i).1) (f j t))
  have mem (j i t) : f' j i t ∈ S.sec E' := move_mem' _ (a.mem _ (near j t).1)
  replace rank := rank (f := f') (X := fun i => a.shift (onSide true (γ i).1) l) (fun i => ⟨fun _ m => cover.le (Set.mem_iUnion_of_mem i m), 𝓒.compact_shift ..,
    by simpa only [cover] using 𝓒.compact_compl (fun _ => 𝓒.compact_shift ..) disj i⟩) disj part.mem fun j i t => ⟨mem .., (a.box _ (near j t).2 fun _ => id).move _⟩
  replace part : S.IsPartition _ _ E (od (od (od σ))) fun i => od (od (od (χ i))) := (part.move _).move _
  generalize od (od (od σ)) = σ at part
  let X (j) : Gens S.R := .of (E' + E) fun x : _ × Fin N => od (od (f' j x.1 x.2 * od (χ x.1)))
  have secs' (j) : X j ⊆ all S.sec := Set.range_subset_iff.2 fun _ => by
    simp only [map_mul]; exact S.mul_mem (move_mem' _ (move_mem' _ (mem ..))) (part.mem _).1
  let Rel (j l) := .after 𝔪 j ∪ S.rels (𝓒.set l)
  have rel (j l) {F} (h : F ⊆ all S.sec) : (𝔪 j).mul F ∪ Rel j l ⊆ all S.sec := Set.union_subset (Gens.mul_subset S.mul_mem (secs j) h) (Set.union_subset (after j) rels_subset)
  have long (j) : S.space₂.excess ((𝔪 j).mul {(E, σ)}) ((𝔪 j).mul (X j) ∪ Rel j ⊥) (E + D) ≤ 𝓒.index l * S.space₂.excess (𝔪 j) ((𝔪 j).mul (F j) ∪ Rel j l) D := by
    let 𝔠 (i) : Gens S.R := (𝔪 j).mul (.of E' fun t => od (od (f' j i t))) ∪ .after 𝔪 j
    refine le_trans (S.G.anti_right ?_) ((part.excess_le (𝔞 := 𝔪 j) (𝔠 := 𝔠) (fun i => ?_) D).trans <| (Finset.sum_le_card_nsmul _ _
      (S.space₂.excess (𝔪 j) ((𝔪 j).mul (F j) ∪ Rel j l) D) fun i _ => ?_).trans (by simp [index, 𝓒.index_bot]))
    · refine (S.space₂.ideal_mono (𝔞' := (Gens.after 𝔪 j).mul (all S.sec) ∪ ((𝔪 j).mul (X j) ∪ Rel j ⊥)) ?_).trans <| S.space₂.ideal_union.trans_le <|
        sup_le ((S.space₂.isSub_Γ.ideal_mul_le subset_rfl).trans (S.space₂.ideal_mono fun _ m => .inr (.inl m))) le_rfl
      refine Set.union_subset (Set.iUnion_subset fun i => ?_) fun _ m => .inr (.inr (.inr m))
      rintro _ ⟨p, ⟨q, m, _, ⟨t, rfl⟩, rfl⟩ | m, _, rfl, rfl⟩
      exacts [.inr (.inl ⟨q, m, _, ⟨(i, t), rfl⟩, by simp only [map_mul, add_assoc, mul_assoc]⟩), .inl ⟨p, m, (E, _), (part.mem i).1, rfl⟩]
    · rintro p (m | ⟨q, m, _, ⟨t, rfl⟩, rfl⟩ | m)
      · exact comm j p m _
      · exact (comm j q m _).mul_right (((Grand.Variety.commute_evenEmbedding_oddEmbedding ..).symm.map od).map od)
      · obtain ⟨j, -, m⟩ := Set.mem_iUnion₂.1 m; exact comm j p m _
    rw [← (a.respects (onSide true (γ i).1)).excess (secs j) (rel j l (mults j))]
    have keep (j) : (𝔪 j).map (a.act (onSide true (γ i).1)) ⊆ 𝔪 j := (chain.isLocal j).stable true (γ i).2
    refine S.space₂.excess_mono (Gens.subset_map ((chain.isLocal j).back le_rfl true (γ i))) ?_
    rw [Gens.map_union, Gens.map_union, a.map_rels, Gens.map_mul, ← Set.union_assoc]
    refine Set.union_subset_union_left _ (Set.union_subset_union (Gens.mul_mono (keep j) ((Gens.map_mono (sub j)).trans ?_))
      ((Set.image_iUnion₂ ..).trans_subset (Set.iUnion₂_mono fun j _ => keep j)))
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t, by simp [f', ev, od, a.move]⟩
  have each (j) : ∀ᶠ T in atTop, .ofReal c * K.excess (𝔪 j) ((𝔪 j).mul (X j) ∪ Rel j ⊥) T ≤ 𝓒.index l * S.space₂.excess (𝔪 j) ((𝔪 j).mul (F j) ∪ Rel j l) D := by
    filter_upwards [lower _ (Gens.mul_subset (𝔟 := {(E, σ)}) S.mul_mem (secs j) (Set.singleton_subset_iff.2 part.denom.1)) _ (rel j ⊥ (secs' j)) (fun _ m => .inr (.inr m))
      (E + D) (by rintro _ ⟨p, m, _, rfl, rfl⟩; dsimp only; grw [← deg, ← add_assoc, add_comm E, (chain.deg j p m).2]),
      absorb (𝔟 := (𝔪 j).mul (X j) ∪ Rel j ⊥) (sharp.onto part.denom) (secs j) (fun p m => (chain.deg j p m).2) fun _ m => .inr (.inr m)] with T x y
    exact (mul_le_mul_right y _).trans (x.trans (long j))
  obtain ⟨T, each, rank, eq⟩ := ((eventually_all.2 each).and (rank.and sharp.rank)).exists
  have sum (N : Space₂ S.sec) {F : J → Gens S.R} (h : ∀ j, F j ⊆ all S.sec) (l D) :
      ∑ j, N.excess ((𝔪 j).mul (F j)) (Rel j l) D + ∑ j, N.excess (𝔪 j) ((𝔪 j).mul (F j) ∪ Rel j l) D = N.excess {(0, 1)} (S.rels (𝓒.set l)) D := by
    rw [← Finset.sum_add_distrib, Space₂.excess.eq_1 _ {_}, N.ideal_unit, ← N.ideal_one (Set.iUnion_subset secs) chain.one, ← Space₂.excess, ← N.sum_excess]
    exact Finset.sum_congr rfl fun j _ => by rw [← N.excess_union, Space₂.excess, N.ideal_union, sup_eq_right.2 (N.isSub_Γ.ideal_mul_le (h j))]; rfl
  rw [colength, ← sum _ mults, mul_add] at total
  rw [← sum _ secs'] at eq
  refine ENNReal.le_of_add_le_add_right (a := .ofReal (c * (ρ - ε))) (by simp) <| (add_le_add le_rfl ?_).trans <|
    total.trans ((ENNReal.ofReal_le_ofReal le).trans ENNReal.ofReal_add_le)
  grw [ENNReal.ofReal_mul pc, ENNReal.ofReal_sub _ pε.le, tsub_le_iff_left.2 (eq.ge.trans (add_le_add_left rank _)), Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => each j

end Cells.Action
end FormsAsCovers.Blur.Diagonal

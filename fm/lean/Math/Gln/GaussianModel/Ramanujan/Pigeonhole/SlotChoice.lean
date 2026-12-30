import Gln.GaussianModel.Ramanujan.Pigeonhole.SlotInequality
import Gln.GaussianModel.Ramanujan.Pigeonhole.DistributionAmongFactors
import Gln.GaussianModel.Ramanujan.Pigeonhole.BlockWidth
import Gln.GaussianModel.Ramanujan.Pigeonhole.DephasingByReading

noncomputable section
namespace RamanujanBound.Pigeon
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Finset Function
open scoped BigOperators

structure Letters (R : Type) [Monoid R] (J A c : Type) where
  τ : J → c → c
  τ_τ (l v) : τ l (τ l v) = v
  u : J → A → c → R
  u_u (l a v) : u l a v * u l a (τ l v) = 1

variable {L : Lin} [Tensor L] {J A c σ ι κ : Type}

theorem _root_.RamanujanBound.Splits.opPre {L : Lin} [Finite ι] [Finite κ] {β : Type} {f : ι → β} {e : κ → ι} {X : L.Sub κ} (h : Splits (fun k => f (e k)) X) (u) :
    Splits f (opPre u e X) := fun B x m => by
  rw [mem_opPre] at *; convert h B _ m using 2 with k
  by_cases k : f (e k) ∈ B <;> simp [k]

variable [Complete L] [Fintype J] [Fintype A] [Fintype c] [Nonempty c] {K : ℝ} {n b : ℕ} (H : HardFlag L K n)

def reading (p : (H.σ → c) × H.α) : H.σ → c := p.1 ∘ H.π p.2

def turnSlot (τ : c → c) (i : H.σ) (p : (H.σ → c) × H.α) : (H.σ → c) × H.α := (update p.1 (H.π p.2 i) (τ (p.1 (H.π p.2 i))), p.2)

variable (c) in
def nearestSplitFlagRep : GaussianFoundations.Flag (L.Sub ((H.σ → c) × H.α)) := nearestSplitFlag (reading H) (rep _ H.ν)

theorem move_nearestSplitFlagRep (ρ : Equiv.Perm c) : move (.prodCongr (.piCongrRight fun _ => ρ) (.refl _)) (nearestSplitFlagRep c H) = nearestSplitFlagRep c H := by
  conv_rhs => rw [nearestSplitFlagRep, ← move_refl H.ν, ← move_rep _ (.piCongrRight fun _ => ρ), nearestSplitFlag_move]
  exact congrArg _ (nearestSplitFlag_congr (by simp [reading, funext_iff]) _)

variable {H} {T V : Set Site} {S : H.σ → Set Site} (TV : T ⊆ V) (SV : ∀ j, S j ⊆ V) (dS : Pairwise fun i j => Disjoint (S i) (S j))
  (dT : ∀ j, Disjoint T (S j)) (oν : ∀ t, On T (H.ν t)) {lo hi : ℝ} (l0 : .const lo ≤ nearestSplitFlagRep c H) (l1 : nearestSplitFlagRep c H ≤ .const hi)

variable (H V lo hi) in
structure Like (z : GaussianFoundations.Flag (L.Sub ((H.σ → c) × H.α))) : Prop where
  splits : z.In (Splits (reading H))
  lies : z.In (On V ·)
  mean : z.mean = (nearestSplitFlagRep c H).mean
  lo : .const lo ≤ z
  hi : z ≤ .const hi

include TV SV dS dT oν l0 l1

theorem exists_shared (G : Letters (Op L) J H.σ c) (o : ∀ l j v, Lies (S j) (G.u l j v)) :
    ∃ (z : _) (m : H.σ → ℝ), Like H V lo hi z ∧ (∀ i, 0 ≤ m i) ∧
      (nearestSplitFlagRep c H).d2 z ≤ 2 * Fintype.card J * (√(Fintype.card ((H.σ → c) × H.α)) * (2 * K / √n)) ∧
      ∑ i, m i ≤ 2 * Fintype.card J ^ 2 * (√(Fintype.card ((H.σ → c) × H.α)) * (2 * K / √n)) * √(Fintype.card H.σ) ∧
      ∀ l i, ∃ z' : GaussianFoundations.Flag _, z.d2 z' ≤ m i ∧
        ∀ t, z' t = opPre (fun p => G.u l (H.π p.2 i) (p.1 (H.π p.2 i))) (turnSlot H (G.τ l) i) (z t) := by
  let f (l j) (x : (H.σ → c) → L.M) (v : H.σ → c) := G.u l j (v j) (x (update v j (G.τ l (v j))))
  have law (l j) : Lawful (On V) (f l j) := .ops (fun v : H.σ → c => Op.lies_iff.1 ((o l j (v j)).mono (SV j))) _
  have inv (l j) : Involutive (f l j) := fun x => by ext; simp [f, G.τ_τ, ← Op.mul_apply, G.u_u]
  have comm (l l' i j) (n : i ≠ j) (x) : f l i (f l' j x) = f l' j (f l i x) := by
    ext v; simp only [f, update_of_ne n, update_of_ne n.symm, ← Op.mul_apply]
    rw [update_comm n, (Op.tensor ((o ..).apart (o ..) (dS n))).1]
  let g (l i) := (H.lawful_inSlot (law l) i).toMap (H.involutive_inSlot (inv l) i).bijective
  have emb (l i) : (g l i).IsEmb := Lawful.isEmb ..
  have gg (l i X) : g l i (g l i X) = X := by ext; simp [g, H.involutive_inSlot (inv l) i _]
  have eq (l i X) : g l i X = opPre (fun p => G.u l (H.π p.2 i) (p.1 (H.π p.2 i))) (turnSlot H (G.τ l) i) X := by
    ext; simp only [g, Lawful.toMap_apply, Lawful.mem_pre, mem_opPre]; rfl
  have sp (l i X) (h : Splits (reading H) X) : Splits (reading H) (g l i X) := by
    have r (p) : reading H (turnSlot H (G.τ l) i p) = update (reading H p) i (G.τ l (reading H p i)) := by simp [reading, turnSlot, update_comp_equiv]
    exact eq .. ▸ (h.mono fun p q e => by simp only [r, e]).opPre _
  obtain ⟨z, m, like, pos, near, sum, mv⟩ := share (p := Like H V lo hi) (y := nearestSplitFlagRep c H)
    (δ := √(Fintype.card ((H.σ → c) × H.α)) * (2 * K / √n)) emb gg
    (fun l l' i j n X => by
      ext x; simp only [g, Lawful.toMap_apply, Lawful.mem_pre]; congr! 1
      exact funext fun p => congrFun (comm l' l _ _ ((H.π p.2).injective.ne n) fun k => x (k, p.2)) p.1)
    (fun l i y h => by
      have mono {a b a' b' : GaussianFoundations.Flag (L.Sub ((H.σ → c) × H.α))} (h : a ≤ a') (k : b ≤ b') : a.mid b ≤ a'.mid b' :=
        Flag.comp_mono (.mul (le_max_right ..)) (add_le_add h k)
      exact ⟨h.splits.mid (fun t => sp _ _ _ (h.splits t)) (isLat_splits _) (isClosed_splits _),
        h.lies.mid (fun t => Lawful.pre_mem _ le_rfl (h.lies t)) (Flag.isLat_class _) (On.closed _ _), by simp [(emb l i).mean, h.mean],
        by simpa using mono h.lo (Flag.map_mono (g l i) h.lo), by simpa using mono h.hi (Flag.map_mono (g l i) h.hi)⟩)
    (fun l => by
      obtain ⟨x, d, fix⟩ := H.exists_fixed (law l) (inv l) (fun i j => by by_cases h : i = j; exacts [by simp [h], comm l l i j h])
        fun j t x h v => Op.apply_mem (On.indep (oν t) (Op.lies_iff.1 (o ..)) (dT j)) (h _)
      refine ⟨nearestSplitFlag (reading H) x, ?_, fun i => ?_⟩
      · rw [d2_eq_normalisedDist, Nat.card_eq_fintype_card]; gcongr; exact (normalisedDist_nearestSplitFlag_nearestSplitFlag ..).trans d
      · rw [← nearestSplitFlag_map (emb l i) _ (gg l i) (sp l i) (sp l i), fix])
    ⟨splits_nearestSplitFlag _ _, nearestSplitFlag_mem (On.closed V) (fun t => (On V).right (On.mono (oν t) TV)) _, rfl, l0, l1⟩ univ
  exact ⟨z, m, like, pos, near, sum, fun l i => ⟨_, mv l (mem_univ _) i, fun t => eq ..⟩⟩

theorem exists_slot [DecidableEq A] [Nonempty J] (U : H.IsUniform) (cV : V.Countable) (k0 : 0 < K) (b0 : 0 < b) (bn : 4 * b ≤ n)
    (big : 2 ^ b ≤ Fintype.card A) (near : normalisedDist (rep _ H.ν) (nearestSplitFlagRep c H) ≤ 1 / (8 * K)) (G : Letters (Op L) J A c) (g : H.σ → Laurent.Sym)
    (o : ∀ l a v j, Lies (S j) (g j • G.u l a v)) :
    ∃ (pt : H.σ → A) (i : H.σ) (z : _) (ω : Bool → (H.σ → c) × H.α → ℝ) (ε : ℝ), Like H V lo hi z ∧ 0 ≤ ε ∧
      ε < 200 * Fintype.card J ^ 2 * K ^ 3 / √b * ∑ a, |∑ p with pt (H.π p.2 i) = a, (ω true p - ω false p)| ∧
      (∀ s, (∀ p, ω s p ∈ Set.Icc lo hi) ∧ ∑ p, ω s p = z.mean ∧ ∀ X : H.σ → c → L.Sub Unit, (∀ j v, On (S j ∪ Vᶜ) (X j v)) →
        z.meanOn (RamanujanBound.diag fun p => X (H.π p.2 i) (p.1 (H.π p.2 i))) ≤ ∑ p, (𝔼 v, rk (X (H.π p.2 i) v)) * ω s p + ε) ∧
      ∀ l, ∃ z' : GaussianFoundations.Flag _, dist z z' ≤ ε ∧
        ∀ t, z' t = opPre (fun p => g (H.π p.2 i) • G.u l (pt (H.π p.2 i)) (p.1 (H.π p.2 i))) (turnSlot H (G.τ l) i) (z t) := by
  obtain ⟨pt, f, small, wide⟩ := H.exists_block k0 near b0 bn big
  obtain ⟨G₀, G₁, e⟩ := exists_width_eq (nearestSplitFlagRep c H) fun p => ∑ i, f i (pt (H.π p.2 i))
  obtain ⟨z, m, like, m0, dz, sm, mv⟩ := exists_shared TV SV dS dT oν l0 l1
    ⟨G.τ, G.τ_τ, fun l j v => g j • G.u l (pt j) v, by simp [← smul_mul', G.u_u]⟩ fun _ _ _ => o ..
  choose ε ε0 sε hall using slots U cV TV SV dS dT (y := nearestSplitFlagRep c H) (nearestSplitFlag_mem (On.closed T) (fun t => (On T).right (oν t)) _) like.lies like.mean
    (move_nearestSplitFlagRep H)
  rw [e, expect_eq_sum_div_card, card_univ] at wide
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Flag.d2_comm] at sε
  have top : rk (⊤ : L.Sub ((H.σ → c) × H.α)) = Fintype.card ((H.σ → c) × H.α) := by rw [rk_top, Nat.card_eq_fintype_card]
  have N0 := Fintype.card_pos (α := (H.σ → c) × H.α)
  generalize Fintype.card ((H.σ → c) × H.α) = N at *
  set Δ := fun i => ∑ a, |∑ p with pt (H.π p.2 i) = a, (G₁.level (nearestSplitFlagRep c H) p - G₀.level (nearestSplitFlagRep c H) p)|
  have n0 : 0 < n := by omega
  have lower : b / (2 * K * √n) * N ≤ 8 * K * √b / √(Fintype.card H.σ) * ∑ i, Δ i := by
    refine ((le_div_iff₀ (by positivity)).1 wide).trans ?_
    simp only [sum_mul]; rw [sum_comm, mul_sum]; gcongr with i
    rw [← sum_fiberwise univ fun p : (H.σ → c) × H.α => pt (H.π p.2 i), mul_sum]; gcongr with a
    rw [sum_congr rfl fun p m => by rw [(mem_filter.1 m).2], ← mul_sum]
    exact (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact small ..)
  have r0 : 0 < Fintype.card H.σ := Nat.pos_of_ne_zero fun h => (lower.trans_eq (by simp [h])).not_gt (show 0 < _ by positivity)
  have J1 : (1 : ℝ) ≤ Fintype.card J := mod_cast Fintype.card_pos
  obtain ⟨i, -, lt⟩ : ∃ i ∈ univ, ε G₀ i + ε G₁ i + √N * m i < 200 * Fintype.card J ^ 2 * K ^ 3 / √b * Δ i := by
    apply exists_lt_of_sum_lt; simp only [sum_add_distrib, ← mul_sum]
    have q (G) : ∑ i, ε G i ≤ 2 * Fintype.card J ^ 2 * (√N * (2 * K / √n)) * (√N * √(Fintype.card H.σ)) :=
      (sε G).trans (by gcongr; exact dz.trans (by gcongr; exact le_self_pow₀ J1 two_ne_zero))
    grw [q, q, sm, ← (div_le_iff₀' (by positivity)).2 lower]
    field_simp; simp only [Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith [show (0 : ℝ) < N * b by positivity]
  have m0' := mul_nonneg (Real.sqrt_nonneg N) (m0 i)
  refine ⟨pt, i, z, fun s => (cond s G₁ G₀).level (nearestSplitFlagRep c H), _, like, by linarith [ε0 G₀ i, ε0 G₁ i], lt, fun s =>
    ⟨fun p => ⟨Grading.le_level _ l0 p, Grading.level_le _ l1 p⟩, (Grading.sum_level ..).trans like.mean.symm, fun X o =>
      (hall (cond s G₁ G₀) i X o).trans (add_le_add le_rfl ?_)⟩, fun l => (mv l i).imp fun z' h => ⟨?_, h.2⟩⟩
  · cases s <;> simp only [cond] <;> linarith [ε0 G₀ i, ε0 G₁ i]
  · grw [Flag.dist_le_d2, top, h.1]; linarith [ε0 G₀ i, ε0 G₁ i]

end RamanujanBound.Pigeon

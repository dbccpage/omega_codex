import Gln.GaussianModel.Ramanujan.Pigeonhole.SubspaceToMap

noncomputable section

namespace SteinbergForms.Descent.Transport
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Finset Function RamanujanBound RamanujanBound.Pigeon
open scoped BigOperators

section
variable {L : Lin} [Ranked L] {K K' : ℝ} {n b : ℕ} {κ A : Type} [Fintype κ] [Nonempty κ] [Fintype A]

def Wide (H : HardFlag L K' n) (K : ℝ) : Prop := √n / K ≤ 𝔼 ξ, wid H.ν fun a => matchSum ξ H.word (H.π a)

theorem Wide.uniform {H : HardFlag L K' n} (w : Wide H K) : Wide H.uniform K := by
  simp only [Wide, width_rep_eq_expect]; rw [expect_comm]
  refine le_expect univ_nonempty fun ρ _ => le_of_le_of_eq w (Fintype.expect_equiv (ρ.symm.arrowCongr (.refl _)) _ _ fun ξ => ?_)
  unfold matchSum; congr! 3
  exact (Equiv.sum_comp ρ _).symm

theorem exists_block (H : HardFlag L K' n) (w : Wide H K) (k0 : 0 < K) {y : GaussianFoundations.Flag (L.Sub (κ × H.α))}
    (near : normalisedDist (rep κ H.ν) y ≤ 1 / (8 * K)) (b0 : 0 < b) (bn : 4 * b ≤ n) (big : 2 ^ b ≤ Fintype.card A) :
    ∃ (pt : H.σ → A) (f : H.σ → A → ℝ), (∀ i a, |f i a| ≤ 8 * K * √b / √(Fintype.card H.σ)) ∧
      b / (2 * K * √n) ≤ wid y fun p => ∑ i, f i (pt (H.π p.2 i)) := by
  classical
  have n0 : 0 < n := by omega
  set τ := 8 * K * √b
  have τ0 : 0 < τ := by positivity
  set r := Fintype.card H.σ
  let blk (l : Fin n) : Fin (n / b + 1) := ⟨l / b, Nat.lt_succ_of_le (Nat.div_le_div_right l.2.le)⟩
  have small (k) : #{l | blk l = k} ≤ b := by
    refine (card_le_card_of_injOn (t := range b) (·.1 % b) (fun _ _ => by simpa using Nat.mod_lt _ b0) fun l p l' q e => ?_).trans (by simp)
    exact Fin.ext (Nat.ext_div_mod (n := b) (by simp_all [blk, Fin.ext_iff]) e)
  let t (k) (d e : Fin n → Bool) : ℝ := ∑ l with blk l = k, if d l = e l then 1 else -1
  let F (φ : ℝ → ℝ) (ξ : H.σ → Fin n → Bool) (p : κ × H.α) := ∑ k, ∑ i, φ (t k (ξ i) (H.word (H.π p.2 i))) / √r
  have bound (φ : ℝ → ℝ) (odd : ∀ x, φ (-x) = -φ x) (c : ℝ) (c0 : 0 ≤ c)
      (h : ∀ B : Finset (H.σ × Fin n), #B ≤ b → 𝔼 e, φ (signSum B e) ^ 2 ≤ c ^ 2 * #B) : 𝔼 ξ, √(𝔼 p, F φ ξ p ^ 2) ≤ c * √n := by
    refine expect_sqrt_le (fun _ => by positivity) (by positivity) ?_
    rw [expect_comm]; refine expect_le univ_nonempty fun p _ => ?_
    have fib (k : H.σ × _) : ({l | Prod.map id blk l = k} : Finset (H.σ × Fin n)) = {k.1} ×ˢ ({l | blk l = k.2} : Finset _) := by grind
    have := expect_blocks_sq (Prod.map (@id H.σ) blk) odd fun k => h _ (by simpa only [fib, card_product, card_singleton, one_mul] using small _)
    rw [Fintype.expect_equiv (κ := H.σ × Fin n → Bool) ⟨fun ξ l => ξ l.1 l.2 == H.word (H.π p.2 l.1) l.2, fun e i l => e (i, l) == H.word (H.π p.2 i) l,
      fun _ => by simp, fun _ => by simp⟩ _ (fun e => (∑ k, φ (signSum {l | Prod.map id blk l = k} e)) ^ 2 / r) fun ξ => ?_, ← expect_div]
    · exact div_le_of_le_mul₀ (by simp) (by positivity) (this.trans_eq (by simp [mul_pow, r]; ring))
    · simp only [F, t, fib, signSum, sum_product, sum_singleton, ← sum_div, Fintype.sum_prod_type_right, div_pow]; simp
  have h1 := bound (clip τ) (by grind [clip]) 1 zero_le_one fun B _ => by
    rw [one_pow, one_mul, ← (signSum_moments B).1]; exact expect_le_expect fun e _ => sq_le_sq.2 (by generalize signSum B e = x; clear * - τ0; grind [clip])
  have h2 := bound (fun x => x - clip τ x) (by grind [clip]) (1 / (16 * K)) (by positivity) fun B l => calc
    _ ≤ (𝔼 e, signSum B e ^ 4) / (16 * τ ^ 2) := by rw [expect_div]; exact expect_le_expect fun _ _ => sub_clip_sq_le τ0 _
    _ ≤ 4 * (#B * b) / (16 * τ ^ 2) := by gcongr; exact (signSum_moments B).2.trans (by rw [sq]; gcongr; norm_num)
    _ = _ := by simp only [τ, mul_pow, Real.sq_sqrt b.cast_nonneg]; field_simp; ring
  have each (ξ) : (wid H.ν fun a => matchSum ξ H.word (H.π a)) ≤
      wid y (F (clip τ) ξ) + 1 / (4 * K) * √(𝔼 p, F (clip τ) ξ p ^ 2) + 2 * √(𝔼 p, F (fun x => x - clip τ x) ξ p ^ 2) := by
    have e : (fun p : κ × H.α => matchSum ξ H.word (H.π p.2)) = F (clip τ) ξ + F (fun x => x - clip τ x) ξ := by
      ext p; simp only [F, Pi.add_apply, ← sum_add_distrib, ← add_div, add_sub_cancel, ← sum_div]
      rw [sum_comm]; simp only [t, sum_fiberwise]; rfl
    rw [← width_rep_snd (κ := κ), e]
    refine (width_add_le ..).trans (add_le_add ?_ ((width_le_mul_ndist ..).trans (mul_le_of_le_one_right (by positivity) ?_)))
    · have := (le_of_abs_le (abs_width_sub_le (rep κ H.ν) y (F (clip τ) ξ))).trans (mul_le_mul_of_nonneg_left near (by positivity))
      linear_combination this
    · rw [← rep_zero, normalisedDist_rep]; exact H.norm_le
  have mean := le_trans w (expect_le_expect fun ξ _ => each ξ)
  simp only [expect_add_distrib, ← mul_expect] at mean
  obtain ⟨ξ, -, w⟩ := exists_le_of_le_expect univ_nonempty (show 5 * √n / (8 * K) ≤ 𝔼 ξ, wid y (F (clip τ) ξ) by
    linear_combination mean + 1 / (4 * K) * h1 + 2 * h2)
  obtain ⟨k, -, w⟩ := exists_le_of_sum_le (f := fun _ => b / (2 * K * √n)) univ_nonempty (le_trans (by
    have : 4 * (((n / b + 1 : ℕ) : ℝ) * b) ≤ 5 * √n ^ 2 := by rw [Real.sq_sqrt (by simp)]; norm_cast; linarith [n.div_mul_le_self b]
    rw [sum_const, card_fin, nsmul_eq_mul]; field_simp; linarith) (w.trans (width_sum_le ..)))
  obtain ⟨e⟩ : Nonempty (({l // blk l = k} → Bool) ↪ A) := Embedding.nonempty_of_card_le <|
    le_trans (by simpa [Fintype.card_subtype] using Nat.pow_le_pow_right two_pos (small k)) big
  let pt (j) := e fun l => H.word j l
  have fac (i) : FactorsThrough (fun j => t k (ξ i) (H.word j)) pt := fun j j' h =>
    sum_congr rfl fun l m => by rw [congrFun (e.injective h) ⟨l, (mem_filter.1 m).2⟩]
  refine ⟨pt, fun i a => clip τ (Function.extend pt (fun j => t k (ξ i) (H.word j)) 0 a) / √r, fun i a => ?_, by simpa only [(fac _).extend_apply] using w⟩
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]; gcongr
  exact abs_le.2 ⟨le_max_left .., max_le (by linarith) (min_le_left ..)⟩

end

section
variable {L : Lin} [Tensor L] [Complete L] {J A c : Type} [Fintype J] [Fintype A] [Fintype c] [Nonempty c] {K K' : ℝ} {n b : ℕ} {H : HardFlag L K' n}
  {T V : Set Site} {S : H.σ → Set Site} (TV : T ⊆ V) (SV : ∀ j, S j ⊆ V) (dS : Pairwise fun i j => Disjoint (S i) (S j))
  (dT : ∀ j, Disjoint T (S j)) (oν : ∀ t, On T (H.ν t)) {lo hi : ℝ} (l0 : .const lo ≤ nearestSplitFlagRep c H) (l1 : nearestSplitFlagRep c H ≤ .const hi)
include TV SV dS dT oν l0 l1

theorem exists_slot' [DecidableEq A] [Nonempty J] (U : H.IsUniform) (cV : V.Countable) (k0 : 0 < K) (k1 : 0 < K') (w : Wide H K) (b0 : 0 < b) (bn : 4 * b ≤ n)
    (big : 2 ^ b ≤ Fintype.card A) (near : normalisedDist (rep _ H.ν) (nearestSplitFlagRep c H) ≤ 1 / (8 * K)) (G : Letters (Op L) J A c) (g : H.σ → Laurent.Sym)
    (o : ∀ l a v j, Lies (S j) (g j • G.u l a v)) :
    ∃ (pt : H.σ → A) (i : H.σ) (z : _) (ω : Bool → (H.σ → c) × H.α → ℝ) (ε : ℝ), Like H V lo hi z ∧ 0 ≤ ε ∧
      ε < 200 * Fintype.card J ^ 2 * (K ^ 2 * K') / √b * ∑ a, |∑ p with pt (H.π p.2 i) = a, (ω true p - ω false p)| ∧
      (∀ s, (∀ p, ω s p ∈ Set.Icc lo hi) ∧ ∑ p, ω s p = z.mean ∧ ∀ X : H.σ → c → L.Sub Unit, (∀ j v, On (S j ∪ Vᶜ) (X j v)) →
        z.meanOn (RamanujanBound.diag fun p => X (H.π p.2 i) (p.1 (H.π p.2 i))) ≤ ∑ p, (𝔼 v, rk (X (H.π p.2 i) v)) * ω s p + ε) ∧
      ∀ l, ∃ z' : GaussianFoundations.Flag _, dist z z' ≤ ε ∧
        ∀ t, z' t = opPre (fun p => g (H.π p.2 i) • G.u l (pt (H.π p.2 i)) (p.1 (H.π p.2 i))) (turnSlot H (G.τ l) i) (z t) := by
  obtain ⟨pt, f, small, wide⟩ := exists_block H w k0 near b0 bn big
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
  obtain ⟨i, -, lt⟩ : ∃ i ∈ univ, ε G₀ i + ε G₁ i + √N * m i < 200 * Fintype.card J ^ 2 * (K ^ 2 * K') / √b * Δ i := by
    apply exists_lt_of_sum_lt; simp only [sum_add_distrib, ← mul_sum]
    have q (G) : ∑ i, ε G i ≤ 2 * Fintype.card J ^ 2 * (√N * (2 * K' / √n)) * (√N * √(Fintype.card H.σ)) :=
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

end

variable {L : Lin} [Tensor L] [Complete L] [Products L] {J A c : Type} [Fintype J] [Fintype A] [DecidableEq A] [Fintype c] [Nonempty J] [Nonempty c]
  {K K' : ℝ} {n b : ℕ} {S₀ : Set Site} (c0 : S₀.Countable) (G : Letters (Op L) J A c) (oG : ∀ l a v, Lies S₀ (G.u l a v)) (b0 : 0 < b)
  (big : 2 ^ b ≤ Fintype.card A)
include c0 oG b0 big

theorem hallData_of_wide {H : HardFlag L K' n} (U : H.IsUniform) {T : Set Site} (cT : T.Countable) (dT : Disjoint S₀ T) (oν : ∀ t, On T (H.ν t))
    (k0 : 0 < K) (k1 : 0 < K') (w : Wide H K) (bn : 4 * b ≤ n) (near : normalisedDist (rep _ H.ν) (nearestSplitFlagRep c H) ≤ 1 / (8 * K)) :
    Nonempty (HallData S₀ G (200 * Fintype.card J ^ 2 * (K ^ 2 * K') / √b)) := by
  classical
  obtain ⟨g, cg, fresh⟩ := exists_copies H.σ Set.countable_empty c0 (c0.union cT) (by simp)
  simp only [Set.disjoint_union_left, forall_and] at fresh
  obtain ⟨V, cV, dV, TV, SV⟩ : ∃ V : Set Site, V.Countable ∧ Disjoint S₀ V ∧ T ⊆ V ∧ ∀ j, g j '' S₀ ⊆ V :=
    ⟨T ∪ ⋃ j, g j '' S₀, cT.union (Set.countable_iUnion fun _ => c0.image _), dT.union_right (Set.disjoint_iUnion_right.2 fresh.1),
      Set.subset_union_left, fun j => (Set.subset_iUnion (g · '' S₀) j).trans Set.subset_union_right⟩
  obtain ⟨lo, hi, lt, l0, l1⟩ : ∃ lo hi, lo < hi ∧ .const lo ≤ nearestSplitFlagRep c H ∧ nearestSplitFlagRep c H ≤ .const hi := by
    obtain ⟨lo, hi, l0, l1⟩ := (isBdd_iff (y := nearestSplitFlagRep c H)).1 ((H.bdd.map _).nearestSplitFlag _)
    exact ⟨lo, hi + (|lo - hi| + 1), by linarith [le_abs_self (lo - hi)], l0, l1.trans (by rw [← Flag.shift_const]; exact Flag.le_shift _ (by positivity))⟩
  obtain ⟨pt, i, z, ω, ε, like, ε0, small, hall, mv⟩ := exists_slot' TV SV cg.pairwise fresh.2 oν l0 l1 U cV k0 k1 w b0 bn big near G g fun l a v j => (oG ..).image _
  obtain ⟨R, Z, cR, dR, sp, mean, dist⟩ := exists_stack lt like.lo like.hi (c0.union cV) fun t => On.inr (like.lies t)
  rw [Set.disjoint_union_left] at dR
  choose θ unit oθ ex using fun j => exists_exchange c0 (cV.union cR) (dV.union_right dR.1) (g j) fun p : J × A × c => oG p.1 p.2.1 p.2.2
  obtain ⟨β, _, e, tag, e1, e2, e3⟩ : ∃ (β : Type) (_ : Fintype β) (e : (H.σ → c) × H.α ≃ c × β) (tag : β → H.σ),
      (∀ p, (e p).1 = p.1 (H.π p.2 i)) ∧ (∀ p, tag (e p).2 = H.π p.2 i) ∧ ∀ τ p, e (turnSlot H τ i p) = Prod.map τ id (e p) := by
    inhabit c
    refine ⟨{p : (H.σ → c) × H.α // p.1 (H.π p.2 i) = default}, inferInstance, ⟨fun p => (p.1 (H.π p.2 i), ⟨turnSlot H (fun _ => default) i p, ?_⟩),
      fun p => turnSlot H (fun _ => p.1) i p.2, fun _ => ?_, fun ⟨v, p, h⟩ => ?_⟩, fun p => H.π p.1.2 i, ?_⟩ <;> simp [turnSlot]
    simp [← h]
  have pos := sub_pos.2 lt
  have rank (X Y) := rk_opPre (fun p : (H.σ → c) × H.α => unit (H.π p.2 i)) e.bijective (X ⊓ Y)
  simp only [opPre_inf] at rank
  have total (s) (f : A → ℝ) : (hi - lo) * ∑ a, f a * ∑ p with pt (H.π p.2 i) = a, (ω s p - lo) / (hi - lo) =
      ∑ p, f (pt (H.π p.2 i)) * ω s p - lo * ∑ p : (H.σ → c) × H.α, f (pt (H.π p.2 i)) := by
    simp only [mul_sum, ← sum_sub_distrib]; rw [← sum_fiberwise univ fun p : (H.σ → c) × H.α => pt (H.π p.2 i)]
    congr! 2 with a _ p m; rw [(mem_filter.1 m).2]; field_simp
  refine ⟨β, fun b => pt (tag b), V ∪ R, cV.union cR, dV.union_right dR.1, opPre (fun p => θ (H.π p.2 i)) e Z,
    fun s a => ∑ p with pt (H.π p.2 i) = a, (ω s p - lo) / (hi - lo), ε / (hi - lo), by positivity, ?_,
    fun s a => sum_nonneg fun p _ => div_nonneg (sub_nonneg.2 ((hall s).1 p).1) pos.le, fun s a => ?_,
    ((sp _ like.splits).mono fun p q h => by rw [e1, e1]; exact congrFun h i).opPre _, fun s => ?_, fun s X o => ?_, fun l => ?_⟩
  · simp only [← sum_div, ← sub_div, ← sum_sub_distrib, sub_sub_sub_cancel_right, abs_div, abs_of_pos pos, ← mul_div_assoc]
    exact div_lt_div_of_pos_right small pos
  · rw [← card_equiv (s := {p | pt (H.π p.2 i) = a}) e (by simp [e2]), cast_card]
    exact sum_le_sum fun p _ => (div_le_one pos).2 (by linarith [((hall s).1 p).2])
  · have a := rank Z ⊤
    rw [← opPre_inf] at a
    have b := mean ⊤ (On _).top
    have c := total s 1
    simp only [inf_top_eq, Pi.one_apply, one_mul] at a b c
    exact mul_left_cancel₀ pos.ne' (by rw [a, b, c, (hall s).2.1]; simp)
  · let X' (j v) := Galois.turn (θ j).graph (X (pt j) v)
    have o' (j v) : On (g j '' S₀ ∪ (V ∪ R)ᶜ) (X' j v) := (On _).pack ((On _).packAlong (Op.lies_iff.1 (oθ j))) ((On _).left (On.inr (o ..)))
    have r (j v) : rk (X' j v) = rk (X (pt j) v) := (Op.turnEmb (unit j)).rk_eq _
    rw [show (RamanujanBound.diag fun p : c × β => X (pt (tag p.2)) p.1) = opPre (fun p => θ (H.π p.2 i)) e (RamanujanBound.diag fun p => X' (H.π p.2 i) (p.1 (H.π p.2 i))) by
      ext; simp only [mem_opPre, RamanujanBound.mem_diag, e.surjective.forall, e1, e2, X', Op.apply_mem_turn (unit _)], rank]
    refine le_of_mul_le_mul_left ?_ pos
    rw [mean _ (diag_mem _ fun p => On.mono (o' ..) (Set.union_subset ((SV _).trans dR.2.subset_compl_right) (by simp))), mul_add, total,
      mul_div_cancel₀ _ pos.ne', rk_diag, Fintype.sum_equiv e (fun p => rk (X' ..)) (fun p => rk (X (pt (tag p.2)) p.1)) (by simp [r, e1, e2]),
      Fintype.sum_equiv e (fun p => 𝔼 v, rk (X (pt (H.π p.2 i)) v)) (fun p => 𝔼 v, rk (X (pt (tag p.2)) v)) (by simp [e2])]
    have := (hall s).2.2 X' fun j v => On.mono (o' j v) (by gcongr; simp)
    simp only [r] at this
    simp only [Fintype.sum_prod_type_right (α₂ := β), sum_const, card_smul_expect]; linarith
  · obtain ⟨z', d, eq⟩ := mv l
    refine le_trans (le_of_eq ?_) ((excess_le_dist₂ ..).trans ((le_div_iff₀' pos).2
      ((dist _ _ z' (fun _ => ((oG ..).image _).mono ((SV _).trans Set.subset_union_right)) eq).trans d)))
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← rank, rk_opPre (fun _ => unit _) e.bijective]; congr 3
    ext x; simp only [mem_opPre, e3, e1, e2, ← Op.mul_apply]; congr! 3 with p
    exact ex _ (l, _, _)

end SteinbergForms.Descent.Transport

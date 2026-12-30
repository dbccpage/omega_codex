import Gln.GaussianModel.MaassForms.RichFields.RichSubfields
import Gln.GaussianModel.Foundations.Galois.GeneralPosition.Main

namespace Maass
open Filter Topology

theorem exists_zero_of_step {α : Type*} [MetricSpace α] [CompleteSpace α] {p : Set α} (cl : IsClosed p) (ne : p.Nonempty) {d : α → ℝ}
    (cont : Continuous d) {c : ℝ} (c0 : 0 ≤ c) (step : ∀ a ∈ p, ∀ ε > 0, ∃ b ∈ p, d b ≤ ε ∧ dist a b ≤ c * d a + ε) : ∃ a ∈ p, d a ≤ 0 := by
  obtain ⟨a, m⟩ := ne
  obtain ⟨a, m, l, -⟩ := step a m 1 one_pos
  choose! f mem small near using fun (n : ℕ) a m => step a m (2⁻¹ ^ (n + 1)) (by positivity)
  let u (n : ℕ) : α := n.rec a f
  have H (n) : u n ∈ p ∧ d (u n) ≤ 2⁻¹ ^ n := by
    induction n with
    | zero => simpa using ⟨m, l⟩
    | succ n ih => exact ⟨mem n _ ih.1, small n _ ih.1⟩
  obtain ⟨b, t⟩ := cauchySeq_tendsto_of_complete <| cauchySeq_of_le_geometric (f := u) 2⁻¹ (c + 2⁻¹) (by norm_num) fun n =>
    (near n _ (H n).1).trans (by grw [(H n).2]; exact le_of_eq (by ring))
  exact ⟨b, cl.mem_of_tendsto t (.of_forall fun n => (H n).1), le_of_tendsto_of_tendsto' ((cont.tendsto b).comp t)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) fun n => (H n).2⟩

end Maass

namespace GaussianFoundations.Galois.SubField.Rich
open Maass Lin.Sub
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι α : Type} [Finite ι] [Finite α] {k : SubField Ω} {X N' N C D : Ω.Sub ι} {Y : α → Ω.Sub ι}
  {t ε : ℝ} {A : Set Site} (h : k.Rich)
include h

theorem exists_isCompl (x : old k X) : ∃ C, k C ∧ IsCompl X C := by
  have near {Y : Ω.Sub ι} (y : old k Y) {ε} (e : 0 < ε) := complement le_baseConstantPart h.packings (swaps_baseConstants h.swaps) y e
  simp only [excess_of_ge₂ le_top] at near
  obtain ⟨C, c, z⟩ := exists_zero_of_step (k.closed ι) ⟨_, k.top⟩ (d := fun C => rk (X ⊓ C) + (rk (⊤ : Ω.Sub ι) - rk (X ⊔ C)))
    (by fun_prop) zero_le_two fun C (c : k C) ε e => by
      obtain ⟨B, b, b₁, b₂⟩ := near ((old k).inf x (le_baseConstantPart c)) (ε := ε / 3) (by positivity)
      obtain ⟨D, d, d₁, d₂⟩ := near ((old k).sup x (le_baseConstantPart (k.inf c b))) (ε := ε / 3) (by positivity)
      have := rk_sup_add_inf (X ⊓ C) B; have := rk_sup_add_inf (X ⊔ C ⊓ B) D; have := rk_sup_add_inf X (C ⊓ B)
      have top (Y : Ω.Sub ι) := rk_mono (le_top (a := Y))
      simp only [inf_assoc, sup_assoc] at *
      refine ⟨C ⊓ B ⊔ D, k.sup (k.inf c b) d, ?_, (dist_triangle_left _ _ (C ⊓ B)).trans ?_⟩
      · linarith [rk_sup_add_inf X (C ⊓ B ⊔ D), rk_sup_le (C ⊓ B) D]
      · rw [dist_of_le inf_le_left, dist_of_le le_sup_left]
        linarith [rk_sup_le (C ⊓ B) D, rk_sup_add_inf C B, top (C ⊔ B), top (X ⊔ (C ⊓ B ⊔ D)), rk_sup_add_inf X C, top (X ⊔ C),
          rk_nonneg (X ⊓ (C ⊓ B)), rk_nonneg (X ⊓ C)]
  have := rk_nonneg (X ⊓ C); have := rk_mono (le_top (a := X ⊔ C))
  exact ⟨C, c, .of_eq (rk_eq_zero.1 (by linarith)) (eq_of_le_of_rk_le le_top (by linarith))⟩

theorem exists_isCompl_off (x : old k X) (c : A.Countable) (o : On Aᶜ X) : ∃ C, k C ∧ On Aᶜ C ∧ IsCompl X C := by
  obtain ⟨C, m, i⟩ := h.exists_isCompl x
  obtain ⟨g, e, f⟩ := exists_perm_off c o C
  exact ⟨_, k.perm_mem g m, f, .of_eq (by simpa [e] using congr(perm g $i.inf_eq_bot)) (by simpa [e] using congr(perm g $i.sup_eq_top))⟩

theorem exists_compl_in (x : old k X) (n : k N) : ∃ C, k C ∧ C ≤ N ∧ X ⊓ C = ⊥ ∧ X ⊓ N ⊔ C = N ∧ rk C = exc N X := by
  obtain ⟨C, c, i⟩ := h.exists_isCompl ((old k).inf x (le_baseConstantPart n))
  have a : X ⊓ (C ⊓ N) = ⊥ := by rw [← i.inf_eq_bot]; ac_rfl
  have b : X ⊓ N ⊔ C ⊓ N = N := by rw [← sup_inf_assoc_of_le _ inf_le_right, i.sup_eq_top, top_inf_eq]
  refine ⟨C ⊓ N, k.inf c n, inf_le_right, a, b, ?_⟩
  have := rk_sup_add_inf (X ⊓ N) (C ⊓ N)
  rw [b, inf_right_comm, a] at this; simp only [bot_inf_eq, rk_bot] at this
  rw [excess_eq_rank_sub_rank_inf₂, inf_comm N]; linarith

private theorem improve [Nonempty ι] (y : ∀ a, old k (Y a)) (c : k C) (e : 0 < ε) : ∃ C', k C' ∧ rk C' = rk C ∧
    ∀ a, 2 * Nat.card ι * rk (Y a ⊓ C') ≤ rk (Y a ⊓ C) * (rk (Y a ⊔ C) + Nat.card ι) + Nat.card ι * ε := by
  have n : (0 : ℝ) < Nat.card ι := Nat.cast_pos.2 Nat.card_pos
  have := Fintype.ofFinite α
  obtain ⟨S, cS, oY, oC⟩ := Site.exists_large ((Filter.eventually_all.2 fun a => eventually_on (Y a)).and (eventually_on C))
  obtain ⟨g, i⟩ := Site.exists_disjoint cS cS
  obtain ⟨Θ, m, -, p, d⟩ := swaps_baseConstants h.swaps g ∅ (by simp) (by simp) ((old k).pi fun a => (old k).sup (y a) (le_baseConstantPart c)) ε e
  have near (a) : dist (turn Θ (Y a ⊔ C)) (perm g (Y a ⊔ C)) ≤ ε := by
    have : turn Θ (pi fun a => Y a ⊔ C) = pi fun a => turn Θ (Y a ⊔ C) := by
      ext v; simp only [mem_turn, Lin.Sub.mem_pi]
      refine ⟨fun ⟨x, m, t⟩ a => ⟨_, m a, fun i => t (a, i)⟩, fun H => ?_⟩
      choose x m t using H; exact ⟨fun p => x p.1 p.2, m, fun p => t p.1 p.2⟩
    rw [this, Lax.map_pi, dist_pi] at d
    exact (Finset.single_le_sum (f := fun a => dist (turn Θ (Y a ⊔ C)) (perm g (Y a ⊔ C))) (fun _ _ => dist_nonneg) (Finset.mem_univ a)).trans d.le
  let T : Ω.Sub (ι × ι ⊕ ι × ι) := inter fun q : ι × ι => Θ.comap (.pull (Sum.elim (fun _ => .inr q.swap) fun _ => .inl q))
  have rel x z : T.Rel x z ↔ ∀ a b, Sum.elim (fun _ => z (b, a)) (fun _ => x (a, b)) ∈ Θ := by
    simp only [T, Lin.Sub.Rel, Lin.Sub.mem_inter, Lin.Sub.mem_comap, Mat.pull_app, Prod.forall]
    congr! 3 with a b; ext (_ | _) <;> rfl
  have zero z : T.Rel 0 z ↔ z = 0 :=
    ⟨fun t => funext fun q => congrFun ((p.auto.zero_iff ((rel ..).1 t q.2 q.1)).2 rfl) (), fun t => by simp [t]⟩
  have total : T.relPreimage ⊤ = ⊤ := top_unique fun x _ => by
    choose z t using fun q => p.auto.target fun _ => x q
    exact mem_relPreimage.2 ⟨fun q => z q.swap (), trivial, (rel ..).2 fun a b => t (a, b)⟩
  have pre (Y : Ω.Sub ι) : T.relPreimage (Y.left ι) ≤ (turn Θ Y).right ι := fun x t => by
    obtain ⟨z, y, t⟩ := mem_relPreimage.1 t
    exact mem_right.2 fun a => mem_turn.2 ⟨_, mem_left.1 y a, (rel ..).1 t a⟩
  let r := (Equiv.prodSumDistrib ι ι ι).symm
  obtain ⟨R, cR, oD⟩ := exists_on ((shear T (C.left ι)).reindex r)
  obtain ⟨Φ, ph, mΦ, f⟩ := h.ample.exists_packing (ι ⊕ ι) (cS.union cR)
  let C' := pack (packAlong ι Φ) ((shear T (C.left ι)).reindex r)
  have H (Y) (o : On S Y) :
      2 * Nat.card ι * rk (Y ⊓ C') = rk ((Y ⊓ C).left ι ⊓ T.relPreimage ((Y ⊔ C).left ι)) + Nat.card ι * rk (Y ⊓ C) := by
    have := ph.rk_packAlong (On.indep_compl ((On _).inf ((On _).left (On.inl o)) (On.inr oD)) f)
    rw [(ph.along ι).pack_inf, ph.pack_left (On.indep_compl (On.inl o) f)] at this
    rw [this, show Y.left (ι ⊕ ι) = ((Y.left ι).prod (Y.left ι)).reindex r by ext; simp [r], ← reindex_inf, rk_reindex,
      rk_inf_shear zero, ← left_inf, ← left_sup, rk_left, Nat.card_sum]
    push_cast; field_simp; ring
  refine ⟨C', k.pack (k.packAlong mΦ) (by unfold shear T; in_class), ?_, fun a => ?_⟩
  · have := H ⊤ (by simp)
    simp [total] at this; nlinarith
  · have l := (abs_le.1 (abs_rk_sub_le ((Y a ⊓ C).tens (turn Θ (Y a ⊔ C))) ((Y a ⊓ C).tens (perm g (Y a ⊔ C))))).2
    grw [dist_tens_le_card, near, dist_self, rk_tens (On.indep ((On _).inf (oY a) oC) (On.image ((On _).sup (oY a) oC) g) i), Emb.rk_eq] at l
    grw [H _ (oY a), pre, ← tens]; linarith

private theorem exists_near_general (y : ∀ a, old k (Y a)) (c : k C) (r : ∀ a, rk (Y a) + rk C ≤ Nat.card ι) (e : 0 < ε) :
    ∃ C', k C' ∧ rk C' = rk C ∧ ∀ a, rk (Y a ⊓ C') ≤ ε := by
  cases isEmpty_or_nonempty ι
  · exact ⟨C, c, rfl, fun _ => (rk_le_card _).trans (by simpa using e.le)⟩
  have n : (0 : ℝ) < Nat.card ι := Nat.cast_pos.2 Nat.card_pos
  obtain ⟨δ, d, q, s⟩ : ∃ δ > 0, 12 * Nat.card ι * δ ≤ ε ^ 2 ∧ δ ≤ ε :=
    ⟨min (ε ^ 2 / (12 * Nat.card ι)) ε, by positivity, (le_div_iff₀' (by positivity)).1 (min_le_left ..), min_le_right ..⟩
  have (m : ℕ) : ∃ C', k C' ∧ rk C' = rk C ∧ ∀ a, rk (Y a ⊓ C') ≤ ε ∨ rk (Y a ⊓ C') + m * δ ≤ Nat.card ι := by
    induction m with
    | zero => exact ⟨C, c, rfl, fun _ => .inr (by simpa using rk_le_card _)⟩
    | succ m ih =>
      obtain ⟨D, c, e, b⟩ := ih
      obtain ⟨D', c', e', b'⟩ := improve h y c d
      refine ⟨D', c', e'.trans e, fun a => ?_⟩
      have l := b' a; have := rk_nonneg (Y a ⊓ D)
      grw [show rk (Y a ⊔ D) ≤ Nat.card ι - rk (Y a ⊓ D) by linarith [rk_sup_add_inf (Y a) D, r a]] at l
      rcases le_total (rk (Y a ⊓ D)) (ε / 2) with z | z
      · exact .inl (le_of_mul_le_mul_left (by nlinarith) n)
      have : rk (Y a ⊓ D') + δ ≤ rk (Y a ⊓ D) := le_of_mul_le_mul_left (by nlinarith) n
      exact (b a).imp (fun _ => by linarith) fun _ => by push_cast; linarith
  obtain ⟨m, l⟩ := exists_nat_gt (Nat.card ι / δ)
  obtain ⟨D, c, e, b⟩ := this m
  exact ⟨D, c, e, fun a => (b a).resolve_right fun _ => by linarith [(div_lt_iff₀ d).1 l, rk_nonneg (Y a ⊓ D)]⟩

open Filter Topology in
private theorem exists_avoiding [Nonempty α] (y : ∀ a, old k (Y a)) (n : ∀ a, Y a ≠ ⊤) : ∃ D, k D ∧ D ≠ ⊥ ∧ ∀ a, Y a ⊓ D = ⊥ := by
  have := Fintype.ofFinite α
  obtain ⟨t, p, l⟩ := (eventually_all.2 fun a => eventually_lt_nhds (sub_pos.2 (rk_strictMono (n a).lt_top))).exists_gt
  obtain ⟨C, c, -, -, rfl⟩ := h.exists_between (ι := ι) (t := t) k.bot k.top bot_le (by simpa using p.le)
    (by have a := Classical.arbitrary α; linarith [l a, rk_nonneg (Y a)])
  obtain ⟨ε, e, s⟩ := exists_pos_mul_lt p (Fintype.card α)
  obtain ⟨B, b, r, g⟩ := exists_near_general h y c (fun a => by linarith [l a, rk_top (L := Ω) (ι := ι)]) e
  let Z := Finset.univ.sup fun a => Y a ⊓ B
  obtain ⟨D, d, le, z, -, q⟩ := h.exists_compl_in (X := Z) ((old k).finsetSup fun a _ => (old k).inf (y a) (le_baseConstantPart b)) b
  refine ⟨D, d, ?_, fun a => bot_unique (z ▸ le_inf ((inf_le_inf_left _ le).trans (Finset.le_sup (f := fun a => Y a ⊓ B) (Finset.mem_univ a))) inf_le_right)⟩
  rintro rfl
  have : rk Z ≤ ∑ a, rk (Y a ⊓ B) := by simpa using exc_finsetSup_le_sum Finset.univ (fun a => Y a ⊓ B) fun _ => ⊥
  have u := Finset.sum_le_card_nsmul Finset.univ _ _ fun a _ => g a
  simp only [Finset.card_univ, nsmul_eq_mul, rk_bot] at u q
  linarith [rk_le_rk_add_excess B Z]

theorem exists_step (y : ∀ a, old k (Y a)) (n' : k N') (n : k N) (l : N' < N) :
    ∃ C, k C ∧ N' < C ∧ C < N ∧ ∀ a, Y a ⊓ C ≤ N' ∨ N ≤ Y a ⊔ N' := by
  obtain ⟨B, b, i⟩ := h.exists_isCompl (le_baseConstantPart n)
  have cut {Z : Ω.Sub ι} (z : Z ≤ N) : (Z ⊔ B) ⊓ N = Z := by rw [sup_inf_assoc_of_le _ z, i.symm.inf_eq_bot, sup_bot_eq]
  let Z (a : Option {a // ¬N ≤ Y a ⊔ N'}) : Ω.Sub ι := (a.elim ⊥ (Y ·) ⊔ N') ⊓ N
  obtain ⟨D, d, ne, H⟩ := exists_avoiding h (Y := fun a => Z a ⊔ B)
    (fun a => (old k).sup ((old k).inf ((old k).sup (by cases a; exacts [(old k).bot, y _]) (le_baseConstantPart n')) (le_baseConstantPart n)) (le_baseConstantPart b)) fun a e => by
      have := cut (Z := Z a) inf_le_right
      rw [e, top_inf_eq, right_eq_inf] at this
      rcases a with _ | a; exacts [l.not_ge (by simpa using this), a.2 this]
  let C := (N' ⊔ B ⊔ D) ⊓ N
  have lt : N' < C := lt_of_le_of_ne (le_inf (le_sup_left.trans le_sup_left) l.le) fun e => by
    have : B ⊔ C = N' ⊔ B ⊔ D := by
      rw [show C = N ⊓ _ from inf_comm .., ← sup_inf_assoc_of_le _ (le_sup_right.trans le_sup_left), i.symm.sup_eq_top, top_inf_eq]
    rw [← e, sup_comm B, left_eq_sup] at this
    simpa [Z, l.le, this, ne] using H none
  have r := rk_strictMono lt
  obtain ⟨C', c', lo, hi, e⟩ := h.exists_between (t := (rk N' + rk C) / 2) n' (show k C by unfold C; in_class) lt.le (by linarith) (by linarith)
  refine ⟨C', c', lo.lt_of_ne (by rintro rfl; linarith), (hi.lt_of_ne (by rintro rfl; linarith)).trans_le inf_le_right,
    fun a => or_iff_not_imp_right.2 fun m => ?_⟩
  have z : N' ⊔ B ≤ Z (some ⟨a, m⟩) ⊔ B := sup_le_sup_right (le_inf le_sup_right l.le) _
  calc Y a ⊓ C' ≤ Y a ⊓ C := inf_le_inf_left _ hi
    _ ≤ (N' ⊔ B ⊔ D) ⊓ (Z (some ⟨a, m⟩) ⊔ B) ⊓ N := by simp only [C, Z, Option.elim]; order
    _ = N' := by rw [sup_inf_assoc_of_le _ z, inf_comm D, H, sup_bot_eq, cut l.le]

theorem exists_general_chain (y : ∀ a, old k (Y a)) (n' : k N') (n : k N) (l : N' ≤ N) : ∃ C : ℝ → Ω.Sub ι, Monotone C ∧
    (∀ t, rk N' ≤ t → t ≤ rk N → rk (C t) = t) ∧ ∀ t, k (C t) ∧ N' ≤ C t ∧ C t ≤ N ∧ ∀ a, Y a ⊓ C t ≤ N' ∨ N ≤ Y a ⊔ C t := by
  let p : Set (Ω.Sub ι) := {C | k C ∧ (C ≤ N' ∨ N' ≤ C) ∧ (C ≤ N ∨ N ≤ C) ∧ ∀ a, Y a ⊓ C ≤ N' ∨ N ≤ Y a ⊔ C}
  have cl : IsClosed p := (k.closed ι).inter <| (isClosed_Iic.union isClosed_Ici).inter <| (isClosed_Iic.union isClosed_Ici).inter <|
    show IsClosed {C | ∀ a, Y a ⊓ C ≤ N' ∨ N ≤ Y a ⊔ C} by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun a => (isClosed_le (f := (Y a ⊓ ·)) (by fun_prop) continuous_const).union (isClosed_le (g := (Y a ⊔ ·)) continuous_const (by fun_prop))
  obtain ⟨c, sub, ch, all⟩ := exists_chain_of_dense cl ⟨k.bot, by simp⟩ ⟨k.top, by simp⟩ fun A a B b lt => by
    by_cases u : A < N' ∧ N' < B
    · exact ⟨N', ⟨n', by simp [l]⟩, u⟩
    by_cases v : A < N ∧ N < B
    · exact ⟨N, ⟨n, by simp [l]⟩, v⟩
    obtain ⟨C, c, lo, hi, g⟩ := h.exists_step y a.1 b.1 lt
    have cmp {M} (u : ¬(A < M ∧ M < B)) (a : A ≤ M ∨ M ≤ A) (b : B ≤ M ∨ M ≤ B) : C ≤ M ∨ M ≤ C := by
      by_contra! w; exact u ⟨by rcases a with a | a <;> order, by rcases b with b | b <;> order⟩
    refine ⟨C, ⟨c, cmp u a.2.1 b.2.1, cmp v a.2.2.1 b.2.2.1, fun i => ?_⟩, lo, hi⟩
    rcases a.2.2.2 i with a | a
    · rcases b.2.2.2 i with b | b
      · exact .inl ((inf_le_inf_left _ hi.le).trans b)
      · exact (g i).imp (fun g => (le_inf inf_le_left g).trans a) fun g => b.trans (sup_le le_sup_left (g.trans (sup_le_sup_left lo.le _)))
    · exact .inr (a.trans (sup_le_sup_left lo.le _))
  have le {A B : Ω.Sub ι} (c : A ≤ B ∨ B ≤ A) (r : rk A ≤ rk B) : A ≤ B := c.elim id fun c => (eq_of_le_of_rk_le c r).ge
  have hi (t : ℝ) : max (rk N') (min t (rk N)) ≤ rk N := max_le (rk_mono l) (min_le_right ..)
  choose C m r using fun t : ℝ => all ⟨le_max_of_le_left (rk_nonneg N'), (hi t).trans (rk_mono le_top)⟩
  exact ⟨C, fun s t st => le (ch.total (m s) (m t)) (by rw [r, r]; gcongr), fun t a b => by simp [r, a, b], fun t =>
    let ⟨a, b, c, d⟩ := sub (m t); ⟨a, le b.symm (by simp [r]), le c (r t ▸ hi t), d⟩⟩

theorem exists_general_between (y : ∀ a, old k (Y a)) (n' : k N') (n : k N) (l : N' ≤ N) (lo : rk N' ≤ t) (hi : t ≤ rk N) :
    ∃ C, k C ∧ N' ≤ C ∧ C ≤ N ∧ rk C = t ∧ ∀ a, Y a ⊓ C ≤ N' ∨ N ≤ Y a ⊔ C :=
  let ⟨C, _, r, g⟩ := h.exists_general_chain y n' n l
  ⟨C t, (g t).1, (g t).2.1, (g t).2.2.1, r t lo hi, (g t).2.2.2⟩

theorem exists_general (y : ∀ a, old k (Y a)) (n : k N) (lo : 0 ≤ t) (hi : t ≤ rk N) :
    ∃ C, k C ∧ C ≤ N ∧ rk C = t ∧ ∀ a, exc C (Y a) = min t (exc N (Y a)) := by
  obtain ⟨C, c, -, l, rfl, g⟩ := h.exists_general_between y k.bot n bot_le (by simpa) hi
  refine ⟨C, c, l, rfl, fun a => le_antisymm (le_min (excess_le_rk₂ ..) (excess_mono₃ l le_rfl)) ?_⟩
  rcases g a with g | g
  · rw [excess_eq_rank_sub_rank_inf₂ C, inf_comm C, le_bot_iff.1 g]; simp
  · exact min_le_of_right_le (sub_le_sub_right (rk_mono (sup_le (sup_comm (Y a) C ▸ g) le_sup_right)) _)

theorem exists_common_compl_ge (y : ∀ a, old k (Y a)) (e : ∀ a b, rk (Y a) = rk (Y b)) (d : k D) (z : ∀ a, Y a ⊓ D = ⊥) :
    ∃ C, k C ∧ D ≤ C ∧ ∀ a, IsCompl (Y a) C := by
  rcases isEmpty_or_nonempty α with _ | ⟨⟨b⟩⟩
  · exact ⟨D, d, le_rfl, isEmptyElim⟩
  have top (Y : Ω.Sub ι) := rk_mono (le_top (a := Y))
  obtain ⟨C, c, l, -, r, g⟩ := h.exists_general_between (t := rk (⊤ : Ω.Sub ι) - rk (Y b)) y d k.top le_top
    (by linarith [rk_sup_add_inf (Y b) D, rk_eq_zero.2 (z b), top (Y b ⊔ D)]) (by simp)
  refine ⟨C, c, l, fun a => ?_⟩
  have s := rk_sup_add_inf (Y a) C
  have : rk (Y a ⊓ C) = 0 := (g a).elim (fun g => rk_eq_zero.2 (bot_unique (z a ▸ le_inf inf_le_left g))) fun g => by
    rw [top_unique g] at s; linarith [e a b]
  exact .of_eq (rk_eq_zero.1 this) (eq_of_le_of_rk_le le_top (by linarith [e a b]))

theorem exists_common_compl (y : ∀ a, old k (Y a)) (e : ∀ a b, rk (Y a) = rk (Y b)) : ∃ C, k C ∧ ∀ a, IsCompl (Y a) C := by
  simpa using h.exists_common_compl_ge y e k.bot (by simp)

theorem exists_common_compl_near [Fintype α] [Nonempty α] (y : ∀ a, old k (Y a)) (e : ∀ a, rk (Y a) = t) (d : k D) :
    ∃ C, k C ∧ (∀ a, IsCompl (Y a) C) ∧ dist C D ≤ 2 * ∑ a, rk (Y a ⊓ D) + (Nat.card ι - t - rk D) := by
  let Z := Finset.univ.sup fun a => Y a ⊓ D
  obtain ⟨B, b, le, z, -, q⟩ := h.exists_compl_in (X := Z) ((old k).finsetSup fun a _ => (old k).inf (y a) (le_baseConstantPart d)) d
  obtain ⟨C, c, l, i⟩ := h.exists_common_compl_ge y (by simp [e]) b fun a =>
    bot_unique (z ▸ le_inf ((inf_le_inf_left _ le).trans (Finset.le_sup (f := fun a => Y a ⊓ D) (Finset.mem_univ a))) inf_le_right)
  have : rk Z ≤ ∑ a, rk (Y a ⊓ D) := by simpa using exc_finsetSup_le_sum Finset.univ (fun a => Y a ⊓ D) fun _ => ⊥
  have a := Classical.arbitrary α
  have s := rk_sup_add_inf (Y a) C
  rw [(i a).sup_eq_top, (i a).inf_eq_bot, rk_top, rk_bot, e] at s
  refine ⟨C, c, i, (dist_triangle_left _ _ B).trans ?_⟩
  rw [dist_of_le l, dist_of_le le]; linarith [rk_le_rk_add_excess D Z]

theorem exists_isCompl_near (x : old k X) (d : k D) : ∃ C, k C ∧ IsCompl X C ∧ dist C D ≤ rk (X ⊓ D) + exc ⊤ (X ⊔ D) := by
  obtain ⟨C, c, i, l⟩ := h.exists_common_compl_near (fun _ : Unit => x) (fun _ => rfl) d
  refine ⟨C, c, i (), l.trans ?_⟩
  rw [excess_of_ge₂ le_top, rk_top, Fintype.sum_unique]; linarith [rk_sup_add_inf X D]

end GaussianFoundations.Galois.SubField.Rich

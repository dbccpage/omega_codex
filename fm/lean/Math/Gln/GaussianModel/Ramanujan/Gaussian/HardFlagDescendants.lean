import Gln.GaussianModel.Ramanujan.Pigeonhole.DephasingByReading
import Gln.GaussianModel.Ramanujan.Pigeonhole.BlockWidth
import Gln.GaussianModel.Ramanujan.Gaussian.UniformVariables

noncomputable section

namespace RamanujanBound.Gauss
open GaussianFoundations Finset Pigeon
open scoped BigOperators

variable {L : Lin} [Ranked L] [Complete L] {σ Ω A B C : Type} [Fintype σ] [DecidableEq σ] [Fintype Ω] [Fintype A] [Fintype B] [Fintype C] {β γ : Type}

variable (L σ) in
structure Hidden where
  ι : Type
  [fintype : Fintype ι]
  [nonempty : Nonempty ι]
  π : ι → Equiv.Perm σ
  y : GaussianFoundations.Flag (L.Sub ι)
  bdd : IsBdd y

attribute [instance] Hidden.fintype Hidden.nonempty

namespace Hidden
variable (s : Hidden L σ)

def read (k : Ω → β) (p : (σ → Ω) × s.ι) (i : σ) : β := k (p.1 (s.π p.2 i))

def flag (k : Ω → β) : GaussianFoundations.Flag (L.Sub ((σ → Ω) × s.ι)) := nearestSplitFlag (s.read k) (rep _ s.y)

def cost (k : Ω → β) : ℝ := phase (s.read k) (rep _ s.y)

abbrev next (A : Type) [Fintype A] [Nonempty A] : Hidden L σ := ⟨(σ → A) × s.ι, (s.π ·.2), s.flag id, (s.bdd.map _).nearestSplitFlag _⟩

def price (m : ℕ) : ℝ := s.cost (@id (Fin m))

@[simp] theorem price_flagDisplacement_nonneg (m) : 0 ≤ s.price m := phase_nonneg

theorem phase_congr {ι : Type} [Finite ι] {f : ι → β} {g : ι → γ} (e : ∀ i j, f i = f j ↔ g i = g j) (y : GaussianFoundations.Flag (L.Sub ι)) :
    phase f y = phase g y := by rw [phase, phase, nearestSplitFlag_congr e]

theorem cost_dephasingSize_eq [Nonempty C] {k : Ω → β} (e : C × A ≃ Ω) (h : ∀ p q, k (e p) = k (e q) ↔ p.2 = q.2) : s.cost k = s.cost (@id A) := by
  rw [cost, cost, ← phase_rep_snd (κ := σ → C) (s.read id), ← phase_rep_equiv ((Equiv.arrowProdEquivProdArrow ..).symm.trans (.piCongrRight fun _ : σ => e))]
  exact phase_congr (by simp [read, funext_iff, h]) _

theorem cost_dephasingSize_equiv (e : A ≃ B) : s.cost (@id B) = s.cost (@id A) := s.cost_dephasingSize_eq ((Equiv.punitProd _).trans e) (by simp)

theorem phase_flag [Nonempty A] [Nonempty C] {k : Ω → β} {l : Ω → γ} (e : C × B × A ≃ Ω) (h : ∀ p q, k (e p) = k (e q) ↔ p.2.2 = q.2.2)
    (h' : ∀ p q, l (e p) = l (e q) ↔ p.2 = q.2) : (s.next A).cost (@id B) ≤ phase (s.read l) (s.flag k) := by
  let E : (σ → C) × (σ → B) × (σ → A) × s.ι ≃ (σ → Ω) × s.ι := (Equiv.prodAssoc ..).symm.trans <| (Equiv.prodAssoc ..).symm.trans <| .prodCongr
    ⟨fun p j => e (p.1.1 j, p.1.2 j, p.2 j), fun w => ((fun j => (e.symm (w j)).1, fun j => (e.symm (w j)).2.1), fun j => (e.symm (w j)).2.2),
      fun _ => by simp, fun _ => by simp⟩ (.refl _)
  have : rep (σ → Ω) s.y = move E (rep _ (rep _ (rep _ s.y))) := by
    simp only [E, ← move_move]
    rw [rep_rep (κ := σ → C), move_move _ (.prodAssoc ..), Equiv.self_trans_symm, move_refl, rep_rep, move_move _ (.prodAssoc ..), Equiv.self_trans_symm,
      move_refl, move_rep, move_refl]
  rw [cost, ← phase_rep (κ := σ → C), flag, this, nearestSplitFlag_move, phase_move]
  change phase _ (rep _ (rep _ (nearestSplitFlag _ _))) ≤ _
  rw [← nearestSplitFlag_rep, ← nearestSplitFlag_rep, nearestSplitFlag_congr (g := fun i => s.read k (E i)) (by simp [read, funext_iff, h, E])]
  exact phase_mono (by simp +contextual [read, funext_iff, h', E]) _

theorem cost_dephasingSize_next_le [Nonempty A] (k : Ω → β) : (s.next A).cost k ≤ s.cost k := by
  change phase _ (rep _ (nearestSplitFlag _ _)) ≤ _
  rw [← nearestSplitFlag_rep]; refine (nearestSplitFlag_after ..).trans_eq ?_
  rw [← phase, rep_rep, phase_move, ← phase_rep_equiv (.prodComm ..), cost, ← phase_rep_snd (κ := σ → A) (s.read k)]; rfl

theorem phase_bit [Nonempty A] (l : A → σ → Bool) : phase (fun p i => l p.1 (s.π p.2 i)) (rep A s.y) ≤ 2 * s.price 2 := by
  have a := (s.cost_dephasingSize_equiv finTwoEquiv).le
  rw [cost, ← phase_rep_snd (κ := A)] at a
  have b := a
  rw [← phase_rep_equiv (.prodComm ..)] at a
  rw [← phase_rep_equiv (κ := (σ → Bool) × A) ⟨fun p => (p.2, fun j => p.1 j ^^ l p.2 j), fun p => (fun j => p.2 j ^^ l p.1 j, p.1),
    fun _ => by simp, fun _ => by simp⟩] at b
  rw [← phase_rep_snd (κ := σ → Bool), two_mul]
  refine le_trans (phase_mono ?_ _) ((phase_prod_le ..).trans (add_le_add a b))
  simp +contextual [read, funext_iff]

theorem price_flagDisplacement_sq_add_le_mul (a b : ℕ) [NeZero a] [NeZero b] : s.price a ^ 2 + (s.next (Fin a)).price b ^ 2 ≤ s.price (b * a) ^ 2 := by
  have := s.phase_flag (k := Prod.snd) (l := id) (.punitProd (Fin b × Fin a)) (by simp) (by simp)
  simp only [price, s.cost_dephasingSize_equiv finProdFinEquiv, ← s.cost_dephasingSize_eq (k := Prod.snd) (.refl (Fin b × Fin a)) (by simp)]
  refine le_trans (add_le_add le_rfl (pow_le_pow_left₀ phase_nonneg (this.trans (phase_le (splits_nearestSplitFlag _ _))) 2))
    (nearestSplitFlag_pythagoras _ fun t => Splits.mono (splits_nearestSplitFlag _ _ t) ?_)
  simp +contextual [read, funext_iff]

theorem price_flagDisplacement_le {a b : ℕ} [NeZero a] (l : a ≤ b) : s.price a ≤ s.price b + 2 * s.price 2 := by
  have pa := NeZero.pos a
  have := NeZero.of_pos (pa.trans_le l)
  have e {a b N : ℕ} [NeZero b] (h : a * b = N) : s.cost (fun x : Fin N => x.1 / b) = s.price a := by
    subst h
    exact s.cost_dephasingSize_eq ((Equiv.prodComm ..).trans finProdFinEquiv) (by simp [Nat.add_mul_div_left _ _ (NeZero.pos b), Nat.div_eq_of_lt, Fin.val_inj])
  rw [← e (a := a) (b := b) rfl, ← e (mul_comm b a)]
  refine le_trans (phase_mono (fun p q h => ?_) _) ((phase_prod_le ..).trans
    (add_le_add le_rfl (s.phase_bit fun (w : σ → Fin (a * b)) j => (w j).1 / b % 2 = 0)))
  have k {x y : ℕ} (h : x / a = y / a) : x / b ≤ y / b + 1 := by
    rw [← Nat.add_div_right _ (NeZero.pos b)]
    exact Nat.div_le_div_right (by linarith [h ▸ Nat.lt_div_mul_add (a := x) pa, Nat.div_mul_le_self y a])
  funext i
  have u := congrFun (congrArg Prod.fst h) i
  have v := congrFun (congrArg Prod.snd h) i
  have := k u; have := k u.symm
  simp only [read, decide_eq_decide] at v ⊢; omega

variable {n : ℕ} (w : σ → Fin n → Bool)

def width : ℝ := 𝔼 ξ, wid s.y fun a => matchSum ξ w (s.π a)

def terms (t : Finset (Fin n)) (ξ : σ → Fin n → Bool) (π : Equiv.Perm σ) : ℝ := (∑ i, ∑ l ∈ t, if ξ i l = w (π i) l then 1 else -1) / √(Fintype.card σ)

omit [Complete L] in
theorem expect_width_le_add_ndist {ι : Type} [Fintype ι] [Nonempty ι] (π : ι → Equiv.Perm σ) (t : Finset (Fin n)) (y z : GaussianFoundations.Flag (L.Sub ι)) :
    𝔼 ξ, wid y (terms w t ξ <| π ·) ≤ 𝔼 ξ, wid z (terms w t ξ <| π ·) + 2 * √(#t) * normalisedDist y z := by
  have sq π : 𝔼 ξ, terms w t ξ π ^ 2 ≤ #t := by
    have := (signSum_moments (univ (α := σ) ×ˢ t)).1
    rw [← Fintype.expect_equiv (f := fun ξ : σ → Fin n → Bool => (∑ i, ∑ l ∈ t, if ξ i l = w (π i) l then (1 : ℝ) else -1) ^ 2)
      ⟨fun ξ p => ξ p.1 p.2 == w (π p.1) p.2, fun e i l => e (i, l) == w (π i) l, fun _ => by simp, fun _ => by simp⟩ _ (by simp [signSum, sum_product])] at this
    simp only [terms, div_pow, ← expect_div, this]
    exact div_le_of_le_mul₀ (by positivity) (by positivity) (by simp [mul_comm])
  have := expect_sqrt_le (f := fun ξ => 𝔼 a, terms w t ξ (π a) ^ 2) (c := √(#t)) (fun _ => by positivity) (by positivity)
    (by rw [expect_comm]; exact expect_le univ_nonempty fun a _ => by simpa using sq _)
  have p := normalisedDist_nonneg y z
  grw [← this, mul_expect, expect_mul, ← expect_add_distrib]
  exact expect_le_expect fun ξ _ => sub_le_iff_le_add'.1 (le_of_abs_le (abs_width_sub_le ..))

theorem width_le_next (m : ℕ) [NeZero m] : s.width w ≤ (s.next (Fin m)).width w + 2 * √n * s.price m := by
  have := expect_width_le_add_ndist w (s.next (Fin m)).π univ (rep _ s.y) (s.flag id)
  rw [card_fin] at this; exact le_trans (expect_le_expect fun ξ _ => (width_rep_snd ..).ge) this

theorem width_le : s.width w ≤ n * (4 * s.price 2) := by
  have e ξ π : matchSum ξ w π = ∑ l, terms w {l} ξ π := by simp only [matchSum, terms, sum_singleton, ← sum_div]; rw [sum_comm]
  simp only [width, e]
  refine (expect_le_expect fun _ _ => width_sum_le ..).trans ?_
  rw [expect_sum_comm]; refine (sum_le_card_nsmul _ _ (4 * s.price 2) fun l _ => ?_).trans (by simp)
  have a := expect_width_le_add_ndist w s.π {l} s.y (nearestSplitFlag (fun a i => w (s.π a i) l) s.y)
  have b := (phase_rep (fun a i => w (s.π a i) l) s.y).ge.trans (s.phase_bit fun (_ : Unit) j => w j l)
  rw [expect_eq_zero (f := fun ξ => wid (nearestSplitFlag _ _) _) fun ξ _ => ?_, ← phase] at a
  · simp only [card_singleton, Nat.cast_one, Real.sqrt_one] at a; linarith
  · simp only [terms, sum_singleton]
    exact width_eq_zero_of_splits (splits_nearestSplitFlag _ _) fun r : σ → Bool => (∑ i, if ξ i l = r i then 1 else -1) / √(Fintype.card σ)

def Stable (N : ℕ) (ε : ℝ) : Prop := ∀ (a : ℕ) [NeZero a], a ≤ N → ∀ b ∈ Icc 1 N, s.price b ^ 2 - ε ≤ (s.next (Fin a)).price b ^ 2

theorem exists_stable {N : ℕ} {ε δ : ℝ} (p : 0 ≤ δ) (l : ∀ m ∈ Icc 1 N, s.price m ≤ δ) {j : ℕ} (h : ∑ m ∈ Icc 1 N, s.price m ^ 2 < j * ε) :
    ∃ t : Hidden L σ, t.Stable N ε ∧ (∀ m, t.price m ≤ s.price m) ∧ s.width w ≤ t.width w + j * (2 * √n * δ) := by
  induction j generalizing s with
  | zero => exact absurd h (by simpa using by positivity)
  | succ j ih =>
    by_cases k : s.Stable N ε
    · exact ⟨s, k, fun _ => le_rfl, le_add_of_nonneg_right (by positivity)⟩
    simp only [Stable, not_forall, not_le] at k
    obtain ⟨a, _, la, b, lb, k⟩ := k
    have le m : (s.next (Fin a)).price m ≤ s.price m := s.cost_dephasingSize_next_le _
    have := single_le_sum (f := fun m => s.price m ^ 2 - (s.next (Fin a)).price m ^ 2) (fun m _ => sub_nonneg.2 (pow_le_pow_left₀ (by simp) (le m) 2)) lb
    rw [sum_sub_distrib] at this; rw [Nat.cast_succ] at h ⊢
    obtain ⟨t, x, y, z⟩ := ih (s.next (Fin a)) (fun m k => (le m).trans (l m k)) (by linarith)
    refine ⟨t, x, fun m => (y m).trans (le m), ?_⟩
    grw [s.width_le_next w a, l a (mem_Icc.2 ⟨NeZero.pos a, la⟩)]; linarith

end Hidden

theorem exists_descendant {K : ℝ} (h : HardWith L K) (N : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (s : Hidden L σ), ∃ c > 0, s.Stable N (ε / c ^ 2) ∧ 1 / (8 * K) ≤ c * s.price 2 ∧
      ∀ m > 0, ∀ k : ℕ, m ≤ 2 ^ k → c * s.price m ≤ 4 * K * √k := by
  have k := h.1
  obtain ⟨j, big⟩ := exists_nat_gt (N * (4 * K * √N) ^ 2 / ε)
  obtain ⟨n, ⟨H⟩, l⟩ := (h.2.and_eventually ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (j * (2 * (4 * K * √N)) * (2 * K)))).exists
  have c : 0 < √n := lt_of_le_of_lt (by positivity) l
  let s : Hidden L H.σ := ⟨H.α, H.π, H.ν, H.bdd⟩
  have b m (p : 0 < m) (k : ℕ) (l : m ≤ 2 ^ k) : s.price m ≤ 4 * K * √k / √n := by
    have := NeZero.of_pos p
    rw [mul_div_assoc, ← Real.sqrt_div (by positivity)]; exact H.phase_reading_le_sqrt (β := Fin m) (by simpa) id
  have b' m (l : m ∈ Icc 1 N) := b m (mem_Icc.1 l).1 N ((mem_Icc.1 l).2.trans N.lt_two_pow_self.le)
  obtain ⟨t, x, y, z⟩ := s.exists_stable H.word (ε := ε / √n ^ 2) (by positivity) b' (j := j) (by
    refine (sum_le_sum fun m l => pow_le_pow_left₀ (by simp) (b' m l) 2).trans_lt ?_
    rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, div_pow, ← mul_div_assoc, ← mul_div_assoc]
    exact div_lt_div_of_pos_right ((div_lt_iff₀ pos).1 big) (by positivity))
  refine ⟨_, _, _, t, √n, c, x, ?_, fun m p k l => (le_div_iff₀' c).1 ((y m).trans (b m p k l))⟩
  have u := t.width_le H.word
  rw [← Real.sq_sqrt n.cast_nonneg] at u
  rw [mul_assoc 2, mul_div_cancel₀ _ c.ne'] at z; rw [← lt_div_iff₀ (by positivity), Function.comp_apply] at l
  refine le_of_mul_le_mul_left ?_ c
  linear_combination (H.wide.trans z + u + l.le) / 4

end RamanujanBound.Gauss

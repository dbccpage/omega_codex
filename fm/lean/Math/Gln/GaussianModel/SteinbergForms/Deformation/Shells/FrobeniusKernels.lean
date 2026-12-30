import Gln.GaussianModel.SteinbergForms.Deformation.Shells.QuasiLogarithms
import Gln.GaussianModel.SteinbergForms.Deformation.Shells.IntermediateValues

noncomputable section

namespace SteinbergForms.Deform.Shell

open MvPowerSeries Abelian SteinbergRankThree.Half Filter IsUltrametricDist Topology
open scoped NNReal

variable [Datum] {ι : Type} [Fintype ι] {x : ι → Cl} {B r : ℝ≥0} {ψ : Germ ι ι Cl}

theorem Rising.mean_eq {n d} {b r : ℤ → ℝ} (h : Rising n d b) (p : ∀ k, r (k + n) = r k + d) (a : ∀ k, r (k + 1) - b (k + 1) = ℓ * (r k - b (k + 1))) (k) :
    mean b k = r k := by
  linarith [h.mean_le p (fun k => (a k).le) k,
    h.mean_le (r := fun k => 2 * mean b k - r k) (fun k => by rw [p, h.mean_period]; ring) (fun k => by linarith [a k, h.mean_succ k]) k]

def excess (o : Option (Fin 2)) (k : ℤ) : ℝ := mean (stair o ·) k - stair o k

def cyclo : ℝ := 1 + (ℓ - 1 : ℝ)⁻¹

theorem one_lt_cyclo : 1 < cyclo := lt_add_of_pos_right _ (inv_pos.2 (sub_pos.2 one_lt))

theorem cyclo_eq : cyclo = ℓ * (cyclo - 1) := by have := sub_pos.2 one_lt; unfold cyclo; field_simp; ring

theorem excess_none (k) : excess none k = cyclo := sub_eq_of_eq_add' <|
  (isStair none).rising.mean_eq (r := (· + cyclo)) (by simp [dim, add_right_comm]) (fun k => by simp only [stair]; push_cast; linarith [cyclo_eq]) k

theorem mean_zero (k) : mean (stair (some 0) ·) k = k + cyclo - mean (stair (some 1) ·) k := by
  have h := (isStair (some 1)).rising
  refine (isStair _).rising.mean_eq (r := fun k => k + cyclo - mean (stair (some 1) ·) k) (fun k => ?_) (fun k => ?_) k
  · rw [h.mean_period]; simp [dim]; ring
  · rw [show stair (some 0) (k + 1) = k + 1 - stair (some 1) (k + 1) from rfl]; push_cast; linarith [cyclo_eq, h.mean_succ k]

theorem inType_some (i) (j : Fin n) : InType (some i) j ↔ (j = .last m ↔ i = 1) := by
  have : ((j : ℤ) + 1) / n = if j = .last m then 1 else 0 := by
    split_ifs with h
    · rw [h]; exact Int.ediv_self (by omega)
    · exact coe_div ⟨j + 1, Nat.succ_lt_succ (Fin.val_lt_last h)⟩
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals simp only [InType, stair, this, coe_div]; split_ifs <;> simp [*]

theorem pow_le_lev {Q : ℕ} (p : 0 < Q) {v} : B ^ Q ≤ lev v ↔ B ≤ lev (v / Q) := by
  rw [← pow_le_pow_iff_left₀ zero_le zero_le p.ne' (a := B), lev_pow, mul_div_cancel₀ _ (by positivity)]

theorem ev_sub_pow (h : ψ.IsInt) (l : ‖x‖₊ < 1) (b) (Q : ℕ) : ev (ψ b - X b ^ Q) x = ψ.ev x b - x b ^ Q := by
  rw [ev_sub (h.analytic b) (pow_mem (X_mem_analytic b) _) l, ev_pow (X_mem_analytic b) l, ev_X, Germ.ev]

variable (ι) in
structure Frobenius extends Formal ι where
  exp : ℕ
  exp_pos : 0 < exp
  φ : Germ ι ι Cl
  isInt : φ.IsInt
  near (b : ι) : GaussLe 1 (lev 1) (φ b - X b ^ ℓ ^ (n * exp))
  π : Pr → Cl
  nnnorm_π (p : Pr) : ‖π p‖₊ = lev (dim (kind p) * exp)
  pull_formalLog (b : ι) : φ.pull (toFormal.lg b) = π (pr b) • toFormal.lg b

namespace Frobenius

variable (S : Frobenius ι) {k k' : ℕ}

def q : ℕ := ℓ ^ (n * S.exp)

theorem one_lt_q : 1 < S.q := Nat.one_lt_pow (Nat.mul_pos m.succ_pos S.exp_pos).ne' (Fact.out : Nat.Prime ℓ).one_lt

theorem q_pos (k : ℕ) : 0 < S.q ^ k := pow_pos S.one_lt_q.bot_lt k

theorem π_le (p) (k : ℕ) : ‖S.π p ^ k‖₊ ≤ lev k := by
  rw [nnnorm_pow, S.nnnorm_π, lev_pow, lev_le]; exact_mod_cast Nat.le_mul_of_pos_right k (Nat.mul_pos (isStair _).pos S.exp_pos)

theorem eventually_π_le (C : ℝ≥0) (p : 0 < B) : ∀ᶠ k : ℕ in atTop, ∀ p, ‖S.π p ^ k‖₊ * C ≤ B :=
  (((tendsto_lev.comp tendsto_natCast_atTop_atTop).mul_const C).eventually_le_const (u := B) (by simpa)).mono fun k h p =>
    (mul_le_mul_left (S.π_le p k) _).trans h

def val (k : ℕ) (x : ι → Cl) (p : S.Pr) (j c : Fin n) : Cl := S.π p ^ k * ev (S.L p j c) x

theorem expansion (l : ‖x‖₊ < 1) (k : ℕ) (p c) : ∃ μ w, Expansion n (dim (S.kind p)) (stair (S.kind p) · + k) μ w ∧
    (∀ j, ‖μ j‖₊ = lev (stair (S.kind p) j) * ‖S.val k x p (idx j) c‖₊) ∧
    ∀ b j, S.pr b = p → S.emb b = idx j → S.col b = c → w (stair (S.kind p) j) j = x b ^ S.q ^ k := by
  obtain ⟨w, E, e⟩ := S.toFormal.expansion l p c
  have N : ‖S.π p ^ k‖₊ = lev (dim (S.kind p) * (S.exp * k) : ℤ) := by rw [nnnorm_pow, S.nnnorm_π, lev_pow]; push_cast; ring_nf
  refine ⟨_, _, (E.scale (dim (S.kind p) * (S.exp * k))).mono fun _ => by linarith [lev_le.1 (N ▸ S.π_le p k)], fun j => ?_, fun b j u v z => ?_⟩
  · rw [nnnorm_mul, nnnorm_seq, val, nnnorm_mul, N, nnnorm_ell_zpow, mul_left_comm]
  obtain ⟨j, t, rfl⟩ := exists_index (n := n) m.succ_pos j
  rw [idx_add_mul, idx_coe] at v
  rw [q, ← pow_mul, ← e b u z, ← (E.roots _).add, ← E.periods _ _ (S.exp * k - t), (isStair _).add_mul, v]; congr 1 <;> push_cast <;> ring

theorem torsion (l : ‖x‖₊ < 1) (h : 3 ≤ k) (p c) (z : ∀ j : Fin n, InType (S.kind p) j → ‖S.val k x p j c‖₊ ≤ lev 3) :
    (∀ b, S.pr b = p → S.col b = c → ‖x b‖₊ ^ S.q ^ k ≤ lev (excess (S.kind p) (S.emb b))) ∧ (∀ j, ‖S.val k x p (idx j) c‖₊ ≤ lev (excess (S.kind p) j)) ∨
    (∀ b, S.pr b = p → S.col b = c → lev 1 ≤ ‖x b‖₊ ^ S.q ^ k) ∧ ∀ j, ¬InType (S.kind p) j → lev (excess (S.kind p) j - 1) ≤ ‖S.val k x p (idx j) c‖₊ := by
  obtain ⟨μ, w, E, N, e⟩ := S.expansion l k p c
  refine (E.torsion (isStair _) (fun _ => by gcongr; exact_mod_cast h) fun j t => ?_).imp (fun h => ⟨fun b u v => ?_, fun j => ?_⟩)
    fun h => ⟨fun b u v => ?_, fun j t => ?_⟩
  · rw [N, lev_mul_lt]; exact (z _ (inType_idx.2 t)).trans_lt (lev_lt.2 (by linarith))
  · rw [← nnnorm_pow, ← e b _ u (idx_coe _).symm v]; exact (h _).1
  · exact lev_mul_le.1 (N j ▸ (h j).2)
  · rw [← nnnorm_pow, ← e b _ u (idx_coe _).symm v]; exact (h _).1 (u ▸ S.inType b)
  · rw [excess, sub_right_comm, ← not_lt, ← lev_mul_lt, ← N, not_lt]; exact (h j).2 (not_not.1 t)

theorem proper (B) : ∀ᶠ k in atTop, ∀ x : ι → Cl, ‖x‖₊ < 1 → ∀ b i, S.pr b = S.lam i → (∀ j c, ‖ev (S.L (S.lam i) j c) x‖₊ ≤ B) → ‖x b‖₊ ^ S.q ^ k ≤ lev 1 := by
  filter_upwards [eventually_ge_atTop 3, S.eventually_π_le B (lev_pos (v := 3))] with k h s x l b i e z
  replace z (j c) : ‖S.val k x (S.lam i) j c‖₊ ≤ lev 3 := by grw [val, nnnorm_mul, z, s]
  obtain ⟨a, -⟩ | ⟨-, a⟩ := S.torsion l h (S.lam i) (S.col b) fun _ _ => z ..
  · exact (a b e rfl).trans (lev_le.2 (le_sub_iff_add_le'.2 ((isStair _).lt_mean (e ▸ S.inType b)).le))
  obtain ⟨j, t⟩ : ∃ j : Fin n, ¬InType (some i) j := by by_cases e : i = 1 <;> simp [inType_some, e, exists_ne]
  have := lev_le.1 ((a j (by rwa [S.kind_lam])).trans (z ..))
  unfold excess at this; linarith [(isStair (S.kind (S.lam i))).mean_le j]

theorem iterate_near (l : ‖x‖₊ < 1) (k b) : ‖(S.φ.iterate k).ev x b - x b ^ S.q ^ k‖₊ < lev 1 := by
  induction k with
  | zero => simp [S.isInt.ev_iterate l]
  | succ k h =>
    have o := (S.isInt.iterate k).ev_lt l
    rw [S.isInt.ev_iterate l, Function.iterate_succ_apply', ← S.isInt.ev_iterate l, pow_succ, pow_mul]
    generalize (S.φ.iterate k).ev x = y at h o
    rw [← sub_add_sub_cancel _ (y b ^ S.q), ← ev_sub_pow S.isInt o, ← geom_sum₂_mul (y b)]
    refine add_lt ((GaussLe.ev_le (fun d => ?_) le_rfl).trans_lt (mul_lt_of_lt_one_right lev_pos o)) ?_
    · obtain rfl | n := eq_or_ne d 0
      · simp [Nat.ne_zero_of_lt S.one_lt_q]
      exact mul_le_mul' (by simpa [q] using S.near b d) (pow_le_of_le_one zero_le o.le (mt (Finsupp.degree_eq_zero_iff d).1 n))
    · rw [nnnorm_mul]; refine mul_lt_of_le_one_of_lt (nnnorm_sum_le_of_forall_le fun i _ => ?_) h
      simp only [nnnorm_mul, nnnorm_pow]; exact mul_le_one' (pow_le_one' (pi_nnnorm_le_iff.1 o.le b) _) (pow_le_one' (pow_le_one' (pi_nnnorm_le_iff.1 l.le b) _) _)

def Rest (k : ℕ) (x : ι → Cl) : Prop := ∀ b, S.block b = none → ‖x b‖₊ ^ S.q ^ k ≤ lev cyclo

theorem rest_val (l : ‖x‖₊ < 1) (h : 3 ≤ k) {t : ℝ} (z : ∀ b, S.block b = none → ‖x b‖₊ ^ S.q ^ k ≤ lev (t * cyclo)) {b} (e : S.block b = none) :
    (t = 1 → ‖S.val k x (S.pr b) (S.emb b) (S.col b)‖₊ ≤ lev cyclo) ∧
    (t < 1 → 1 < ℓ * t → ‖x b‖₊ ^ S.q ^ k = lev (t * cyclo) → ‖S.val k x (S.pr b) (S.emb b) (S.col b)‖₊ = lev (t * cyclo)) := by
  obtain ⟨μ, w, E, N, W⟩ := S.expansion l k (S.pr b) (S.col b)
  have s := isStair none
  simp only [Formal.block] at e; simp only [e, stair] at E N W
  specialize N (S.emb b); rw [idx_coe] at N
  have M (j : ℤ) : ℓ ^ j * (t * s.model j) = t * cyclo := by rw [mul_left_comm, ← excess_none j]; exact congrArg _ (s.model_apply j)
  have I (j) : s.inv j = j := (s.apply_inv j).1
  have le (j) : ‖w j 0‖₊ ≤ lev (t * s.model j) := by
    obtain ⟨c, u, v, y⟩ := S.exists_eq (p := S.pr b) (j := idx j) (S.col b) (by simp [e, InType, stair])
    rw [← (E.roots _).le_iff j, M, W c j u v y, nnnorm_pow]; exact z c (by rw [Formal.block, u, e])
  have two : cyclo < k := by rw [← excess_none 0, excess]; rify at h; linarith [s.mean_le 0]
  refine ⟨fun o => ?_, fun x y q => ?_⟩
  · subst o
    rw [← mul_le_mul_iff_right₀ lev_pos, ← N, ← lev_add]
    refine E.le (by linarith) fun j => ((E.term_le _).2 (le j)).trans (lev_le.2 ?_)
    have := s.rising.mean_le_term (S.emb b) j
    rw [one_mul, Stair.model, I, ← excess_none (S.emb b), excess]; simp only [stair] at this ⊢; linarith
  have D (j i : ℤ) : ℓ ^ j * (t * s.model i - t * s.model (i + 1)) = ℓ ^ (j - i) * t := by rw [← I i, ← s.model_sub, I]; ring
  have p : 0 < t := by nlinarith [two_le]
  have down {i : ℤ} (a : S.emb b ≤ i) := (D _ i).trans_lt ((mul_le_of_le_one_left p.le (zpow_le_one_of_nonpos₀ one_lt.le (sub_nonpos.2 a))).trans_lt x)
  rw [← mul_right_inj' lev_ne_zero, ← N, ← lev_add, ← M (S.emb b)]
  refine E.dominant le ?_ (by rw [M]; nlinarith [one_lt_cyclo]) (fun i a => ?_) (fun i a => down a.le) (.inl (down le_rfl))
  · rwa [← (E.roots _).eq_iff (S.emb b), M, W b _ rfl (idx_coe _).symm rfl, nnnorm_pow]
  · rw [D]; exact y.trans_le (by gcongr; simpa using zpow_le_zpow_right₀ one_lt.le (show 1 ≤ S.emb b - i by omega))

theorem Rest.val_le {S : Frobenius ι} (R : S.Rest k x) (l : ‖x‖₊ < 1) (h : 3 ≤ k) {b} (e : S.block b = none) :
    ‖S.val k x (S.pr b) (S.emb b) (S.col b)‖₊ ≤ lev cyclo := (S.rest_val l h (t := 1) (by rwa [one_mul]) e).1 rfl

theorem rest_ev (i : ψ.IsInt) (h : 3 ≤ k) (z : ∀ x, ‖x‖₊ < 1 → S.Rest k' x → ∀ b, S.block b = none → ‖S.val k (ψ.ev x) (S.pr b) (S.emb b) (S.col b)‖₊ ≤ lev cyclo)
    (l : ‖x‖₊ < 1) (R : S.Rest k' x) : S.Rest k (ψ.ev x) := fun a e => not_lt.1 fun big => by
  obtain ⟨v, hv⟩ := exists_lev big.ne_bot
  have Q := S.q_pos k
  have o := one_pos.trans one_lt_cyclo
  have Q' : (0 : ℝ) < (S.q ^ k : ℕ) := mod_cast Q
  obtain ⟨c, t, ⟨t₁, t₂⟩, N⟩ := exists_between (div_lt_div_of_pos_right (max_lt (lev_lt.1 (hv ▸ big)) (div_lt_self o one_lt)) Q')
  rw [div_lt_iff₀' Q', max_lt_iff, div_lt_iff₀' pos] at t₁; rw [lt_div_iff₀' Q'] at t₂
  have P : ‖c‖₊ ^ S.q ^ k = lev ((S.q ^ k : ℕ) * t / cyclo * cyclo) := by rw [N, lev_pow, div_mul_cancel₀ _ o.ne']
  obtain ⟨y, s, le, b, eq⟩ := exists_ev_eq (f := fun b : {b // S.block b = none} => ψ b) (c := c) (fun _ => i.analytic _)
    (fun b => congrFun (by simpa using i.ev_le (x := 0) : ψ.ev 0 = 0) b) l (nnnorm_ne_zero_iff.1 (by simp [N])) (a := ⟨a, e⟩)
    (lt_of_pow_lt_pow_left' (S.q ^ k) (lt_of_lt_of_eq (by rw [N, lev_pow, lev_lt]; exact t₁.1) hv.symm))
  have y₁ : ‖y‖₊ < 1 := lt_of_le_of_lt (Finset.sup_mono_fun fun i _ => s i) l
  have := z y y₁ (fun b e => (pow_le_pow_left' (s b) _).trans (R b e)) b b.2
  rw [(S.rest_val (i.ev_lt y₁) h (fun b e => (pow_le_pow_left' (le ⟨b, e⟩) _).trans P.le) b.2).2 ((div_lt_one o).2 t₂)
    (by rw [← mul_div_assoc, one_lt_div o]; exact t₁.2) (eq ▸ P), lev_le, div_mul_cancel₀ _ o.ne'] at this
  exact this.not_gt t₂

theorem eventually_rest_iff (p : r < 1) : ∀ᶠ k in atTop, ∀ j (x y : ι → Cl), (∀ b, ‖y b - x b ^ S.q ^ j‖₊ ≤ r) → (S.Rest k y ↔ S.Rest (k + j) x) := by
  obtain ⟨B, a, b⟩ := _root_.exists_between p
  obtain ⟨v, rfl⟩ := exists_lev a.ne_bot
  filter_upwards [((tendsto_const_div_atTop_nhds_zero_nat cyclo).comp (tendsto_pow_atTop_atTop_of_one_lt S.one_lt_q)).eventually_le_const (lev_lt_one.1 b)]
    with k h j x y e
  refine forall₂_congr fun b _ => ?_
  rw [pow_add, pow_mul', pow_le_lev (S.q_pos k), pow_le_lev (S.q_pos k), ← nnnorm_pow]
  exact le_congr ((e b).trans (a.le.trans (lev_le.2 h)))

end Frobenius

end SteinbergForms.Deform.Shell

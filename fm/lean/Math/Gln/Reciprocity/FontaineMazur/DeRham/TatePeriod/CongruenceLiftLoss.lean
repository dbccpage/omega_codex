import Gln.Reciprocity.FontaineMazur.DeRham.TatePeriod.BarycentreOfLifts

noncomputable section

open Finset Real FontaineMazurTheory.Registers FontaineMazurTheory.Registers.Point FontaineMazurTheory.Fibres
open FontaineMazurTheory.Traces (weight)
open scoped NNReal

namespace FontaineMazurTheory.DeRham.Tate

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] (P : PrimeDepths Λ) (ℓ : ℕ)
  (loss : ∀ k : ℕ, ((ZMod k)ˣ → RealFiltration G.Sub) → ℝ) (ι : Type) [Fintype ι]

def start (C n : ℝ) : ℝ := C * ((4 * C + 4) * n)

structure Setup (w : ℕ) (C n : ℝ) (K T J : ℕ) (A : Finset ℕ) (s : ℝ≥0) : Prop where
  le_const : 21 ≤ C
  large : 100 ≤ n
  card_le : 4 * √(12 * Fintype.card ι) ≤ exp n
  combs : ∀ l ≥ n, HasCombs P ℓ loss C l
  spread : Spread (exp (-((4 * C + 4) * n))) (start C n)
  bounds : Bounds (K * T) J
  teeth_le : J ≤ exp (2 * n)
  subset : A ⊆ range J
  nonempty : A.Nonempty
  length_eq : (s : ℝ) = #A / J
  short : Fintype.card ι * log K ≤ exp n
  long : w * ((C + 1) * (start C n + 3 * n) + 1) + 4 * ((4 * C + 4) * n) ≤ log K

namespace Setup

variable {P ℓ loss ι} {w K T J k p q : ℕ} {C n x δ : ℝ} {A : Finset ℕ} {s : ℝ≥0} (h : Setup P ℓ loss ι w C n K T J A s)

include h

theorem facts : 100 ≤ n ∧ 21 * n ≤ C * n ∧ 88 * (C * n) ≤ start C n := by
  have a := h.le_const
  have b := h.large
  exact ⟨b, by gcongr, by rw [start, mul_left_comm C]; gcongr; linarith⟩

theorem mul_exp_le {a b : ℝ} (le : a + n ≤ b) : 100 * exp a ≤ exp b := by
  grw [← le, exp_add, mul_comm]
  gcongr
  linarith [add_one_le_exp n, h.large]

theorem teeth_pos : (0 : ℝ) < J := two_pos.trans_le h.bounds.two_le

theorem card_teeth_le : (#A : ℝ) ≤ J := by exact_mod_cast (card_le_card h.subset).trans (card_range J).le

theorem length_le : (s : ℝ) ≤ 1 := h.length_eq ▸ div_le_one_of_le₀ h.card_teeth_le J.cast_nonneg

theorem le_length : exp (-(2 * n)) ≤ s := by
  rw [h.length_eq, exp_neg, ← one_div]
  exact div_le_div₀ (#A).cast_nonneg (mod_cast h.nonempty.card_pos) h.teeth_pos h.teeth_le

theorem length_pos : 0 < (s : ℝ) := (exp_pos _).trans_le h.le_length

theorem le_length_sq : exp (-(4 * n)) ≤ (s : ℝ) ^ 2 := by
  grw [← h.le_length, ← exp_nat_mul, exp_le_exp]; push_cast; linarith

theorem abs_weight_sub_le (hx : start C n ≤ x) : |weight (teeth J A x) - s| ≤ exp (-((4 * C + 2) * n)) := by
  grw [h.length_eq, abs_weight_teeth_sub_le (h.spread.mono le_rfl hx) h.subset, h.card_teeth_le, h.teeth_le, ← exp_add,
    exp_le_exp]
  linarith

theorem inv_mul_weight_le (hx : start C n ≤ x) {a : ℝ} (ha : 0 ≤ a) : (s⁻¹ : ℝ≥0) * (weight (teeth J A x) * a) ≤ 2 * a := by
  have := ((abs_le.1 (h.abs_weight_sub_le hx)).2.trans (exp_le_exp.2 (by linarith [h.facts]))).trans h.le_length
  rw [NNReal.coe_inv, inv_mul_le_iff₀ h.length_pos]
  nlinarith

theorem bounds_mul (b : Bounds k (exp (2 * n))) : Bounds (k * (K * T)) (exp (4 * n)) := by
  have le := h.mul_exp_le (a := 2 * n) (b := 4 * n) (by linarith [h.large])
  have b' := h.bounds.mono h.teeth_le
  have two := b.two_le
  refine ⟨mul_pos b.pos b'.pos, by linarith, ?_, fun p hp d => ?_⟩
  · rw [Nat.cast_mul, log_mul (mod_cast b.pos.ne') (mod_cast b'.pos.ne')]
    linarith [b.log_le, b'.log_le]
  · exact ((hp.dvd_mul.1 d).elim (b.prime_le p hp) (b'.prime_le p hp)).trans (by linarith)

variable [NeZero K] [NeZero T] (β : ℝ)

local notation "η" => comb P w (top ι G K T) J A β

theorem norm_top_le : ‖top ι G K T‖ ≤ exp n :=
  le_of_sq_le_sq (((norm_top_sq_le K T).trans h.short).trans (le_self_pow₀ (one_le_exp (by linarith [h.large])) two_ne_zero))
    (exp_pos _).le

theorem defect_le (hx : start C n ≤ x) (hp : p.Prime) (cop : p.Coprime (K * T)) (hδ : 0 ≤ δ)
    (depth : δ * (C * (J + (4 * C + 4) * n)) ≤ exp (β + x)) :
    defect (δ • P p) (η (x + log p)).filt (times (p ^ w) (η x)).filt +
      defect (δ • P p) (times (p ^ w) (η x)).filt (η (x + log p)).filt ≤ size (δ • P p) * exp (-(C * (4 * n))) := by
  have f := h.facts
  have le : J ≤ exp ((4 * C + 4) * n) := h.teeth_le.trans (exp_le_exp.2 (by linarith))
  have pos := smul_nonneg hδ (P.nonneg p)
  have norm (x : ℝ) : ‖η x‖ ≤ exp (2 * n) := (norm_comb_le_four ..).trans (by
    linarith [h.norm_top_le, h.mul_exp_le (two_mul n).ge, exp_pos n])
  have close := (h.combs _ (by linarith) ⟨h.bounds.mono le, killed_pi _, isMark_top K T,
    h.norm_top_le.trans (exp_le_exp.2 (by linarith)), le, h.subset⟩ w β).close h.bounds le hx hp cop hδ depth
  refine (close.defect_le pos (exp_le_exp.2 (by linarith)) (one_le_exp (by linarith)) (norm _)
    ((norm_relabel ..).trans_le (norm _))).trans (mul_le_mul_of_nonneg_left ?_ (size_nonneg pos))
  rw [mul_assoc, ← exp_add]
  exact (mul_le_mul_of_nonneg_right (by norm_num) (exp_pos _).le).trans (h.mul_exp_le (by linarith))

variable {V : Type} [AddCommGroup V] [Finite V] (ξ : ι → V) (killed : ∀ v : V, k • v = 0) (b : Bounds k (exp (2 * n)))
  (card : log (Nat.card V) ≤ exp (2 * n))

include killed b card

theorem dist_times_le (hx : start C n ≤ x) (cop : q.Coprime (k * (K * T))) (le : log q + x ≤ (C + 1) * (start C n + 3 * n)) :
    dist (times (q ^ w) (comb P w (lift (seed ξ) (top ι G K T)) J A β x)) (liftBy s (seed ξ) (times (q ^ w) (η x))) ≤
      exp (-(C * (4 * n))) := by
  have f := h.facts
  refine (dist_times_comb_lift_le P s β ξ killed cop
    (fun p hp => (h.bounds_mul b).coprime (prime_teeth p hp) (by linarith [(of_mem_teeth hp).2.1]))
    (by grw [le]; linarith [h.long]) (h.abs_weight_sub_le hx)).trans ?_
  have : √(log (Nat.card V)) ≤ exp n := sqrt_le_iff.2 ⟨(exp_pos _).le, by rwa [← exp_nat_mul]⟩
  grw [h.card_le, this, ← two_mul, mul_assoc, ← exp_add]
  exact (mul_le_mul_of_nonneg_right (by norm_num) (exp_pos _).le).trans (h.mul_exp_le (by linarith))

theorem dist_le (hx : start C n ≤ x) (le : x ≤ (C + 1) * (start C n + 3 * n)) :
    dist (comb P w (lift (seed ξ) (top ι G K T)) J A β x) (liftBy s (seed ξ) (η x)) ≤ exp (-(C * (4 * n))) := by
  simpa only [one_pow, times_one] using h.dist_times_le β ξ killed b card hx (Nat.coprime_one_left _) (by simpa)

theorem times_lift (hx : start C n ≤ x) (le : x ≤ start C n + 3 * n) (cop : q.Coprime (k * (K * T))) (small : log q ≤ n) :
    dist (times (q ^ w) (lift (seed ξ) (s⁻¹ • η x))) (lift (seed ξ) (times (q ^ w) (s⁻¹ • η x))) ≤ 1 := by
  have f := h.facts
  have pos : 0 ≤ C * start C n := mul_nonneg (by linarith [h.le_const]) (by linarith)
  have h₁ := h.dist_times_le β ξ killed b card hx cop (by linarith)
  have h₂ := h.dist_le β ξ killed b card hx (by linarith)
  rw [← dist_relabel (scale _ (q ^ w))] at h₂
  simp only [times, relabel_smul, lift_inv_smul _ _ (NNReal.coe_pos.1 h.length_pos), EuclideanCone.dist_smul_smul]
  rw [NNReal.coe_inv, inv_mul_le_iff₀ h.length_pos]
  refine ((dist_triangle_left ..).trans (add_le_add h₂ h₁)).trans ?_
  linarith [(h.mul_exp_le (a := -(C * (4 * n))) (by linarith)).trans h.le_length, h.length_pos]

theorem loss_le (dvd : ℓ ∣ k) (hx : start C n ≤ x) (le : x ≤ start C n + 3 * n) (low : exp (β + x - 4 * n) ≤ δ)
    (depth : δ * (C * (J + (4 * C + 4) * n)) ≤ exp (β + x)) :
    loss (k * (K * T)) ((s * δ).toNNReal • fun κ => (times (κ.1.val ^ w) (lift (seed ξ) (s⁻¹ • η x))).filt) ≤ (s * δ) ^ 2 := by
  have f := h.facts
  have C₁ := h.le_const
  have δ₀ := ((exp_pos _).trans_le low).le
  have s₀ := NNReal.coe_pos.1 h.length_pos
  have Cx : 0 ≤ C * x := mul_nonneg (by linarith) (by linarith)
  have far := mul_le_mul_of_nonneg_left le (show 0 ≤ C + 1 by linarith)
  have fits : Fits (k * (K * T)) (4 * n) (lift (seed ξ) (top ι G K T)) J A := by
    refine ⟨h.bounds_mul b, killed_prod killed, isMark_lift_top .., le_of_sq_le_sq ?_ (exp_pos _).le,
      h.teeth_le.trans (exp_le_exp.2 (by linarith)), h.subset⟩
    grw [norm_lift_top_sq_le, card, h.short, ← exp_nat_mul]
    push_cast
    linarith [h.mul_exp_le (a := 2 * n) (b := 2 * (4 * n)) (by linarith), h.mul_exp_le (two_mul n).ge, exp_pos n]
  have main := (h.combs _ (by linarith) fits w β).loss_le (dvd.mul_right _) (by linarith) low
    ((le_mul_of_one_le_right δ₀ (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith [h.teeth_pos]))).trans depth)
    (fun p hp cop small => ⟨(liftBy s (seed ξ) (η (x + log p))).filt, (liftBy s (seed ξ) (times (p ^ w) (η x))).filt,
      h.dist_le β ξ killed b card (by linarith [log_natCast_nonneg p]) (by linarith),
      h.dist_times_le β ξ killed b card hx cop (by linarith), by
        simp only [defect_liftBy _ _ _ _ (smul_nonneg δ₀ (P.nonneg p))]
        exact h.defect_le β hx hp cop.coprime_mul_left_right δ₀ depth⟩)
    ((dist_comm ..).trans_le (h.dist_le β ξ killed b card hx (by linarith)))
  refine le_trans (le_of_eq (congrArg _ (funext fun κ => ?_))) (main.trans (by grw [h.le_length_sq]; linarith))
  simp only [Pi.smul_apply, times, lift_inv_smul _ _ s₀, relabel_smul, filt_smul, smul_smul]
  rw [Real.toNNReal_mul s.coe_nonneg, Real.toNNReal_coe, mul_comm s, mul_inv_cancel_right₀ s₀.ne']

end Setup

end FontaineMazurTheory.DeRham.Tate

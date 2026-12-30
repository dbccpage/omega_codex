import Gln.GaussianModel.TensorProducts.CutsAndConvexity.ConvexDivisors
import Gln.GaussianModel.TensorProducts.CutsAndConvexity.RoughFunctions
import Gln.GaussianModel.TensorProducts.LocalCalculus.Rules

noncomputable section
namespace GaussianTensorProducts.Ages
open Grand.Limit Real Theory Finset

variable {I P ι κ : Type} {r : I → ℕ} [Fintype I] [Setting I r P] {R Q B δ : ι → ℝ} {𝒯 : Theory R P} {U V w a u : ι → P → ℝ} {A : ι → Type}
  {s : ∀ i, Finset (A i)}

def Detects (𝒯 : Theory R P) (δ : ι → ℝ) (w a : ι → P → ℝ) : Prop := ∀ (κ : Type) (e : κ → ι) (S : κ → Set ℝ), ∃ D, (𝒯.comp e).Good D ∧
  ∀ k, ∀ p ∈ 𝒯.good (e k), 0 ≤ D k p ∧ D k p ≤ a (e k) p ∧ (w (e k) p ∈ S k → D k p = a (e k) p) ∧ (D k p ≠ 0 → ∃ t ∈ S k, |w (e k) p - t| ≤ δ (e k))

structure Swaps (𝒯 : Theory R P) (U w u a : ι → P → ℝ) : Prop where
  label : 𝒯.Label U fun i p => w i p
  null : 𝒯.Null fun i => cut (U i) * (dv (u i) - lab (fun p => w i p) * dv (a i))

theorem cut_eq_zero {U : P → ℝ} {p} (h : ¬0 < U p) (s) : cut U p s = 0 := ite_eq_right fun l => h (s.coe_nonneg.trans_lt l)

namespace Swaps

theorem const (h : 𝒯.Slim U) (b : Bounded R B) : Swaps 𝒯 U (fun i _ => B i) (fun i p => B i * a i p) a :=
  ⟨.const h b.ofReal, Null.zero.congr fun i => by rw [divisor_const_mul, label_const₂, Algebra.smul_def, sub_self, mul_zero]⟩

theorem add {w' u'} (h : Swaps 𝒯 U w u a) (k : Swaps 𝒯 U w' u' a) : Swaps 𝒯 U (fun i p => w i p + w' i p) (fun i p => u i p + u' i p) a :=
  ⟨by simpa using h.1.add k.1, (h.2.add k.2).congr fun i => by simp only [divisor_add₂, Complex.ofReal_add, label_add₂]; ring⟩

theorem const_mul (h : Swaps 𝒯 U w u a) (b : Bounded R B) : Swaps 𝒯 U (fun i p => B i * w i p) (fun i p => B i * u i p) a :=
  ⟨by simpa using (Label.const h.1.slim b.ofReal).mul h.1, (h.2.smul b.ofReal).congr fun i => by
    simp only [divisor_const_mul, Complex.ofReal_mul, label_const_mul, Algebra.smul_def]; ring⟩

theorem sum {w u : ∀ i, A i → P → ℝ} (slim : 𝒯.Slim U) (b : Bounded R fun i => (#(s i) : ℝ))
    (h : Swaps (𝒯.terms s) (fun k => U k.1) (fun k => w k.1 k.2) (fun k => u k.1 k.2) fun k => a k.1) :
    Swaps 𝒯 U (fun i p => ∑ j ∈ s i, w i j p) (fun i p => ∑ j ∈ s i, u i j p) a :=
  ⟨by simpa using Label.sum_finset (w := fun i j p => w i j p) slim b h.1,
    (Null.sum_finset (X := fun i j => cut (U i) * (dv (u i j) - lab (fun p => w i j p) * dv (a i))) b h.2).congr fun i => by
      simp only [divisor_sum, Complex.ofReal_sum, label_sum, ← mul_sum, sum_sub_distrib, sum_mul]⟩

theorem near {w' u' : ι → P → ℝ} (h : Swaps 𝒯 U w u a) (g : 𝒯.Good a) (d : Negligible R δ) (l : ∀ i, ∀ p ∈ 𝒯.good i, 0 < U i p → |w i p - w' i p| ≤ δ i)
    (k : 𝒯.Null fun i => cut (U i) * dv fun p => u' i p - u i p) : Swaps 𝒯 U w' u' a := by
  have := h.1.slim
  have faint : 𝒯.Null fun i => cut (U i) * lab fun p => w i p - w' i p := by
    refine ((Null.faint (w := fun i p => if 0 < U i p then w i p - w' i p else 0) ⟨_, d.abs, fun i p m => ?_⟩).mul_left (.cut this)).congr_good (by tame) fun i p _ t => ?_
    · dsimp only; split_ifs with z; exacts [mod_cast (l i p m z).trans (le_abs_self _), by simp]
    by_cases z : 0 < U i p <;> simp only [Pi.mul_apply, label_apply₂]
    exacts [by rw [ite_eq_left z], by simp [cut_eq_zero z]]
  exact ⟨h.1.near d fun i p m z => mod_cast l i p m z, ((h.2.add k).add (faint.mul (.dv g))).congr fun i => by simp only [divisor_sub₂, label_sub₂]; ring⟩

theorem indicator (h : 𝒯.Slim U) (g : 𝒯.Good a) (g' : 𝒯.Good u) (b : Bounded R Q) (Q0 : ∀ i, 0 ≤ Q i) (z : ∀ i, ∀ p ∈ 𝒯.good i, 0 ≤ u i p ∧ u i p ≤ a i p)
    (l : ∀ i, ∀ p ∈ 𝒯.good i, 0 < U i p → u i p ≠ 0 → u i p = a i p ∧ U i p ≤ Q i * a i p) : Swaps 𝒯 U (fun i p => if u i p = 0 then 0 else 1) u a := by
  have slim := h.min_good (g'.const_mul b) fun i p m => mul_nonneg (Q0 i) (z i p m).1
  have label : 𝒯.Label U fun i p => (if u i p = 0 then 0 else 1 : ℝ) := .indicator h slim.good (fun i p m pos => by
    split_ifs with e; exacts [by simp [e, pos.le], by simp [l i p m pos e]]) slim.nonneg
  have one : 𝒯.Lives (fun i => {p | u i p = 0}) fun i => cut (U i) - cut (U i) * lab fun p => (if u i p = 0 then 0 else 1 : ℝ) :=
    .of_tame ((Tame.cut h).sub label.tame) fun i p _ (e : ¬_ = _) t => by simp [e]
  have two : 𝒯.Lives (fun i => {p | u i p = a i p}) fun i => cut (U i) * lab fun p => (if u i p = 0 then 0 else 1 : ℝ) :=
    .of_tame label.tame fun i p m e t => by
      by_cases z : u i p = 0; exacts [by simp [z], by simp [cut_eq_zero fun pos => e (l i p m pos z).1]]
  exact ⟨label, (((one.mul (.dv g' fun i p m => (z i p m).1)).null fun _ _ _ k => k.2 k.1).sub
    ((two.mul (.dv (g.sub g') fun i p m => sub_nonneg.2 (z i p m).2)).null fun _ _ _ k => k.2 (sub_eq_zero.2 (Eq.symm k.1)))).congr fun i => by rw [divisor_sub₂]; ring⟩

end Swaps

theorem sum_digits (m K : ℕ) : ∑ k ∈ range K, (2 : ℝ) ^ k * (m / 2 ^ k % 2 : ℕ) = (m % 2 ^ K : ℕ) := by
  induction K with
  | zero => simp [Nat.mod_one]
  | succ K ih => rw [sum_range_succ, ih, Nat.mod_pow_succ]; simp

section
variable (h : Detects 𝒯 δ w a) (slim : 𝒯.Slim U) (g : 𝒯.Good a) (hQ : Bounded R Q) (Q0 : ∀ i, 0 ≤ Q i) (d : Negligible R δ) (big : ∀ i, exp (-big (R i)) ≤ δ i)
  (hB : Bounded R B) (l : ∀ i, ∀ p ∈ 𝒯.good i, U i p ≤ Q i * a i p ∧ (a i p ≠ 0 → w i p ∈ Set.Icc 0 (B i)))
include h slim g hQ Q0 d big hB l

theorem Detects.colour {o : ℝ} (o0 : 0 ≤ o) (o8 : o ≤ 8) : ∃ V, (𝒯.Label V fun i p => w i p) ∧ ((𝒯.Good fun i p => w i p * a i p) → Swaps 𝒯 V w (fun i p => w i p * a i p) a) ∧
    ∀ i, ∀ p ∈ 𝒯.good i, ∀ m : ℕ, |w i p - (16 * m + o) * δ i| ≤ 4 * δ i → V i p = U i p := by
  have pos (i) := (exp_pos _).trans_le (big i)
  let K (i) := 2 * ⌈B i + Grand.Limit.big (R i)⌉₊
  have card : Bounded R fun i => (#(range (K i)) : ℝ) := by simp only [card_range, K, Nat.cast_mul]; bounded
  obtain ⟨C, gC, hC⟩ := h ι id fun i => {t | ∃ m : ℕ, |t - (16 * m + o) * δ i| ≤ 4 * δ i}
  obtain ⟨D, gD, hD⟩ := h (ι × ℕ) Prod.fst fun k => {t | ∃ m : ℕ, |t - (16 * m + o) * δ k.1| ≤ 5 * δ k.1 ∧ m / 2 ^ k.2 % 2 = 1}
  simp only [id, Prod.forall] at hC hD
  have a0 {i p} (m : p ∈ 𝒯.good i) := (hC i p m).1.trans (hC i p m).2.1
  have bit {i p k} {m : ℕ} (mem : p ∈ 𝒯.good i) (near : |w i p - (16 * m + o) * δ i| ≤ 6 * δ i) (z : D (i, k) p ≠ 0) : m / 2 ^ k % 2 = 1 := by
    obtain ⟨t, ⟨m', x, e⟩, y⟩ := (hD i k p mem).2.2.2 z
    rw [abs_le] at near x y
    have : (m : ℝ) < m' + 1 ∧ (m' : ℝ) < m + 1 := by constructor <;> refine lt_of_mul_lt_mul_right ?_ (pos i).le <;> linarith [pos i]
    rwa [show m = m' by norm_cast at this; omega]
  let V (i p) := min (U i p) (Q i * C i p)
  have sV : 𝒯.Slim V := slim.min_good (Good.const_mul (𝒯 := 𝒯) gC hQ) fun i p m => mul_nonneg (Q0 i) (hC i p m).1
  have on {i p} (mem : p ∈ 𝒯.good i) (z : 0 < V i p) : a i p ≠ 0 ∧ ∃ m : ℕ, |w i p - (16 * m + o) * δ i| ≤ 5 * δ i ∧ ∀ k, D (i, k) p = (m / 2 ^ k % 2 : ℕ) * a i p := by
    have z := pos_of_mul_pos_right (lt_min_iff.1 z).2 (Q0 i)
    obtain ⟨t, ⟨m, x⟩, y⟩ := (hC i p mem).2.2.2 z.ne'
    have near : |w i p - (16 * m + o) * δ i| ≤ 5 * δ i := (abs_sub_le _ t _).trans (by linarith)
    refine ⟨(z.trans_le (hC i p mem).2.1).ne', m, near, fun k => ?_⟩
    obtain e | e := Nat.mod_two_eq_zero_or_one (m / 2 ^ k)
    exacts [by simpa [e] using bit (k := k) mem (near.trans (by linarith [pos i])), by simpa [e] using (hD i k p mem).2.2.1 ⟨m, near, e⟩]
  let S (i) := {k ∈ range (K i) | 2 ^ k * δ i ≤ B i + δ i}
  replace card : Bounded R fun i => (#(S i) : ℝ) := card.of_nonneg (by simp) fun _ => Nat.cast_le.2 (card_filter_le ..)
  have coeff : Bounded (fun k : Σ i, S i => R k.1) fun k => 2 ^ k.2.1 * δ k.1 :=
    ((hB.add d.bounded).comp Sigma.fst).of_nonneg (fun k => by have := pos k.1; positivity) fun k => (mem_filter.1 k.2.2).2
  have gk : (𝒯.terms S).Good fun k => D (k.1, k.2) := gD.comp fun k : Σ i, S i => (k.1, k.2.1)
  have six : Bounded R fun i => -6 * δ i := by bounded
  have main := ((Swaps.sum (w := fun i k p => 2 ^ k * δ i * if D (i, k) p = 0 then 0 else 1) (u := fun i k p => 2 ^ k * δ i * D (i, k) p) sV card
    ((Swaps.indicator (sV.comp _) (g.comp _) gk (hQ.comp _) (Q0 ·.1) (fun k p m => ⟨(hD _ _ p m).1, (hD _ _ p m).2.1⟩) fun k p m z ne => by
      obtain ⟨-, j, near, e⟩ := on m z
      exact ⟨by simp [e, bit m (near.trans (by linarith [pos k.1])) ne], min_le_of_left_le (l _ p m).1⟩).const_mul coeff)).const_mul (.const 16)).add (.const sV six)
  have value {i p} (mem : p ∈ 𝒯.good i) (z : 0 < V i p) : ∃ y, |16 * y + -6 * δ i - w i p| ≤ 20 * δ i ∧
      (∑ k ∈ S i, 2 ^ k * δ i * if D (i, k) p = 0 then 0 else 1) = y ∧ ∑ k ∈ S i, 2 ^ k * δ i * D (i, k) p = y * a i p := by
    obtain ⟨ne, m, near, e⟩ := on mem z
    have := pos i
    rw [abs_le] at near
    have le : m * δ i < B i + δ i := by nlinarith only [near, ((l i p mem).2 ne).1, ((l i p mem).2 ne).2, this, o0]
    have lt : (m : ℝ) < 2 ^ K i := by
      have B0 := ((l i p mem).2 ne).1.trans ((l i p mem).2 ne).2
      have : exp (B i + Grand.Limit.big (R i)) ≤ 2 ^ K i := by
        grw [Nat.le_ceil (B i + _), pow_mul, ← exp_one_pow]; gcongr; linarith [exp_one_lt_d9]
      have x : 1 ≤ exp (Grand.Limit.big (R i)) * δ i := by grw [← big, ← exp_add]; simp
      refine lt_of_mul_lt_mul_right (le.trans_le ?_) (pos i).le
      grw [← this, exp_add, ← add_one_le_exp (B i)]; nlinarith only [x, B0, one_le_exp (big_pos (R i)).le, pos i]
    have sum : ∑ k ∈ S i, 2 ^ k * δ i * (m / 2 ^ k % 2 : ℕ) = m * δ i := by
      rw [sum_filter_of_ne fun k _ z => ?_]
      · simp only [mul_right_comm _ (δ i), ← sum_mul, sum_digits, Nat.mod_eq_of_lt (mod_cast lt : m < 2 ^ K i)]
      grw [← le]; gcongr; norm_cast; exact le_of_not_gt fun l => z (by simp [Nat.div_eq_of_lt l])
    refine ⟨m * δ i, abs_le.2 ⟨by nlinarith only [near, this, o8], by nlinarith only [near, this, o0]⟩, .trans (sum_congr rfl fun k _ => ?_) sum,
      by simp only [← sum, e, sum_mul, mul_assoc]⟩
    obtain b | b := Nat.mod_two_eq_zero_or_one (m / 2 ^ k) <;> simp [e, b, ne]
  have small : Negligible R fun i => 20 * δ i := by bounded
  have close (i p) (mem : p ∈ 𝒯.good i) (z : 0 < V i p) : |16 * (∑ k ∈ S i, 2 ^ k * δ i * if D (i, k) p = 0 then 0 else 1) + -6 * δ i - w i p| ≤ 20 * δ i := by
    obtain ⟨_, h, rfl, -⟩ := value mem z; exact h
  refine ⟨V, main.1.near small fun i p m z => by rw [← Complex.ofReal_sub, Complex.norm_real]; exact close i p m z, fun gw => main.near g small close ?_,
    fun i p mem m near => min_eq_left (by rw [(hC i p mem).2.2.1 ⟨m, near⟩]; exact (l i p mem).1)⟩
  have rest := gw.sub (((Good.sum_finset (u := fun i k p => 2 ^ k * δ i * D (i, k) p) card (gk.const_mul coeff)).const_mul (.const 16)).add (g.const_mul six))
  obtain ⟨M, ε, hM, hε, size⟩ := g.size
  simpa using Null.apart (s := {()}) sV .zero (fun _ _ => rest) (fun _ _ i p mem => by
    have := a0 mem
    have := pos i
    by_cases! ex : ∃ k, D (i, k) p ≠ 0
    swap
    · obtain e | e := eq_or_ne (a i p) 0
      exacts [by simp [ex, e], by have := ((l i p mem).2 e).1; simp [ex]; positivity]
    obtain ⟨t, ⟨m, x, -⟩, y⟩ := (hD i _ p mem).2.2.2 ex.choose_spec
    have near : |w i p - (16 * m + o) * δ i| ≤ 6 * δ i := (abs_sub_le _ t _).trans (by linarith)
    have le (k) : 2 ^ k * δ i * D (i, k) p ≤ 2 ^ k * (m / 2 ^ k % 2 : ℕ) * (δ i * a i p) := by
      by_cases z : D (i, k) p = 0
      exacts [by rw [z, mul_zero]; positivity, by grw [bit mem near z, (hD i k p mem).2.1]; simp [mul_assoc]]
    grw [sum_le_sum fun k _ => le k, sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => by positivity, ← sum_mul, sum_digits, Nat.mod_le]
    nlinarith only [mul_le_mul_of_nonneg_right (abs_le.1 near).1 (a0 mem), show 0 ≤ o * δ i * a i p by positivity])
    (idle (small.mul_bounded (hM.add hε.bounded))) fun i p mem => by
      have := pos i
      have up : 20 * δ i * a i p ≤ 20 * δ i * (M i + ε i) * majorant p := by
        grw [le_abs_self (a i p), size i p mem, abs_of_pos (majorant_pos p)]; linarith
      obtain z | z := (sV.nonneg i p mem).eq_or_lt'
      · exact .inl (le_trans (by have := a0 mem; rw [z, sub_self, abs_zero]; positivity) up)
      obtain ⟨y, near, -, e⟩ := value mem z
      exact .inr ⟨(), by simp, by rw [e]; linarith [mul_le_mul_of_nonneg_right (abs_le.1 near).1 (a0 mem)]⟩

theorem Detects.swaps : (𝒯.Label U fun i p => w i p) ∧ ((𝒯.Good fun i p => w i p * a i p) → Swaps 𝒯 U w (fun i p => w i p * a i p) a) := by
  obtain ⟨V, x, y, z⟩ := h.colour slim g hQ Q0 d big hB l le_rfl (by simp)
  obtain ⟨V', x', y', z'⟩ := h.colour slim g hQ Q0 d big hB l (by simp) le_rfl
  have le (i p) (m : p ∈ 𝒯.good i) : U i p ≤ 1 * (V i p + V' i p) := by
    have := x.slim.nonneg i p m
    have := x'.slim.nonneg i p m
    obtain e | e := eq_or_ne (a i p) 0
    · grw [(l i p m).1, e]; linarith
    have pos := (exp_pos _).trans_le (big i)
    have := ((l i p m).2 e).1
    have lo := Nat.floor_le (a := (w i p + 4 * δ i) / (16 * δ i)) (by positivity)
    have hi := Nat.lt_floor_add_one ((w i p + 4 * δ i) / (16 * δ i))
    generalize ⌊(w i p + 4 * δ i) / (16 * δ i)⌋₊ = k at lo hi
    rw [le_div_iff₀ (by positivity)] at lo; rw [div_lt_iff₀ (by positivity)] at hi
    obtain c | c := le_total (w i p) ((16 * k + 4) * δ i)
    exacts [by linarith [z i p m k (abs_le.2 ⟨by linarith, by linarith⟩)], by linarith [z' i p m k (abs_le.2 ⟨by linarith, by linarith⟩)]]
  have label := (x.union₂ x').mono slim (.const 1) le
  exact ⟨label, fun gw => ⟨label, ((IsTest.dv slim gw).sub (label.isTest.mul (.dv slim g))).null_add x.slim x'.slim (y gw).2 (y' gw).2
    (.of_le_mul (.const 1) fun i p m => (abs_of_nonneg (slim.nonneg i p m)).trans_le (le i p m))⟩⟩
end

theorem Detects.label (h : Detects 𝒯 δ w U) (slim : 𝒯.Slim U) (d : Negligible R δ) (hB : Bounded R B) (l : ∀ i, ∀ p ∈ 𝒯.good i, 0 < U i p → |w i p| ≤ B i) :
    𝒯.Label U fun i p => w i p := by
  have : Detects 𝒯 (fun i => max (δ i) (exp (-big (R i)))) (fun i p => w i p + B i) U := fun κ e S =>
    (h κ e fun k => {t | t + B (e k) ∈ S k}).imp fun D => .imp_right fun h k p m => (h k p m).imp_right <| .imp_right <| .imp_right fun h z =>
      let ⟨_, m, l⟩ := h z; ⟨_, m, by simp [l]⟩
  simpa using (this.swaps slim slim.good (.const 1) (by simp) (d.max (negligible_exp R)) (by simp) (hB.add hB) fun i p m => ⟨by simp, fun z =>
    have := abs_le.1 (l i p m ((slim.nonneg i p m).lt_of_ne' z)); ⟨by linarith, by linarith⟩⟩).1.sub (.const slim hB.ofReal)

end GaussianTensorProducts.Ages

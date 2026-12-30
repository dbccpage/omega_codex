import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.Basic
import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.Sites

noncomputable section

namespace SteinbergForms.Length
open SteinbergRankThree GaussianFoundations Maass RankTwoForms ValuedField Half Half.Coef Filter Matrix Topology
open Fintype (card)

variable [SteinbergRankThree.Datum] {𝕜 : Coef} {σ : Scale} {ι n : σ → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Fintype (n i)] {α : Type} [Fintype α]
  {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] (R : Chart ι) [B : Blocks ι n α] {Y Z : ∀ i, Submodule 𝕜.int (n i → Cl)}

namespace DiagonalLength
variable {d e : ∀ i, ι i → 𝕜.int} {C D : ℕ}

variable (K) in
def op (d : ∀ i, ι i → 𝕜.int) : Bop K := ordOp K R fun i => diagonal fun u => d i u

def Divides (C : ℕ) (d : ∀ i, ι i → 𝕜.int) : Prop := ∀ᶠ i in σ.𝒰, ∀ u, d i u ∣ ℓ ^ (C * σ.N i)

def order (c : 𝕜.int) : ℝ := -Real.logb ℓ ‖c.1‖

def mean (d : ∀ i, ι i → 𝕜.int) (i : σ) : ℝ := (∑ u, order (d i u)) / (σ.N i * card (ι i))

theorem ne_zero {c : 𝕜.int} (h : c ∣ ℓ ^ C) : c ≠ 0 := ne_zero_of_dvd_ne_zero (by simp [(Fact.out : ℓ.Prime).ne_zero]) h

theorem one_lt : (1 : ℝ) < ℓ := mod_cast one_lt_ell

@[simp] theorem order_pow (c : 𝕜.int) (k : ℕ) : order (c ^ k) = k * order c := by simp [order, Real.logb_pow]

@[simp] theorem order_ell : order (ℓ : 𝕜.int) = 1 := by simp [order, Real.logb_self_eq_one one_lt]

@[simp] theorem order_one : order (1 : 𝕜.int) = 0 := by simp [order]

theorem order_mul {a b : 𝕜.int} (x : a ≠ 0) (y : b ≠ 0) : order (a * b) = order a + order b := by simp [order, Real.logb_mul, x, y, add_comm]

theorem order_nonneg (c : 𝕜.int) : 0 ≤ order c := neg_nonneg.2 (Real.logb_nonpos one_lt (norm_nonneg _) c.2.2)

theorem order_le {c : 𝕜.int} (h : c ∣ ℓ ^ C) : order c ≤ C := by
  obtain ⟨b, e⟩ := id h
  have := order_mul (ne_zero h) (ne_zero (Dvd.intro_left _ e.symm))
  simp [← e] at this; linarith [order_nonneg b]

theorem ordOver (d : ∀ i, ι i → 𝕜.int) : OrdOver 𝕜 fun i => diagonal fun u => (d i u : Cl) := .of_int (.of_forall fun i => .diagonal fun u => (d i u).2)

theorem op_mul (d e : ∀ i, ι i → 𝕜.int) : op K R (d * e) = op K R d * op K R e := by
  rw [op, op, op, ← ordOp_mul R (ordOver d).ordinary (ordOver e).ordinary]; simp

theorem op_add (d e : ∀ i, ι i → 𝕜.int) : op K R (d + e) = op K R d + op K R e := by
  rw [op, op, op, ← ordOp_add R (ordOver d).ordinary (ordOver e).ordinary]; simp

theorem lattice_op (d : ∀ i, ι i → 𝕜.int) (h : ∀ᶠ i in σ.𝒰, ∀ u, e i u = ℓ ^ (C * σ.N i) * d i u) :
    (op K R e).lattice = twist C (op K R d).lattice := by
  rw [← act_ellPow, ← Bop.lattice_mul, op, op, ← ordOp_smul R (.ellPow _) (ordOver d).ordinary]
  exact congrArg Bop.lattice (ordOp_congr R (h.mono fun i h => by rw [← diagonal_smul]; simp [h, ellPow_natCast, -diagonal_smul]))

theorem lattice_le (d e : ∀ i, ι i → 𝕜.int) : (op K R (d * e)).lattice ≤ (op K R d).lattice := by
  rw [op_mul, Bop.lattice_mul]
  exact act_mono _ (Bop.norm_le_one_iff.1 (norm_ordOp_le_one R (.of_forall fun i => Entries.norm_le (.diagonal fun u => (e i u).2))))

theorem Divides.exists_inverse (h : Divides C d) : ∃ b, ∀ e, (op K R (b * (d * e))).lattice = twist C (op K R e).lattice := by
  obtain ⟨b, h⟩ := skolem.1 (h.mono fun _ => Classical.skolem.1)
  exact ⟨b, fun e => lattice_op R e (h.mono fun i h u => by simp only [Pi.mul_apply, h u]; ring)⟩

theorem Divides.within (h : Divides C d) : (op K R (1 : ∀ i, ι i → 𝕜.int)).lattice ≲ (op K R d).lattice :=
  let ⟨b, e⟩ := h.exists_inverse (K := K) R
  ⟨C, by simpa [← e, mul_comm b] using lattice_le R d b⟩

variable (K) in
def length (d : ∀ i, ι i → 𝕜.int) : ℝ := len (op K R (1 : ∀ i, ι i → 𝕜.int)).lattice (op K R d).lattice

theorem len_mul_le (b : ∀ i, ι i → 𝕜.int) (w : (op K R d).lattice ≲ (op K R e).lattice) :
    len (op K R (b * d)).lattice (op K R (b * e)).lattice ≤ len (op K R d).lattice (op K R e).lattice := by
  simpa only [op_mul, Bop.lattice_mul] using len_act_le _ _ _ w

theorem length_mul (h : Divides C d) (k : Divides D e) : length K R (d * e) = length K R d + length K R e := by
  have w : (op K R (d * 1)).lattice ≲ (op K R (d * e)).lattice := by simpa only [op_mul, Bop.lattice_mul] using (k.within R).act _
  obtain ⟨b, i⟩ := h.exists_inverse (K := K) R
  have := len_mul_le R b w
  rw [i, i, len_twist _ _ _ (k.within R)] at this
  rw [length, length, length, this.antisymm (len_mul_le R d (k.within R)), mul_one] at *
  exact (len_add (lattice_le ..) (by simpa using lattice_le R 1 d) ((h.within R).trans w)).symm

theorem tendsto_step (s : ∀ i, Finset (ι i)) (h : ∀ i u, e i u = if u ∈ s i then (ℓ : 𝕜.int) ^ σ.N i else 1) (b : Divides 1 e) :
    Tendsto (fun i => (ordOp K R fun _ => 1).rank * mean e i) σ.𝒰 (𝓝 (length K R e)) := by
  let p (i u) : 𝕜.int := if u ∈ s i then 1 else 0
  have t : (op K R (p * e)).lattice = twist 1 (op K R p).lattice := by
    simpa using lattice_op (C := 1) (e := p * e) R p (.of_forall fun i u => by simp +contextual [p, h])
  have r : len (op K R p).lattice (op K R (p * e)).lattice = (op K R p).rank := by
    simp [t, len_twist_self _ zero_le_one (Bop.lattice_within _), Bop.rank]
  have : length K R e = (op K R p).rank := by
    refine r ▸ le_antisymm ?_ (by simpa [length] using len_mul_le R p (b.within (K := K) R))
    have l := (op K R p).lattice_add_le (op K R (e * (1 - p)))
    grw [← op_add, show p + e * (1 - p) = 1 by funext i u; by_cases m : u ∈ s i <;> simp [p, h, m], lattice_le] at l
    have w : (op K R p).lattice ≲ (op K R (p * e)).lattice := ⟨1, t.ge⟩
    have l' := mul_comm e p ▸ lattice_le (K := K) R e p
    have w' : (op K R p).lattice ≲ (op K R e).lattice := ⟨1, t.ge.trans l'⟩
    exact (len_mono_left l _).trans ((len_sup ..).trans_le (len_mono_right _ l' w))
  convert (adic K 𝕜).tendsto_coords R s using 3 with i
  · rw [adic_top]; rfl
  · simp [mean, h, apply_ite order, mul_comm (_ : ℝ) (σ.N i), mul_div_mul_left, (σ.N_pos i).ne']
  · rw [this, adic_op]; simp only [Adic.coords, diagonal_map (map_zero _)]; simp [op, Bop.rank, p, apply_ite Subtype.val]

theorem near (h : Divides (C + 1) d) : ∀ ε > 1, ∀ᶠ i in σ.𝒰, |(ordOp K R fun _ => 1).rank * mean d i - length K R d| ≤ ε := by
  induction C generalizing d with
  | zero =>
    refine fun ε p => h.mono fun i k => (abs_sub_le_of_nonneg_of_le ?_ ?_ (len_nonneg ..) ?_).trans p.le
    rotate_right
    · obtain ⟨b, e⟩ := h.exists_inverse (K := K) R
      simpa using len_le_mul_card (Nat.cast_nonneg _) ((e 1).ge.trans (by simpa [mul_comm b] using lattice_le R d b))
    all_goals have p : 0 ≤ mean d i := div_nonneg (Finset.sum_nonneg fun _ _ => order_nonneg _) (by positivity)
    · exact mul_nonneg (Bop.rank_nonneg _) p
    · refine (mul_le_of_le_one_left p (Bop.rank_le_one _)).trans (div_le_one_of_le₀ ((Finset.sum_le_sum fun u _ => order_le (k u)).trans ?_) (by positivity))
      simp [mul_comm]
  | succ C ih =>
    classical
    let e (i u) : 𝕜.int := if (ℓ : 𝕜.int) ^ σ.N i ∣ d i u then ℓ ^ σ.N i else 1
    have he : Divides 1 e := .of_forall fun i u => by simp only [e]; split_ifs <;> simp
    choose b k using show ∀ i u, e i u ∣ d i u from fun i u => by simp only [e]; split_ifs with h <;> simp [h]
    have hb : Divides (C + 1) b := h.mono fun i h u => by
      specialize h u; specialize k i u; simp only [e] at k
      split_ifs at k with c
      · rwa [k, add_one_mul, pow_add, mul_comm, mul_dvd_mul_iff_right (ne_zero dvd_rfl)] at h
      · rw [k, one_mul] at c; exact ((ValuationRing.dvd_total ..).resolve_left c).trans (pow_dvd_pow _ (by nlinarith))
    intro ε p
    filter_upwards [ih hb ((ε + 1) / 2) (by linarith), hb, he, Metric.tendsto_nhds.1
      (tendsto_step (K := K) R (fun i => {u | (ℓ : 𝕜.int) ^ σ.N i ∣ d i u}) (by simp [e]) he) ((ε - 1) / 2) (by linarith)] with i x z z' y
    have : mean d i = mean e i + mean b i := by
      simp only [mean, ← add_div, ← Finset.sum_add_distrib, ← order_mul (ne_zero (z' _)) (ne_zero (z _)), ← k]
    rw [this, congrArg (length K R) (funext₂ k : d = e * b), length_mul R he hb]
    rw [Real.dist_eq] at y; grind

theorem tendsto (h : Divides C d) : Tendsto (fun i => (ordOp K R fun _ => 1).rank * mean d i) σ.𝒰 (𝓝 (length K R d)) := by
  have b (k : ℕ) : Divides (C * k + 1) (d ^ k) := h.mono fun i h u =>
    (pow_dvd_pow_of_dvd (h u) k).trans (pow_mul (ℓ : 𝕜.int) .. ▸ pow_dvd_pow _ (by nlinarith))
  have e (k : ℕ) : length K R (d ^ k) = k * length K R d := by
    induction k with
    | zero => simp [length]
    | succ k e => rw [pow_succ, length_mul R (b k) h, e]; push_cast; ring
  refine Metric.tendsto_nhds.2 fun ε p => ?_
  obtain ⟨k, l⟩ := exists_lt_nsmul p 2
  refine (near (K := K) R (b k) 2 one_lt_two).mono fun i h => lt_of_mul_lt_mul_left (a := (k : ℝ)) ?_ k.cast_nonneg
  rw [e, show mean (d ^ k) i = k * mean d i by simp [mean, ← Finset.mul_sum, mul_div_assoc], mul_left_comm, ← mul_sub] at h
  simpa [Real.dist_eq] using h.trans_lt l

end DiagonalLength

open DiagonalLength in
theorem tendsto_len_ordLat (y : IsOrdLat Y) (z : IsOrdLat Z) (d : DiscreteMod Y Z) :
    Tendsto (fun i => (ordOp K R fun _ => 1).rank * (ordLen (Y i) (Z i) / (σ.N i * Fintype.card (ι i)))) σ.𝒰
      (𝓝 (len (ordLat K R Y) (ordLat K R Z))) := by
  classical
  obtain ⟨a, -, e⟩ := y.exists_columns
  choose g c f s using fun i => exists_smith (a i) (Z i)
  simp only [← f] at e
  obtain ⟨C, b⟩ := d.exists_smul y
  replace b : Divides C c := b.mp (e.mono fun i e b => (s i fun _ => _).1 <| by
    rw [← sum_smul_col]; exact sum_mem fun w _ => b _ (e ▸ col_mem _ w))
  have b' (x : α) : Divides C fun i u => c i (B.equiv i (x, u)) := b.mono fun _ b _ => b _
  have o := y.over (e.mono fun _ => le_of_eq)
  have one := isOrdLat_columns.2 (ordOver (1 : ∀ i, n i → 𝕜.int))
  have m : ∀ᶠ i in σ.𝒰, (𝕜.columns (diagonal fun u => ((1 : ∀ i, n i → 𝕜.int) i u : Cl))).map (𝕜.lin (g i)) = Y i := by simpa [-columns_one] using e
  have w := ordLat_within (K := K) R y z d
  rw [← ordLat_congr R m, ordLat_map R one o] at w ⊢
  rw [len_act_eq _ _ _ w, ← len_inf, ← ordLat_inf_comap R one z o (d.mono (m.mono fun _ m => m.trans_le le_sup_left)), ordLat_columns R (ordOver 1),
    ordLat_eq R (ordOver c), blockMap, blockMap, ordBlocks_diagonal, ordBlocks_diagonal, Bop.len_toMap_diagonal]
  · refine (tendsto_finsetSum _ fun x _ => tendsto R (b' x)).congr' (b.mp (e.mono fun i e b => ?_))
    simp only [← e, ordLen_smith (s i) fun u => ne_zero (b u), mean, ← Finset.mul_sum, ← Finset.sum_div, ← (B.equiv i).sum_comp, Fintype.sum_prod_type, order]
  · exact fun x => (b' x).within R
  · refine .of_forall fun i => ?_
    simpa using columns_inf (y := 1) (d := c i) (Z := (Z i).comap (𝕜.lin (g i))) (by simpa using s i)

end SteinbergForms.Length

import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.Boxes
import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.PencilRanks

noncomputable section

namespace SteinbergRankThree.Thick
open GaussianFoundations Maass RankTwoForms Half Filter Matrix Topology
open Fintype (card)
open scoped Kronecker

variable [Datum] {σ : Scale} {P : Type} [Leaf P] {U V W : σ → Type} {ρ c c' t : ℕ} {C δ : ℝ} {z : P}

theorem norm_mul_apply_le {α β γ : Type} [Fintype β] {u : Matrix α β Cl} {v : Matrix β γ Cl} {r s : ℝ} (h : ∀ x y, ‖u x y‖ ≤ r) (k : ∀ x y, ‖v x y‖ ≤ s)
    (x y) (p : 0 ≤ r := by positivity) (q : 0 ≤ s := by positivity) : ‖(u * v) x y‖ ≤ r * s := Adic.norm_dotProduct_le p q (h x) (k · y)

structure Denom (c : ℕ) (u : ∀ i, Matrix (V i) (W i) Cl) : Prop where
  ordinary : Ordinary u
  le : ∀ᶠ i in σ.𝒰, ∀ x y, ‖u i x y‖ ≤ ℓ ^ (c * σ.N i)

namespace Denom
variable {u : ∀ i, Matrix (V i) (W i) Cl} (h : Denom c u)

theorem of_int (h : ∀ i x y, u i x y ∈ (⊥ : Coef).int) : Denom 0 u := ⟨.of_int ⊥ h, .of_forall fun i x y => by rw [zero_mul]; exact (h i x y).2⟩

theorem of_mem (𝕜 : Coef) (h : ∀ᶠ i in σ.𝒰, ∀ x y, u i x y ∈ 𝕜 ∧ ‖u i x y‖ ≤ ℓ ^ (c * σ.N i)) : Denom c u :=
  ⟨.of_le (r := ℓ ^ c) 𝕜 (by simpa only [pow_mul] using h), h.mono fun _ h x y => (h x y).2⟩

include h

theorem mono (l : c ≤ c') : Denom c' u := ⟨h.1, h.2.mono fun _ h x y => (h x y).trans (by gcongr; exact one_le_ell_real)⟩

theorem mul [∀ i, Fintype (W i)] {v : ∀ i, Matrix (W i) (U i) Cl} (k : Denom c' v) : Denom (c + c') fun i => u i * v i :=
  ⟨h.1.mul k.1, by filter_upwards [h.2, k.2] with i h k x y; rw [add_mul, pow_add]; exact norm_mul_apply_le h k x y⟩

variable (U) in
theorem kronecker [∀ i, DecidableEq (U i)] : Denom c fun i => u i ⊗ₖ (1 : Matrix (U i) (U i) Cl) :=
  ⟨h.1.kronecker .one, h.2.mono fun i h x y => by rw [kroneckerMap_apply, one_apply]; split <;> simp [h]⟩

theorem blockDiagonal (α : Type) [Finite α] [DecidableEq α] : Denom c fun i => blockDiagonal fun _ : α => u i := by
  simpa only [kronecker_one] using h.kronecker fun _ => α

end Denom

section
variable {α : Type} [Fintype α] [DecidableEq α] (ρ) (d : α → Var P →₀ ℕ)

def scale : Matrix α α Cl := diagonal fun u => ℓ ^ ((ρ + 1) * (d u).degree)

def invScalingMatrix : Matrix α α Cl := diagonal fun u => (ℓ ^ ((ρ + 1) * (d u).degree))⁻¹

theorem ell_ne_zero : ℓ ≠ 0 := (Fact.out : ℓ.Prime).ne_zero

@[simp] theorem scale_mul : scale ρ d * invScalingMatrix ρ d = 1 := by simp [scale, invScalingMatrix, ell_ne_zero]
@[simp] theorem unscale_mul : invScalingMatrix ρ d * scale ρ d = 1 := by simp [scale, invScalingMatrix, ell_ne_zero]

def scaled (z : P) (f : P → Cl) : Matrix α α Cl := scale ρ d * mulMat d d z f * invScalingMatrix ρ d

open Classical in
theorem scaled_apply (f u v) : scaled ρ d z f u v =
    if d v ≤ d u then ℓ ^ ((ρ + 1) * (d u - d v).degree) * MvPowerSeries.coeff (d u - d v) (taylor z f) else 0 := by
  simp only [scaled, scale, invScalingMatrix, mul_diagonal, diagonal_mul, mulMat, of_apply]
  split_ifs with h
  · obtain ⟨x, e⟩ := exists_add_of_le h
    have : (ℓ : Cl) ≠ 0 := mod_cast ell_ne_zero
    rw [e, add_tsub_cancel_left, map_add, mul_add, pow_add]; field_simp
  · simp

end

variable [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] {d : ∀ i, V i → Var P →₀ ℕ}

theorem denom_scale (ρ) (d : ∀ i, V i → Var P →₀ ℕ) : Denom 0 fun i => scale ρ (d i) := .of_int fun i x y => by
  rw [scale, diagonal_apply]; split; exacts [pow_mem (natCast_mem ..) _, zero_mem _]

theorem denom_invScalingMatrix (ρ) (l : ∀ i u, (d i u).degree ≤ t * σ.N i) : Denom ((ρ + 1) * t) fun i => invScalingMatrix ρ (d i) :=
  .of_mem ⊥ (.of_forall fun i x y => by
    rw [invScalingMatrix, diagonal_apply]; split
    · exact ⟨inv_mem (pow_mem (natCast_mem ..) _), by simpa [mul_assoc] using pow_le_pow_right₀ one_le_ell_real (Nat.mul_le_mul_left _ (l i x))⟩
    · simp)

theorem acts_scaled (ρ z) (l : ∀ i u, (d i u).degree ≤ t * σ.N i) : Acts fun i => scaled ρ (d i) z :=
  ((Acts.mulMat t (.of_forall l) d z).mul_left (denom_scale ρ d).1).mul_right (denom_invScalingMatrix ρ l).1

theorem smallOn_scaled (d : ∀ i, V i → Var P →₀ ℕ) (m : z ∈ region P ρ) : SmallOn ρ 0 fun i => scaled ρ (d i) z := fun 𝕜 =>
  ⟨1, .of_forall fun i f h B p l u v => by
    simp only [scaled_apply]; split
    · grw [norm_mul, norm_coeff_le h l m]; simp [mul_left_comm _ B, ell_ne_zero]
    · simpa using p.le⟩

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [HasChart V] [HasChart W] {b : Pencil P K}
  {μ : ∀ i, (P → Cl) → Matrix (V i) (V i) Cl} {ν : ∀ i, (P → Cl) → Matrix (W i) (W i) Cl} {u : ∀ i, Matrix (W i) (V i) Cl} {v : ∀ i, Matrix (V i) (W i) Cl}

structure Short (b : Pencil P K) (ρ t : ℕ) (δ : ℝ) (μ : ∀ i, (P → Cl) → Matrix (V i) (V i) Cl) : Prop where
  acts : Acts μ
  small : SmallOn ρ 0 μ
  le : ∀ θ ≥ 0, θ - b.len μ θ ≤ δ * (t + θ)

namespace Short
variable (h : Short b ρ t δ μ) (n : b.IsIntegral ρ) (p : 0 ≤ δ) (pC : 0 ≤ C) (l : ∀ᶠ i in σ.𝒰, card (V i) ≤ C * card (W i)) (du : Denom (c * t) u)
  (dv : Denom (c * t) v) (a : Acts ν) (s : SmallOn ρ 0 ν)
include h n p pC l du dv a s

theorem sub_len_le {θ : ℝ} (q : 0 ≤ θ) (e : ∀ᶠ i in σ.𝒰, ∀ x y, ‖(u i * v i - 1 : Matrix _ _ Cl) x y‖ ≤ (ℓ : ℝ) ^ (-θ * σ.N i))
    (k : SmallOn ρ (c * t + θ) fun i f => ν i f * u i - u i * μ i f) : θ - b.len ν θ ≤ C * (2 * c + 1) * δ * (t + θ) := by
  have z : (ℓ : ℝ) > 0 := mod_cast ell_pos
  have o (x : Cl) : OrdScalar fun i => x ^ (c * t * σ.N i) := by
    simpa only [zpow_natCast] using OrdScalar.zpow x (n := fun i => (c * t * σ.N i : ℕ)) (c * t) (.of_forall fun i => by simp)
  refine (Pencil.sub_len_le (c := 2 * (c * t)) (u := fun i => (ℓ : Cl) ^ (c * t * σ.N i) • u i) (v := fun i => (ℓ : Cl)⁻¹ ^ (c * t * σ.N i) • v i)
    n h.small s q l ?_ (fun 𝕜 => (k 𝕜).imp fun B k => k.mono fun i k f a r p m x y => ?_) (.smul (o _) du.1) (.smul (o _) dv.1) h.acts a).trans ?_
  · filter_upwards [e, du.2, dv.2] with i e du dv
    refine ⟨fun x y => ?_, fun x y => ?_, by simpa [smul_smul, ell_ne_zero] using e⟩
    · grw [Matrix.smul_apply, norm_smul, du]; simp [ell_ne_zero]
    · grw [Matrix.smul_apply, norm_smul, dv]; simp [two_mul, add_mul, pow_add]
  swap
  · simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
    grw [Matrix.smul_apply, norm_smul, k f a r p m, norm_pow, norm_ell, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg z.le, mul_left_comm, ← Real.rpow_add z]
    apply le_of_eq; congr 2; push_cast; ring
  · grw [h.le _ (by positivity)]
    have : 0 ≤ C * δ * c * θ := by positivity
    push_cast; linarith

theorem quotient (e : ∀ᶠ i in σ.𝒰, u i * v i = 1 ∧ ∀ 𝕜 f, IsFn 𝕜 f → ν i f * u i = u i * μ i f) : Short b ρ t (C * (2 * c + 1) * δ) ν :=
  ⟨a, s, fun θ q => h.sub_len_le n p pC l du dv a s q (e.mono fun i e x y => by simp [e.1]; positivity)
    fun 𝕜 => ⟨0, e.mono fun i e f a _ _ _ => by simp [e.2 𝕜 f a]⟩⟩

theorem near_quotient (q : 0 < t) (e : ∀ᶠ i in σ.𝒰, ∀ x y, ‖(u i * v i - 1 : Matrix _ _ Cl) x y‖ ≤ (ℓ : ℝ) ^ (-t * σ.N i : ℝ))
    (k : SmallOn ρ (c * t + t) fun i f => ν i f * u i - u i * μ i f) : Short b ρ t (2 * (C * (2 * c + 1) * δ)) ν := by
  have z : 0 ≤ C * (2 * c + 1) * δ := by positivity
  have q : (0 : ℝ) < t := mod_cast q
  refine ⟨a, s, fun θ r => ?_⟩
  obtain m | m := le_total θ t
  · refine (h.sub_len_le n p pC l du dv a s r (e.mono fun i e x y => (e x y).trans ?_) (k.mono le_rfl (by linarith))).trans (by nlinarith)
    gcongr; exact one_le_ell_real
  · have k := h.sub_len_le n p pC l du dv a s q.le e k
    have j := Pencil.len_div_mono n s q m a
    grw [show b.len ν t ≥ (1 - 2 * (C * (2 * c + 1) * δ)) * t by linarith, mul_div_cancel_right₀ _ q.ne', le_div_iff₀ (q.trans_le m)] at j
    nlinarith

end Short

theorem eventually_short_box {q : ℕ} [NeZero q] (m : z ∈ region P ρ) (p : 0 < δ) (h : 1 - δ < b.rank fun i => boxMul (σ.N i / q) z) :
    ∀ᶠ t in atTop, ∀ s > 0, Short b ρ t δ fun i => scaled ρ (Box.exp (k := s * σ.N i)) z := by
  have l (i) (u : Box P (σ.N i / q)) : u.exp.degree ≤ card (Var P) * σ.N i := by grw [u.degree_le, Nat.div_le_self]
  have a := acts_scaled ρ z l
  have r := b.rank_mul_le (C := 1) (by simp) (denom_invScalingMatrix ρ l).1 (denom_scale ρ fun i => Box.exp (P := P) (k := σ.N i / q)).1 a
  simp only [scaled, ← mul_assoc, unscale_mul, one_mul] at r
  simp only [mul_assoc _ _ (scale _ _), unscale_mul, mul_one] at r
  obtain ⟨M, k⟩ := (((b.tendsto_len a).eventually_const_lt (h.trans_le r)).and (eventually_gt_atTop 0)).exists_forall_of_atTop
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop p).eventually_ge_atTop M] with t lt s ps
  have := NeZero.of_pos ps
  have a' := acts_scaled (d := fun i => Box.exp (k := s * σ.N i)) (t := card (Var P) * s) ρ z fun i u => by grw [u.degree_le, mul_assoc]
  refine ⟨a', smallOn_scaled _ m, fun θ pθ => ?_⟩
  obtain j | j := le_total θ M
  · have : 0 ≤ b.len (fun i => scaled ρ (Box.exp (k := s * σ.N i)) z) θ := Real.iSup_nonneg fun _ => ValuedField.len_nonneg ..
    nlinarith
  let e (x : Box P (s * q)) (i) (u : Box P (σ.N i / q)) : Box P (s * σ.N i) := Box.equiv.symm fun j => ⟨σ.N i / q * x.exp j + u.exp j, by
    have := Nat.mul_le_mul_left (σ.N i / q) (Box.equiv x j).2
    have := Nat.mul_le_mul_left s (Nat.mul_div_le (σ.N i) q)
    simp only [Box.exp_apply, Nat.succ_eq_add_one] at *; linarith [(Box.equiv u j).2]⟩
  have ee (x i u) : (e x i u).exp = (σ.N i / q) • x.exp + u.exp := by ext; rfl
  have w := b.sum_len_le (C := (s * q) ^ card (Var P)) (fun x => x.exp.degree) e ((AdicField.dvd (K := K) ⟨q, NeZero.pos q⟩).mono fun i (d : q ∣ _) => by
    norm_cast; rw [Box.card_eq, Box.card_eq, ← mul_pow, mul_assoc, Nat.mul_div_cancel' d]) (fun x y n l i f => ?_) θ a'
  · have e (x i f) : (scaled ρ Box.exp z f).submatrix (e x i) (e x i) = scaled ρ Box.exp z f := by
      ext; simp only [submatrix_apply, scaled_apply, ee, add_le_add_iff_left, add_tsub_add_eq_tsub_left]
    simp only [e, Finset.sum_const, Finset.card_univ, Box.card_eq, nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul] at w
    have := NeZero.pos q
    have w := le_of_mul_le_mul_left w (by positivity)
    have := (lt_div_iff₀ (k θ j).2).1 (k θ j).1
    have : 0 ≤ δ * t := by positivity
    linarith
  obtain ⟨j, h⟩ : ∃ j, x.exp j < y.exp j := by
    by_contra! h
    obtain ⟨d, e⟩ := exists_add_of_le (show y.exp ≤ x.exp from h)
    exact n (Box.exp_injective (by simpa [e, Finsupp.degree_eq_zero_iff] using l))
  ext u v
  rw [submatrix_apply, scaled_apply, ee, ee]
  refine ite_eq_right fun l => ?_
  have l : σ.N i / q * y.exp j + v.exp j ≤ σ.N i / q * x.exp j + u.exp j := l j
  linarith [Nat.mul_le_mul_left (σ.N i / q) (Nat.add_one_le_of_lt h), show u.exp j < σ.N i / q from (Box.equiv u j).2]

end SteinbergRankThree.Thick

import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Main

noncomputable section

namespace SteinbergRankThree.Lam.Ideals

open Maass Half Function Filter Finset
open scoped NNReal

variable [Datum] {σ : Scale} {ι κ : Type} {h : ι → Gt} {a b c : ι} {ψ φ : Gt → ℝ} {S : Set Gt} {g : ι → G} {z : ι → Hs} {u v : Gt} {r s : ℝ≥0}

def translatedShift (h : ι → Gt) (a b : ι) (g : ι → G) (δ : Dˣ) : Gt := (h b)⁻¹ * shift (g a) (g b) δ * h a

def Near (h : ι → Gt) (g : ι → G) (z : ι → Hs) (a b : ι) (u : Gt) (r : ℝ≥0) : Prop :=
  r ≤ 1 ∧ ∃ δ, translatedShift h a b g δ = u ∧ gap (unitMat δ • z a) (z b) ≤ r

def near (h : ι → Gt) (a b : ι) (ψ : Gt → ℝ) (g : ι → G) (z : ι → Hs) : ℝ≥0 := ⨅ δ, gap (unitMat δ • z a) (z b) ^ ψ (translatedShift h a b g δ)

namespace Near

theorem symm (n : Near h g z a b u r) : Near h g z b a u⁻¹ r := by
  obtain ⟨o, δ, rfl, l⟩ := n
  refine ⟨o, δ⁻¹, by simp [translatedShift, shift, mul_assoc], ?_⟩
  rwa [← gap_smul (unitMat δ), map_inv, smul_inv_smul, gap_comm]

theorem trans (m : Near h g z a b u r) (n : Near h g z b c v s) : Near h g z a c (v * u) (r ⊔ s) := by
  obtain ⟨o, δ, rfl, k⟩ := m; obtain ⟨p, ε, rfl, l⟩ := n
  refine ⟨sup_le o p, ε * δ, by simp [translatedShift, shift, mul_assoc], (gap_triangle _ (unitMat ε • z b) _).trans (sup_le_sup ?_ l)⟩
  rwa [map_mul, mul_smul, gap_smul]

theorem mono (n : Near h g z a b u r) (l : r ≤ s) (o : s ≤ 1) : Near h g z a b u s := ⟨o, n.2.imp fun _ k => ⟨k.1, k.2.trans l⟩⟩

theorem le (n : Near h g z a b u r) {t : ℝ} (p : 0 ≤ t) (l : t ≤ ψ u) : near h a b ψ g z ≤ r ^ t := by
  obtain ⟨o, δ, rfl, k⟩ := n
  exact (ciInf_le' _ δ).trans ((NNReal.rpow_le_rpow k (p.trans l)).trans (Real.rpow_le_rpow_of_exponent_ge' r.2 o p l))

theorem self (δ) : Near h g z a b (translatedShift h a b g δ) (gap (unitMat δ • z a) (z b)) := ⟨gap_le_one .., δ, rfl, le_rfl⟩

end Near

theorem near_le_one (p : ∀ u, 0 ≤ ψ u := by simp) : near h a b ψ g z ≤ 1 := by simpa using (Near.self 1).le le_rfl (p _)

theorem prod_near_le [Fintype κ] {φ : κ → Gt → ℝ} {t : κ → ℝ} (p : ∀ u, 0 ≤ ψ u) (q : ∀ k u, 0 ≤ φ k u) (o : 0 ≤ t)
    (l : ∀ u, ψ u ≤ ∑ k, φ k u * t k) : ∏ k, near h a b (φ k) g z ^ t k ≤ near h a b ψ g z := by
  refine le_ciInf fun δ => (prod_le_prod fun k _ => NNReal.rpow_le_rpow ((Near.self δ).le (q k _) le_rfl) (o k)).trans ?_
  simp only [← NNReal.rpow_mul]; rw [← NNReal.coe_le_coe]; push_cast
  rw [← Real.rpow_sum_of_nonneg (NNReal.coe_nonneg _) fun k _ => mul_nonneg (q k _) (o k)]
  exact Real.rpow_le_rpow_of_exponent_ge' (NNReal.coe_nonneg _) (gap_le_one _ _) (p _) (l _)

theorem near_rpow_le {t : ℝ} (o : 0 ≤ t) (l : ∀ u, ψ u ≤ φ u * t) (p : ∀ u, 0 ≤ ψ u := by simp) (q : ∀ u, 0 ≤ φ u := by simp) :
    near h a b φ g z ^ t ≤ near h a b ψ g z := by
  simpa using prod_near_le (κ := Unit) (t := fun _ => t) (h := h) p (fun _ => q) (fun _ => o) fun u => by simpa using l u

theorem exists_single (s : Sparse graphSpread S) (h : ι → Gt) (a b g) (z : ι → Hs) :
    ∃ δ, ∀ ε ≠ δ, translatedShift h a b g ε ∉ S ∨ gap (unitMat ε • z a) (z b) = 1 := by
  have k := (s.translate (h b)⁻¹ (h a)).subsingleton (g a) (g b) (z a) (z b)
  by_contra! n
  obtain ⟨δ, -, x⟩ := n 1; obtain ⟨ε, n, y⟩ := n δ
  exact n (k y x)

theorem near_eq {δ} (k : ∀ ε ≠ δ, translatedShift h a b g ε ∉ S ∨ gap (unitMat ε • z a) (z b) = 1) (p : ∀ u, 0 ≤ ψ u) (l : ∀ u ∉ S, ψ u = 0) :
    near h a b ψ g z = gap (unitMat δ • z a) (z b) ^ ψ (translatedShift h a b g δ) := by
  refine (ciInf_le' _ δ).antisymm (le_ciInf fun ε => ?_)
  obtain rfl | n := eq_or_ne ε δ
  · rfl
  · refine (NNReal.rpow_le_one (gap_le_one ..) (p _)).trans ?_
    obtain k | k := k ε n <;> simp [k, l]

theorem exists_near (s : Sparse graphSpread S) (h : ι → Gt) (a b g z) :
    ∃ u r, Near h g z a b u r ∧ ∀ m : Gt → ℕ, (∀ u ∉ S, m u = 0) → near h a b (m ·) g z = r ^ m u :=
  let ⟨δ, k⟩ := exists_single s h a b g z
  ⟨_, _, .self δ, fun m l => by rw [near_eq k (by simp) (mod_cast l), NNReal.rpow_natCast]⟩

variable [Fintype ι] {x y : (ι → G) → (ι → Hs) → ℝ≥0} {m n : ℕ}

variable (σ) in
structure IsNefAfterTwistsCost (n : ℕ) (x : (ι → G) → (ι → Hs) → ℝ≥0) : Prop where
  le : ∀ g z, x g z ≤ 1
  smul (γ : ι → Γ) : ∀ g z, x (γ • g) (γ • z) = x g z
  isNef : IsNef fun (_ : σ) g z => (∏ a, canon (z a)) ^ n * x g z

theorem isNef_prod_canon (F : Finset ι) (n : ℕ) : IsNef fun (_ : σ) (_ : ι → G) (z : ι → Hs) => (∏ a ∈ F, canon (z a)) ^ n :=
  .pow (.prod fun a _ => IsNef.eval (P := fun _ => Hs) (H := fun _ => G) a isNef_canon) n

theorem IsNefAfterTwistsCost.one : IsNefAfterTwistsCost (ι := ι) σ n 1 := ⟨by simp, by simp, by simpa using isNef_prod_canon _ n⟩

theorem IsNefAfterTwistsCost.mul (p : IsNefAfterTwistsCost σ m x) (q : IsNefAfterTwistsCost σ n y) : IsNefAfterTwistsCost σ (m + n) (x * y) :=
  ⟨fun g z => mul_le_one' (p.le g z) (q.le g z), by simp [p.smul, q.smul], by convert p.isNef.mul q.isNef using 4; simp only [Pi.mul_apply]; ring⟩

theorem IsNefAfterTwistsCost.mono (p : IsNefAfterTwistsCost σ m x) (l : m ≤ n) : IsNefAfterTwistsCost σ n x := by simpa [l] using p.mul (.one (n := n - m))

structure Whole (n : ℕ) (m : Gt → ℕ) : Prop where
  le : ∀ u, m u ≤ n
  measurable : Measurable m
  out : ∃ S, IsCompact S ∧ Sparse graphSpread S ∧ ∀ u ∉ S, m u = 0

theorem Whole.isNefAfterTwistsCost_near {m : Gt → ℕ} (w : Whole n m) (h : ι → Gt) (d : a ≠ b) : IsNefAfterTwistsCost σ (n * graphCostWidth) (near h a b (m ·)) := by
  classical
  obtain ⟨S, c, s, o⟩ := w.out
  have l {t u} (l : t < m u) : u ∈ S := by_contra fun n => by simp [o u n] at l
  let x (t : ℕ) := graphGap a b {u | t < m ((h b)⁻¹ * u * h a)}
  have k (t) : IsNefAfterTwistsCost σ graphCostWidth (x t) := by
    refine ⟨graphGap_le_one _ _ _, graphGap_smul _ _ _, ?_⟩
    have c := ((Homeomorph.mulLeft (h b)⁻¹).trans (.mulRight (h a))).isCompact_preimage.2 c
    convert (isNef_prod_canon (σ := σ) {a, b}ᶜ graphCostWidth).mul (isNef_graphGap (S := {u | t < m ((h b)⁻¹ * u * h a)}) a b
      (w.measurable.comp (Continuous.measurable (by fun_prop)) measurableSet_Ioi) (c.closure_of_subset fun _ => l)
      ((s.translate (h b)⁻¹ (h a)).mono le_rfl fun _ => l)) using 4
    rw [← prod_compl_mul_prod {a, b}, prod_pair d, mul_pow, mul_assoc]
  have e : near h a b (m ·) = ∏ t ∈ range n, x t := by
    ext g z : 2
    obtain ⟨δ, k⟩ := exists_single s h a b g z
    have e (t) : x t g z = if t ∈ range (m (translatedShift h a b g δ)) then gap (unitMat δ • z a) (z b) else 1 := by
      refine (finprod_eq_single _ δ fun ε n => ?_).trans (by simp [finprod_eq_if, translatedShift])
      rw [finprod_eq_if]; exact ite_eq_right_iff.2 fun p => (k ε n).neg_resolve_left (l p)
    simp only [Finset.prod_apply, e, prod_ite_mem]
    simp [near_eq (ψ := (m ·)) k (by simp) (mod_cast o), w.le]
  rw [e]; clear e w
  induction n with
  | zero => exact .one
  | succ n i => rw [prod_range_succ, add_one_mul]; exact i.mul (k n)

end SteinbergRankThree.Lam.Ideals

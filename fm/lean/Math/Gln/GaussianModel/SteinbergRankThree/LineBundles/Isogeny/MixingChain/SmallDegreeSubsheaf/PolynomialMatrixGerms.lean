import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.SmallDegreeSubsheaf.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.SignChanges
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Matrix.ColumnRowPartitioned
noncomputable section
namespace SteinbergRankThree.Isogeny.GaussianMixingBounds.Place.Test
open GaussianFoundations Lin.Sub Matrix Fintype MvPolynomial
open Maass.HardSubspace₂ (moved)
variable {K : Lin} [Ranked K] [Scalars K] {A α κ μ σ : Type} [Fintype A] [DecidableEq A] [Fintype α] [Fintype κ] [Fintype μ] [Fintype σ] [DecidableEq σ]

theorem excess_mapC_le_excess_comapC (S : Matrix κ μ ℂ) (Z : K.Sub μ) (Y) : exc (mapC S Z) Y ≤ exc Z (comapC S Y) := by
  have a : Z ⊓ comapC S Y ⊓ comapC S ⊥ ≤ Z ⊓ comapC S ⊥ := inf_le_inf_right _ inf_le_left
  have b : mapC S (Z ⊓ comapC S Y) ≤ mapC S Z ⊓ Y := fun w => by simp only [mem_mapC, mem_inf, mem_comapC]; grind
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [rk_mono a, rk_mono b, rk_inf_comapC_add_rk_mapC S Z, rk_inf_comapC_add_rk_mapC S (Z ⊓ comapC S Y)]

theorem act_block {V : Type} [AddCommGroup V] [Module ℂ V] (T : A → Matrix κ μ ℂ) (v : μ × A → V) (k a) :
    matAct (blockDiagonal T) v (k, a) = ∑ i, T a k i • v (i, a) := by
  simp [sum_prod_type, blockDiagonal_apply]

theorem act_act {V : Type} [AddCommGroup V] [Module ℂ V] (S : A → Matrix α κ ℂ) (T : A → Matrix κ μ ℂ) (v : μ × A → V) :
    matAct (blockDiagonal S) (matAct (blockDiagonal T) v) = matAct (blockDiagonal fun a => S a * T a) v := by
  ext ⟨k, a⟩; simp only [act_block, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, mul_smul]; exact Finset.sum_comm

omit [Ranked K] in
theorem act_mem (S : Matrix κ μ ℂ) {U : K.Sub A} {v} (h : v ∈ U.right μ) : matAct (blockDiagonal fun _ => S) v ∈ U.right κ := mem_right.2 fun k => by
  convert sum_mem (t := .univ) fun i _ => SMulMemClass.smul_mem (S k i) (mem_right.1 h i)
  rw [act_block]; simp

theorem triangular (G : A → Matrix κ κ ℂ) (T : A → Matrix μ μ ℂ) (d : α → ℕ) (S : α → Matrix μ κ ℂ) (S' : α → Matrix κ μ ℂ)
    (diag : ∀ m a, S m * (G a * S' m) = T a) (zero : ∀ m m' a, m' ≠ m → d m' ≤ d m → S m' * (G a * S' m) = 0) (U Y : K.Sub A) :
    card α * lag T U Y ≤ lag G U Y := by
  classical
  let Z := mapC (blockDiagonal G) (U.right κ)
  let F m := comapC (blockDiagonal fun _ => S m) (Y.right μ)
  suffices ∀ s : Finset α, s.card * lag T U Y ≤ exc Z (s.inf F) from
    (this .univ).trans (excess_mono₃ le_rfl (Finset.le_inf fun m _ v h => (mem_comapC _).2 (act_mem _ h)))
  intro s
  induction s using Finset.induction_on_max_value d with
  | empty => simp
  | insert m s n l ih =>
    have : lag T U Y ≤ exc (Z ⊓ s.inf F) (F m) := by
      refine (excess_mono₃ (fun w h => ?_) le_rfl).trans (excess_mapC_le_excess_comapC ..)
      obtain ⟨v, hv, rfl⟩ := (mem_mapC _).1 h
      refine (mem_mapC _).2 ⟨_, mem_inf.2 ⟨(mem_mapC _).2 ⟨_, act_mem (S' m) hv, rfl⟩, mem_finsetInf.2 fun m' i => ?_⟩, by simp only [act_act, diag]⟩
      simp only [F, mem_comapC, act_act, zero m m' _ (by grind) (l m' i), mem_right, act_block]; simp
    simp only [Finset.card_insert_of_notMem n, Finset.inf_insert, excess_eq_rank_sub_rank_inf₂, inf_comm (F m), inf_assoc] at *
    push_cast; linarith

variable (σ) in
def box (N : ℕ) : Finset (σ →₀ ℕ) := .Iic (Finsupp.equivFunOnFinite.symm fun _ => N)

theorem mem_box {N m} : m ∈ box σ N ↔ ∀ i, m i ≤ N := by simp [box, Finsupp.le_def]

theorem card_box (N) : (box σ N).card = (N + 1) ^ card σ := by
  rw [box, Finsupp.card_Iic, Finset.prod_subset (Finset.subset_univ _)] <;> simp

theorem sum_box {N} (φ : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ) (m) {p : MvPolynomial σ ℂ} (h : ∀ i, p.degreeOf i ≤ N) :
    ∑ k : box σ N, (φ (monomial k 1)).coeff m * p.coeff k = (φ p).coeff m := by
  conv_rhs => rw [p.as_sum, Finset.sum_subset (s₂ := box σ N) (fun k s => mem_box.2 fun i => degreeOf_le_iff.1 (h i) k s) (by simp),
    ← Finset.sum_coe_sort, map_sum, coeff_sum]
  congr! 1 with k
  rw [show monomial k.1 (p.coeff k) = p.coeff k • monomial k.1 1 by simp [smul_monomial], map_smul]; simp [mul_comm]

theorem exists_taylor (z : σ → ℂ) (N D : ℕ) : ∃ s s' : box σ N → box σ (N + D) → ℂ, ∀ p : MvPolynomial σ ℂ, p.totalDegree ≤ D →
    ∀ m m' : box σ N, m'.1.degree ≤ m.1.degree →
      ∑ k, s m' k * ∑ l : box σ (N + D), (p * monomial l.1 1).coeff k * s' m l = if m' = m then eval z p else 0 := by
  let φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ := aeval fun i => X i + C (z i)
  let q (m : box σ N) : MvPolynomial σ ℂ := ∏ i, (X i - C (z i)) ^ m.1 i
  refine ⟨fun m k => (φ (monomial k 1)).coeff m, fun m l => (q m).coeff l, fun p h m m' l => ?_⟩
  have low i : (q m).degreeOf i ≤ N := by
    refine (degreeOf_prod_le ..).trans ((Finset.sum_le_sum (g := fun j => if i = j then m.1 j else 0) fun j _ => ?_).trans (by simpa using mem_box.1 m.2 i))
    grw [degreeOf_pow_le, degreeOf_sub_le]; simp [degreeOf_X]
  have a k := sum_box (N := N + D) (.mulLeft ℂ p) k fun i => (low i).trans le_self_add
  have b := sum_box (N := N + D) (p := p * q m) φ.toLinearMap m' fun i => by grw [degreeOf_mul_le, low, degreeOf_le_totalDegree]; omega
  simp only [LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply] at a b
  simp only [a, b]
  rw [map_mul, show φ (q m) = monomial m.1 1 by simp [φ, q, monomial_eq], coeff_mul_monomial']
  by_cases e : m' = m
  · have : constantCoeff.comp φ.toRingHom = eval z := by ext <;> simp [φ]
    simp [e, ← this, constantCoeff_eq]
  · rw [ite_eq_right e, ite_eq_right fun o => e ?_]
    simp only [Finsupp.degree_eq_sum] at l
    ext i; exact ((Finset.sum_eq_sum_iff_of_le fun i _ => o i).1 (le_antisymm (Finset.sum_le_sum fun i _ => o i) l) i (Finset.mem_univ i)).symm

def labelled (G : A → Matrix κ κ ℤ) : Mat (κ × A) (κ × A) := .of (fun x p => ∑ l, G p.2 p.1 l • x (l, p.2)) (by simp)

theorem mat_ext {ι κ : Type} {f g : Mat ι κ} (h : ∀ (x : ι → ι →₀ ℤ) k, f.app x k = g.app x k) : f = g := by
  cases f; cases g; congr; ext1 k
  simpa [Mat.app, Finsupp.linearCombination_apply] using h (Finsupp.single · 1) k

theorem lag_eq_card_mul_moved_labelled [Nonempty κ] [Nonempty A] (G : A → Matrix κ κ ℤ) (U : K.Sub A) :
    lag (fun a => (G a).map (↑)) U U = card κ * card A * moved U (labelled G) := by
  have e (v : κ × A → K.M) : matAct (blockDiagonal fun a => (G a).map (↑)) v = (labelled G).app v := by
    ext ⟨k, a⟩; rw [act_block]; simp [labelled, Int.cast_smul_eq_zsmul]
  rw [moved, lag, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, mul_div_cancel₀ _ (by positivity)]
  congr 1; ext; simp only [mem_mapC, mem_map, e]

theorem box_ratio (n D : ℕ) : (n * D + D + 1 : ℝ) ^ n ≤ 3 * (n * D + 1) ^ n := by
  have p : (0 : ℝ) < n * D + 1 := by positivity
  rw [show (n * D + D + 1 : ℝ) = (D / (n * D + 1) + 1) * (n * D + 1) by field_simp; ring, mul_pow]
  gcongr
  grw [Real.add_one_le_exp (D / _), ← Real.exp_nat_mul, ← Real.exp_one_lt_three]
  rw [Real.exp_le_exp, ← mul_div_assoc, div_le_one p]; simp

variable (K) in
theorem exists_germs [Nonempty μ] [Nonempty A] (T : A → Matrix μ μ (MvPolynomial σ ℤ)) (D : ℕ) (h : ∀ a i j, (T a i j).totalDegree ≤ D) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : Nonempty κ) (g g' : Mat (κ × A) (κ × A)), card κ = 2 * card μ * (card σ * D + D + 1) ^ card σ ∧ g'.comp g = 1 ∧
      (∀ S : Set A, g.comp (signs (Prod.snd ⁻¹' S)) = (signs (Prod.snd ⁻¹' S)).comp g) ∧
      ∀ (z : σ → ℂ) (U : K.Sub A), lag (fun a => (T a).map (aeval z)) U U ≤ 6 * card μ * card A * moved U g := by
  classical
  let N := card σ * D
  have : Nonempty (box σ (N + D)) := ⟨0, by simp [mem_box]⟩
  let G a : Matrix (box σ (N + D) × μ) (box σ (N + D) × μ) ℤ := of fun k l => (T a k.2 l.2 * monomial l.1.1 1).coeff k.1
  have size : card (box σ (N + D) × μ ⊕ box σ (N + D) × μ) = 2 * card μ * (N + D + 1) ^ card σ := by simp [card_box]; ring
  let H a : Matrix (box σ (N + D) × μ ⊕ box σ (N + D) × μ) (box σ (N + D) × μ ⊕ box σ (N + D) × μ) ℤ := fromBlocks 1 0 (G a) 1
  refine ⟨_, inferInstance, inferInstance, labelled H, labelled fun a => fromBlocks 1 0 (-G a) 1, size,
    mat_ext ?_, fun S => mat_ext fun x k => ?_, fun z U => ?_⟩
  · rintro x ⟨k | k, a⟩ <;> simp [labelled, H, Matrix.one_apply, Finset.sum_add_distrib]
  · by_cases s : k.2 ∈ S <;> simp [labelled, s, -sum_sum_type]
  obtain ⟨s, s', e⟩ := exists_taylor z N D
  let S m : Matrix μ (box σ (N + D) × μ ⊕ box σ (N + D) × μ) ℂ := fromCols 0 (of fun i k => if i = k.2 then s m k.1 else 0)
  let S' m : Matrix (box σ (N + D) × μ ⊕ box σ (N + D) × μ) μ ℂ := fromRows (of fun l j => if l.2 = j then s' m l.1 else 0) 0
  have key (m m' : box σ N) a (l : m'.1.degree ≤ m.1.degree) :
      S m' * ((H a).map ((↑) : ℤ → ℂ) * S' m) = if m' = m then (T a).map (aeval z) else 0 := by
    ext i j
    convert e ((T a i j).map (algebraMap ℤ ℂ)) ((Finset.sup_mono (support_map_subset ..)).trans (h a i j)) m m' l using 1
    · simp [S, S', G, H, Matrix.mul_apply, sum_prod_type, coeff_mul_monomial', coeff_map, -Finset.univ_eq_attach]
    · split <;> simp [aeval_def]
  have t := triangular _ (fun a => (T a).map (aeval z)) (·.1.degree) S S' (fun m a => (key m m a le_rfl).trans (ite_eq_left rfl))
    (fun m m' a n l => (key m m' a l).trans (ite_eq_right n)) U U
  rw [lag_eq_card_mul_moved_labelled, size, card_coe, card_box] at t
  have p : 0 ≤ moved U (labelled H) := div_nonneg (exc_nonneg ..) (by positivity)
  have r : (N + D + 1 : ℝ) ^ card σ ≤ 3 * (N + 1) ^ card σ := by simpa [N] using box_ratio (card σ) D
  push_cast at t
  grw [r] at t
  exact le_of_mul_le_mul_left (t.trans_eq (by ring)) (by positivity)

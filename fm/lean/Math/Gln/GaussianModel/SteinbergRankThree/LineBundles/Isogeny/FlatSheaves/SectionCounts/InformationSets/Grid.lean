import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.EntireFunctions
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.TwistLemmas
import Mathlib.Analysis.Matrix.LDL
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers.Counts
open Matrix Filter Topology
open scoped UpperHalfPlane
variable {ι : Type} {τ : ℍ} {Z : Set (ι → ℂ)} {s : ι → ℤ} {u r : ℝ} {P : Matrix ι ι ℝ}

def Fills (τ : ℍ) (Z : Set (ι → ℂ)) (s : ι → ℤ) (u : ℝ) : Prop :=
  ∀ x (α : Type) [Fintype α] (y : α → ℂ), Apart τ y → u ≤ Fintype.card α → (∀ j, (x + fun i => s i * y j) ∈ Z) → x ∈ Z

theorem apart_roots {α : Type} {y : α → ℂ} (h : Apart τ y) {n : ℤ} (z : n ≠ 0) (a : ℂ) :
    Apart τ fun p : α × Fin n.natAbs × Fin n.natAbs => (y p.1 + period τ (p.2.1.1, p.2.2.1) - a) / n := by
  rintro ⟨i, p, q⟩ ⟨j, p', q'⟩ ne ⟨w, e⟩
  have e : y i - y j = period τ (n • w - ((p.1 : ℤ), (q.1 : ℤ)) + ((p'.1 : ℤ), (q'.1 : ℤ))) := by
    rw [map_add, map_sub, map_zsmul, e, zsmul_eq_mul]; field_simp; ring
  obtain rfl : i = j := h.eq (not_not.2 (e ▸ period_mem _))
  rw [sub_self, eq_comm, map_eq_zero_iff _ (period_injective τ)] at e
  have k {p q : Fin n.natAbs} {m : ℤ} (e : n * m - p.1 + q.1 = 0) : p = q := by
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Dvd.intro m rfl : n ∣ n * m) (by omega)
    omega
  exact ne (by rw [k (congrArg Prod.fst e), k (congrArg Prod.snd e)])

theorem mem_of_grid [Finite ι] [DecidableEq ι] [LinearOrder ι] {s : ι → ι → ℤ} {n : ι → ℕ} {y : ∀ i, Fin (n i) → ℂ} {u : ι → ℝ}
    (per : ∀ x ∈ Z, ∀ i p, x + Pi.single i (period τ p) ∈ Z) (t : ∀ i j, i < j → s i j = 0) (z : ∀ i, s i i ≠ 0) (ap : ∀ i, Apart τ (y i))
    (fill : ∀ i, Fills τ Z (s i) (u i)) (l : ∀ i, u i ≤ n i * (s i i : ℝ) ^ 2) (h : ∀ p : ∀ i, Fin (n i), (fun i => y i (p i)) ∈ Z) (x) : x ∈ Z := by
  have last x (k : ∀ i, x i ∉ Set.range (y i) → (∀ j > i, x j ∈ Set.range (y j)) → x ∈ Z) : x ∈ Z := by
    by_cases! a : ∀ i, x i ∈ Set.range (y i)
    · choose p e using a
      simpa [e] using h p
    obtain ⟨i, a, b⟩ := wellFounded_gt.has_min {i | x i ∉ Set.range (y i)} a
    exact k i a fun j l => not_not.1 (b j · l)
  suffices ∀ i x, (∀ j > i, x j ∈ Set.range (y j)) → x ∈ Z from last x fun i _ => this i x
  intro i
  induction i using WellFoundedLT.induction with | _ i ih
  refine fun x k => fill i x _ _ (apart_roots (ap i) (z i) (x i)) (by simpa [← sq] using l i) fun p => ?_
  generalize ((p.2.1.1, p.2.2.1) : ℤ × ℤ) = q
  rw [← sub_add_cancel (x + _) (Pi.single i (period τ q))]
  refine per _ (last _ fun j m => ih j (not_le.1 fun l => m ?_) _) _ _
  obtain rfl | l := l.eq_or_lt
  · exact ⟨p.1, by simp [mul_div_cancel₀, z]⟩
  · simpa [t i j l, l.ne'] using k j l

theorem tendsto_inv_smul_floor_mul (v : ι → ℝ) : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • fun i => (⌊n * v i⌋ : ℝ)) atTop (𝓝 v) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n : ℕ => v i - (n : ℝ)⁻¹)
    (by simpa using tendsto_inv_atTop_nhds_zero_nat.const_sub (v i)) tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with n p <;> dsimp <;> field_simp
  · linarith [Int.sub_one_lt_floor (v i * n)]
  · exact Int.floor_le _

variable [Fintype ι]

def quad (P : Matrix ι ι ℝ) (s : ι → ℤ) : ℝ := (fun i => (s i : ℝ)) ⬝ᵥ P *ᵥ fun i => s i

theorem quad_pos (h : P.PosDef) (z : s ≠ 0) : 0 < quad P s := h.dotProduct_mulVec_pos (x := fun i => s i) (by simpa [funext_iff] using z)

variable [DecidableEq ι]

theorem exists_dual (h : P.PosDef) (z : s ≠ 0) (l : u < quad P⁻¹ s) : ∃ t, s ⬝ᵥ t ≠ 0 ∧ u * quad P t < (s ⬝ᵥ t : ℤ) ^ 2 := by
  have p := quad_pos h.inv z
  set v : ι → ℝ := fun i => s i
  have : ∀ᶠ w in 𝓝 (P⁻¹ *ᵥ v), 0 < v ⬝ᵥ w ∧ u * w ⬝ᵥ P *ᵥ w < (v ⬝ᵥ w) ^ 2 := by
    refine .and ?_ ?_ <;> refine ContinuousAt.eventually_lt (Continuous.continuousAt (by fun_prop)) (Continuous.continuousAt (by fun_prop)) ?_
    · exact p
    rw [mulVec_mulVec, mul_nonsing_inv _ h.det_pos.ne'.isUnit, one_mulVec, dotProduct_comm, sq]
    exact mul_lt_mul_of_pos_right l p
  obtain ⟨n, a, b⟩ := ((tendsto_inv_smul_floor_mul _).eventually this).exists
  have e (t : ι → ℤ) : v ⬝ᵥ (fun i => t i) = (s ⬝ᵥ t : ℤ) := by simp [v, dotProduct]
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, e] at a b
  exact ⟨fun i => ⌊n * (P⁻¹ *ᵥ v) i⌋, fun z => by simp [z] at a, lt_of_mul_lt_mul_left (by unfold quad; linarith) (sq_nonneg (n : ℝ)⁻¹)⟩

theorem exists_pivots [LinearOrder ι] (h : P.PosDef) (l : P.det < r) :
    ∃ s : ι → ι → ℤ, (∀ i j, i < j → s i j = 0) ∧ (∀ i, s i i ≠ 0) ∧ ∏ i, quad P (s i) / (s i i : ℝ) ^ 2 < r := by
  obtain ⟨L, t, z, e⟩ : ∃ L : ι → ι → ℝ, (∀ i j, i < j → L i j = 0) ∧ (∀ i, L i i ≠ 0) ∧ ∏ i, L i ⬝ᵥ P *ᵥ L i / L i i ^ 2 = P.det := by
    let : LocallyFiniteOrderBot ι := .ofIic ι (fun a => {i | i ≤ a}) (by simp)
    have t := LDL.isLowerTriangular_lowerInv h
    have d := det_of_isLowerTriangular _ t
    have z : (LDL.lowerInv h).det ≠ 0 := by convert (@isUnit_det_of_invertible _ _ _ (_) _ _ (LDL.invertibleLowerInv h)).ne_zero
    have e : ∏ i, LDL.lowerInv h i ⬝ᵥ P *ᵥ LDL.lowerInv h i = (LDL.diag h).det := by
      convert (det_diagonal (d := LDL.diagEntries h)).symm using 2
      · simp [LDL.diagEntries, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
      · unfold LDL.diag; congr!
    refine ⟨LDL.lowerInv h, fun i j l => t l, by simpa [d, Finset.prod_ne_zero_iff] using z, ?_⟩
    rw [Finset.prod_div_distrib, Finset.prod_pow, ← d, e, LDL.diag_eq_lowerInv_conj]
    simp; field_simp
  have c i := tendsto_inv_smul_floor_mul (L i)
  have k := tendsto_finsetProd .univ fun i _ => (((by fun_prop : Continuous fun v => v ⬝ᵥ P *ᵥ v).tendsto _).comp (c i)).div
    (((c i).apply_nhds i).pow 2) (pow_ne_zero _ (z i))
  obtain ⟨n, a, b, p⟩ := ((k.eventually_lt_const (e ▸ l)).and ((eventually_all.2 fun i => ((c i).apply_nhds i).eventually_ne (z i)).and
    (eventually_gt_atTop 0))).exists
  refine ⟨fun i j => ⌊n * L i j⌋, fun i j l => by simp [t i j l], fun i z => b i (by simp only [Pi.smul_apply, z]; simp), ?_⟩
  refine (Finset.prod_congr rfl fun i _ => ?_).trans_lt a
  simp only [Pi.div_apply, Function.comp, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, Pi.smul_apply, quad]
  field_simp

theorem exists_information {β : ℕ → Type*} (Z : ∀ b, β b → Set (ι → ℂ)) (h : P.PosDef) (l : P.det < r)
    (per : ∀ b k, ∀ x ∈ Z b k, ∀ i p, x + Pi.single i (period τ p) ∈ Z b k)
    (fill : ∀ s ≠ 0, ∀ u > quad P s, ∀ᶠ b : ℕ in atTop, ∀ k, Fills τ (Z b k) s (u * b)) :
    ∀ᶠ b : ℕ in atTop, ∃ G : Finset (ι → ℂ), G.card ≤ r * b ^ Fintype.card ι ∧ ∀ k a, (∀ x, x - a ∈ G → x ∈ Z b k) → ∀ x, x ∈ Z b k := by
  obtain ⟨_, -⟩ := exists_wellFoundedLT ι
  obtain ⟨s, t, z, l⟩ := exists_pivots h l
  have ne i : s i ≠ 0 := fun e => z i (congrFun e i)
  have sq i : 0 < (s i i : ℝ) ^ 2 := by have := z i; positivity
  obtain ⟨u, l, k⟩ : ∃ u : ι → ℝ, ∏ i, u i < r ∧ ∀ i, quad P (s i) / (s i i : ℝ) ^ 2 < u i := by
    obtain ⟨δ, p, l⟩ := (((by fun_prop : Continuous fun δ => ∏ i, (quad P (s i) / (s i i : ℝ) ^ 2 + δ)).tendsto 0).eventually_lt_const
      (u := r) (by simpa only [add_zero])).exists_gt
    exact ⟨_, l, fun i => lt_add_of_pos_right _ p⟩
  have c := tendsto_finsetProd .univ fun i _ =>
    (tendsto_nat_ceil_mul_div_atTop ((div_pos (quad_pos h (ne i)) (sq i)).trans (k i)).le).comp tendsto_natCast_atTop_atTop
  filter_upwards [c.eventually_lt_const l, eventually_gt_atTop 0, eventually_all.2 fun i => fill _ (ne i) _ ((div_lt_iff₀ (sq i)).1 (k i))] with b c p fill
  choose y ap _ using fun i => exists_apart τ (Fin ⌈u i * b⌉₊) Set.countable_empty
  refine ⟨Fintype.piFinset fun i => .map ⟨y i, (ap i).injective⟩ .univ, ?_, fun k a m => ?_⟩
  · rw [← div_le_iff₀ (by positivity)]
    simpa using c.le
  refine mem_of_grid (per b k) t z (fun i => (ap i).add_const (a i)) (fill · k) (fun i => ?_) fun p => m _ (by simp)
  grw [← Nat.le_ceil, mul_right_comm]

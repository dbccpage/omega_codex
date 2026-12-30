import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.NoncommRing
import Mathlib.LinearAlgebra.Matrix.Kronecker
section
open scoped Matrix Classical
noncomputable section
namespace NonPolarizableAndCovers
namespace NilpotentSkewForm
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

def nilpotentSkewForm₂ (N : V →ₗ[K] V) (f : Module.Dual K V) (m : ℕ) : LinearMap.BilinForm K V :=
  ∑ i ∈ Finset.range m, ((-1 : K) ^ i) • (f.comp (N ^ i)).smulRight (f.comp (N ^ (m - 1 - i)))

theorem nilpotentSkewForm_apply (N : V →ₗ[K] V) (f : Module.Dual K V) (m : ℕ) (x y : V) :
    nilpotentSkewForm₂ N f m x y = ∑ i ∈ Finset.range m, (-1 : K) ^ i * (f ((N ^ i) x) * f ((N ^ (m - 1 - i)) y)) := by
  simp [nilpotentSkewForm₂, LinearMap.sum_apply, mul_comm]

theorem pow_apply_succ (N : V →ₗ[K] V) (i : ℕ) (x : V) : (N ^ i) (N x) = (N ^ (i + 1)) x := by
  rw [pow_succ]; rfl

theorem nilpotentSkewForm_skew (N : V →ₗ[K] V) (f : Module.Dual K V) (m : ℕ) (hm : N ^ m = 0) (x y : V) :
    nilpotentSkewForm₂ N f m (N x) y = -nilpotentSkewForm₂ N f m x (N y) := by
  rw [nilpotentSkewForm_apply, nilpotentSkewForm_apply, eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
  rcases m with _ | k
  · simp
  rw [Finset.sum_add_distrib, Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [pow_apply_succ, hm, LinearMap.zero_apply, map_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel,
    Nat.sub_zero, pow_zero]
  have e : ∀ i ∈ Finset.range k, (-1 : K) ^ (i + 1) * (f ((N ^ (i + 1)) x) * f ((N ^ (k - (i + 1) + 1)) y)) =
      -((-1 : K) ^ i * (f ((N ^ (i + 1)) x) * f ((N ^ (k - i)) y))) := by
    intro i hi
    have : k - (i + 1) + 1 = k - i := by have := Finset.mem_range.1 hi; omega
    rw [this, pow_succ]; ring
  rw [Finset.sum_congr rfl e, Finset.sum_neg_distrib, add_neg_cancel]

theorem pow_pow_apply (N : V →ₗ[K] V) (a b : ℕ) (x : V) : (N ^ a) ((N ^ b) x) = (N ^ (a + b)) x := by
  rw [pow_add]; rfl

section chain
variable (N : V →ₗ[K] V) (f : Module.Dual K V) (m : ℕ) (v : V)

def iterateFunctionals : V →ₗ[K] Fin m → K := LinearMap.pi fun k : Fin m => f.comp (N ^ (k : ℕ))

def iterateKernel : Submodule K V := LinearMap.ker (iterateFunctionals N f m)

def chainC : Submodule K V := Submodule.span K (Set.range fun i : Fin m => (N ^ (i : ℕ)) v)

theorem mem_iterateKernel {x : V} : x ∈ iterateKernel N f m ↔ ∀ k : Fin m, f ((N ^ (k : ℕ)) x) = 0 := by
  simp [iterateKernel, iterateFunctionals, funext_iff]

variable {N f m v}

theorem coef_zero (hm : N ^ m = 0) (hf : f ((N ^ (m - 1)) v) ≠ 0) (c : Fin m → K)
    (h : ∀ k : Fin m, f ((N ^ (k : ℕ)) (∑ i, c i • (N ^ (i : ℕ)) v)) = 0) : c = 0 := by
  by_contra hc
  have hne : (Finset.univ.filter fun i => c i ≠ 0).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
    exact ⟨i, by simpa using hi⟩
  set i0 := (Finset.univ.filter fun i => c i ≠ 0).min' hne
  have hi0 : c i0 ≠ 0 := by
    have := Finset.min'_mem _ hne
    simpa using this
  have hmin : ∀ j : Fin m, j < i0 → c j = 0 := by
    intro j hj
    by_contra hcj
    have := Finset.min'_le (Finset.univ.filter fun i => c i ≠ 0) j (by simpa using hcj)
    exact absurd hj (not_lt.2 this)
  have hk : m - 1 - (i0 : ℕ) < m := by have := i0.2; omega
  have := h ⟨m - 1 - i0, hk⟩
  simp only [map_sum, map_smul, pow_pow_apply, smul_eq_mul] at this
  rw [Finset.sum_eq_single i0] at this
  · have e : m - 1 - (i0 : ℕ) + i0 = m - 1 := by have := i0.2; omega
    rw [e] at this
    exact mul_ne_zero hi0 hf this
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hj | hj
    · rw [hmin j hj, zero_mul]
    · have : m ≤ m - 1 - (i0 : ℕ) + j := by
        have := j.2; have : (i0 : ℕ) < j := hj; omega
      rw [pow_eq_zero_of_le this hm, LinearMap.zero_apply, map_zero, mul_zero]
  · simp

theorem chain_inf_iterateKernel (hm : N ^ m = 0) (hf : f ((N ^ (m - 1)) v) ≠ 0) : chainC N m v ⊓ iterateKernel N f m = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨hxC, hxW⟩ := Submodule.mem_inf.1 hx
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hxC
  have := coef_zero hm hf c ((mem_iterateKernel N f m).1 hxW)
  simp [this]

theorem linearIndependent_pow_apply (hm : N ^ m = 0) (hf : f ((N ^ (m - 1)) v) ≠ 0) :
    LinearIndependent K fun i : Fin m => (N ^ (i : ℕ)) v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have := coef_zero hm hf c (fun k => by rw [hc]; simp)
  simp [this]

theorem finrank_chain (hm : N ^ m = 0) (hf : f ((N ^ (m - 1)) v) ≠ 0) : Module.finrank K (chainC N m v) = m := by
  rw [chainC, finrank_span_eq_card (linearIndependent_pow_apply hm hf), Fintype.card_fin]

theorem finrank_le_add_finrank_iterateKernel [FiniteDimensional K V] : Module.finrank K V ≤ m + Module.finrank K (iterateKernel N f m) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (iterateFunctionals N f m)
  have h2 : Module.finrank K (LinearMap.range (iterateFunctionals N f m)) ≤ m := by
    have := Submodule.finrank_le (LinearMap.range (iterateFunctionals N f m))
    simpa using this
  rw [iterateKernel]; omega

theorem isCompl_iterateKernel_chain [FiniteDimensional K V] (hm : N ^ m = 0) (hf : f ((N ^ (m - 1)) v) ≠ 0) :
    IsCompl (iterateKernel N f m) (chainC N m v) := by
  have hd := chain_inf_iterateKernel hm hf
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, inf_comm, hd]
  · rw [codisjoint_iff]
    apply Submodule.eq_top_of_finrank_eq
    have e := Submodule.finrank_sup_add_finrank_inf_eq (iterateKernel N f m) (chainC N m v)
    rw [inf_comm, hd, finrank_bot, add_zero, finrank_chain hm hf] at e
    have := finrank_le_add_finrank_iterateKernel (N := N) (f := f) (m := m)
    have := Submodule.finrank_le (iterateKernel N f m ⊔ chainC N m v)
    omega

theorem iterateKernel_stable (hm : N ^ m = 0) {x : V} (hx : x ∈ iterateKernel N f m) : N x ∈ iterateKernel N f m := by
  rw [mem_iterateKernel] at hx ⊢
  intro k
  rw [pow_apply_succ]
  by_cases h : (k : ℕ) + 1 < m
  · exact hx ⟨k + 1, h⟩
  · rw [pow_eq_zero_of_le (by omega) hm]; simp

theorem chain_stable (hm : N ^ m = 0) {x : V} (hx : x ∈ chainC N m v) : N x ∈ chainC N m v := by
  refine Submodule.span_induction (p := fun x _ => N x ∈ chainC N m v) ?_ (by simp) (fun a b _ _ ha hb => by
    rw [map_add]; exact add_mem ha hb) (fun a x _ hx => by rw [map_smul]; exact Submodule.smul_mem _ _ hx) hx
  rintro _ ⟨i, rfl⟩
  have e : N ((N ^ (i : ℕ)) v) = (N ^ ((i : ℕ) + 1)) v := by rw [pow_succ']; rfl
  show N ((N ^ (i : ℕ)) v) ∈ _
  rw [e]
  by_cases h : (i : ℕ) + 1 < m
  · exact Submodule.subset_span ⟨⟨i + 1, h⟩, rfl⟩
  · rw [pow_eq_zero_of_le (by omega) hm]; simp

theorem rad_right {y : V} (hy : y ∈ iterateKernel N f m) (x : V) : nilpotentSkewForm₂ N f m x y = 0 := by
  rw [nilpotentSkewForm_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  have := (mem_iterateKernel N f m).1 hy ⟨m - 1 - i, by have := Finset.mem_range.1 hi; omega⟩
  simp only at this
  rw [this, mul_zero, mul_zero]

theorem rad_left (hm : N ^ m = 0) (hf : f ((N ^ (m - 1)) v) ≠ 0) {x : V} (h : ∀ y, nilpotentSkewForm₂ N f m x y = 0) :
    x ∈ iterateKernel N f m := by
  rw [mem_iterateKernel]
  by_contra hc
  push Not at hc
  have hne : ((Finset.range m).filter fun k => f ((N ^ k) x) ≠ 0).Nonempty := by
    obtain ⟨k, hk⟩ := hc
    exact ⟨k, by simp [hk]⟩
  set k0 := ((Finset.range m).filter fun k => f ((N ^ k) x) ≠ 0).max' hne
  have hk0 := Finset.max'_mem _ hne
  simp only [Finset.mem_filter, Finset.mem_range] at hk0
  have hmax : ∀ i, i < m → k0 < i → f ((N ^ i) x) = 0 := by
    intro i hi hki
    by_contra hne'
    have := Finset.le_max' ((Finset.range m).filter fun k => f ((N ^ k) x) ≠ 0) i (by simp [hi, hne'])
    omega
  have := h ((N ^ k0) v)
  rw [nilpotentSkewForm_apply] at this
  simp only [pow_pow_apply] at this
  rw [Finset.sum_eq_single k0] at this
  · have e : m - 1 - k0 + k0 = m - 1 := by omega
    rw [e] at this
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero hk0.2 hf) this
  · intro i hi hik
    have hi := Finset.mem_range.1 hi
    rcases lt_or_gt_of_ne hik with hlt | hgt
    · rw [pow_eq_zero_of_le (by omega : m ≤ m - 1 - i + k0) hm]; simp
    · rw [hmax i hi hgt]; simp
  · intro h'; exact absurd (Finset.mem_range.2 hk0.1) h'

end chain

theorem proj_comm {W C : Submodule K V} (hc : IsCompl W C) (N : V →ₗ[K] V) (hW : ∀ x ∈ W, N x ∈ W)
    (hC : ∀ x ∈ C, N x ∈ C) (x : V) :
    Submodule.projectionOnto W C hc (N x) = N.restrict hW (Submodule.projectionOnto W C hc x) := by
  set π := Submodule.projectionOnto W C hc
  have h1 : x - (π x : V) ∈ C := by
    rw [← Submodule.projectionOnto_apply_eq_zero_iff hc, map_sub, Submodule.projectionOnto_apply_left, sub_self]
  have h2 : N x = N (π x) + N (x - π x) := by rw [← map_add, add_sub_cancel]
  rw [h2, map_add, (Submodule.projectionOnto_apply_eq_zero_iff hc).2 (hC _ h1), add_zero]
  have := Submodule.projectionOnto_apply_left hc ⟨N (π x), hW _ (π x).2⟩
  rw [this]; rfl

theorem restrict_pow_coe {W : Submodule K V} (N : V →ₗ[K] V) (hW : ∀ x ∈ W, N x ∈ W) (k : ℕ) (x : W) :
    (((N.restrict hW) ^ k) x : V) = (N ^ k) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ']
    show ((N.restrict hW) (((N.restrict hW) ^ k) x) : V) = N ((N ^ k) x)
    rw [LinearMap.restrict_apply, ← ih]

theorem skew_exists : ∀ (d : ℕ) (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
    Module.finrank K V = d → ∀ N : V →ₗ[K] V, IsNilpotent N →
    ∃ B : LinearMap.BilinForm K V, (∀ x, (∀ y, B x y = 0) → x = 0) ∧ ∀ x y, B (N x) y = -B x (N y) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d IH =>
  intro V _ _ _ hd N hN
  by_cases h0 : Subsingleton V
  · exact ⟨0, fun x _ => Subsingleton.elim _ _, fun _ _ => by simp⟩
  rw [not_subsingleton_iff_nontrivial] at h0
  classical
  let m := Nat.find hN
  have hm : N ^ m = 0 := Nat.find_spec hN
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, pow_zero] at hm
    exact one_ne_zero hm
  have hm1 : N ^ (m - 1) ≠ 0 := Nat.find_min hN (by omega)
  obtain ⟨v, hv⟩ : ∃ v, (N ^ (m - 1)) v ≠ 0 := by
    by_contra h; push Not at h; exact hm1 (LinearMap.ext h)
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual K V, f ((N ^ (m - 1)) v) ≠ 0 := by
    by_contra h; push Not at h; exact hv ((Module.forall_dual_apply_eq_zero_iff K _).1 h)
  have hc := isCompl_iterateKernel_chain hm hf
  set W := iterateKernel N f m
  have hW : ∀ x ∈ W, N x ∈ W := fun x hx => iterateKernel_stable hm hx
  have hC : ∀ x ∈ chainC N m v, N x ∈ chainC N m v := fun x hx => chain_stable hm hx
  have hdim : Module.finrank K W < d := by
    have := Submodule.finrank_add_eq_of_isCompl hc
    rw [finrank_chain hm hf] at this
    omega
  have hNW : IsNilpotent (N.restrict hW) := by
    refine ⟨m, LinearMap.ext fun x => Subtype.ext ?_⟩
    rw [restrict_pow_coe, hm]; rfl
  obtain ⟨BW, hBW, hsk⟩ := IH _ hdim W rfl _ hNW
  set π := Submodule.projectionOnto W (chainC N m v) hc
  refine ⟨nilpotentSkewForm₂ N f m + BW.compl₁₂ π π, fun x hx => ?_, fun x y => ?_⟩
  · have hπ : π x = 0 := by
      refine hBW _ fun w => ?_
      have := hx w
      simp only [LinearMap.add_apply, LinearMap.compl₁₂_apply, rad_right w.2, zero_add] at this
      rwa [show π (w : V) = w from Submodule.projectionOnto_apply_left hc w] at this
    have hxW : x ∈ W := rad_left hm hf fun y => by
      have := hx y
      simpa [hπ] using this
    have := Submodule.projectionOnto_apply_left hc ⟨x, hxW⟩
    rw [hπ] at this
    exact congrArg Subtype.val this.symm
  · simp only [LinearMap.add_apply, LinearMap.compl₁₂_apply, nilpotentSkewForm_skew N f m hm]
    have e1 : π (N x) = N.restrict hW (π x) := proj_comm hc N hW hC x
    have e2 : π (N y) = N.restrict hW (π y) := proj_comm hc N hW hC y
    rw [e1, e2, hsk]; ring

theorem nilpotent_conj_neg_transpose {n : ℕ} (N : Matrix (Fin n) (Fin n) K) (hN : IsNilpotent N) :
    ∃ Y : GL (Fin n) K, -Nᵀ * Y.val = Y.val * N := by
  have hL : IsNilpotent (Matrix.toLin' N) := by
    obtain ⟨k, hk⟩ := hN
    refine ⟨k, ?_⟩
    have := congrArg (Matrix.toLinAlgEquiv' (R := K) (n := Fin n)) hk
    rwa [map_pow, map_zero] at this
  obtain ⟨B, hB, hsk⟩ := skew_exists _ (Fin n → K) rfl (Matrix.toLin' N) hL
  set Y := LinearMap.toMatrix₂' K B
  have hY : -Nᵀ * Y = Y * N := by
    have e : B.compl₁₂ (Matrix.toLin' N) LinearMap.id + B.compl₁₂ LinearMap.id (Matrix.toLin' N) = 0 := by
      refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
      simp only [LinearMap.compl₁₂_apply, LinearMap.add_apply, LinearMap.zero_apply, LinearMap.id_apply, hsk,
        neg_add_cancel]
    have := congrArg (LinearMap.toMatrix₂' K) e
    rw [map_add, map_zero, LinearMap.toMatrix₂'_compl₁₂, LinearMap.toMatrix₂'_compl₁₂, LinearMap.toMatrix'_toLin',
      LinearMap.toMatrix'_id, Matrix.mul_one, Matrix.transpose_one, Matrix.one_mul] at this
    rw [Matrix.neg_mul, neg_eq_iff_add_eq_zero, this]
  have hdet : IsUnit Y.det := by
    refine isUnit_iff_ne_zero.2 fun h0 => ?_
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    refine hv (hB v fun y => ?_)
    rw [← Matrix.toLinearMap₂'_toMatrix' (R := K) B, Matrix.toLinearMap₂'_apply', Matrix.dotProduct_mulVec, hv0,
      zero_dotProduct]
  exact ⟨⟨Y, Y⁻¹, Matrix.mul_nonsing_inv _ hdet, Matrix.nonsing_inv_mul _ hdet⟩, hY⟩

end NilpotentSkewForm
end NonPolarizableAndCovers
end
end
section
open scoped Matrix Classical
open Matrix
noncomputable section
namespace NonPolarizableAndCovers.MatrixSubspaceDichotomy
variable {C : Type*} [Field C] {n m : ℕ}

theorem sum_smul_single (Z : Matrix (Fin n) (Fin m) C) : ∑ i, ∑ k, Z i k • single i k (1 : C) = Z := by
  conv_rhs => rw [matrix_eq_sum_single Z]
  simp only [smul_single, smul_eq_mul, mul_one]

theorem sum_smul_single_t (Z : Matrix (Fin n) (Fin n) C) : ∑ i, ∑ k, Z i k • single k i (1 : C) = Zᵀ := by
  conv_rhs => rw [matrix_eq_sum_single Z]
  simp only [transpose_sum, transpose_single, smul_single, smul_eq_mul, mul_one]

theorem exists_ne {Z : Matrix (Fin n) (Fin m) C} (h : Z ≠ 0) : ∃ i k, Z i k ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h (ext hc)

theorem tens_full (S : Submodule C (Matrix (Fin n) (Fin m) C))
    (hrow : ∀ u v, u ≠ v → ∀ Z ∈ S, single v u (1 : C) * Z ∈ S) (hcol : ∀ u v, u ≠ v → ∀ Z ∈ S, Z * single u v (1 : C) ∈ S)
    (hproj : ∀ Z ∈ S, ∀ i k, Z i k • single i k (1 : C) ∈ S) : S = ⊥ ∨ S = ⊤ := by
  by_cases h0 : ∀ Z ∈ S, Z = 0
  · exact Or.inl (eq_bot_iff.2 fun Z hZ => (Submodule.mem_bot C).2 (h0 Z hZ))
  push Not at h0
  obtain ⟨Z, hZ, hne⟩ := h0
  obtain ⟨i, k, hik⟩ := exists_ne hne
  have h1 : single i k (1 : C) ∈ S := by
    have := S.smul_mem (Z i k)⁻¹ (hproj Z hZ i k)
    rwa [smul_smul, inv_mul_cancel₀ hik, one_smul] at this
  have h2 : ∀ i', single i' k (1 : C) ∈ S := fun i' => by
    by_cases e : i = i'
    · exact e ▸ h1
    · have := hrow i i' e _ h1
      rwa [single_mul_single_same, mul_one] at this
  have h3 : ∀ i' k', single i' k' (1 : C) ∈ S := fun i' k' => by
    by_cases e : k = k'
    · exact e ▸ h2 i'
    · have := hcol k k' e _ (h2 i')
      rwa [single_mul_single_same, mul_one] at this
  refine Or.inr (eq_top_iff.2 fun Y _ => ?_)
  rw [← sum_smul_single Y]
  exact S.sum_mem fun i' _ => S.sum_mem fun k' _ => S.smul_mem _ (h3 i' k')

def sB (i k : Fin n) : Matrix (Fin n) (Fin n) C := single i k 1 + single k i 1
def aB (i k : Fin n) : Matrix (Fin n) (Fin n) C := single i k 1 - single k i 1

theorem sym_move (S : Submodule C (Matrix (Fin n) (Fin n) C))
    (hmove : ∀ u v, u ≠ v → ∀ Z ∈ S, single v u (1 : C) * Z + Z * single u v 1 ∈ S) [CharZero C]
    {u v k : Fin n} (huv : u ≠ v) (h : (sB u k : Matrix (Fin n) (Fin n) C) ∈ S) : (sB v k : Matrix (Fin n) (Fin n) C) ∈ S := by
  have hm := hmove u v huv _ h
  unfold sB at hm ⊢
  by_cases hku : k = u
  · subst hku
    rw [Matrix.mul_add, Matrix.add_mul, single_mul_single_same, single_mul_single_same, mul_one,
      show single v k (1 : C) + single v k 1 + (single k v 1 + single k v 1) = (2 : C) • (single v k 1 + single k v 1) by
        rw [two_smul]; abel] at hm
    have := S.smul_mem (2 : C)⁻¹ hm
    rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at this
  · rw [Matrix.mul_add, Matrix.add_mul, single_mul_single_same, single_mul_single_same, mul_one,
      single_mul_single_of_ne (h := Ne.symm hku), single_mul_single_of_ne (h := hku), add_zero, zero_add] at hm
    exact hm

theorem sB_symm (i k : Fin n) : (sB i k : Matrix (Fin n) (Fin n) C) = sB k i := add_comm _ _

theorem sym_full [CharZero C] (S : Submodule C (Matrix (Fin n) (Fin n) C))
    (hmove : ∀ u v, u ≠ v → ∀ Z ∈ S, single v u (1 : C) * Z + Z * single u v 1 ∈ S)
    (hproj : ∀ Z ∈ S, ∀ i k, Z i k ≠ 0 → (sB i k : Matrix (Fin n) (Fin n) C) ∈ S) :
    S = ⊥ ∨ ∀ Z : Matrix (Fin n) (Fin n) C, Zᵀ = Z → Z ∈ S := by
  by_cases h0 : ∀ Z ∈ S, Z = 0
  · exact Or.inl (eq_bot_iff.2 fun Z hZ => (Submodule.mem_bot C).2 (h0 Z hZ))
  push Not at h0
  obtain ⟨Z, hZ, hne⟩ := h0
  obtain ⟨i, k, hik⟩ := exists_ne hne
  have h1 := hproj Z hZ i k hik
  have h2 : ∀ i', (sB i' k : Matrix (Fin n) (Fin n) C) ∈ S := fun i' => by
    by_cases e : i = i'
    · exact e ▸ h1
    · exact sym_move S hmove e h1
  have h3 : ∀ i' k', (sB i' k' : Matrix (Fin n) (Fin n) C) ∈ S := fun i' k' => by
    rw [sB_symm]
    by_cases e : k = k'
    · rw [← e, sB_symm]; exact h2 i'
    · exact sym_move S hmove e (by rw [sB_symm]; exact h2 i')
  refine Or.inr fun Y hY => ?_
  have e : ∑ i, ∑ k, Y i k • (sB i k : Matrix (Fin n) (Fin n) C) = (2 : C) • Y := by
    simp only [sB, smul_add, Finset.sum_add_distrib, sum_smul_single, sum_smul_single_t, hY, two_smul]
  have : (2 : C) • Y ∈ S := e ▸ S.sum_mem fun i' _ => S.sum_mem fun k' _ => S.smul_mem _ (h3 i' k')
  have := S.smul_mem (2 : C)⁻¹ this
  rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at this

theorem alt_move (S : Submodule C (Matrix (Fin n) (Fin n) C))
    (hmove : ∀ u v, u ≠ v → ∀ Z ∈ S, single v u (1 : C) * Z + Z * single u v 1 ∈ S)
    {u v k : Fin n} (huv : u ≠ v) (hku : k ≠ u) (h : (aB u k : Matrix (Fin n) (Fin n) C) ∈ S) :
    (aB v k : Matrix (Fin n) (Fin n) C) ∈ S := by
  have hm := hmove u v huv _ h
  unfold aB at hm ⊢
  rw [Matrix.mul_sub, Matrix.sub_mul, single_mul_single_same, single_mul_single_same, mul_one,
    single_mul_single_of_ne (h := Ne.symm hku), single_mul_single_of_ne (h := hku), sub_zero, zero_sub,
    ← sub_eq_add_neg] at hm
  exact hm

theorem aB_anti (i k : Fin n) : (aB i k : Matrix (Fin n) (Fin n) C) = -aB k i := by unfold aB; abel

theorem aB_neg_mem (S : Submodule C (Matrix (Fin n) (Fin n) C)) {i k : Fin n}
    (h : (aB k i : Matrix (Fin n) (Fin n) C) ∈ S) : (aB i k : Matrix (Fin n) (Fin n) C) ∈ S := by
  rw [aB_anti]; exact S.neg_mem h

theorem alt_full [CharZero C] (S : Submodule C (Matrix (Fin n) (Fin n) C))
    (hmove : ∀ u v, u ≠ v → ∀ Z ∈ S, single v u (1 : C) * Z + Z * single u v 1 ∈ S)
    (hproj : ∀ Z ∈ S, ∀ i k, Z i k ≠ 0 → (aB i k : Matrix (Fin n) (Fin n) C) ∈ S)
    (halt : ∀ Z ∈ S, Zᵀ = -Z) :
    S = ⊥ ∨ ∀ Z : Matrix (Fin n) (Fin n) C, Zᵀ = -Z → Z ∈ S := by
  by_cases h0 : ∀ Z ∈ S, Z = 0
  · exact Or.inl (eq_bot_iff.2 fun Z hZ => (Submodule.mem_bot C).2 (h0 Z hZ))
  push Not at h0
  obtain ⟨Z, hZ, hne⟩ := h0
  obtain ⟨i, k, hik⟩ := exists_ne hne
  have hik' : i ≠ k := by
    rintro rfl
    have := congrFun (congrFun (halt Z hZ) i) i
    simp only [transpose_apply, Matrix.neg_apply] at this
    exact hik (by linear_combination this / 2)
  have h1 := hproj Z hZ i k hik
  have all : ∀ i' k', i' ≠ k' → (aB i' k' : Matrix (Fin n) (Fin n) C) ∈ S := by
    intro i' k' hne'
    by_cases hi'k : i' = k
    · subst hi'k
      by_cases e : k' = i
      · subst e; exact aB_neg_mem S h1
      · exact aB_neg_mem S (alt_move S hmove (Ne.symm e) (Ne.symm hik') h1)
    · have h2 : (aB i' k : Matrix (Fin n) (Fin n) C) ∈ S := by
        by_cases e : i = i'
        · exact e ▸ h1
        · exact alt_move S hmove e hik'.symm h1
      by_cases e : k = k'
      · exact e ▸ h2
      · exact aB_neg_mem S (alt_move S hmove e hi'k (aB_neg_mem S h2))
  have all' : ∀ i' k', (aB i' k' : Matrix (Fin n) (Fin n) C) ∈ S := fun i' k' => by
    by_cases e : i' = k'
    · subst e; rw [show (aB i' i' : Matrix (Fin n) (Fin n) C) = 0 by unfold aB; exact sub_self _]; exact S.zero_mem
    · exact all i' k' e
  refine Or.inr fun Y hY => ?_
  have e : ∑ i, ∑ k, Y i k • (aB i k : Matrix (Fin n) (Fin n) C) = (2 : C) • Y := by
    simp only [aB, smul_sub, Finset.sum_sub_distrib, sum_smul_single, sum_smul_single_t, hY, two_smul, sub_neg_eq_add]
  have : (2 : C) • Y ∈ S := e ▸ S.sum_mem fun i' _ => S.sum_mem fun k' _ => S.smul_mem _ (all' i' k')
  have := S.smul_mem (2 : C)⁻¹ this
  rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at this

end NonPolarizableAndCovers.MatrixSubspaceDichotomy
end
end
section
open scoped Matrix Classical
noncomputable section
namespace NonPolarizableAndCovers.StablePartDecomposition
variable {C : Type*} [Field C]

theorem coord_part {V I J : Type*} [AddCommGroup V] [Module C V] [Fintype I] [DecidableEq I]
    (π : I → V →ₗ[C] C) (e : I → V) (W S : Submodule C V) (hSW : S ≤ W) (he : ∀ v, e v ∈ W)
    (hπe : ∀ v u, π v (e u) = if v = u then 1 else 0) (hdet : ∀ x ∈ W, (∀ v, π v x = 0) → x = 0)
    (f : J → V → V) (h : J → I → C → C) (h0 : ∀ j v, h j v 0 = 0)
    (hf : ∀ j, ∀ x ∈ S, f j x ∈ S) (hfπ : ∀ j, ∀ x ∈ S, ∀ v, π v (f j x) = h j v (π v x)) (w : I)
    (sep : ∀ w', w' ≠ w → ∀ z : C, z ≠ 0 → ∃ j, h j w z ≠ h j w' 1 * z) :
    ∀ c ∈ S, π w c • e w ∈ S := by
  suffices H : ∀ N : ℕ, ∀ c ∈ S, (Finset.univ.filter fun v => π v c ≠ 0).card ≤ N → π w c • e w ∈ S from
    fun c hc => H _ c hc le_rfl
  intro N
  induction N with
  | zero =>
    intro c hc hN
    have : π w c = 0 := by
      by_contra hw
      have h1 : w ∈ Finset.univ.filter fun v => π v c ≠ 0 := by simp [hw]
      have := Finset.card_pos.2 ⟨w, h1⟩; omega
    rw [this, zero_smul]; exact S.zero_mem
  | succ N ih =>
    intro c hc hN
    by_cases hw : π w c = 0
    · rw [hw, zero_smul]; exact S.zero_mem
    by_cases hall : ∀ v, v ≠ w → π v c = 0
    · have : π w c • e w = c := by
        have hd := hdet (π w c • e w - c) (W.sub_mem (W.smul_mem _ (he w)) (hSW hc)) fun v => by
          rw [map_sub, map_smul, hπe, smul_eq_mul]
          by_cases hv : v = w
          · subst hv; simp
          · simp [hv, hall v hv]
        exact sub_eq_zero.1 hd
      rw [this]; exact hc
    push Not at hall
    obtain ⟨w', hw'w, hcw'⟩ := hall
    have hc'S : (π w' c)⁻¹ • c ∈ S := S.smul_mem _ hc
    have h1 : π w' ((π w' c)⁻¹ • c) = 1 := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hcw']
    have hz : π w ((π w' c)⁻¹ • c) ≠ 0 := by
      rw [map_smul, smul_eq_mul]; exact mul_ne_zero (inv_ne_zero hcw') hw
    obtain ⟨j, hj⟩ := sep w' hw'w _ hz
    set c' := (π w' c)⁻¹ • c with hc'
    set d : V := f j c' - h j w' 1 • c' with hd
    have hdS : d ∈ S := S.sub_mem (hf j c' hc'S) (S.smul_mem _ hc'S)
    have hdπ : ∀ v, π v d = h j v (π v c') - h j w' 1 * π v c' := fun v => by
      rw [hd, map_sub, map_smul, hfπ j c' hc'S, smul_eq_mul]
    have hsupp : (Finset.univ.filter fun v => π v d ≠ 0) ⊆ (Finset.univ.filter fun v => π v c ≠ 0).erase w' := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hv ⊢
      refine ⟨fun e => hv (by subst e; rw [hdπ, h1, mul_one, sub_self]), fun hcv => hv ?_⟩
      rw [hdπ, hc', map_smul, hcv, smul_zero, h0, mul_zero, sub_zero]
    have hcard : (Finset.univ.filter fun v => π v d ≠ 0).card ≤ N := by
      have := Finset.card_le_card hsupp
      rw [Finset.card_erase_of_mem (by simp [hcw'])] at this; omega
    have hdw : π w d ≠ 0 := by rw [hdπ]; exact sub_ne_zero.2 hj
    have e1 : e w ∈ S := by
      have := S.smul_mem (π w d)⁻¹ (ih d hdS hcard)
      rwa [smul_smul, inv_mul_cancel₀ hdw, one_smul] at this
    exact S.smul_mem _ e1

theorem decomp {V I : Type*} [AddCommGroup V] [Module C V] [Fintype I] [DecidableEq I]
    (π : I → V →ₗ[C] C) (e : I → V) (W : Submodule C V) (he : ∀ v, e v ∈ W)
    (hπe : ∀ v u, π v (e u) = if v = u then 1 else 0) (hdet : ∀ x ∈ W, (∀ v, π v x = 0) → x = 0)
    {x : V} (hx : x ∈ W) : x = ∑ w, π w x • e w := by
  refine (sub_eq_zero.1 (hdet _ (W.sub_mem hx (W.sum_mem fun w _ => W.smul_mem _ (he w))) fun v => ?_))
  rw [map_sub, map_sum]
  simp only [map_smul, hπe, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    sub_self]

theorem stable_of_parts {V I : Type*} [AddCommGroup V] [Module C V] [Fintype I] [DecidableEq I]
    (π : I → V →ₗ[C] C) (e : I → V) (W S : Submodule C V) (hSW : S ≤ W) (he : ∀ v, e v ∈ W)
    (hπe : ∀ v u, π v (e u) = if v = u then 1 else 0) (hdet : ∀ x ∈ W, (∀ v, π v x = 0) → x = 0)
    (hpart : ∀ x ∈ S, ∀ w, π w x • e w ∈ S) (F : V →ₗ[C] V) (l : I → C) (hF : ∀ w, F (e w) = l w • e w) :
    ∀ x ∈ S, F x ∈ S := by
  intro x hx
  rw [decomp π e W he hπe hdet (hSW hx), map_sum]
  refine S.sum_mem fun w _ => ?_
  rw [map_smul, hF, smul_comm]
  exact S.smul_mem _ (hpart x hx w)

end NonPolarizableAndCovers.StablePartDecomposition
end
end
section
open scoped Matrix Classical
open Matrix
noncomputable section
namespace NonPolarizableAndCovers.DifferenceEntryParts
open NonPolarizableAndCovers.StablePartDecomposition
variable {C : Type*} [Field C] {n : ℕ}

def InjectiveDistinctDifferences (a : Fin n → C) : Prop :=
  Function.Injective a ∧ ∀ i k i' k' : Fin n, i ≠ k → a i - a k = a i' - a k' → i = i' ∧ k = k'

def squareEntryLinearMap (q : Fin n × Fin n) : Matrix (Fin n) (Fin n) C →ₗ[C] C where
  toFun M := M q.1 q.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem single_ent (v q : Fin n × Fin n) : squareEntryLinearMap v (single q.1 q.2 (1 : C)) = if v = q then 1 else 0 := by
  change single q.1 q.2 (1 : C) v.1 v.2 = _
  by_cases h : v = q
  · subst h; simp
  · rw [if_neg h, single_apply_of_ne]
    rintro ⟨h1, h2⟩; exact h (Prod.ext h1.symm h2.symm)

theorem interp (𝔥 : Submodule C (Matrix (Fin n) (Fin n) C)) (hbr : ∀ x ∈ 𝔥, ∀ y ∈ 𝔥, x * y - y * x ∈ 𝔥)
    {a : Fin n → C} (ha : InjectiveDistinctDifferences a) (hθ : diagonal a ∈ 𝔥) {x : Matrix (Fin n) (Fin n) C} (hx : x ∈ 𝔥) {u v : Fin n}
    (huv : u ≠ v) (hne : x v u ≠ 0) : single v u (1 : C) ∈ 𝔥 := by
  have key := coord_part (C := C) (J := Unit) squareEntryLinearMap (fun q => single q.1 q.2 1) ⊤ 𝔥 le_top (fun _ => trivial)
    single_ent (fun y _ hy => by ext i k; exact hy (i, k)) (fun _ y => diagonal a * y - y * diagonal a)
    (fun _ q z => (a q.1 - a q.2) * z) (fun _ _ => mul_zero _) (fun _ y hy => hbr _ hθ _ hy)
    (fun _ y _ q => by
      change (diagonal a * y - y * diagonal a) q.1 q.2 = _
      rw [_root_.Matrix.sub_apply, diagonal_mul, mul_diagonal]
      change _ = (a q.1 - a q.2) * y q.1 q.2
      ring) (v, u)
    (fun w' hw' z hz => ⟨(), fun e => by
      have e2 : a v - a u = a w'.1 - a w'.2 := by
        exact mul_right_cancel₀ hz (e.trans (by rw [mul_one]))
      obtain ⟨h1, h2⟩ := ha.2 v u w'.1 w'.2 (Ne.symm huv) e2
      exact hw' (Prod.ext h1.symm h2.symm)⟩) x hx
  have := 𝔥.smul_mem (x v u)⁻¹ key
  rwa [smul_smul, show (x v u)⁻¹ * squareEntryLinearMap (v, u) x = 1 from inv_mul_cancel₀ hne, one_smul] at this

def supportedVectors (R : Set (Fin n)) : Submodule C (Fin n → C) where
  carrier := {y | ∀ k, k ∉ R → y k = 0}
  add_mem' {x y} hx hy k hk := by simp [hx k hk, hy k hk]
  zero_mem' _ _ := rfl
  smul_mem' c x hx k hk := by simp [hx k hk]

theorem diag_part {a : Fin n → C} (ha : Function.Injective a) (Y : Submodule C (Fin n → C))
    (hY : ∀ y ∈ Y, diagonal a *ᵥ y ∈ Y) : ∀ y ∈ Y, ∀ k, y k • Pi.single k (1 : C) ∈ Y := fun y hy k =>
  coord_part (C := C) (J := Unit) (fun k => LinearMap.proj k) (fun k => Pi.single k 1) ⊤ Y le_top (fun _ => trivial)
    (fun v u => by simp [Pi.single_apply]) (fun x _ hx => funext hx) (fun _ y => diagonal a *ᵥ y)
    (fun _ q z => a q * z) (fun _ _ => mul_zero _) (fun _ y hy => hY y hy)
    (fun _ y _ q => by simp [mulVec_diagonal]) k
    (fun w' hw' z hz => ⟨(), fun e => hw' (ha (mul_right_cancel₀ hz (e.trans (by rw [mul_one]))).symm)⟩) y hy

theorem mem_of_parts (Y : Submodule C (Fin n → C)) (y : Fin n → C) (h : ∀ k, y k • Pi.single k (1 : C) ∈ Y) : y ∈ Y := by
  have e : ∑ k, y k • Pi.single k (1 : C) = y := by ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [← e]
  exact Y.sum_mem fun k _ => h k

theorem core (𝔥 : Submodule C (Matrix (Fin n) (Fin n) C)) (hbr : ∀ x ∈ 𝔥, ∀ y ∈ 𝔥, x * y - y * x ∈ 𝔥)
    {a : Fin n → C} (ha : InjectiveDistinctDifferences a) (hθ : diagonal a ∈ 𝔥) (G : Set (Matrix (Fin n) (Fin n) C))
    (hinv : ∀ M ∈ G, ∃ M' ∈ G, M * M' = 1) (hAd : ∀ M ∈ G, ∀ M', M * M' = 1 → ∀ x ∈ 𝔥, M * x * M' ∈ 𝔥)
    (hdiag : ∀ M ∈ G, ∀ k, M k k ≠ 0)
    (hirr : ∀ X : Submodule C (Fin n → C), (∀ M ∈ G, ∀ y ∈ X, M *ᵥ y ∈ X) → X = ⊥ ∨ X = ⊤) :
    ∀ u v : Fin n, u ≠ v → single v u (1 : C) ∈ 𝔥 := by
  let Ed : Fin n → Fin n → Prop := fun u v => single v u (1 : C) ∈ 𝔥
  have reach : ∀ i v, Relation.ReflTransGen Ed i v := by
    intro i
    let R : Set (Fin n) := {v | Relation.ReflTransGen Ed i v}
    have hstab : ∀ x ∈ 𝔥, ∀ y ∈ supportedVectors (C := C) R, x *ᵥ y ∈ supportedVectors (C := C) R := by
      intro x hx y hy k hk
      change ∑ u, x k u * y u = 0
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases hu : u ∈ R
      · have hku : u ≠ k := fun e => hk (e ▸ hu)
        by_cases hx0 : x k u = 0
        · rw [hx0, zero_mul]
        · exact absurd (Relation.ReflTransGen.tail hu (interp 𝔥 hbr ha hθ hx hku hx0)) hk
      · rw [hy u hu, mul_zero]
    have hG : ∀ M ∈ G, ∀ y ∈ supportedVectors (C := C) R, M *ᵥ y ∈ supportedVectors (C := C) R := by
      intro M hM y hy
      obtain ⟨M', hM', hMM'⟩ := hinv M hM
      have hM'M : M' * M = 1 := mul_eq_one_comm.1 hMM'
      let Y := (supportedVectors (C := C) R).map (Matrix.toLin' M')
      have hYh : ∀ x ∈ 𝔥, ∀ z ∈ Y, x *ᵥ z ∈ Y := by
        rintro x hx _ ⟨z, hz, rfl⟩
        refine ⟨(M * x * M') *ᵥ z, hstab _ (hAd M hM M' hMM' x hx) z hz, ?_⟩
        change M' *ᵥ ((M * x * M') *ᵥ z) = x *ᵥ (M' *ᵥ z)
        rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hM'M, Matrix.one_mul]
      have hpart := diag_part ha.1 Y (hYh _ hθ)
      have hyY : y ∈ Y := mem_of_parts Y y fun k => by
        by_cases hk : k ∈ R
        · have h1 : M' *ᵥ Pi.single k 1 ∈ Y := ⟨Pi.single k 1, fun v hv => by
            rw [Pi.single_apply, if_neg (fun e : v = k => hv (by rw [e]; exact hk))], rfl⟩
          have h2 := hpart _ h1 k
          rw [mulVec_single_one] at h2
          have h3 := Y.smul_mem (M' k k)⁻¹ h2
          rw [smul_smul] at h3
          rw [show (M'.col k) k = M' k k from rfl, inv_mul_cancel₀ (hdiag M' hM' k), one_smul] at h3
          exact Y.smul_mem _ h3
        · rw [hy k hk, zero_smul]; exact Y.zero_mem
      obtain ⟨z, hz, e⟩ := hyY
      change M' *ᵥ z = y at e
      rw [← e, mulVec_mulVec, hMM', one_mulVec]; exact hz
    rcases hirr _ hG with h | h
    · exfalso
      have : Pi.single i (1 : C) ∈ supportedVectors (C := C) R := fun k hk => by
        rw [Pi.single_apply, if_neg (fun e : k = i => hk (by rw [e]; exact Relation.ReflTransGen.refl))]
      rw [h] at this
      have := congrFun ((Submodule.mem_bot C).1 this) i
      simp at this
    · intro v
      by_contra hv
      have : Pi.single v (1 : C) ∈ supportedVectors (C := C) R := h ▸ Submodule.mem_top
      have := this v hv
      simp at this
  intro u v huv
  have key : ∀ w, Relation.ReflTransGen Ed u w → w ≠ u → Ed u w := by
    intro w hw
    induction hw with
    | refl => intro h; exact absurd rfl h
    | tail hab hbc ih =>
      rename_i b c
      intro hcu
      by_cases hbu : b = u
      · subst hbu; exact hbc
      · have h1 := hbr _ hbc _ (ih hbu)
        rwa [single_mul_single_same, single_mul_single_of_ne (h := Ne.symm hcu), sub_zero, mul_one] at h1
  exact key v (reach u v) (Ne.symm huv)

end NonPolarizableAndCovers.DifferenceEntryParts
end
end
section
open scoped Matrix Classical
open Matrix
noncomputable section
namespace NonPolarizableAndCovers.LieAlgebraStability
open NonPolarizableAndCovers.DifferenceEntryParts
variable {C : Type*} [Field C] {n m : ℕ}

theorem inv_eq {M M' M'' : Matrix (Fin n) (Fin n) C} (h1 : M * M' = 1) (h2 : M * M'' = 1) : M' = M'' := by
  have h3 : M'' * M = 1 := mul_eq_one_comm.1 h2
  calc M' = M'' * M * M' := by rw [h3, Matrix.one_mul]
    _ = M'' := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]

theorem lie_row (S : Submodule C (Matrix (Fin n) (Fin m) C)) {a : Fin n → C} (ha : InjectiveDistinctDifferences a)
    (hθ : ∀ Z ∈ S, diagonal a * Z ∈ S) (Gp : Set (Matrix (Fin n) (Fin n) C × Matrix (Fin m) (Fin m) C))
    (hinv : ∀ q ∈ Gp, ∃ q' ∈ Gp, q.1 * q'.1 = 1 ∧ q.2 * q'.2 = 1) (hS : ∀ q ∈ Gp, ∀ Z ∈ S, q.1 * Z * q.2ᵀ ∈ S)
    (hdiag : ∀ q ∈ Gp, ∀ k, q.1 k k ≠ 0)
    (hirr : ∀ X : Submodule C (Fin n → C), (∀ q ∈ Gp, ∀ y ∈ X, q.1 *ᵥ y ∈ X) → X = ⊥ ∨ X = ⊤) :
    ∀ u v, u ≠ v → ∀ Z ∈ S, single v u (1 : C) * Z ∈ S := by
  let 𝔥 : Submodule C (Matrix (Fin n) (Fin n) C) :=
    { carrier := {x | ∀ Z ∈ S, x * Z ∈ S}
      add_mem' := fun hx hy Z hZ => by rw [Matrix.add_mul]; exact S.add_mem (hx Z hZ) (hy Z hZ)
      zero_mem' := fun Z _ => by rw [Matrix.zero_mul]; exact S.zero_mem
      smul_mem' := fun c x hx Z hZ => by rw [Matrix.smul_mul]; exact S.smul_mem c (hx Z hZ) }
  have hbr : ∀ x ∈ 𝔥, ∀ y ∈ 𝔥, x * y - y * x ∈ 𝔥 := fun x hx y hy Z hZ => by
    rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    exact S.sub_mem (hx _ (hy Z hZ)) (hy _ (hx Z hZ))
  have key := core 𝔥 hbr ha hθ (Prod.fst '' Gp)
    (by rintro _ ⟨q, hq, rfl⟩; obtain ⟨q', hq', h1, -⟩ := hinv q hq; exact ⟨q'.1, ⟨q', hq', rfl⟩, h1⟩)
    (by
      rintro _ ⟨q, hq, rfl⟩ M' hM' x hx Z hZ
      obtain ⟨q', hq', h1, h2⟩ := hinv q hq
      rw [inv_eq hM' h1]
      have h3 : q'.2ᵀ * q.2ᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
      have := hS q hq _ (hx _ (hS q' hq' Z hZ))
      convert this using 1
      simp only [Matrix.mul_assoc]
      rw [h3, Matrix.mul_one])
    (by rintro _ ⟨q, hq, rfl⟩; exact hdiag q hq)
    (fun X hX => hirr X fun q hq => hX _ ⟨q, hq, rfl⟩)
  exact fun u v huv Z hZ => key u v huv Z hZ

theorem lie_col (S : Submodule C (Matrix (Fin n) (Fin m) C)) {b : Fin m → C} (hb : InjectiveDistinctDifferences b)
    (hθ : ∀ Z ∈ S, Z * diagonal b ∈ S) (Gp : Set (Matrix (Fin n) (Fin n) C × Matrix (Fin m) (Fin m) C))
    (hinv : ∀ q ∈ Gp, ∃ q' ∈ Gp, q.1 * q'.1 = 1 ∧ q.2 * q'.2 = 1) (hS : ∀ q ∈ Gp, ∀ Z ∈ S, q.1 * Z * q.2ᵀ ∈ S)
    (hdiag : ∀ q ∈ Gp, ∀ k, q.2 k k ≠ 0)
    (hirr : ∀ X : Submodule C (Fin m → C), (∀ q ∈ Gp, ∀ y ∈ X, q.2 *ᵥ y ∈ X) → X = ⊥ ∨ X = ⊤) :
    ∀ u v, u ≠ v → ∀ Z ∈ S, Z * single u v (1 : C) ∈ S := by
  let ST : Submodule C (Matrix (Fin m) (Fin n) C) := S.comap (transposeLinearEquiv (Fin m) (Fin n) C C).toLinearMap
  have mem : ∀ Z', Z' ∈ ST ↔ Z'ᵀ ∈ S := fun Z' => Iff.rfl
  have key := lie_row ST hb (fun Z hZ => by
      rw [mem, transpose_mul, diagonal_transpose]; exact hθ _ ((mem Z).1 hZ))
    ((fun q => (q.2, q.1)) '' Gp)
    (by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨q', hq', h1, h2⟩ := hinv q hq
      exact ⟨(q'.2, q'.1), ⟨q', hq', rfl⟩, h2, h1⟩)
    (by
      rintro _ ⟨q, hq, rfl⟩ Z hZ
      rw [mem]
      have := hS q hq _ ((mem Z).1 hZ)
      simpa [transpose_mul, Matrix.mul_assoc] using this)
    (by rintro _ ⟨q, hq, rfl⟩; exact hdiag q hq)
    (fun X hX => hirr X fun q hq => hX _ ⟨q, hq, rfl⟩)
  intro u v huv Z hZ
  have := (mem _).1 (key u v huv Zᵀ ((mem _).2 (by rw [transpose_transpose]; exact hZ)))
  rwa [transpose_mul, transpose_transpose, transpose_single] at this

theorem lie_sym (S : Submodule C (Matrix (Fin n) (Fin n) C)) {a : Fin n → C} (ha : InjectiveDistinctDifferences a)
    (hθ : ∀ Z ∈ S, diagonal a * Z + Z * diagonal a ∈ S) (G : Set (Matrix (Fin n) (Fin n) C))
    (hinv : ∀ M ∈ G, ∃ M' ∈ G, M * M' = 1) (hS : ∀ M ∈ G, ∀ Z ∈ S, M * Z * Mᵀ ∈ S)
    (hdiag : ∀ M ∈ G, ∀ k, M k k ≠ 0)
    (hirr : ∀ X : Submodule C (Fin n → C), (∀ M ∈ G, ∀ y ∈ X, M *ᵥ y ∈ X) → X = ⊥ ∨ X = ⊤) :
    ∀ u v, u ≠ v → ∀ Z ∈ S, single v u (1 : C) * Z + Z * single u v 1 ∈ S := by
  let 𝔥 : Submodule C (Matrix (Fin n) (Fin n) C) :=
    { carrier := {x | ∀ Z ∈ S, x * Z + Z * xᵀ ∈ S}
      add_mem' := fun {x y} hx hy Z hZ => by
        have e : (x + y) * Z + Z * (x + y)ᵀ = (x * Z + Z * xᵀ) + (y * Z + Z * yᵀ) := by
          rw [transpose_add, Matrix.add_mul, Matrix.mul_add]; abel
        rw [e]; exact S.add_mem (hx Z hZ) (hy Z hZ)
      zero_mem' := fun Z _ => by rw [Matrix.zero_mul, transpose_zero, Matrix.mul_zero, add_zero]; exact S.zero_mem
      smul_mem' := fun c x hx Z hZ => by
        rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add]; exact S.smul_mem c (hx Z hZ) }
  have hbr : ∀ x ∈ 𝔥, ∀ y ∈ 𝔥, x * y - y * x ∈ 𝔥 := fun x hx y hy Z hZ => by
    have e : (x * y - y * x) * Z + Z * (x * y - y * x)ᵀ =
        (x * (y * Z + Z * yᵀ) + (y * Z + Z * yᵀ) * xᵀ) - (y * (x * Z + Z * xᵀ) + (x * Z + Z * xᵀ) * yᵀ) := by
      rw [transpose_sub, transpose_mul, transpose_mul]; noncomm_ring
    rw [e]; exact S.sub_mem (hx _ (hy Z hZ)) (hy _ (hx Z hZ))
  have key := core 𝔥 hbr ha (fun Z hZ => by rw [diagonal_transpose]; exact hθ Z hZ) G hinv
    (by
      intro M hM M' hM' x hx Z hZ
      have h3 : M'ᵀ * Mᵀ = 1 := by rw [← transpose_mul, hM', transpose_one]
      have := hS M hM _ (hx _ (hS _ (show M' ∈ G from ?_) Z hZ))
      · convert this using 1
        rw [transpose_mul, transpose_mul, Matrix.mul_add, Matrix.add_mul]
        simp only [Matrix.mul_assoc]
        rw [h3, Matrix.mul_one, ← Matrix.mul_assoc M M', hM', Matrix.one_mul]
      · obtain ⟨M'', hM'', h''⟩ := hinv M hM
        rw [inv_eq hM' h'']; exact hM'')
    hdiag hirr
  intro u v huv Z hZ
  have := key u v huv Z hZ
  rwa [transpose_single] at this

end NonPolarizableAndCovers.LieAlgebraStability
end
end
section
open scoped Matrix Classical Kronecker
open Matrix
noncomputable section
namespace NonPolarizableAndCovers.KroneckerSurjection
variable {K : Type} [Field K] {n m : ℕ}

def psi : (Fin (n * m) → K) →ₗ[K] Matrix (Fin n) (Fin m) K where
  toFun v := of fun i k => v (finProdFinEquiv (i, k))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem psi_apply (v : Fin (n * m) → K) (i : Fin n) (k : Fin m) : psi v i k = v (finProdFinEquiv (i, k)) := rfl

theorem psi_inj {v : Fin (n * m) → K} (h : psi v = 0) : v = 0 := by
  ext x
  have := congrFun (congrFun h (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2
  rw [psi_apply, Prod.mk.eta, Equiv.apply_symm_apply] at this
  exact this

theorem psi_surj (Y : Matrix (Fin n) (Fin m) K) :
    psi (fun x => Y (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2) = Y := by
  ext i k; rw [psi_apply, Equiv.symm_apply_apply]

theorem psi_kron (M : Matrix (Fin n) (Fin n) K) (N : Matrix (Fin m) (Fin m) K) (v : Fin (n * m) → K) :
    psi (reindex finProdFinEquiv finProdFinEquiv (M ⊗ₖ N) *ᵥ v) = M * psi v * Nᵀ := by
  ext i k
  rw [psi_apply]
  simp only [mulVec, dotProduct, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Matrix.mul_apply,
    transpose_apply, psi_apply, kroneckerMap_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun i' _ => by ring

end NonPolarizableAndCovers.KroneckerSurjection
end
end

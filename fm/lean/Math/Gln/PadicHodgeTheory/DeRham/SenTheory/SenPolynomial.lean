import Gln.PadicHodgeTheory.DeRham.SenTheory.BinomialProjectors
import Gln.PadicHodgeTheory.DeRham.LocalIdentity.Statement
import Gln.PadicHodgeTheory.DeRham.PeriodRings.Descent

noncomputable section

namespace DeRhamLocal.SenAux

open Polynomial ExpansionAux

variable {p : ℕ} [Fact p.Prime]

variable {d : Type} [Fintype d] [DecidableEq d] {ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]} {n : ℕ} {Y Q : Matrix d d (ExtendedRobbaInterval p)}

variable (n Q) in
def mulPeriodPow (k : ℕ) : Module.End ℚ_[p] (span n Q) where
  toFun v := ⟨tI p ^ k • v.1, fun i j => by
    rw [Matrix.smul_mul]
    exact mul_mem (pow_mem (period_mem_level₂ n) k) (v.2 i j)⟩
  map_add' a b := Subtype.ext (smul_add _ a.1 b.1)
  map_smul' c a := Subtype.ext (smul_comm _ c a.1)

variable (n Q) in
def fil (k : ℕ) : Submodule ℚ_[p] (span n Q) := (tSub p d k).comap (span n Q).subtype

theorem mulPeriodPow_succ (k : ℕ) (v : span n Q) : mulPeriodPow n Q (k + 1) v = mulPeriodPow n Q 1 (mulPeriodPow n Q k v) :=
  Subtype.ext (show tI p ^ (k + 1) • v.1 = tI p ^ 1 • tI p ^ k • v.1 by rw [smul_smul, ← pow_add, add_comm])

theorem mulPeriodPow_mem_fil (k : ℕ) {l : ℕ} {v : span n Q} (h : v ∈ fil n Q l) : mulPeriodPow n Q k v ∈ fil n Q (k + l) := fun i j => by
  rw [pow_add]
  exact mul_dvd_mul_left _ (h i j)

theorem fil_zero : fil n Q 0 = ⊤ := eq_top_iff.2 fun v _ i j => by simp

theorem fil_anti : Antitone (fil n Q) := fun _ _ le _ h i j => (pow_dvd_pow _ le).trans (h i j)

theorem exists_eq_mulPeriodPow_of_mem_fil {k : ℕ} {v : span n Q} (h : v ∈ fil n Q k) : ∃ w, v = mulPeriodPow n Q k w := by
  obtain ⟨M, e⟩ := exists_eq_smul h
  refine ⟨⟨M, fun i j => mem_Lam_of_pow_mul k ?_⟩, Subtype.ext e⟩
  have := v.2 i j
  rwa [show v.1 = _ from e, Matrix.smul_mul] at this

theorem star_period_pow_smul (g : PadicAbsoluteGaloisGroup₃ p) (k : ℕ) (Z : Matrix d d (ExtendedRobbaInterval p)) :
    star ρ g (tI p ^ k • Z) = (1 + cyclotomicCharSubOne g) ^ k • tI p ^ k • star ρ g Z := by
  simp only [DeRhamLocal.star]
  rw [← Matrix.smul_mul, ← Matrix.smul_mul]
  congr 1
  ext i j
  change g • (tI p ^ k * Z i j) = (1 + cyclotomicCharSubOne g) ^ k • (tI p ^ k * g • Z i j)
  rw [smul_mul', smul_pow', smul_period, _root_.smul_pow, smul_mul_assoc]

theorem star_twist (g : PadicAbsoluteGaloisGroup₃ p) (a : ℕ) (Z : Matrix d d (ExtendedRobbaInterval p)) :
    star (twist ρ a) g Z = (1 + cyclotomicCharSubOne g) ^ a • star ρ g Z := by
  simp only [DeRhamLocal.star]
  rw [← Matrix.mul_smul]
  congr 1
  ext i j
  change algebraMap ℚ_[p] (ExtendedRobbaInterval p) ((((chi p g⁻¹)⁻¹ ^ a : ℤ_[p]ˣ) * ρ g⁻¹ i j : ℤ_[p]) : ℚ_[p]) =
    (1 + cyclotomicCharSubOne g) ^ a • algebraMap ℚ_[p] (ExtendedRobbaInterval p) (ρ g⁻¹ i j)
  rw [Algebra.smul_def, ← map_mul, map_inv, inv_inv, cyclotomicCharSubOne]
  simp

def IsNabla (ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]) (N : Module.End ℚ_[p] (span n Q)) (δ : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ 0 < δ ∧ C * δ < 1 ∧ (∀ i v, ‖(bin p N i v).1‖ ≤ C ^ i * ‖v.1‖) ∧
    ∀ g, ‖cyclotomicCharSubOne g‖ ≤ δ → ∀ v, HasSum (fun i => cyclotomicCharSubOne g ^ i • (bin p N i v).1) (star ρ g v.1)

variable {N : Module.End ℚ_[p] (span n Q)} {δ : ℝ}

theorem IsNabla.expands (h : IsNabla ρ N δ) (v : span n Q) : Expands ρ v.1 fun i => (bin p N i v).1 := by
  obtain ⟨C, -, pos, -, bd, hs⟩ := h
  exact ⟨‖v.1‖, C, δ, pos, fun k => mul_comm (C ^ k) ‖v.1‖ ▸ bd k v, fun g hg => hs g hg v⟩

theorem IsNabla.map_mulPeriodPow_one (h : IsNabla ρ N δ) (v : span n Q) : N (mulPeriodPow n Q 1 v) = mulPeriodPow n Q 1 (N v + v) := by
  obtain ⟨C, one, pos, lt, bd, hs⟩ := h
  have : @CompleteSpace (Matrix d d (ExtendedRobbaInterval p)) PseudoMetricSpace.toUniformSpace := matComplete
  let t : Matrix d d (ExtendedRobbaInterval p) := tI p ^ 1 • 1
  let a : ℕ → Matrix d d (ExtendedRobbaInterval p) := fun i => if i ≤ 1 then t else 0
  have co := coeff_eq_of_mul (p := p) (a := a) (A := ‖t‖) (C := C) (fun i => by
      refine le_trans ?_ (le_mul_of_one_le_right (norm_nonneg t) (one_le_pow₀ one))
      simp only [a]
      split_ifs
      · exact le_rfl
      · simp)
    (fun k => mul_comm (C ^ k) ‖v.1‖ ▸ bd k v) (fun k => mul_comm (C ^ k) ‖(mulPeriodPow n Q 1 v).1‖ ▸ bd k _)
    (zero_le_one.trans one) pos lt (fun g hg => ⟨(1 + cyclotomicCharSubOne g) • t, _, by
      have := hasSum_sum_of_ne_finset_zero (f := fun i => cyclotomicCharSubOne g ^ i • a i) (s := Finset.range 2)
        (L := SummationFilter.unconditional ℕ) (fun i hi => by
          have : ¬ i ≤ 1 := by simp only [Finset.mem_range] at hi; omega
          simp [a, this])
      have e : ∑ i ∈ Finset.range 2, cyclotomicCharSubOne g ^ i • a i = (1 + cyclotomicCharSubOne g) • t := by
        simp [a, Finset.sum_range_succ, add_smul]
      rw [e] at this
      exact this, hs g hg v, by
      have := hs g hg (mulPeriodPow n Q 1 v)
      rw [show (mulPeriodPow n Q 1 v).1 = tI p ^ 1 • v.1 from rfl, star_period_pow_smul, pow_one] at this
      rwa [Matrix.smul_mul, Matrix.smul_mul, one_mul]⟩) 1
  have e : ∀ v, bin p N 1 v = N v := fun v => by simp [bin]
  refine Subtype.ext ?_
  rw [← e, co, Finset.Nat.sum_antidiagonal_succ, e]
  change _ = tI p ^ 1 • ((N v).1 + v.1)
  simp [a, t, bin]

theorem IsNabla.map_mulPeriodPow (h : IsNabla ρ N δ) (k : ℕ) (v : span n Q) :
    N (mulPeriodPow n Q k v) = mulPeriodPow n Q k (N v + (k : ℚ_[p]) • v) := by
  induction k with
  | zero =>
    have : ∀ v, SenAux.mulPeriodPow n Q 0 v = v := fun v => Subtype.ext (show tI p ^ 0 • v.1 = v.1 by simp)
    simp [this]
  | succ k ih =>
    rw [mulPeriodPow_succ, h.map_mulPeriodPow_one, ih, ← map_add, ← mulPeriodPow_succ, Nat.cast_succ, add_smul, one_smul, add_assoc]

theorem IsNabla.stable (h : IsNabla ρ N δ) (k : ℕ) : ∀ v ∈ fil n Q k, N v ∈ fil n Q k := fun v hv => by
  obtain ⟨w, rfl⟩ := exists_eq_mulPeriodPow_of_mem_fil hv
  rw [h.map_mulPeriodPow]
  exact mulPeriodPow_mem_fil k (l := 0) (fil_zero (n := n) (Q := Q) ▸ Submodule.mem_top)

theorem IsNabla.exists_sen (h : IsNabla ρ N δ) (inv : Q * Y = 1) :
    ∃ b : ℚ_[p][X], b ≠ 0 ∧ ∀ k : ℕ, ∀ v ∈ fil n Q k, aeval (N - k) b v ∈ fil n Q (k + 1) := by
  have int : IsIntegral ℚ_[p] (toC p ((eps p).1 (n + 2))) :=
    IsIntegral.of_pow (pow_pos (Fact.out : p.Prime).pos (n + 2))
      (by rw [← map_pow, (eps_prim (n + 2)).pow_eq_one, map_one]; exact isIntegral_one)
  have := Algebra.finite_adjoin_simple_of_isIntegral int
  let φ : span n Q →ₗ[ℚ_[p]] d → d → Algebra.adjoin ℚ_[p] {toC p ((eps p).1 (n + 2))} :=
    { toFun v i j := ⟨_, thetaI_mem_adjoin (v.2 i j)⟩
      map_add' a b := funext₂ fun i j => Subtype.ext <| by
        change thetaI p (((a.1 + b.1) * Q) i j) = thetaI p ((a.1 * Q) i j) + thetaI p ((b.1 * Q) i j)
        rw [add_mul, Matrix.add_apply, map_add]
      map_smul' c a := funext₂ fun i j => Subtype.ext <| by
        change thetaI p ((c • a.1 * Q) i j) = c • thetaI p ((a.1 * Q) i j)
        rw [Matrix.smul_mul, Matrix.smul_apply]
        exact (thetaI p).toLinearMap.map_smul _ _ }
  obtain ⟨b, ne, hb⟩ := exists_aeval_mem φ N (S := fil n Q 1) (fun v hv i j => by
    have z : ∀ a b, tI p ∣ (v.1 * Q) a b := fun a b =>
      thetaI_eq_zero.1 (congrArg Subtype.val (congrFun (congrFun (LinearMap.mem_ker.1 hv) a) b))
    have e : v.1 = v.1 * Q * Y := by rw [mul_assoc, inv, mul_one]
    change _ ∣ v.1 i j
    rw [pow_one, e, Matrix.mul_apply]
    exact Finset.dvd_sum fun a _ => (z i a).mul_right _) (h.stable 1)
  refine ⟨b, ne, fun k v hv => ?_⟩
  obtain ⟨w, rfl⟩ := exists_eq_mulPeriodPow_of_mem_fil hv
  rw [← map_aeval_apply (SenAux.mulPeriodPow n Q k) (N := N) (fun v => by
    rw [LinearMap.sub_apply, h.map_mulPeriodPow, map_add, map_smul, Module.End.natCast_apply, Nat.cast_smul_eq_nsmul,
      add_sub_cancel_right])]
  exact mulPeriodPow_mem_fil k (hb w)

theorem IsNabla.star_sub_mem (h : IsNabla ρ N δ) {k K : ℕ} {v : span n Q}
    (hv : N v - (k : ℚ_[p]) • v ∈ fil n Q K) {g : PadicAbsoluteGaloisGroup₃ p} (hg : ‖cyclotomicCharSubOne g‖ ≤ δ) :
    star ρ g v.1 - (1 + cyclotomicCharSubOne g) ^ k • v.1 ∈ tSub p d K := by
  have m := bin_sub_mem N (h.stable K) hv
  obtain ⟨C, -, -, -, -, hs⟩ := h
  have s : HasSum (fun i => (cyclotomicCharSubOne g ^ i * (k.choose i : ℚ_[p])) • v.1) ((1 + cyclotomicCharSubOne g) ^ k • v.1) := by
    rw [add_comm, add_pow, Finset.sum_smul]
    simp only [one_pow, mul_one]
    refine hasSum_sum_of_ne_finset_zero fun i hi => ?_
    simp [Nat.choose_eq_zero_of_lt (show k < i by simpa using hi)]
  refine (isClosed_tSub K).mem_of_tendsto ((hs g hg v).sub s) (.of_forall fun T => ?_)
  refine (tSub p d K).sum_mem fun i _ => ?_
  rw [mul_smul, ← smul_sub]
  exact (tSub p d K).smul_mem _ (m i)

theorem IsNabla.hasWeightsIn (h : IsNabla ρ N δ) {y : span n Q} (inv : Q * y.1 = 1) {a w : ℕ}
    (H : ∀ k, bin p (N + a) (w + k) y ∈ fil n Q k) : HasWeightsIn (twist ρ a) w := by
  refine hasWeightsIn_of_eigen h.choose_spec.2.1 (fun k K => (proj (p := p) (D := span n Q) (N + ↑a) y k (w + K)).1) (fun k K => ?_)
    (fun g hg k K i j => ?_) ?_
  · change _ ∈ tSub p d K
    rw [← Submodule.coe_sub, ← add_assoc, proj, proj, Finset.sum_range_succ, add_sub_cancel_left]
    exact (tSub p d K).smul_mem _ (H K)
  · have m : (N + ↑a : Module.End ℚ_[p] (span n Q)) (proj (p := p) (D := span n Q) (N + ↑a) y k (w + K)) - (k : ℚ_[p]) • proj (p := p) (D := span n Q) (N + ↑a) y k (w + K) ∈ fil n Q K := by
      rw [apply_proj]
      exact (fil n Q K).smul_mem _ (H K)
    generalize proj (p := p) (D := span n Q) (N + ↑a) y k (w + K) = z at m
    have m' := mulPeriodPow_mem_fil a m
    rw [map_sub, map_smul, LinearMap.add_apply, Module.End.natCast_apply, ← Nat.cast_smul_eq_nsmul ℚ_[p],
      ← h.map_mulPeriodPow] at m'
    have s := h.star_sub_mem m' hg i j
    rw [show (SenAux.mulPeriodPow n Q a z).1 = tI p ^ a • z.1 from rfl, star_period_pow_smul, smul_comm, ← star_twist,
      smul_comm ((1 + cyclotomicCharSubOne g) ^ k), ← smul_sub, pow_add] at s
    exact dvd_of_pow_mul a s
  · rw [← Submodule.coe_sum, sum_proj]
    exact ((Matrix.isUnit_det_of_left_inverse inv).map (thetaI p)).ne_zero

end DeRhamLocal.SenAux

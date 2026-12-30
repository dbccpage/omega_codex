import Gln.PadicHodgeTheory.DeRham.Cyclotomic.Character
import Gln.PadicHodgeTheory.DeRham.LocallyAnalytic.BinomialLogarithm

noncomputable section

namespace DeRhamLocal

open Filter Topology

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

variable (p) in
def bin {A : Type} [Ring A] [Algebra ℚ_[p] A] (x : A) : ℕ → A
  | 0 => 1
  | i + 1 => ((i : ℚ_[p]) + 1)⁻¹ • ((x - i) * bin x i)

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℚ_[p] W] [CompleteSpace W]

theorem bin_apply_of_eigen {D : Type} [AddCommGroup D] [Module ℚ_[p] D] {f : Module.End ℚ_[p] D} {v : D} {k : ℕ}
    (h : f v = (k : ℚ_[p]) • v) (i : ℕ) : bin p f i v = (k.choose i : ℚ_[p]) • v := by
  induction i with
  | zero => simp [bin]
  | succ i ih =>
    have h0 : ((i : ℚ_[p]) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    have e : (k.choose (i + 1) : ℚ_[p]) * (i + 1) = k.choose i * ((k : ℚ_[p]) - i) := by
      rcases le_or_gt i k with le | lt
      · exact_mod_cast congrArg (Nat.cast : ℕ → ℚ_[p]) (Nat.choose_succ_right_eq k i)
      · simp [Nat.choose_eq_zero_of_lt lt, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt lt)]
    rw [bin, LinearMap.smul_apply, Module.End.mul_apply, ih, map_smul, LinearMap.sub_apply, h,
      Module.End.natCast_apply, ← Nat.cast_smul_eq_nsmul ℚ_[p], ← sub_smul, smul_smul, smul_smul, mul_assoc, ← e]
    congr 1
    field_simp

theorem mem_of_hasSum {c : ℕ → W} {A C δ : ℝ} (bound : ∀ i, ‖c i‖ ≤ A * C ^ i) (pos : 0 < δ)
    {S : Submodule ℚ_[p] W} (closed : IsClosed (S : Set W))
    (h : ∀ g : PadicAbsoluteGaloisGroup₃ p, ‖cyclotomicCharSubOne g‖ ≤ δ → ∃ s ∈ S, HasSum (fun i => cyclotomicCharSubOne g ^ i • c i) s) (i : ℕ) : c i ∈ S := by
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (bound 0)
  refine AnalyticAux.mem_all (X := {x | x ≠ 0 ∧ ∃ g : PadicAbsoluteGaloisGroup₃ p, ‖cyclotomicCharSubOne g‖ ≤ δ ∧ cyclotomicCharSubOne g = x}) (fun ε hε => ?_)
    (fun x hx => hx.1) closed (C := |C| + 1) (by positivity) i (B := A) (fun j => (bound j).trans ?_) ?_
  · obtain ⟨k₀, hk⟩ := exists_pow_lt_of_lt_one (lt_min pos hε) (AnalyticAux.q_lt (p := p))
    obtain ⟨γ, -, k, le, e⟩ := exists_norm_cyclotomicCharSubOne_eq_pow (p := p) univ_mem k₀
    have lt : ‖cyclotomicCharSubOne γ‖ < min δ ε :=
      e ▸ (pow_le_pow_of_le_one AnalyticAux.q_pos.le AnalyticAux.q_lt.le le).trans_lt hk
    refine ⟨cyclotomicCharSubOne γ, ⟨?_, γ, (lt_min_iff.1 lt).1.le, rfl⟩, (lt_min_iff.1 lt).2.le⟩
    rw [← norm_pos_iff, e]
    exact pow_pos AnalyticAux.q_pos k
  · refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) hA
    rw [abs_pow]
    gcongr
    linarith
  · rintro x ⟨-, g, hg, rfl⟩
    exact h g hg

theorem eq_zero_of_hasSum {c : ℕ → W} {A C δ : ℝ} (bound : ∀ i, ‖c i‖ ≤ A * C ^ i) (pos : 0 < δ)
    (h : ∀ g : PadicAbsoluteGaloisGroup₃ p, ‖cyclotomicCharSubOne g‖ ≤ δ → HasSum (fun i => cyclotomicCharSubOne g ^ i • c i) 0) (i : ℕ) : c i = 0 := by
  have := mem_of_hasSum bound pos (S := (⊥ : Submodule ℚ_[p] W)) (by simp) (fun g hg => ⟨0, by simp, h g hg⟩) i
  simpa using this

namespace AnalyticAux

theorem map_binomial {A B : Type} [CommRing A] [Algebra ℚ_[p] A] [Ring B] [Algebra ℚ_[p] B] (φ : A →+* B)
    (lin : ∀ (c : ℚ_[p]) x, φ (c • x) = c • φ x) (x : A) (i : ℕ) : φ (bn p x i) = bin p (φ x) i := by
  induction i with
  | zero => simp [binomial_zero_right, bin]
  | succ i ih => simp [binomial_succ_eq_smul_sub_mul, bin, lin, ih]

theorem cyclotomicCharSubOne_pow (γ : PadicAbsoluteGaloisGroup₃ p) (n : ℕ) : cyclotomicCharSubOne (γ ^ n) = (cyclotomicCharSubOne γ + 1) ^ n - 1 := by
  simp [cyclotomicCharSubOne]

omit [CompleteSpace W] in
theorem ultra_end [IsUltrametricDist W] : IsUltrametricDist (W →L[ℚ_[p]] W) := by
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun f g => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  refine (IsUltrametricDist.norm_add_le_max (f v) (g v)).trans (max_le ?_ ?_)
  · exact (f.le_opNorm v).trans (by gcongr; exact le_max_left _ _)
  · exact (g.le_opNorm v).trans (by gcongr; exact le_max_right _ _)

omit [CompleteSpace W] in
theorem nabla_of_algebra {A : Type} [NormedCommRing A] [NormedAlgebra ℚ_[p] A] [NormOneClass A]
    [IsUltrametricDist A] [CompleteSpace A] (φ : A →+* Module.End ℚ_[p] W)
    (lin : ∀ (c : ℚ_[p]) x, φ (c • x) = c • φ x) (bd : ∀ x v, ‖φ x v‖ ≤ ‖x‖ * ‖v‖)
    (act : PadicAbsoluteGaloisGroup₃ p →* Module.End ℚ_[p] W) (ker : ∀ h ∈ (chi p).ker, act h = 1) (cont : ∀ v, Continuous fun g => act g v)
    {γ : PadicAbsoluteGaloisGroup₃ p} {k : ℕ} (two : 2 ≤ k) (hγ : ‖cyclotomicCharSubOne γ‖ = 𝐪 ^ k) {a : A} (ha : ‖a - 1‖ ≤ 𝐪 ^ 2) (eq : φ a = act γ) :
    ∃ (N : Module.End ℚ_[p] W) (C δ : ℝ), 1 ≤ C ∧ 0 < δ ∧ C * δ < 1 ∧ (∀ i v, ‖bin p N i v‖ ≤ C ^ i * ‖v‖) ∧
      ∀ g, ‖cyclotomicCharSubOne g‖ ≤ δ → ∀ v, HasSum (fun i => cyclotomicCharSubOne g ^ i • bin p N i v) (act g v) := by
  have hq := q_pos (p := p)
  have k2 : 𝐪 ^ k ≤ 𝐪 ^ 2 := pow_le_pow_of_le_one hq.le q_lt.le two
  obtain ⟨N, hN⟩ := exists_F_eq (p := p) ha (u := cyclotomicCharSubOne γ + 1) (by simpa only [add_sub_cancel_right, hγ] using k2)
    (fun e => by
      rw [add_eq_right.1 e, norm_zero] at hγ
      exact (pow_pos hq k).ne hγ)
  obtain ⟨M, one, hM⟩ : ∃ M : ℝ, 1 ≤ M ∧ ‖N‖ ≤ M := ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hC : 1 ≤ p * M := one_le_mul_of_one_le_of_one_le hp one
  obtain ⟨δ, pos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ p * M * δ = 𝐪 ^ k :=
    ⟨(p * M)⁻¹ * 𝐪 ^ k, by positivity, mul_inv_cancel_left₀ (by positivity) _⟩
  have lt : p * M * δ < 1 := hδ ▸ k2.trans_lt q_sq_lt
  have δk : δ ≤ 𝐪 ^ k := hδ ▸ le_mul_of_one_le_left pos.le hC
  refine ⟨φ N, p * M, δ, hC, pos, lt, fun i v => ?_, fun g hg v => ?_⟩
  · rw [← map_binomial φ lin]
    exact (bd _ _).trans (mul_le_mul_of_nonneg_right (norm_binomial_le₂ one hM i) (norm_nonneg _))
  let ev : A →+ W := ⟨⟨fun x => φ x v, by simp⟩, by simp⟩
  have cev : Continuous ev := AddMonoidHomClass.continuous_of_bound ev ‖v‖ fun x => (bd x v).trans_eq (mul_comm _ _)
  have s := (summable_F one hM (x := cyclotomicCharSubOne g) (lt_of_le_of_lt (by gcongr) lt)).hasSum.map ev cev
  have key : ev (F N (cyclotomicCharSubOne g)) = act g v := by
    refine eq_of_forall_dist_le fun η hη => ?_
    obtain ⟨δ₁, p₁, h₁⟩ := exists_near_of_chi (cont v) (fun g g' e => by
      have : act (g'⁻¹ * g) = 1 := ker _ (by simp [MonoidHom.mem_ker, e])
      rw [← mul_inv_cancel_left g' g, map_mul, this, mul_one]) (half_pos hη)
    obtain ⟨δ₂, p₂, h₂⟩ := Metric.continuousOn_iff.1
      (cev.comp_continuousOn (continuousOn_F one hM pos.le lt)) (cyclotomicCharSubOne g) hg _ (half_pos hη)
    obtain ⟨n, hn⟩ := exists_pow_near two hγ (hg.trans δk) (lt_min pos (lt_min p₁ (half_pos p₂)))
    simp only [le_min_iff] at hn
    have hn' : ‖cyclotomicCharSubOne (γ ^ n)‖ ≤ δ := by
      have := IsUltrametricDist.norm_add_le_max (cyclotomicCharSubOne (γ ^ n) - cyclotomicCharSubOne g) (cyclotomicCharSubOne g)
      rw [sub_add_cancel] at this
      exact this.trans (max_le hn.1 hg)
    have e : ev (F N (cyclotomicCharSubOne (γ ^ n))) = act (γ ^ n) v := by
      have := hN M one hM n (by
        rw [← cyclotomicCharSubOne_pow]
        exact le_trans (by gcongr) (hδ.le.trans k2))
      rw [cyclotomicCharSubOne_pow, this, map_pow act, ← eq, ← map_pow φ]
      rfl
    have d₁ := h₁ _ _ hn.2.1
    have d₂ := h₂ _ hn' (by rw [dist_eq_norm]; linarith [hn.2.2])
    simp only [Function.comp, e] at d₂
    linarith [dist_triangle_left (ev (F N (cyclotomicCharSubOne g))) (act g v) (act (γ ^ n) v)]
  rw [← F, key] at s
  convert s using 2 with i
  change _ = φ _ v
  rw [lin, map_binomial φ lin, LinearMap.smul_apply]

end AnalyticAux

theorem exists_nabla [IsUltrametricDist W] (act : PadicAbsoluteGaloisGroup₃ p →* Module.End ℚ_[p] W)
    (ker : ∀ h ∈ (chi p).ker, act h = 1) (cont : ∀ v, Continuous fun g => act g v)
    (small : ∀ᶠ g in 𝓝 (1 : PadicAbsoluteGaloisGroup₃ p), ∀ v, ‖act g v - v‖ ≤ 𝐪 ^ 2 * ‖v‖) :
    ∃ (N : Module.End ℚ_[p] W) (C δ : ℝ), 1 ≤ C ∧ 0 < δ ∧ C * δ < 1 ∧ (∀ i v, ‖bin p N i v‖ ≤ C ^ i * ‖v‖) ∧
      ∀ g, ‖cyclotomicCharSubOne g‖ ≤ δ → ∀ v, HasSum (fun i => cyclotomicCharSubOne g ^ i • bin p N i v) (act g v) := by
  rcases subsingleton_or_nontrivial W with triv | nontriv
  · refine ⟨0, 1, 1 / 2, le_rfl, by norm_num, by norm_num, fun i v => ?_, fun g _ v => ?_⟩
    · exact (norm_of_subsingleton _).trans_le (by positivity)
    · convert hasSum_zero using 1
  obtain ⟨γ, hγ, k, two, hk⟩ := exists_norm_cyclotomicCharSubOne_eq_pow small 2
  let b : W →L[ℚ_[p]] W := (act γ - 1).mkContinuous (𝐪 ^ 2) hγ
  have hb : ‖b‖ ≤ 𝐪 ^ 2 := LinearMap.mkContinuous_norm_le _ (by positivity) _
  have := AnalyticAux.ultra_end (p := p) (W := W)
  let E := Algebra.elemental ℚ_[p] b
  let : NormedCommRing E := { (inferInstance : NormedRing E) with
    mul_comm := (Algebra.elemental.isMulCommutative ℚ_[p] b).is_comm.comm }
  have : NontrivialTopology W := inferInstance
  have : NormOneClass E := ⟨ContinuousLinearMap.norm_id⟩
  have : CompleteSpace E := (Algebra.elemental.isClosed ℚ_[p] b).completeSpace_coe
  refine AnalyticAux.nabla_of_algebra (A := E) (ContinuousLinearMap.toLinearMapRingHom.comp E.val.toRingHom)
    (fun _ _ => rfl) (fun x v => x.1.le_opNorm v) act ker cont two hk
    (a := ⟨b, Algebra.elemental.self_mem _ _⟩ + 1) (by rw [add_sub_cancel_right]; exact hb) ?_
  exact sub_add_cancel (act γ) 1

end DeRhamLocal

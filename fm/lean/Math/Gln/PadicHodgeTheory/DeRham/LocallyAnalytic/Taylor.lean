import Gln.PadicHodgeTheory.DeRham.TateSen.IntervalConditions
import Gln.PadicHodgeTheory.DeRham.LocallyAnalytic.Actions
import Gln.PadicHodgeTheory.DeRham.LocallyAnalytic.OperatorBinomialSeries
import Gln.PadicHodgeTheory.DeRham.LocallyAnalytic.ThetaOnLevels

noncomputable section

namespace DeRhamLocal

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

theorem period_mem_level₂ (n : ℕ) : tI p ∈ Lam p (n + 1) :=
  TraceIAux.mem_Lam.2 ⟨res_period_mem_cyclotomicLayerField _, by
    rw [tI, frob_logTeichmuller tiltNorm_epsFlat_sub_one_le]; exact mul_mem (natCast_mem _ _) (res_period_mem_cyclotomicLayerField _)⟩

theorem mem_level_of_period_mul_mem {n : ℕ} {b : ExtendedRobbaInterval p} (h : tI p * b ∈ Lam p (n + 1)) : b ∈ Lam p (n + 1) := by
  have ne : frob p (tI p) ≠ 0 := by
    rw [tI, frob_logTeichmuller tiltNorm_epsFlat_sub_one_le]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) res_period_ne_zero
  obtain ⟨h₁, h₂⟩ := TraceIAux.mem_Lam.1 h
  obtain ⟨t₁, t₂⟩ := TraceIAux.mem_Lam.1 (period_mem_level₂ (p := p) n)
  have m₁ := mul_mem (inv_mem_cyclotomicLayerField t₁) h₁
  have m₂ := mul_mem (inv_mem_cyclotomicLayerField t₂) h₂
  rw [map_mul, inv_mul_cancel_left₀ res_period_ne_zero] at m₁
  rw [map_mul, inv_mul_cancel_left₀ ne] at m₂
  exact TraceIAux.mem_Lam.2 ⟨m₁, m₂⟩

theorem smul_mem_Lam (g : PadicAbsoluteGaloisGroup₃ p) {n : ℕ} {b : ExtendedRobbaInterval p} (h : b ∈ Lam p (n + 1)) : g • b ∈ Lam p (n + 1) :=
  TraceIAux.smul_mem_Lam g h

theorem thetaI_mem_adjoin {n : ℕ} {b : ExtendedRobbaInterval p} (h : b ∈ Lam p (n + 1)) :
    thetaI p b ∈ Algebra.adjoin ℚ_[p] {toC p ((eps p).1 (n + 2))} := TaylorAux.theta_mem h

theorem exists_taylor_Lam {n : ℕ} {b : ExtendedRobbaInterval p} (h : b ∈ Lam p (n + 1)) : ∃ (e : ℕ → ExtendedRobbaInterval p) (A C δ : ℝ), 0 < δ ∧
    (∀ k, ‖tI p ^ k * e k‖ ≤ A * C ^ k) ∧
    ∀ g : PadicAbsoluteGaloisGroup₃ p, ‖cyclotomicCharSubOne g‖ ≤ δ → HasSum (fun k => cyclotomicCharSubOne g ^ k • (tI p ^ k * e k)) (g • b) := by
  obtain ⟨N, C, δ, one, pos, lt, bd, hs⟩ := TaylorAux.exists_nabla_Lam (p := p) n
  have b1 : bin p N 1 = N := by simp [bin]
  have b0 : bin p N 0 = 1 := rfl
  let t : Lam p (n + 1) := ⟨tI p, period_mem_level₂ n⟩
  have dvd : ∀ a, ∃ e, N a = t * e := fun a => by
    have := eq_zero_of_hasSum (c := fun i => if i = 0 then 0 else thetaI p (bin p N i a).1) (A := ‖a.1‖) (C := C)
      (fun i => by
        split_ifs
        · rw [norm_zero]; positivity
        · exact (norm_thetaI_le _).trans (bd a i))
      (lt_min pos (pow_pos (ExpansionAux.q_pos (p := p)) (n + 2))) (fun g hg => by
        have s := hasSum_ite_sub_hasSum
          ((hs g (le_min_iff.1 hg).1 a).map (thetaI p) TaylorAux.continuous_thetaI') 0
        rw [TaylorAux.theta_smul_eq a.2 (le_min_iff.1 hg).2] at s
        simp only [Function.comp, pow_zero, one_smul, b0, Module.End.one_apply, sub_self] at s
        refine ExpansionAux.hasSum_of_eq s fun i => ?_
        split_ifs
        · exact smul_zero _
        · exact ((thetaI p).toLinearMap.map_smul _ _).symm) 1
    rw [if_neg one_ne_zero, b1, thetaI_eq_zero_iff, ← associated_period_omega.dvd_iff_dvd_left] at this
    obtain ⟨e, he⟩ := this
    exact ⟨⟨e, mem_level_of_period_mul_mem (he ▸ (N a).2)⟩, Subtype.ext he⟩
  have step : ∀ a, N (t * a) = t * N a + t * a := fun a => by
    have := ExpansionAux.coeff_eq_of_mul (p := p) (a := fun i => if i < 2 then tI p else 0) (A := ‖tI p‖)
      (fun i => by
        split_ifs
        · exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ one)
        · rw [norm_zero]; positivity) (bd a) (bd (t * a)) (zero_le_one.trans one) pos lt
      (fun g hg => ⟨g • tI p, _, by
        have s := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
          (f := fun i => cyclotomicCharSubOne g ^ i • if i < 2 then tI p else 0)
          (s := Finset.range 2) fun i hi => by rw [if_neg (by simpa using hi), smul_zero]
        rw [smul_period, add_smul]
        simpa [Finset.sum_range_succ] using s, hs g hg a, by
        rw [← smul_mul']; exact hs g hg (t * a)⟩) 1
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at this
    simp only [zero_add, b1, b0, Module.End.one_apply] at this
    exact Subtype.ext this
  have steps : ∀ k a, N (t ^ k * a) = t ^ k * N a + k • (t ^ k * a) := fun k a => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, step, ih]
      simp only [nsmul_eq_mul]
      push_cast
      ring
  have key : ∀ k a, ∃ e, bin p N k a = t ^ k * e := fun k a => by
    induction k with
    | zero => exact ⟨a, by simp [b0]⟩
    | succ k ih =>
      obtain ⟨e, he⟩ := ih
      obtain ⟨e', he'⟩ := dvd e
      refine ⟨((k : ℚ_[p]) + 1)⁻¹ • e', ?_⟩
      rw [bin, LinearMap.smul_apply, Module.End.mul_apply, he, LinearMap.sub_apply, steps,
        Module.End.natCast_apply, add_sub_cancel_right, he', mul_smul_comm, pow_succ, mul_assoc]
  choose e he using fun k => key k ⟨b, h⟩
  have he' : ∀ k, tI p ^ k * (e k).1 = (bin p N k ⟨b, h⟩).1 := fun k => (congrArg Subtype.val (he k)).symm
  refine ⟨fun k => (e k).1, ‖b‖, C, δ, pos, fun k => ?_, fun g hg => ?_⟩
  · rw [he']; exact bd ⟨b, h⟩ k
  · simp only [he']; exact hs g hg ⟨b, h⟩

theorem exists_nabla_bound {W : Type} [NormedAddCommGroup W] [NormedSpace ℚ_[p] W] [CompleteSpace W]
    [IsUltrametricDist W] (act : PadicAbsoluteGaloisGroup₃ p →* Module.End ℚ_[p] W) (ker : ∀ h ∈ (chi p).ker, act h = 1)
    (cont : ∀ v, Continuous fun g => act g v) {γ : PadicAbsoluteGaloisGroup₃ p} {k m : ℕ} (two : 2 ≤ k) (hγ : ‖cyclotomicCharSubOne γ‖ = 𝐪 ^ k)
    (small : ∀ v, ‖act γ v - v‖ ≤ 𝐪 ^ (𝐪 ^ m) * ‖v‖) :
    ∃ N : Module.End ℚ_[p] W, (∀ i v, ‖bin p N i v‖ ≤ (p : ℝ) ^ ((k + m + 2) * i) * ‖v‖) ∧
      ∀ g, ‖cyclotomicCharSubOne g‖ ≤ 𝐪 ^ (k + m + 3) → ∀ v, HasSum (fun i => cyclotomicCharSubOne g ^ i • bin p N i v) (act g v) :=
  TaylorAux.nabla_bound act ker cont two hγ small

variable {d : Type} [Fintype d] [DecidableEq d] {ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]}

def Expands (ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]) (Y : Matrix d d (ExtendedRobbaInterval p)) (c : ℕ → Matrix d d (ExtendedRobbaInterval p)) : Prop :=
  ∃ A C δ : ℝ, 0 < δ ∧ (∀ k, ‖c k‖ ≤ A * C ^ k) ∧
    ∀ g, ‖cyclotomicCharSubOne g‖ ≤ δ → HasSum (fun k => cyclotomicCharSubOne g ^ k • c k) (star ρ g Y)

theorem Expands.leibniz {n : ℕ} {Z Y : Matrix d d (ExtendedRobbaInterval p)} {c c' : ℕ → Matrix d d (ExtendedRobbaInterval p)}
    (mem : ∀ i j, Z i j ∈ Lam p (n + 1)) (h : Expands ρ Y c) (h' : Expands ρ (Z * Y) c') :
    ∃ e : ℕ → Matrix d d (ExtendedRobbaInterval p), ∀ k, c' k = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, tI p ^ x.1 • (e x.1 * c x.2) := by
  obtain ⟨A₁, C₁, δ₁, p₁, b₁, s₁⟩ := h
  obtain ⟨A₂, C₂, δ₂, p₂, b₂, s₂⟩ := h'
  choose e A C δ pos bd hs using fun i j => exists_taylor_Lam (mem i j)
  obtain ⟨B, ⟨⟨h₁, h₂⟩, h₃⟩, one⟩ := ((((TaylorAux.eventually_bound p₁ b₁).and
    (TaylorAux.eventually_bound p₂ b₂)).and (Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
      TaylorAux.eventually_bound (pos i j) (bd i j))).and (Filter.eventually_gt_atTop 0)).exists
  refine ⟨fun k => Matrix.of fun i j => e i j k, fun k => ?_⟩
  have := @ExpansionAux.coeff_eq_of_mul p _ (Matrix d d (ExtendedRobbaInterval p)) _ _ matComplete _
    (fun k => tI p ^ k • Matrix.of fun i j => e i j k) c c' B B B B (2 * B)⁻¹
    (fun k => (mat_norm_le_iff (by positivity)).2 fun i j => (h₃ i j).1 k) h₁.1 h₂.1 one.le (by positivity)
    (by field_simp; norm_num) (fun g hg => ⟨Z.map (g • ·), _,
      Pi.hasSum.2 fun i => Pi.hasSum.2 fun j => hs i j g (hg.trans (h₃ i j).2), s₁ g (hg.trans h₁.2), by
      rw [← star_mul_left]; exact s₂ g (hg.trans h₂.2)⟩) k
  simpa only [Matrix.smul_mul] using this

end DeRhamLocal

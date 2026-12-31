import Gln.Reciprocity.AllWeights.PadicHodgeTheory.TateSenTheory.IntervalRingWeights

set_option maxHeartbeats 200000

noncomputable section

open DeRhamLocal Matrix

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime] {d : Type} [Fintype d] [DecidableEq d]

namespace BridgeAux

theorem dvd_smul (g : PadicAbsoluteGaloisGroup₃ p) {k : ℕ} {b : ExtendedRobbaInterval p} (h : tI p ^ k ∣ b) : tI p ^ k ∣ g • b := by
  obtain ⟨c, rfl⟩ := h
  rw [smul_mul', smul_pow', smul_period, Algebra.smul_def, mul_pow]
  exact (dvd_mul_left _ _).mul_right _

theorem isUnit_p : IsUnit (p : ExtendedRobbaInterval p) := by
  have : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [← map_natCast (algebraMap ℚ_[p] (ExtendedRobbaInterval p))]
  exact this.isUnit.map _

variable {A : Type} [CommRing A] [Algebra ℤ_[p] A] {S : Setting p (PadicAbsoluteGaloisGroup₃ p) A} {j : A →+* ExtendedRobbaInterval p} {k m : ℕ}

theorem dvd_of_forall (B : Bridge S j) {a : A} (h : ∀ n, a ∈ S.J k n) : tI p ^ k ∣ j a := by
  obtain ⟨C, hC⟩ := B.bound
  choose u hu v hv e using fun n => Submodule.mem_sup.1 (h n)
  suffices t : Filter.Tendsto (fun n => j (u n)) Filter.atTop (nhds (j a)) by
    have := (isClosed_period_pow_dvd k).mem_of_tendsto t (.of_forall fun n => (B.ker k _).2 (hu n))
    exact this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (AnalyticAux.q_pos (p := p)).le AnalyticAux.q_lt).mul_const C
  rw [zero_mul] at t
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) t
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hv n)
  have : j a - j (u n) = (p : ℚ_[p]) ^ n • j c := by
    rw [← e n, ← hc, Algebra.smul_def, map_add, add_sub_cancel_left, map_mul, map_pow, map_pow, map_natCast, map_natCast,
      mul_comm]
  rw [norm_sub_rev, this, norm_smul, norm_pow, Padic.norm_p]
  exact mul_le_mul_of_nonneg_left (hC c) (by positivity)

theorem exists_scale (B : Bridge S j) {κ : Type} [Fintype κ] (x : κ → ExtendedRobbaInterval p) (k : ℕ) :
    ∃ (m : ℕ) (y : κ → A), ∀ a, tI p ^ k ∣ (p : ExtendedRobbaInterval p) ^ m * x a - j (y a) := by
  choose m y h using fun a => B.dense (x a) k
  refine ⟨Finset.univ.sup m, fun a => (p : A) ^ (Finset.univ.sup m - m a) * y a, fun a => ?_⟩
  have := (h a).mul_left ((p : ExtendedRobbaInterval p) ^ (Finset.univ.sup m - m a))
  rwa [mul_sub, ← mul_assoc, pow_sub_mul_pow _ (Finset.le_sup (f := m) (Finset.mem_univ a)), ← map_natCast j p, ← map_pow j,
    ← map_pow j, ← map_mul j, map_pow j _ (Finset.univ.sup m), map_natCast j p] at this

theorem sum_scale (B : Bridge S j) {κ : Type} [Fintype κ] {x : κ → ExtendedRobbaInterval p} {y : κ → A}
    (h : ∀ a, tI p ^ k ∣ (p : ExtendedRobbaInterval p) ^ m * x a - j (y a)) (c : κ → ℤ_[p]) :
    tI p ^ k ∣ (p : ExtendedRobbaInterval p) ^ m * ∑ a, (c a : ℚ_[p]) • x a - j (∑ a, algebraMap ℤ_[p] A (c a) * y a) := by
  rw [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun a _ => ?_
  rw [map_mul, B.zp, Algebra.smul_def, mul_left_comm, ← mul_sub]
  exact (h a).mul_left _

theorem act_scale (B : Bridge S j) (g : PadicAbsoluteGaloisGroup₃ p) {x : ExtendedRobbaInterval p} {y : A} (h : tI p ^ k ∣ (p : ExtendedRobbaInterval p) ^ m * x - j y) :
    tI p ^ k ∣ (p : ExtendedRobbaInterval p) ^ m * g • x - j (S.σ g y) := by
  have := dvd_smul g h
  have e : g • (p : ExtendedRobbaInterval p) = p := map_natCast (MulSemiringAction.toRingHom (PadicAbsoluteGaloisGroup₃ p) (ExtendedRobbaInterval p) g) p
  rwa [smul_sub, smul_mul', smul_pow', e, ← B.act] at this

theorem mk_eq (B : Bridge S j) {x x' : ExtendedRobbaInterval p} {y y' : A} (h : tI p ^ k ∣ (p : ExtendedRobbaInterval p) ^ m * x - j y)
    (h' : tI p ^ k ∣ (p : ExtendedRobbaInterval p) ^ m * x' - j y') (e : tI p ^ k ∣ x - x') (n : ℕ) :
    Ideal.Quotient.mk (S.J k n) y = Ideal.Quotient.mk (S.J k n) y' := by
  refine Ideal.Quotient.eq.2 (Ideal.mem_sup_left ((B.ker k _).1 ?_))
  have := ((e.mul_left ((p : ExtendedRobbaInterval p) ^ m)).sub h).add h'
  convert this using 1
  rw [map_sub]
  ring

theorem mk_sum {κ : Type} [Fintype κ] (I : Ideal A) (c y : κ → A) :
    ∑ a, c a • Ideal.Quotient.mk I (y a) = Ideal.Quotient.mk I (∑ a, c a * y a) := by
  rw [map_sum]
  rfl

theorem lat_act (B : Bridge S j) {ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]} (g : PadicAbsoluteGaloisGroup₃ p) {Y : Matrix d d (ExtendedRobbaInterval p)} {i l : d} {y : d → A}
    (h : ∀ l, tI p ^ k ∣ (p : ExtendedRobbaInterval p) ^ m * Y i l - j (y l)) {x' : ExtendedRobbaInterval p} {y' : A} (h' : tI p ^ k ∣ (p : ExtendedRobbaInterval p) ^ m * x' - j y')
    (e : tI p ^ k ∣ DeRhamLocal.star ρ g Y i l - x') (n : ℕ) :
    (S.lat (fun g => (ρ g⁻¹)ᵀ) k n).act g (fun l => Ideal.Quotient.mk (S.J k n) (y l)) l = Ideal.Quotient.mk (S.J k n) y' := by
  refine (mk_sum (S.J k n) (fun a => algebraMap ℤ_[p] A (ρ g⁻¹ a l)) fun a => S.σ g (y a)).trans ?_
  refine mk_eq B (sum_scale B (fun a => act_scale B g (h a)) fun a => ρ g⁻¹ a l) h' ?_ n
  convert e using 2
  rw [DeRhamLocal.star, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun a _ => (Algebra.smul_def _ _).trans (mul_comm _ _)

omit [DecidableEq d] in
theorem lat_mv {ι : Type} [Fintype ι] (r : PadicAbsoluteGaloisGroup₃ p → Matrix d d ℤ_[p]) (n : ℕ) (ψ : Matrix ι ι ℤ_[p]) (y : ι → d → A) (a : ι) (l : d) :
    mv A (N := (S.lat r k n).X) ψ (fun a l => Ideal.Quotient.mk (S.J k n) (y a l)) a l =
      Ideal.Quotient.mk (S.J k n) (∑ b, algebraMap ℤ_[p] A (ψ a b) * y b l) :=
  (Finset.sum_apply (M := fun _ : d => A ⧸ S.J k n) l Finset.univ _).trans
    (mk_sum (S.J k n) (fun b => algebraMap ℤ_[p] A (ψ a b)) fun b => y b l)

end BridgeAux

open BridgeAux in
theorem Bridge.kills {A : Type} [CommRing A] [Algebra ℤ_[p] A] {S : Setting p (PadicAbsoluteGaloisGroup₃ p) A} {j : A →+* ExtendedRobbaInterval p} (B : Bridge S j)
    {ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]} {s : Finset ℤ} {k : ℕ} (h : HasWeights s (S.lat (fun g => (ρ g⁻¹)ᵀ) k)) : Kills ρ s k := by
  intro ι _ _ γ ψ x small hψ fix eig a i l
  obtain ⟨e, he⟩ := h
  obtain ⟨m, y, hy⟩ := exists_scale B (fun z : ι × d => x z.1 i z.2) k
  have sum : ∀ (φ : Matrix ι ι ℤ_[p]) a l, tI p ^ k ∣ (p : ExtendedRobbaInterval p) ^ m * (∑ b, (φ a b : ℚ_[p]) • x b) i l -
      j (∑ b, algebraMap ℤ_[p] A (φ a b) * y (b, l)) := fun φ a l => by
    rw [Matrix.sum_apply]
    exact sum_scale B (fun b => hy (b, l)) (φ a)
  have key : ∀ n, (p : A) ^ e * ∑ b, algebraMap ℤ_[p] A (Polynomial.aeval ψ (S.poly γ s) a b) * y (b, l) ∈ S.J k n := fun n => by
    have := he n ι γ ψ (fun a l => Ideal.Quotient.mk (S.J k n) (y (a, l))) (by rwa [Setting.Small, B.chi]) hψ
      ⟨fun g hg a => funext fun l => lat_act B g (fun l => hy (a, l)) (hy (a, l)) (fix g (B.chi g ▸ hg) a i l) n,
        fun a => funext fun l => (lat_act B γ (fun l => hy (a, l)) (sum ψ a l) (eig a i l) n).trans
          (lat_mv _ n ψ (fun a l => y (a, l)) a l).symm⟩ a
    refine Ideal.Quotient.eq_zero_iff_mem.1 (Eq.trans ?_ (congrFun this l))
    exact (congrArg ((p : A) ^ e • ·) (lat_mv _ n _ (fun a l => y (a, l)) a l)).symm
  have t := dvd_of_forall B key
  rw [map_mul, map_pow, map_natCast, (isUnit_p.pow e).dvd_mul_left] at t
  have t' := (sum (Polynomial.aeval ψ (S.poly γ s)) a l).add t
  rwa [sub_add_cancel, (isUnit_p.pow m).dvd_mul_left, Setting.poly, B.chi] at t'

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

import Gln.Reciprocity.FontaineMazur.DeRham.SmallLoss.SectionCount
import Gln.Reciprocity.FontaineMazur.Cover.Curve
import Gln.Reciprocity.FontaineMazur.Zeros.GaloisPairingConductor
import Gln.Reciprocity.FontaineMazur.DeRham.Sections.Transversality
import Gln.Reciprocity.FontaineMazur.DeRham.Sections.RiemannRoch.IntegrableDivisors

noncomputable section

open MeasureTheory Real Set MetricLattice RealFiltration
open scoped BigOperators NNReal

namespace FontaineMazurTheory.DeRham.NoLoss

open Cover

variable {K : Type} {u r σ a d : ℝ}

def intervalDivisor (u r σ : ℝ) : Pt K → ℝ := base ((Ico u (u + r)).indicator fun _ => σ)

theorem slab_eq_zero_of_lt {x : Pt K} (h : x.u < u) : intervalDivisor u r σ x = 0 := by simp [intervalDivisor, base, h.not_ge]

theorem slab_eq_zero_of_ge {x : Pt K} (h : u + r ≤ x.u) : intervalDivisor u r σ x = 0 := by simp [intervalDivisor, base, h.not_gt]

variable [Group K] [SheetGroup K]

theorem isDivisor_intervalDivisor (u r : ℝ) (h : 0 ≤ σ) : IsDivisor (intervalDivisor u r σ : Pt K → ℝ) :=
  BaseCurve.IsDivisor.base ⟨fun _ => indicator_nonneg (fun _ _ => h) _,
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Ico⟩

theorem deg_intervalDivisor (u σ : ℝ) (h : 0 ≤ r) : deg (intervalDivisor u r σ : Pt K → ℝ) = r * σ := by
  rw [intervalDivisor, deg_base, Weil.deg, integral_indicator_const _ measurableSet_Ico]
  simp [h]

variable [Fintype K] {Λ : DepthSpace} {E W B : Bundle Λ} [IsSpace W] {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Cover.Places P law} {S : (Pt K → ℝ) → E.Sub} {Q : Form K} (t : Tensor E W B)

theorem sections_const_eq (h : IsCurve V Q d S) (hσ : 0 ≤ σ) :
    sections t S (Ico u (u + r)) (fun _ => const (-σ)) = t.left (S (intervalDivisor u r σ)) := by
  have ae : σ • Weil.block u (u + r) =ᵐ[volume] (Ico u (u + r)).indicator fun _ => σ := by
    refine .trans (.of_forall fun v => ?_) (indicator_ae_eq_of_ae_eq_set Ico_ae_eq_Ioc.symm)
    simp [Weil.block, indicator_apply]
  have div : IsDivisor (base (σ • Weil.block u (u + r)) : Pt K → ℝ) := BaseCurve.IsDivisor.base
    ⟨fun _ => mul_nonneg hσ (indicator_nonneg (fun _ _ => zero_le_one) _),
      ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ico).congr ae.symm⟩
  rw [sections_scalar t h.toIsPrecurve hσ]
  refine congrArg _ (dist_le_zero.1 (nonpos_of_mul_nonpos_right ((h.dist_le div (isDivisor_intervalDivisor u r hσ)).trans_eq ?_) h.pos))
  refine (deg_base (K := K) fun v => |(σ • Weil.block u (u + r)) v - (Ico u (u + r)).indicator (fun _ => σ) v|).trans ?_
  exact integral_eq_zero_of_ae (ae.mono fun v hv => by simp only [hv, sub_self, abs_zero, Pi.zero_apply])

theorem condition_inf_eq (h : IsCurve V Q d S) (ha : 0 ≤ a) (hr : 0 < r) (room : a * r < d) {y y' : RealFiltration W.Sub} (κ : K)
    (m : y ∈ Icc (const (-a)) (const 0)) (m' : y' ∈ Icc (const (-a)) (const 0)) :
    condition t S (cell (Ico u (u + r)) κ) (y ⊓ y') =
      condition t S (cell (Ico u (u + r)) κ) y ⊓ condition t S (cell (Ico u (u + r)) κ) y' := by
  refine condition_inf t h.toIsPrecurve (Roch.isDivisor_cell _ _ κ) ha ⟨(Ico u (u + r)).indicator fun _ => a,
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Ico, fun x => ?_, ?_⟩ m m'
  · by_cases hx : x.u ∈ Ico u (u + r) <;> by_cases hκ : x.sheet = κ <;> simp [-mem_Ico, cell, base, hx, hκ, ha]
  · rw [← deg_base (K := K)]
    exact (deg_intervalDivisor u a hr.le).trans_lt (by linarith)

theorem val_sections_eq (h : IsCurve V Q d S) (ha : 0 ≤ a) (hr : 0 < r) (room : a * r < d) {y : K → RealFiltration W.Sub}
    (mem : ∀ κ, y κ ∈ Icc (const (-a)) (const 0)) :
    d * val (sections t S (Ico u (u + r)) y) = d + r * 𝔼 κ, (y κ).mean := by
  simpa only [add_sub_cancel_left] using val_sections t h.toIsPrecurve ha (by linarith : u ≤ u + r) mem (by linarith)

theorem exists_contact_le : ∃ C : ℕ, ∀ {K : Type} [Group K] [SheetGroup K] [Fintype K] {Λ : DepthSpace} {E W B : Bundle Λ}
    [IsSpace W] {P : PrimeDepths Λ} {law : FrobeniusLaw K} {V : Cover.Places P law} {S : (Pt K → ℝ) → E.Sub} {Q : Form K}
    (t : Tensor E W B) {M b x σ δ : ℝ} {ℓ : ℕ} {s : Finset ℝ} {r : ℝ → ℝ} {y : ℝ → K → RealFiltration W.Sub},
    IsCurve V Q (M ^ 4) S → Q.ConductorLE M → ℓ.Prime → C ≤ M → 0 < b → M ^ C ≤ exp x → 0 < δ → (s.card : ℝ) ≤ 4 * M →
    (∀ v ∈ s, 0 < r v ∧ r v ≤ 1 / 2 ∧ log b - log M ≤ v ∧ v + r v ≤ log b) →
    (∀ v κ, y v κ ∈ Icc (const (-M)) (const 0) ∧ HtLE (y v κ) (b * M)) → 0 ≤ σ → σ / 2 + 1 / M ^ 16 ≤ M ^ 4 →
    M ^ 4 * contact (δ • P ℓ) (t.left (S (intervalDivisor (log b - log M - 1 / 2) (1 / 2) σ)) ⊓
      s.inf fun v => sections t S (Ico v (v + r v)) (y v)) (t.left (S (intervalDivisor (log b + x) (1 / M ^ 32) (1 / M ^ 16)))) ≤
        b * exp x / M ^ 56 := by
  refine ⟨⌈transverseConstant⌉₊ + 215, ?_⟩
  intro K _ _ _ Λ E W B _ P law V S Q t M b x σ δ ℓ s r y curve conductor hℓ large hb far hδ card within marks hσ room
  push_cast at large
  have T0 := transverseConstant_pos
  have T : transverseConstant + 215 ≤ M := by linarith [Nat.le_ceil transverseConstant]
  have M1 : 1 ≤ M := by linarith
  have M0 : 0 < M := by linarith
  have pow {i j : ℕ} (le : i ≤ j) : M ^ i ≤ M ^ j := pow_le_pow_right₀ M1 le
  have self {j : ℕ} (pos : j ≠ 0) : M ≤ M ^ j := le_self_pow₀ M1 pos
  have x0 : 0 ≤ x := by simpa using (one_le_pow₀ M1).trans far
  have logM := log_nonneg M1
  have θ0 : 0 < 1 / M ^ 16 := by positivity
  have θ1 : 1 / M ^ 16 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ M1) (by positivity)
  have short : 1 / M ^ 32 ≤ 1 / 10 := by gcongr; linarith [self (j := 32) (by omega)]
  have thin := mul_le_mul_of_nonneg_left short θ0.le
  have four := self (j := 4) (by omega)
  have key := contact_inf_sections_le t curve conductor M0.le (s := s.insertNone)
    (u := fun i => i.elim (log b - log M - 1 / 2) id) (r := fun i => i.elim (1 / 2) r) (a := fun i => i.elim σ fun _ => M)
    (y := fun i => i.elim (fun _ => const (-σ)) y) (u₀ := log b) (v := log b + x) (A := 2 * M ^ 4) (H := b * M) hℓ hδ θ0.le
    (by positivity) short (by linarith) (by linarith)
    (by
      rintro (_ | v) hv <;> simp only [Option.elim, id]
      · exact ⟨by norm_num, le_rfl, by linarith, by linarith, by linarith⟩
      · obtain ⟨h1, h2, -, h4⟩ := within v (by simpa using hv)
        exact ⟨h1, h2, h4, by linarith, by linarith [mul_le_mul_of_nonneg_left h2 M0.le]⟩)
    (by
      rintro (_ | v) - κ
      exacts [⟨le_rfl, const_le_const (neg_nonpos.2 hσ)⟩, (marks v κ).1])
    (by
      rintro (_ | v) - κ
      exacts [(htLE_const _).mono (by positivity), (marks v κ).2])
  have inf (f : Option ℝ → B.Sub) : s.insertNone.inf f = f none ⊓ s.inf fun v => f (some v) :=
    eq_of_forall_le_iff fun _ => by simp [Option.forall]
  rw [inf, ← sections_scalar t curve.toIsPrecurve θ0.le] at key
  simp only [Option.elim, id, sections_const_eq t curve hσ, sections_const_eq t curve θ0.le] at key
  refine key.trans ?_
  have logρ : 1 - log (1 / M ^ 32) = 1 + 32 * log M := by simp
  have small : b ≤ b * exp x / M ^ 72 := by
    rw [le_div_iff₀ (by positivity)]; gcongr; exact (pow (by omega)).trans far
  rw [Finset.card_insertNone, logρ, exp_add, exp_log hb]
  set ν := b * exp x
  have ν0 : 0 < ν := by positivity
  calc _ ≤ 5 * M * (M * (ν * (1 / M ^ 16) * (1 / M ^ 32) * (1 / M ^ 16 * (32 * M) + 2 * M ^ 17 * (1 / M ^ 32)) +
        ν / M ^ 72 * (2 * M ^ 4) ^ 2 * (2 * M)) + ν / M ^ 72 * M ^ 10) := by
        gcongr ?_ * (?_ * (_ * (_ * ?_ + 2 * ?_ * _) + ?_ * _ * ?_) + ?_ * ?_)
        all_goals first | exact pow (by omega) | exact self (by omega) | (push_cast; linarith [log_le_sub_one_of_pos M0]) |
          linarith [log_le_sub_one_of_pos M0]
    _ = 215 * (ν / M ^ 61) := by field_simp; ring
    _ ≤ M ^ 5 * (ν / M ^ 61) := by gcongr; linarith [self (j := 5) (by omega)]
    _ = _ := by field_simp

end FontaineMazurTheory.DeRham.NoLoss

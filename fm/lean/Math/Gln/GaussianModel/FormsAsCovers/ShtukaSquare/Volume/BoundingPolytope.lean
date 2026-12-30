import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Main
import Gln.GaussianModel.AllRanks.Toric.Basic

noncomputable section
namespace FormsAsCovers.Blur.Volume
open Grand Chain 𝔸 Hodge MeasureTheory Filter

variable {n : ℕ} {c : Chain n} {φ φ₀ : Test (Fin n) ℝ}

theorem period_eq_zero (h : IsProper c) (z : c.anomaly φ.level = 0) (zero : φ 0 = 0) : period c φ = 0 := by
  classical
  have m : MeasurableSet {x : Fin n → 𝔸 | real x = 0} := (isClosed_singleton.preimage continuous_real).measurableSet
  have lev := φ.hasLevel
  generalize φ.level = N at z lev
  have q : (N : ℚ) ≠ 0 := mod_cast lev.ne_zero
  set ψ := shrink N (bell n) - shrink (N : ℚ)⁻¹ (bell n) with d
  have v {x} (r : real x = 0) : ψ x = (if finite x ∈ lattice (Fin n) (N : ℚ)⁻¹ then 1 else 0) - if finite x ∈ lattice (Fin n) N then 1 else 0 := by
    simp only [d, Test.sub_apply, shrink_apply q, shrink_apply (inv_ne_zero q), bell_apply, map_smul, r, smul_mem_lattice_iff q, smul_mem_lattice_iff (inv_ne_zero q)]; simp
  have e : period c ψ = 0 := by rw [h.period_sub, h.period_shrink q, h.period_shrink (inv_ne_zero q), anomaly_inv, z]; simp
  rw [period_of_zero c (by simp [v]), integral_eq_zero_iff_of_nonneg_ae _ (c.fwd.integrable_early (by simp [v]) _).restrict] at e
  · refine (period_of_zero c zero).trans (setIntegral_eq_zero_of_ae_eq_zero ?_)
    filter_upwards [(ae_restrict_iff' m).1 e] with x e r
    by_contra a
    refine a ((lev.periodic (y := 0) (by simpa using r) ?_).trans zero)
    by_contra b
    simp only [map_zero, sub_zero] at b
    simpa [v r, lev.support a, b] using e r
  refine ae_restrict_of_forall_mem m fun x r => ?_
  simp only [v r, Pi.zero_apply]; split_ifs with a b b <;> try simp
  exact a (one_le_lattice lev.ne_zero (lattice_le_one b)) |>.elim

variable [HasField n]

variable (n) in
def remote : Filter {c : Chain n // c.IsFixed ∧ IsProper c} := comap (fun c => min c.1.leg c.1.mirror.leg) atTop

theorem eventually_anomaly {N : ℕ} (o : N ≠ 0) : ∀ᶠ c in remote n, c.1.anomaly N = 0 ∧ c.1.mirror.anomaly N = 0 := by
  have {c : Chain n} (z : c.z = 0) (l : N < c.leg) : c.anomaly N = 0 := by
    simp [c.anomaly_nat o, z, c.fibreWeight_eq_zero (Nat.not_dvd_of_pos_of_lt o.bot_lt l)]
  exact (tendsto_comap.eventually_gt_atTop N).mono fun c l => (lt_min_iff.1 l).imp (this c.2.2.sharp) (this c.2.2.sharp')

theorem eventually_val_eq (ψ : Exponent n) : ∀ᶠ c in remote n, c.1.val ψ = divisor c.1 ψ.val := by
  filter_upwards [eventually_anomaly ψ.val.level_ne_zero, eventually_anomaly (Test.mirror ψ.val).level_ne_zero] with c a b
  rw [val_apply, c.2.2.G_eq, period_eq_zero c.2.2 a.1 ψ.apply_zero, period_eq_zero c.2.2.mirror b.2 (by simp)]; simp

def hodge (φ₀ : Test (Fin n) ℝ) : Set (Exponent n) := {ψ | ∀ x, 0 ≤ (φ₀ + ψ.val) x ∧ 0 ≤ Test.mirror (φ₀ + ψ.val) x}

theorem exists_bound (two : 2 ≤ frank n) (zero : φ₀ 0 = 1) (mass : ∫ x, φ₀ x = 1) :
    ∃ H, IsPolytope H ∧ ∀ ψ ∈ hodge φ₀, ∀ᶠ c in remote n, (-c.1.val) ψ ≤ H (-c.1.val) := by
  obtain ⟨q, ⟨prime, ⟨ι⟩⟩, halve⟩ := ((frequently_prime n).and_eventually (eventually_divisor_le n two one_half_pos)).exists
  let u (i : Index n q) : Exponent n := ⟨(neighbour ι i)⁻¹ • bell n - bell n, by simp, by
    simp only [Test.sub_apply]; rw [integral_sub (Test.integrable _) (Test.integrable _), Test.integral_act]; simp⟩
  let u₀ : Exponent n := ⟨bell n - φ₀, by simp [zero], by simp [integral_sub (bell n).integrable φ₀.integrable, mass]⟩
  refine ⟨fun G => Finset.univ.sup' Finset.univ_nonempty fun i => G (u i + u i + u₀), .fun_finsetSup' _ fun _ _ => isPolytope_unit _, fun ψ m => ?_⟩
  filter_upwards [eventually_anomaly prime.out.ne_zero, eventually_val_eq ψ, eventually_val_eq u₀, eventually_all.2 fun i => eventually_val_eq (u i)]
    with ⟨c, f, h⟩ z a b e
  obtain ⟨i, l⟩ := halve ι c h f z.1 z.2 1 one_pos
  rw [← divisor_act _ (neighbour ι i)⁻¹, inv_smul_smul, widen_one] at l
  have pos : 0 ≤ divisor c (φ₀ + ψ.val) :=
    add_nonneg (add_nonneg (integral_nonneg fun x => (m x).1) (integral_nonneg fun x => (m x).1)) (integral_nonneg fun x => (m x).2)
  refine Finset.le_sup'_of_le _ (Finset.mem_univ i) ?_
  dsimp only at a b e
  simp only [AddMonoidHom.neg_apply, map_add, a, b, e]
  simp only [u, u₀, h.divisor_sub, h.divisor_add] at pos ⊢
  linarith

end FormsAsCovers.Blur.Volume

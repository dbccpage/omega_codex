import Gln.GaussianModel.Foundations.SlidingFunctions.Values.CellTranslates
import Gln.GaussianModel.Foundations.Motives.GaloisMarks.FarImages

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window log_prime_pos)
open Rules (IsOpenProfile mass comass)

section
variable {L : Lin} [Ranked L] {N X Y : L.Sub Unit}

theorem share_nonneg (N X : L.Sub Unit) : 0 ≤ share N X := div_nonneg (exc_nonneg ..) (sub_nonneg.2 (rk_le_one N))
theorem share_le_one (N X : L.Sub Unit) : share N X ≤ 1 := div_le_one_of_le₀ (sub_le_sub_right (rk_le_one _) _) (sub_nonneg.2 (rk_le_one N))
@[gcongr] theorem share_mono (h : X ≤ Y) : share N X ≤ share N Y := div_le_div_of_nonneg_right (excess_mono₃ h le_rfl) (sub_nonneg.2 (rk_le_one N))
@[simp] theorem share_sup_self : share N (X ⊔ N) = share N X := by simp [share, exc]

end

namespace Stage
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (A : Stage D Z) {h u d P : ℝ} {ψ : Z → ℝ}
  {ω : PrimePlace L}

theorem R_pos : 0 < A.R := by linarith [A.big]
theorem one_le_R : 1 ≤ A.R := by linarith [A.big]
theorem ε_pos : 0 < A.ε := (inv_pos.2 A.R_pos).trans_le A.inv_le
theorem b_pos : 0 < A.b := one_pos.trans_le A.one_le_b
theorem four_le_w : (4 : ℝ) ≤ A.w := by linarith [A.wide, A.one_le_b]
theorem w_pos : (0 : ℝ) < A.w := four_pos.trans_le A.four_le_w
theorem pow_le (m n : ℕ) (l : m ≤ n := by norm_num) : A.R ^ m ≤ A.R ^ n := pow_le_pow_right₀ A.one_le_R l
theorem le_pow (n : ℕ) (l : n ≠ 0 := by norm_num) : A.R ≤ A.R ^ n := le_self_pow₀ A.one_le_R l
theorem gap (m n : ℕ) (l : m < n := by norm_num) : 10000 * A.R ^ m ≤ A.R ^ n := by
  have := A.R_pos; grw [A.big, ← pow_succ', A.pow_le _ n l]

theorem ι_pos : 0 < A.ι := by
  by_contra! n
  exact A.mass_pos.not_ge (integral_nonpos fun z => (A.inner_le z).trans (not_lt.1 fun p => by have := A.pos_mem p; linarith [this.1, this.2]))

theorem ι_le_inv : A.ι ≤ A.R⁻¹ := A.ι_le.trans (inv_anti₀ A.R_pos (A.le_pow 3))
theorem ι_small : A.ι ≤ 1 / 10000 := A.ι_le_inv.trans (A.inv_le.trans A.small)

theorem exp_ι : exp A.ι ≤ 1 + 2 * A.ι := by
  have := abs_exp_sub_one_le (x := A.ι); rw [abs_of_pos A.ι_pos] at this; linarith [(abs_le.1 (this (by linarith [A.ι_small]))).2]

theorem mass_inner_le : mass A.inner ≤ mass A.outer := Rules.mass_mono A.open_inner.profile A.open_outer.profile A.inner_le

theorem mass_outer_le : mass A.outer ≤ A.ι := by
  have m : MeasurableSet (Z.pos ⁻¹' Ioo (-A.t) (A.ι - A.t)) := Z.measurable_pos measurableSet_Ioo
  refine (integral_mono_of_nonneg (g := indicator _ 1) (.of_forall A.open_outer.nonneg) ((integrable_indicator_iff m).2
    (integrableOn_const (by simp [Z.volume_preimage_pos]))) (.of_forall fun z => le_indicator_apply (fun _ => A.outer_le z) fun n => not_lt.1 fun p => n ?_)).trans ?_
  · have := A.pos_mem p; constructor <;> linarith [this.1, this.2]
  · simp [integral_indicator_one m, Measure.real, Z.volume_preimage_pos, A.ι_pos.le]

def μ : ℝ := mass A.outer / A.w
def μ' : ℝ := mass A.inner / A.w

theorem μ'_pos : 0 < A.μ' := div_pos A.mass_pos A.w_pos
theorem μ'_le : A.μ' ≤ A.μ := div_le_div_of_nonneg_right A.mass_inner_le A.w_pos.le
theorem μ_pos : 0 < A.μ := A.μ'_pos.trans_le A.μ'_le
theorem μ_le : A.μ ≤ (1 + A.ε) * A.μ' := by unfold μ μ'; grw [A.mass_le, mul_div_assoc]

theorem isOpen_outer (p : 0 ≤ h) (z) : IsOpenProfile (Z.shift z (h • A.outer)) := (A.open_outer.smul p).shift z
theorem isOpen_inner (p : 0 ≤ h) (z) : IsOpenProfile (Z.shift z (h • A.inner)) := (A.open_inner.smul p).shift z

theorem mul_outer_le (l : h ≤ A.R) : h * mass A.outer ≤ (A.R ^ 2)⁻¹ := by
  have := A.R_pos; have := A.mass_pos.trans_le A.mass_inner_le
  grw [l, A.mass_outer_le, A.ι_le]; field_simp; rfl

theorem mul_outer_le_one (l : h ≤ A.R) : h * mass A.outer ≤ 1 := (A.mul_outer_le l).trans (inv_le_one_of_one_le₀ (one_le_pow₀ A.one_le_R))

theorem mul_inner_le_one (l : h ≤ A.R) : h * mass A.inner ≤ 1 := by
  have := A.R_pos; have := A.mass_pos; grw [l, A.mass_inner_le, A.mul_outer_le_one le_rfl]

theorem fits (l : h ≤ A.R) (z) : mass (Z.shift z (h • A.outer)) < A.w := by simp; linarith [A.mul_outer_le_one l, A.four_le_w]
theorem fits' (l : h ≤ A.R) (z) : mass (Z.shift z (h • A.inner)) < A.w := by simp; linarith [A.mul_inner_le_one l, A.four_le_w]

theorem rk_K (p : 0 ≤ h) (l : h ≤ A.R) (z) : rk (A.K h z) = 1 - h * A.μ := by
  rw [K, A.C.rk_K (A.isOpen_outer p z) (A.fits l z)]; simp [μ, mul_div_assoc]
theorem rk_K' (p : 0 ≤ h) (l : h ≤ A.R) (z) : rk (A.K' h z) = 1 - h * A.μ' := by
  rw [K', A.C.rk_K (A.isOpen_inner p z) (A.fits' l z)]; simp [μ', mul_div_assoc]

@[simp] theorem K_zero (z) : A.K 0 z = ⊤ := eq_of_le_of_rk_le le_top (by simp [A.rk_K le_rfl A.R_pos.le])
theorem on_K (h z) : On A.Sᶜ (A.K h z) := On.mono (A.C.on_K ..) A.disjoint.subset_compl_left
theorem on_K' (h z) : On A.Sᶜ (A.K' h z) := On.mono (A.C.on_K ..) A.disjoint.subset_compl_left

theorem K_anti (p : 0 ≤ u) (k : u ≤ h) (l : h ≤ A.R) (z) : A.K h z ≤ A.K u z :=
  A.C.K_anti (A.isOpen_outer p z) (A.isOpen_outer (p.trans k) z) (A.fits l z) fun _ => mul_le_mul_of_nonneg_right k (A.open_outer.nonneg _)

theorem K_le_K' (p : 0 ≤ u) (k : u ≤ h) (l : h ≤ A.R) (z) : A.K h z ≤ A.K' u z :=
  A.C.K_anti (A.isOpen_inner p z) (A.isOpen_outer (p.trans k) z) (A.fits l z) fun _ => mul_le_mul k (A.inner_le _) (A.open_inner.nonneg _) (p.trans k)

theorem uniformContinuous_K (p : 0 ≤ h) (l : h ≤ A.R) : UniformContinuous (A.K h) :=
  A.C.uniformContinuous_K (A.open_outer.smul p) (by simpa using A.fits l 1)
theorem uniformContinuous_K' (p : 0 ≤ h) (l : h ≤ A.R) : UniformContinuous (A.K' h) :=
  A.C.uniformContinuous_K (A.open_inner.smul p) (by simpa using A.fits' l 1)

private theorem ht_cell (o : IsOpenProfile ψ) (s : ∀ z, ψ z ≤ A.outer z) (e : A.C.energy ψ ≤ .ofReal (A.R * mass ψ * exp (-A.t))) (p : 0 < h) (l : h ≤ A.R)
    (z) (f : mass (Z.shift z (h • ψ)) < A.w) :
    Bdl (A.C.K A.w (Z.shift z (h • ψ))) ∧ ht (A.C.K A.w (Z.shift z (h • ψ))) ≤ A.R ^ 3 * exp (Z.pos z - A.t) * (h * (mass ψ / A.w)) := by
  have := A.R_pos; have := A.w_pos; have := Rules.mass_nonneg o.profile
  rw [Rules.mass_shift] at f
  have n : A.C.energy (h • ψ) ≠ ⊤ := A.C.energy_const_smul o p ▸ ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top (by simp) e)
  have c : comass ψ ≤ 2 * exp (-A.t) * mass ψ := by
    rw [mass, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (Z.exp_pos x).le (o.nonneg x)) (o.profile.integrable.const_mul _) (.of_forall fun x => ?_)
    obtain k | k := (o.nonneg x).eq_or_lt
    · simp [← k]
    refine mul_le_mul_of_nonneg_right ?_ k.le
    grw [Flow.exp, show Z.pos x ≤ A.ι + -A.t by linarith [(A.pos_mem (k.trans_le (s x))).2], exp_add, show exp A.ι ≤ 2 by linarith [A.exp_ι, A.ι_small]]
  refine (A.C.ht_K_shift (o.smul p.le) f n z).imp_right fun k => ?_
  have := Z.exp_pos z
  grw [k, A.C.ht_K_le (o.smul p.le) f n, Rules.comass_smul, c, A.C.energy_const_smul o p, ENNReal.toReal_ofReal_mul _ _ (by positivity),
    ENNReal.toReal_le_of_le_ofReal (by positivity) e]
  calc _ = (2 * A.w + h * A.R) * exp (Z.pos z - A.t) * (h * (mass ψ / A.w)) := by rw [sub_eq_add_neg, exp_add, Flow.exp]; field_simp
    _ ≤ _ := by gcongr; grw [A.w_le, l]; nlinarith [A.gap 2 3, A.gap 1 3]

theorem ht_K (p : 0 ≤ h) (l : h ≤ A.R) (z) : Bdl (A.K h z) ∧ ht (A.K h z) ≤ A.R ^ 3 * exp (Z.pos z - A.t) * (h * A.μ) := by
  obtain rfl | p := p.eq_or_lt
  · simp
  · exact A.ht_cell A.open_outer (fun _ => le_rfl) A.energy_outer p l z (A.fits l z)

theorem ht_K' (p : 0 < h) (l : h ≤ A.R) (z) : Bdl (A.K' h z) ∧ ht (A.K' h z) ≤ A.R ^ 3 * exp (Z.pos z - A.t) * (h * A.μ') :=
  A.ht_cell A.open_inner A.inner_le A.energy_inner p l z (A.fits' l z)

structure At (ω : PrimePlace L) : Prop extends LiesOver D ω.1 ω.2 where
  sharp : A.C.SharpAt ω.1 ω.2

theorem ae_at {p} (g : p ∈ A.C.good) : ∀ᵐ v ∂placesOver D p, A.At (p, v) := by
  filter_upwards [ae_liesOver D p, A.C.sharp g] with v a b using ⟨a, b⟩

theorem ae_window (f : A.R ≤ exp P) {ι} : ∀ᵐ ω ∂window D ι P, A.At ω := Marks.ae_window fun p m =>
  A.ae_at (A.good p (f.trans ((le_log_iff_exp_le (Integers.prime_pos p)).1 m.1)))

theorem window_le (f : A.R ≤ exp P) : (window D 1 P).real univ ≤ 2 := by linarith [(abs_le.1 (A.weight f)).2, A.small]

variable {A} in
theorem At.crosses (o : A.At ω) (p : 0 ≤ u) (q : 0 < d) (e : u + d ≤ h) (l : h ≤ A.R) (z) (k : ℕ) :
    ReductionLE ω.2 (D.thick d (Z.pos z - A.t) ω) (A.K h z) (A.K' u (z * A.C.frob ω ^ k)) := by
  rw [PrimeDivisors.thick, mul_right_comm d]
  refine o.sharp.crossing k (A.isOpen_outer (by linarith) z) (A.isOpen_inner p _) (A.fits l z) (by positivity) fun x => ?_
  change 0 < u * A.inner _ → u * A.inner _ + _ ≤ h * A.outer (x * z⁻¹)
  rw [Prod.mk.eta, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
  intro s
  have a := A.outer_eq (pos_of_mul_pos_right s p)
  have b := (A.pos_mem (a ▸ one_pos)).1
  grw [A.inner_le, a, Flow.exp, mul_div_assoc, ← exp_sub, exp_le_one_iff.2 (by simp at b; linarith)]; simpa

@[fun_prop] theorem bddFlags_Y : BddFlags A.Y := ⟨A.measurable_Y, A.b, fun z => sqrt_le_iff.2 ⟨A.b_pos.le,
  (integral_mono_ae (A.Y z).integrable_sq (integrable_const (A.b ^ 2)) (Eventually.mono (A.cellLawSupportedInIcc z) fun _ k => sq_le_sq' k.1 k.2)).trans (by simp)⟩⟩

end GaussianFoundations.SlidingFunctions.Cells.Stage

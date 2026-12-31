import Gln.GaussianModel.Foundations.Motives.PolynomialValues.Lattice
import Gln.GaussianModel.Foundations.Motives.PolynomialValues.Jets
import Gln.GaussianModel.Foundations.Motives.Averages.Basic

noncomputable section
namespace GaussianFoundations.Motives.Background.Sees
open Filter Topology MeasureTheory Places Set GaussianFoundations.Flag Values Sheaf
open Integers (placesOver PrimePlace weight_pos)
open Rules (mass)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {C : Curve D Z} {w : ℕ} {S : Background C w}
  {ι : Type} [Fintype ι] {α : ι → Z → ℝ} {ξ δ a τ H : ℝ} {l : Nat.Primes →₀ ℝ} {m : ι → PrimePlace L → L.SubspaceFlag} {X V : L.Sub Unit} {Q : ℝ → L.Sub Unit}
  {g : ι} (h : S.Sees ξ δ α l m)

def tilt (D : PrimeDivisors L Nat.Primes) (l : Nat.Primes →₀ ℝ) (s : ℝ) (m : PrimePlace L → L.SubspaceFlag) (V : L.Sub Unit) : ℝ :=
  s * (∫ ω, response ω.2 (markOrder D l s ω) (m ω) (ind V) ∂loads D l) - ht V

include h

theorem mass_lt : ∑ g, mass (α g) < w := h.probe.mass_lt (mod_cast S.width_pos)
theorem bundle_kernel_average (g) : Bdl (C.K w (α g)) := h.probe.bundle_kernel_jets h.mass_lt g
theorem small : δ ≤ 1 / 2 := by nlinarith [h.probe.small]

theorem exists_thin (g) : ∃ θ : Nat.Primes → ℝ, (∀ p, 0 ≤ θ p) ∧ ∫ ω, θ ω.1 ∂loads D l ≤ δ ^ 2 * w ∧
    ∀ p z, 0 < l p → α g z * (Real.log p / p) ≤ θ p * l p := by
  have n := (h.avg g).1
  have W : 0 ≤ ∑ p ∈ l.support, Real.log p / p := Finset.sum_nonneg fun p _ => (weight_pos p).le
  refine ⟨fun p => δ ^ 2 * w / (∑ p ∈ l.support, Real.log p / p) * (Real.log p / p) / l p, fun p => by have := n p; positivity, ?_, fun p z q => ?_⟩
  · rw [integral_loads n le_rfl (integrable_loads.2 fun _ _ => by dsimp only; exact integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul]
    rw [Finset.sum_congr rfl fun p m => mul_div_cancel₀ _ (Finsupp.mem_support_iff.1 m), ← Finset.mul_sum, div_mul_comm]
    exact mul_le_of_le_one_left (by positivity) (div_self_le_one _)
  · rw [div_mul_cancel₀ _ q.ne']
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (Finset.sum_pos (fun p _ => weight_pos p) ⟨p, by simp [q.ne']⟩)).2 (h.thin g z)) (weight_pos p).le

variable [Averages L]

theorem mean_eq (g) : (average D l (Real.exp ξ) (m g)).mean = 0 := by simp [mean_average (h.avg g), (h.isMark g _).2]
theorem on (g τ) : On C.sitesᶜ (average D l (Real.exp ξ) (m g) τ) := on_average (h.avg g) (fun ω => (h.isMark g ω).3) τ
theorem indep (g τ ψ) : Indep (C.K w ψ) (average D l (Real.exp ξ) (m g) τ) := On.indep_compl (C.on_K ..) (h.on g τ)

theorem average_exp_lawSupportedIn (g) : (average D l (Real.exp ξ) (m g)).LawSupportedIn (Icc (-S.top - δ ^ 2 * w) (S.top + δ ^ 2 * w)) :=
  have := le_of_abs_le h.load
  ((h.avg g).average_lawSupportedIn (.of_forall fun ω => (h.isMark g ω).1)).mono (Icc_subset_Icc (by linarith) (by linarith))

theorem surplus_low (g) (t : τ ≤ -S.top - δ ^ 2 * w) : surplus (average D l (Real.exp ξ) (m g)) τ = -τ := by
  rw [surplus_of_le ((h.average_exp_lawSupportedIn g).mono fun _ k => t.trans k.1), h.mean_eq, zero_sub]

theorem surplus_high (g) (t : S.top + δ ^ 2 * w ≤ τ) : surplus (average D l (Real.exp ξ) (m g)) τ = 0 :=
  surplus_of_ge ((h.average_exp_lawSupportedIn g).mono fun _ k => k.2.trans t)

theorem le_tilt (s : X ≤ S.sections) (z : Vanishes D {p | l p = 0} (a * Real.exp ξ) X (C.K w (α g))) (b : Bdl V) (le : C.K w (α g) ≤ V) :
    ht (X ⊓ V) - ht X + (a + S.top - δ ^ 2 * w) * Real.exp ξ * exc X V ≤
      tilt D l (Real.exp ξ) (m g) (X ⊔ V) - tilt D l (Real.exp ξ) (m g) V + 4 * δ ^ 2 * w * Real.exp ξ * (1 - rk (C.K w (α g))) := by
  have ⟨hB, A⟩ := And.intro S.bound_pos (h.avg g)
  obtain ⟨J, j, eJ⟩ := exists_depth D l.support (fun p => 2 * S.bound * (Real.exp ξ * l p)) fun p _ => by have := A.1 p; positivity
  obtain ⟨e, ie, le', cr⟩ := h.crosses g
  obtain ⟨θ, θ0, lθ, thin⟩ := h.exists_thin g
  have iθ : Integrable (fun ω => θ ω.1) (loads D l) := (IsMarks.of_prime id).integrable θ
  have iS := (integrable_const (μ := loads D l) (rk (X ⊔ V))).sub
    (integrable_shareTo (sheaf X ⊔ sheaf V) measurable_snd ((measurable_markOrder (D := D) (w := l) (Real.exp ξ)).const_mul (2 * S.bound)))
  have iR := (A.integrable (ind (X ⊔ V))).sub (A.integrable (ind V))
  have iE := (ie.const_mul (3 * S.bound)).add iθ
  have h1 := z.liouville j (disjoint_left.2 (by simp)) b le
  rw [show rk (X ⊔ V) * (∫ v, J v) - lenMod J (sheaf X ⊔ sheaf V) = Real.exp ξ * (2 * S.bound * _) from
    (eJ ..).trans (.trans (by simp only [Finset.mul_sum, Pi.sub_apply, markOrder]; exact Finset.sum_congr rfl fun p _ => by ring_nf)
      (congrArg (fun x => Real.exp ξ * (2 * S.bound * x)) (integral_loads A.1 le_rfl iS).symm))] at h1
  have h2 := integral_mono_ae (((integrable_const (S.bound * exc X V)).sub iR).sub (iE.mul_const (1 - rk (C.K w (α g))))) (iS.const_mul (2 * S.bound)) <|
    ae_loads.2 fun p lp => by
      filter_upwards [ae_loads.1 cr p lp, ae_liesOver D p, eventually_imp_distrib_left.2 (C.crossing_above (p := p))] with v cr o K3
      have u := weight_pos p
      refine (h.isMark g _).le_colength (mul_pos (mul_pos A.2 lp) o.1) hB o.regular (C.on_K ..) z.1 b le
        ((le_or_gt 1 (e (p, v))).imp (fun n => by dsimp; nlinarith [θ0 p]) fun n => ?_)
      obtain ⟨good, i, d, k⟩ := cr n
      have e0 : 0 ≤ e (p, v) := nonneg_of_mul_nonneg_right ((rampDist₁_nonneg ..).trans d) hB
      refine ⟨_, 2 * S.bound * e (p, v) + θ p, S.isMark i, add_nonneg (by positivity) (θ0 p), by dsimp [markOrder] at d ⊢; linarith, fun τ t q =>
        ⟨_, C.on_K .., s.trans (S.isSections.le i τ t), ?_⟩⟩
      convert K3 good (ξ := ξ) ((S.profiles.1 i).smul (sub_nonneg.2 t.2)) (h.probe.isOpen g) (h.probe.isShort g) (S.mass_smul_lt i (by linarith [t.1]))
        (div_pos (mul_pos q lp) u) fun z n => ⟨(h.probe.pos_mem n).1, ?_⟩ using 1
      · generalize Real.log p / p = u at *; field_simp
      · rw [← le_sub_iff_add_le', div_le_iff₀ u, Pi.smul_apply, smul_eq_mul]
        linarith [thin p z lp, mul_le_mul_of_nonneg_left (k z n) (sub_nonneg.2 t.2), mul_le_mul_of_nonneg_left t.1 (mul_nonneg e0 lp.le)]
  rw [integral_sub' ((integrable_const _).sub iR) (iE.mul_const _), integral_sub' (integrable_const _) iR, integral_sub' (A.integrable _) (A.integrable _),
    integral_const, integral_mul_const, integral_add' (ie.const_mul _) iθ, integral_const_mul, integral_const_mul, loads_real_univ A.1, smul_eq_mul] at h2
  have r := mul_nonneg A.2.le (sub_nonneg.2 (rk_le_one (C.K w (α g))))
  unfold tilt
  linarith [mul_le_mul_of_nonneg_left h2 A.2.le, mul_le_mul_of_nonneg_left le' r, mul_le_mul_of_nonneg_left lθ r,
    mul_le_mul_of_nonneg_left (neg_le_of_abs_le h.load) (mul_nonneg A.2.le (exc_nonneg X V))]

theorem tilt_sup (g) (b : Bdl V) (o : On C.sitesᶜ V) :
    tilt D l (Real.exp ξ) (m g) (C.K w (α g) ⊔ V) = (1 - rk (C.K w (α g))) * tilt D l (Real.exp ξ) (m g) V - (1 - rk V) * ht (C.K w (α g)) := by
  rw [tilt, tilt, (On.indep_compl (C.on_K ..) o).ht_sup (h.bundle_kernel_average g) b,
    integral_congr_ae ((ae_markOrder_pos (h.avg g).2).mono fun ω p => (h.isMark g ω).response_ind_sup_eq_mul p S.bound_pos (C.on_K w (α g)) o), integral_const_mul]
  ring

variable [Averages.Quotients L] [PrimeWeights]

def spread (C : Curve D Z) (w : ℕ) (ξ δ : ℝ) (α : Z → ℝ) : ℝ := ht (C.K w α) - (1 - 2 * δ ^ 2) * (w * Real.exp ξ) * (1 - rk (C.K w α))

theorem tilt_le (b : Bdl V) (le : C.K w (α g) ≤ V) (τ) : tilt D l (Real.exp ξ) (m g) V + ht (C.K w (α g)) ≤ spread C w ξ δ (α g) + Real.exp ξ *
    ((1 - rk (C.K w (α g))) * surplus (average D l (Real.exp ξ) (m g)) τ + (τ + (1 - 2 * δ ^ 2) * w) * (rk V - rk (C.K w (α g)))) := by
  have h1 := Averages.Quotients.le ((1 - 2 * δ ^ 2) * (w * Real.exp ξ)) (h.avg g) (fun ω => (h.isMark g ω).3) (by simpa using C.on_K w (α g)) (h.bundle_kernel_average g) b le
  have h2 : h0 (C.K w (α g)) ⊤ (-((1 - 2 * δ ^ 2) * (w * Real.exp ξ))) ≤ spread C w ξ δ (α g) := h0_le (isSubbundlePair_top (h.bundle_kernel_average g)) fun X b l _ => by
    unfold spread; linarith [h.probe.le_slopes (mod_cast S.width_pos) b l]
  have h3 := mul_le_mul_of_nonneg_left (Values.meanOn_le (h.mean_eq g) (fun t => (h.indep g t _).symm) le τ) (Real.exp_pos ξ).le
  unfold tilt; linarith

omit [Averages L] [Averages.Quotients L] in
theorem sum_spread_le :
    ∑ g, (spread C w ξ δ (α g) + 4 * δ ^ 2 * w * Real.exp ξ * (1 - rk (C.K w (α g)))) ≤ 9 * δ ^ 2 * (∑ g, mass (α g)) * Real.exp ξ := by
  have hw := S.width_pos
  have j := h.probe.jets (w := w) (mod_cast hw)
  simp only [spread]
  grw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, j.sum_eq, j.ht_le]
  apply le_of_eq; field_simp; ring

theorem mul_sum_excess_average_le (s : X ≤ S.sections) (z : ∀ g, Vanishes D {p | l p = 0} (a * Real.exp ξ) X (C.K w (α g)))
    (t : Trimmed (δ ^ 2 * (∑ g, mass (α g)) * Real.exp ξ) X) (τ) :
    (a - (w - S.top + τ)) * ∑ g, exc X (C.K w (α g) ⊔ average D l (Real.exp ξ) (m g) τ) ≤ 9 * δ ^ 2 * ∑ g, mass (α g) := by
  refine le_of_mul_le_mul_right (le_trans ?_ h.sum_spread_le) (Real.exp_pos ξ)
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun g _ => ?_
  have bY := isBundle_average (h.avg g) τ
  have b := Bdl.sup (h.bundle_kernel_average g) bY
  have h1 := h.le_tilt s (z g) b le_sup_left
  have h2 := h.tilt_le (Bdl.sup t.1 b) (le_sup_of_le_right le_sup_left) τ
  have h3 := (t.mono (H' := δ ^ 2 * w * Real.exp ξ) (by grw [h.mass_lt])).ht_sub_ht_inf_le_mul_exc b
  have h4 := mul_le_mul_of_nonneg_left (h.probe.le_slopes (mod_cast S.width_pos) (h.bundle_kernel_average g) le_rfl) (rk_nonneg (average D l (Real.exp ξ) (m g) τ))
  rw [h.tilt_sup g bY (h.on g τ), tilt.eq_1 _ _ _ _ (average D l _ _ τ), integral_rampPairing_step (h.avg g), mul_add,
    mul_div_cancel₀ _ (Real.exp_ne_zero ξ)] at h1
  rw [← meanOn_self] at h2
  simp only [exc, (h.indep g τ _).rk_sup] at h1 h3 ⊢
  unfold spread at *; linarith

theorem below (s : X ≤ S.sections) (z : S.Deep ξ δ α l τ X) (t : Trimmed (δ ^ 2 * (∑ g, mass (α g)) * Real.exp ξ) X) :
    w * ∑ g, exc X (C.K w (α g) ⊔ average D l (Real.exp ξ) (m g) (τ - δ * w)) ≤ 18 * δ * ∑ g, mass (α g) := by
  have p := h.pos
  have n : 0 ≤ ∑ g, exc X (C.K w (α g) ⊔ average D l (Real.exp ξ) (m g) (τ - δ * w)) := Finset.sum_nonneg (by simp)
  refine le_of_mul_le_mul_left ?_ p
  linarith [h.mul_sum_excess_average_le s z t (τ - δ * w), mul_le_mul_of_nonneg_left h.small (mul_nonneg (mul_pos p S.width_pos).le n)]

theorem rk_le (s : X ≤ S.sections) (z : S.Deep ξ δ α l τ X) (t : ht X ≤ δ * (∑ g, mass (α g)) * Real.exp ξ) :
    w * rk X ≤ meanAbove α (fun g => average D l (Real.exp ξ) (m g)) τ + 7 * δ * w := by
  have ⟨hw, μ, p⟩ := And.intro S.width_pos (And.intro h.probe.mass_pos h.pos)
  have j := h.probe.jets (w := w) (mod_cast hw)
  obtain ⟨Y, y, c⟩ := j.count (z j.nonempty.some).1
  have k g : ht (Y g ⊓ C.K w (α g)) - ht (Y g) ≤ Real.exp ξ / w * (mass (α g) * surplus (average D l (Real.exp ξ) (m g)) τ) +
      (spread C w ξ δ (α g) + 4 * δ ^ 2 * w * Real.exp ξ * (1 - rk (C.K w (α g)))) := by
    have h1 := h.le_tilt ((y g).2.trans s) ((z g).of_le (y g).1 (y g).2) (h.bundle_kernel_average g) le_rfl
    have h2 := h.tilt_le (Bdl.sup (y g).1 (h.bundle_kernel_average g)) le_sup_right τ
    have h3 := h.tilt_sup g Bdl.bot (On _).bot
    have e : (ind ⊥ : L.SubspaceFlag) = 0 := Flag.ext fun t => by rw [← const_zero, const_apply]; simp [ind_apply]
    simp [tilt.eq_1 _ _ _ _ ⊥, e, rk_bot] at h3
    rw [div_mul_comm, mul_div_right_comm, ← h.probe.one_sub_rank_eq_mass_div h.mass_lt]
    unfold exc at *; linarith
  grw [Finset.sum_le_sum fun g _ => k g, Finset.sum_add_distrib, h.sum_spread_le, ← Finset.mul_sum, t] at c
  rw [show ∑ g, mass (α g) * surplus (average D l (Real.exp ξ) (m g)) τ = meanAbove α (fun g => average D l (Real.exp ξ) (m g)) τ * _ from
    (div_mul_cancel₀ _ μ.ne').symm] at c
  field_simp at c
  linarith [mul_le_mul_of_nonneg_left h.small (mul_pos p hw).le]

end GaussianFoundations.Motives.Background.Sees

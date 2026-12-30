import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.TwistBounds
import Gln.GaussianModel.RationalPoints.Construction.Poincare.BellInequalityValue

noncomputable section
namespace GaussianFoundations.Points.Construction.Poincare
open Lin.Sub Zeros MeasureTheory Filter Topology Herm
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] [Ground k] [Uncountable k] {ι κ E Ω : Type} [Finite ι] [Finite κ] [MeasurableSpace Ω]
  [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E] {K : Lin} [Ranked K] [Module k K.M] [Linear k K]
  {W : FlatSheaf k (Fin 2 → E) K} {e : S.N} (P : Pair W e Ω) {B B' : Set Ω} {H : ℕ+} {s : Fin 2 → ℝ} [S.Growth]

theorem eventually_roomy (e : S.N) (a : Fin 2 → GaussianInt) (φ : ℝ) {s : ℝ} (p : 0 ≤ s) :
    ∀ᶠ C : ℝ in atTop, ∀ (v : ℂ) (c : ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop, ∃ r > 0, Room e r ∧
      ∀ x : Chern, ‖x‖ ≤ ε * n ^ 2 + 1 → Roomy e ![ε * n ^ 4, s] ((params C φ v n).shift (‖e‖ ^ 2) x) (n • a) (c / n ^ 2) r := by
  obtain ⟨R, pos, room⟩ := exists_room (ℝ ∙ e)
  have lim : Tendsto (fun C : ℝ => (C + -2) / 2) atTop atTop := (tendsto_atTop_add_const_right _ _ tendsto_id).atTop_div_const two_pos
  filter_upwards [lim.eventually_gt_atTop 0, lim.eventually_ge_atTop (R * ‖e‖), lim.eventually_ge_atTop (R * ((|φ| + 2 / ‖e‖ ^ 2) * ‖e‖)),
    eventually_all.2 fun i => lim.eventually_ge_atTop (1 + 4 * (a i).norm * s)] with C h₀ h₁ h₂ h₃ v c
  filter_upwards [Ioo_mem_nhdsGT one_pos, nhdsWithin_le_nhds (((continuous_const_mul c).tendsto' 0 0 (by simp)).eventually_le_const one_pos)] with ε ⟨z, l⟩ (small : c * ε ≤ 1)
  filter_upwards [eventually_ge_atTop 1] with n big
  have one : (1 : ℝ) ≤ n ^ 2 := one_le_pow₀ (mod_cast big)
  have mem := Submodule.mem_span_singleton_self (R := ℝ) e
  refine ⟨(C + -2) / 2 * n ^ 2, by positivity, room _ mem _ (by nlinarith), fun x b => ?_⟩
  have le j : |x j| ≤ 2 * n ^ 2 := (norm_le_pi_norm x j).trans (by nlinarith)
  refine ⟨fun j => by fin_cases j <;> simp <;> positivity, fun i => ?_, room _ (Submodule.smul_mem _ _ mem) _ ?_, ?_⟩
  · refine le_of_eq_of_le (b := (c * ε + 4 * (a i).norm * s) * n ^ 2) ?_ (by grw [small, h₃ i])
    simp [-GaussianInt.intCast_real_norm]; field_simp
  · simp only [norm_smul, Params.shift, params, Real.norm_eq_abs]
    grw [← h₂, abs_add_le, abs_div, le, abs_mul, abs_sq, abs_sq]; apply le_of_eq; ring
  · have := abs_le.1 (le (0, 0)); have := abs_le.1 (le (0, 1))
    simp only [Params.shift, params]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

variable [Complete K]

set_option maxHeartbeats 800000 in
theorem Pair.eventually_attained (bdd : BddAbove (P.η 1 '' B)) (a : Fin 2 → GaussianInt) (φ : ℝ) :
    ∀ᶠ C : ℝ in atTop, ∀ (v : ℂ) (c : ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop, ∃ R ≥ 0, ∀ B', MeasurableSet B' → B' ⊆ B → (∀ ω ∈ B', P.η 0 ω ≤ ε * n ^ 4) →
      ∀ x : Chern, ‖x‖ ≤ ε * n ^ 2 + 1 → ∀ t, t = (params C φ v n).shift (‖e‖ ^ 2) x → ∀ (pos : 0 < t.A) (ι : Type) [Finite ι]
      (P₁ P₂ : (Fin 2 → M k) → Submodule k (ι → k)) (H : ℕ+), ∀ w > 0, Bundles P₁ P₂ t H w (c / n ^ 2) → w * Nat.card ι = t.ℓ ^ 2 →
        let G := P.sections.on t.A pos
        let Y₁ := P.sheaf B' H P₁ fun _ => ⊤
        let Y₂ := P.sheaf B' H P₂ fun p => pencil (M.row (n • a) p)
        let X := G.Φ Y₁ ⊔ G.Φ Y₂ ⊓ (G.T t.a).pow _
        let p := (P.axis 1, t.φ • (⟨e, P.mem⟩ : P.N))
        G.Ψ t.a Y₂ = G.Φ Y₂ ⊓ (G.T t.a).pow _ ∧ (∀ q, G.sheaf.Fin q X) ∧ G.test p t.a t.s t.b Y₁ Y₂ = -G.sheaf.ht p X - t.s * rk X ∧
        w * G.sheaf.ht p X ≤ R * P.Λ.law.real B' ∧ w * G.sheaf.ht (0, ⟨e, P.mem⟩) X ≤ R * P.Λ.law.real B' ∧
        ∀ q, rk Y₂ = Module.finrank k (P₂ q) * P.Λ.law.real B' ∧
          t.A * rk (G.Φ Y₂ ⊓ (G.T t.a).pow _) = Module.finrank k (P₂ q) * ∫ ω in B', t.a - n ^ 2 * Complex.normSq (a 0) * P.η 1 ω ∂P.Λ.law := by
  obtain ⟨s, z, le⟩ := bdd.exists_ge 0
  refine (eventually_roomy e a φ z).mono fun C h v c => (h v c).mono fun ε h => h.mono fun n ⟨r, p, room, h⟩ => ?_
  refine ⟨(2 * r + ‖e‖ ^ 2 / r) * (2 * (params C φ v n).ℓ ^ 2), by positivity, fun B' m sub small x b t eq pos ι _ P₁ P₂ H w hw f card => ?_⟩
  have bd := P.bounded m small fun ω k => le _ ⟨ω, sub k, rfl⟩
  have roomy := eq ▸ h x b
  have ready := (bd.test_eq f roomy pos).1
  simp only [P.sheaf_eq f.fst (.const ⊤), P.sheaf_pencil f.snd]
  refine ⟨ready.eq ready.s₂, fun q => Class.sup _ ((P.sections.on t.A pos).fin_Φ q.2 (P.fin_on _ _ q.1 _)) (fin_sec _ (P.fin_on _ _ q.1 _) q.2 _), ?_⟩
  have size : w * rk (P.on B' H (times P₁ fun _ => ⊤) ⊔ P.on B' H (times P₂ (secondPencil ((H : ℕ) • n • a)))) ≤ 2 * t.ℓ ^ 2 * P.Λ.law.real B' := by
    grw [sup_le (P.on_le _) (P.on_le _), ← card, rk_pow, P.Λ.rk_eq m]; apply le_of_eq; simp; ring
  rw [← ready.eq ready.s₂, show (params C φ v n).ℓ = t.ℓ by rw [eq]; rfl, mul_assoc (_ + _)]
  obtain ⟨l₁, l₂, l₃, l₄⟩ := roomy.le
  refine ⟨ready.attained (φ := t.φ • ⟨e, P.mem⟩) roomy.room (by linarith) (by linarith), ?_, ?_, fun q => ⟨?_, ?_⟩⟩
  · grw [← size, ready.ht_le (φ := t.φ • ⟨e, P.mem⟩) roomy.room, mul_left_comm, ← two_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (mul_nonneg hw.le (rk_nonneg _))
  · grw [← size, mul_left_comm, (eq_inv_mul_iff_mul_eq₀ pos.ne').2 (ready.ht_pure (φ := ⟨e, P.mem⟩) room), sub_le_self _ (rk_nonneg _)]
    rw [mul_comm (rk _), ← mul_assoc t.A⁻¹, inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_add_of_nonneg_of_le (by positivity) (by gcongr; linarith)) (rk_nonneg _)) hw.le
  · rw [P.rk_times m f.snd (pencil_bundle _) q, Vect.of_pencil]; simp
  · obtain ⟨j, d, -, cls⟩ := f.right
    have deg := P.deg_axis m ((Vect.of_eq (times_bundle f.snd (pencil_bundle _))).symm.trans (of_times f.snd cls ((H : ℕ) • n • a))) H 0
    have (g : Gram) : slope 0 g (-(d • square (Pi.single (1, 0) 1) + square (second ((H : ℕ) • n • a)))) / H ^ 2 = -(n ^ 2 * Complex.normSq (a 0) * (g 1 1).re) := by
      simp [weight, Fintype.sum_prod_type, second, Complex.normSq_apply]; field_simp; ring
    simp only [this, integral_neg, LPoint.bot, FlatSheaf.ht_bot] at deg
    rw [ready.rank ready.s₂, P.rk_times m f.snd (pencil_bundle _) q, ← Vect.rank_of f.snd, cls, Vect.of_pencil,
      integral_sub (integrable_const _) ((P.integrable_η 1).restrict.const_mul _)]
    linear_combination (norm := skip) deg
    simp [η]; ring

end GaussianFoundations.Points.Construction.Poincare

import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Different.ExactFormula
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Different.Kernels
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Geometry

set_option maxHeartbeats 800000

noncomputable section
namespace FormsAsCovers.Blur
open GaussianFoundations.Laurent QuaternionForms Filter Topology Function
open Grand.Variety (ev)
open scoped ENNReal

theorem Space.flat_of {R : Type} [Sections R] (Y : Space R) (cont : Continuous fun t => Y.len (Y.Γ t)) (unit : ∀ e > 0, ∃ σ ∈ sec R e, IsUnit σ ∧ ∀ s, Commute σ s)
    (solve : ∀ {ι : Type} [Fintype ι] {s : R} {g : ι → R} {a : ι → ℝ} {t e : ℚ} {r ε : ℝ}, 0 < t → 0 < e → 0 ≤ r → Y.G (Y.im s t) (⨆ j, Y.im (g j) (a j)) ≤ .ofReal r → 0 < ε →
      ∃ (N : ℕ) (b : Fin N → R) (b' : Fin N → ι → R), (∀ k, b k ∈ sec R t ∧ (∀ j, b' k j ∈ sec R (a j)) ∧ ev s * b k = ∑ j, ev (g j) * b' k j) ∧
        Y.G (Y.Γ (t + e)) (⨆ k, Y.im (b k) e) ≤ .ofReal (Y.len (Y.Γ (t + e)) - Y.len (Y.Γ t) + r + ε)) {T : ℚ} (pos : 0 < T) : Y.Flat T := fun ι _ s g a => by
  have colength : Y.G (Y.im s T) (⨆ j, Y.im (g j) (a j)) = Y.G (Y.Γ T) (Y.Γ T ⊓ (⨆ j, Y.im (g j) (a j)).comap (Y.act s)) := (Y.G.map_left ..).trans (Y.G.self_inf ..).symm
  generalize eq : Y.Γ T ⊓ (⨆ j, Y.im (g j) (a j)).comap (Y.act s) = X at colength
  refine nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun ε p _ => ?_)
  let gap (e t : ℝ) := Y.len (Y.Γ t) - Y.len (Y.Γ (t - e))
  obtain ⟨e, e0, lt, small⟩ : ∃ e > (0 : ℚ), e < T ∧ gap e T + ∑ j, gap e (a j) + e < ε := by
    have cast := Rat.continuous_coe_real
    have this (t) : Continuous (gap · t) := continuous_const.sub (cont.comp (continuous_sub_left t))
    exact ((eventually_lt_nhds pos).and ((Continuous.tendsto' (f := fun e : ℚ => gap e T + ∑ j, gap e (a j) + e) (by fun_prop) 0 0
      (by simp [gap])).eventually_lt_const (NNReal.coe_pos.2 p))).exists_gt
  obtain ⟨σ, sσ, u, comm⟩ := unit e (by positivity)
  have le (t) : Y.im σ (t - e) ≤ Y.Γ t := by simpa using Y.im_le sσ (t - e)
  have real (t) : (Y.G (Y.Γ t) (Y.im σ (t - e))).toReal = gap e t := by rw [Y.len_quot (le t), Y.len_times u]
  have nonneg (t) : 0 ≤ gap e t := real t ▸ ENNReal.toReal_nonneg
  have swap (s t) : Y.times σ (Y.im s t) = Y.times s (Y.im σ t) := by simp only [← times_mul, (comm s).eq]
  obtain ⟨N, b, b', h, near⟩ := solve (s := s) (g := g) (a := (a · - e)) (r := (Y.G (Y.Γ T) X).toReal + ∑ j, gap e (a j)) (ε := e) (sub_pos.2 lt) e0
    (add_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ => nonneg _)) (by
      rw [← Y.G.map_eq (f := Y.act σ) (u.smul_bijective (β := Y.Amb)).1, ← times, ← times, times_iSup, ENNReal.ofReal_add ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun _ _ => nonneg _), ENNReal.ofReal_toReal (Y.ne_top le_rfl), ENNReal.ofReal_sum_of_nonneg fun _ _ => nonneg _]
      simp only [swap, Rat.cast_sub]
      refine (Y.G.mono_left (Y.times_mono (le T))).trans ((Y.G.triangle ..).trans (add_le_add colength.le ((Y.G.iSup_le_sum ..).trans (Finset.sum_le_sum fun j _ => ?_))))
      rw [← real, ENNReal.ofReal_toReal (Y.ne_top le_rfl)]
      exact (Y.G.anti_right (le_iSup (fun j => Y.times (g j) (Y.im σ (a j - e))) j)).trans (Y.G.map_le ..)) (by positivity)
  simp only [Rat.cast_sub, sub_add_cancel] at h near
  obtain ⟨θ, exchange⟩ := exists_exchange GaussianFoundations.TestsBoundedBy.even ((Set.countable_range g).insert s)
  have back (x) (m : x ∈ insert s (Set.range g)) (b : R) : x * (θ⁻¹.1 * b) = θ⁻¹.1 * (ev x * b) := by
    have cancel (b : R) : θ.1 * (θ⁻¹.1 * b) = b := by simp [← mul_assoc, ← Subring.coe_mul]
    exact (θ.isUnit.map (consts R).subtype).mul_left_cancel (by rw [Subring.subtype_apply, ← mul_assoc, exchange x m, mul_assoc, cancel, cancel]; rfl)
  have mem (k) : (θ⁻¹.1 : R) * b k ∈ sec R (T - e) := const_mul_mem θ⁻¹.1.2 (h k).1
  have inside : Y.times θ⁻¹.1.1 (⨆ k, Y.im (b k) e) ≤ Y.core T X := (Y.times_iSup ..).trans_le <| iSup_le fun k => le_iSup_of_le ⟨(T - e, _), mem k, by
    rw [sub_sub_cancel, ← eq]
    refine le_inf (by simpa using Y.im_le (mem k) e) (Y.times_le.2 fun ξ m => ?_)
    rw [Submodule.mem_comap, DistribSMul.toLinearMap_apply, ← mul_smul, back s (.inl rfl), (h k).2.2, Finset.mul_sum, Finset.sum_smul]
    refine sum_mem fun j _ => Submodule.mem_iSup_of_mem j ?_
    simpa only [back _ (.inr ⟨j, rfl⟩), sub_add_cancel] using Y.times_le.1 (Y.im_mul_le (g j) (const_mul_mem θ⁻¹.1.2 ((h k).2.1 j)) e) ξ m,
    T - e, Rat.cast_sub ..⟩ (by simp [times_mul])
  replace near := (Y.G.mono (X := Y.Γ T) (X' := Y.im θ⁻¹.1.1 T) (by simpa using (Y.im_mul_unit 1 θ⁻¹ T).ge) inside).trans ((Y.G.map_le (Y.act θ⁻¹.1.1) (Y.Γ T) _).trans near)
  rw [← Y.G.add_of_le (eq.ge.trans inf_le_left) (show Y.core T X ≤ X from iSup_le fun p => p.2.2.1)] at near
  refine ENNReal.le_of_add_le_add_left (Y.ne_top le_rfl) (near.trans ((ENNReal.ofReal_le_ofReal (q := (Y.G (Y.Γ T) X).toReal + ε) (by simp only [gap] at small ⊢; linarith)).trans ?_))
  grw [ENNReal.ofReal_add_le, ENNReal.ofReal_toReal_le]; simp

namespace True.Polarised
variable {K σ : Type} [OpField K] [Fintype σ] [Nonempty σ] {d : ℕ} [NeZero d] (X : Polarised K σ d)

theorem len_eq (t : ℝ) : X.geometry.len (X.geometry.Γ t) = X.tower.len (const σ t) :=
  (congrArg ENNReal.toReal (X.tower.Rk_Γ _)).trans (ENNReal.toReal_ofReal (X.tower.len_nonneg _))

theorem flat {T : ℚ} (pos : 0 < T) : X.geometry.Flat T := by
  refine Space.flat_of _ (by simp only [len_eq]; exact X.tower.continuous_len.comp (continuous_pi fun _ => continuous_id)) (fun e p => ?_) (fun {ι _ s g a t e r ε} pt pe pr h p => ?_) pos
  · obtain ⟨θ, m⟩ := ((approx_pos (t := const σ e) fun _ => p).mono fun _ p => X.tower.nonempty p).choice
    have := isScalar_mk (m.mono fun _ => X.tower.scalar)
    exact ⟨_, X.tower.scalar_mem m, this.1, this.commute⟩
  have := X.tower.exists_solutions (t := const σ t) (e := const σ e) (s := s) (g := g) (a := fun j => const σ (a j)) (fun _ => pt) (fun _ => pe) pr h p
  rw [show real (const σ t + const σ e) = const σ (t + e : ℝ) from funext fun _ => Rat.cast_add ..] at this
  rw [len_eq, len_eq]; exact this

theorem loose [Subsingleton σ] : X.geometry.Loose where
  lim_le {ι _ x y t r t'} pos h := by
    have := X.tower.Rk_along (x := fun _ : Unit => x) (x' := y) (t := fun _ => const σ t) (t' := fun j => const σ (t' j)) pos
    simp only [X.tower.image_unit] at this
    exact this fun ε p => Nat.hyperfilter_le_atTop (h ε p)
  lim_mem {x a} h := X.tower.along_mem (a := const σ a) fun t ε p => by
    obtain ⟨t, rfl⟩ : ∃ s, const σ s = t := ⟨t (Classical.arbitrary σ), funext fun _ => congrArg t (Subsingleton.elim ..)⟩
    by_cases z : Pos (const σ t)
    · exact Nat.hyperfilter_le_atTop (h t (z (Classical.arbitrary σ)) ε p)
    · exact .of_forall fun _ => by rw [Tower.im, X.tower.Γ_eq_bot z, Submodule.map_bot, Rk.bot_left]; exact zero_le

end True.Polarised
end FormsAsCovers.Blur

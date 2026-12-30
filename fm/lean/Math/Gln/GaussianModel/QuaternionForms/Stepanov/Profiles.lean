import Gln.GaussianModel.QuaternionForms.Stepanov.Ball
import Gln.GaussianModel.QuaternionForms.Stepanov.Parameters

noncomputable section
namespace QuaternionForms.Stepanov
open Set Function MeasureTheory Topology Filter Ram
open scoped ENNReal
set_option linter.unusedSectionVars false

variable {F E D : Type} [VField F] [VComplete F] [VField E] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Scaled.Discrete D]
  {S : Scaling F D} {Δ : Disc S} {r ε s a b c k m n : ℝ} {P : Profile D} {e : Const F →ᵣ 𝒪 E} {x y z : Point e} {ℓ : Size (inertia D)} {σ γ γ' γ'' : inertia D}

def bump (ℓ : Size (inertia D)) (n : ℝ) : Profile D := positivePartProfile ⟨fun σ => min 1 (n + 1 - ℓ σ), by fun_prop⟩

theorem bump_apply : bump ℓ n σ = max (min 1 (n + 1 - ℓ σ)) 0 := by simp [bump, prof_apply]
theorem bump_eq_one (h : ℓ σ ≤ n) : bump ℓ n σ = 1 := by rw [bump_apply]; grind
theorem bump_pos : 0 < bump ℓ n σ ↔ ℓ σ < n + 1 := by simp [bump_apply]
theorem bump_le : bump ℓ n ≤ unit D := fun σ => by rw [bump, prof_apply, unit_apply]; split_ifs <;> simp
theorem bump_mono (h : m ≤ n) : bump ℓ m ≤ bump ℓ n := fun σ => by simp only [bump, prof_apply, ContinuousMap.coe_mk]; split_ifs <;> grind

theorem bump_ext {P Q : Profile D} (h : ∀ σ : inertia D, P σ = Q σ) (k : ∀ σ, pos σ ≠ 0 → P σ = Q σ := by simp +contextual [bump, prof_apply]) : P = Q :=
  Profile.ext fun σ => (em _).elim (fun m => h ⟨σ, m⟩) (k σ)

@[simp] theorem adj_bump : (bump ℓ n).adj = bump ℓ n := bump_ext fun σ => by rw [Profile.adj_apply, ← Subgroup.coe_inv, bump_apply, bump_apply]; simp

theorem sharp_bump : (bump ℓ n).sharp σ.1⁻¹ = (bump ℓ n).shift σ := bump_ext fun τ => by
  simp only [Profile.sharp_apply, Profile.shift_apply, ← Subgroup.coe_inv, ← Subgroup.coe_mul, bump_apply, ℓ.comm τ, discExp_inertia_eq_one, one_mul]

theorem fits_bump (p : 0 ≤ a) (q : 0 ≤ b) (l : a + b ≤ c) (h : m + n + 2 ≤ k := by norm_num) : (a • bump ℓ m).Fits (b • bump ℓ n) (c • bump ℓ k) := fun σ τ u v => by
  simp only [Profile.smul_apply_of_nonneg, p, q, (add_nonneg p q).trans l] at u v ⊢
  have u := pos_of_mul_pos_right u p; have v := pos_of_mul_pos_right v q
  lift σ to inertia D using subset_of_le bump_le (Profile.mem_tsupport u)
  lift τ to inertia D using subset_of_le bump_le (Profile.mem_tsupport v)
  rw [← Subgroup.coe_mul, bump_eq_one (σ := σ * τ) (by linarith [ℓ.mul σ τ, bump_pos.1 u, bump_pos.1 v])]
  grw [bump_le σ.1, bump_le τ.1] <;> simp [unit_apply, l]

theorem mass_bump : (prob ⊤).real {σ | ℓ σ ≤ n} ≤ (bump ℓ n).mass ∧ (bump ℓ n).mass ≤ (prob ⊤).real {σ | ℓ σ ≤ n + 1} := by
  have e := lintegral_prob (subset_of_le (bump_le (ℓ := ℓ) (n := n)))
  rw [← map_prob_subgroupOf isCompact_inertia.isClosed isCompact_inertia le_rfl, emb.lintegral_map, Subgroup.subgroupOf_self] at e
  exact ⟨ENNReal.toReal_le_of_le_ofReal (by simp) (e ▸ meas_le_lintegral₀ (by fun_prop) fun σ m => by simp [bump_eq_one m.out]),
    (ENNReal.ofReal_le_iff_le_toReal (by simp)).1 (e ▸ lintegral_le_meas (by simp [bump_apply]) fun σ m => by simp [bump_apply]; grind)⟩

variable (Δ r ε) in
def excess (x y : Point e) : ℝ≥0∞ := Δ.overlap x y - .ofReal (r + ε)

variable (Δ r ε) in
structure OverlapExcessRule (x y : Point e) (γ : inertia D) : Prop where
  sheet : excess Δ r ε x y ≠ 0 → IsSheetOrPole Δ x y γ
  ge {P : Profile D} : P ≤ unit D → .ofReal P.mass * min (Δ.overlap x y) (.ofReal r) + .ofReal (P γ) * excess Δ r ε x y ≤ Δ.G P x y
  le {P : Profile D} : P ≤ unit D → Δ.G P x y ≤ (.ofReal P.mass + .ofReal (ε / r)) * min (Δ.overlap x y) (.ofReal r) + .ofReal (P γ) * excess Δ r ε x y

variable (Δ r ε) in
structure Sudden : Prop extends Whole Δ r where
  gap : 0 < ε
  bot : Δ.ram (r + ε) = ⊥

theorem lt_overlap (n : excess Δ r ε x y ≠ 0) : .ofReal (r + ε) < Δ.overlap x y := tsub_pos_iff_lt.1 (pos_iff_ne_zero.2 n)

theorem excess_trans {t : ℝ≥0∞} (h : t ≤ excess Δ r ε x y) (k : t ≤ excess Δ r ε y z) : t ≤ excess Δ r ε x z :=
  (min_le_iff.1 (Δ.min_le_overlap x y z)).elim (fun l => h.trans (tsub_le_tsub_right l _)) fun l => k.trans (tsub_le_tsub_right l _)

namespace Sudden
variable (h : Sudden Δ r ε)
include h

theorem ball (n : excess Δ r ε x y ≠ 0) : .ofReal r < Δ.overlap x y := lt_of_le_of_lt (by gcongr; linarith [h.gap]) (lt_overlap n)

theorem depth (d : y.depth = 1) (n : excess Δ r ε x y ≠ 0) : x.depth = 1 := (depth_eq Δ (lt_of_le_of_lt (by simpa [d] using h.one) (h.ball n))).trans d

theorem exists_overlapExcessRule (x) (d : y.depth = 1) : ∃ γ, OverlapExcessRule Δ r ε x y γ := by
  have pr := h.pos; have pε := h.gap
  obtain l | l := le_or_gt (Δ.overlap x y) (.ofReal r)
  · have z : excess Δ r ε x y = 0 := not_not.1 (mt h.ball l.not_gt)
    exact ⟨1, by simp [z], fun k => by simp [z, l, h.G_eq (subset_of_le k) d l], fun k => by simp [z, l, h.G_eq (subset_of_le k) d l, add_mul]⟩
  obtain ⟨γ, g⟩ := exists_isSheetOrPole Δ d (lt_of_le_of_lt (by simpa using h.one) l)
  suffices ∀ P ≤ unit D, ∃ t ≤ .ofReal ε, Δ.G P x y = .ofReal P.mass * .ofReal r + t + .ofReal (P γ) * excess Δ r ε x y by
    refine ⟨γ, fun _ => g, fun k => ?_, fun k => ?_⟩ <;> obtain ⟨t, o, e⟩ := this _ k <;> rw [e, min_eq_right l.le]
    · gcongr; exact le_self_add
    · grw [add_mul, ← ENNReal.ofReal_mul' (p := ε / r) pr.le, div_mul_cancel₀ _ pr.ne', o]
  intro P k
  have v : volume ({s : ℝ | r < s ∧ ENNReal.ofReal s ≤ Δ.overlap x y} \ Iic (r + ε)) = excess Δ r ε x y := by
    obtain e | f := eq_or_ne (Δ.overlap x y) ∞
    · rw [show _ \ _ = Ioi (r + ε) by simp only [e, _root_.le_top]; grind]; simp [excess, e]
    · rw [show _ \ _ = Ioc (r + ε) (Δ.overlap x y).toReal by simp only [ENNReal.ofReal_le_iff_le_toReal f]; grind]
      simp [excess, ENNReal.ofReal_sub _ (add_pos pr pε).le, f]
  rw [h.G_eq_add (subset_of_le k) d l.le g, ← lintegral_inter_add_sdiff _ _ (measurableSet_Iic (a := r + ε)),
    setLIntegral_congr_fun (s := _ \ _) (g := fun _ => .ofReal (P γ)) (by measurability) fun s m => by
      simp [le_bot_iff.1 (h.bot ▸ Δ.descends_ram.anti (le_of_not_ge m.2))], setLIntegral_const, v, ← add_assoc, add_assoc (_ + _)]
  refine ⟨_, ?_, congrArg _ (by split_ifs with e <;> simp [excess, e, ENNReal.mul_top', ENNReal.top_mul', ite_add_ite])⟩
  exact (lintegral_mono' (Measure.restrict_mono_set _ (t := Ioc r (r + ε)) (by grind)) (g := fun _ => 1)
    fun _ => lintegral_le_const (ae_of_all _ fun _ => ENNReal.ofReal_le_one.2 ((k _).trans (by rw [unit_apply]; grind)))).trans (by simp)

theorem mul (d : y.depth = 1) (a : OverlapExcessRule Δ r ε x y γ) (b : OverlapExcessRule Δ r ε y z γ') (c : OverlapExcessRule Δ r ε x z γ'') (m : excess Δ r ε x y ≠ 0) (n : excess Δ r ε y z ≠ 0) :
    γ'' = γ * γ' := inv_mul_eq_one.1 <| Subtype.ext <| h.bot.le <|
  isSheetOrPole_mul Δ d (by linarith [h.one, h.gap]) (lt_overlap m).le (lt_overlap n).le (a.sheet m) (b.sheet n)
    (c.sheet (ne_bot_of_le_ne_bot (by simp [m, n]) (excess_trans (min_le_left _ (excess Δ r ε y z)) (min_le_right ..))))

theorem tube (d : y.depth = 1) (p : 0 < s) (g : Δ.G (bump ℓ 1) x y = .ofReal (r * (bump ℓ 1).mass + ε + s)) :
    .ofReal s ≤ excess Δ r ε x y ∧ excess Δ r ε x y ≠ 0 ∧ ∃ γ, OverlapExcessRule Δ r ε x y γ ∧ ℓ γ < 1 + 1 := by
  have pr := h.pos; have pε := h.gap; have := (bump ℓ 1).mass_nonneg
  obtain ⟨γ, e⟩ := h.exists_overlapExcessRule x d
  have l := e.le (bump_le (ℓ := ℓ) (n := 1))
  grw [g, min_le_right, ENNReal.ofReal_add (by positivity) p.le, ← ENNReal.ofReal_add this (by positivity), ← ENNReal.ofReal_mul' pr.le, add_mul,
    div_mul_cancel₀ _ pr.ne', mul_comm r, ENNReal.add_le_add_iff_left (by simp)] at l
  have n := ENNReal.mul_pos_iff.1 ((ENNReal.ofReal_pos.2 p).trans_le l)
  exact ⟨l.trans (mul_le_of_le_one_left' (by simp [bump_apply])), n.2.ne', γ, e, bump_pos.1 (ENNReal.ofReal_pos.1 n.1)⟩

theorem le_shift (e : OverlapExcessRule Δ r ε x y γ) (p : 0 < s) (l : .ofReal s ≤ excess Δ r ε x y) (k : ℓ (γ * σ⁻¹) ≤ 3) :
    .ofReal (r * (bump ℓ 3).mass + s) ≤ Δ.G ((bump ℓ 3).shift σ) x y := by
  grw [← e.ge (P := (bump ℓ 3).shift σ) fun τ => (bump_le _).trans (by simp [unit_apply]), ← l,
    min_eq_right (h.ball ((ENNReal.ofReal_pos.2 p).trans_le l).ne').le, ENNReal.ofReal_add_le]
  simp [show bump ℓ 3 (γ * σ.1⁻¹) = 1 from bump_eq_one k, mul_comm, h.pos.le]

theorem tube_le (d : y.depth = 1) (p : 0 < s) (g : Δ.G (bump ℓ 1) x y = .ofReal (r * (bump ℓ 1).mass + ε + s)) (z) :
    min (Δ.G (bump ℓ 1) z x) (.ofReal (r * (bump ℓ 1).mass + ε + s)) + .ofReal ((bump ℓ 4).mass - (bump ℓ 1).mass) * min (Δ.overlap z y) (.ofReal r) ≤
      min (Δ.G (bump ℓ 4) z y) (.ofReal (r * (bump ℓ 4).mass + ε + s)) + .ofReal (ε / r) * min (Δ.overlap z y) (.ofReal r) := by
  have pr := h.pos; have pε := h.gap
  obtain ⟨l, n, γ', b, k⟩ := h.tube d p g
  obtain ⟨γ, a⟩ := h.exists_overlapExcessRule z (h.depth d n)
  obtain ⟨γ'', c⟩ := h.exists_overlapExcessRule z d
  grw [a.le bump_le, ← c.ge bump_le, min_overlap Δ (h.ball n).le]
  have m₁ := (bump ℓ 1).mass_nonneg
  obtain ⟨t, pt, e⟩ := exists_nonneg_add_of_le (Profile.mass_mono (bump_mono (ℓ := ℓ) (show (1 : ℝ) ≤ 4 by norm_num)))
  have u : ENNReal.ofReal ε = .ofReal (ε / r) * .ofReal r := by rw [← ENNReal.ofReal_mul' pr.le, div_mul_cancel₀ _ pr.ne']
  simp (disch := positivity) only [← e, add_sub_cancel_left, ENNReal.ofReal_add, ENNReal.ofReal_mul, ← min_add_add_right, u]
  obtain z | m := eq_or_ne (.ofReal (bump ℓ 1 γ) * excess Δ r ε z x) 0
  · rw [z, add_zero, add_mul, add_right_comm, ← add_mul]
    refine min_le_of_left_le (le_min (add_le_add le_self_add le_rfl) (add_le_add ?_ le_rfl))
    grw [min_le_right, mul_comm, add_assoc]; exact le_self_add
  obtain ⟨o, m⟩ := mul_ne_zero_iff.1 m
  rw [h.mul (h.depth d n) a b c m n, bump_eq_one (σ := γ * γ') (by linarith [ℓ.mul γ γ', bump_pos.1 (ENNReal.ofReal_ne_zero_iff.1 o)]),
    min_eq_right (overlap_trans Δ (h.ball m).le (h.ball n).le)]
  grw [show bump ℓ 1 γ ≤ 1 by simp [bump_apply]]
  refine le_min ?_ (min_le_of_right_le (le_add_right (le_of_eq (by ring))))
  obtain i | i := le_total (excess Δ r ε z x) (.ofReal s)
  · grw [min_le_left, ← excess_trans le_rfl (i.trans l)]; exact le_of_eq (by ring)
  · grw [min_le_right, ← excess_trans i l]; exact le_of_eq (by simp; ring)

end Sudden
end QuaternionForms.Stepanov

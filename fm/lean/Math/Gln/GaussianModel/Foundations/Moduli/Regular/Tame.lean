import Gln.GaussianModel.Foundations.Moduli.Regular.Defs
import Gln.GaussianModel.Foundations.Zeros.Square
import Gln.GaussianModel.Foundations.Zeros.TameProfiles

noncomputable section
namespace GaussianFoundations.Moduli
open Filter Topology Set Rules MeasureTheory GaussianFoundations.Flow

variable {χ χ' : ℝ → ℝ} {t : ℝ}

def onLine (χ : ℝ → ℝ) : line → ℝ := fun z => χ (line.pos z)

def lineEquiv : line ≃ₜ ℝ := ⟨⟨line.pos, line.real, line.real_pos, line.pos_real⟩, line.continuous_pos, line.continuous_real⟩

@[simp] theorem onLine_apply (z) : onLine χ z = χ (line.pos z) := rfl
@[simp] theorem onLine_zero : onLine 0 = 0 := rfl
theorem onLine_add : onLine (χ + χ') = onLine χ + onLine χ' := rfl
theorem onLine_smul : onLine (t • χ) = t • onLine χ := rfl
theorem onLine_sup : onLine (χ ⊔ χ') = onLine χ ⊔ onLine χ' := rfl
theorem onLine_inf : onLine (χ ⊓ χ') = onLine χ ⊓ onLine χ' := rfl
@[simp] theorem onLine_real (φ : line → ℝ) : onLine (fun ξ => φ (line.real ξ)) = φ := rfl
theorem onLine_shift (τ : ℝ) : onLine (fun ξ => χ (ξ - τ)) = line.shift (line.real τ) (onLine χ) := by ext; simp [Flow.shift, sub_eq_add_neg]
theorem onLine_adj : onLine (fun ξ => Real.exp (-ξ) * χ (-ξ)) = line.adj (onLine χ) := by ext; simp [adj, Flow.exp, Real.exp_neg]

theorem integral_onLine (f : line → ℝ) : ∫ z, f z = ∫ ξ, f (line.real ξ) :=
  line.measurePreserving_pos.integral_comp lineEquiv.measurableEmbedding fun ξ => f (line.real ξ)

theorem mass_onLine : mass (onLine χ) = ∫ ξ, χ ξ := integral_onLine _
theorem comass_onLine : comass (onLine χ) = ∫ ξ, Real.exp ξ * χ ξ := integral_onLine _

theorem continuous_onLine : Continuous (onLine χ) ↔ Continuous χ := lineEquiv.comp_continuous_iff' (f := χ)

theorem isProfile_onLine : IsProfile (onLine χ) ↔ 0 ≤ χ ∧ Integrable χ ∧ HasCompactSupport χ :=
  have i := line.measurePreserving_pos.integrable_comp_emb lineEquiv.measurableEmbedding (g := χ)
  ⟨fun h => ⟨fun ξ => h.1 (line.real ξ), i.1 h.2, h.3.comp_homeomorph lineEquiv.symm⟩,
    fun h => ⟨fun _ => h.1 _, i.2 h.2.1, h.2.2.comp_homeomorph lineEquiv⟩⟩

namespace SmoothCurve
variable {L : Lin} [World L] [Sheaves L] [Places L] (c : SmoothCurve L) {ψ α₁ α₂ : line → ℝ}

theorem kernel_onLine (k) : c.kernel k χ = c.K k (onLine χ) := rfl

theorem finiteHeight_K_of_fin (f : c.square.Fin ψ) (k) : Bdl (c.K k ψ) := by
  obtain ⟨n, l, m⟩ := ((eventually_ge_atTop k).and (tendsto_natCast_atTop_atTop.eventually_gt_atTop (mass ψ))).exists
  rw [← c.comap_widen_K l]
  exact Bdl.comap (by simpa using (c.square_fin_iff_subbundle f.1 m le_rfl).1 f)

theorem tame_iff : c.Tame χ ↔ c.square.energy.Tame (onLine χ) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨k, m⟩ := exists_nat_gt (mass (onLine χ))
    have n := continuous_onLine.2 h.2
    exact ⟨(c.square_fin_iff_subbundle (.of_continuous (isProfile_onLine.2 ⟨h.1, h.2.integrable_of_hasCompactSupport h.3, h.3⟩) n) m le_rfl).2
      (by simpa [kernel_onLine] using h.bdl k), n⟩
  · have p := isProfile_onLine.1 (Square.Fin.profile h.1)
    exact ⟨p.1, continuous_onLine.1 h.2, p.2.2, c.finiteHeight_K_of_fin h.1⟩

namespace Tame
variable {c} (h : c.Tame χ) (h' : c.Tame χ')
include h

theorem energy : c.square.energy.Tame (onLine χ) := c.tame_iff.1 h
theorem fin : c.square.Fin (onLine χ) := h.energy.1
theorem profile : IsProfile (onLine χ) := h.fin.profile
theorem smul (p : 0 ≤ t) : c.Tame (t • χ) := c.tame_iff.2 (h.energy.smul p)
theorem shift (τ : ℝ) : c.Tame fun ξ => χ (ξ - τ) := c.tame_iff.2 (onLine_shift τ ▸ h.energy.shift (line.real τ))
theorem adj : c.Tame fun ξ => Real.exp (-ξ) * χ (-ξ) := c.tame_iff.2 (onLine_adj ▸ h.energy.transpose)

include h'
theorem add : c.Tame (χ + χ') := c.tame_iff.2 (h.energy.add h'.energy)
theorem sup : c.Tame (χ ⊔ χ') := c.tame_iff.2 (h.energy.sup h'.energy)
theorem inf : c.Tame (χ ⊓ χ') := c.tame_iff.2 (h.energy.inf h'.energy)

end Tame

theorem tame_zero : c.Tame 0 := c.tame_iff.2 .zero

theorem exists_tame_peak (z : ℝ) {r : ℝ} (p : 0 < r) : ∃ χ, c.Tame χ ∧ χ z = 1 ∧ χ ≤ 1 ∧ ∀ ξ, χ ξ ≠ 0 → |ξ - z| < r :=
  let ⟨A, t, e, l, s⟩ := c.square.energy.exists_peak (line.real z) p
  ⟨fun ξ => A (line.real ξ), c.tame_iff.2 t, e, fun _ => l _, fun _ => s _⟩

theorem exists_tame_le (n : 0 ≤ χ) (h : Continuous χ) (k : HasCompactSupport χ) {η : ℝ} (p : 0 < η) :
    ∃ χ', c.Tame χ' ∧ χ' ≤ χ ∧ ∀ ξ, χ ξ ≤ χ' ξ + η :=
  let ⟨A, t, l, s⟩ := c.square.energy.exists_tame_le (continuous_onLine.2 h) (k.comp_homeomorph lineEquiv) (fun _ => n _) p
  ⟨fun ξ => A (line.real ξ), c.tame_iff.2 t, fun ξ => l (line.real ξ), fun ξ => s (line.real ξ)⟩

theorem exists_tame_near (p : IsProfile ψ) {ε : ℝ} (hε : 0 < ε) : ∃ φ, c.square.energy.Tame φ ∧ line.dist₁ ψ φ < ε := by
  obtain ⟨g, q, n, -, l⟩ := p.exists_continuous isOpen_univ (subset_univ _) (half_pos hε)
  have o := IsOpenProfile.of_continuous q n
  obtain ⟨a, w, m, -⟩ := o.exists_within (half_pos hε)
  obtain ⟨φ, e, w₁, w₂⟩ := c.square.exists_elementary w o
  refine ⟨φ, ⟨e.fin, w₂.2⟩, (dist₁_triangle p.2 q.2 w₂.1.2).trans_lt ?_⟩
  have := mass_mono w.1 w₂.1 (w₁.le e.isOpen)
  rw [dist₁_eq q.2 w₂.1.2, sup_eq_left.2 (w₂.le o), inf_eq_right.2 (w₂.le o)]
  unfold mass at *; linarith

instance : c.stages.NeBot := by
  have bind {α β : Type} {l : Filter α} {f : α → Filter β} (h : l.NeBot) (k : ∀ a, (f a).NeBot) : (l.bind f).NeBot :=
    (frequently_true_iff_neBot _).1 fun e => (eventually_bind.1 e).exists.elim fun a e => (k a).ne (by simpa using e)
  refine bind (hasBasis_biInf_principal' (p := fun r : ℝ => 0 < r) ?_ ⟨1, one_pos⟩ |>.neBot_iff.2 fun p => ?_) fun _ =>
    bind ((hasBasis_iInf_principal (Antitone.directed_ge ?_)).neBot_iff.2 fun {j} _ => ?_) fun _ => bind inferInstance fun _ => inferInstance
  · exact fun r p s q => ⟨min r s, lt_min p q, fun _ h => ⟨h.1, h.2.1, h.2.2.trans (Icc_subset_Icc (by simp) (by simp))⟩,
      fun _ h => ⟨h.1, h.2.1, h.2.2.trans (Icc_subset_Icc (by simp) (by simp))⟩⟩
  · exact (c.exists_tame_peak 0 p).imp fun χ h => ⟨h.1, h.2.1, fun ξ z => abs_le.1 (by simpa using (h.2.2.2 ξ z).le)⟩
  · rintro i j l ⟨w, δ, n⟩ ⟨a, b, d, e⟩
    have l : (i : ℝ) ≤ j := Nat.cast_le.2 l
    exact ⟨l.trans a, b, by nlinarith, e⟩
  · refine ⟨(j, (j + 1 : ℝ)⁻¹, j + 1), le_rfl, by positivity, ?_, ?_⟩
    · exact mul_inv_le_one_of_le₀ (by simp) (by positivity)
    · push_cast; rw [mul_inv_cancel₀ (by positivity)]

theorem fits_of_le (p₁ : ∀ z, 0 ≤ α₁ z) (p₂ : ∀ z, 0 ≤ α₂ z)
    (h : ∀ σ τ, 0 < α₁ (σ * τ) → 0 < α₂ τ → α₁ (σ * τ) + (line.exp σ)⁻¹ * α₂ τ ≤ ψ σ) : Fits c.square.box ψ α₁ α₂ := fun σ τ => by
  obtain e | a := (p₁ (σ * τ)).eq_or_lt
  · simp [← e]
  obtain e | b := (p₂ τ).eq_or_lt
  · simp [← e]
  exact c.square.box_le (h σ τ a b) le_rfl le_rfl (c.smooth a.le (by have := line.exp_pos σ; positivity))

end SmoothCurve
end GaussianFoundations.Moduli

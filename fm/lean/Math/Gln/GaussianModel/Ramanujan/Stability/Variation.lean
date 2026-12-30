import Gln.GaussianModel.Ramanujan.Stability.Basic
import Mathlib.Topology.EMetricSpace.BoundedVariation

noncomputable section
namespace RamanujanBound.Stability
open CategoryTheory Limits Real Set Slicing
open scoped ENNReal

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {D' : Type*} [Category D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
  (σ : Stability D) {τ : Stability D'} {θ a b w c : ℝ} {A B C E : D}

def proj (θ : ℝ) (E : D) : ℝ := cos θ * (σ.Z E).re + sin θ * (σ.Z E).im

theorem proj_eq_re (θ : ℝ) (E : D) : σ.proj θ E = (Complex.exp (-θ * Complex.I) * σ.Z E).re := by simp [proj, Complex.exp_re, Complex.exp_im]

theorem proj_additive (θ : ℝ) : TriAdditive (σ.proj θ) := fun _ _ _ t => by simp [proj, σ.additive t]; ring

@[simp] theorem proj_add_pi : σ.proj (θ + π) E = -σ.proj θ E := by simp [proj, add_comm]

@[simp] theorem proj_sub_pi : σ.proj (θ - π) E = -σ.proj θ E := by simp [proj, add_comm]

theorem abs_proj_le (θ : ℝ) (E : D) : |σ.proj θ E| ≤ ‖σ.Z E‖ := by
  rw [proj_eq_re]; exact (Complex.abs_re_le_norm _).trans (by simp [Complex.norm_exp])

theorem proj_le (θ : ℝ) (E : D) : σ.proj θ E ≤ ‖σ.Z E‖ := (le_abs_self _).trans (σ.abs_proj_le θ E)

theorem proj_sector (h : σ.Between a b E) (n : ¬ IsZero E) (l : b ≤ a + π := by angles) :
    0 < ‖σ.Z E‖ ∧ ∃ t ∈ Ioc a b, ∀ θ, σ.proj θ E = ‖σ.Z E‖ * cos (t - θ) := by
  obtain ⟨m, p, t, k, e⟩ := σ.sector h.1 h.2 l n
  rw [show ‖σ.Z E‖ = m by simp [e, p.le]]
  exact ⟨p, t, k, fun θ => by simp [proj, e, cos_sub]; ring⟩

theorem norm_mul_cos_le (h : σ.Between (θ - w) (θ + w) E) (l : w ≤ π / 2) : ‖σ.Z E‖ * cos w ≤ σ.proj θ E := by
  by_cases n : IsZero E
  · simp [proj, σ.additive.zero n]
  obtain ⟨-, t, ⟨p, q⟩, e⟩ := σ.proj_sector h n
  rw [e, ← cos_abs (t - θ)]
  exact mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by angles) (abs_le.2 ⟨by angles, by angles⟩)) (norm_nonneg _)

theorem proj_nonneg (h : σ.Between (θ - π / 2) (θ + π / 2) E) : 0 ≤ σ.proj θ E := by simpa using σ.norm_mul_cos_le h le_rfl

theorem proj_pos (h : σ.Between (θ - π / 2) b E) (n : ¬ IsZero E) (l : b < θ + π / 2 := by angles) : 0 < σ.proj θ E := by
  obtain ⟨z, t, ⟨p, q⟩, e⟩ := σ.proj_sector h n
  exact e θ ▸ mul_pos z (cos_pos_of_mem_Ioo ⟨by angles, by angles⟩)

def extendedMass (E : D) : ℝ≥0∞ := eVariationOn (fun θ => σ.Z (σ.lo θ E)) univ

def mass (E : D) : ℝ := (σ.extendedMass E).toReal

@[simp] theorem mass_nonneg (E : D) : 0 ≤ σ.mass E := ENNReal.toReal_nonneg

theorem mass_iso (e : A ≅ B) : σ.mass A = σ.mass B := by
  have h (θ) : σ.Z (σ.lo θ A) = σ.Z (σ.lo θ B) := σ.additive.iso ((σ.loFunctor θ).mapIso e)
  simp only [mass, extendedMass, h]

theorem mass_map {F : D → D'} {z : ℂ} (h : ∀ ⦃θ A E B⦄, σ.Cuts θ A E B → τ.Cuts (θ + a) (F A) (F E) (F B)) (k : ∀ E, τ.Z (F E) = z * σ.Z E) (E : D) :
    τ.mass (F E) = ‖z‖ * σ.mass E := by
  have e := eVariationOn.comp_eq_of_monotoneOn (fun θ => τ.Z (τ.lo θ (F E))) (· + a) ((monotone_id.add_const a).monotoneOn univ)
  rw [image_univ_of_surjective (add_right_surjective a)] at e
  have : τ.extendedMass (F E) = ‖z‖ₑ * σ.extendedMass E := by
    rw [extendedMass, ← e]
    simp only [extendedMass, eVariationOn, Function.comp, fun θ => τ.additive.iso (h (σ.cuts θ E)).loIso, k, ENNReal.mul_iSup, Finset.mul_sum,
      edist_eq_enorm_sub, ← mul_sub, enorm_mul]
  simp [mass, this]

variable [IsTriangulated D]

theorem extendedMass_cuts (t : σ.Cuts a A E B) : σ.extendedMass E = σ.extendedMass A + σ.extendedMass B := by
  have u (X : D) := eVariationOn.union (fun θ => σ.Z (σ.lo θ X)) (isGreatest_Iic (a := a)) isLeast_Ici
  have v {f g h : ℝ → ℂ} {s : Set ℝ} (z : ℂ) (e : ∀ x, f x = g x + h x) (k : ∀ x ∈ s, h x = z) :
      eVariationOn f s = eVariationOn g s + eVariationOn h s := by
    rw [(eVariationOn.eq_zero_iff h).2 fun x p y q => by simp [k x p, k y q], add_zero]
    exact iSup_congr fun p => by simp only [e, k _ (p.2.2.2 _), edist_add_right]
  simp only [Iic_union_Ici] at u
  simp only [extendedMass, u]
  rw [v (s := Iic a) 0 (fun θ => σ.additive (t.lo θ).1) fun θ l => σ.additive.zero (isZero_lo.2 (t.3.mono l)),
    v (s := Ici a) (σ.Z A) (fun θ => (σ.additive (t.lo θ).1).trans (add_comm ..)) fun θ l => σ.additive.iso (t.2.mono l).loIso]
  abel

theorem extendedMass_le (h : σ.Between (θ - w) (θ + w) E) (l : w ∈ Ico 0 (π / 2)) : σ.extendedMass E ≤ .ofReal (σ.proj θ E / cos w) := by
  obtain ⟨l, l'⟩ := l
  have p : 0 < cos w := cos_pos_of_mem_Ioo ⟨by angles, l'⟩
  have k {x y} (m : x ≤ y) : ‖σ.Z (σ.lo y E) - σ.Z (σ.lo x E)‖ * cos w ≤ σ.proj θ (σ.lo y E) - σ.proj θ (σ.lo x E) := by
    simpa [σ.additive (σ.cuts_lo m E).1, σ.proj_additive θ (σ.cuts_lo m E).1] using σ.norm_mul_cos_le ((h.lo y).hi x) l'.le
  refine iSup_le fun ⟨n, u, m, _⟩ => ?_
  simp only [edist_dist, dist_eq_norm]
  rw [← ENNReal.ofReal_sum_of_nonneg (by simp)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ p, Finset.sum_mul]
  refine (Finset.sum_le_sum fun i _ => k (m (Nat.le_add_right i 1))).trans ?_
  rw [Finset.sum_range_sub fun i => σ.proj θ (σ.lo (u i) E)]
  linarith [σ.proj_additive θ (σ.isExt (u n) E), σ.proj_nonneg (θ := θ) (h.lo (u 0)).mono, σ.proj_nonneg (θ := θ) (h.hi (u n)).mono]

theorem extendedMass_ne_top (E : D) : σ.extendedMass E ≠ ∞ :=
  σ.thin_induction (P := (σ.extendedMass · ≠ ∞)) pi_div_two_pos
    (fun θ _ h => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (σ.extendedMass_le (θ := θ + π / 4) (w := π / 4) h.mono ⟨by angles, by angles⟩))
    (fun _ _ _ _ t p q => by simp [σ.extendedMass_cuts t, p, q]) E

theorem mass_cuts (t : σ.Cuts θ A E B) : σ.mass E = σ.mass A + σ.mass B := by
  rw [mass, σ.extendedMass_cuts t]; exact ENNReal.toReal_add (σ.extendedMass_ne_top A) (σ.extendedMass_ne_top B)

theorem norm_Z_le (E : D) : ‖σ.Z E‖ ≤ σ.mass E := by
  obtain ⟨R, -, h⟩ := σ.exists_between E
  have := BoundedVariationOn.dist_le (σ.extendedMass_ne_top E) (mem_univ R) (mem_univ (-R))
  rwa [σ.additive.iso h.2.loIso, σ.additive.zero (isZero_lo.2 h.1), dist_zero_right] at this

theorem mass_mul_cos_le' (h : σ.Between (θ - w) (θ + w) E) (l : 0 ≤ w) (l' : w < π / 2) : σ.mass E * cos w ≤ σ.proj θ E :=
  have p : 0 < cos w := cos_pos_of_mem_Ioo ⟨by angles, l'⟩
  (le_div_iff₀ p).1 (ENNReal.toReal_le_of_le_ofReal (div_nonneg (σ.proj_nonneg h.mono) p.le) (σ.extendedMass_le h ⟨l, l'⟩))

theorem mass_zero (h : IsZero E) : σ.mass E = 0 := by simpa using σ.mass_cuts (θ := 0) ⟨.id_zero E h, .zero h, .zero h⟩

theorem mass_eq_zero : σ.mass E = 0 ↔ IsZero E := by
  refine ⟨σ.thin_induction (P := fun E => σ.mass E = 0 → IsZero E) pi_pos (fun θ E h e => ?_) (fun _ A E B t p q e => ?_) E, σ.mass_zero⟩
  · by_contra n; linarith [(σ.proj_sector h n).1, σ.norm_Z_le E]
  · rw [σ.mass_cuts t, add_eq_zero_iff_of_nonneg (by simp) (by simp)] at e
    exact t.1.isZero (p e.1) (q e.2)

theorem mass_pos (h : ¬ IsZero E) : 0 < σ.mass E := (σ.mass_nonneg E).lt_of_ne' (mt σ.mass_eq_zero.1 h)

theorem isZero_of_mass (h : σ.mass E ≤ 0) : IsZero E := σ.mass_eq_zero.1 (h.antisymm (σ.mass_nonneg E))

theorem mass_hi_eq_zero : σ.mass (σ.hi θ E) = 0 ↔ σ.below θ E := σ.mass_eq_zero.trans isZero_hi

theorem mass_lo_eq_zero : σ.mass (σ.lo θ E) = 0 ↔ σ.above θ E := σ.mass_eq_zero.trans isZero_lo

theorem mass_lo_add_hi (θ : ℝ) (E : D) : σ.mass (σ.lo θ E) + σ.mass (σ.hi θ E) = σ.mass E := (σ.mass_cuts (σ.cuts θ E)).symm

theorem mass_lo_le (θ : ℝ) (E : D) : σ.mass (σ.lo θ E) ≤ σ.mass E := by simp [← σ.mass_lo_add_hi θ E]

theorem mass_hi_le (θ : ℝ) (E : D) : σ.mass (σ.hi θ E) ≤ σ.mass E := by simp [← σ.mass_lo_add_hi θ E]

theorem mass_slice_le (a b : ℝ) (E : D) : σ.mass (σ.slice a b E) ≤ σ.mass E := (σ.mass_hi_le ..).trans (σ.mass_lo_le ..)

theorem mass_slice (l : a ≤ b) (E : D) : σ.mass (σ.slice a b E) = σ.mass (σ.lo b E) - σ.mass (σ.lo a E) := by
  simp [σ.mass_cuts (σ.cuts_lo l E)]

theorem monotone_mass_lo (E : D) : Monotone fun θ => σ.mass (σ.lo θ E) := fun _ _ l => by simp [σ.mass_cuts (σ.cuts_lo l E)]

theorem antitone_mass_hi (E : D) : Antitone fun θ => σ.mass (σ.hi θ E) := fun _ _ l => by simp [σ.mass_cuts (σ.cuts_hi l E)]

theorem le_mass_of_thin {φ : D → ℝ} (hw : 0 < w) (cut : ∀ θ A E B, σ.Cuts θ A E B → φ E ≤ φ A + φ B)
    (thin : ∀ θ E, σ.Between θ (θ + w) E → φ E ≤ c * σ.mass E) (E : D) : φ E ≤ c * σ.mass E :=
  σ.thin_induction hw thin (fun θ A E B t _ _ => by rw [σ.mass_cuts t]; linarith [cut θ A E B t]) E

end RamanujanBound.Stability

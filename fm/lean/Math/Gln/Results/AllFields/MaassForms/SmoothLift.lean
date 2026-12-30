import Gln.Results.AllFields.MaassForms.CasimirGL2

set_option autoImplicit false

open NumberField Filter Matrix Complex
open NumberField.mixedEmbedding (normAtPlace mixedSpaceOfRealSpace)
open scoped Classical Topology Matrix.Norms.Operator

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence.Casimir
open AutomorphicRepresentation (InfiniteAdeleSpace)
open FlathDecomposition (RealPlace ComplexPlace)

section calculus
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
theorem contDiffAt_zpow_of_ne_zero₄ {u : E → ℂ} (h : ContDiffAt ℝ (⊤ : ℕ∞) u x) (o : u x ≠ 0) (m : ℤ) : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => u y ^ m) x := by
  rcases m with m | m
  · simpa using h.pow m
  · simp only [zpow_negSucc]
    exact (h.pow (m + 1)).inv (pow_ne_zero _ o)
theorem contDiffAt_ofReal_comp₂ {u : E → ℝ} (h : ContDiffAt ℝ (⊤ : ℕ∞) u x) : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (u y : ℂ)) x :=
  ofRealCLM.contDiff.contDiffAt.comp x h

variable {F : Type} [Field F] [NumberField F] {u : E → InfiniteAdeleSpace F} (h : ContDiffAt ℝ (⊤ : ℕ∞) u x)
include h
theorem contDiffAt_realComponent (w : RealPlace F) : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (u y).1 w) x := contDiffAt_pi.1 h.fst w
theorem contDiffAt_complexComponent (w : ComplexPlace F) : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (u y).2 w) x := contDiffAt_pi.1 h.snd w
theorem contDiffAt_star_comp : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => star (u y)) x := (starL' ℝ : InfiniteAdeleSpace F ≃L[ℝ] InfiniteAdeleSpace F).contDiff.contDiffAt.comp x h
theorem contDiffAt_norm_sq_infinitePlace (w : InfinitePlace F) : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => normAtPlace w (u y) ^ 2) x := by
  rcases w.isReal_or_isComplex with r | r
  · simp only [mixedEmbedding.normAtPlace_apply_of_isReal r]
    exact (contDiffAt_realComponent h ⟨w, r⟩).norm_sq ℝ
  · simp only [mixedEmbedding.normAtPlace_apply_of_isComplex r]
    exact (contDiffAt_complexComponent h ⟨w, r⟩).norm_sq ℂ
theorem contDiffAt_normAtPlace₂ (w : InfinitePlace F) (o : normAtPlace w (u x) ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => normAtPlace w (u y)) x := by
  rcases w.isReal_or_isComplex with r | r
  · simp only [mixedEmbedding.normAtPlace_apply_of_isReal r] at o ⊢
    exact (contDiffAt_realComponent h ⟨w, r⟩).norm ℝ (norm_ne_zero_iff.1 o)
  · simp only [mixedEmbedding.normAtPlace_apply_of_isComplex r] at o ⊢
    exact (contDiffAt_complexComponent h ⟨w, r⟩).norm ℂ (norm_ne_zero_iff.1 o)
end calculus

variable {F : Type} [Field F] [NumberField F]
variable (F) in
abbrev Mat : Type := Matrix (Fin 2) (Fin 2) (InfiniteAdeleSpace F)

theorem upper_open : IsOpen (upper (F := F)) := by
  have e : upper (F := F) = ⋂ w, {p | 0 < p.2 w} := Set.ext fun p => by rw [Set.mem_iInter]; rfl
  rw [e]
  exact isOpen_iInter_of_finite fun w => isOpen_lt continuous_const ((continuous_apply w).comp continuous_snd)
theorem contDiffAt_matrix_entry₂ (a b : Fin 2) (x : Mat F) : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Mat F => y a b) x :=
  (⟨Matrix.entryLinearMap ℝ (InfiniteAdeleSpace F) a b, continuous_id.matrix_elem a b⟩ : Mat F →L[ℝ] InfiniteAdeleSpace F).contDiff.contDiffAt
theorem contDiffAt_matrix_det (x : Mat F) : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Mat F => y.det) x := by
  simp only [det_fin_two]
  exact ((contDiffAt_matrix_entry₂ 0 0 x).mul (contDiffAt_matrix_entry₂ 1 1 x)).sub ((contDiffAt_matrix_entry₂ 0 1 x).mul (contDiffAt_matrix_entry₂ 1 0 x))

def Pos (x : Mat F) : Prop := ∀ w, 0 < x.det.1 w
theorem near_pos {x : Mat F} (h : Pos x) : ∀ᶠ y in 𝓝 x, Pos y :=
  eventually_all.2 fun w => (contDiffAt_realComponent (contDiffAt_matrix_det x) w).continuousAt.eventually (lt_mem_nhds (h w))
theorem near_neg {x : Mat F} (u : IsUnit x) (h : ¬Pos x) : ∀ᶠ y in 𝓝 x, ¬Pos y := by
  obtain ⟨w, hw⟩ := not_forall.1 h
  have o : x.det.1 w ≠ 0 :=
    (((isUnit_iff_isUnit_det x).1 u).map ((Pi.evalRingHom (fun _ : RealPlace F => ℝ) w).comp (RingHom.fst _ _))).ne_zero
  have := (contDiffAt_realComponent (contDiffAt_matrix_det x) w).continuousAt.eventually (gt_mem_nhds (lt_of_le_of_ne (not_lt.1 hw) o))
  exact this.mono fun y a b => lt_asymm a (b w)

section
variable (k : RealPlace F → ℤ) (f : Pt F → ℂ) (p : Pt F)
def den' (g : Mat F) (w : InfinitePlace F) : ℝ := normAtPlace w (g 1 0 * p.1 + g 1 1) ^ 2 + (normAtPlace w (g 1 0) * p.2 w) ^ 2
def act' (g : Mat F) : Pt F :=
  (((g 0 0 * p.1 + g 0 1) * star (g 1 0 * p.1 + g 1 1) + g 0 0 * star (g 1 0) * mixedSpaceOfRealSpace (p.2 ^ 2)) * mixedSpaceOfRealSpace (den' p g)⁻¹,
    fun w => normAtPlace w g.det * p.2 w / den' p g w)
def slash' (g : Mat F) : ℂ :=
  (∏ w, ((((g 1 0 * p.1 + g 1 1).1 w : ℝ) + ((g 1 0).1 w * p.2 w.1 : ℝ) * I) / √(den' p g w.1)) ^ (-k w)) * f (act' p g)
def lift' (g : Mat F) : ℂ := if Pos g then slash' k f (0, 1) g else 0
theorem lift_eq (g : GL (Fin 2) (InfiniteAdeleSpace F)) : lift k f g = lift' k f g.val := rfl

theorem contDiffAt_denominator (x : Mat F) (w) : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => den' p y w) x := by
  simp only [den', mul_pow]
  exact (contDiffAt_norm_sq_infinitePlace (((contDiffAt_matrix_entry₂ 1 0 x).mul contDiffAt_const).add (contDiffAt_matrix_entry₂ 1 1 x)) w).add ((contDiffAt_norm_sq_infinitePlace (contDiffAt_matrix_entry₂ 1 0 x) w).mul contDiffAt_const)
variable {p} {x : Mat F} (hx : act' p x ∈ upper)
include hx
omit [NumberField F] in
theorem den_ne (w) : den' p x w ≠ 0 := fun o => by
  have := hx w
  simp [act', o] at this
theorem contDiffAt_action : ContDiffAt ℝ (⊤ : ℕ∞) (act' p) x := by
  have e := fun a b => contDiffAt_matrix_entry₂ a b x
  have d : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (den' p y)⁻¹) x := contDiffAt_pi.2 fun w => (contDiffAt_denominator p x w).inv (den_ne hx w)
  have c : ContDiff ℝ (⊤ : ℕ∞) (fun y : InfinitePlace F → ℝ => (mixedSpaceOfRealSpace y : InfiniteAdeleSpace F)) := ContinuousLinearMap.contDiff _
  have d' : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (mixedSpaceOfRealSpace (den' p y)⁻¹ : InfiniteAdeleSpace F)) x := c.contDiffAt.comp x d
  refine ContDiffAt.prodMk (((((e 0 0).mul contDiffAt_const).add (e 0 1)).mul (contDiffAt_star_comp (((e 1 0).mul contDiffAt_const).add (e 1 1)))).add
    (((e 0 0).mul (contDiffAt_star_comp (e 1 0))).mul contDiffAt_const) |>.mul d')
    (contDiffAt_pi.2 fun w => ((contDiffAt_normAtPlace₂ (contDiffAt_matrix_det x) w fun o => ?_).mul contDiffAt_const).div (contDiffAt_denominator p x w) (den_ne hx w))
  have := hx w
  simp [act', o] at this
theorem contDiffAt_slash (hf : ContDiffOn ℝ (⊤ : ℕ∞) f upper) : ContDiffAt ℝ (⊤ : ℕ∞) (slash' k f p) x := by
  have e := fun a b => contDiffAt_matrix_entry₂ a b x
  refine ContDiffAt.mul (contDiffAt_prod fun w _ => ?_) ((hf.contDiffAt (upper_open.mem_nhds hx)).comp x (contDiffAt_action hx))
  have o := den_ne hx w.1
  have s : ((√(den' p x w.1) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) o.symm))
  refine contDiffAt_zpow_of_ne_zero₄ ?_ ?_ _
  · simp only [div_eq_mul_inv]
    exact ((contDiffAt_ofReal_comp₂ (contDiffAt_realComponent (((e 1 0).mul contDiffAt_const).add (e 1 1)) w)).add
      ((contDiffAt_ofReal_comp₂ ((contDiffAt_realComponent (e 1 0) w).mul contDiffAt_const)).mul contDiffAt_const)).mul ((contDiffAt_ofReal_comp₂ ((contDiffAt_denominator p x w.1).sqrt o)).inv s)
  · refine div_ne_zero (fun z => o ?_) s
    have a : (x 1 0 * p.1 + x 1 1).1 w = 0 := by simpa only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero, zero_re] using congrArg re z
    have b : (x 1 0).1 w * p.2 w.1 = 0 := by simpa only [add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add, zero_im] using congrArg im z
    rw [den', mixedEmbedding.normAtPlace_apply_of_isReal w.2, mixedEmbedding.normAtPlace_apply_of_isReal w.2, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, ← mul_pow]
    show (x 1 0 * p.1 + x 1 1).1 w ^ 2 + ((x 1 0).1 w * p.2 w.1) ^ 2 = 0
    rw [a, b]; simp
end

theorem smooth_lift_of_contDiffOn {k : RealPlace F → ℤ} (G : Geometry F k) {f : Pt F → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f upper) : IsSmoothFunction (lift' k f) := by
  rintro _ ⟨g, rfl⟩
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases h : Pos g.val
  · have a : act' (0, 1) g.val ∈ upper := (G.off g (0, 1)).2 fun _ => one_pos
    exact (contDiffAt_slash k f a hf).congr_of_eventuallyEq ((near_pos h).mono fun y t => ite_eq_left t)
  · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq ((near_neg g.isUnit h).mono fun y t => ite_eq_right t)

def Off (Φ : Mat F → ℂ) : Prop := ∀ x, IsUnit x → ¬Pos x → Φ x = 0
theorem Off.D {Φ : Mat F → ℂ} (h : Off Φ) (X : Mat F) : Off (D X Φ) := fun x u o => by
  have e : Φ =ᶠ[𝓝 x] fun _ => 0 := ((near_neg u o).and (Units.isOpen.mem_nhds u)).mono fun y t => h y t.2 t.1
  have d : HasFDerivAt Φ (0 : Mat F →L[ℝ] ℂ) x := (hasFDerivAt_const 0 x).congr_of_eventuallyEq e
  exact congrArg (fun T : Mat F →L[ℝ] ℂ => T (x * X)) d.fderiv
theorem off_lift (k : RealPlace F → ℤ) (f : Pt F → ℂ) : Off (lift' k f) := fun _ _ o => ite_eq_right o

end MainClauses.ArithmeticGeometry.Congruence.Casimir

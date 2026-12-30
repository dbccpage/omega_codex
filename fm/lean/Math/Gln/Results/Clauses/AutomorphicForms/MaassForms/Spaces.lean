import Gln.Results.Clauses.AutomorphicForms.MaassForms.IntermediateStatements

set_option autoImplicit false

open Filter Complex Matrix Topology MeasureTheory
open UpperHalfPlane hiding I
open scoped ContDiff MatrixGroups

noncomputable section
namespace MainClauses.ArithmeticGeometry.MaassFormsAdelic
open GeneralLinearForms.MainStatements₂ GeneralLinearForms.MainStatements₂.Classical2
open GeneralLinearForms.ClassicalForms (glLaplacian LapAt integralToRealGL)
open GeneralLinearForms.MainStatements₂.Least2 (Eigenspace)

namespace Spaces

theorem conformal {a b c d t : ℝ} (h₁ : a * a + b * b = t) (h₂ : c * c + d * d = t) (h₃ : a * c + b * d = 0) (h : 0 < a * d - b * c) : a = d ∧ b = -c := by
  have e : (a * d - b * c - t) * (a * d - b * c + t) = 0 := by linear_combination (c * c + d * d) * h₁ + t * h₂ - (a * c + b * d) * h₃
  have ht : 0 ≤ t := h₁ ▸ add_nonneg (mul_self_nonneg a) (mul_self_nonneg b)
  have e' : a * d - b * c - t = 0 := (mul_eq_zero.mp e).resolve_right (by linarith)
  have s : (a - d) ^ 2 + (b + c) ^ 2 = 0 := by linear_combination h₁ + h₂ - 2 * e'
  have s₁ : (a - d) ^ 2 = 0 := by nlinarith [sq_nonneg (a - d), sq_nonneg (b + c)]
  have s₂ : (b + c) ^ 2 = 0 := by nlinarith [sq_nonneg (a - d), sq_nonneg (b + c)]
  exact ⟨by linarith [pow_eq_zero_iff two_ne_zero |>.mp s₁], by linarith [pow_eq_zero_iff two_ne_zero |>.mp s₂]⟩

theorem stabiliser (o : GL (Fin 2) ℝ) : o • UpperHalfPlane.I = UpperHalfPlane.I ↔ ∃ t : ℝ, o.val * o.valᵀ = t • 1 := by
  have hd : o.det.val = o 0 0 * o 1 1 - o 0 1 * o 1 0 := by simp [Matrix.det_fin_two]
  have key (t : ℝ) : o.val * o.valᵀ = t • 1 ↔
      o 0 0 * o 0 0 + o 0 1 * o 0 1 = t ∧ o 1 0 * o 1 0 + o 1 1 * o 1 1 = t ∧ o 0 0 * o 1 0 + o 0 1 * o 1 1 = 0 := by
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 0) 0
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 1) 1
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 0) 1
    · rintro ⟨h₁, h₂, h₃⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  simp only [key]
  rcases o.det.ne_zero.lt_or_gt with h | h
  · rw [gl_smul_I_eq_I_iff_of_neg h]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨_, rfl, by rw [h₁, h₂]; ring, by rw [h₁, h₂]; ring⟩
    · rintro ⟨t, h₁, h₂, h₃⟩
      have := conformal (c := -o 1 0) (d := -o 1 1) h₁ (by linarith) (by linarith) (by linarith)
      exact ⟨this.1, by linarith [this.2]⟩
  · rw [gl_smul_I_eq_I_iff_of_pos h]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨_, rfl, by rw [h₁, h₂]; ring, by rw [h₁, h₂]; ring⟩
    · rintro ⟨t, h₁, h₂, h₃⟩
      exact conformal h₁ h₂ h₃ (by linarith)

def aff (y x : ℝ) (hy : 0 < y) : GL (Fin 2) ℝ := .mkOfDetNeZero !![y, x; 0, 1] (by simp [hy.ne'])

theorem coe_aff (y x : ℝ) (hy : 0 < y) (z : ℍ) : ((aff y x hy • z : ℍ) : ℂ) = y * z + x := by
  rw [coe_smul_of_det_pos (by simp [aff, hy])]
  simp [aff, num, denom]

theorem aff_I (z : ℍ) : aff z.im z.re z.im_pos • UpperHalfPlane.I = z := by
  ext1
  rw [coe_aff]
  simp [Complex.ext_iff]

theorem lift_aff (f : ℍ → ℂ) (z : ℍ) : lift f (aff z.im z.re z.im_pos) = f z := by rw [lift, aff_I]

theorem lift_injective : Function.Injective lift := fun f g h => funext fun z => by rw [← lift_aff f, h, lift_aff]

theorem lift_left (f : ℍ → ℂ) (g : GL (Fin 2) ℝ) : (lift fun z => f (g • z)) = fun h => lift f (g * h) :=
  funext fun h => by simp only [lift, mul_smul]

theorem elementaryDerivative_mul_left (φ : GL (Fin 2) ℝ → ℂ) (g : GL (Fin 2) ℝ) (a b : Fin 2) :
    (RamanujanSelberg.elementaryLieDerivative (MonoidHom.id _) a b fun h => φ (g * h)) = fun h => RamanujanSelberg.elementaryLieDerivative (MonoidHom.id _) a b φ (g * h) :=
  funext fun h => by simp only [RamanujanSelberg.elementaryLieDerivative, RamanujanSelberg.lie, mul_assoc]

theorem glLaplacian_left (φ : GL (Fin 2) ℝ → ℂ) (g h : GL (Fin 2) ℝ) :
    glLaplacian (MonoidHom.id _) (fun h => φ (g * h)) h = glLaplacian (MonoidHom.id _) φ (g * h) := by
  simp only [glLaplacian, elementaryDerivative_mul_left]

theorem smooth_left {φ : GL (Fin 2) ℝ → ℂ} (s : RamanujanSelberg.SmoothAt (MonoidHom.id _) φ) (g : GL (Fin 2) ℝ) :
    RamanujanSelberg.SmoothAt (MonoidHom.id _) fun h => φ (g * h) := fun g' => by
  obtain ⟨Φ, h₁, h₂⟩ := s (g * g')
  exact ⟨Φ, h₁, fun h => by rw [← h₂, mul_assoc]⟩

theorem lapAt_left {f : ℍ → ℂ} {c : ℂ} (s : LapAt (MonoidHom.id _) (lift f) c) (g : GL (Fin 2) ℝ) :
    LapAt (MonoidHom.id _) (lift fun z => f (g • z)) c := by
  rw [lift_left]
  exact ⟨smooth_left s.1 g, fun h => by rw [glLaplacian_left, s.2]⟩

theorem at_translate (L : St_laplacian) {f : ℍ → ℂ} (s : RamanujanSelberg.SmoothAt (MonoidHom.id _) (lift f)) (g : GL (Fin 2) ℝ) :
    ContDiffAt ℝ 2 ((fun z => f (g • z)) ∘ ofComplex) I ∧
      glLaplacian (MonoidHom.id _) (lift f) g = -Laplacian.laplacian ((fun z => f (g • z)) ∘ ofComplex) I := by
  have h := (L fun z => f (g • z)).1.mp (by rw [lift_left]; exact smooth_left s g)
  refine ⟨(h.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds (by simp))).of_le (WithTop.coe_le_coe.mpr (le_top (a := (2 : ℕ∞)))), ?_⟩
  rw [← (L _).2 h, lift_left, glLaplacian_left, mul_one]

theorem lapAt_add (L : St_laplacian) {f f' : ℍ → ℂ} {c : ℂ} (s : LapAt (MonoidHom.id _) (lift f) c) (s' : LapAt (MonoidHom.id _) (lift f') c) :
    LapAt (MonoidHom.id _) (lift (f + f')) c := by
  have h : RamanujanSelberg.SmoothAt (MonoidHom.id _) (lift (f + f')) := (L _).1.mpr (((L f).1.mp s.1).add ((L f').1.mp s'.1))
  refine ⟨h, fun g => ?_⟩
  obtain ⟨a, b⟩ := at_translate L s.1 g
  obtain ⟨a', b'⟩ := at_translate L s'.1 g
  have e : Laplacian.laplacian ((fun z => (f + f') (g • z)) ∘ ofComplex) I = _ := a.laplacian_add a'
  have e' : lift (f + f') g = lift f g + lift f' g := rfl
  rw [(at_translate L h g).2, e, e', mul_add, ← s.2, ← s'.2, b, b', neg_add]
  rfl

theorem lapAt_smul (L : St_laplacian) (x : ℂ) {f : ℍ → ℂ} {c : ℂ} (s : LapAt (MonoidHom.id _) (lift f) c) :
    LapAt (MonoidHom.id _) (lift (x • f)) c := by
  have h : RamanujanSelberg.SmoothAt (MonoidHom.id _) (lift (x • f)) := (L _).1.mpr (((L f).1.mp s.1).const_smul x)
  refine ⟨h, fun g => ?_⟩
  obtain ⟨a, b⟩ := at_translate L s.1 g
  have e : Laplacian.laplacian ((fun z => (x • f) (g • z)) ∘ ofComplex) I = _ := InnerProductSpace.laplacian_smul x a
  have e' : lift (x • f) g = x * lift f g := rfl
  rw [(at_translate L h g).2, e, e', mul_left_comm, ← s.2, b, smul_eq_mul, mul_neg]
  rfl

theorem lapAt_zero (L : St_laplacian) (c : ℂ) : LapAt (MonoidHom.id _) (lift 0) c := by
  have h : RamanujanSelberg.SmoothAt (MonoidHom.id _) (lift 0) := (L _).1.mpr contDiffOn_const
  refine ⟨h, fun g => ?_⟩
  have e : Laplacian.laplacian ((fun z => (0 : ℍ → ℂ) (g • z)) ∘ ofComplex) = 0 := InnerProductSpace.laplacian_const
  rw [(at_translate L h g).2, e]
  simp [lift]

theorem laplacian_scale (F : ℂ → ℂ) {y : ℝ} (hy : y ≠ 0) (x w : ℂ) :
    Laplacian.laplacian (fun u : ℂ => F (y * u + x)) w = (y : ℂ) ^ 2 * Laplacian.laplacian F (y * w + x) := by
  let e : ℂ ≃L[ℝ] ℂ := (LinearEquiv.smulOfNeZero ℝ ℂ y hy).toContinuousLinearEquiv
  have he (u : ℂ) : e u = y * u := by simp [e]
  have h := e.iteratedFDerivWithin_comp_right (fun u => F (u + x)) uniqueDiffOn_univ (Set.mem_univ (e w)) 2
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ, iteratedFDeriv_comp_add_right, he] at h
  have h' : (fun u : ℂ => F (y * u + x)) = (fun u => F (u + x)) ∘ e := funext fun u => by simp [he]
  have k (m : Fin 2 → ℂ) : iteratedFDeriv ℝ 2 (fun u : ℂ => F (y * u + x)) w m = (y : ℂ) ^ 2 * iteratedFDeriv ℝ 2 F (y * w + x) m := by
    rw [h', h, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have := (iteratedFDeriv ℝ 2 F (y * w + x)).map_smul_univ (fun _ => y) m
    simpa [he] using this
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, k, mul_add]

theorem laplace (L : St_laplacian) {f : ℍ → ℂ} {c : ℂ} (s : LapAt (MonoidHom.id _) (lift f) c) (z : ℍ) :
    -(z.im : ℂ) ^ 2 * Laplacian.laplacian (f ∘ ofComplex) (z : ℂ) = c * f z := by
  have e : (fun w => f (aff z.im z.re z.im_pos • w)) ∘ ofComplex =ᶠ[𝓝 I] fun u : ℂ => (f ∘ ofComplex) (z.im * u + z.re) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds (show 0 < I.im by simp)] with u hu
    rw [Function.comp_apply, Function.comp_apply, ofComplex_apply_of_im_pos hu, ← ofComplex_apply (aff z.im z.re z.im_pos • _), coe_aff]
  have hz : (z.im : ℂ) * I + z.re = z := by simp [Complex.ext_iff]
  rw [← lift_aff f z, ← s.2, (at_translate L s.1 _).2, (InnerProductSpace.laplacian_congr_nhds e).self_of_nhds, laplacian_scale _ z.im_ne_zero, hz, neg_mul]

theorem integral_unique {ι : Type} [i : Fintype ι] [Unique ι] (F : ℝ → ℂ) {N : ℝ} (hN : 0 ≤ N) :
    ∫ x in Set.Icc (0 : ι → ℝ) fun _ => N, F (x default) = ∫ x in (0 : ℝ)..N, F x := by
  obtain rfl : i = Unique.fintype := Subsingleton.elim _ _
  rw [intervalIntegral.integral_of_le hN, ← integral_Icc_eq_integral_Ioc,
    ← (volume_preserving_funUnique ι ℝ).setIntegral_preimage_emb (MeasurableEquiv.funUnique ι ℝ).measurableEmbedding]
  have : (Set.Icc (0 : ι → ℝ) fun _ => N) = MeasurableEquiv.funUnique ι ℝ ⁻¹' Set.Icc 0 N := by
    ext x
    simp [Pi.le_def, Unique.forall_iff]
  rw [this]
  rfl

instance instUniqueBlkOfNatNat_results : Unique (RamanujanSelberg.Blk 2 1) where
  default := ⟨(0, 1), by simp⟩
  uniq := by decide

theorem uni_smul (x : RamanujanSelberg.Blk 2 1 → ℝ) (z : ℍ) : RamanujanSelberg.uni x • z = x default +ᵥ z := by
  have : RamanujanSelberg.uni x = aff 1 (x default) one_pos := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [RamanujanSelberg.uni, RamanujanSelberg.blk, aff]
    rfl
  ext1
  rw [this, coe_aff, coe_vadd]
  simp [add_comm]

theorem constant_term (f : ℍ → ℂ) (N : ℕ) (γ : SL(2, ℤ)) (g : GL (Fin 2) ℝ) [Fintype (RamanujanSelberg.Blk 2 1)] :
    ∫ x in Set.Icc (0 : RamanujanSelberg.Blk 2 1 → ℝ) fun _ => N, lift f (integralToRealGL γ * RamanujanSelberg.uni x * g) = ∫ x in (0 : ℝ)..N, f (γ • (x +ᵥ g • UpperHalfPlane.I)) := by
  rw [← integral_unique (ι := RamanujanSelberg.Blk 2 1) _ (Nat.cast_nonneg N)]
  simp only [lift, mul_smul, uni_smul]
  rfl

theorem lift_specialLinear_mul (f : ℍ → ℂ) (γ : SL(2, ℤ)) (g : GL (Fin 2) ℝ) : lift f (integralToRealGL γ * g) = f (γ • g • UpperHalfPlane.I) := by
  simp only [lift, mul_smul]
  rfl

theorem dil_eq (g : ℍ → ℂ) {d : ℕ} (hd : (0 : ℝ) < d) : dil g d = fun z => g (aff d 0 hd • z) := funext fun z => by
  rw [← ofComplex_apply (aff d 0 hd • z), coe_aff, dil]
  simp

theorem bounded (L : St_laplacian) (F : Classical2.Free) {N : ℕ} (hN : 0 < N) {χ : DirichletCharacter ℂ N} {t : ℝ} {f : ℍ → ℂ}
    (h : IsMaassForm χ (1 / 4 + (t : ℂ) ^ 2) f) : (∃ C, ∀ g, ‖lift f g‖ ≤ C) ∧ LapAt (MonoidHom.id _) (lift f) (1 / 4 + (t : ℂ) ^ 2) := by
  have hs := F.newforms.atkinLehner.span (κ := .maass t) hN h
  clear h
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨M, d, -, ψ, g, a, hd, -, hg, rfl⟩ := hx
    have hd' : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_dvd_of_pos (Dvd.dvd.trans (Dvd.intro_left M rfl) hd) hN
    have e : (1 / 4 - (t * I) ^ 2 : ℂ) = 1 / 4 + (t : ℂ) ^ 2 := by rw [mul_pow, I_sq]; ring
    obtain ⟨-, -, ⟨-, -, c, l⟩, -⟩ := F.dictionary.maass M hg.pos ψ (t * I) g a (by rw [e]; exact hg.form) hg.ne hg.eigen
    rw [e] at l
    obtain ⟨C, hC⟩ := c.bdd
    rw [dil_eq g hd']
    exact ⟨⟨C, fun k => by rw [lift_left]; exact hC _⟩, lapAt_left (f := g) l _⟩
  | zero => exact ⟨⟨0, fun g => by simp [lift]⟩, lapAt_zero L _⟩
  | add x y _ _ hx hy =>
    obtain ⟨⟨C, hC⟩, l⟩ := hx
    obtain ⟨⟨C', hC'⟩, l'⟩ := hy
    exact ⟨⟨C + C', fun g => (norm_add_le (lift x g) (lift y g)).trans (add_le_add (hC g) (hC' g))⟩, lapAt_add L l l'⟩
  | smul a x _ hx =>
    obtain ⟨⟨C, hC⟩, l⟩ := hx
    exact ⟨⟨‖a‖ * C, fun g => (norm_mul a (lift x g)).le.trans (mul_le_mul_of_nonneg_left (hC g) (norm_nonneg a))⟩, lapAt_smul L a l⟩

theorem up (L : St_laplacian) (F : Classical2.Free) {N : ℕ} (hN : 0 < N) {χ : DirichletCharacter ℂ N} {t : ℝ} {f : ℍ → ℂ}
    (h : IsMaassForm χ (1 / 4 + (t : ℂ) ^ 2) f) : lift f ∈ Eigenspace 1 χ (1 / 4 + (t : ℂ) ^ 2) := by
  by_cases h0 : lift f = 0
  · exact Or.inl h0
  obtain ⟨b, l⟩ := bounded L F hN h
  have law (γ : SL(2, ℤ)) (hγ : (N : ℤ) ∣ γ 1 0) (g : GL (Fin 2) ℝ) : lift f (integralToRealGL γ * g) = χ (γ 1 1 : ℤ) * lift f g := by
    rw [lift_specialLinear_mul]
    exact h.modular γ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hγ) _
  refine Or.inr ⟨⟨two_pos, hN.ne', ⟨fun g o t ho => ?_, fun γ hγ g => ?_, b, fun γ i h₁ h₂ g => ?_, h0⟩, l⟩, fun γ hγ g => law γ (hγ 0) g⟩
  · simp only [lift, mul_smul, (stabiliser o).mpr ⟨t, ho⟩]
  · have a : (N : ℤ) ∣ γ 1 0 := by simpa using hγ 1 0
    have d : (N : ℤ) ∣ γ 1 1 - 1 := by simpa using hγ 1 1
    have d' : ((γ 1 1 : ℤ) : ZMod N) = 1 := by simpa [sub_eq_zero] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
    rw [law γ a g, d', map_one, one_mul]
  · obtain rfl : i = 1 := by omega
    exact (constant_term f N γ g).trans (h.cuspidal γ _)

theorem down (L : St_laplacian) {N : ℕ} {χ : DirichletCharacter ℂ N} {μ : ℂ} {f : ℍ → ℂ} (h : lift f ∈ Eigenspace 1 χ μ) : IsMaassForm χ μ f := by
  rcases h with h | ⟨⟨-, -, c, l⟩, law⟩
  · obtain rfl : f = 0 := lift_injective h
    exact ⟨contDiffOn_const, laplace L (lapAt_zero L μ), fun γ _ z => by simp, fun γ => ⟨0, Asymptotics.isBigO_zero _ _⟩, fun γ z => by simp⟩
  refine ⟨(L f).1.mp l.1, laplace L l, fun γ hγ z => ?_, fun γ => ⟨0, ?_⟩, fun γ z => ?_⟩
  · have := law γ (fun b => by
      obtain rfl : b = 0 := Subsingleton.elim _ _
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hγ) (aff z.im z.re z.im_pos)
    rw [lift_specialLinear_mul, lift_aff, aff_I] at this
    exact this
  · obtain ⟨C, hC⟩ := c.bdd
    refine Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun z => ?_)
    rw [pow_zero, norm_one, mul_one, ← lift_aff f (γ • z)]
    exact hC _
  · have := (constant_term f N γ (aff z.im z.re z.im_pos)).symm.trans (c.cusp γ 1 one_pos one_lt_two _)
    rwa [aff_I] at this

theorem exists_lift {N : ℕ} {χ : DirichletCharacter ℂ N} {μ : ℂ} {φ : GL (Fin 2) ℝ → ℂ} (h : φ ∈ Eigenspace 1 χ μ) : ∃ f, lift f = φ := by
  rcases h with rfl | ⟨⟨-, -, c, -⟩, -⟩
  · exact ⟨0, rfl⟩
  refine ⟨fun z => φ (aff z.im z.re z.im_pos), funext fun g => ?_⟩
  obtain ⟨t, ht⟩ := (stabiliser (g⁻¹ * aff _ _ (g • UpperHalfPlane.I).im_pos)).mp (by rw [mul_smul, aff_I, inv_smul_smul])
  have := c.hn g _ t ht
  rwa [mul_inv_cancel_left] at this

end Spaces

theorem s_spaces : St_spaces := fun L F _ hN _ => ⟨fun _ _ h => Spaces.up L F hN h, fun _ _ h =>
  ⟨(Spaces.exists_lift h).imp fun _ e => ⟨e, fun _ e' => Spaces.lift_injective (e'.trans e.symm)⟩, fun _ e => Spaces.down L (e ▸ h)⟩⟩

end MainClauses.ArithmeticGeometry.MaassFormsAdelic

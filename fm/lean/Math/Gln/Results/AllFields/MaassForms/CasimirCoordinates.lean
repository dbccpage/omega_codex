import Gln.Results.AllFields.MaassForms.BorelDerivatives

set_option autoImplicit false

open NumberField Filter Matrix Complex
open scoped Classical Topology Matrix.Norms.Operator

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence
namespace Casimir
open RamanujanSelberg (G lie emb blockScalarDiagonal)
open AutomorphicRepresentation (InfiniteAdeleSpace jArch finiteAdelicInclusion rt)
open FlathDecomposition (RealPlace ComplexPlace realPlaceEmbedding₂ complexPlaceAdelicEmbedding)
open GeneralLinearForms.MainStatements₂.Spectrum (infPart IsSmooth atInf)

theorem cauchy_riemann {u : ℂ → ℂ} {T : ℂ →L[ℝ] ℂ} {z : ℂ} (hz : 0 < z.im) (d : HasFDerivAt u T z) (m : ℤ)
    (h : 2 * z.im * T I - 2 * I * z.im * T 1 = m * u z) : DifferentiableAt ℂ (fun z : ℂ => u z / ((√z.im : ℝ) : ℂ) ^ m) z := by
  have s : ((√z.im : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hz)
  have q : ((√z.im : ℝ) : ℂ) * ((√z.im : ℝ) : ℂ) = z.im := by rw [← ofReal_mul, Real.mul_self_sqrt hz.le]
  have a := (hasDerivAt_zpow (-m) _ (Or.inl s)).comp z.im (Real.hasDerivAt_sqrt hz.ne').ofReal_comp
  have b := d.mul (a.hasFDerivAt.comp z imCLM.hasFDerivAt)
  have e : (fun z : ℂ => u z / ((√z.im : ℝ) : ℂ) ^ m) = u * ((fun x : ℂ => x ^ (-m)) ∘ fun y : ℝ => ((√y : ℝ) : ℂ)) ∘ im :=
    funext fun z => by simp [div_eq_mul_inv]
  rw [e]
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨b.differentiableAt, ?_⟩
  rw [b.fderiv]
  rw [← q] at h
  simp [zpow_sub_one₀ s]
  field_simp
  linear_combination h

variable {F : Type} [Field F] [NumberField F] {k : RealPlace F → ℤ} (B : Basic F 2) (Γ : Geometry F k) {f : Pt F → ℂ}

section
include Γ
theorem sec_unit : ∀ p ∈ upper (F := F), IsUnit (sec p) := fun p m => by
  obtain ⟨s, hs⟩ := (Γ.sections p m).1
  exact ⟨s, hs⟩
theorem lift_sec (f : Pt F → ℂ) {p : Pt F} (m : p ∈ upper) {s : GL (Fin 2) (InfiniteAdeleSpace F)} (hs : s.val = sec p) : lift k f s = f p := by
  have := ((Γ.sections p m).2 s hs).2 f 1 fun w => by simp
  rwa [one_mul, (Γ.action f).1] at this
theorem restricts (f : Pt F → ℂ) : Restricts (lift' k f) f := fun p m => by
  obtain ⟨s, hs⟩ := sec_unit Γ p m
  rw [← hs, ← lift_eq, lift_sec Γ f m hs]
theorem reads (hf : ContDiffOn ℝ (⊤ : ℕ∞) f upper) : Reads infPart (up (lift k f)) (lift' k f) := ⟨smooth_lift_of_contDiffOn Γ hf, fun _ => rfl⟩
include B
theorem smooth_iff : ContDiffOn ℝ (⊤ : ℕ∞) f upper ↔ IsSmooth (up (lift k f)) := by
  have i : ∀ h : GL (Fin 2) (InfiniteAdeleSpace F), infPart (atInf h) = h := inf_arch B
  refine ⟨fun hf g => ⟨fun x => lift' k f ((infPart g).val * x), (smooth_lift_of_contDiffOn Γ hf).comp (contDiff_const.mul contDiff_id).contDiffOn
    fun x u => (infPart g).isUnit.mul u, fun h => ?_⟩, fun h => ?_⟩
  · show lift k f (infPart (g * atInf h)) = _
    rw [map_mul, i]; rfl
  · obtain ⟨Φ, s, e⟩ := h 1
    refine Restricts.smooth (sec_unit Γ) s fun p m => ?_
    obtain ⟨t, ht⟩ := sec_unit Γ p m
    rw [← ht, ← e, one_mul, ← lift_sec Γ f m ht]
    exact congrArg (lift k f) (i t)

theorem eigen_iff (hf : ContDiffOn ℝ (⊤ : ℕ∞) f upper) {𝕜 : Type} [RCLike 𝕜] {j : GL (Fin 2) 𝕜 →* G F 2} {μ : Matrix (Fin 2) (Fin 2) 𝕜 →L[ℝ] Mat F}
    (C : Chart j infPart μ) (hT : ∀ y, laplacian j (rt y (up (lift k f))) = rt y (laplacian j (up (lift k f)))) {u : Pt F → ℂ}
    (hu : ∀ p ∈ upper, ∀ g : G F 2, (infPart g).val = sec p → laplacian j (up (lift k f)) g = u p) (c : ℂ) :
    (∀ p ∈ upper, u p = c * f p) ↔ laplacian j (up (lift k f)) = c • up (lift k f) := by
  refine ⟨fun h => ?_, fun h p m => ?_⟩
  · have r := reads Γ hf
    let χ : GL (Fin 2) (InfiniteAdeleSpace F) → ℂ := fun g => laplacian j (up (lift k f)) (jArch g) - c * lift k f g
    have e : up χ = laplacian j (up (lift k f)) - c • up (lift k f) := funext fun g => by
      refine congrArg (· - _) ?_
      simp only [laplacian, ((r.lie C _).lie C _).eq, inf_arch B]
    have t : ∀ y (a : ℂ), rt y (up (lift k f)) = a • up (lift k f) → rt y (up χ) = a • up χ := fun y a H => funext fun g => by
      have h1 := congrFun (hT y) g
      have h2 := congrFun H g
      rw [H, laplacian_smul] at h1
      rw [e]
      simp only [rt, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h1 h2 ⊢
      linear_combination -h1 - c * h2
    have t1 : ∀ y, rt y (up (lift k f)) = up (lift k f) → rt y (up χ) = up χ := fun y H => by
      simpa using t y 1 (by simpa using H)
    obtain ⟨w1, w2, w3⟩ := (Γ.weighted f).1
    obtain ⟨f', o, l⟩ := Γ.descend χ ⟨fun w θ => t _ _ (w1 w θ), fun w κ m => congrFun (t1 _ (funext (w2 w κ m))), fun z m => t1 _ (w3 z m)⟩
    have z : f' = 0 := funext fun p => by
      by_cases m : p ∈ upper
      · obtain ⟨s, hs⟩ := sec_unit Γ p m
        rw [← lift_sec Γ f' m hs, l s ((Γ.sections p m).2 s hs).1]
        show _ - _ = (0 : ℂ)
        rw [hu p m _ (by rw [inf_arch B]; exact hs), lift_sec Γ f m hs, h p m, sub_self]
      · exact o p m
    rw [← sub_eq_zero, ← e]
    funext g
    show χ (infPart g) = 0
    by_cases P : Positive (infPart g)
    · rw [← l _ P, z]; simp [lift, slash]
    · have v : ∀ X Y, D X (D Y (lift' k f)) (infPart g).val = 0 := fun X Y => ((off_lift k f).D Y).D X _ (infPart g).isUnit P
      simp only [χ, laplacian, ((r.lie C _).lie C _).eq, inf_arch B, v, lift, ite_eq_right P]
      simp
  · obtain ⟨s, hs⟩ := sec_unit Γ p m
    rw [← hu p m (jArch s) (by rw [inf_arch B]; exact hs), h, ← lift_sec Γ f m hs]
    exact congrArg (fun x => c * lift k f x) (inf_arch B s)

theorem commutes (hf : ContDiffOn ℝ (⊤ : ℕ∞) f upper) :
    (∀ w y, laplacian (realPlaceEmbedding₂ w) (rt y (up (lift k f))) = rt y (laplacian (realPlaceEmbedding₂ w) (up (lift k f)))) ∧
    ∀ w y, laplacian (complexPlaceAdelicEmbedding w) (rt y (up (lift k f))) = rt y (laplacian (complexPlaceAdelicEmbedding w) (up (lift k f))) := by
  obtain ⟨S, m, -, -, h⟩ := B.linear
  obtain ⟨a, b⟩ := B.named _ h
  have s := (m _).2 ((smooth_iff B Γ).1 hf)
  exact ⟨fun w => (a w).2.2.2 _ s, fun w => (b w).2.2.2 _ s⟩

section
variable (hf : ContDiffOn ℝ (⊤ : ℕ∞) f upper) {𝕜 : Type} [RCLike 𝕜] {j : GL (Fin 2) 𝕜 →* G F 2} {ι : 𝕜 →ₙ+* InfiniteAdeleSpace F} {w : InfinitePlace F}
  (S : Slot j ι w) {p : Pt F} (m : p ∈ upper) {g : G F 2} (hg : (infPart g).val = sec p)
include hf S m hg
theorem borel : lie j (single 0 0 1) (up (lift k f)) g = p.2 w * along 0 (Pi.single w 1) f p ∧
    lie j (single 0 0 1) (lie j (single 0 0 1) (up (lift k f))) g =
      p.2 w * (along 0 (Pi.single w 1) f p + p.2 w * along 0 (Pi.single w 1) (along 0 (Pi.single w 1) f) p) ∧
    ∀ c, lie j (single 0 1 c) (up (lift k f)) g = p.2 w * along (ι c) 0 f p ∧
      lie j (single 0 1 c) (lie j (single 0 1 c) (up (lift k f))) g = p.2 w * (p.2 w * along (ι c) 0 (along (ι c) 0 f) p) := by
  have r := reads Γ hf
  have C := S.chart B
  have R := restricts Γ f
  have U := sec_unit Γ
  refine ⟨?_, ?_, fun c => ⟨?_, ?_⟩⟩
  · rw [(r.lie C _).eq, hg]; exact R.first U r.sm S.diag p m
  · rw [((r.lie C _).lie C _).eq, hg]; exact (R.second U r.sm S.diag p m).trans (by simp)
  · rw [(r.lie C _).eq, hg]; exact R.first U r.sm (S.unip c) p m
  · rw [((r.lie C _).lie C _).eq, hg]; exact (R.second U r.sm (S.unip c) p m).trans (by simp)
end

theorem holomorphic (hf : ContDiffOn ℝ (⊤ : ℕ∞) f upper) (w : RealPlace F) (o : ∀ p ∉ upper, f p = 0) (h : lower w (up (lift k f)) = 0) :
    Holomorphic k f w := by
  intro p
  let τ : ℂ → Pt F := fun z => ((Function.update p.1.1 w z.re, p.1.2), Function.update p.2 w.1 z.im)
  show DifferentiableOn ℂ (fun z : ℂ => f (τ z) / ((√z.im : ℝ) : ℂ) ^ k w) _
  by_cases H : ∀ v ≠ w.1, 0 < p.2 v
  · intro z (hz : 0 < z.im)
    have m : τ z ∈ upper := fun v => by
      by_cases e : v = w.1
      · subst e; simpa [τ] using hz
      · simpa [τ, e] using H v e
    let a : Pt F := ((Pi.single w 1, 0), 0)
    let b : Pt F := (0, Pi.single w.1 1)
    have e : τ = fun z => τ 0 + (reCLM.smulRight a + imCLM.smulRight b) z := funext fun z =>
      Prod.ext (Prod.ext (funext fun v => by by_cases e : v = w <;> simp [τ, a, b, e]) (by simp [τ, a, b]))
        (funext fun v => by by_cases e : v = w.1 <;> simp [τ, a, b, e])
    have d : HasFDerivAt τ (reCLM.smulRight a + imCLM.smulRight b) z := by
      rw [e]; exact (ContinuousLinearMap.hasFDerivAt _).const_add _
    have df := ((hf.contDiffAt (upper_open.mem_nhds m)).differentiableAt (by simp)).hasFDerivAt.comp z d
    refine (cauchy_riemann hz df (k w) ?_).differentiableWithinAt
    obtain ⟨s, hs⟩ := sec_unit Γ _ m
    have hg : (infPart (jArch s)).val = sec (τ z) := by rw [inf_arch B]; exact hs
    have r := reads Γ hf
    obtain ⟨w1, -, w3⟩ := (Γ.weighted f).1
    have l := lower_eq ((slotRe w).chart B) r ((slotRe w).centre B r w3) (lie_rot B r (w1 w)) (jArch s)
    obtain ⟨b1, -, b3⟩ := borel B Γ hf (slotRe w) m hg
    have v : up (lift k f) (jArch s) = f (τ z) := (congrArg (lift k f) (inf_arch B s)).trans (lift_sec Γ f m hs)
    have y : (τ z).2 w.1 = z.im := by simp [τ]
    have n : lie (realPlaceEmbedding₂ w) !![1, 0; 0, -1] (up (lift k f)) (jArch s) - I * lie (realPlaceEmbedding₂ w) !![0, 1; 1, 0] (up (lift k f)) (jArch s) = 0 := congrFun h (jArch s)
    rw [n, b1, (b3 1).1, v, y] at l
    have t1 : (reCLM.smulRight a + imCLM.smulRight b) I = b := by simp
    have t2 : (reCLM.smulRight a + imCLM.smulRight b) 1 = a := by simp
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, t1, t2]
    change 0 = 2 * (z.im * fderiv ℝ f (τ z) b) - 2 * I * (z.im * fderiv ℝ f (τ z) a) + _ at l
    show _ = k w * f (τ z)
    linear_combination -l - k w * f (τ z) * I_mul_I
  · refine (differentiableOn_const (0 : ℂ)).congr fun z _ => ?_
    rw [o (τ z) fun m => H fun v e => by simpa [τ, e] using m v, zero_div]
end
end Casimir
open Casimir

theorem s_casimir (b : St_basic) (g : St_geometry) : St_casimir := by
  intro F _ _ k f
  have B := b F 2 two_pos
  have Γ := g F k
  refine ⟨smooth_iff B Γ, fun hf => ?_⟩
  have r := reads Γ hf
  obtain ⟨w1, w2, w3⟩ := (Γ.weighted f).1
  refine ⟨fun w c => eigen_iff B Γ hf ((slotRe w).chart B) ((commutes B Γ hf).1 w) (fun p m x hx => ?_) c,
    fun w c => eigen_iff B Γ hf ((slotCo w).chart B) ((commutes B Γ hf).2 w) (fun p m x hx => ?_) c, holomorphic B Γ hf⟩
  · obtain ⟨b1, b2, b3⟩ := borel B Γ hf (slotRe w) m hx
    rw [laplacian_real ((slotRe w).chart B) r ((slotRe w).centre B r w3) (lie_rot B r (w1 w)), b2, b1, (b3 1).2, (b3 1).1, AutomorphicRepComparison.Z.P.realPlaceInclusion_apply₂]
    ring
  · obtain ⟨b1, b2, b3⟩ := borel B Γ hf (slotCo w) m hx
    have i : ∀ c, AutomorphicRepComparison.Z.P.iC w c = ((0, Pi.single w c) : AutomorphicRepresentation.InfiniteAdeleSpace F) := fun c => by convert AutomorphicRepComparison.Z.P.iC_eq_zero_single w c
    rw [laplacian_complex ((slotCo w).chart B) r ((slotCo w).centre B r w3) (w2 w), b2, b1, (b3 1).2, (b3 I).2, i, i]
    ring

end MainClauses.ArithmeticGeometry.Congruence

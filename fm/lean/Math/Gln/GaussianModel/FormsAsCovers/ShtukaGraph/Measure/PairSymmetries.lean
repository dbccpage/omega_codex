import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.PlacesWithBands
import Gln.GaussianModel.AllRanks.Limit.ToricClasses.Majorant

namespace FormsAsCovers.Graph
open Grand 𝔸 Matrix
noncomputable section
variable {n : ℕ} {R R' : ℝ} {γ : Exponent n →+ Exponent n}

structure Stretches (R : ℝ) (γ : Exponent n →+ Exponent n) : Prop where
  one_le : 1 ≤ R
  onto (c : Chain n) (φ : Exponent n) : ∃ ψ, c.val (γ ψ) = c.val φ
  le (k : ℕ) (φ : Exponent n) : (γ φ).val.sobolev k ≤ R ^ (k + 1) * φ.val.sobolev k

theorem Stretches.mono (h : Stretches R γ) (l : R ≤ R') : Stretches R' γ := ⟨h.1.trans l, h.2, fun k φ => (h.le k φ).trans <|
  mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans h.1) l _) (Limit.Build.size_nonneg k φ)⟩

theorem stretches_smul {g : GL (Fin n) 𝔸} {D A D' A'} (a : Test.LevelSeminormBound (g⁻¹.1 *ᵥ ·) D A) (b : Test.LevelSeminormBound ((dualGL g)⁻¹.1 *ᵥ ·) D' A')
    (l : D * A ≤ R) (l' : D' * A' ≤ R) (det : |absDet g| ≤ R) : Stretches R (DistribSMul.toAddMonoidHom (Exponent n) g) := by
  have o : 1 ≤ R := (one_le_mul_of_one_le_of_one_le (mod_cast a.ne_zero.bot_lt) a.one_le).trans l
  have := a.pos; have := b.pos
  refine ⟨o, fun _ φ => ⟨g⁻¹ • φ, congrArg _ (smul_inv_smul g φ)⟩, fun k φ => max_le ?_ ?_⟩
  · exact (a.gauge_le (φ := φ.val) (fun _ => rfl) k).trans
      (mul_le_mul (by grw [l]; exact pow_le_pow_right₀ o k.le_succ) (le_max_left ..) (Test.gauge_nonneg _ k) (by positivity))
  change (Test.mirror (g • φ.val)).gauge k ≤ _
  grw [Test.mirror_act, Test.gauge_smul, b.gauge_le (φ := Test.mirror φ.val) (ψ := dualGL g • Test.mirror φ.val) (fun _ => rfl) k, ← mul_assoc]
  exact mul_le_mul (by grw [pow_succ', Real.norm_eq_abs, det, l']) (le_max_right ..) (Test.gauge_nonneg _ k) (by positivity)

open Filter in
theorem eventually_stretches (g : GL (Fin n) 𝔸) : ∀ᶠ R in atTop, Stretches R (DistribSMul.toAddMonoidHom (Exponent n) g) := by
  obtain ⟨D, A, a⟩ := Test.LevelSeminormBound.of_unit g⁻¹
  obtain ⟨D', A', b⟩ := Test.LevelSeminormBound.of_unit (dualGL g)⁻¹
  filter_upwards [eventually_ge_atTop (D * A), eventually_ge_atTop (D' * A'), eventually_ge_atTop |absDet g|] with R using stretches_smul a b

variable [HasField n]

theorem stretches_fmirror : Stretches 1 (Exponent.exponentFieldMirror (n := n)).toAddMonoidHom :=
  ⟨le_rfl, fun c φ => ⟨Exponent.exponentFieldMirror φ, by
    change c.val (Exponent.exponentFieldMirror _) = _
    rw [← c.fieldMirror_val, ← Chain.fieldMirror_val, c.fmirror_fmirror]⟩, fun k φ => by simpa using Test.sobolev_realPartFourierTransform_le φ.val k⟩

theorem fieldAnomaly_smul {c : Chain n} (h : c.IsFixed) (g : linearGL n) (a) :
    (g.1 • c).fieldAnomaly a = c.fieldAnomaly a ∧ (g.1 • c).fieldMirror.fieldAnomaly a = (absDet g.1)⁻¹ * c.fieldMirror.fieldAnomaly a := by
  have e (φ : Test (Fin n) ℝ) : g.1⁻¹ • (multGL n a)⁻¹ • φ = (multGL n a)⁻¹ • g.1⁻¹ • φ := by
    rw [smul_smul, smul_smul, ← _root_.mul_inv_rev, ← _root_.mul_inv_rev, mem_linearGL.1 g.2]
  have k (φ) := (h.smul g.2).G_mult a φ
  simp only [Chain.smul_G, e, h.G_mult, Test.integral_act] at k
  have x := k (Chain.origin n)
  have y := k (Test.mirror (Chain.origin n))
  simp [Chain.integral_origin c.dim_ne_zero] at x y
  constructor <;> linarith

@[simps] def Pair.move (g : linearGL n) (h : linearGL (base n)) (e : absDet h.1 = absDet g.1) (p : Pair n) : Pair n :=
  ⟨g.1 • p.chain, h.1 • p.det, p.fixed.smul g.2, p.det_fixed.smul h.2,
    fun a => ((fieldAnomaly_smul p.det_fixed h a).1.trans (p.first a)).trans (fieldAnomaly_smul p.fixed g a).1.symm,
    fun a => ((fieldAnomaly_smul p.det_fixed h a).2.trans (congrArg₂ (·⁻¹ * ·) e (p.second a))).trans (fieldAnomaly_smul p.fixed g a).2.symm⟩

@[simps] def Pair.mirror (p : Pair n) : Pair n :=
  ⟨p.chain.fieldMirror, p.det.fieldMirror, p.fixed.isFixed_fieldMirror, p.det_fixed.isFixed_fieldMirror, p.second, by simpa using p.first⟩

end
end FormsAsCovers.Graph

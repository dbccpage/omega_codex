import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.ThetaHodgeClass
import Gln.GaussianModel.AllRanks.Chain.Radii

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Whole
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Lower Filter Topology
open scoped Grand.Volume

section
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {n : ℕ} [HasField n] {φ : Grand.Test (Fin n) ℝ}

theorem size_odd (H : FarHeight W n) (odd : ∀ x, φ (-x) = -φ x) : (H.rho 0 φ).Size 0 0 := (H.origin.isNumber_scalar φ).size fun ε p => .of_forall fun k => by
  have : (H.dir k).scalar 0 (H.window k) φ = 0 := Finset.sum_involution (fun t _ => -t) (fun t _ => by simp [odd, Weil.logs_neg])
    (fun t _ ne e => ne (by have := odd (Scalar.addr (H.side k) t); rw [← map_neg, e] at this; rw [show φ (Scalar.addr (H.side k) t) = 0 by linarith]; exact zero_smul ℝ _))
    (Finset.forall_mem_image.2 fun u m => Finset.mem_image.2 ⟨-u, by
      simp only [Fintype.mem_piFinset, Finset.mem_Icc, Pi.neg_apply] at m ⊢; exact fun i => by have := m i; omega, funext fun _ => by simp [neg_div]⟩) fun _ _ => neg_neg _
  have := H.unit_pos k
  simp only [Pi.zero_apply, *, abs_zero, map_zero]; positivity

theorem size_far {s : Sight n (Sht W n)} (far : s.IsFar) (odd : ∀ x, φ (-x) = -φ x) : (s.ρ φ).Size 0 0 := by
  induction far generalizing φ with
  | second H => exact size_odd H odd
  | first H m =>
    have zero : φ.realPartFourierTransform.realPartFourierTransform = 0 := DFunLike.ext _ _ fun x => by simp [Test.fmirror_fmirror, odd]
    exact size_odd (φ := φ.realPartFourierTransform) H fun x => by have := Test.fmirror_fmirror (φ := φ.realPartFourierTransform) x; simp only [zero, map_zero, Test.zero_apply] at this; linarith
  | flow _ ξ ih => exact ih (φ := Real.exp ξ • φ) (by simp [odd])
  | act _ g ih => exact ih (φ := g.1 • φ) (by simp [Test.act_apply, Matrix.mulVec_neg, odd])

end

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n]

theorem exists_trivialUnits (𝓖 : Grand.Setting L n) : ∃ o : ℝ →+ Exponent n, Function.Injective o ∧ ∀ t, 𝓖.factor.monos.Mono (o t) 1 ∧ ∀ c : Chain n, c.G (o t).val = 0 := by
  obtain ⟨β, zero, one⟩ : ∃ β : Grand.Test (Fin n) ℝ, β 0 = 0 ∧ Grand.Test.mass β = 1 := let ⟨ψ, _, _, _, a, b, _⟩ := Chain.exists_origin n
    ⟨Blur.Hodge.bell n - ψ, by simp [a], by rw [map_sub, show Grand.Test.mass ψ = 0 from b (NeZero.ne n), sub_zero]; exact Blur.Hodge.integral_bell⟩
  obtain ⟨x, ne⟩ : ∃ x, β x ≠ 0 := by by_contra! h; simp [show β = 0 from DFunLike.ext _ _ h] at one
  let φ := Grand.Test.translate (-((2 : ℚ)⁻¹ • x)) β
  have mass : Grand.Test.mass (φ - Grand.Test.reflect φ) = 0 :=
    (map_sub ..).trans (sub_eq_zero.2 ((MeasureTheory.integral_neg_eq_self φ _).symm.trans (congrArg _ (funext (by simp)))))
  replace ne : φ - Grand.Test.reflect φ ≠ 0 := fun e => ne <| by
    simpa [φ, zero, ← add_smul, show (2⁻¹ + 2⁻¹ : ℚ) = 1 by norm_num] using DFunLike.congr_fun e ((2 : ℚ)⁻¹ • x)
  refine ⟨.mk' (fun t => ⟨t • (φ - Grand.Test.reflect φ), by simp, show Grand.Test.mass _ = _ by rw [map_smul, mass, smul_zero]⟩) fun _ _ => Exponent.ext (add_smul ..),
    fun _ _ e => smul_left_injective ℝ ne (congrArg Exponent.val e), fun t => ⟨⟨1, Blur.True.agrees_of_gap (𝓖 := 𝓖) fun s _ => tendsto_const_nhds.congr fun _ => ?_, ?_⟩, fun c => ?_⟩⟩
  · have := size_far (φ := t • (φ - Grand.Test.reflect φ)) s.isFar fun x => by simp; ring
    refine (s.gap_nonneg ..).antisymm ?_
    change s.gap (matrixClass 1) (t • (φ - Grand.Test.reflect φ)) ≤ 0
    rw [Sight.gap, matrixClass_one, map_one, disc_comm]
    exact this.disc_one_le.trans_eq (add_zero 0)
  · exact funext fun _ => map_one _
  change c.G (t • _) = 0
  rw [map_smul, map_sub, c.G_neg (Grand.Test.reflect_apply φ), sub_self, smul_zero]

end FormsAsCovers.Summit.Robustness.Whole

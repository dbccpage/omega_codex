import Gln.GaussianModel.Foundations.Moduli.Matrices.Geometry
import Gln.GaussianModel.Foundations.Moduli.Matrices.JointLaw
import Gln.GaussianModel.Foundations.Lines.Defs

namespace GaussianFoundations.Moduli.Matrices
open Lines Flags
variable {Ω : Lin} [Tensor Ω] [Complete Ω]

theorem exists_coordinates {E : Space Ω} {R : E.Sub} (h : R.IsSpace) :
    ∃ (G : Finset E.I) (f : InfHom E.Sub (Ω.Sub G)) (r : ℝ), ∀ Z, GaussianFoundations.rk (f Z) = r + (Z ⊓ R).rank.toReal := by
  obtain ⟨G, l⟩ := Space.Sub.isSpace_iff.1 h
  refine ⟨G, ⟨fun Z => (Z ⊓ R).1.on G, fun Y Z => by rw [inf_inf_distrib_right]; exact Ind.part_inf ..⟩, GaussianFoundations.rk (E.bot.on G), fun Z => ?_⟩
  have b := (Z ⊓ R).2.1
  rw [Space.Sub.rank, Ind.excess_eq_ofReal_excess_part (f := (Subtype.val : G → _)), ENNReal.toReal_ofReal (GaussianFoundations.exc_nonneg ..), GaussianFoundations.excess_of_ge₂ (Ind.part_mono b _)]
  · exact (add_sub_cancel ..).symm
  · rw [Ind.of_part, inf_comm (Z ⊓ R).1, ← sup_inf_assoc_of_le _ b]; exact le_inf (le_trans (inf_le_right (a := Z)) l) le_rfl

theorem exists_geometry [Theory] (A : Flags Ω) [A.IsLine] {p : ℕ} [Fact p.Prime] (h : A.HasChar p) :
    ∃ (ι : Type) (_ : Finite ι), Nonempty (Geometry (ZMod p) (Ω.Sub ι)) := by
  obtain ⟨P, -, -, H⟩ := (Theory.out Ω).points h
  choose line D s _ g using fun l : (ZMod p)ˣ × ZMod p => H l.1 l.1.ne_zero l.2
  have t : A.IsTripod := IsLine.tripod
  have tri {z z'} (n : z ≠ z') : (A.about (P z).step (P z').step).IsTripod := by
    simpa using (line (.mk0 _ (sub_ne_zero.2 n.symm), z)).tripod
  have law (l : (ZMod p)ˣ × ZMod p) {z z'} (n : z ≠ z') := joint_laws (tri (by simpa)) (tri n) (g l z z' n)
  obtain ⟨G, f, r, e⟩ := exists_coordinates (law (1, 0) zero_ne_one).1
  have flag (x : ZMod p × ZMod p) : IsFlag (Flags.total (P x.1).step (P x.2).step) :=
    ⟨fun _ _ l => iSup_mono fun _ => Space.Sub.tens_mono le_rfl ((P _).flag.anti (by linarith)),
      fun l => top_unique (le_iSup_of_le 0 (by simp [(P _).flag.top, l]))⟩
  refine ⟨G, inferInstance, ⟨A.unit * A.unit / 2, r, fun x a => f (Flags.total (P x.1).step (P x.2).step a), fun l c => f (D l c),
    half_pos (mul_pos t.unit_pos t.unit_pos), fun x => (OrderHomClass.mono f).comp_antitone (flag x).anti,
    fun l => (OrderHomClass.mono f).comp_antitone (s l).flag.anti, fun x l => congrArg f (((flag x).top le_rfl).trans ((s l).flag.top le_rfl).symm),
    fun j a c ha hc => ?_, fun j c d n => ?_⟩⟩
  · rw [← map_inf, e, point, add_zero (_ + j.1.2)]
    have := (law j.1 (z := j.2) (z' := j.2 + 1) (by simp)).2.1 a ha c hc
    dsimp only [Flags.unit] at this ⊢; rw [this]
  · have := (law j.1 (z := j.2 + d / j.1.1) (z' := j.2) (by simpa)).2.2 c
    rw [show j.1.1 * (j.2 + d / j.1.1) + j.1.2 = j.1.1 * j.2 + j.1.2 + d by rw [mul_add, mul_div_cancel₀ _ j.1.1.ne_zero]; ring] at this
    rw [← map_inf, e]; exact add_eq_left.2 this

end GaussianFoundations.Moduli.Matrices

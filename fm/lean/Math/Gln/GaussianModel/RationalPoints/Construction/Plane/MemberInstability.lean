import Gln.GaussianModel.RationalPoints.Construction.Plane.MatrixCone
import Gln.GaussianModel.RationalPoints.Construction.Plane.Limit.SummandFlags

noncomputable section
namespace GaussianFoundations.Points.Construction.Plane
open Matrix Zeros Zeros.Spectrum SlopeInstability Filter Topology
variable {Z : Flow} {S : Spectrum Z} {π : S.Zero} {e : S.N} {I α : Type*} [Fintype I] [DecidableEq I] [Lattice α] [BoundedOrder α] [RankLattice α]

namespace Member

theorem forall_support {ι T : Type*} {s : Finset ι} {x : ι → T} {w : ι → NNReal} {p : T → Prop} (h : ∀ i, p (x i)) :
    ∀ y ∈ (∑ i ∈ s, Finsupp.single (x i) (w i)).support, p y := fun y m =>
  let ⟨i, _, k⟩ := Finsupp.mem_support_finsetSum y m; ((Finsupp.mem_support_single ..).1 k).1 ▸ h i

variable (M : Member e I α)

theorem pos_size (b) : ∀ σ, (mat σ (M.size b)).PosSemidef
  | .A => .of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.2 (isSymm_mat ..)) fun s =>
    (M.size_nonneg b (.inl (realVectorEmbedding e s))).trans_eq (Form.apply_realVectorEmbedding ..)
  | .M => IntForm.posSemidef (M.size b).2.2 fun t => M.size_nonneg b (.inr t)

variable [CompleteSpace α] (minimal : N.Minimal π e)

def system : System I {c : Chain M.V.Fin // M.V.FiniteMeanSquareSlope c} (Side.m e) where
  heat c X := M.V.heat c (dual X)
  law c := ∑ j ∈ .range c.1.n, .single (mat · (M.V.chern c j)) (c.1.rank j).toNNReal
  base := ∑ a, .single (mat · (M.γ a)) (rk (M.H a)).toNNReal
  err := ∑ b, .dirac (mat · (M.size b))
  m_pos | .A => norm_sq_pos minimal | .M => one_pos
  law_symm _ := forall_support fun _ => isSymm_mat _
  base_symm := forall_support fun _ => isSymm_mat _
  err_pos := forall_support M.pos_size
  continuous c := M.continuousOn_chainInstability_dual minimal c.2
  instabilitySmul _ _ _ p := by rw [dual_smul, M.V.finiteSecondMoment_smul _ _ p]
  sqrt_subadditive c _ _ h h' := by rw [dual_add]; exact DegreeData.sqrt_chainInstability_add_le (M.finite_dual minimal c.2 h) (M.finite_dual minimal c.2 h')
  instabilityMono {_ c _} := M.chainInstability_dual_mono minimal c.2
  second_mono X l := by simpa [second, DegreeData.mean, sq, dual_apply] using M.V.mean_sq_le (dual X) l
  law_le c _ h := by
    simpa [second, DegreeData.mean, DegreeData.instability, sq, dual_apply] using DegreeData.instability_nonneg (M.finite_dual minimal c.2 h)
  base_le c X h := by
    have C : Continuous fun t : ℝ => M.V.mean M.split (dual (X + t • 1) · ^ 2) := by simp only [DegreeData.mean]; fun_prop
    simpa [second, M.mean_split, sq, dual_apply] using le_of_tendsto_of_tendsto C.continuousWithinAt (M.tendsto_chainInstability_dual_shift minimal c.2 h) <|
      eventually_nhdsWithin_of_forall fun t p => by
        obtain ⟨P, k, -⟩ := h.exists_mixture (e := e) (t := t) p
        simp only [← k.mix]; exact M.mean_split_le (M.V.isDegree_mix _) (c.2.mix _)
  bogomolov c X X' h h' := by
    have := M.chainInstability_dual_le_add minimal c.2 le_rfl h h'
    simp [second, bracket, rise, M.mean_split, dual_apply] at this ⊢
    simp only [DegreeData.mean] at this; linarith
  settle c X' ε h' pos := by
    obtain ⟨c', l, f, p, q⟩ := M.exists_settled minimal c.2 h' pos
    exact ⟨⟨c', f⟩, l, p, by simpa [second, DegreeData.mean, DegreeData.instability, sq, dual_apply, -dual_sub] using q⟩

@[simp] theorem system_chainInstability (c X) : (M.system minimal).heat c X = M.V.heat c (dual X) := rfl
@[simp] theorem eval_law (c f) : ((M.system minimal).law c).eval f = M.V.mean c fun g => f (mat · g) := by simp [system, DegreeData.mean]
@[simp] theorem eval_base (f) : (M.system minimal).base.eval f = M.V.mean M.split fun g => f (mat · g) := by simp [system, M.mean_split]
@[simp] theorem eval_err (f) : (M.system minimal).err.eval f = ∑ b, f (mat · (M.size b)) := by simp [system]

end Member
end GaussianFoundations.Points.Construction.Plane

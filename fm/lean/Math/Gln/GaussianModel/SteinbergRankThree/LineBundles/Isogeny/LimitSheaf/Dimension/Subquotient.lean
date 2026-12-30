import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.MatrixAction
noncomputable section
namespace SteinbergRankThree.Isogeny
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub
variable {K : Lin} {α ι κ : Type} [Finite α] (S : Subquot K α)

instance subquotCompl [Finite ι] [ComplementedLattice (K.Sub (ι × α))] : ComplementedLattice (S.lin.Sub ι) :=
  have := Fact.mk (S.bot_le_top (ι := ι)); (S.orderIso ι).symm.complementedLattice

variable [Scalars K]

private def cl : S.top →+ S.lin.M := QuotientAddGroup.mk' _

omit [Scalars K] in
private theorem cl_ext {f g : Op S.lin} (h : ∀ t, f (cl S t) = g (cl S t)) : f = g := DFunLike.ext _ _ (Quotient.ind h)

private def act (c : ℂ) : S.lin.M →+ S.lin.M :=
  QuotientAddGroup.map _ _ (DistribSMul.toAddMonoidHom S.top c) fun _ m => SMulMemClass.smul_mem (s := S.bot) c m

private theorem act_mem [Finite ι] (Y : S.lin.Sub ι) (c : ℂ) {y} (m : y ∈ Y) : (fun i => act S c (y i)) ∈ Y := by
  obtain ⟨t, rfl⟩ := S.cls_surjective y
  exact (S.flat_mem_lift Y (t := c • t)).1 (Scalars.scalar_mem _ c ((S.flat_mem_lift Y).2 m))

private def actOp (c : ℂ) : Op S.lin := ⟨act S c, S.lax (scalar c : Op K).graph, fun v w => by
  have h (t : Unit ⊕ Unit → S.top) : S.flat t ∈ (scalar c : Op K).graph.left α ↔ c • t (.inl ()) = t (.inr ()) := by
    rw [mem_left, Subtype.ext_iff, funext_iff]
    exact forall_congr' fun a => by rw [← Sum.elim_comp_inl_inr fun i => S.flat t (i, a)]; exact Op.rel_graph
  simp only [Lin.Sub.Rel, S.lax_apply, S.mem_induce, h]
  constructor
  · rintro ⟨t, e, k⟩
    exact funext fun _ => (congrArg (act S c) (congrFun k (.inl ()))).symm.trans ((congrArg (cl S) e).trans (congrFun k (.inr ())))
  · obtain ⟨t, rfl⟩ := S.cls_surjective v
    rintro rfl; exact ⟨Sum.elim t (c • t), rfl, by ext (_ | _) <;> rfl⟩⟩

instance subquotScalars : Scalars S.lin where
  scalar := .mk' ⟨⟨actOp S, cl_ext S fun t => congrArg (cl S) (one_smul ℂ t)⟩, fun a b => cl_ext S fun t => congrArg (cl S) (mul_smul a b t)⟩
    fun a b => cl_ext S fun t => congrArg (cl S) (add_smul a b t)
  scalar_mem := act_mem S

theorem cls_smul (c : ℂ) (t : ι → S.top) : S.cls (c • t) = c • S.cls t := rfl

variable [Fintype ι] (A : Matrix κ ι ℂ)

theorem cls_matAct (t) : S.cls (matAct A t) = matAct A (S.cls t) := funext fun k => by
  change cl S _ = _; rw [matAct_apply, matAct_apply, map_sum]; rfl

theorem flat_matAct (t) : S.flat (matAct A t) = fun p => matAct A (fun i => S.flat t (i, p.2)) p.1 := by ext; simp [Subquot.flat]

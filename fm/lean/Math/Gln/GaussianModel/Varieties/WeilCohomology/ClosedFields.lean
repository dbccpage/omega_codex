import Gln.GaussianModel.Varieties.Pascal.Field
import Gln.GaussianModel.Foundations.Integers.Main
import Gln.GaussianModel.QuaternionForms.GlobalCurve.GaloisCovers.OperatorField
import Gln.GaussianModel.Foundations.Laurent.GaloisGroup.OperatorGaloisTheory

noncomputable section

namespace GaussianVarieties.Setting
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent GaussianCohomology Filter Topology MulOpposite

section
variable {A B H : Type} [OpField A] [OpField B] [Group H] [TopologicalSpace H]

def mirrorAction (ρ : OpAction H B) : OpAction H (Mirror B) :=
  ⟨fun g => mirror (ρ g), fun _ => congrArg op (ρ.one_apply _), fun _ _ _ => congrArg op (ρ.mul_apply ..), fun _ => continuous_op.comp (ρ.continuous _)⟩

theorem over_mirror {ρ : OpAction H B} {φ : A →ₒ B} (o : ρ.Over φ) : (mirrorAction ρ).Over (mirror φ) := by
  refine ⟨fun {x} => ⟨?_, fun h => ?_⟩, fun g S x c f => ?_⟩
  · rintro ⟨y, rfl⟩ g; exact congrArg op (o.fixes g _)
  · obtain ⟨y, e⟩ := o.mem_range.2 fun g => congrArg unop (h g)
    exact ⟨op y, congrArg op e⟩
  · obtain ⟨θ, u, l, e⟩ := o.constants g⁻¹ S (fun n => g • (x n).unop) c fun s h => g.symm_apply_eq.2 (f s h).symm
    simp only [inv_smul_smul] at e
    exact ⟨op θ, u.op, Mirror.lies_unop.1 l, fun n => congrArg op (e n).symm⟩

theorem algClosed_mirror (h : AlgClosed A) : AlgClosed (Mirror A) := by
  let e : A →ₒ Mirror (Mirror A) := ⟨(RingEquiv.opOp A).toRingHom, fun _ _ => rfl, fun _ => rfl⟩
  have := ((over_mirror (AlgClosure.galois (Mirror A))).comp_right (α := e) (RingEquiv.opOp A).surjective).isGalois.surjective
  obtain ⟨ψ, -, k⟩ := (AlgClosure.emb (Mirror A)).exists_inverse fun y => have ⟨x, h⟩ := this (op y); ⟨op x, congrArg unop h⟩
  exact .of_surjective (φ := ψ) fun x => ⟨_, DFunLike.congr_fun k x⟩

end

variable [Setting]

theorem algClosed_of_isClosure {N : SubField L} [Products N.lin] (h : IsClosure N N) : AlgClosed (Mirror (Op N.lin)) :=
  algClosed_mirror (algClosed_op.2 (.of_image N.incl (by rwa [QuaternionForms.Global.World.image_incl]) Products.out.rich))

instance algClosed_R : AlgClosed R := algClosed_of_isClosure (Integers.isClosure_constants L)

instance algClosed_F : AlgClosed F := algClosed_of_isClosure (isClosure.self (Integers.rich Θ.constants_le))

theorem actOp_one (x) : actOp 1 x = x := graphIn_injective <| (graphIn_onOps _ _ x).trans <| by
  simp [act, galExt.one_apply, (flow_spec (graphIn_mem x)).1]

theorem actOp_mul (y z x) : actOp (y * z) x = actOp y (actOp z x) := graphIn_injective <| by
  have (z : Z) (x) : graphIn (actOp z x) = flow z.1.toAdd (galExt z.2⁻¹ (graphIn x)) := graphIn_onOps _ _ x
  have m := galExt.mem z.2⁻¹ (graphIn_mem x)
  rw [this, this, this, ← ((flow_spec m).2.2 _).2.2.2, ← ((flow_spec (galExt.mem _ m)).2.2 _).2.2.1]
  simp [galExt.mul_apply, add_comm]

theorem continuous_actOp (x) : Continuous (actOp · x) := by
  have m := graphIn_mem x
  have : Continuous fun z => act z (graphIn x) := continuous_iff_continuousAt.2 fun z =>
    (((flow_spec (galExt.mem z.2⁻¹ m)).2.1.comp (continuous_toAdd.comp continuous_fst)).tendsto z).congr_dist <| by
      simpa [act, galExt.mem _ m] using (tendsto_const_nhds (x := galExt z.2⁻¹ (graphIn x))).dist (((galExt.continuous m).comp continuous_snd.inv).tendsto z)
  exact continuous_op.comp (f := fun z => Mirror.of.symm (actOp z x)) <| Op.isUniformEmbedding_graph.isEmbedding.continuous_iff.2 <|
    (Isometry.of_dist_eq (f := (Kbar.incl ·)) (by simp)).comp_continuous_iff.1 (this.congr fun z => (graphIn_onOps _ (act_mem z) x).symm)

def galAction : OpAction G F := mirrorAction (.ofAction galExt.action)

theorem faithful_galAction : galAction.Faithful := fun g h => OpAction.faithful_ofAction.2 galExt.faithful_action g fun x => congrArg unop (h (op x))

theorem actOp_inr (g : G) : ⇑(actOp (1, g)) = ⇑(galAction g) := funext fun x => graphIn_injective <| (graphIn_onOps _ _ x).trans <|
  (flow_spec (galExt.mem _ (graphIn_mem x))).1.trans ((congrArg (Kbar.incl ·) (graph_ofFEmb ..)).trans (galExt.incl_action ..)).symm

theorem exists_over : ∃ (K : Type) (_ : OpField K) (φ : K →ₒ F), galAction.Over φ := by
  have := products Θ.constants_le
  refine ⟨_, inferInstance, onOps ((SitedFieldEmbedding.id L).toPartialFieldEmb Θ.field) galExt.le, over_mirror (OpAction.over_ofAction.2 ?_)⟩
  ext ι _ Y
  refine (galExt.action.fixed_apply.trans ?_).trans (?_ : Θ.field (Kbar.incl Y) ↔ _)
  · simp only [galExt.fixed_iff, Kbar.incl_mem, true_and, ← galExt.incl_action, Kbar.incl.eq_iff]
  refine ⟨fun m => ⟨Θ.field.toLin (Kbar.incl Y), trivial, show Kbar.toLin (Θ.field.incl _) = Y by simp [m]⟩, ?_⟩
  rintro ⟨Y, -, rfl⟩
  exact (congrArg (Θ.field ·) (Kbar.incl_toLin (galExt.le (Θ.field.incl_mem Y)))).mpr (Θ.field.incl_mem Y)

end GaussianVarieties.Setting

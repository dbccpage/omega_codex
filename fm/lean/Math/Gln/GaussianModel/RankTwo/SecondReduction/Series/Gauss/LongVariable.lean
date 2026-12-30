import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.KernelExpressions
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.ExplicitKernels
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Taylor.Basic
import Gln.GaussianModel.RankTwo.SecondReduction.Series.BoundedFunctions

noncomputable section
namespace RankTwoForms.Integers.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter ValuedField Orbits
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {κ : Type} [Finite κ] {S : Set Site}

structure Letter (A : Frame W (.N τ)) where
  long : Frame W ((Width.N τ).mul (.N τ))
  both : Frame W ((Width.N τ).mul ((Width.N τ).mul (.N τ)))
  joint : IsJoint A.toActs long.toActs both.toActs
  disjoint : Disjoint A.sites long.sites
  sites_both : both.sites = A.sites ∪ long.sites

theorem exists_letter (A : Frame W (.N τ)) (c : S.Countable) : ∃ Λ : Letter A, Disjoint S Λ.long.sites := by
  obtain ⟨B, d⟩ := Frame.exists_fresh (W := W) (Q := (Width.N τ).mul (.N τ)) (c.union A.finite.countable)
  rw [Set.disjoint_union_left] at d
  obtain ⟨C, s, k⟩ := A.exists_kronecker B d.2
  exact ⟨⟨B, C, ⟨((Width.N τ).ratio_const 1).congr (by simp), k _ _⟩, d.2, s⟩, d.1⟩

theorem neutral_flag {Q Q' : Width τ} (B : Frame W Q') (t) : Neutral (flag Q B.toActs t) ∧ On B.sites (flag Q B.toActs t) :=
  ⟨(B.op_block ▸ B.neutral_op (.block _) (.block _) (entries_indicator _)).image (Class.top _), flag_mem B.on_act t⟩

theorem const_mem_integers (a : Qbar) : (fun _ : τ => a) ∈ integralFunctions₂ Adm := mem_integers_iff_forall_short_pow.2 (Powers.adm a)

variable [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] (Φ : HugePrime Q W)

def ordinary {P : Width τ} (B : Frame W P) : Ordinary P Adm Φ.Star where
  toActs := B.toActs.map (Φ.diag.comp Φ.baseSubspaceEmb).toHom
  res := B.toActs.map ((Φ.pow.isScalingEmbedding₂ one_pos).res.comp Φ.baseResidueEmb).toHom
  sites := B.sites
  countable := B.finite.countable
  on_act h := by rw [Class.HasMap, Acts.map_act, ← Hom.map_graph]; exact SitedFieldEmbedding.on _ (B.on_act h)
  red_act _ := by rw [Acts.map_act, Acts.map_act, ← Hom.map_graph, ← Hom.map_graph]; exact ((Φ.pow.isScalingEmbedding₂ one_pos).res_red (Φ.old _)).symm

def Letter.star {A : Frame W (.N τ)} (Λ : Letter A) : Joint ((Width.N τ).mul (.N τ)) (ordinary Φ A) :=
  ⟨ordinary Φ Λ.long, ordinary Φ Λ.both, ⟨Λ.joint.ratio, fun a b => (congrArg _ (Λ.joint.kronecker a b)).trans (Hom.onMap_mul _)⟩, Λ.disjoint, Λ.sites_both⟩

variable {Φ} in
theorem Letter.kernel_eq_generator_expression {A : Frame W (.N τ)} (Λ : Letter A) {U : Type} {E : ∀ {ι : Type} [Finite ι], (U → Φ.Star.Mod ι) → Prop} (h : IsBallClosedClass @E)
    (old : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Bdl X → ReductionsMemClass @E fun _ => Φ.diag (Φ.old X)) {β ϖ : U → Φ.Star.Map Unit Unit} (d : Disjoint A.sites S)
    (g : ∀ u, Generators (fun t => Φ.diag (Φ.old (flag (.N τ) Λ.long.toActs t))) Λ.long.sites S (β u) (ϖ u))
    (x : ReductionsMemClass @E fun u => (β u).graph) (y : ReductionsMemClass @E fun u => (ϖ u).graph) (a : Qbar) (ε : ℝ) :
    ReductionsMemClass @E fun u => (dilation κ (ordinary Φ Λ.both).toActs (ϖ u) * each κ (β u)).preimage (Φ.diag (Φ.old (kernelAt κ A.toActs (fun _ => a) ε))) :=
  h.kernel (ordinary Φ Λ.both) Λ.joint.ratio (fun u => On.compl (g u).on_ϖ (by simp [ordinary, Λ.sites_both, d.mono_right, Set.disjoint_sdiff_right]))
    (fun u => (g u).act_ϖ) (fun u => ⟨by simpa [flag_one] using ((g u).act_β 1).1, by simpa [flag_eq_bot] using ((g u).act_β 0).2⟩)
    (fun e => by rw [ordinary, Acts.map_op, ← Hom.map_graph]; exact old (Λ.both.bdl_hasMap_op _ _ e)) x y
    (old ((A.bdl_hasMap_op _ _ (isMonic_at (Q := .N τ) (const_mem_integers a) ε).rem.block).preimage (Class.bot _)))

end RankTwoForms.Integers.Gauss

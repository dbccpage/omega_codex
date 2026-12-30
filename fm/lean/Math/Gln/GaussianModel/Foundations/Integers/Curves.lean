import Gln.GaussianModel.Foundations.Integers.Periods
import Gln.GaussianModel.Foundations.Integers.PrimitiveElement
import Gln.GaussianModel.Foundations.Integers.CommonExtension
import Gln.GaussianModel.Foundations.CodesAndCurves.Points
import Gln.GaussianModel.Foundations.CodesAndCurves.RichCodes
import Gln.GaussianModel.Foundations.CodesAndCurves.Symmetry.Defs
import Gln.GaussianModel.Foundations.Limit.Main
import Gln.GaussianModel.Foundations.Places.Main

noncomputable section
namespace GaussianFoundations.Integers
open Lin.Sub Filter Topology Galois Places MeasureTheory Set Probe
variable {L : Lin} [World L] {Θ : Theta L} {Z : Flow}

theorem Cover.exists_generator [LowTwists] [Theory] [HasCopies L] (N : Cover Θ Z) :
    ∃ A : L.Sub Unit, N.field A ∧ FiniteHeight (N.act · A) ∧ Function.Injective (N.act · A) ∧ fieldOf (N.act · A) = N.field := by
  obtain ⟨A, a, ⟨C, h⟩, inj⟩ := N.exists_primitive
  obtain ⟨C', k⟩ := Θ.ht_le
  obtain ⟨π, i⟩ := exists_indep A (Θ.A 0)
  have t := N.le (Θ.mem 0)
  have m := N.field.inf a (N.field.perm_mem π t)
  have ne : A ≠ ⊥ := by rintro rfl; simpa using congrArg Z.pos (@inj (Z.real 1) 1 (by simp))
  have ne' : Θ.A 0 ≠ ⊥ := fun e => one_ne_zero (N.injective_theta (by simpa [e] using (N.act_theta (Z.real 1) 0).symm))
  have both {F : SubField L} (h : F (A ⊓ perm π (Θ.A 0))) : F A ∧ F (Θ.A 0) :=
    have c : F.toClass.IsCopyClosedClass := ⟨F.closed, F.perm_mem⟩
    ⟨c.of_inf_pow i (by rwa [Ne, ← rk_eq_zero, Emb.rk_eq, rk_eq_zero]) (by simpa), (F.perm_iff π).1 (c.of_inf_pow i.symm ne (by simpa [inf_comm]))⟩
  have inj : Function.Injective (N.act · (A ⊓ perm π (Θ.A 0))) := fun u u' e => inj (both (F := agree (N.act u) (N.act u')) ⟨⟨m, m⟩, e⟩).1.2
  refine ⟨_, m, ⟨C + C', fun u => ?_⟩, inj, N.fieldOf_eq m inj (fieldOf_le.2 ⟨constants_le_fieldOf _, fun s => ?_⟩)⟩
  · have b := Invariant.bdl_perm π (k (Z.pos u)).1
    simp only [PHom.map_inf _ a (N.field.perm_mem π t), PartialFieldEmb.map_perm _ _ t, N.act_theta, zero_add, add_mul]
    exact ⟨Bdl.inf (h u).1 b, (ht_inf_le (h u).1 b).trans (add_le_add (h u).2 ((Invariant.ht_perm π (k _).1).trans_le (k _).2))⟩
  · simpa [N.act_theta] using (both (F := into (N.act (Z.real s)) _) ⟨m, fieldOf_self (N.act · _) (Z.real s)⟩).2.2

variable [PrimeNumbers]

theorem Theta.exists_rich_extension₂ (Θ : Theta L) (s : (Neutral : Class L).HasSwaps) : ∃ (L' : Lin) (_ : World L') (φ : Ext L L') (b : Bounds .line),
    φ.Keeps ∧ (Neutral : Class L').HasSwaps ∧ b.Lipschitz ∧ Rich b Neutral fun t => φ (Θ.A (Flow.line.pos t)) := by
  obtain ⟨L', _, ⟨Λ⟩⟩ := Limit.exists_power L
  obtain ⟨b, f, l, ⟨W⟩⟩ := Θ.code.exists_windows
  exact ⟨L', _, Λ.emb, b, Λ.keeps, Λ.hasSwaps_neutral fun _ => s, l Θ.lipschitz, W.rich f ⟨Λ.1, Nat.hyperfilter_le_atTop⟩ fun _ => Λ.to_emb _⟩

variable [RichFamilyGivesCurve]

instance : ThetaIsCurve where
  out Θ s := by
    obtain ⟨L₁, _, φ, b, keeps, s, -, rich⟩ := Θ.exists_rich_extension₂ s
    obtain ⟨L₂, _, ψ, keeps', k, h⟩ := RichFamilyGivesCurve.out rich (Θ.map φ.weak).faithful.injective fun u _ g z _ n => (Θ.map φ.weak).code.rk_translate g z n u
    obtain ⟨c, e, const, -⟩ := h
    exact ⟨L₂, _, _, _, ψ.comp φ, c, keeps'.comp keeps, k s, congrFun e, fun _ _ _ n => const (φ.neutral_iff.2 n)⟩

instance [LowTwists] [Theory] [ThetaPeriods] [CodeSymmetries] [CodesHaveTestExtension] : CoversAreCurves where
  fixed {L} _ _ Θ := by
    obtain ⟨L₁, _, φ, k₁, s, all⟩ := CodesHaveTestExtension.out L
    obtain ⟨L₂, _, ψ, b', k₂, s, lip, isRich_field₂⟩ := (Θ.map φ.weak).exists_rich_extension₂ (s HasCopies.swaps)
    obtain ⟨⟨L₃, χ, k₃, s⟩, curves⟩ := exists_fixed s
    let j := χ.comp (ψ.comp φ)
    refine ⟨L₃, _, inferInstance, inferInstance, j, fun N => ?_⟩
    obtain ⟨A, a, fin, inj, gen⟩ := N.exists_generator
    obtain ⟨θ, -, code⟩ := N.exists_classes a inj
    obtain ⟨b, rich, sym, -⟩ := all θ (code a fin) fin
      (eq_univ_of_forall fun u => ⟨(N.act u).restrict gen.le, fun _ _ _ => N.act.const u, fun z => N.act.apply_apply z u a⟩)
    obtain ⟨c, e, const⟩ := curves (rich.map ψ (Q := Neutral) fun _ => ψ.neutral_iff.2) (fun u u' e => inj (by simpa using e)) (sym.map rich ψ)
    have const' {ι : Type} [Finite ι] {X : L.Sub ι} (n : Neutral X) : c.C (j X) := const (by simpa)
    replace isRich_field₂ := isRich_field₂.map χ (Q := c.C.toClass) fun _ => const
    obtain ⟨S, count, o⟩ := exists_on_of_continuous c.continuous
    obtain ⟨T, count', o'⟩ := exists_on_of_continuous Θ.uniformContinuous.continuous
    obtain ⟨π, d⟩ := Site.exists_disjoint c.σ.countable (count.union count')
    refine ⟨⟨j, k₃.comp (k₂.comp k₁.keeps), s, { c with σ := c.σ.copy π, off := fun z => On.compl (On.inl (o z)) d.symm }, const', fun m => ?_,
      ⟨A, a, congrFun e⟩, fun t => j.on_iff.2 (On.compl (On.inr (o' t)) d.symm), ⟨b', lip, isRich_field₂⟩, fun D G l cD cG => ?_⟩, rfl⟩
    · exact (fieldOf_le (F := .preimage j.toFieldEmbedding ⟨c.Alg, c.closed_alg, fun _ _ => c.alg_perm.2⟩)).2
        ⟨fun _ _ _ n => c.alg_of_const (const' n), fun z => by have := c.alg_code z; rwa [e] at this⟩ (gen.ge m)
    · obtain ⟨p, u, g⟩ := isRich_field₂.exists_generic (fun _ _ _ m => c.C.neutral (l m)) cD cG
      exact ⟨_, g, frequently_ae_iff.1 (frequently_pure p (j.continuous.comp Θ.code.uniformContinuous.continuous) u)⟩

end GaussianFoundations.Integers

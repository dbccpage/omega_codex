import Gln.GaussianModel.Foundations.Integers.Main

namespace QuaternionForms.Global.Export.Basic
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Galois GaussianFoundations.Probe Lin.Sub Set Filter MeasureTheory

theorem exists_realisation {L : Lin} [World L] [HasCopies L] {Θ : Theta L} {Z : GaussianFoundations.Flow} (N : Cover Θ Z) :
    ∃ (L' : Lin) (_ : World L'), Nonempty (Realisation N L') := by
  obtain ⟨L₁, _, φ, k₁, s, all⟩ := CodesHaveTestExtension.out L
  obtain ⟨L₂, _, ψ, b', k₂, s, lip, isRich_field₂⟩ := (Θ.map φ.weak).exists_rich_extension₂ (s HasCopies.swaps)
  obtain ⟨⟨L₃, χ, k₃, s⟩, curves⟩ := exists_fixed s
  let j := χ.comp (ψ.comp φ)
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
  refine ⟨L₃, _, j, k₃.comp (k₂.comp k₁.keeps), s, { c with σ := c.σ.copy π, off := fun z => On.compl (On.inl (o z)) d.symm }, const', fun m => ?_,
    ⟨A, a, congrFun e⟩, fun t => j.on_iff.2 (On.compl (On.inr (o' t)) d.symm), ⟨b', lip, isRich_field₂⟩, fun D G l cD cG => ?_⟩
  · exact (fieldOf_le (F := .preimage j.toFieldEmbedding ⟨c.Alg, c.closed_alg, fun _ _ => c.alg_perm.2⟩)).2
      ⟨fun _ _ _ n => c.alg_of_const (const' n), fun z => by have := c.alg_code z; rwa [e] at this⟩ (gen.ge m)
  · obtain ⟨p, u, g⟩ := isRich_field₂.exists_generic (fun _ _ _ m => c.C.neutral (l m)) cD cG
    exact ⟨_, g, frequently_ae_iff.1 (frequently_pure p (j.continuous.comp Θ.code.uniformContinuous.continuous) u)⟩

end QuaternionForms.Global.Export.Basic

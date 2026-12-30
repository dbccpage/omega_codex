import Gln.GaussianModel.RankTwo.Square.Kernels.Existence
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.DivisorCopies
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.PrimeParts

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Probe
open GaussianFoundations.Flow (line)
open GaussianFoundations.Moduli (fieldOfConstants)
variable {L : Lin} [World L]

theorem exists_saturated_realisation [HasCopies L] {Θ : GaussianFoundations.Integers.Theta L} {Z : Flow} (N : GaussianFoundations.Integers.Cover Θ Z) {U : Set Site} (n : U.Countable) :
    ∃ (L' : Lin) (_ : World L') (_ : Large L') (R : Realisation N L'), Motives.GaloisCurveConstruction.Saturated L' ∧
      (fieldOfConstants R.curve.C).Swaps (fieldOfConstants R.curve.C) ∧ Disjoint R.curve.σ.sites U := by
  obtain ⟨L₁, _, φ, k₁, s, all⟩ := CodesHaveTestExtension.out L
  obtain ⟨L₂, _, ψ, b', k₂, s, lip, isRich_field₂⟩ := (Θ.map φ.weak).exists_rich_extension₂ (s HasCopies.swaps)
  obtain ⟨A, a, fin, inj, gen⟩ := N.exists_generator
  obtain ⟨θ, -, code⟩ := N.exists_classes a inj
  obtain ⟨b, rich, sym, -⟩ := all θ (code a fin) fin
    (Set.eq_univ_of_forall fun u => ⟨(N.act u).restrict gen.le, fun _ _ _ => N.act.const u, fun z => N.act.apply_apply z u a⟩)
  replace sym := sym.map rich ψ
  replace rich := rich.map ψ (Q := Neutral) fun _ => ψ.neutral_iff.2
  obtain ⟨L₃, _, χ, c, k₃, s, e, const, swaps⟩ := Moduli.SpecZ.exists_curve (F := ⟨L₂, _⟩) rich sym (fun u u' e => inj (by simpa using e)) s
  replace sym := sym.map rich χ
  replace rich := rich.map χ (Q := c.C.toClass) fun _ => const
  obtain ⟨L₄, _, ω, k₄, large, copies⟩ := Motives.GaloisCurveConstruction.exists_large (Θ.map (χ.comp (ψ.comp φ)).weak).primes s
  obtain ⟨C, image, ⟨σ⟩⟩ := exists_sections_image (e ▸ c.σ) ω k₄.slopes
  have up {ι : Type} [Finite ι] {X : L₃.Sub ι} (m : c.C X) : C (ω X) := image.ge ⟨X, m, rfl⟩
  obtain ⟨c', rfl, e, -⟩ := (rich.map ω (Q := C.toClass) fun _ => up).exists_curve (fun u u' e => inj (by simpa using e)) σ
    fun u n g z X k => sym.map rich.neutral ω u n g z X (C.neutral k)
  let j := ω.comp (χ.comp (ψ.comp φ))
  have const' {ι : Type} [Finite ι] {X : L.Sub ι} (n : Neutral X) : c'.C (j X) := up (const (by simpa))
  replace isRich_field₂ := (isRich_field₂.map χ (Q := c.C.toClass) fun _ => const).map ω (Q := c'.C.toClass) fun _ => up
  obtain ⟨S, count, o⟩ := exists_on_of_continuous c'.continuous
  obtain ⟨T, count', o'⟩ := exists_on_of_continuous Θ.uniformContinuous.continuous
  obtain ⟨π, d⟩ := Site.exists_disjoint c'.σ.countable ((count.union count').union n)
  obtain ⟨d, d'⟩ := Set.disjoint_union_right.1 d.symm
  refine ⟨L₄, _, large, ⟨j, k₄.comp (k₃.comp (k₂.comp k₁.keeps)), large.swaps, { c' with σ := c'.σ.copy π, off := fun z => On.compl (On.inl (o z)) d },
    const', fun m => ?_, ⟨A, a, congrFun e⟩, fun t => j.on_iff.2 (On.compl (On.inr (o' t)) d), ⟨b', lip, isRich_field₂⟩, fun D G l cD cG => ?_⟩, copies.saturated large.swaps, ?_, d'⟩
  · exact (fieldOf_le (F := .preimage j.toFieldEmbedding ⟨c'.Alg, c'.closed_alg, fun _ _ => c'.alg_perm.2⟩)).2
      ⟨fun _ _ _ n => c'.alg_of_const (const' n), fun z => by have := c'.alg_code z; rwa [e] at this⟩ (gen.ge m)
  · obtain ⟨p, u, g⟩ := isRich_field₂.exists_generic (fun _ _ _ m => c'.C.neutral (l m)) cD cG
    exact ⟨_, g, MeasureTheory.frequently_ae_iff.1 (frequently_pure p (j.continuous.comp Θ.code.uniformContinuous.continuous) u)⟩
  · exact image ▸ swaps.image _

end RankTwoForms

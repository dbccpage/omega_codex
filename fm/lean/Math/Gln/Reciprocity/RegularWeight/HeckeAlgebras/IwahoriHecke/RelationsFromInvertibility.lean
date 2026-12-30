import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.RelationsAndIntertwiners
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.DoubleCosets.KernelConvolution
section

noncomputable section
namespace EichlerShimuraIwahori
namespace IwahoriHeckeRelationsOfInverse
open IwahoriHeckeStatements

theorem goodCast {G : Type} [Group G] {H : Subgroup G} {A : Type} [CommRing A] {V : G → ℤ} (hV : GoodK H V) :
    GoodK H (fun g => (V g : A)) := by
  obtain ⟨h1, S, hS⟩ := hV
  refine ⟨fun a ha b hb x => by simp only [h1 a ha b hb x], S, fun x hx => hS x ?_⟩
  intro h; apply hx; simp [h]

theorem ihRelF_of (hinv : IwahoriHeckeIntegralQuasiInverse) : IwahoriHeckeKernelRelations := by
  intro K _ L m A _
  dsimp only
  refine ⟨fun f g hf hg => good_convolution_iwahori L m f g hf hg, fun j k => DominantHeckeProduct.heckeU_conv_heckeU j k, ?_,
    fun i hi => ⟨HeckeQuadraticRelation.iwahoriHecke_quadratic_relation hi, fun j hj => ReflectionDominantCommutation.reflection_conv_heckeU_comm hi j hj, IwahoriBernsteinRelation.relD hi⟩⟩
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0
    obtain ⟨V, hV, hVA⟩ := hinv K L 0 0 le_rfl
    have e : uniformizerCocharacter L 0 1 = uniformizerCocharacter L 0 0 := Subsingleton.elim _ _
    refine ⟨fun g => (V g : A), goodCast hV, ?_⟩
    rw [e]; simpa using hVA A
  · obtain ⟨V, hV, hVA⟩ := hinv K L m 1 h0
    refine ⟨fun g => (V g : A), goodCast hV, ?_⟩
    simpa using hVA A

end IwahoriHeckeRelationsOfInverse
end EichlerShimuraIwahori
end
end
section

namespace EichlerShimuraIwahori

theorem ihRelF : IwahoriHeckeStatements.IwahoriHeckeKernelRelations := IwahoriHeckeRelationsOfInverse.ihRelF_of ihInv

theorem ihTau : IwahoriHeckeStatements.IwahoriHeckeIntertwinerRelations := IwahoriHeckeIntertwiners.ihTau_of ihRelF

theorem ihSph : IwahoriHeckeStatements.IwahoriHeckeSphericalGeneration := ihSph_of ihRelF

end EichlerShimuraIwahori

end

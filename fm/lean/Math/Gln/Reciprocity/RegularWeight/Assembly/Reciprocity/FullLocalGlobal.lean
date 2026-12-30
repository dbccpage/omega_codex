import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.OddnessAndSigns
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.ParameterCentre
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Semisimple.GeometricPieces
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.CompatibilityAwayFromP
namespace RegularReciprocity
theorem LocalGlobal₂.fullOfK : LocalGlobal₂.FullOfK := FullCompatibilityAwayFromP.fullOfK_of_cliffordDecomposition PrimitiveSumExponent.sumExp PureSummandDecomposition.cliffordDecompositionOverCM_of_genericity
namespace ReciprocityAssembly₂
open St
theorem full_local_global_and_level_of_generic {k : Kind} (l3 : GaloisRepExistsAlmostEverywhere) (l4 : FontaineMazurIrreducible k) (s : LocalGlobal₂.LocalGlobalSemisimple₂) (g : LocalGlobal₂.GnC k) : LocalGlobalFullOfKind k ∧ FontaineMazurExactUnramified k := by
  have h := LocalGlobal₂.fullOfK k l3 l4 s g
  refine ⟨fun p _ F _ ι f e a b c ρ x y z a' ε rc hL v σ i hl ho hp ⟨μ, hμ⟩ =>
    WeilDeligneComparison₂.isWeilDeligneAwayFromP_of_parameter_eq l3 p F ι f e a b c ρ x y z (fun Pi r ra att iso hr P hP hpP => ?_) a' ε rc hL v σ i hl ho hp, LocalGlobal₂.levOfK k h l4⟩
  exact h p f.n ι _ r P hP f.pos ⟨_, a⟩ ra att hpP
    ⟨μ, regGeom_iff.2 ⟨hodge.iso p f.n k F μ ρ _ inferInstance iso (regGeom_iff.1 hμ).1, (regGeom_iff.1 hμ).2⟩⟩
theorem full_local_global_of_generic {k : Kind} (l3 : GaloisRepExistsAlmostEverywhere) (l4 : FontaineMazurIrreducible k) (geo : GaloisRepresentationGeometric k) (s : LocalGlobal₂.LocalGlobalSemisimple₂) (g : LocalGlobal₂.GnC k) : LocalGlobalFull :=
  (localGlobalFull_of_galoisRepExists l3 (LocalGlobal₂.fullUp k l3 geo (LocalGlobal₂.fullOfK k l3 l4 s g))).1
end ReciprocityAssembly₂
end RegularReciprocity

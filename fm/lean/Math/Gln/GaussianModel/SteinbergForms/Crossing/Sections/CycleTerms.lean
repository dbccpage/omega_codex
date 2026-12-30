import Gln.GaussianModel.SteinbergForms.Crossing.Sections.ThinSplitting
import Gln.GaussianModel.SteinbergForms.Descent.Classes.Basic
noncomputable section
namespace SteinbergForms.Sections
open GaussianFoundations GaussianFoundations.Galois Maass
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor K] [Complete K] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {F : S.Ground}
  {j : PartialFieldEmb F.const K} {𝒰 : Ultrafilter ℕ} (R : F.Over j)

abbrev overPower (W : R.ground.Power 𝒰) : F.Over ((udiag 𝒰 K).compPartialFieldEmb j) where
  N := FieldUltrapower 𝒰 R.N
  Q := ℕ → R.Q
  X := W.variety
  ground := W.ground
  emb := .uprod 𝒰 fun _ => R.emb
  hom := W.hom.comp R.hom R.like.bound_eq.le (mul_one _).symm
  like := W.like.trans R.like
  const_eq := by
    refine (congrArg (SubField.upow · 𝒰) R.const_eq).trans (le_antisymm ?_ ?_)
    · rintro _ _ _ ⟨X, -, m, rfl⟩
      choose A _ e using m
      exact ⟨ulim 𝒰 A, trivial, (SitedFieldEmbedding.uprod_ultralimit ..).trans (congrArg _ (funext e))⟩
    rintro _ _ _ ⟨X, -, rfl⟩
    obtain ⟨A, -, -, rfl⟩ := (SubField.uprod_top (𝒰 := 𝒰) (K := fun _ => K)).ge (X := X) trivial
    exact ⟨_, inferInstance, fun i => R.emb.range_self (A i), (SitedFieldEmbedding.uprod_ultralimit ..).symm⟩
  comm c := by
    change W.ext.emb (R.hom.emb _) = _
    rw [W.emb_eq, R.comm c]; exact (SitedFieldEmbedding.uprod_ultralimit (fun _ => R.emb) _).symm

theorem Late.of_cyc [S.Smooth] {y : Cyc (FieldUltrapower 𝒰 K) F} {w} {term : ℕ → K.Sub Unit} (b : y.IsBundle ((udiag 𝒰 K).compPartialFieldEmb j) w) (e : ulim 𝒰 term = y.rel) :
    Late R.ground (Cyc.size G Unit w) 𝒰 (R.hom.frame y.frame) y.cell (R.emb <| term ·) := by
  obtain ⟨W⟩ : Nonempty (R.ground.Power 𝒰) := inferInstance
  refine .of_isBundle W (R.hom.mem y.mem) (fun _ => R.const_eq ▸ R.emb.range_self _) ?_
  rw [← SitedFieldEmbedding.uprod_ultralimit (fun _ => R.emb), e]
  exact b.sheaf (overPower R W)

end SteinbergForms.Sections

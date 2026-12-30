import Gln.Reciprocity.FontaineMazur.Model.Places
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Basic
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Height
import Gln.GaussianModel.AbcAndZeta.Lift.Height.Lipschitz
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Depth
import Gln.Reciprocity.FontaineMazur.Ground.Defs

noncomputable section

open NumberField ModP FiltrationCone CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory

variable {Λ : DepthSpace} {P : PrimeDepths Λ} {F : Type} [Field F] [NumberField F]

structure Receives (E : Bundle Λ) (V : FieldDepths P F) (X : FiltrationCone F) where
  point : X → RealFiltration E.Sub
  mean_eq : ∀ (x : X) [IsCentered x], (point x).mean = 0
  inner_eq : ∀ (x y : X) [IsCentered x] [IsCentered y], ⟪point x, point y⟫ = ⟪x, y⟫
  dist_truncate : ∀ (x : X) [IsCentered x] (R : ℝ≥0),
    dist (point x) ((point x).truncate R) ≤ dist x (x.truncate R)
  pairing_eq : ∀ 𝔭 (y x : X) [IsCentered y] [IsCentered x],
    pairing (V 𝔭) (point y) (point x) = 𝔭.normalizedLogNorm * (limitLatticePairing 𝔭).pair y x
  exists_near : ∀ (x : X) [IsCentered x] {L : ℝ≥0} {c : ℝ}, lipschitzHeight L 0 x < c →
    ∃ y h, HtLE y h ∧ h + L * dist y (point x) < c

namespace Receives

variable {E : Bundle Λ} {V : FieldDepths P F} {X : FiltrationCone F} (R : Receives E V X) (x y : X)
  [IsCentered x] [IsCentered y]

theorem isConeEmbedding : IsConeEmbedding fun x : EntropyCone.centered X => R.point x.1 :=
  ⟨fun x y => R.inner_eq x.1 y.1⟩

theorem norm_eq : ‖R.point x‖ = ‖x‖ := R.isConeEmbedding.norm_map ⟨x, IsCentered.mem⟩

theorem dist_eq : dist (R.point x) (R.point y) = dist x y :=
  R.isConeEmbedding.isometry.dist_eq ⟨x, IsCentered.mem⟩ ⟨y, IsCentered.mem⟩

theorem map_zero : R.point 0 = 0 := R.isConeEmbedding.map_zero

theorem map_coneAdd : R.point (x ∔ y) = R.point x ∔ R.point y :=
  R.isConeEmbedding.map_coneAdd ⟨x, IsCentered.mem⟩ ⟨y, IsCentered.mem⟩

theorem map_smul (t : ℝ≥0) : R.point (t • x) = t • R.point x :=
  R.isConeEmbedding.map_smul t ⟨x, IsCentered.mem⟩

theorem pairing_smul (𝔭) (s : ℝ≥0) : pairing ((s : ℝ) • V 𝔭) (R.point y) (R.point x) =
    𝔭.normalizedLogNorm * (limitLatticePairing 𝔭).pair y (s • x) := by
  rw [← pairing_smul_right (V.nonneg 𝔭), ← R.map_smul, R.pairing_eq]

theorem pairing_prime {p : ℕ} (hp : p.Prime) : pairing (P p) (R.point y) (R.point x) =
    ∑ 𝔭 ∈ primeSupport (p : 𝓞 F),
      𝔭.normalizedLogNorm * (limitLatticePairing 𝔭).pair y (𝔭.nnord (p : 𝓞 F) • x) := by
  have eq : P p = ∑ 𝔭 ∈ primeSupport (p : 𝓞 F), (𝔭.nnord (p : 𝓞 F) : ℝ) • V 𝔭 := (V.sum_eq hp).symm
  rw [eq, pairing_sum_depth (fun 𝔭 _ => smul_nonneg (NNReal.coe_nonneg _) (V.nonneg 𝔭))
    fun _ _ _ _ ne => Depth.smul_inf_smul_eq_zero (V.disjoint ne) (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)]
  simp only [R.pairing_smul]

theorem htLE {c : ℝ} (h : ∀ L, lipschitzHeight L 0 x ≤ c) : HtLE (R.point x) c := by
  refine .of_approx fun ε pos => ?_
  obtain ⟨L, large⟩ := Archimedean.arch (c + ε) pos
  obtain ⟨y, k, le, lt⟩ := R.exists_near x ((h L).trans_lt (lt_add_of_pos_right c pos))
  rw [nsmul_eq_mul] at large
  rw [NNReal.coe_natCast] at lt
  exact ⟨y, (lt_of_mul_lt_mul_left (by linarith [le.nonneg]) L.cast_nonneg).le,
    le.mono ((le_add_of_nonneg_right (by positivity)).trans lt.le)⟩

end Receives

def Ground.ReceivesAll (G : Ground Λ) (V : Places Λ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* AlgebraicClosure ℚ),
    ∃ X : FiltrationCone F, Nonempty (Receives G.toBundle (V.field σ) X)

end FontaineMazurTheory

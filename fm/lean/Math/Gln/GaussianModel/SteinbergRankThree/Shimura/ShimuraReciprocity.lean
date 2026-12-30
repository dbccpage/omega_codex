import Gln.GaussianModel.SteinbergRankThree.Shimura.ReciprocityLaw
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.CoordinateFunctions.Main
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.GenericValue

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Coordinates Filter

variable [Datum] {Z : GaussianFoundations.Flow} {W : Weil Z} {M K Ω : Lin} [Tensor M] [Complete M] [Tensor K] [Complete K] {ρ : Action Z M} {j : SitedFieldEmbedding M K}

section
variable {σ : Scale} [IsRich K] [AdicAction σ K]

@[simps] def Coordinates.Reader.scaled (q : Reader K) : Scaled K Unit where
  toFun s g z := (q.scale s s).coord g z
  invariant _ _ _ _ := Reader.coord_units ..
  continuous := by
    simpa only [Reader.coord_mul, Reader.translate_scale] using q.equicontinuous_scale (X := ℝ × Addrˣ) continuous_snd continuous_fst continuous_fst

theorem Weil.HasLines.isRational [IsRich M] (h : W.HasLines ρ j) {q : Reader M} (fixed : ∀ z, q.map (ρ z) = q) : (q.map j).scaled.IsRational W ρ j := by
  intro x s g
  obtain ⟨_, Q, m, C, 𝒰, eig, line, full, ample, carries⟩ := h x
  refine (x.exists_coordinateFunction_reciprocity eig line full ample (q.scale s s) g).imp fun X k z t a => ?_
  refine (k _ _ _ (carries z t a) ((Units.map x.away.toMonoidHom t)⁻¹ * g) 1 (by simp) a.exp_mul).trans ?_
  rw [Reader.translate_one, show (q.scale s s).map (j.comp (ρ z)) = (q.map (j.comp (ρ z))).scale s s from rfl, ← Reader.map_map, fixed,
    Reader.scale_scale, add_comm]; rfl

end

theorem Scaled.exists_action_of_values [Tensor Ω] [Complete Ω] [IsRich Ω] {H : HaarGroup} {P P' : Type} [MulAction H P] [MulAction H P']
    {S : Surface K H P} {S' : Surface Ω H P'} {e : S.Ext S'} {v : S'.Var} (u : e.Under v) {κ : Type} [Finite κ] {J : Type*} {f : J → Scaled K κ}
    (h : ∀ b, (f b).IsRational W ρ j) {pt : CMPoint → P} (gen : Weil.IsGeneric (S.generic.comap pt)) {Φ : J × ℝ × Addrˣ → P → K.Sub κ} {B : J × ℝ × Addrˣ → Ω.Sub κ}
    (special : ∀ a y, Φ a (pt y) = (f a.1).cm y a.2) (value : ∀ a, e.HasValue v (Φ a) (B a)) :
    ∃ τ : PAction W.pairs ((e.emb.comp j).range.adjoin B), (∀ {ι : Type} [Finite ι] (φ) (X : M.Sub ι), τ φ (e.emb (j X)) = e.emb (j (ρ φ.1.1 X))) ∧
      ∀ φ a, τ φ (B a) = B (a.1, move φ.1 a.2) :=
  exists_action h (e.emb.comp j) gen fun p a C => by
    simpa only [Function.comp_def, special, SitedFieldEmbedding.comp_apply] using
      ((Surface.Ext.HasValue.pi fun m => (value (a m)).copy (p m)).inf (u.hasValue (j C))).tendsto_rk.comp (tendsto_comap (f := pt))

end SteinbergRankThree

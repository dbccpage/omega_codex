import Gln.GaussianModel.RankTwo.SignComparison.Cuts.Scaling.SubfieldScaling
import Gln.GaussianModel.RankTwo.SignComparison.Defs

noncomputable section
namespace RankTwoForms.Same
open GaussianFoundations GaussianFoundations.Galois Maass Planes Descent Points Surf Cuts
open scoped RealInnerProductSpace

variable {Ω : Lin} [Tensor Ω] [GaussianFoundations.Complete Ω] {S : GenericSurface Ω} {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L}
  {Y : Coordinate W} {R : S.Realises Y} {F : Far W} {f : SitedFieldEmbedding S.const.lin F.K} {φ : Lattices.Lat → ℝ} {good : F.IsGood R f} {E : Coeff S}
  {e : E.Hom (huge good 0).coeff}

theorem Halves.hasLines_of {η v} (h : Halves φ e η) (hv : ∀ X, ⟪X, v⟫ = ⟪e.prim X, η⟫)
    (near : ∀ (d : Dilation (half good).coeff (huge good 0).coeff (1 / 2)) g η', d.emb = .id _ → d.Acts g → NearAt φ _ η' → g η' = η)
    {a : Fin 2 → ℝ} {w : ℝ} (n : Nef ((a, w • v) : E.surf.SystemClass₂)) : HasLines E.surf (a, w • v) := by
  obtain ⟨σ, e', η', eq, n', same⟩ := h
  have one : (huge good 0).coeff.f = f := SitedFieldEmbedding.ext fun _ _ X => congrArg (f ·) (S.const.incl.eq_iff.1 (by
    rw [Symmetry.incl_const, Symmetry.act_emb, show Member.ofLegs 1 (.exp 0) = 1 from Member.ofLegs_self 1]; simp))
  obtain ⟨d', id⟩ := exists_dilation (A := (half good).coeff) (B := (huge good 0).coeff) (.id _) one_half_pos (by rw [one]; rfl)
  obtain ⟨d, rfl⟩ := exists_dilation (A := E) (B := E) σ one_half_pos <| SitedFieldEmbedding.ext fun _ _ X => e.emb.eq_iff.1 <|
    (congr($eq (E.f X)).symm.trans congr($(e'.comm) X)).trans congr($(e.comm.trans one) ((Symmetry.act S (.of (1 / 2) (1 / 2))).const X)).symm
  have comm : d'.emb.comp e'.emb = e.emb.comp d.emb := by rw [id, ← eq]; rfl
  have s' := d'.scales id
  have s := s'.down e' e comm
  obtain ⟨g, acts⟩ := s.exists_acts
  obtain ⟨g', acts'⟩ := s'.exists_acts
  have k : ⟪g v, v⟫ = ⟪v, v⟫ := by rw [hv, hv, ← same v, ← acts.prim_comm e' e comm acts', ← near d' g' η' id acts' n', g'.inner_map_map]
  have fix : g v = v := by
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), real_inner_sub_sub_self, g.inner_map_map, k]; ring
  exact hasLines_of_half acts (fun _ x i _ l => s.tilt x.isOver i l) n (by simp [fix])

end RankTwoForms.Same

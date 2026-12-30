import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FinerBases.WithLine
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FinerCovers.InvariantShapes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Boxes.TotalSpaceComparison
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.ModelScalars

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Total
open GaussianFoundations GaussianFoundations.Galois Grand Filter FormsAsCovers.Period FormsAsCovers.Powers FormsAsCovers.Cover.Model Square Total.Core NumberField FormsAsCovers.Summit.Prime FormsAsCovers.Summit.Prime.Yoneda MeasureTheory
open GaussianFoundations.Laurent (Op OpHom UltraPower)
open FormsAsCovers.Cover.ClassField (sqMap)
open FormsAsCovers.Period.Over (extra)
open FormsAsCovers.Near.Diagonal (scale)
open scoped Grand.Volume GaussianFoundations.Laurent

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [FormsAsCovers.Graph.IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (FormsAsCovers.Graph.base n)} {S₀ S : Surface L n} {T₀ : Total 𝓖 𝓗 S₀} (T : Total 𝓖 𝓗 S) (full : T.IsFull)

theorem eventually_flowed {F : CoverField L} (le : F.field ≤ S.F.field) {𝓣 : F.Two} {V} (B : FormsAsCovers.Near.Diagonal.Base 𝓣 V) {r : Fin 2 → ℚ} (pos : ∀ j, 0 < r j) :
    ∀ᶠ A in (T.toBase full).counted.aligned, IsBase ((T.marking full le 𝓣).flow r) B A :=
  ((T.eventually_marked full le 𝓣 B).and (Counted.aligned_le (eventually_suits _ B (scales_flow (W := (T.toBase full).counted) (full.holds.restrict le 𝓣) pos)))).mono
    fun _ h => h.1.scaled (scales_flow _ pos) h.2

include full in
set_option maxHeartbeats 800000 in
theorem scale_le {Z : GaussianFoundations.Flow} {W : Integers.Cover (thetaCode L) Z} {Λ : LanglandsGroupTheory.Labels W (Fld n)} {C D : LieCover Λ} (p : Weight Λ) {Ψ Ψ'} (level : p.ψ = Ψ ∘ C.q)
    (level' : p.ψ = Ψ' ∘ D.q) (hom : T₀.Hom T) {F₁ F₂ : CoverField L} [Closed.IsCover F₁] [Closed.IsCover F₂] (finer : F₁.field ≤ F₂.field) {le₀ : F₁.field ≤ S₀.F.field}
    (le : F₂.field ≤ S.F.field) {P P' : Type} {d d'} [FormsAsCovers.Graph.Meets d P] [Limit.Divisors P'] {X : Model P' d'} {Y : X.Over} {F : CoverField L} {U : Counted P}
    {H : Marked F U} {A : U.Atlas} {pull} {f : A.model.Lower X pull} (M : ClosureSquareData ((UltraPower.diag Variety.late).comp ((UltraPower.diag Variety.late).comp (baseConstsEmbedding Y.flat H f))))
    {𝓣 : F₁.Two} {𝓣' : F₂.Two} {V V'} {B : FormsAsCovers.Near.Diagonal.Base 𝓣 V} {B' : FormsAsCovers.Near.Diagonal.Base 𝓣' V'} {s s' c c' τ} (fixes : ∀ x, Fixes B' x) (c0 : 0 < c) (c1 : 0 < c')
    (ties : M.hosts.BandEquationsMatch p.zone B C.labels s c) (obj600 : M.hosts.BandEquationsMatch p.zone B' D.labels s' c')
    (near : ∀ ψ, Profile ψ → ∀ ε > 0, ∃ x χ a b, (ψ, x) ∈ s ∧ (∀ H ∈ S₀.F.sqSizes, H.matrixSizes.Agree Variety.late (InvertibleMatrixClass.emb (sqMap le₀) <| x ·) (S₀.unit χ)) ∧
      Summit.Cover.IsTight (fun p => (T₀.place p).1.det) τ ψ ε (fun p => extra (T₀.place p).2 χ) a b) : c ≤ c' := by
  obtain ⟨ψ, prof, -, same, mass⟩ := p.exists_profile M.hosts level (φ := 1) (by simp [Banded.IsShape]) (inv_pos.2 c0).le
  obtain ⟨ψ', prof', top, same', mass'⟩ := p.exists_profile M.hosts level' (φ := 1) (by simp [Banded.IsShape]) (inv_pos.2 c1).le
  replace mass : ∫ y, ψ y = c⁻¹ := by simpa using mass 1 continuous_const
  replace mass' : ∫ y, ψ' y = c'⁻¹ := by simpa using mass' 1 continuous_const
  obtain ⟨N, box, bal, -⟩ := obj600.box 0 1 prof' (mass' ▸ inv_pos.2 c1) (by simpa using (le_inv_smul_iff_of_pos c1).1 top) fun u => by simp [same', c1.ne']
  refine (inv_le_inv₀ c1 c0).1 (le_of_forall_pos_le_add fun ε e => ?_)
  obtain ⟨x, χ, a, b, mem, agree, a0, b0, eff, small, -⟩ := near ψ prof ε e
  have deep := ties.deep 0 prof (mass ▸ inv_pos.2 c0) (fun u => (em (p.zone.ψ u = 0)).elim (fun e => by
    simpa [e] using mul_nonneg c0.le (show 0 ≤ Prime.lifted C.labels ψ u from mul_nonneg (Nat.cast_nonneg _) (Function.extend_nonneg (f := Fast.incl C.labels) (g := ψ) (e := 0) prof.1 le_rfl _)))
    fun ne => by simp [show Prime.lifted C.labels ψ u = _ from same ⟨u, subset_tsupport _ ne⟩, c0.ne']) mem le_rfl
  have kills : M.hosts.Kills N.ρ (InvertibleMatrixClass.emb (sqMap finer) <| x ·) := fun γ pos => (deep γ pos).mono fun i ⟨a, e, q, g, h, eq, one, l⟩ =>
    ⟨Auto.hom (sqMap finer).toHom a, (InvertibleMatrixClass.emb_matrixClass ..).symm.trans (congrArg _ e), q, g, h, .trans (congrArg (· * _) (turned_sqMap M.σ finer a)) eq, one,
      ((box.below (by simp [Pi.one_def]) h).1.trans_eq (by simp [Pi.one_def])).trans l⟩
  replace eff (v : T.P) : 0 ≤ extra (T.place v).2 (χ.mapDomain hom.surface.index) + (a * (T.place v).1.det.z + b * (T.place v).1.det.mirror.z) := by
    rw [← hom.surface.extra_comp]
    by_cases zero : Over.val (hom.surface.place (T.place v)) = 0
    · exact add_nonneg (ge_of_eq (by simpa [Over.val] using! congr($zero (0, χ)))) (add_nonneg (mul_nonneg a0 (Chain.z_nonneg _)) (mul_nonneg b0 (Chain.z_nonneg _)))
    obtain ⟨q, e, -⟩ := hom.exists_place v zero
    simpa only [e] using! eff q
  obtain ⟨θ0, low, unit⟩ := T.divisor_spec full le 𝓣' a0 b0 eff
  obtain ⟨A', base, absorbs⟩ := ((T.eventually_flowed full le B' (r := 1) fun _ => one_pos).and (T.eventually_absorbs full le 𝓣' (x := (InvertibleMatrixClass.emb (sqMap finer) <| x ·)) fun H m => by
    simpa only [← InvertibleMatrixClass.emb_comp, sqMap_comp] using (agree_sqMap hom.surface.le agree m).trans (hom.surface.agrees χ H m))).exists
  obtain ⟨K⟩ := nonempty_finerBase M (fun _ => one_pos) base
  obtain ⟨y, -, sec⟩ := K.exists_scalar unit
  have pos := FormsAsCovers.Near.Diagonal.scale_pos (L := L)
  have := (K.isBoxed fixes bal (by rw [mass']; positivity) kills absorbs y⁻¹.isUnit sec θ0 low).le_degree
  simp only [Pi.one_apply, Rat.cast_one, div_one, mass'] at this
  linarith [le_of_mul_le_mul_left this pos, le_of_abs_le small]

end FormsAsCovers.Summit.Total

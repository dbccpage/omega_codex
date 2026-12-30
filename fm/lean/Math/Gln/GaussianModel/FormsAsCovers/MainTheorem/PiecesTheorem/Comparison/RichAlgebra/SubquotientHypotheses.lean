import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.RichAlgebra.Existence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.RoundTests.TwoPowerCells

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Filter Powers FormsAsCovers.Near.Diagonal Prime.Yoneda FibreRefinement
open Grand.Limit (Divisors IsConvex units)
open Far.Wild.Base (chained)
open scoped Grand.Volume

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n))] [FormsAsCovers.Graph.IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {S₀ : Total.Surface L n} {T : Total 𝓖 𝓗 S₀} {a : T.IsFull} {F : CoverField L} {le : F.field ≤ S₀.F.field}

variable [Closed.IsCover F] {𝓣 : F.Two} {A : (T.toBase a).counted.Atlas} {𝒩 : Submodule ℝ (ℕ →₀ ℝ)} {𝓤 : Set ((chained T a).Place → ℝ)} {r : Fin 2 → ℚ} {Z : GaussianFoundations.Flow}
  {W : Integers.Cover (thetaCode L) Z} {Λ₀ : LanglandsGroupTheory.Labels W (Grand.Fld n)} {D : ℕ → LieCover Λ₀} {F' : CoverField L} [Closed.IsCover F']
  {S : Total.Surface L n} {T' : Total 𝓖 𝓗 S} {g : T.Hom T'} {b : T'.IsFull} {le' : F'.field ≤ S.F.field} {𝓣' : F'.Two} {G G'}
  {B : FormsAsCovers.Near.Diagonal.Base 𝓣 G} {B' : FormsAsCovers.Near.Diagonal.Base 𝓣' G'} {A' : (g.link a b).base.counted.Atlas} {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {π}
  {f : A.model.Lower X π} {K : (convex P).Convex} {i : Laurent.Op (Far.Const L) →ₒ Y.C} {M : ClosureSquareData i} {N : FinerBase (W' := (g.link a b).base.counted) (b.holds.restrict le' 𝓣') B' A' r Y M}
  {U : ConstantCompositum (toFn ((marked (W := (T.toBase a).counted) (a.holds.restrict le 𝓣)).flow r) f Y)} {E : M.CompositumEmbedding U.change} (𝒥 : Joint B N E) {Λ : (Prime.Yoneda.thin U.change B).Layout}
  {h : IsBase ((marked (W := (T.toBase a).counted) (a.holds.restrict le 𝓣)).flow r) B A} {dom : ∀ v, π (Prime.Yoneda.poles ((marked (W := (T.toBase a).counted) (a.holds.restrict le 𝓣)).flow r) v) ∈ Deg K}
  (R : (𝒥.finerBaseComparison₂ Λ).Trivial N.flat) {f' : A.model.Hom A'.model (g.link a b).pull} (same : f'.change = (g.link a b).hom.change)

omit [Closed.IsCover F] in
theorem zerosOf_poles (pos : ∀ j, 0 < r j) {c} (above : IsAbove (chainOf (chained T a)) c (f.isPull.linear ∘ₗ lowering a)) {y y' : Deg K} (poles : y.1 = fast c ∧ y'.1 = slow c) :
    letI H := (marked (W := (T.toBase a).counted) (a.holds.restrict le 𝓣)).flow r
    ((lengths L n r).1⁻¹ • y).1 = π (zerosOf H (1, 0)) ∧ ((lengths L n r).2⁻¹ • y').1 = π (zerosOf H (0, 1)) := by
  have e (j) : (legAxes L n r j).1 • y.1 + (legAxes L n r j).2 • y'.1 = π (zerosOf ((marked (W := (T.toBase a).counted) a.holds).flow r) (![(1, 0), (0, 1)] j)) := by
    rw [zerosOf_eq (scales_flow (W := (T.toBase a).counted) a.holds pos), ← lengths_inv (L := L), poles.1, poles.2, ← above.poles.1, ← above.poles.2, ← map_smul, ← map_smul, ← map_add]; rfl
  exact ⟨.trans (by simp [legAxes]) (e 0), .trans (by simp [legAxes]) (e 1)⟩

include same in
set_option maxHeartbeats 800000 in
open FibreRefinement in
theorem IsMatched.nonempty_subquotient_hypotheses [NeZero d] (k : IsMatched le 𝓣 A 𝒩 𝓤) (fixes : ∀ s, Fixes B s) (rich : HasUnits X) (K0 : 0 ≤ K.1) {c} [HasPlainBands c]
    (above : IsAbove (chainOf (chained T a)) c (f.isPull.linear ∘ₗ lowering a)) {𝔻 : Summit.Generic.Scale ℕ (Y.all.rich K)} {roof bad e σ}
    (ray : FibreRefinement.IsSuited 𝔻 c roof bad e (lengths L n r).1 (FormsAsCovers.Near.Diagonal.scale L / r 1)) (isRoof : IsRoof roof σ) {J : Site ↪ Site}
    (off : Disjoint (.range J) (h.baseComparison₂ U Λ dom).reserved) {𝓔 : Y.Sheaf K} {flat : Model.Over.Flat fun _ => 𝓔.M} [Variety.Serves N.toOver.C U.F]
    {Q : Subquotient flat J (nearSec (FibreRefinement.left Y J) (jetRing (Y := N.toOver) (Y₀ := Y) U.ι N.second R) ((Deg K).subtype ∘ₗ (h.baseComparison₂ U Λ dom).deg))} {o o' ρ}
    (t : Q.IsTrue o o' (h.baseComparison₂ U Λ dom) (jetRing (Y := N.toOver) (Y₀ := Y) U.ι N.second R) ρ)
    {τ : ∀ j, _ → (FormsAsCovers.Close.flow (D j).labels → ℝ) →ₗ[ℝ] ℝ} {𝒮 : ∀ j, Submodule ℝ (FormsAsCovers.Close.flow (D j).labels → ℝ)}
    (covers : ∀ j, ∃ 𝓥 ⊆ 𝓤, HasCovers (n := n) (P₀ := Only (unitsWithPowersOfTwo a 𝒩)) 𝔻 c (chainOf (g.link a b).base) (chainOf (chained T a)) 𝓥 (f.isPull.linear ∘ₗ lowering a)
      ((g.link a b).pull ∘ₗ lowering a) (τ j) roof σ bad (𝒮 j)) : Nonempty (RoundingInputs (chainOf (g.link a b).base) h dom 𝒥 R Q ray σ τ 𝒮) := by
  obtain ⟨jets, O, 𝔸, α, φ, 𝕂, _, _, _, 𝕍, near, nef, ⟨moves⟩, mod, acts, last⟩ := k.exists_richAlgebra_module 𝒥 R same fixes rich K0 above ray.poles off t
  obtain ⟨feeds, both⟩ := last _ (Transport.IsAmple.smul (A := 𝔸) (h := e) (ray.ample.imp fun _ => .imp_right (nef.ge ·)) (relationDegreeBound_pos d))
  choose 𝓥 sub covers using covers
  choose ι 𝓑 𝒯 C j full order dense corner good wide ψ mem window band under using fun j => covers j 𝕂 𝔸 nef ⟨both.1, both.2, fun x m => both.3 x (sub j m)⟩
  have levels (i) := ray.levels feeds nef moves (fun _ => And.right) (good i) (wide i) (mem i) (band i) (isRoof.integral_le (window i).1 (under i · |>.2))
  exact ⟨{
    jets, O, 𝔸, α, φ, 𝕂, 𝕍, same := near, nef, mod, acts, feeds, full, order, dense, high := (under · · |>.1)
    cover := fun i => ⟨C i, j i, ψ i, corner i, window i, (levels i).1, (levels i).2⟩ }⟩

end FormsAsCovers.Summit.Fibres.Finer

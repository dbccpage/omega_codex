import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FinerBases.SameConstants
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.ModelScalars

set_option synthInstance.maxSize 1024
noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Powers FormsAsCovers.Near FormsAsCovers.Near.Diagonal Model Model.Over Closed
open Grand.Limit (Divisors)
open OpHom (ofFEmb)
open scoped Grand.Volume

variable {L : Lin} [World L] [Arith L] {F F' : CoverField L} [IsCover F] [IsCover F'] {P P' P₁ : Type} {d d' : ℕ} [FormsAsCovers.Graph.Meets d P] [FormsAsCovers.Graph.Meets 1 P₁] [Divisors P']
  {X : Model P' d'} {W : Counted P} {W' : Counted P₁} {𝓣' : F'.Two} {S' : Set (Op F'.lin)} (H' : W'.Holds 𝓣') (B' : Diagonal.Base 𝓣' S') (A' : W'.Atlas) (r : Fin 2 → ℚ)
  (Y : X.Over) {i : Op (Far.Const L) →ₒ Y.C} (M : ClosureSquareData i)

omit [IsCover F] in
theorem IsBase.exists_big {𝓣 : F.Two} {S} {H : Marked F W} {B : Diagonal.Base 𝓣 S} {A} (h : IsBase H B A) : ∃ K : (convex P).Convex, A.model.IsBig K ∧ ∀ v, poles H v ∈ Deg K := by
  refine ⟨⟨_, h.isConvex zero_le_one⟩, ⟨h.isConvex zero_le_one, le_trans (fun _ => by simp [poles]) (poles_mono H zero_le_one), h.big⟩, fun v => ⟨|v.1| + |v.2|,
    Set.mem_of_eq_of_mem ?_ (h.isConvex (v := (|v.1| + |v.2| + v.1, |v.1| + |v.2| + v.2)) ?_), Set.mem_of_eq_of_mem ?_ (h.isConvex (v := (|v.1| + |v.2| - v.1, |v.1| + |v.2| - v.2)) ?_)⟩⟩
  all_goals first | (ext; simp [poles]; ring) | (constructor <;> dsimp <;> clear * - <;> grind)

structure FinerBase where
  pos (j) : 0 < r j
  base : IsBase ((marked H').flow r) B' A'
  side : Beside Y.K A'.model
  U : ConstantCompositum (toFn ((marked H').flow r) (Hom.refl A'.model).lower side.toOver)
  guest : M.CompositumEmbedding U.change
  times : guest.s = .log (r 0) ∧ guest.t = .log (r 1)
  K : (convex P₁).Convex
  big : A'.model.IsBig K
  low (v) : poles ((marked H').flow r) v ∈ Deg K
  line : ((Hom.refl A'.model).lower.under side.toOver).Sheaf K
  rank : ℝ
  tidy : line.IsTidy (CategoryTheory.CategoryStruct.id line.M)
  fair : HasSectionRanks line rank
  size {v} : 0 ≤ v → rank * A'.model.vol (poles ((marked H').flow r) v) = area v
  flat : Flat fun _ => line.M
  second : Second line.M
  isFlat : ∃ Z : A'.model.Over, Z.flat = side.toOver

variable {H' B' A' r Y M}

omit [IsCover F] in
set_option maxHeartbeats 800000 in
theorem nonempty_finerBase {H : Marked F W} {A : W.Atlas} {pull} {f : A.model.Lower X pull} (M : ClosureSquareData ((UltraPower.diag late).comp ((UltraPower.diag late).comp (baseConstsEmbedding Y.flat H f))))
    (pos : ∀ j, 0 < r j) (base : IsBase ((marked H').flow r) B' A') : Nonempty (FinerBase H' B' A' r Y.flat M) := by
  obtain ⟨⟨b, same⟩, K, big, low⟩ := And.intro (exists_beside ((marked H').flow r) A' (baseConstsEmbedding Y H f)) base.exists_big
  obtain ⟨b, ⟨Z, e⟩, same⟩ : ∃ c : Beside Y.flat.K A'.model, (∃ Z : A'.model.Over, Z.flat = c.toOver) ∧
      baseConstsEmbedding c.toOver ((marked H').flow r) (Hom.refl A'.model).lower = baseConstsEmbedding Y.flat H f :=
    ⟨{ F := b.toOver.flat.F, field := b.toOver.flat.field, consts := b.toOver.flat.consts, points := b.toOver.flat.points, change := b.toOver.flat.change }, ⟨b.toOver, rfl⟩,
      DFunLike.ext _ _ fun a => congrArg (UltraPower.diag late <| UltraPower.diag late <| UltraPower.diag late <| · a) same⟩
  obtain ⟨U⟩ : Nonempty (ConstantCompositum (toFn ((marked H').flow r) (Hom.refl A'.model).lower b.toOver)) := inferInstance
  obtain ⟨E, times⟩ := M.exists_guest U.change U.generates (fun a => U.ι.injective ((U.same _).trans ((toFn_const ..).trans (.trans (congrArg (emb b.toOver.C _ <|
    (UltraPower.diag late).comp (UltraPower.diag late) <| · a) same) (U.const _).symm)))) (.log (r 0)) (.log (r 1))
  obtain ⟨line, rank, tidy, fair, size, ⟨flat⟩, ⟨second⟩⟩ := base.exists_line e U rfl big low
  exact ⟨pos, base, b, U, E, times, K, big, low, line, rank, tidy, fair, size, flat, second, Z, e⟩

namespace FinerBase
variable (N : FinerBase H' B' A' r Y M)

abbrev toOver : A'.model.Over := (Hom.refl A'.model).lower.under N.side.toOver

abbrev lowSide : Beside Y.K A'.model := ⟨N.side.F, N.toOver.change⟩

abbrev degrees := N.base.lowDegrees N.low

open scoped FormsAsCovers.Summit.Fibres.Finer in
theorem exists_scalar {u} (m : u ∈ Limit.units P₁) : ∃ y : (Subring.center N.toOver.Ring)ˣ, y.1.1 ∈ N.toOver.all.sec (-u) ∧ y⁻¹.1.1 ∈ N.toOver.all.sec u :=
  (Fibres.Finer.HasUnits.isModel (Y := N.toOver) fun _ m ε p => let ⟨ψ, e⟩ := (W'.mem_units _).1 m; let ⟨n, χ, k, l⟩ := A'.dense ψ ε p; ⟨n, ⟨χ, k⟩, e ▸ l⟩).scalar m

theorem isGuest : IsLegSwappedEmbedding N.U.change M.k M.σ r (N.guest.ψ.comp Bunch.incl).toRingHom := N.guest.isGuest N.pos N.times.1 N.times.2

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] {z : Zone (Weil L) G}

variable {rows shared : Set Site} (count : (rows ∪ shared).Countable) (apart : Disjoint rows shared)

variable (z) in
theorem exists_exchange_line_psi_eq : ∃ (S : Exchange N.toOver.C N.U.F) (h : Host (M.tame z count apart) S.toTwin), h.ψ = N.guest.ψ :=
  have Λ : (thin N.U.change B').Layout := Classical.ofNonempty; ⟨Λ.exchange, N.guest.host z count apart Λ (M.group F' z) fun _ => id, rfl⟩

theorem isBezout (J) : IsBezout (B := M.ground z count apart) Y.C (placed (B := M.ground z count apart) N.guest.ψ J) := by
  obtain ⟨S, h, e⟩ := N.exists_exchange_line_psi_eq z count apart
  exact e ▸ h.isBezout (Y := N.toOver) J

theorem isBoxed {ρ : (M.hosts.banded z).ring →+* Op M.Ω} {μ x χ θ} {D : P₁ → ℝ} (fixes : ∀ s, Fixes B' s) (bal : M.hosts.Balances ρ B' μ) (μ0 : 0 < μ) (kills : M.hosts.Kills ρ x)
    (absorbs : Absorbs (marked H') A' χ x) {y : Subring.center N.toOver.Ring} (unit : IsUnit y) (sec : y.1 ∈ N.toOver.all.sec (poles (marked H') θ - D)) (θ0 : 0 ≤ θ)
    (le : ∀ p, 0 ≤ D p ∧ -W'.val p χ ≤ D p) : (N.base.baseComparison N.U Classical.ofNonempty N.low).IsBoxed N.flat (θ.1 / r 0, θ.2 / r 1) (μ / r 1) (N.isGuest.boxed ρ) y :=
  have pos (j) := (Rat.cast_pos (K := ℝ)).2 (N.pos j)
  N.base.isBoxed fixes bal μ0 kills (scales_flow H' N.pos) absorbs N.U (N.isBezout (z := z) (rows := ∅) (shared := ∅) (by simp) (by simp) (.refl _)).order N.isGuest N.low N.big N.tidy
    N.fair N.size N.flat unit (by rwa [(scales_flow H' N.pos).poles_eq, div_mul_cancel₀ _ (pos 0).ne', div_mul_cancel₀ _ (pos 1).ne'])
    ⟨div_nonneg θ0.1 (pos 0).le, div_nonneg θ0.2 (pos 1).le⟩ le _

end FinerBase
end FormsAsCovers.Summit.Prime.Yoneda

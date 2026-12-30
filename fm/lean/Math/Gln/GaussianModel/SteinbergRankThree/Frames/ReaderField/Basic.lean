import Gln.GaussianModel.SteinbergRankThree.Frames.ReaderField.Defs
import Gln.GaussianModel.SteinbergRankThree.Shimura.Main
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.Main
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Separation.Basic
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.CoordinateFunctions.Generation
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.SeparatingCoordinate.PeriodicDensity

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Coordinates Filter

namespace SmallField
variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z} (𝔽 : SmallField N)

def marks : SubField 𝔽.field.lin := (𝔽.field ⊓ Integers.constants L).preimage 𝔽.field.incl

theorem marks_rich : 𝔽.marks.Rich := .of_image 𝔽.field.incl <| by
  rw [marks, SubField.image_preimage (inf_le_of_left_le fun _ _ _ x => (SitedFieldEmbedding.range_apply _).2 ⟨_, SubField.incl_toLin x⟩)]
  exact ⟨𝔽.packings, 𝔽.swaps.mono le_rfl inf_le_left⟩

theorem action_of_marks {ι : Type} [Finite ι] (z) {X : 𝔽.field.lin.Sub ι} (m : 𝔽.marks X) : 𝔽.action z X = X :=
  𝔽.field.incl.eq_iff.1 ((𝔽.incl_action z X).trans (N.act.const z m.2))

end SmallField

variable [Datum] {Z : GaussianFoundations.Flow}

section
variable {σ : Scale} {M K : Lin} [Tensor M] [Complete M] [Tensor K] {j : SitedFieldEmbedding M K} {k : SubField M}

theorem Coordinates.Pattern.In.exists_map {p : Coordinates.Pattern K} (h : p.In (k.image j).toClass) :
    ∃ q : Coordinates.Pattern M, q.In k.toClass ∧ q.map j = p := by
  obtain ⟨w, H, w₀, H₀, n, A, X, t, l, u, S, T, s, c, d, x, o⟩ := p
  obtain ⟨Y, m, rfl⟩ : ∃ Y : Fin n → M.Sub Unit, (∀ a, k (Y a)) ∧ (fun a => j (Y a)) = X := by
    choose Y m e using fun a => SubField.image_apply.1 (h.sub a)
    exact ⟨Y, m, funext e⟩
  obtain ⟨l, rfl⟩ := l.exists_image j.toEmb fun V => (SubField.image_apply.1 (h.label V)).imp fun _ => And.right
  refine ⟨⟨w, H, w₀, H₀, n, A, Y, t, l, ?_, S, T, s, c, d, fun a => j.on_iff.1 (x a), fun V => j.on_iff.1 (o V)⟩, ⟨m, fun V => ?_⟩, rfl⟩
  · simpa [Label.IsUniform] using u
  · simpa using h.label V

theorem Coordinates.ManySolutions.nonempty_basicPatternCoordinates [IsRich M] [ValuedField K] [AdicField σ K] {ρ : Action Z M} (h : ManySolutions (k.image j).toClass) (rich : k.Rich)
    (fixed : ∀ {ι : Type} [Finite ι] (z) {X : M.Sub ι}, k X → ρ z X = X) : Nonempty (BasicPatternCoordinates ρ j) := by
  obtain ⟨_, inside, b⟩ := h.exists_basic (rich.packings.image j)
  obtain ⟨_, m, rfl⟩ := inside.exists_map
  obtain ⟨p, periodic, basic, keeps, -⟩ := b.exists_periodic
  obtain ⟨l, fresh, o⟩ := p.exists_fresh rich.packings
  obtain ⟨Q, -, of, readBy⟩ := fresh.exists_countable_coordinate_generators
  exact ⟨{ marks := k, marks_rich := rich, fixed, p, basic, Q, readBy, periodic, in_p := keeps _ m, in_marks q i := (of q i).mem (keeps _ m).sub o }⟩

end

theorem Origin.eventually_nonempty_basicPatternCoordinates {O : Origin} [Sheaves O.L] [Places O.L] {Θ : Integers.Theta O.L} (N : Integers.Cover Θ Z) :
    ∀ᶠ 𝔽 : SmallField N in atTop, ∀ {S : O.Stretch} {𝒱 : Ultrafilter ℕ} (𝔊 : Ground S 𝒱) (r : 𝔊.deep.Rational 𝔽), Nonempty (BasicPatternCoordinates 𝔽.action r.emb) := by
  obtain ⟨s, c, neutral, has⟩ := Many.exists_hasMarks (Line.hasPatterns (L := O.L))
  have := c.to_subtype
  obtain ⟨T, n, -, p, on⟩ := RankTwoForms.exists_merge (fun X : s => X.1) Set.countable_empty (Set.notMem_empty (Classical.arbitrary Site))
  have turned (X : s) := Neutral.turn n (neutral X X.2)
  filter_upwards [eventually_countable_forall.2 fun X => SmallField.eventually_mem (N.act.constants_le (turned X)) (Set.toFinite _) (on X)] with 𝔽 mem S 𝒱 𝔊 r
  refine (has.manySolutions 𝔊.deep ((Line.Stretch.const S.Λ).toEmb.comp (turnEmb p)) (fun _ _ X x => ?_) fun X x => ?_).nonempty_basicPatternCoordinates 𝔽.marks_rich 𝔽.action_of_marks
  · exact Line.Stretch.neutral_const _ (turnEmb_apply (X := X) p ▸ Neutral.turn n x)
  have e := SubField.incl_toLin (mem ⟨X, x⟩)
  refine ⟨𝔽.field.toLin (turn T X), SubField.preimage_apply.2 (e.symm ▸ ⟨mem ⟨X, x⟩, turned ⟨X, x⟩⟩), (r.emb_eq _).trans ?_⟩
  rw [e, r.stretches.const (turned _), ← turnEmb_apply p]; rfl

end SteinbergRankThree

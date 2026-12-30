import Gln.GaussianModel.SteinbergForms.Definite.FarClasses.Classes
import Gln.GaussianModel.SteinbergForms.Definite.ClassCount.Main
import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.ModelExistence

noncomputable section
namespace SteinbergForms.Definite.Far
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Descent Crossing

theorem exists_rows {r d : ℕ} {α : Type} [Fintype α] {A : Matrix (Fin r) α ℝ} (l : d ≤ A.rank) : ∃ u : Fin d → Fin r, LinearIndependent ℝ (A.submatrix u id).row := by
  obtain ⟨κ, t, -, span, i⟩ := exists_linearIndependent' ℝ A.row
  have := @Fintype.ofFinite _ i.finite
  rw [A.rank_eq_finrank_span_row, ← span, finrank_span_eq_card i] at l
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin d).trans_le l)
  exact ⟨t ∘ u, i.comp u u.injective⟩

theorem le_of_minors {r d : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (ne : A.det ≠ 0) (h : ∀ u v : Fin (d + 1) → Fin r, (A.submatrix u v).det = 0) : r ≤ d := not_lt.1 fun lt => by
  obtain ⟨u, i⟩ := exists_rows (d := d + 1) (A := A) (by rw [A.rank_of_isUnit (A.isUnit_iff_isUnit_det.2 ne.isUnit)]; simpa)
  obtain ⟨v, j⟩ := exists_rows (d := d + 1) (A := (A.submatrix u id).transpose) (by rw [Matrix.rank_transpose, i.rank_matrix]; simp)
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 j)).ne_zero ((Matrix.det_transpose (A.submatrix u v)).trans (h u v))

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {N : Wide} {e : LeafGroup → ℝ}

variable (C N e) in
structure Setup where
  E : Lin
  [tensor : Tensor E]
  [complete : Complete E]
  [rich : IsRich E]
  𝔰 : Scope C E
  hasSpecialPoints : 𝔰.HasRationalSpecialPoints
  part : RankTwoForms.IsPart 𝔰.incl.range
  countable : 𝔰.patterns.Countable
  separates : C.Separates 𝔰.patterns
  finitary : ∀ p ∈ 𝔰.patterns, ∃ S : Set Site, S.Finite ∧ p.In (On S)
  𝓜 : Model 𝔰
  {S : O.Stretch}
  {𝔊 : GroundField S (hyperfilter ℕ)}
  {X : SteinbergForms.Variety 𝔊.K 𝔾 Lam.Point}
  modelIsLimit : Model.IsLimitOfLamination 𝓜 𝔊 X
  apt : Minors.IsApt C X
  generates : X.Generates
  [smooth : 𝓜.S.Smooth]
  B : Basis 𝓜 e
  cut : Fibres.Cut B
  small : ∀ k, ∀ g ∈ (B.y k).cell.supp, ∀ h ∈ N.group, LeafGroup.conj (Full.toAddr h) g ∈ 𝓜.S.nhd
  count : B.r ≤ n ^ 2 * Module.finrank ℝ (steinberg e)

attribute [instance] Setup.tensor Setup.complete Setup.rich Setup.smooth

theorem nonempty_setup (test : IsTest N e) (zero : ∫ u, e u = 0) (abs : LanglandsGroupTheory.IsAbsolute C.N) (fin : ∀ t, RankTwoForms.finitary (O.codes.Θ.A t)) : Nonempty (Setup C N e) := by
  obtain ⟨E, _, _, _, 𝔰, hasSpecialPoints, part, countable, separates, finitary, -⟩ := C.exists_hasSpecialPoints 
    ⟨Empty, inferInstance, fun _ => Unit, inferInstance, nofun, nofun, rfl⟩ Set.countable_empty nofun
  obtain ⟨S⟩ : Nonempty O.Stretch := inferInstance
  obtain ⟨𝔊, X, 𝓜, join, kept, -, generates, apt, ⟨modelIsLimit⟩⟩ := 𝔰.exists_model (T := S) part countable separates Nat.hyperfilter_le_atTop (S.countable_stretchRankTests C.N)
    (Q := fun 𝔊 F => ∀ X : SteinbergForms.Variety 𝔊.K 𝔾 Lam.Point, X.toFrames = F → 𝔊.AbsoluteConstantsInExtension → SteinbergRankThree.KeepsRanks (fun A => 𝔊.point A) (S.stretchRankTests C.N) → Minors.IsApt C X)
    (Minors.eventually_isApt (C := C))
  replace apt := apt X rfl join kept
  have := Variety.Smooth.of_scalars apt.scalars
  have := modelIsLimit.like.smooth
  have rank := flatRankLe modelIsLimit apt test.isFinite test.symm zero
  rw [show e ∘ realFactor.extend modelIsLimit.α = e from funext (test.twist · modelIsLimit.keeps)] at rank
  obtain ⟨B, small, ⟨cut⟩⟩ := Fibres.exists_cut abs fin test.isFinite.integrable test.symm ⟨_, rank⟩ part (eventually_conj_mem (U := N) 𝓜.S.nhd_mem)
  refine ⟨{ E, 𝔰, hasSpecialPoints, part, countable, separates, finitary, 𝓜, modelIsLimit, apt, generates, B, cut, small, count := ?_ }⟩
  exact le_of_minors B.det_ne fun u v => rank B.toTower (SteinbergRankThree.Descent.flatExt_udiag _ B.𝒰) (B.y <| u ·) (B.y <| v ·) _ (fun _ => B.isBundle _) fun _ => B.isBundle _

open Set in
theorem Setup.exists_base (s : Setup C N e) : ∃ (Fn : Lin) (_ : Tensor Fn) (_ : Complete Fn) (_ : IsRich Fn) (𝓕 : Functions 𝔾c s.𝔰.Sym s.cut.field.lin Fn) (𝓜 : 𝓕.Framed)
    (X : Canonical.Base s.𝓜 𝓜 s.B.toTower) (U : Set Site), (∀ g : s.𝔰.Sym, g.1.1.1 = 1 → X.spread.Lifts g g) ∧ U.Countable ∧
    ∀ᶠ size in atTop, ∀ a, X.spread.Bundle (s.B.y a) size (s.cut.term a) U := by
  obtain ⟨_, dense⟩ := s.modelIsLimit.generating_dense s.generates
  obtain ⟨Fn, _, _, _, 𝓕, 𝓜, X, l, u⟩ := Canonical.exists_base dense s.hasSpecialPoints s.cut.toPart s.cut.le
  choose U c o using fun a i => exists_on (s.cut.term a i)
  refine ⟨Fn, _, _, ‹_›, 𝓕, 𝓜, X, _, fun g one => (X.exists_lifts one).elim fun h k => by
    obtain rfl : h = g := congr(($l).proj h).symm.trans k.1
    exact k, countable_iUnion fun a => (s.B.y a).frame.countable.union (countable_iUnion (c a)), eventually_all.2 fun a => ?_⟩
  obtain ⟨v, b⟩ := s.cut.isBundle a
  filter_upwards [eventually_ge_atTop v, eventually_ge_atTop s.B.size] with size h k
  exact ⟨(s.B.isBundle a).mono k, by simpa only [l] using b.mono h, by simpa only [u] using s.cut.ultralimitTerm a, subset_iUnion_of_subset a subset_union_left,
    fun i => On.mono (o a i) (subset_iUnion_of_subset a (subset_union_of_subset_right (subset_iUnion _ i) _))⟩

end SteinbergForms.Definite.Far

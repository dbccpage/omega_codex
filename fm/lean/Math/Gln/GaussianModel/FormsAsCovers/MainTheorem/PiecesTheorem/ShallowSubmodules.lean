import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.OneBand
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.TameField.BandTameField
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lengths.CellOfPiece

noncomputable section

namespace FormsAsCovers.Summit.Closed
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Powers FormsAsCovers.Summit.Prime Filter Topology
open GaussianFoundations.Galois (SitedFieldEmbedding SubField IsClosure)
open Grand (Arith)
open Grand.Volume (Exact)
open MeasureTheory (integral)
open scoped Topology

section
variable {L Ω : Lin} [World L] [Arith L] [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {J ι : Type} [Countable J] [Fintype ι] {𝒮 : Ultrafilter J}
  [Unbounded (𝒮 : Filter J)] {F : CoverField L} [IsCover F] {σ : SitedFieldEmbedding (CoverField.closure L).Sq Ω} {B : Ground} {G : Grounds B k σ} {A : B.Tame 𝒮} {T : G.Tames A}
  {V : Tuple A} {C ε α η θ γ : ℝ}

variable (ι) in
structure TupleDeficitBounds (O : T.Over V F) (t : V.Test C) (r η θ γ ε α : ℝ) (β φ : (ℕ → B.ring → ℝ) → ℝ) where
  R : Set (Op O.frame.L)
  depth : ℕ
  (ζ δ : ℝ)
  ζ_mem : ζ ∈ Set.Ioc 0 (α * ε)
  pos : 0 < δ
  a : ι → Op A.L
  mem (i) : a i ∈ V.ops ∧ Lies B.sites (a i)
  decided : Decided O.frame a mem R depth θ γ ζ δ
  robust {c : B.Cell 𝒮} : c.Within r → IsDeterminedOnCellForOperators t c a ⌈θ / γ⌉₊ η (α / 192) δ
  top : O.frame.excess ⊤ ≤ C * ε
  good (Y) : V.IsSub (O.frame.j Y) → IsShallow R depth ζ Y →
    -(C * ε) ≤ O.frame.excess (O.frame.j Y) - ζ ∧ V.irr (O.frame.j Y) + ζ ≤ C * (O.frame.excess (O.frame.j Y) - ζ + C * ε)
  nonneg (c : B.Cell 𝒮) : 0 ≤ β c.slow
  le {c : B.Cell 𝒮} : c.Within r → c.IsPower → ∀ Y, V.IsSub (O.frame.j Y) → IsShallow R depth ζ Y → 0 ≤ O.frame.excess (O.frame.j Y) + ε * (t.val c (O.frame.j Y) + β c.slow)
  lift {I : Type} [Countable I] {𝒰 : Ultrafilter I} {π} (h : 𝒰.map π = 𝒮) (c : B.Cell 𝒰) : (c.along π h).Within r → (c.along π h).IsPower →
    ∃ (c' : B.Cell 𝒰) (P : _), c.Embeds c' ∧ V.IsLift c' h P ∧ O.frame.tilt (c'.along π h) (Ground.Cell.limit P) + ε * (t.t (c'.along π h) ⊥ P + β c.slow + φ c.slow) ≤ 0

theorem TupleDeficitBounds.isLevel [A.IsNormal] {t : V.Test C} {r β φ} {O : T.Over V F} (S : TupleDeficitBounds ι O t r η θ γ ε α β φ)
    (s : B.SplitsAt 𝒮) (one : 1 ≤ C) (a : α ∈ Set.Ioc 0 1) (ep : 0 < ε) (small : C * ε ≤ γ) (pos : 0 ≤ η)
    (fine : (4 * C + 1) * θ ≤ η) (tiny : 6 * C * η ≤ α) (little : 2 * C ^ 2 * ε ≤ η) : O.closure.IsLevel t r ε (β · + 2 * α) (φ · - 2 * α) := by
  have key := S.decided.inequalities one S.ζ_mem.1 (S.ζ_mem.2.trans (by grw [a.2, one])) small (S.top.trans small) S.good
  refine ⟨O.isPure (by linarith) S.top key.1, O.galois, fun c => by linarith [S.nonneg c, a.1], fun {c Y} within pow sub fixed _ _ => ?_, fun h c within pow =>
    let ⟨c', P, e, l, k⟩ := S.lift h c within pow; ⟨c', P, e, l, by change O.frame.tilt _ _ + _ ≤ _; linear_combination k⟩⟩
  obtain ⟨X, e⟩ := O.of_fixes fixed
  have whole := (key.1 ⊤ ⟨∅, by simp, by simp, by simpa using Class.top _, by simp [Keeps]⟩).2
  rw [show O.frame.j ⊤ = ⊤ by simp] at whole
  have := key.2 s (by linear_combination whole + C * S.top + little) fine (S.robust within) pos (by linarith [a.1]) (S.nonneg c) (S.le within pow) X (e ▸ sub)
  rw [e] at this
  change 0 ≤ O.frame.excess _ + _
  linear_combination this + S.ζ_mem.2 + ε * (tiny / 2 + 31 / 64 * a.1)

end

theorem towerLevels (k₀ : Lin) [Ranked k₀] [hard : RamanujanBound.IsHard k₀] (ι : Type) [Fintype ι] {C α η θ γ : ℝ} (a : α ∈ Set.Ioc 0 1) (one : 1 ≤ C) (pos : 0 < η) (gp : 0 < γ)
    (fine : (4 * C + 1) * θ ≤ η) (tiny : 6 * C * η ≤ α) : ∀ᶠ ε in 𝓝[>] 0,
    ∀ {L L' Ω : Lin} [World L] [Arith L] [World L'] [Sheaves L'] [Places L'] [Tensor Ω] [Complete Ω] [Products Ω] {R : Integers.Realisation (absolute L) L'} {k : SubField Ω}
      [Exact k] [Wild k] {σ : SitedFieldEmbedding (CoverField.closure L).Sq Ω} {H : ContainsCurveConstants R k σ} {G J : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
      [TopologicalSpace.PseudoMetrizableSpace G] {z : Zone (Weil L) G} {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared}
      {closed : IsClosure k k} [Countable J] {𝒮 : Ultrafilter J} [Unbounded (𝒮 : Filter J)] {V : ℕ → Tuple (trueTame H z count apart 𝒮)} {F : ℕ → CoverField L} [∀ n, IsCover (F n)]
      {O : ∀ n, (tames H z count apart closed 𝒮).Over (V n) (F n)} {t : ∀ n, (V n).Test C} {r β f : ℕ → _} {κ : ℕ → _ → ℝ} {D}, Emb k₀ k.lin → AreDeterminedTests _ t ι η (α / 192) → Tendsto r atTop atTop →
      (∀ c : ((H.banded z).ground count apart).Cell 𝒮, Tendsto (κ · c.slow) atTop (𝓝 0)) →
      (∀ n, TupleDeficitBounds ι (O n) (t n) (r n) η θ γ ε α (β n) fun N => (H.banded z).mean (f n) N - κ n N) → Antitone (fun n => (V n).group) →
      (haveI := (tames H z count apart closed 𝒮).isNormal; Exhaust (O · |>.closure) t (α / 4)) → (∀ n, Measurable (f n)) → (∀ n σ, |f n σ| ≤ D) → ∃ n, integral (H.banded z).μ (f n) < 9 * α := by
  obtain ⟨K, flags⟩ := hard.out
  filter_upwards [Banded.pieces_theorem_one_band k₀ K ι a.1 a.2 one pos, Ioc_mem_nhdsGT (show 0 < γ / C by positivity), Ioc_mem_nhdsGT (show 0 < η / (2 * C ^ 2) by positivity)]
    with ε main ⟨ep, small⟩ ⟨_, little⟩
    L L' Ω _ _ _ _ _ _ _ _ R k _ _ σ H G J _ _ _ _ _ _ z rows shared count apart closed _ 𝒮 late V F _ O t r β f κ D e robust grows fades S nested exhaust meas le
  have := (tames H z count apart closed 𝒮).isNormal
  have full : (trueTame H z count apart 𝒮).IsFull K := fun {I} _ 𝒰 π h => by
    obtain ⟨N, lim⟩ := late.out
    replace lim := lim.comp (show Tendsto π 𝒰 𝒮 from h ▸ le_rfl)
    have : Unbounded (𝒰 : Filter I) := ⟨_, lim⟩
    exact ⟨((H.banded z).splits count apart).at (lim.mono_right le_rfl), Banded.hasPieces, _, (tames H z count apart closed 𝒮).contains (tames H z count apart closed 𝒰),
      (flags.map e).map (((Maass.udiag 𝒰 Ω).comp k.incl).codRestrict (H.isGeneric.whole 𝒰) fun _ _ X =>
        (H.isGeneric.isBounded_whole 𝒰).const_le (SubField.subfieldUltrapower_udiag_iff.2 (k.incl_mem X))).toEmb⟩
  refine (main (O · |>.closure) (β := (β · · + 2 * α)) (f := (f · · - 2 * α)) full robust (fun n => (O n).consts.toEmb.comp e) grows fades
    (fun n => by simpa only [(H.banded z).mean_sub_const (meas n) (le n), sub_right_comm _ (2 * α)] using (S n).isLevel (full 𝒮.map_id).1 one a ep ((le_div_iff₀' (by positivity)).1 small) pos.le fine tiny ((le_div_iff₀' (by positivity)).1 little))
    nested exhaust (fun n => (meas n).sub_const _) fun n σ => (abs_sub ..).trans (add_le_add (le n σ) le_rfl)).imp fun n h => ?_
  rw [MeasureTheory.integral_sub (.of_bound (meas n).aestronglyMeasurable D (.of_forall (le n))) (MeasureTheory.integrable_const _)] at h
  simp at h; linarith

end FormsAsCovers.Summit.Closed

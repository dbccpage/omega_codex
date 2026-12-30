import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.OrdinaryApproximants
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.DiagonalSchwarz.Regions
import Gln.GaussianModel.SteinbergForms.FilledFibre.Schwarz.PlurisubharmonicWeights

noncomputable section
namespace SteinbergForms.Filling.Cells
open GaussianFoundations Maass RankTwoForms ValuedField Filter Set Topology MeasureTheory MulOpposite SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergForms.Leaf.Potential (lg)
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop
open SteinbergRankThree.Half (Cl)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Local (p_pos p_rpow_pos p_rpow_le)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G]

def Under (S : Shape) (y : Pt (m + 1) → Roots ℂ_[ℓ]) (r : ℝ) (Ψ : Pt (m + 1) → ℝ≥0) (Y : Set (Pt (m + 1))) (τ a N : ℝ) (F : Pt (m + 1) → Pt (m + 1) → Cl) : Prop :=
  ∀ z ∈ Y, ∀ w ∈ S.tubeAt (y z) z τ r, ‖F z w‖ ≤ (ℓ : ℝ) ^ ((lg (Ψ z) - a) * N)

theorem Under.mono {S y r Ψ F} {Y Y' : Set (Pt (m + 1))} {τ τ' a a' N : ℝ} (h : Under S y r Ψ Y τ a N F) (p : 0 < N) (q : 0 < S.thick) (s : Y' ⊆ Y)
    (l : τ ≤ τ' := by linarith) (k : a' ≤ a := by linarith) : Under S y r Ψ Y' τ' a' N F :=
  fun z m w i => (h z (s m) w ⟨antitone_shell _ _ (by gcongr) i.1, i.2⟩).trans (p_rpow_le.2 (by gcongr))

def Gains (S : Shape) (A : Leaf.Annulus) (Ψ : Pt (m + 1) → ℝ≥0) (Z : Set (Pt (m + 1))) (s t g : ℝ) (Y Y' : Set (Pt (m + 1))) : Prop :=
  ∃ (Y₁ : _) (𝒞 : Set _), 𝒞.Finite ∧ (∀ V ∈ 𝒞, Affinoid V ∧ V ⊆ Y') ∧ Within S.wide Y₁ Y' ∧ ∀ A' y, IsCentre S A A' y → ∀ r ∈ Ioc 0 S.wide,
    ∀ τ ∈ Icc (s / 2) s, ∀ a ≤ s, ∀ N > 0, ∀ F b, (∀ z ∈ above A Y', s + t - lg (Ψ z) ≤ b) → (∀ V ∈ 𝒞, NearSum (above A V) (above A' V) (b * N) F) →
      Under S y r Ψ (above A Y₁) 0 (-t) N F → Under S y r Ψ (above A Y₁) τ a N F → Under S y r Ψ (above A Y₁ ∩ Z) τ (a + t) N F →
        Under S y r Ψ (above A Y) τ (a + g) N F

open Potential in
theorem exists_gains (two : 2 ≤ m) (L : Setting K (m + 1) Γ G) (v : Leaf.Vertex m) (A₀ : Leaf.Annulus) {V₀ : Finset Rim} (ne : V₀.Nonempty) {W}
    {D : Divisor (m + 1)} (poles : HasPoles W D) (nef : 0 ≤ Divisor.deg D) {μ slack l s t : ℝ} (pμ : 0 < μ) (pk : 0 < slack) (hl : l ∈ Ioo 0 1)
    (ps : 0 < s) (pt : 0 < t) {Y : Set (Pt (m + 1))} (b : Clear W Y) : ∃ Y' ⊇ Y, Clear W Y' ∧ ∀ᶠ S in thin,
      ∀ A V β (d : Side → ℝ), Filling.Suits A₀ V₀ μ A V β → (∀ k, 0 < d k) → (∀ k ∈ sides V, Sum.elim (Divisor.deg D) β k + slack ≤ l * d k) →
        ∀ᶠ X in L.long v V, Gains S A (v.bound D β) {z | z ∈ X.tubes d t ∨ z.base ∉ A.set μ} s t ((1 - l) * t / 2) Y Y' := by
  obtain ⟨c, pc, off⟩ := b.2
  obtain ⟨B, big, h, c', ⟨p, le⟩, H⟩ := schwarz (K := K) (Γ := Γ) (G := G) two v A₀ ne b.1 poles nef pc pμ pk hl (half_pos (mul_pos (sub_pos.2 hl.2) pt)) pt
  let Y₁ := {z ∈ B | ∀ l ∈ W, c' ≤ z.wall l.1 l.2}
  obtain ⟨𝒟, fin, aff, -, cov⟩ := exists_cover h (W.eventually_all.2 fun l _ => (slow_wall h l.1 l.2).le_or_ge (half_lt_self p))
  let 𝒞 := {V ∈ 𝒟 | ∃ z ∈ V, z ∈ Y₁}
  replace fin : 𝒞.Finite := fin.sep _
  obtain ⟨Y', sub, clear, -, wi⟩ := (Clear.union (B := Y₁) ⟨h.subset (sep_subset ..), c', p, fun _ m => m.2⟩ (.biUnion (B := id) fin fun V ⟨m, z, i, j⟩ =>
    ⟨(aff V m).1.bounded, _, half_pos p, fun w k l o => ((aff V m).2 l o).resolve_left (fun e => (e z i).not_ge (j.2 l o)) w k⟩)).exists_within
  replace sub := (union_subset_iff.1 sub).imp_right iUnion₂_subset_iff.1
  obtain ⟨𝒱, i, R⟩ := exists_rough h
  obtain ⟨E, pE, H⟩ := H _ (inter_mem i (cov.and (rough_bound v h poles nef)))
  obtain ⟨d₀, tight, pd⟩ := ((fin.eventually_all.2 fun V m => eventually_apart_mem (aff V m.1).1).and self_mem_nhdsWithin).exists
  refine ⟨Y', fun z m => sub.1 ⟨big m, fun l i => le.trans (off z m l i)⟩, clear, ?_⟩
  filter_upwards [R s (s + 2 * t) _ (half_pos ps) _ (half_pos pE), eventually_tubes h finite_empty 0 one_pos pd,
    eventually_thin (p := (Within ·.wide _ Y')) (.of_forall fun _ => .of_forall fun _ => wi)] with S R T wi A V β d su pos thick
  filter_upwards [H A V β d su pos thick L] with X H
  refine ⟨Y₁, 𝒞, fin, fun V m => ⟨(aff V m.1).1, sub.2 V m⟩, fun z m => wi z (.inl m), fun A' y ce r pr τ pτ a la N pN F b deep near u₀ u₁ u₂ z m w i => ?_⟩
  have e : B ∩ A.zone 0 W c' = above A Y₁ := Set.ext fun _ => ⟨fun m => ⟨⟨m.1, m.2.2⟩, m.2.1⟩, fun m => ⟨m.1.1, m.2, m.1.2⟩⟩
  obtain ⟨f, sup⟩ := exists_isSup pN (fun z m => ⟨_, u₁ z m⟩) fun z => lg (v.bound D β z) + -(a + t)
  rw [e] at H
  refine ((sup z ⟨⟨big m.1, fun l i => le.trans (off z m.1 l i)⟩, m.2⟩ _).1 ?_).2 w i
  suffices ∀ U ∈ _, Affinoid U → U ⊆ above A Y₁ → Rough U (f · + a) E by
    linarith [H _ this (fun z m => le_sub_iff_add_le.1 ((sup z m _).2 ⟨by linarith, u₁ z m⟩))
      (fun z m k => by linarith [(sup z m _).2 ⟨by linarith, u₂ z ⟨m, k⟩⟩]) z ⟨m.1, m.2, off z m.1⟩]
  rintro U ⟨o, ⟨V, m, l⟩, floor⟩ u k
  obtain rfl | ⟨z, j⟩ := U.eq_empty_or_nonempty; · exact nofun
  replace m : V ∈ 𝒞 := ⟨m, z, l j, (k j).1⟩
  obtain ⟨F', ⟨ν, _, x, x', an, eq⟩, near⟩ := near V m
  have tube {z} (j : z ∈ U) {τ r} (o : r ≤ S.wide) : S.tubeAt (y z) z τ r ⊆ above A' V :=
    fun w i => ⟨tight V m z (l j) w (T.small z (k j).1.1 _ w i.1), ce.mem (k j).2 (i.2.trans o)⟩
  have same {z w τ c} (j : z ∈ U) (i : w ∈ S.tubeAt (y z) z τ r) (o : lg (v.bound D β z) + -(a + t) ≤ c) : ‖F z w‖ ≤ (ℓ : ℝ) ^ (c * N) ↔ ‖F' z w‖ ≤ (ℓ : ℝ) ^ (c * N) :=
    have := (near z ⟨l j, (k j).2⟩ w (tube j pr.2 i)).trans (p_rpow_le.2 (show _ ≤ c * N by nlinarith [deep z (above_mono sub.1 (k j))]))
    ⟨fun h => by simpa using Local.sub_le h this, fun h => by simpa using Local.add_le this h⟩
  refine (R U o u y ce.cases (fun z j => ce.near (k j).2) r pr τ pτ _ F' (affinoid_above (aff V m.1).1 A')
    ⟨ν, _, x, x', fun i => (an i).imp_left (.imp fun _ a => a.subset fun z j => ⟨l j, (k j).2⟩), eq⟩ (fun z j => tube j le_rfl) N pN _ f
    (fun z j c => (sup z (k j) c).trans (and_congr_right fun o => forall₂_congr fun w i => same j i o))
    (fun z j w i => (same j i (by linarith)).1 ((u₀ z (k j) w i).trans (p_rpow_le.2 (by gcongr; linarith))))
    ((floor su p (fun z j => ⟨(k j).2, (k j).1.2⟩) (E / 8) (by linarith)).add (.const _) (by linarith))).add (.const a) (half_lt_self pE)

end SteinbergForms.Filling.Cells

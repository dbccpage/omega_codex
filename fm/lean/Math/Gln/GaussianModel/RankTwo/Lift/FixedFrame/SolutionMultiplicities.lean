import Gln.GaussianModel.RankTwo.Lift.FixedFrame.TwistedBlockEquations
import Gln.GaussianModel.RankTwo.Lift.FixedFrame.NeutralSubspace

set_option maxHeartbeats 1000000
noncomputable section
namespace RankTwoForms.Lift.Fixed
open GaussianFoundations hiding Apart
open GaussianFoundations.Galois Maass ValuedField Heights

structure MultiplicityParameters where
  (B ε Λ₁ e₁ θ σ Λ τ : ℝ)
  outer : 1 ≤ B ∧ 0 < ε ∧ ε ≤ 1 ∧ 99 * (B + 2) ^ 2 ≤ ε * Λ₁ ∧ 99 * (B + 2) ^ 2 ≤ Λ₁ ∧ B + 9 ≤ Λ₁ ∧ 999 * Λ₁ ^ 2 * e₁ ≤ ε ∧ 0 < θ ∧ θ ≤ e₁ ∧ 999 * e₁ ≤ ε
  inner : 999 * σ ≤ ε * e₁ ∧ 999 * σ ≤ ε ∧ Λ₁ ≤ Λ ∧ 0 < τ ∧ τ ^ 2 ≤ τ ∧ τ ≤ e₁ ∧ 999 * Λ₁ * τ ≤ ε
  slack : SmallErrorBounds σ Λ (τ ^ 2)

def degree (c : ℝ) (a : Fin 2 → ℝ) (i : Bool) : ℝ := a (bif i then 1 else 0) + c

theorem degree_mul (c a) : degree c a true * degree c a false = (a 0 + c) * (a 1 + c) := mul_comm ..

theorem MultiplicityParameters.degree_le (p : MultiplicityParameters) {a : Fin 2 → ℝ} (h : ∀ i, a i ∈ Set.Icc 0 p.B) (i) : degree 2 a i ≤ p.Λ := by
  rw [degree]; linarith [p.outer, p.inner, (h (bif i then 1 else 0)).2]

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}
  {𝒦 : Kit 𝓛.K 𝓛.Q.P} {V : Set Lattices.Lat} {N Q Z : Space 𝓛.K 𝓛.Q.P} {R : Set Site} {J Y : 𝓛.K.Sub Unit} {L X : 𝓛.K.Mod Unit} {a : Fin 2 → ℝ}
  {κ κ' θ t Θ ρ ε μ : ℝ} {p : MultiplicityParameters}

theorem page_true_add_page_false (V) : page 𝓛 V true + page 𝓛 V false = 𝓛.Q.w := by simpa [page, Set.compl_def] using 𝓛.Q.w.restrict_add_compl {z | 𝓛.Q.plane z ∈ V}

def Meagre (p : MultiplicityParameters) (V : Set Lattices.Lat) (N : Space 𝓛.K 𝓛.Q.P) (R : Set Site) (L : 𝓛.K.Mod Unit) (a : Fin 2 → ℝ) (κ θ : ℝ) : Prop := ∀ X ≤ L, Lies Rᶜ X →
  N.bulk 𝓛.Q.w θ (p.Λ₁ * κ) X ≤ κ * (∑ i, mult a i * N.part (page 𝓛 V i) θ X + p.ε / 19 * θ) ∧
    (θ ≤ p.e₁ → ∀ i, N.bulk (page 𝓛 V i) θ (p.Λ₁ * κ) X ≤ κ * (mult a i * N.part (page 𝓛 V i) θ X + p.ε / 19 * θ))

open Classical in
theorem IsBlock.meagre {g} (h : IsBlock 𝒦 Θ (p.ε * p.θ) (p.τ ^ 2) p.σ κ' ρ N Q R J) (f : 𝒦.Fine 𝓛.Q.w p.Λ Θ (p.ε * p.θ) (p.τ ^ 2))
    (s : 𝓛.Q.w.prob {z | decide (𝓛.Q.plane z ∉ V) ≠ 𝒦.side z} ≤ p.e₁) (l : L ≤ (N * Q).lat) (b : len L (sub J ⊔ ball t) / ρ ≤ p.σ * Θ) (e : p.ε * Θ = 99 * t)
    (c : R.Countable) (n : N.Valid) (z : Z.Valid) (k : 𝒦.Linked (p.ε * p.θ) (p.τ ^ 2) g κ (degree 2 a) (N * Z)) (i : g ∈ Set.Icc 3 4) (u : 𝒦.unit g ≤ κ)
    (m : ∀ i, a i ∈ Set.Icc 0 p.B) (o : θ ∈ Set.Icc p.θ t)
    (d : Disjoint N.sites Z.sites ∧ Disjoint (N * Z).sites (Q.sites ∪ R) ∧ Disjoint Q.sites R ∧ Lies Z.sitesᶜ L := by refine ⟨?_, ?_, ?_, ?_⟩ <;> sites) :
    Meagre p V (N * Z * Q) R (L ⊓ sub Z.source) a κ θ := by
  intro X x _
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _⟩, -, -, -, -, _, _, -⟩ :=
    And.intro p.outer (And.intro p.inner (And.intro d (And.intro o f.numbers)))
  obtain ⟨q, ⟨B, B', Q', _, r, w, i₁, i₂, h⟩, -⟩ := h
  have ⟨_, _, _, _, _⟩ := And.intro i₁.1 (And.intro i₁.2 (And.intro i₂.2 (And.intro w.subset ((𝒦.unit_pos g).trans_le u))))
  have ⟨_, _⟩ : 0 < t ∧ 0 < θ := by constructor <;> linarith
  have y := l.trans (N.lat_mono (M := B) (by simpa [i₁.3, i₂.3] using span.mono w.le))
  have small : (N * Z * B).part 𝓛.Q.w θ X ≤ 9 * (p.e₁ * θ) := by
    have v : (N * B).Valid := by valid
    have _ := Space.inf_le_lat y Z
    grw [mul_right_comm, Space.part, (v.mul z (by sites)).share_mono _ x fun _ => le_refl θ, ← Space.part, Space.part_inf _ Z _ _ y]
    obtain ⟨A, _, i⟩ := exists_valid_ambientSystem v
    have a := A.mul_share_le 𝓛.Q.w L ‹θ ≤ t› (l := i.3 ▸ y)
    grw [i.share, i.share, h t ⟨by positivity, by nlinarith⟩ L l, b] at a
    refine le_of_mul_le_mul_left (a.trans ?_) ‹0 < t›
    have : 13 * p.σ * Θ + p.σ * Θ ≤ 9 * p.e₁ * t := by nlinarith [mul_le_mul_of_nonneg_right ‹999 * p.σ ≤ p.ε * p.e₁› (show 0 ≤ Θ by linarith)]
    grw [this]
    linarith
  have H {I} c := (k.mono (e' := p.e₁) (by linarith) (by positivity)).bulk_le (I := I) (θ := θ) (f.mono (Λ' := p.Λ₁) (by grind) (by grind))
    (r.mono (by gcongr; linarith)) w i₁ i₂ q (by valid) ‹_› ‹_› ‹_› (fun i => by rw [degree]; grind [m (bif i then 1 else 0)]) i u s ⟨by nlinarith, by nlinarith⟩ c
    (x.trans (mul_right_comm N Q Z ▸ Space.inf_le_lat l Z)) ‹_› small
  have e : 50 * p.Λ₁ ^ 2 * (p.e₁ * θ) ≤ p.ε / 19 * θ := by rw [← mul_assoc]; gcongr; linarith
  have e₁ (i) : 𝓛.Q.w.restrict {z | decide (𝓛.Q.plane z ∉ V) = i} = page 𝓛 V !i := by cases i <;> simp [page]
  have e₂ (i) : (degree 2 a i - 1) * degree 2 a (!i) = mult a !i := by cases i <;> simp only [degree, mult, Bool.not_true, Bool.not_false, cond] <;> ring
  simp only [e₁, e₂] at H
  constructor
  · grw [← e]
    simpa [add_comm, em'] using H (.inl rfl)
  · intro l i
    grw [← e]
    simpa only [Finset.mem_singleton, Finset.sum_singleton, e₁, Bool.not_not] using H (I := {!i}) (.inr ⟨rfl, l⟩)

namespace Meagre

theorem len_le_rank_mul_mult_add (h : Meagre p V N R L a κ p.θ) (r : N.Tight 𝓛.Q.w J (p.ε * p.θ) (p.τ ^ 2) (μ * κ)) (m : μ ≤ (p.B + 2) ^ 2) (k : 0 < κ) (l : L ≤ N.lat) :
    (∀ X ≤ L, Lies Rᶜ X → len X (N.zero p.θ J) ≤ κ * N.rank * (∑ i, mult a i * N.part (page 𝓛 V i) p.θ X + p.ε * p.θ)) ∧
      ∀ i, ∃ Z ≤ N.lat, N.lat ≲ Z ∧ Lies N.sites Z ∧ N.part (page 𝓛 V i) p.θ Z ≤ p.ε * p.θ ∧
        ∀ X ≤ L, Lies Rᶜ X → len X Z ≤ κ * N.rank * (mult a i * N.part (page 𝓛 V i) p.θ X + p.ε * p.θ) := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩ := And.intro p.outer p.inner
  have n := r.valid
  have ⟨_, _, _⟩ : 0 < N.rank ∧ 0 < p.Λ₁ ∧ 0 < p.ε * p.θ * κ := ⟨n.rank_pos, by linarith, by positivity⟩
  refine ⟨fun X x o => ?_, fun i => ?_⟩
  · have : p.τ ^ 2 * p.Λ₁ ≤ p.ε / 9 := by nlinarith
    grw [mul_right_comm, ← div_le_iff₀ ‹_›, r.len_le_bulk (Λ := p.Λ₁ * κ) (by nlinarith) (x.trans l) (by gcongr; nlinarith), (h X x o).1, show μ ≤ p.Λ₁ by nlinarith]
    linarith [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ p.θ * κ)]
  have z := (page 𝓛 V i).isLenMinimiser (p.Λ₁ * κ) N.lat (N.vanish fun _ => p.θ)
  refine ⟨_, z.le, z.within, (page 𝓛 V i).lies_lenMinimiser _ n.1 n.lies fun _ => Lies.vanish n.lies (n.3 _), ?_⟩
  generalize (page 𝓛 V i).lenMinimiser (p.Λ₁ * κ) N.lat (N.vanish fun _ => p.θ) = Z at z
  have ⟨_, _, e⟩ := z
  refine ⟨le_of_mul_le_mul_left ?_ (by positivity : 0 < p.Λ₁ * κ), fun X x o => ?_⟩
  · have b := n.bulk_le (page 𝓛 V i) p.θ (p.Λ₁ * κ) le_rfl (N.zero_le p.θ J)
    have c : N.part (page 𝓛 V i) p.θ (N.zero p.θ J) ≤ p.θ * p.τ ^ 2 :=
      (div_le_div_of_nonneg_right (𝓛.Q.w.lenShare_restrict_le _ (N.vanish fun _ => p.θ) (N.zero p.θ J)) (by positivity)).trans (r.part_zero (by positivity))
    grw [Space.bulk, ← e, ← len_nonneg N.lat Z, zero_add, mul_div_assoc, r.len_zero p.θ, ← mul_assoc p.θ, mul_div_cancel_right₀ _ (by positivity), c, m] at b
    refine b.trans ?_
    linarith [mul_le_mul_of_nonneg_right (show (1 + p.τ ^ 2) * (p.B + 2) ^ 2 + p.Λ₁ * p.τ ^ 2 ≤ p.ε * p.Λ₁ by nlinarith) (by positivity : 0 ≤ p.θ * κ)]
  have : len X Z / N.rank ≤ N.bulk (page 𝓛 V i) p.θ (p.Λ₁ * κ) X := n.le_bulk fun I j _ => by
    have j := j.trans (x.trans l)
    grw [len_triangle X I Z, z.len_le j, (page 𝓛 V i).lenShare_quot_le (N.vanish fun _ => p.θ) I Z, add_div, mul_div_assoc]
    rfl
  grw [mul_right_comm, ← div_le_iff₀ ‹_›, this, (h X x o).2 ‹_› i]
  linarith

theorem len_le {F O : Space _ _} {W} (h : Meagre p V (F * O) R L a κ θ) (f : Faithful F O 𝓛.Q.w J W θ (p.Λ₁ * κ) (10 * p.τ * θ * (p.Λ₁ * κ)))
    (n : (F * O).Valid) (l : L ≤ lat (F.source ⊓ W)) (w : W ≤ O.source) (m : ∀ i, a i ∈ Set.Icc 0 p.B) (k : 0 < κ) (t : 0 < θ) (x : X ≤ L) (o : Lies Rᶜ X) :
    len X (sub J ⊔ ball θ) ≤ (1 - p.τ) * κ * (F * O).rank * (∑ i, mult a i * (F * O).part (page 𝓛 V i) θ X + p.ε / 4 * θ) := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩ := And.intro p.outer p.inner
  have y : X ≤ (F * O).lat := x.trans (l.trans (lat_mono (inf_le_inf_left _ w)))
  have b (i) : mult a i * (F * O).part (page 𝓛 V i) θ X ≤ p.Λ₁ * θ := by
    obtain ⟨⟨_, _⟩, _, _⟩ := And.intro (m 0) (m 1)
    refine mul_le_mul (by cases i <;> simp only [mult, cond] <;> nlinarith) ((n.share_le _ y fun _ => t.le).trans ?_) (n.share_nonneg _ (fun _ => θ) X) (by linarith)
    rw [Weight.const, page, Weight.mass_restrict]
    exact mul_le_of_le_one_left t.le (𝓛.Q.w.prob_le_one _)
  grw [mul_right_comm, ← div_le_iff₀ n.rank_pos, f X (x.trans l), (h X x o).1, Fintype.sum_bool]
  have : 12 * p.τ * p.Λ₁ + p.ε / 19 ≤ (1 - p.τ) * (p.ε / 4) := by nlinarith
  linarith [mul_le_mul_of_nonneg_left (add_le_add (b true) (b false)) (by positivity : 0 ≤ p.τ * κ), mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ θ * κ)]

end Meagre

theorem balanced_of_len (n : N.Valid) (l : Y ≤ N.source) (o : On N.sites Y) (k : 0 < κ) (t : 0 < θ) (e : 0 ≤ ε) (r : (2 - ε / 2) * (κ * N.rank) ≤ rk Y)
    (i : len (lat Y ⊓ (sub J ⊔ ball θ)) (ball θ) ≤ ε / 4 * θ * (κ * N.rank))
    (h : ∀ X ≤ lat Y, Lies N.sites X → len X (sub J ⊔ ball θ) ≤ κ * N.rank * (∑ i, mult 0 i * N.part (page 𝓛 V i) θ X + ε / 4 * θ)) :
    |rk Y - 2 * (κ * N.rank)| ≤ ε * (κ * N.rank) ∧ (2 - ε) * θ * (κ * N.rank) ≤ 𝓛.Q.w.lenHull (2 * κ) (lat Y) (N.vanish fun _ => θ) := by
  have ⟨_, y⟩ := And.intro n.rank_pos (lat_mono l)
  replace h (X) (x : X ≤ lat Y) (s : Lies N.sites X) : len X (ball θ) ≤ 2 * κ * (N.rank * N.part 𝓛.Q.w θ X) + ε / 2 * θ * (κ * N.rank) := by
    have : ∑ i, mult 0 i * N.part (page 𝓛 V i) θ X = 2 * N.part 𝓛.Q.w θ X := by
      rw [← page_true_add_page_false V]
      simp [mult, Space.part, Space.share, Weight.lenShare, add_div, mul_add]
    grw [len_eq_of_le_right X (le_sup_right (a := sub J) (b := ball θ)), h X x s, this, len_mono_left (inf_le_inf_right _ x) (ball θ), i]
    linarith
  constructor
  · have a := h _ le_rfl (by sites)
    grw [len_lat_ball _ t.le, Space.part, n.share_le _ y fun _ => t.le, Weight.const, Weight.IsMean.mass_eq] at a
    have : rk Y ≤ (2 + ε / 2) * (κ * N.rank) := le_of_mul_le_mul_left (by linarith) t
    have : 0 ≤ ε * (κ * N.rank) := by positivity
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have z := 𝓛.Q.w.isLenMinimiser (2 * κ) (lat Y) (N.vanish fun _ => θ)
  have a := len_eq_of_le_left z.le (ball θ)
  rw [← z.eq, n.lenShare_eq]
  linarith [h _ z.le (𝓛.Q.w.lies_lenMinimiser _ n.1 (by sites) fun _ => Lies.vanish n.lies (n.3 _)), len_lat_ball Y t.le, mul_le_mul_of_nonneg_left r t.le,
    len_mono_right (lat Y) (le_sup_left (b := ball θ)) z.within]

end RankTwoForms.Lift.Fixed

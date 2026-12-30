import Gln.GaussianModel.RankTwo.MainComponent.Local.RowBoundLattices
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Filter Topology Scale Run intervalIntegral

variable {K : Lin} [Tensor K] [ValuedField K] {f : ℝ → ℝ} {a b c d k x y α β σ τ Θ : ℝ}

theorem slice_induction {p : ℝ → ℝ → Prop} {η} (e : 0 < η) (l : α ≤ β) (h : ∀ σ τ, α ≤ σ → σ ≤ τ → τ ≤ β → τ - σ ≤ η → p σ τ)
    (add : ∀ σ τ, α ≤ σ ∧ σ ≤ τ → p α σ → p σ τ → p α τ) : p α β := by
  obtain ⟨n, k⟩ := Archimedean.arch (β - α) e
  rw [nsmul_eq_mul] at k
  induction n generalizing β with
  | zero => exact h _ _ le_rfl l le_rfl (by push_cast at k; linarith)
  | succ n ih =>
    refine (le_total (β - α) η).elim (h _ _ le_rfl l le_rfl) fun _ => add (β - η) _ ⟨?_, ?_⟩ (ih ?_ (fun σ τ a b _ => h σ τ a b ?_) ?_) (h _ _ ?_ ?_ ?_ ?_)
    all_goals push_cast at k; linarith

theorem integral_slice (m : Monotone f) (l : σ ≤ τ) : (∫ x in σ..τ, f x) ∈ Set.Icc ((τ - σ) * f σ) ((τ - σ) * f τ) :=
  ⟨by simpa using integral_mono_on (μ := MeasureTheory.volume) l intervalIntegrable_const m.intervalIntegrable fun _ h => m h.1,
    by simpa using integral_mono_on (μ := MeasureTheory.volume) l m.intervalIntegrable intervalIntegrable_const fun _ h => m h.2⟩

section
variable {J Ω : Type} {u : Scale J Ω} {M : J → Ω → K.Mod Unit} {Z : ℝ → J → Ω → K.Mod Unit}

theorem Scale.LenLe.integral (m : Monotone f) (l : α ≤ β) (h : ∀ σ τ, α ≤ σ → σ ≤ τ → τ ≤ β → u.LenLe (M ⊓ Z σ) (Z τ) ((τ - σ) * f τ)) :
    u.LenLe (M ⊓ Z α) (Z β) (∫ τ in α..β, f τ) := .of_forall fun c k => by
  obtain ⟨η, e, k⟩ := exists_pos_of_lt (f := fun η => (∫ τ in α..β, f τ) + η * (f β - f α)) (c := c) (by simpa)
  refine .weaken ?_ k.le
  refine slice_induction (p := fun α β => u.LenLe (M ⊓ Z α) (Z β) ((∫ τ in α..β, f τ) + η * (f β - f α))) e l
    (fun σ τ a b c d => (h σ τ a b c).weaken (by nlinarith [(integral_slice m b).1, m b])) fun σ τ _ a b => (a.add (b.mono (by gcongr; simp) le_rfl)).weaken ?_
  linarith [integral_add_adjacent_intervals (μ := MeasureTheory.volume) (a := α) (b := σ) (c := τ) m.intervalIntegrable m.intervalIntegrable]

theorem Scale.LenGe.integral (m : Monotone f) (z : Antitone Z) (l : α ≤ β)
    (h : ∀ σ τ, α ≤ σ → σ ≤ τ → τ ≤ β → τ - σ ≤ 1 → u.LenGe (M ⊓ Z σ) (Z τ) ((τ - σ) * f σ)) : u.LenGe (M ⊓ Z α) (Z β) (∫ τ in α..β, f τ) := .of_forall fun c k => by
  obtain ⟨η, e, k⟩ := exists_pos_of_lt (f := fun η => max (c - (∫ τ in α..β, f τ) + η * (f β - f α)) (η - 1)) (c := 0) (by simpa)
  obtain ⟨k, k'⟩ := max_lt_iff.1 k
  refine (slice_induction (p := fun α β => u.LenGe (M ⊓ Z α) (Z β) ((∫ τ in α..β, f τ) - η * (f β - f α))) e l
    (fun σ τ a b c d => (h σ τ a b c (by linarith)).weaken (by nlinarith [(integral_slice m b).2, m b])) fun σ τ i a b => ?_).weaken (by linarith)
  have := integral_add_adjacent_intervals (μ := MeasureTheory.volume) (a := α) (b := σ) (c := τ) m.intervalIntegrable m.intervalIntegrable
  exact (a.add (b.mono (le_inf (inf_le_inf_left _ (z i.1)) inf_le_right) le_rfl) (z i.2)).weaken (by linarith)

end

theorem monotone_line (d : ℝ) : Monotone fun τ : ℝ => (τ + d)⁺ := posPart_mono.comp (monotone_id.add_const d)

theorem monotone_density (a b k) : Monotone (density a b k) := by
  unfold density; simp only [add_sub_assoc]; exact (monotone_line _).mul (monotone_line _) (fun _ => posPart_nonneg _) fun _ => posPart_nonneg _

theorem integral_line (l : α ≤ β) (p : 0 ≤ α + d) : ∫ τ in α..β, (τ + d)⁺ = ((β + d) ^ 2 - (α + d) ^ 2) / 2 := by
  rw [← integral_id, ← integral_comp_add_right]
  exact integral_congr fun τ h => posPart_eq_self.2 (by linarith [(Set.uIcc_of_le l ▸ h).1])

variable {P I : Type} {w : Weight P} {G : Grids K w} {𝒰 : Ultrafilter I} {N : Fam K P I} {Y : I → K.Mod Unit}

@[fun_prop] theorem Grid.bdd_len_van {Ω} (C : Grid K P Ω) (A s t Θ i) : Bdd fun ω => ValuedField.len (N.lat i) (C.van A ω s t Θ) :=
  (WithinEach.of_ball (fun _ => lat_le_ball _) fun _ => C.ball_le_van).bdd

variable (G N) in
theorem Grids.slice_le (i) : ∀ᶠ C in G.filter, ∀ s t σ τ, σ ≤ τ →
    (G.mean fun ω => len (N.lat i ⊓ C.van (N.ker i) ω s t σ) (C.van (N.ker i) ω s t τ)) ≤ (τ - σ) * (#s * #t * C.μ * w (N.familySample i).rank) := by
  filter_upwards [G.eventually_on (N.ker i), G.eventually_lies (N.lat i), G.law] with C a n l s t σ τ h
  refine (G.mean.mono (fun ω => C.len_slice_le a (lies_lat.1 n) le_rfl h)
    (WithinEach.of_ball (fun _ => inf_le_of_left_le (lat_le_ball _)) fun _ => C.ball_le_van).bdd).trans_eq ?_
  simp only [Weight.map_sum, Weight.const_mul, l _ _ (fun z => exc (N.source i) (N.ker i z)) (by fun_prop), N.mean_rankModulo_ker_eq_mean_rank, sum_const, nsmul_eq_mul]; ring

theorem Grids.Plain.le_slice (h : G.Plain 𝒰 N a b) {η ε} (l : η ≤ 1) (e : 0 < ε) : ∀ᶠ i in 𝒰, ∀ᶠ C in G.filter, ∀ s t σ, C.ρ.Fits s σ (a - ε) → C.γ.Fits t σ (b - ε) →
    (η - ε) * (#s * #t * C.μ * w (N.familySample i).rank) ≤ G.mean fun ω => len (N.lat i ⊓ C.van (N.ker i) ω univ univ σ) (C.van (N.ker i) ω s t (σ + η)) := by
  filter_upwards [h.fills ε e] with i h
  filter_upwards [h, G.slice_le N i, G.eventually_on (N.ker i), G.eventually_lies (N.lat i)] with C h k o n
  rintro _ _ σ ⟨s₀, s₁, d, rfl, m, p⟩ ⟨t₀, t₁, d', rfl, m', q⟩
  have F (s t) (p : C.ρ.mass s ≤ a - ε ∨ #s ≤ 1) (q : C.γ.mass t ≤ b - ε ∨ #t ≤ 1) :
      (η - ε) * (#s * #t * C.μ * w (N.familySample i).rank) ≤ G.mean fun ω => len (N.lat i) (C.van (N.ker i) ω s t η) := by
    have := h s t p q
    simp only [fun ω => len_eq_of_le_right (N.lat i) (C.van_mono (A := N.ker i) (ω := ω) (subset_refl s) (subset_refl t) l) (C.within_van (lat_within_ball ..)),
      Weight.map_add] at this
    linarith [k s t η 1 l]
  have F' (s p) := add_le_add (sum_le_sum fun c (_ : c ∈ t₀) => F s {c} p (.inr le_rfl)) (F s t₁ p q)
  refine le_trans ?_ (G.mean.mono (fun ω => C.newton m m' o n (lat_le_ball _) d d' ω η) (by fun_prop)
    (WithinEach.of_ball (fun _ => inf_le_of_left_le (lat_le_ball _)) fun _ => C.ball_le_van).bdd)
  simp only [Weight.map_add, Weight.map_sum]
  refine le_of_eq_of_le ?_ (add_le_add (sum_le_sum fun r _ => F' {r} (.inr le_rfl)) (F' s₁ p))
  simp [card_union_of_disjoint d, card_union_of_disjoint d']; ring

namespace Run
variable (R : Run G 𝒰) {s S : R.RowSet} {t T : R.ColSet} {r : R.Row} {M : R.Mod} {e : R.J → ℝ} {p : ∀ j, 0 < e j}

def Area (e : R.J → ℝ) (s : R.RowSet) (t : R.ColSet) (x : ℝ) : Prop := ∀ y > x, ∀ᶠ j in R.l, e j * (#(s j) * #(t j)) ≤ y

variable {R}

theorem area_row (h : AtMost R.l t x) : R.Area (fun j => (R.C j).γ.ε) (one r) t x := by simpa [Area, AtMost, Axis.mass, mul_comm] using h

theorem area_grid (h : AtMost R.l s x) (k : AtMost R.l t y) : R.Area (fun j => (R.C j).ρ.ε * (R.C j).γ.ε) s t (x * y) := fun z l => by
  obtain ⟨δ, d, l⟩ := exists_pos_of_lt (f := fun δ => (x + δ) * (y + δ)) (c := z) (by simpa)
  filter_upwards [h (x + δ) (by simpa), k (y + δ) (by simpa)] with j h k
  have := mul_le_mul h k (Axis.mass_nonneg ..) ((Axis.mass_nonneg ..).trans h)
  unfold Axis.mass at this; linarith

theorem lenLe_slice (h : R.Area e s t x) (l : M ≤ R.of N.lat) (i : σ ≤ τ) : (R.scale N e p).LenLe (M ⊓ R.van N s t σ) (R.van N s t τ) ((τ - σ) * x) := by
  refine .mono (.of_forall fun c k => .of_eventually ?_) (inf_le_inf_right _ l) le_rfl
  obtain ⟨δ, d, k⟩ := exists_pos_of_lt (f := fun δ => (τ - σ) * (x + δ)) (c := c) (by simpa)
  filter_upwards [h (x + δ) (by simpa), R.eventually (.of_forall (G.slice_le N))] with j h g
  refine ⟨withinEach inf_le_left le_rfl j, (g _ _ _ _ i).trans (le_of_eq_of_le ?_ <|
    mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h (sub_nonneg.2 i)).trans k.le) ((R.scale N e p).nonneg j))⟩
  have := p j; field_simp

theorem lenGe_slice (h : G.Plain 𝒰 N a b) (i : σ ≤ τ) (i' : τ - σ ≤ 1) {g : ℝ → ℝ} (c : Continuous g) (k : ∀ δ > 0, ∀ᶠ j in R.l, ∃ s ⊆ S j, ∃ t ⊆ T j,
    Axis.Fits _ s σ (a - δ) ∧ Axis.Fits _ t σ (b - δ) ∧ g δ ≤ e j * (#s * #t)) :
      (R.scale N e p).LenGe (R.of N.lat ⊓ R.van N ⊤ ⊤ σ) (R.van N S T τ) ((τ - σ) * g 0) := by
  obtain rfl | i := i.eq_or_lt
  · simpa using LenGe.zero _ _
  refine .of_forall fun c l => .of_eventually ?_
  obtain ⟨δ, d, l⟩ := exists_pos_of_lt (f := fun δ => max (c - (τ - σ - δ) * g δ) (δ + σ - τ)) (c := 0) (by simp [l, i])
  rw [max_lt_iff] at l
  filter_upwards [k δ d, R.eventually (h.le_slice i' d)] with j ⟨s, i, t, i', f, f', k⟩ h v
  refine le_trans ?_ ((h s t σ f f').trans (G.mean.mono (fun ω => len_mono_right _ (Grid.van_mono _ i i' (by simp)) (v.within ω))
    (v.mono (fun _ => le_rfl) fun _ => Grid.van_mono _ i i' (by simp)).bdd v.bdd))
  refine (mul_le_mul_of_nonneg_right (show c ≤ (τ - σ - δ) * (e j * (#s * #t)) by nlinarith [l.1, l.2]) ((R.scale N e p).nonneg j)).trans_eq ?_
  have := p j; dsimp only; field_simp

theorem exists_fits (m : AtLeast R.l T (σ + b)) (p : 0 ≤ σ) {δ} (d : 0 < δ) :
    ∀ᶠ j in R.l, ∃ t ⊆ T j, Axis.Fits _ t σ (b - δ) ∧ (σ + b - 3 * δ)⁺ ≤ Axis.mass _ t := by
  obtain q | q := le_total (σ + b - 3 * δ) 0
  · exact .of_forall fun j => ⟨∅, by simp, ⟨∅, ∅, by simpa⟩, by simp [posPart_eq_zero.2 q]⟩
  filter_upwards [m (σ + b - 3 * δ) (by simpa), R.fine_cols δ d] with j m f
  obtain ⟨t, i, l, k⟩ := Axis.exists_subset (T j) (d := σ + b - 2 * δ) (by linarith)
  exact ⟨t, i, Axis.fits_of_le p (by linarith), (posPart_eq_self.2 q).trans_le (k.elim (· ▸ m) fun _ => by linarith)⟩

theorem lenLe_of_determined (l : M ≤ R.of N.lat) (m : Monotone f) (i : α ≤ β)
    (h : ∀ τ ∈ Set.Icc α β, ∃ s ≤ S, ∃ t ≤ T, R.Area e s t (f τ) ∧ M ⊓ R.van N s t τ ≼[R.scale N e p] R.van N S T τ) :
    (R.scale N e p).LenLe (M ⊓ R.van N S T α) (R.van N S T β) (∫ τ in α..β, f τ) := .integral m i fun σ τ a b c => by
  obtain ⟨s, i, t, i', x, h⟩ := h τ ⟨a.trans b, c⟩
  exact ((lenLe_slice x l b).inf_self.trans_near (h.mono (by gcongr; simp) le_rfl)).mono (inf_le_inf_left _ (van_mono i i' le_rfl)) le_rfl

theorem elim_row {M Z : ∀ (_ : I) (C : Grid K P G.Ω), C.ρ → G.Ω → K.Mod Unit}
    (h : ∀ (R : Run G 𝒰) (r : R.Row), (R.row N).LenLe (fun j => M (R.i j) _ (r j)) (fun j => Z (R.i j) _ (r j)) c) :
    ∀ ε > 0, ∀ᶠ i in 𝒰, ∀ᶠ C in G.filter, ∀ r, (G.mean fun ω => C.len (M i C r ω) (Z i C r ω)) ≤ (c + ε) * w (N.familySample i).rank :=
  fun ε e => elim fun R r => (h R r ε e).mono fun _ h => (Grid.mean_len_le_iff ..).2 h.2

end Run

variable {R : Run G 𝒰} {s S : R.RowSet} {t T : R.ColSet} {r : R.Row} {M : R.Mod}

namespace Grids.Determined

theorem near (h : G.Determined 𝒰 N Y Θ d) (l : Y ≤ N.lat) (r : R.Row) (m : AtLeast R.l t d) :
    R.of Y ⊓ R.van N (one r) t Θ ≼[R.row N] R.van N (one r) T Θ := LenLe.of_forall fun c e => by
  obtain ⟨δ, p, k⟩ := exists_pos_of_lt (f := fun δ => (Θ⁺ - 0) * δ) (c := c) (by simpa)
  obtain ⟨t₀, i, m₀, m⟩ := m.posPart.exists_subset R.fine_cols (posPart_nonneg _)
  obtain ⟨t₁, n, m₁, m'⟩ := exists_cols (.of_le m₀) p.le
  have : R.of Y ⊓ R.van N (one r) (t₁ ⊔ t₀) Θ ≼[R.row N] R.van N (one r) ⊤ Θ := fun ε e => by
    filter_upwards [R.eventually (h ε e), m'.sup m n d (by linarith [le_posPart d])] with j h m
    exact ⟨withinEach (inf_le_of_left_le (of_mono l)) le_rfl j, (zero_add ε).symm ▸ (Grid.mean_len_le_iff ..).1 (h (r j) _ m)⟩
  refine .weaken (.trans_near ?_ (this.mono le_rfl (van_mono le_rfl le_top le_rfl))) k.le
  rw [van_sup', ← inf_assoc, ← add_zero (_ * δ)]
  exact ((lenLe_slice (area_row (.of_le m₁)) (of_mono l) (posPart_nonneg Θ)).mono (le_inf le_rfl ((of_mono l).trans lat_le_van))
    (van_level (le_posPart _))).inf_self.inf_inf (Near.of_le (van_mono le_rfl i le_rfl))

theorem near_col (h : G.swap.Determined 𝒰 N Y Θ d) (l : Y ≤ N.lat) (c : R.Col) (m : AtLeast R.l s d) :
    R.of Y ⊓ R.van N s (one c) Θ ≼[R.col N] R.van N S (one c) Θ := by rw [← swap_van, ← swap_van R]; exact h.near (R := R.swap) l c m

theorem near_grid (h : G.swap.Determined 𝒰 N Y Θ c) (k : G.Determined 𝒰 N Y Θ d) (l : Y ≤ N.lat) (m : AtLeast R.l s c) (m' : AtLeast R.l t d)
    (b : AtMost R.l T x) : R.of Y ⊓ R.van N s t Θ ≼[R.grid N] R.van N S T Θ := by
  obtain ⟨s₀, i, m₀, m⟩ := m.posPart.exists_subset R.fine_rows (posPart_nonneg _)
  refine .trans (Y := R.of Y ⊓ R.van N s₀ ⊤ Θ) ((Near.of_le inf_le_left).inf (near_rows (.of_le m₀) fun r e => (k.near (T := ⊤) l r m').mono' ?_))
    (near_cols b fun c _ => (h.near_col l c (m.weaken (le_posPart _))).mono (inf_le_inf_left _ (van_mono le_rfl le_top le_rfl)) le_rfl)
  exact e.mono fun j e _ => ⟨inf_le_inf_left _ (Grid.van_mono _ (singleton_subset_iff.2 (i j e)) subset_rfl le_rfl), le_rfl⟩

end Grids.Determined

theorem Run.lenLe_row_of_determined (l : Y ≤ N.lat) (i : α ≤ β) (h : ∀ τ ∈ Set.Icc α β, G.Determined 𝒰 N Y τ (τ + d)) (r : R.Row) :
    (R.row N).LenLe (R.of Y ⊓ R.van N (one r) ⊤ α) (R.van N (one r) ⊤ β) (∫ τ in α..β, (τ + d)⁺) :=
  lenLe_of_determined (of_mono l) (monotone_line d) i fun τ k =>
    have ⟨t, i, m, m'⟩ := (R.long_cols _).exists_subset R.fine_cols (posPart_nonneg (τ + d))
    ⟨_, le_rfl, t, i, area_row (.of_le m), (h τ k).near l r (m'.weaken (le_posPart _))⟩

theorem Grids.rowLen_le_add (l : Y ≤ N.lat) (i : α ≤ β) (h : ∀ τ ∈ Set.Icc α β, G.Determined 𝒰 N Y τ (τ + d)) : ∀ ε > 0, ∀ᶠ i in 𝒰, ∀ᶠ C in G.filter, ∀ r,
    G.mean (C.rowLen (N.ker i) (Y i) β r) ≤ G.mean (C.rowLen (N.ker i) (Y i) α r) + ((∫ τ in α..β, (τ + d)⁺) + ε) * w (N.familySample i).rank := fun ε e => by
  filter_upwards [elim_row (M := fun i C r ω => Y i ⊓ C.van (N.ker i) ω {r} univ α) (Z := fun i C r ω => C.van (N.ker i) ω {r} univ β)
    (fun _ => lenLe_row_of_determined l i h) ε e] with j h
  filter_upwards [h] with C h r
  refine le_of_eq_of_le ?_ (add_le_add_right (h r) _)
  rw [← Weight.map_add]; congr 1; ext ω
  simp only [Grid.rowLen, Grid.len, ← mul_add]
  rw [len_eq_of_le_right _ (C.van_mono subset_rfl subset_rfl i) (C.within_van ((l j).trans (lat_le_ball _)).within)]

theorem Grids.rowLen_le (l : Y ≤ N.lat) (i : 0 ≤ Θ) (h : ∀ τ ∈ Set.Icc 0 Θ, G.Determined 𝒰 N Y τ (τ + d)) : ∀ ε > 0, ∀ᶠ i in 𝒰, ∀ᶠ C in G.filter, ∀ r,
    G.mean (C.rowLen (N.ker i) (Y i) Θ r) ≤ ((∫ τ in 0..Θ, (τ + d)⁺) + ε) * w (N.familySample i).rank := by
  have (i) (C : Grid K P G.Ω) (r) : C.rowLen (N.ker i) (Y i) 0 r = fun _ => 0 :=
    funext fun ω => mul_eq_zero_of_right _ (len_of_le (((l i).trans (lat_le_ball _)).trans C.ball_le_van))
  simpa [this] using rowLen_le_add l i h

namespace Grids.Plain
variable (h : G.Plain 𝒰 N a b)
include h

theorem lenGe_row (r : R.Row) (p : 0 ≤ Θ) (m : AtLeast R.l t (Θ + b)) : (R.row N).LenGe (R.of N.lat) (R.van N (one r) t Θ) (Θ ^ 2 / 2 + b * Θ) := by
  refine ((LenGe.integral (monotone_line b) (fun _ _ l => van_level l) p fun σ τ p i l e => ?_).mono inf_le_left le_rfl).weaken ?_
  · refine ((lenGe_slice h i e (g := fun δ => (σ + b - 3 * δ)⁺) (by fun_prop) fun δ d => ?_).mono
      (inf_le_inf_left _ (van_mono le_top le_top le_rfl)) le_rfl).weaken (by simp)
    filter_upwards [exists_fits (m.weaken (y := σ + b)) p d] with j ⟨t, i, f, k⟩
    exact ⟨_, subset_rfl, t, i, Axis.fits_singleton _ p, f, k.trans_eq (by simp [Axis.mass, mul_comm])⟩
  · rw [integral_line p (by simpa using h.snd_nonneg)]; linarith

theorem lenGe_grid (p : 0 ≤ Θ) (m : AtLeast R.l s (Θ + a)) (m' : AtLeast R.l t (Θ + b)) :
    (R.grid N).LenGe (R.of N.lat) (R.van N s t Θ) (∫ τ in 0..Θ, density a b 0 τ) := by
  refine (LenGe.integral (monotone_density ..) (fun _ _ l => van_level l) p fun σ τ p i l e => ?_).mono inf_le_left le_rfl
  refine ((lenGe_slice h i e (g := fun δ => (σ + a - 3 * δ)⁺ * (σ + b - 3 * δ)⁺) (by fun_prop) fun δ d => ?_).mono
    (inf_le_inf_left _ (van_mono le_top le_top le_rfl)) le_rfl).weaken (by simp [density])
  filter_upwards [exists_fits (R := R.swap) (m.weaken (y := σ + a)) p d, exists_fits (m'.weaken (y := σ + b)) p d] with j ⟨s, i, f, k⟩ ⟨t, i', f', k'⟩
  exact ⟨s, i, t, i', f, f', (mul_le_mul k k' (posPart_nonneg _) (Axis.mass_nonneg ..)).trans_eq (by simp only [Axis.mass]; ring)⟩

theorem lenLe_row (r : R.Row) (p : 0 ≤ Θ) : (R.row N).LenLe (R.of N.lat) (R.van N (one r) t Θ) (Θ ^ 2 / 2 + b * Θ) :=
  (Run.lenLe_row (M := fun i _ _ _ => N.lat i) (Z := fun i C r ω => C.van (N.ker i) ω {r} univ Θ) r
    (fun _ C _ => .of_ball (fun _ => lat_le_ball _) fun _ => C.ball_le_van) (h.rows Θ p)).mono le_rfl (van_mono (t := ⊤) le_rfl le_top le_rfl)

theorem le_rowLen (p : 0 ≤ Θ) : ∀ ε > 0, ∀ᶠ i in 𝒰, ∀ᶠ C in G.filter, ∀ r,
    (Θ ^ 2 / 2 + b * Θ - ε) * w (N.familySample i).rank ≤ G.mean (C.rowLen (N.ker i) (N.lat i) Θ r) := fun ε e => Run.elim fun R r =>
  (h.lenGe_row r p (R.long_cols _) ε e).mono fun j h => (Grid.le_mean_len_iff ..).2 (h (withinEach le_rfl le_rfl j))

theorem determined (Θ) : G.Determined 𝒰 N N.lat Θ (Θ + b) := Run.determined le_rfl fun _ r _ m _ => (le_total Θ 0).elim
  (fun p => .of_le (inf_le_of_left_le (lat_le_van.trans van_level))) fun p => ((h.lenLe_row r p).sub_top (h.lenGe_row r p m) (van_mono le_rfl le_top le_rfl)).near

theorem near_row (r : R.Row) (m : AtLeast R.l t (Θ + b)) : R.of N.lat ⊓ R.van N (one r) t Θ ≼[R.row N] R.van N (one r) T Θ := (h.determined Θ).near le_rfl r m

theorem near_col (c : R.Col) (m : AtLeast R.l s (Θ + a)) : R.of N.lat ⊓ R.van N s (one c) Θ ≼[R.col N] R.van N S (one c) Θ :=
  (h.swap.determined Θ).near_col le_rfl c m

theorem near_grid (m : AtLeast R.l s (Θ + a)) (m' : AtLeast R.l t (Θ + b)) (k : AtMost R.l T x) : R.of N.lat ⊓ R.van N s t Θ ≼[R.grid N] R.van N S T Θ :=
  (h.swap.determined Θ).near_grid (h.determined Θ) le_rfl m m' k

theorem purity_row (l : tw k (R.of N.lat) ≤ M) (l' : M ≤ R.of N.lat) (i : k ≤ Θ) (m : AtLeast R.l T (Θ + b - k))
    (H : ∀ τ ∈ Set.Icc k Θ, ∃ t ≤ T, AtMost R.l t (τ + b - k) ∧ M ⊓ R.van N (one r) t τ ≼[R.row N] R.van N (one r) T τ) :
    M ⊓ R.van N (one r) T k ≼[R.row N] tw k (R.of N.lat) ⊔ R.van N (one r) T Θ := by
  have g := (h.lenGe_row r (sub_nonneg.2 i) m.weaken).tw k
  rw [tw_van, add_sub_cancel] at g
  refine ((lenLe_of_determined l' (monotone_line (b - k)) i fun τ e => ?_).sub_bot g (le_inf l tw_lat_le_van)).near ?_
  · exact ⟨_, le_rfl, (H τ e).imp fun t h => ⟨h.1, area_row (h.2.1.weaken ((add_sub_assoc ..).trans_le (le_posPart _))), h.2.2⟩⟩
  · rw [integral_line i (by simpa using h.snd_nonneg)]; linarith

theorem purity (l : tw k (R.of N.lat) ≤ M) (l' : M ≤ R.of N.lat) (i : k ≤ Θ) (m : AtLeast R.l S (Θ + a - k)) (m' : AtLeast R.l T (Θ + b - k))
    (H : ∀ τ ∈ Set.Icc k Θ, ∃ s ≤ S, ∃ t ≤ T, AtMost R.l s (τ + a - k) ∧ AtMost R.l t (τ + b - k) ∧ M ⊓ R.van N s t τ ≼[R.grid N] R.van N S T τ) :
    M ⊓ R.van N S T k ≼[R.grid N] tw k (R.of N.lat) ⊔ R.van N S T Θ := by
  have g := (h.lenGe_grid (sub_nonneg.2 i) m.weaken m'.weaken).tw k
  rw [tw_van, add_sub_cancel] at g
  refine ((lenLe_of_determined l' (monotone_density a b k) i fun τ e => ?_).sub_bot g (le_inf l tw_lat_le_van)).near ?_
  · obtain ⟨s, i, t, i', m, m', H⟩ := H τ e
    exact ⟨s, i, t, i', area_grid (m.weaken (le_posPart _)) (m'.weaken (le_posPart _)), H⟩
  · have := integral_comp_sub_right (a := k) (b := Θ) (density a b 0) k
    rw [sub_self] at this; rw [← this]; simp [density, sub_add_eq_add_sub]

end Grids.Plain
end RankTwoForms.Component

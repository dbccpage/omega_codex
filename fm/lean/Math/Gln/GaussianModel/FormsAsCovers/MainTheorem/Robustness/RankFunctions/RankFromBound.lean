import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.FieldTestObjects
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.SubquotientRank
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.SheafDescent
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.FormTorsion

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Values

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Finset Filter Topology ZeroObject Transport Transport.Frame
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw twAdd)
open Language.Thick (coh)
open Ranks (IsModulus Band IsWindow IsRank IsDeep)

theorem _root_.FormsAsCovers.Summit.Robustness.Ranks.IsWindow.grow {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r}
    {𝔸 : Axes 𝒜 r} [Ring R] [BigLength R] [Module ℝ G] {A : Language.Rich 𝔸} {h a b N N' C C'} {σ : Stability (𝔸.Mod R)} (w : IsWindow A h a b N C σ) (l : N ≤ N') (k : C ≤ C') :
    IsWindow A h a b N' C' σ := by
  have sub := Icc_subset_Icc_right (a := 1) l
  have order := w.order
  have one : 1 ∈ Icc 1 N' := mem_Icc.2 (by omega)
  have up {x : ℝ} (p : 0 ≤ x) := mul_le_mul_of_nonneg_right k p
  refine ⟨w.ample, by omega, w.one_le.trans k, w.complete, fun X => (w.mass_le X).trans (up (size_nonneg ..)), fun X => (w.le_mass X).trans (up (σ.mass_nonneg X)), w.up,
    fun p d => (w.turns p d).mono (up p), fun t x z => (w.cut t x z).mono k, w.left, fun e => (w.hi_le (e · <| sub ·)).trans (up (ENNReal.toReal_nonneg.trans (e 1 one))),
    fun e => (w.lo_le (e · <| sub ·)).trans (up (ENNReal.toReal_nonneg.trans (e 1 one))), fun φ f e m => ?_⟩
  have p := up ((irreg_nonneg ..).trans (e 1 one))
  exact (w.key φ f (e · <| sub ·) m).imp (·.trans (add_le_add le_rfl p)) fun h x y z => let ⟨O, j, u, v, w⟩ := h x y z; ⟨O, j, u, v, w.trans p⟩

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {C c a ε : ℝ} {z : Fin (d + 1) → ℂ} {𝒰 : Ultrafilter ι}

theorem isRank_mul {L : ι → Ranks.Stage d} {N K : ℕ} {σ : (∀ i, (L i).Mod) → ℝ} (h : IsRank 𝒰 N σ) (p : 0 ≤ c) (le : N ≤ K) (big : c * N ≤ K) : IsRank 𝒰 K (c * σ ·) := by
  have sub := Icc_subset_Icc_right (a := 1) le
  have fit {M : ∀ i, (L i).Mod} (m : Ranks.IsFit 𝒰 K M) : Ranks.IsFit 𝒰 N M := m.imp fun _ k => k.mono fun _ k n m => k n (sub m)
  refine ⟨fun t u v => by grw [h.ext t (fit u) (fit v), mul_add], fun u v => by rw [h.sum (fit u) (fit v), mul_add], fun f u v l => ?_⟩
  have := (sum_nonneg fun _ _ => isoError_nonneg _).trans l.exists.choose_spec
  grw [← mul_sub, abs_mul, abs_of_nonneg p, h.near f (fit u) (fit v) (l.mono fun _ => (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => isoError_nonneg _).trans), ← mul_assoc, big]

section
variable {Y : X.Over} {H : (convex P).Convex} {h g : Deg H} {θ : ℝ} {D : Set (P → ℝ)}

open Grand.GradedComplexes in
theorem sec_twist {E : Y.Cx H} (k) : FormsAsCovers.Shear.sec (Y.all.cen g 1) g ((tw _ _ k).obj E) = 0 ↔ FormsAsCovers.Shear.sec (Y.all.cen g 1) g E = 0 := by
  let y : Axes.Form (Y.all.deg H) := .of (g := g) (Y.all.cen g 1) (Tests.Filtration.of_mem ..)
  have key (E : Y.Cx H) : Kills y (𝟙 E.obj) ↔ FormsAsCovers.Shear.sec (Y.all.cen g 1) g E = 0 := by rw [kills_id, ← (isFin _).ι.map_eq_zero_iff]; rfl
  exact (key _).symm.trans (FormsAsCovers.Tests.Mods.kills_twist_obj.trans (key E))

theorem size_twists {v w} {E : Y.Cx H} (nef : h ∈ (Y.all.rich H).nef) (dom : Dom (Y.all.rich H) (c • h) g) (e : g + v = w) :
    size h ((tw _ _ w).obj E) ≤ cost d c * size h ((tw _ _ v).obj E) :=
  le_of_eq_of_le (by simp only [size_eq_sum, Tests.Mods.row_tw, add_assoc, e]) (size_tw nef dom _)

theorem size_back (nef : h ∈ (Y.all.rich H).nef) (k : ℕ) (E : Y.Cx H) : size h E ≤ cost d k * size h ((tw _ _ (-(k • h))).obj E) :=
  le_of_eq_of_le (by simp only [size_eq_sum, Tests.Mods.row_tw, add_neg_cancel_right]) (size_tw nef (dom_nsmul nef k).1 _)

theorem small_of_le {x y : ℝ} (s : AreSmall Y D (x • h)) (nef : h ∈ (Y.all.rich H).nef) (l : x ≤ y) : AreSmall Y D (y • h) :=
  fun Z m => (s Z m).imp_right (.imp fun _ => .imp_right (·.of_le nef l))

end

variable {H : ι → (convex P).Convex} {t : ∀ i, Test (H i)} {D : ι → Set (P → ℝ)} {h : ∀ i, Deg (H i)}

variable [NeZero d] (one : 1 ≤ C) (sum : ∑ n, z n = 1) (all : ∀ (i : Case d) (h : i.G), IsAmple i.A h → ∃ σ : Stability (i.𝔸.Mod i.c.R), IsSharp i.A h C z σ) (o k : ℕ)
include one sum all

theorem exists_bound : ∃ c > 0, ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {𝒰 : Ultrafilter ι} {H t D h a η ε}, Deep X 𝒰 (H := H) t D h a → 0 ≤ a → IsModulus 𝒰 η → 0 < ε →
    ∀ᶠ i in 𝒰, ∀ ⦃Y : X.Over⦄ ⦃σ⦄ ⦃A B E : Y.Cx (H i)⦄, X.IsBig (H i) → IsSharp (Y.all.rich (H i)) (h i) C z σ → AreSmall Y (D i) (tiny d C • h i) → IsExt A B E →
      (∀ W ∈ [A, B], (kind Y (H i) (D i)).Has (h i) W ∧ IsTestObject C (h i) σ ((tw _ _ (o • h i)).obj W)) → (∀ θ ∈ Set.Icc 0 1, gauge (h i) θ E ≤ η i θ) →
      |value (t i) ((tw _ _ (-(k • h i))).obj E)| ≤ c * a * size (h i) E + ε := by
  obtain ⟨c, splits, c0⟩ := ((eventually_splits d (1 + (o + k : ℕ)) one sum all).and (eventually_gt_atTop 0)).exists
  have c₁ := cost_twist_constant_pos d o; have := cost_twist_constant_pos d (o + k : ℕ)
  refine ⟨c * cost d (o + k : ℕ) * cost d o, by positivity, fun {P ι _ X 𝒰 H t D h a η ε} deep a0 m pos => ?_⟩
  filter_upwards [le_of_splits (o + k) deep a0 c0.le (m.smul c₁) pos] with i l Y σ A B E big f small tri probe under
  have nef := f.ample.nef
  have thick : IsThick E := (isThick_iff f.ample).2 ((probe A (by simp)).1.loose.of_le (probe B (by simp)).1.loose fun _ m => m.le₃ tri).thick
  have := l nef (splits big f small (tri.map (tw _ _ (o • h i))) (thick.twist _) (List.forall_mem_map (f := (tw _ _ (o • h i)).obj) (l := [A, B]) |>.2 fun W m =>
      have ⟨has, b, lies⟩ := probe W m
      ⟨lies.seen f b small fun g m => (sec_twist _).2 (sec_of_has has m), b⟩))
    fun θ m => (gauge_tw nef (dom_nsmul nef o).1 m.1 E).trans (mul_le_mul_of_nonneg_left (under θ m) c₁.le)
  grw [size_tw nef (dom_nsmul nef o).1] at this
  refine le_of_eq_of_le (congrArg (|t i ·|) (funext fun v => ?_)) (this.trans_eq (by ring))
  simp only [chi_shift]; congr 1; module

set_option maxHeartbeats 800000 in
theorem exists_meter (two : 1 ≤ o) (a b N₀ : ℕ) (C₁ : ℝ) : ∀ᶠ N : ℕ in atTop, ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {𝒰 : Ultrafilter ι} {Y : ι → X.Over}
    {H : ι → (convex P).Convex} {t : ∀ i, Test (H i)} {D : ι → Set (P → ℝ)} {h : ∀ i, Deg (H i)}
    {σ : ∀ i, Stability ((Y i).Cx (H i))} (f : ∀ i, IsSharp ((Y i).all.rich (H i)) (h i) C z (σ i)), (∀ i, IsWindow ((Y i).all.rich (H i)) (h i) a b N₀ C₁ ((σ i).comap (tw _ _ (o • h i)))) →
    (∀ᶠ i in 𝒰, X.IsBig (H i) ∧ AreSmall (Y i) (D i) ((N : ℝ)⁻¹ • h i)) → Deep X 𝒰 t D h 1 → letI L i := own (f i).ample (kind (Y i) (H i) (D i))
    ∃ ρ, IsRank 𝒰 (L := L) N ρ ∧ ∀ {Q e ε}, IsDeep 𝒰 (L := L) Q → (∀ᶠ i in 𝒰, IsTestObject C (h i) (σ i) ((tw _ _ (o • h i)).obj (Q i)) ∧ ∀ n ∈ Icc 1 N, irreg (Q i) (n • h i) ≤ e) → 0 < ε →
      ∀ᶠ i in 𝒰, |ρ (fun i => coh 0 (Q i)) - value (t i) ((tw _ _ (-(k • h i))).obj (Q i))| ≤ N * e + ε := by
  obtain ⟨c, c0, bound⟩ := exists_bound one sum all o k
  obtain ⟨K, l₁, big, weights⟩ := ((eventually_ge_atTop C₁).and ((eventually_ge_atTop (10 ^ 12)).and (eventually_ge_atTop (∑ n, |(z n).re|)))).exists
  have large (x : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  obtain ⟨n, n₁, n₂⟩ := ((eventually_ge_atTop (N₀ + (o + d))).and (large (2 * K ^ 3 * (K + 2) + 5050 * K ^ 2))).exists
  have K0 : 0 < K := big.trans_lt' (by simp)
  filter_upwards [eventually_ge_atTop n, large (c * n), large (2 * K), large (tiny d C)⁻¹, large (c * Ranks.Family.rankExtensionConstantCost d (N₀ + (o + d)) K)]
    with N l₂ l₃ l₄ l₅ l₆ P ι _ X 𝒰 Y H t D h σ f w small deep
  have add {i} {A B E : (Y i).Cx (H i)} (e : IsExt A B E) := additive_value (t i) (e.map (tw _ _ (-(k • h i))))
  have order := (w small.exists.choose).order
  let F : Family 𝒰 (L := fun i => own (f i).ample (kind (Y i) (H i) (D i))) (fun i Q => c⁻¹ * value (t i) ((tw _ _ (-(k • h i))).obj Q)) a b o (N₀ + (o + d)) K := {
    σ := _, w i := (w i).grow (by omega) l₁, order := by omega, big, weights, z := _, lies := _, closed i := isClass (f i) (o • h i)
    small := small.mono fun i s => small_kind (small_of_le s.2 (f i).ample.nef (inv_anti₀ (by positivity) l₄))
    add := .of_forall fun i _ _ _ e _ _ _ => (congrArg _ (add e)).trans (mul_add ..)
    near u v p := by
      filter_upwards [bound deep zero_le_one (u.add v) (mul_pos c0 p), small] with i l s A B E e x y ux uy
      have := l s.1 (f i) (small_of_le s.2 (f i).ample.nef (inv_le_of_inv_le₀ (tiny_spec one).1 l₅)) e (by simpa using ⟨⟨x, ux.2⟩, y, uy.2⟩) (ux.1.of_le uy.1 fun _ m => m.le₃ e)
      dsimp only
      rw [add e, ← mul_sub, add_sub_cancel_left, abs_mul, abs_of_pos (inv_pos.2 c0), inv_mul_le_iff₀ c0]; linarith only [this]
    charge i E := by simp [Stability.proj, show ((σ i).comap (tw _ _ (o • h i))).Z E = _ from (f i).charge _, chi_shift, add_smul] }
  refine ⟨_, isRank_mul (F.isRank n₁ n₂) c0.le l₂ l₃, fun {Q e ε} q l p => ?_⟩
  have e0 := (irreg_nonneg ..).trans (l.exists.choose_spec.2 1 (mem_Icc.2 (by omega)))
  filter_upwards [F.value_rows q (l.mono fun _ => And.left) (l.mono fun _ l j m => l.2 j (Icc_subset_Icc_right (by omega) m)) (div_pos p c0)] with i l
  generalize F.value _ = x at l
  rw [← mul_le_mul_iff_right₀ c0, ← abs_of_pos c0, ← abs_mul, abs_of_pos c0, mul_sub, mul_inv_cancel_left₀ c0.ne', mul_add, mul_div_cancel₀ _ c0.ne', ← mul_assoc] at l
  grw [l, l₆]

end FormsAsCovers.Summit.Robustness.Values

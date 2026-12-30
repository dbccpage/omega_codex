import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ExactLattices.InteriorComparison
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ExactLattices.TranslatedRank
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ComparableSheetSides

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost)
open scoped ENNReal
open GaussianFoundations.Galois
open Middle (Legs)
open Diagonal (flatGroundFieldEmbedding)
open Robustness.Inner (Slight)
open scoped Grand.Volume NNReal
variable {P : Type} [Divisors P] {d : ℕ} {X X₁ : Summit.Model P d} {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {𝔠 : Blur.ModuleRanks.Setup Ω n}
  [Consts (Legs 𝔠) X.self.Fn] {N k K : ℕ} {far : Bool} {E : Middle.Scene 𝔠 X N far} {H : (convex P).Convex} {c : Numbers} {T : ℚ} {𝓣 : Finset ℚ} {ε : ℝ}

theorem map_row {R V : Type} [Ring R] [AddCommGroup V] [Module R V] {y : X.self.Fn →+* Module.End R V} (A : Join.Lattice H y) (D) {s t} (m : s ∈ X.self.secs 0) (m' : t ∈ X.self.secs 0)
    (e : s * t = 1) : (A.row D).map (y s) = A.row D := by
  have keeps {s} : s ∈ X.self.secs 0 → A.row D ≤ (A.row D).comap (y s) := by
    rintro ⟨s, m, rfl⟩
    have := A.stable (of_mem (D - D) s)
    rwa [RingHom.comp_apply, RingHom.comp_apply, value_of (g := D - D) (by rwa [sub_self])] at this
  exact (Submodule.map_le_iff_le_comap.2 (keeps m)).antisymm fun v i => ⟨_, keeps m' i, LinearMap.congr_fun (map_mul_eq_one y e) v⟩

theorem hasSide_of {m ρ} (D : Middle.Input E T m) (e : Turning X X₁ H ρ) {𝓑 j a u η deg Good} {level : E.β → ℚ} {r : ℕ} {o : ℚ → X.self.Fn}
    {y : ∀ q, X.self.Fn →+* Module.End (E.R q) (D.V q)} (eq : ∀ q, D.acts q = y q) (A R : ∀ q, Join.Lattice H (y q))
    (good : Good fun q => e.side (A q) (R q)) (units : ∀ t, o t ∈ X.self.secs 0 ∧ o t * o (-t) = 1)
    (shows : ∀ b ∈ 𝓑, (level b : ℝ) ∈ Set.Icc (1 / 8 : ℝ) (r + 1) →
      D.Shows j a (level b - u) b η (fun q => (A q).row (e.deg (deg (level b) q))) fun q => (A q ⊓ R q).row (e.deg (deg (level b) q))) : D.HasSide 𝓑 level r j a u η e.fn o deg Good := by
  obtain rfl := funext eq
  refine ⟨(e.lattice <| A ·), fun q => e.lattice (A q) ⊓ e.lattice (R q), fun _ => inf_le_left, good, fun b m i => ?_⟩
  have keeps (A : ∀ q, Join.Lattice H (D.acts q)) := funext fun q => map_row (A q) (e.deg (deg (level b) q)) (units (level b)).1 (units _).1 (units _).2
  exact (congrArg₂ (D.Shows j a (level b - u) b η) (keeps A) (keeps (A ⊓ R))).mpr (shows b m i)

namespace Setting
variable {A : Setting E H c T k 𝓣 ε} {W : ∀ q, Window (A.g q) c.T} {j : Bool} {b : E.β} {δ a x y t w ξ : ℝ} {v u z : E.I × ℕ → Deg H}

theorem IsReady.near {ϑ K'} (h : A.IsReady W j K δ a x v u z) (close : A.IsClose W ϑ K' w x ξ) (my : y ∈ Set.Icc 0 (δ / 6)) (mt : t ∈ Set.Icc (1 / 8 : ℝ) (K - 2))
    (level : A.level b - A.y = t) {s} (row : s - A.x = t - y) : x ≤ a / 8 ∧
    Slight E.T.𝒰 (A.covers W j A.still) fun q => |(t • u q + A.aim W u a y q).1 - ((A.spot W ξ 0 s a b q).1 + (a / 8) • (W q).e.1)| - (a / 8 - x) • (W q).e.1 := by
  obtain ⟨⟨⟨lo, hi⟩, x0⟩, small⟩ := And.intro (And.intro (abs_le.1 (h.le my)) close.mem.1) h.small.2
  have turned := h.turned A.still
  have pos : 0 ≤ t + (a / 8 - y) := by linarith only [lo, small, mt.1]
  have narrow : (t + (a / 8 - y) + 1) * x ≤ a / 8 := by nlinarith only [h.narrow, x0, show t + (a / 8 - y) + 1 ≤ K by linarith only [hi, small, mt.2]]
  refine ⟨by nlinarith only [narrow, pos, x0], (((turned.close u (.tail _ (.head _))).abs₀.smul pos).add (turned.edge.smul (sub_nonneg.2 narrow))).le fun q p => ?_⟩
  have : t • u q + A.aim W u a y q - (A.spot W ξ 0 s a b q + (a / 8) • (W q).e) = (t + (a / 8 - y)) • (u q - (W q).q) := by rw [spot, aim, level, row, close.sum]; module
  refine (sub_le_sub_right ((congrArg (|·.1 p|) this).trans ((abs_mul _ ((u q).1 p - (W q).q.1 p)).trans (congrArg (· * _) (abs_of_nonneg pos)))).le _).trans_eq ?_
  exact (by intros; ring : ∀ s d e : ℝ, s * d - (a / 8 - x) * e = s * (d - x * e) + (a / 8 - (s + 1) * x) * -e) _ _ ((W q).e.1 p)

variable (X K) in
set_option maxHeartbeats 800000 in
theorem eventually_hasSide : ∀ᶠ Λ : ℝ≥0 in atTop, ∀ {N far k c T 𝓣 ε H} {E : Middle.Scene 𝔠 X N far} {A : Setting E H c T k 𝓣 ε} {X₁ W j ϑ K' r w x ξ v u z ρ Good} {𝓑 : Set E.β}
    {level : E.β → ℚ} {o : ℚ → X.self.Fn} {deg : ℚ → E.I × ℕ → Deg H} {δ : ℝ≥0} {a y : ℚ} (e : Turning X X₁ H ρ), A.IsReady W j K δ a x v u z → A.IsClose W ϑ K' w x ξ →
    K ∈ Set.Icc (r + 3) K' → c.η ≤ δ ∧ c.T ≤ 32⁻¹ → 0 ≤ y ∧ y + A.x ≤ δ / 6 → (∀ b ∈ 𝓑, A.extra b = 0 ∧ A.level b - A.y = level b) → (∀ t, o t ∈ X.self.secs 0 ∧ o t * o (-t) = 1) →
    (∀ t q, e.deg (deg t q) = (t : ℝ) • u q) → letI α := A.aim W u a (y + A.x)
    Good (fun q => e.side (A.top α q) (A.bot W j a α q)) → (A.input freeCoverPerm).HasSide 𝓑 level r j a y (Λ * δ) e.fn o deg Good := by
  obtain ⟨Λ₀, shows⟩ := exists_shows (𝔠 := 𝔠) X K
  refine (eventually_ge_atTop Λ₀).mono fun Λ le _ _ _ c _ _ _ H E A X₁ W j ϑ K' r w x ξ v u z ρ Good 𝓑 level o deg δ a y e h close long small my rows units eq good => ?_
  refine hasSide_of (A.input freeCoverPerm) e A.acts_eq (fun q => (A.top (A.aim W u a (y + A.x)) q :)) (fun q => (A.bot W j a (A.aim W u a (y + A.x)) q :)) good units fun b m ⟨lo, hi⟩ => ?_
  have far : (r + 3 : ℝ) ≤ K := mod_cast long.1
  have y0 : (0 : ℝ) ≤ y := mod_cast my.1
  have x0 := close.offset.1
  have mem : y + A.x ∈ Set.Icc 0 (δ / 6 : ℝ) := ⟨add_nonneg y0 x0, my.2⟩
  have weak {l : ℝ≥0∞} (k : l ≤ (Λ₀ * δ : ℝ≥0)) : l ≤ (Λ * δ : ℝ≥0) := k.trans (ENNReal.coe_le_coe.2 (mul_le_mul_left le δ))
  obtain ⟨narrow, near⟩ := h.near close mem ⟨lo, by linarith only [hi, far]⟩ (rows b m).2 (s := (level b - y : ℚ)) (by push_cast; ring)
  have cv : ∀ᶠ q in E.T.𝒰, Cvx ((level b : ℝ) • u q + A.aim W u a (y + A.x) q) := ((h.aimed mem).ray.nef (t := fun _ => level b) fun _ => ⟨le_trans (by norm_num) lo, le_rfl⟩).mono
    fun q (k : Cvx ((level b : ℝ) • v q + A.aim W u a (y + A.x) q)) => (k.add ((show Cvx (0 - (v q - u q)) from ((h.turned A.still).flat q).2).smul (le_trans (by norm_num) lo))).congr
  simp only [← eq] at near cv
  have k := shows (D := fun q => e.deg (deg (level b) q)) close (h.inner _) long.2 ⟨small.1, h.small.2⟩ narrow (rows b m).1
    (by refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> push_cast <;> linarith only [lo, hi, far, y0, x0, my.2, small.2, h.small.2]) (by rw [(rows b m).2]; constructor <;> linarith only [lo, hi, far]) cv near
  exact ⟨k.1.imp fun _ => .imp_right (.imp_right (.imp weak (.imp weak weak))), weak k.2⟩

end Setting
end FormsAsCovers.Summit.Robustness.Covers

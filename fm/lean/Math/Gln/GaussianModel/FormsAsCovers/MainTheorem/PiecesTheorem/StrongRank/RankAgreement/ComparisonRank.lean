import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.SequenceRing

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Strong
open GaussianFoundations.Laurent Grand RamanujanBound Finset Tests.Filtration
open Generic (Part koszul)
variable {K P ι σ : Type} [OpField K] [Limit.Divisors P] {d : ℕ} {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {W : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {Φ : Pole 𝕐.all H}

variable (Φ) in
def Shuts (Z : Part W) : Prop := ∀ (b : Deg H) (w : ℕ) v, Pole.step W b (b + w • Φ.g) (Φ.y ^ w).1 v ∈ Z.row _ → v ∈ Z.row b

theorem Shuts.keeps {Z : Part W} (h : Shuts Φ Z) : (Runs.plain W).Keeps Φ Z := ⟨fun _ _ _ _ _ m => Z.keeps (of_mem ..) m, h⟩

theorem Pole.Inverts.twists (h : Φ.Inverts W) (u : ι → Deg H) : Φ.Inverts (Summit.Strong.Defect.twists W u) := fun b w => by
  rw [← ((Runs.plain W).twists u).step_pow]
  refine Function.Bijective.piMap (f := fun j => Pole.step W (b + u j) (b + w • Φ.g + u j) (Φ.y ^ w).1) fun j => ?_
  rw [add_right_comm]; exact h ..

theorem Pole.Inverts.steady_lift (h : Φ.Inverts W) {κ : Robustness.Ranks.Kind (𝕐.all.deg H)} (unit : ∀ y ∈ κ.unit, Φ.Divides y) (Z : Part W) (k : Shuts Φ Z) :
    Z.IsSteady (𝕐.all.rich H) κ := fun y i a _ => by
  have mem : y.x ∈ 𝕐.all.deg H (a + y.g - a) := by rw [add_sub_cancel_left]; exact y.mem
  obtain ⟨t, one, cancel⟩ := (unit y i).2
  obtain ⟨w, l⟩ := (Φ.late (a := a + y.g) (b := a) (s := t) (by rwa [sub_add_cancel_left])).exists
  refine (Submodule.map_le_iff_le_comap.2 (Z.keeps mem)).antisymm fun v m => ?_
  obtain ⟨x, e⟩ := (h a w).2 (Pole.step W _ _ ((Φ.y ^ w).1 * t) v)
  refine ⟨x, k a w x (e ▸ Z.keeps (of_mem ..) m), (h _ w).1 ?_⟩
  have next := Runs.shift (value_mem mem) (w • Φ.g)
  rw [← of_value mem, ← Pole.step, Pole.step_step (value_mem mem) (Φ.one_mem _ w), ← Subring.mem_center_iff.1 (Φ.y ^ w).2, ← Pole.step_step (Φ.one_mem a w) next, e,
    Pole.step_step l next, Commute.left_comm (Subring.mem_center_iff.1 (Φ.y ^ w).2 _), cancel, mul_one]

theorem Runs.Keeps.home {ρ : Runs σ W} {Z : Part W} (k : ρ.Keeps Φ Z) (h : Φ.Inverts W) (g j n) :
    (ρ.twists (Summit.Strong.Defect.slots g j n)).Keeps Φ (Summit.Strong.Defect.home g j n Z) := ρ.keeps h (Summit.Strong.Defect.home g j n (ρ.lift h k))

variable (𝔹 : Axes (𝕐.all.deg H) d) (good : Part W → Prop) (n : ℕ) (ε : ℝ)

def IsSlim (Y X : Part W) (η m : ℝ) : Prop := ∀ t ∈ Icc 1 n, letI a := t • 𝔹.h
  (koszul 𝔹 (Y.mod X) a ≤ .ofReal η ∧ ε * (ParametrisedFamilies.gauge Kᵐᵒᵖ (Y.row a) (X.row a)).toReal ≤ m) ∧ koszul 𝔹 (Y.mod ⊥) a ≤ .ofReal η ∧ koszul 𝔹 (X.mod ⊥) a ≤ .ofReal η

structure IsMeasure (ν : ℤˣ → Part W → Part W → ℝ) : Prop where
  add (s : ℤˣ) {X Y Z : Part W} : good X → good Y → good Z → X ≤ Y → Y ≤ Z → ν s Z X ≤ ν s Y X + ν s Z Y
  zero (s : ℤˣ) {X : Part W} : good X → ν s X X = 0
  near (s : ℤˣ) {X Y X' Y' : Part W} {η : ℝ} : good X → good Y → good X' → good Y' → X ≤ Y → X' ≤ Y' → X ≤ X' → Y ≤ Y' → 0 ≤ η →
    (∀ t ∈ Icc 1 n, letI gap (Y X : Part W) := (ParametrisedFamilies.gauge Kᵐᵒᵖ (Y.row (t • 𝔹.h)) (X.row _)).toReal; gap Y X + gap Y' X' - 2 * gap Y X' ≤ η) → |ν s Y X - ν s Y' X'| ≤ η
  close {X Y : Part W} {η m : ℝ} : good X → good Y → X ≤ Y → 0 < η → 0 ≤ m → IsSlim 𝔹 n ε Y X η m → |ν 1 Y X + ν (-1) Y X| ≤ η + m

theorem isMeasure_zero : IsMeasure 𝔹 good n ε 0 := by constructor <;> intros <;> simp <;> linarith

variable {𝔹 good n ε} in
theorem IsMeasure.mono {ν N} (k : IsMeasure 𝔹 good n ε ν) (l : n ≤ N) : IsMeasure 𝔹 good N ε ν :=
  ⟨k.add, k.zero, fun s _ _ _ _ _ a b c e f g i j p q => k.near s a b c e f g i j p (q · <| Icc_subset_Icc_right l ·),
    fun a b c e f q => k.close a b c e f (q · <| Icc_subset_Icc_right l ·)⟩

end FormsAsCovers.Summit.Prime.Strong

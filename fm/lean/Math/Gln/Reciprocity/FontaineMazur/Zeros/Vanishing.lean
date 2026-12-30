import Gln.Reciprocity.FontaineMazur.Zeros.Koszul.HighDegreeVanishing
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.Approximation

namespace FontaineMazurTheory.Zeros

open Cover Finset

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {G : Ground Λ} {Q : Form K}
  {ι : Type} [Fintype ι] [DecidableEq ι] {E : ι → ι → Pt K → ℝ} {β : ℝ}

theorem Koszul.exists_pair {r : ℝ} (hr : 0 ≤ r) :
    ∃ B : Bool → Pt K → ℝ, (∀ b, IsTestDivisor (B b) ∧ deg (B b) = r) ∧ B true ⊓ B false = 0 := by
  have : ∀ x : Pt K, ∃ B, (IsTestDivisor B ∧ deg B = r) ∧ ∀ y, B y ≠ 0 → dist y x < 1 := fun x => by
    obtain ⟨B, test, -, one, near⟩ := exists_plateau_ball x one_pos
    have pos : 0 < deg B := test.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x) test.hasCompactSupport
      test.nonneg (by simp [one x (by simp)])
    exact ⟨(r / deg B) • B, ⟨test.smul (by positivity), by rw [deg_smul, div_mul_cancel₀ _ pos.ne']⟩,
      fun y ne => near y (right_ne_zero_of_mul ne)⟩
  choose B hB near using this
  refine ⟨fun b => B (.central (cond b 2 0)), fun _ => hB _, funext fun y => ?_⟩
  have h := fun u ne => (max_lt_iff.1 ((Pt.dist_eq ..).symm.trans_lt (near (.central u) y ne))).1
  have nonneg := fun u => (hB (.central u)).1.apply_nonneg y
  simp only [Pt.central_u, abs_lt] at h
  simp only [Pi.inf_apply, Pi.zero_apply, cond_true, cond_false]
  have := And.intro (And.intro (h 0) (h 2)) (And.intro (nonneg 0) (nonneg 2))
  clear * - this
  grind

theorem Curves.rank_nonneg (C : Curves G Q ι) (hE : Edges Q β E) (χ : Euler Q E) {X J : Finset ι} {o : ι} {α w : ℝ}
    (apart : Disjoint X J) (spare : o ∉ X ∪ J) (empty : ∀ j ∈ J, ∀ l ∈ J, E j l = 0) (w_nonneg : 0 ≤ w) (w_le : w ≤ β)
    (deg_le : ∀ j ∈ J, ∀ i ∈ X, deg (E j i) ≤ w) (large : 2 * #X * β < α) (small : α + 4 * (#X + #J) * β < 1) :
    0 ≤ (-1) ^ #J * χ.rank (X ∪ J) fun l => if l ∈ X then #J * w + α else 0 := by
  obtain ⟨c⟩ := Koszul.nonempty_coords (Finset (ι × Bool)) G o
  have nonneg : ∀ l, 0 ≤ (1 - if l ∈ X then #J * w + α else 0) / 2 := fun l => by
    have := hE.pos
    split_ifs
    · linarith [show 0 ≤ #X * β by positivity, show 0 ≤ #J * β by positivity, show #J * w ≤ #J * β by gcongr]
    · norm_num
  choose B hB disjoint using fun l => Koszul.exists_pair (K := K) (nonneg l)
  let S : Koszul.Setting G Q ι := ⟨C, E, β, hE, χ, o, c, fun a => B a.1 a.2, fun l => (1 - if l ∈ X then #J * w + α else 0) / 2,
    fun _ => (hB ..).1, fun _ => (hB ..).2, disjoint⟩
  exact Koszul.Setting.Bipartite.rank_nonneg (S := S)
    ⟨apart, spare, empty, w_nonneg, w_le, deg_le, large, small, fun _ => mul_div_cancel₀ _ two_ne_zero⟩

end FontaineMazurTheory.Zeros

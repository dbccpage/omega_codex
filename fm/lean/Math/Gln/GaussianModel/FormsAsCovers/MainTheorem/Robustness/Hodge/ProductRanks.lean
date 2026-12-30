import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.ComplexSlices
import Gln.GaussianModel.FormsAsCovers.Boundary.HodgeClass.Main

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Hodge
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large RamanujanBound.Lines Grand.GradedComplexes FormsAsCovers.Bound.Layers Finset FormsAsCovers.Boundary.Hodge
open Transport (Same switch)
open FormsAsCovers.Tests.Mods (row row_nonneg)
open scoped ENNReal

theorem exists_image {D D' : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [IsTriangulated D] [Category D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
    [IsTriangulated D'] {σ : Stability D} {τ : Stability D'} {A B : D} {θ : ℝ} {U : D ⥤ D'} [U.CommShift ℤ] [U.IsTriangulated]
    (turn : σ.Turns τ.toSlicing U.obj (1 / 80)) (f : A ⟶ B) (x : σ.Between θ (θ + π / 4) A) (y : σ.above (θ - π / 8) B) :
    ∃ (I L : D) (p : A ⟶ I) (q : I ⟶ L) (i : I ⟶ B), p ≫ i = f ∧ IsTri p q ∧ σ.Between (θ - π / 8) (θ + π / 4) I ∧ σ.below (θ - 3 * π / 8) L ∧
      (∃ φ C, IsExt A B C ∧ L = σ.lo φ C) ∧ τ.mass (U.obj I) ≤ 6 * rankAt τ (θ - 3 * π / 8) (U.map f) := by
  have := two_le_pi
  obtain ⟨C, g, t⟩ := IsTri.cone f
  obtain ⟨I, p, i, rfl, bi, t₁, q, s₁⟩ := σ.exists_image (θ := θ - 3 * π / 8 - 1 / 80) t x.2.mono y.mono
  obtain ⟨J, p', j, rfl, -, t₂, q', s₂⟩ := σ.exists_image (θ := θ - 3 * π / 8 + 1 / 80) t₁ bi.2.mono y.mono
  have bi := s₁.isExt.below₂ x.2 (σ.below_lo ..).mono
  have bj := s₂.isExt.below₂ bi (σ.below_lo ..).mono
  have mi := mass_le_rk (σ := τ) (θ := θ - 3 * π / 8 + π / 2) ⟨(turn.above (t₁.isExt.above₁ y (σ.above_hi ..))).mono, (turn.below bi).mono⟩
  have mj := mass_le_rk (σ := τ) (θ := θ - 3 * π / 8 + π / 2) ⟨(turn.above (t₂.isExt.above₁ y (σ.above_hi ..))).mono, (turn.below bj).mono⟩
  have edge {φ} := rk_le_edge (σ := τ) (a := θ - 3 * π / 8) (θ := φ) (X := U.obj (σ.lo (θ - 3 * π / 8 + 1 / 80) (σ.hi (θ - 3 * π / 8 - 1 / 80) C)))
    ⟨(turn.above ((σ.above_hi ..).lo _)).mono, (turn.below (σ.below_lo ..)).mono⟩
  have e₁ := edge (φ := θ - 3 * π / 8 - π / 2) (by simp; linarith)
  have e₂ := edge (φ := θ - 3 * π / 8 + π / 2) (by simp; linarith)
  have ghost {A B C : D} {f : A ⟶ B} {g : B ⟶ C} (t : IsTri f g) (a) : τ.rk (a + π / 2) (U.obj B) ≤ τ.rk (a + π / 2) (U.obj C) + rankAt τ a (U.map f) := by
    have x := rankAt_ghost τ a (t.map U) (𝟙 _) (𝟙 _)
    have y := rankAt_comp_le τ a (U.map g) (𝟙 _)
    simp only [Category.id_comp, Category.comp_id, rankAt_id] at x y; linarith
  have r₁ := ghost s₁ (θ - 3 * π / 8)
  rw [τ.rk_of_below (turn.below (σ.below_lo ..))] at r₁
  have r₂ := rank_le_mono (σ := τ) (a := θ - 3 * π / 8) (s₂.map U) (U.map p)
  have r₃ := rank_le_mono (σ := τ) (a := θ - 3 * π / 8) (t₂.map U) (U.map p ≫ U.map p')
  rw [τ.rk_of_above (turn.above (σ.above_hi ..)), Category.assoc] at r₃
  refine ⟨I, _, p, q, _, rfl, s₁, ⟨t₁.isExt.above₁ y (σ.above_hi ..), bi⟩, (σ.below_lo ..).mono, ⟨_, _, t.isExt, rfl⟩, ?_⟩
  simp only [U.map_comp]
  linarith [τ.rk_le₂ (s₂.isExt.map U) (θ - 3 * π / 8 + π / 2), τ.isNorm.le₃ (s₂.isExt.map U), τ.mass_nonneg (U.obj I), τ.mass_nonneg (U.obj J)]

variable (r : ℕ) [NeZero r]

def factors : ℕ := (exists_ghost (scale r) rfl).choose

def reach : ℕ := (scale r).b₁.toNat

def ghostCostConstant : ℕ := (exists_ghost (scale r) rfl).choose_spec.choose * (#(box r 0) * (exists_hrank_up_le r).choose) * 4

variable {r} {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {𝔸 : Axes 𝒜 r} (𝔸' : Axes 𝒜 r) [Same 𝔸 𝔸'] {R : Type} [Ring R] [BigLength R] {d y : Form 𝒜}

variable (y) in
def rankRow (M : 𝔸.Mod R) (a : G) : ℝ := (∑' j, hrank (M.obj.times y.cen y.g) a j).toReal

omit [NeZero r] in
theorem rankRow_le (dvd : d ∣ y) (M : 𝔸.Mod R) (a) : rankRow y M a ≤ row M (a + d.g) :=
  ENNReal.toReal_le_of_le_ofReal row_nonneg ((ENNReal.tsum_le_tsum fun _ => hrank_le_of_dvd dvd ..).trans (Transport.ofReal_row ..).ge)

omit [NeZero r] in
theorem ofReal_rankRow (M : 𝔸.Mod R) (a) : .ofReal (rankRow y M a) = ∑' j, hrank (M.obj.times y.cen y.g) a j :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((ENNReal.tsum_le_tsum fun _ => hrank_le_src ..).trans (Transport.ofReal_row M a).ge))

theorem sum_ranks_le (y : Form 𝒜) (J : Finset ℤ) (M : 𝔸.Mod R) :
    ∑ j ∈ J, rankAt ((scale r).lines R) (j * (π / 4) - 3 * π / 8) ((sight 𝔸').map (mulBy (y ^ factors r) M)) ≤
      ghostCostConstant r * ∑ k ∈ range (factors r), ∑ n ∈ range (reach r + 1), rankRow y M (n • 𝔸'.h + k • y.g) := by
  have zero : (scale r).b₀ = 0 := rfl
  let c := #(box r 0) * (exists_hrank_up_le r).choose
  have each (j : ℤ) := (exists_ghost (scale r) rfl).choose_spec.choose_spec (fun k => (sight 𝔸').map (mulBy (y ^ k) M))
    (fun k j => c * ∑ n ∈ range (reach r + 1), hrank (M.obj.times y.cen y.g) (n • 𝔸'.h + k • y.g) j) (fun k => by
      obtain ⟨e, h⟩ := exists_times_mul (y ^ k) y M.obj
      rw [pow_succ]
      refine ⟨(sight 𝔸').map (ObjectProperty.homMk ((𝔸.twist R _).map (M.obj.times y.cen y.g) ≫ e.hom)), ?_, fun j => ?_⟩
      · rw [← Functor.map_comp]; exact congrArg _ (ObjectProperty.hom_ext _ (h.trans (Category.assoc ..)).symm)
      rw [Nat.cast_mul, mul_assoc, ← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun a m => (hrank_U_le (𝔸 := 𝔸') (scale r) _ (.inl zero.symm) m j).trans (mul_le_mul_right ?_ _)
      rw [Int.Icc_eq_finset_map, sum_map]
      refine (sum_le_sum fun n m => ?_).trans (sum_le_sum_of_subset (range_mono (by unfold reach; omega)))
      refine (Same.hrank_large (𝔸 := 𝔸) ..).trans_le <| ((hrank_comp_le_left ..).trans_eq (hrank_twist ..)).trans_eq ?_
      simp [zero]) (j * (π / 4) - 3 * π / 8) (j / 4) <| by
      have a : (4 * (j / 4 : ℤ) : ℝ) ≤ j := mod_cast (by omega)
      have b : (j : ℝ) ≤ 4 * (j / 4 : ℤ) + 3 := mod_cast (by omega)
      rw [abs_le]; constructor <;> nlinarith [pi_pos]
  have p {a} : 0 ≤ rankRow y M a := ENNReal.toReal_nonneg
  have z : 0 ≤ ∑ k ∈ range (factors r), ∑ n ∈ range (reach r + 1), rankRow y M (n • 𝔸'.h + k • y.g) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => p
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_sum_of_nonneg fun _ _ => rankAt_nonneg .., ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun _ _ => sum_nonneg fun _ _ => p]
  refine (sum_le_sum fun j _ => each j).trans ?_
  rw [ghostCostConstant, Nat.cast_mul (_ * c), Nat.cast_mul _ c]
  simp only [← mul_sum, mul_assoc]
  rw [sum_comm, mul_sum _ _ ((4 : ℕ) : ℝ≥0∞)]
  refine mul_le_mul_right (mul_le_mul_right (sum_le_sum fun k _ => ?_) _) _
  rw [sum_comm, ENNReal.ofReal_sum_of_nonneg fun _ _ => p, mul_sum]
  refine sum_le_sum fun n _ => le_trans (le_of_eq (sum_congr rfl fun j _ => congrArg _ (by unfold factors; ring))) ((sum_quarter _ J (factors r - k - 2)).trans ?_)
  exact mul_le_mul_right (ofReal_rankRow ..).ge _

end FormsAsCovers.Summit.Robustness.Hodge

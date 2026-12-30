import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.JensenOnMostLines
import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.HahnBanach

noncomputable section
namespace RankTwoForms.Integers.Jensen
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Filter Topology Lattices Congruence MeasureTheory
open Congruence.Rows (Small line neighbour marked)

variable {p : RayPrime}

theorem cong_zero {a b : Fld} : Cong p 0 a b ↔ p.abv (a - b) < 1 := by simp [Cong]

theorem exists_row_values {ρ Λ} {A : Finset G} {β W : G → ℝ} {D ϵ : ℝ} (large : 16 ≤ (p : ℝ)) (D0 : 0 ≤ D) (pos : 0 < ϵ)
    (good : ∀ g ∈ A, g ∈ line ρ Λ ∧ Affine p g ∧ β g < 1) (half : (#(line ρ Λ) : ℝ) < 2 * #A)
    (even : ∀ c, p.abv c ≤ 1 → #(Rows.disc p 2 ρ Λ c) ≤ (#(line ρ Λ) / p ^ 2 : ℝ))
    (h : ∀ μ μ' Ω, Spread p β ρ Λ A μ → Spread p β ρ Λ A μ' → Oscillation p A A μ μ' Ω → Ω ≤ 1 → ∑ g ∈ A, μ' g * W g - ∑ g ∈ A, μ g * W g ≤ D * Ω + ϵ) :
    ∃ u : Lattices.Lat → ℝ, ∑ g ∈ A, max 0 (W g - u (neighbour p g)) < (D * (1 + 16 / p) + 2 * ϵ * p ^ 2) * #(line ρ Λ) / p ^ 2 ∧
      ∑ g ∈ A, max 0 (u (neighbour p g) - W g) < (D * (1 + 16 / p) + 2 * ϵ * p ^ 2) * #(line ρ Λ) / p ^ 2 := by
  classical
  have le : (#A : ℝ) ≤ #(line ρ Λ) := mod_cast card_le_card fun g m => (good g m).1
  have A0 : (0 : ℝ) < #A := by linarith
  have n0 := A0.trans_le le
  have p0 : (0 : ℝ) < p := by linarith
  simp only [← sum_coe_sort A]
  refine exists_of_dual (fun g : A => neighbour p g) _ (D := (D * (1 + 16 / p) + 1 * ϵ * p ^ 2) * #(line ρ Λ) / p ^ 2) (by positivity) (by gcongr; simp)
    fun ν b ⟨b0, b1⟩ mem zero => ?_
  obtain ⟨ν, rfl⟩ : ∃ f : G → ℝ, (fun g : A => f g) = ν := Subtype.val_injective.surjective_comp_right ν
  replace mem (g) (m : g ∈ A) : 0 ≤ ν g + b ∧ ν g + b ≤ 1 := mem ⟨g, m⟩
  replace zero (x) : ∑ g ∈ A with neighbour p g = x, ν g = 0 := by rw [sum_filter, ← sum_coe_sort, ← sum_filter]; exact zero x
  have total : ∑ g ∈ A, ν g = 0 := by rw [← sum_fiberwise_of_maps_to fun _ => mem_image_of_mem (neighbour p)]; simp [zero]
  have two : (2 / #A : ℝ) ≤ 4 / #(line ρ Λ) := by rw [div_le_div_iff₀ A0 n0]; linarith
  have := h (fun _ => 1 / #A) (fun g => (1 + ν g) / #A) (#(line ρ Λ) / p ^ 2 / #A + 16 / p ^ 3)
    ⟨good, by simp, fun _ _ => le_trans (by gcongr; simp) two, by simp [A0.ne']⟩
    ⟨good, fun g m => div_nonneg (by linarith [mem g m]) A0.le, fun g m => le_trans (by gcongr; linarith [mem g m]) two, by
      simp [← sum_div, sum_add_distrib, total, -card_eq_zero, -Nat.cast_eq_zero, A0.ne']⟩
    ⟨2, fun i => i * (#(line ρ Λ) / p ^ 2 / #A), by simp [sum_range_succ], fun i lt => ?_⟩
    (by grw [half, div_right_comm, mul_div_cancel_right₀ _ A0.ne', ← large]; norm_num)
  · simp only [div_mul_eq_mul_div, ← sum_div, ← sub_div, add_mul (1 : ℝ), sum_add_distrib, add_sub_cancel_left, div_le_iff₀ A0] at this
    grw [sum_coe_sort A fun g => ν g * W g, this]; field_simp; linear_combination (16 * D + p ^ 3 * ϵ) * le
  simp only [← sum_div, ← sub_div, sum_add_distrib, add_sub_cancel_left]
  interval_cases i
  · refine ⟨0, fun c _ => ?_⟩
    obtain e | ⟨g, m⟩ := {g ∈ A | Cong p 0 c (Rows.slope g)}.eq_empty_or_nonempty; simp [e]
    obtain ⟨m, k⟩ := mem_filter.1 m
    rw [filter_congr (q := (neighbour p · = neighbour p g)) fun g' m' => ?_, zero]; simp
    rw [Rows.neighbour_eq_iff p ((Rows.mem_line.1 (good g' m').1).2.trans (Rows.mem_line.1 (good g m).1).2.symm) (good g m).2.1, ← cong_zero, k.iff]
    exact ⟨(⟨(good g' m').2.1, ·.symm⟩), (·.2.symm)⟩
  refine ⟨-b * (#(line ρ Λ) / p ^ 2) / #A, fun c int => ?_⟩
  have card := (Nat.cast_le.2 (card_le_card (filter_subset_disc (fun g m => (good g m).imp_right (·.1)) 1 c))).trans (even c int)
  have lo := sum_le_sum (s := {g ∈ A | Cong p 1 c (Rows.slope g)}) fun g m => (mem g (mem_filter.1 m).1).1
  have hi := sum_le_sum (s := {g ∈ A | Cong p 1 c (Rows.slope g)}) fun g m => (mem g (mem_filter.1 m).1).2
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at lo hi
  rw [← sub_div, Nat.cast_one, one_mul]
  exact ⟨div_nonneg (by nlinarith) A0.le, by gcongr; nlinarith⟩

variable {K : Lin} [Tensor K] [ValuedField K]

theorem exists_family {θ v : ℝ} {S σ} (L : Rows.Varying K p θ v) (Λ : Lattices.Lat) (pos : 0 ≤ θ) (off : ∀ b i, Lies Sᶜ (ValuedField.move σ (L.term b (neighbourLattice₂ p Λ (some i))))) :
    ∃ M, Family p 2 S (v + p * θ) Rows.slope M ∧ ∀ g : G, ↑g = Λ → Affine p g → M g = ValuedField.move σ (L.value g) := by
  have first (b) : Potential p 2 v fun a => ∑ c ∈ L.roots, L.mass b c * Rows.close p a c :=
    ⟨Fld, L.roots, id, L.mass b, fun _ => 2, 0, fun c m => ⟨L.integral c m, L.nonneg .., le_rfl⟩, L.sum_le b, by simp [close, Rows.close, sum_range_succ, Cong, -sum_boole]⟩
  have last (i : Fin p) : Potential p 2 (p * θ) fun a => ∑ k ∈ univ.erase i, θ * close p 1 a k.1 :=
    ⟨Fin p, univ.erase i, (·.1), fun _ => θ, fun _ => 1, 0, fun _ _ => ⟨Rows.abv_natCast_le p _, pos, one_le_two⟩,
      by rw [sum_const, nsmul_eq_mul]; gcongr; simp, fun _ => (zero_add _).symm⟩
  have v0 : 0 ≤ v + p * θ := add_nonneg ((sum_nonneg fun _ _ => L.nonneg ..).trans (L.sum_le true)) (by positivity)
  refine ⟨_, .finsetSup (s := univ) (fun b _ => .finsetSup (s := univ) (fun i _ => .base ((first b).add (last i)) (off b i)) v0) v0, ?_⟩
  rintro g rfl aff
  obtain ⟨_ | i, e⟩ := Rows.exists_index_eq_neighbour p g; exact (aff ((Rows.neighbour_eq_none p).1 e.symm)).elim
  have near := cong_zero.2 ((Rows.neighbour_eq_some p).1 e.symm).2
  have one (k : Fin p) : close p 1 (Rows.slope g) k.1 = if i = k then 1 else 0 := by
    rw [close, sum_range_one]
    refine if_congr ⟨fun h => Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.modEq_iff_dvd.2 (Padic.norm_intCast_lt_one_iff.1 ?_)) i.2 k.2), (· ▸ near)⟩ rfl rfl
    simpa [p.abv_apply] using cong_zero.1 (h.symm.trans near)
  rw [Rows.Varying.value, Hom.map_finsetSup, ← e]
  refine sup_congr rfl fun b _ => ?_
  simp only [one, mul_boole, sum_ite_eq, mem_erase, mem_univ, and_true, ← twist_twist, ← move_twist]
  refine le_antisymm (Finset.sup_le fun k _ => ?_) (le_sup_of_le (mem_univ i) (by simp))
  rw [move_le_move_iff, twist_le_twist_iff]; split
  exacts [(twist_le_twist le_rfl (L.le ..)).trans (L.ge ..), by simp_all]

theorem measurableSet_affine (p : RayPrime) : MeasurableSet {g | Affine p g} := measurableSet_setOfPred.2 (measurable_coord fun γ => γ 1 1 ∉ p.asIdeal)

@[fun_prop] theorem measurable_affine {p} {f f' : G → ℝ} (m : Measurable f) (m' : Measurable f') : Measurable fun g => if Affine p g then f g else f' g :=
  .ite (measurableSet_affine p) m m'

variable (p) in
theorem eventually_affine : ∀ᶠ ρ in atTop, Small ρ (1 / p) fun g => if Affine p g then 0 else 1 := by
  classical
  have p0 : (0 : ℝ) < p := mod_cast p.2.pos
  have pos : (0 : ℝ) < 1 / (2 * p * (p + 1)) := by positivity
  obtain ⟨s, alt⟩ := Rows.exists_altitude pos
  filter_upwards [Rows.eventually_card_neighbour_proportion p s pos, Rows.eventually_card_line s 1, eventually_ge_atTop 1] with ρ card one large
  have small := ((alt ρ large).add (.const (η := 1 / (2 * p * (p + 1)) + 1 / (p + 1)) ρ (by positivity))).mono (η' := 1 / p) (le_of_eq (by field))
  refine ⟨by fun_prop, by fun_prop, fun _ => by positivity,
    (Rows.integral_le_of_lines (fun Λ => ?_) (Rows.integrable_marked _ _) (Rows.integrable_marked _ _ small.measurable small.bdd)).trans small.le⟩
  conv_rhs => rw [sum_congr rfl fun g m => by rw [(Rows.mem_line.1 m).2]]
  split <;> rename_i low
  · have := (abs_le.1 (card Λ low none)).2
    rw [sub_le_iff_le_add, div_le_iff₀' (one_pos.trans_le (one Λ low)),
      filter_congr fun g m => (Rows.mem_line.1 m).2 ▸ Rows.neighbour_eq_none p (g := g)] at this
    simpa [Affine, mul_add] using this
  exact sum_le_sum fun _ _ => le_add_of_le_of_nonneg (by split <;> simp) (by positivity)

end RankTwoForms.Integers.Jensen

import Gln.GaussianModel.Ramanujan.FormalSchemes.SectionCount.Main
import Gln.GaussianModel.Ramanujan.FormalSchemes.Germs

namespace RamanujanBound.Formal.Space.Frame
open TopologicalSpace
variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed k] {𝔛 : Space k p} (F : 𝔛.Frame) (x : 𝔛.Z)

theorem pow_mem (n : ℕ) : F.s ^ n ∈ 𝔛.deg ⊤ (n * F.e) := by simpa using SetLike.pow_mem_graded n F.s_mem

def affine : Subalgebra k 𝔛.Series where
  carrier := {φ | ∃ n : ℕ, ∃ f ∈ 𝔛.deg ⊤ (n * F.e), 𝔛.taylor x f = 𝔛.taylor x F.s ^ n * φ}
  mul_mem' := fun ⟨m, f, hf, a⟩ ⟨n, g, hg, b⟩ =>
    ⟨m + n, f * g, by simpa [add_mul] using SetLike.mul_mem_graded hf hg, by rw [map_mul, a, b]; ring⟩
  add_mem' := fun ⟨m, f, hf, a⟩ ⟨n, g, hg, b⟩ => ⟨m + n, f * F.s ^ n + F.s ^ m * g,
    by simpa [add_mul] using add_mem (SetLike.mul_mem_graded hf (F.pow_mem n)) (SetLike.mul_mem_graded (F.pow_mem m) hg),
    by simp only [map_add, map_mul, map_pow, a, b]; ring⟩
  algebraMap_mem' c := ⟨0, algebraMap k _ c, by simpa using SetLike.algebraMap_mem_graded (𝔛.deg ⊤) c, by simp⟩

theorem exists_global {n : ℤ} {f : 𝔛.O ⊤} (hf : f ∈ 𝔛.deg ⊤ (p * n)) :
    ∃ g : (Fin 𝔛.d → Fin p) → 𝔛.O ⊤, (∀ α, g α ∈ 𝔛.deg ⊤ (n + F.m * F.e)) ∧ ∀ z, 𝔛.taylor z F.s ^ (p * (F.m + 𝔛.d)) * 𝔛.taylor z f =
      ∑ α, 𝔛.taylor z (g α) ^ p * 𝔛.taylor z (∏ i, F.y i ^ (α i : ℕ) * F.s ^ (p - α i)) := by
  choose G hG e using fun x => F.span (x := x) (IsGerm.taylor hf)
  have (α) (x) : 𝔛.IsGerm (n + F.m * F.e) x fun z => G z α z := (hG x α).congr <| (e x).mono fun z h => by
    refine sub_eq_zero.1 (congrFun (F.independent z (fun α => G x α z - G z α z) ?_) α)
    simp only [sub_pow_char, sub_mul, Finset.sum_sub_distrib, ← h, ← (e z).self_of_nhds, sub_self]
  choose g hg eg using fun α => 𝔛.exists_taylor_eq (this α)
  exact ⟨g, hg, fun z => by simp only [eg, (e z).self_of_nhds]⟩

noncomputable def coord (i : Fin 𝔛.d) : 𝔛.Series := (𝔛.taylor x F.s)⁻¹ * 𝔛.taylor x (F.y i)

noncomputable def part (n : ℕ) : Submodule k 𝔛.Series :=
  ((𝔛.deg ⊤ (n * F.e)).map (𝔛.taylor x).toLinearMap).comap (LinearMap.mulLeft k (𝔛.taylor x F.s ^ n))

theorem mem_part {n : ℕ} {φ : 𝔛.Series} : φ ∈ F.part x n ↔ ∃ f ∈ 𝔛.deg ⊤ (n * F.e), 𝔛.taylor x f = 𝔛.taylor x F.s ^ n * φ := .rfl

theorem part_mono : Monotone (F.part x) := monotone_nat_of_le_succ fun n φ h => by
  obtain ⟨f, hf, e⟩ := (F.mem_part x).1 h
  exact (F.mem_part x).2 ⟨f * F.s, by simpa [add_mul] using SetLike.mul_mem_graded hf F.s_mem, by rw [map_mul, e]; ring⟩

variable {x} (h : 𝔛.ev (Opens.mem_top x) F.s ≠ 0)
include h

theorem mul_inv : 𝔛.taylor x F.s * (𝔛.taylor x F.s)⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (by simpa)

theorem isUnit : IsUnit (𝔛.taylor x F.s) := .of_mul_eq_one _ (F.mul_inv h)

theorem taylor_y (i : Fin 𝔛.d) : 𝔛.taylor x (F.y i) = 𝔛.taylor x F.s * F.coord x i := by rw [coord, ← mul_assoc, F.mul_inv h, one_mul]

theorem coord_mem (i : Fin 𝔛.d) : F.coord x i ∈ F.part x 1 := (F.mem_part x).2 ⟨F.y i, by simpa using F.y_mem i, by rw [F.taylor_y h, pow_one]⟩

theorem sum_monomial (φ : (Fin 𝔛.d → Fin p) → 𝔛.Series) : ∑ α, φ α ^ p * 𝔛.taylor x (∏ i, F.y i ^ (α i : ℕ) * F.s ^ (p - α i)) =
    𝔛.taylor x F.s ^ (p * 𝔛.d) * ∑ α, φ α ^ p * ∏ i, F.coord x i ^ (α i : ℕ) := by
  have (i) (a : Fin p) : 𝔛.taylor x (F.y i ^ (a : ℕ) * F.s ^ (p - a)) = 𝔛.taylor x F.s ^ p * F.coord x i ^ (a : ℕ) := by
    rw [map_mul, map_pow, map_pow, F.taylor_y h, mul_pow, mul_right_comm, pow_mul_pow_sub _ a.2.le]
  simp only [map_prod, this, Finset.mul_sum]
  simp [Finset.prod_mul_distrib, pow_mul, mul_left_comm]

theorem sum_eq {n : ℕ} {φ : 𝔛.Series} {G : (Fin 𝔛.d → Fin p) → 𝔛.Series}
    (e : 𝔛.taylor x F.s ^ (p * (F.m + 𝔛.d)) * (𝔛.taylor x F.s ^ (p * n) * φ) =
      ∑ α, G α ^ p * 𝔛.taylor x (∏ i, F.y i ^ (α i : ℕ) * F.s ^ (p - α i))) :
    ∃ ψ : _ → 𝔛.Series, (∀ α, G α = 𝔛.taylor x F.s ^ (n + F.m) * ψ α) ∧ ∑ α, ψ α ^ p * ∏ i, F.coord x i ^ (α i : ℕ) = φ := by
  choose ψ hψ using fun α => ((F.isUnit h).pow (n + F.m)).dvd (a := G α)
  refine ⟨ψ, hψ, ((F.isUnit h).pow (p * (F.m + 𝔛.d + n))).mul_left_cancel ?_⟩
  simp only [F.sum_monomial h] at e
  simp only [hψ, mul_pow, mul_assoc, ← Finset.mul_sum] at e
  linear_combination -e

theorem exists_sum {n : ℕ} {φ : 𝔛.Series} (m : φ ∈ F.part x (p * n)) :
    ∃ ψ : (Fin 𝔛.d → Fin p) → 𝔛.Series, (∀ α, ψ α ∈ F.part x (n + F.m)) ∧ ∑ α, ψ α ^ p * ∏ i, F.coord x i ^ (α i : ℕ) = φ := by
  obtain ⟨f, hf, e⟩ := (F.mem_part x).1 m
  obtain ⟨g, hg, E⟩ := F.exists_global (n := n * F.e) (f := f) (by simpa [mul_assoc] using hf)
  obtain ⟨ψ, hψ, E⟩ := F.sum_eq h (e ▸ E x)
  exact ⟨ψ, fun α => ⟨g α, by simpa [add_mul] using hg α, hψ α⟩, E⟩

theorem affine_le {B : Subalgebra k 𝔛.Series} (le : F.part x (2 * F.m + 2) ≤ B.toSubmodule) : F.affine x ≤ B := by
  rintro φ ⟨n, m : φ ∈ F.part x n⟩
  induction n using Nat.strong_induction_on generalizing φ with | _ n ih => ?_
  by_cases l : n ≤ 2 * F.m + 2
  · exact le (F.part_mono x l m)
  have := Nat.mul_le_mul_right (n / 2 + 1) (Fact.out : p.Prime).two_le
  obtain ⟨ψ, hψ, rfl⟩ := F.exists_sum h (n := n / 2 + 1) (F.part_mono x (by omega) m)
  exact sum_mem fun α _ => mul_mem (_root_.pow_mem (ih _ (by omega) (hψ α)) _) <|
    prod_mem fun i _ => B.pow_mem (le (F.part_mono x (by omega) (F.coord_mem h i))) _

theorem affine_fg [IsLocallyFinite k p] : (F.affine x).FG := by
  obtain ⟨S, hS⟩ : (F.part x (2 * F.m + 2)).FG :=
    Submodule.fg_of_fg_map_injective (LinearMap.mulLeft k _) ((F.isUnit h).pow (2 * F.m + 2)).mul_right_injective <|
      ((Submodule.fg_iff_finiteDimensional _).2 inferInstance).of_le (Submodule.map_comap_le ..)
  exact ⟨S, le_antisymm (Algebra.adjoin_le fun φ m => ⟨_, hS.le (Submodule.subset_span m)⟩) (F.affine_le h (hS ▸ Algebra.span_le_adjoin ..))⟩

theorem exists_isPBasis : ∃ y : Fin 𝔛.d → F.affine x, IsPBasis p y := by
  refine ⟨fun i => ⟨F.coord x i, 1, F.coord_mem h i⟩, fun φ ψ e => ?_, fun ⟨φ, n, m⟩ => ?_⟩
  · replace e := congrArg (F.affine x).val e
    simp only [map_sum, map_mul, map_pow, map_prod] at e
    refine funext fun α => Subtype.ext <| sub_eq_zero.1 (congrFun (F.independent x (fun α => φ α - ψ α) ?_) α)
    rw [F.sum_monomial h]
    simp only [sub_pow_char, sub_mul, Finset.sum_sub_distrib]
    exact mul_eq_zero_of_right _ (sub_eq_zero.2 e)
  · obtain ⟨ψ, hψ, e⟩ := F.exists_sum h (n := n) (F.part_mono x (Nat.le_mul_of_pos_left _ (Fact.out : p.Prime).pos) m)
    exact ⟨fun α => ⟨ψ α, _, hψ α⟩, Subtype.ext (by simpa using e)⟩

open IsLocalRing in
theorem dense (φ : 𝔛.Series) (N : ℕ) : ∃ ψ ∈ F.affine x, ψ - φ ∈ maximalIdeal _ ^ (N + 1) := by
  induction N generalizing φ with
  | zero => exact ⟨_, algebraMap_mem _ φ.constantCoeff, by simp [MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.algebraMap_apply]⟩
  | succ N ih =>
    obtain ⟨f, e⟩ := (𝔛.isTaylor (𝔛.isChart_chart x) (𝔛.mem_chart x)).dense φ (N + 2)
    classical
    obtain ⟨G, -, E⟩ := F.span (n := 0) (x := x) (F := fun z => if h : z ∈ 𝔛.chart x then 𝔛.series h f else 0)
      ⟨_, 𝔛.mem_chart x, f, by simp, fun _ h => by simp [h]⟩
    obtain ⟨ψ, -, E⟩ := F.sum_eq h (n := 0) (φ := 𝔛.series (𝔛.mem_chart x) f) (G := (G · x)) (.trans (by simp [𝔛.mem_chart]) E.self_of_nhds)
    choose χ m hχ using ih
    refine ⟨∑ α, χ (ψ α) ^ p * ∏ i, F.coord x i ^ (α i : ℕ), sum_mem fun α _ => mul_mem (Subalgebra.pow_mem _ (m _) _) <|
      prod_mem fun i _ => (F.affine x).pow_mem ⟨1, F.coord_mem h i⟩ _, ?_⟩
    rw [← sub_add_sub_cancel _ (𝔛.series (𝔛.mem_chart x) f)]
    refine add_mem ?_ e
    simp only [← E, ← Finset.sum_sub_distrib, ← sub_mul, ← sub_pow_char]
    refine sum_mem fun α _ => Ideal.mul_mem_right _ _ <| Ideal.pow_le_pow_right (n := (N + 1) * p) ?_ ?_
    · nlinarith [(Fact.out : p.Prime).two_le]
    · rw [pow_mul]
      exact Ideal.pow_mem_pow (hχ _) _

end RamanujanBound.Formal.Space.Frame

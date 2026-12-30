import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.Defs
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.VarietyTheory

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Hodge.Variety
open scoped NNReal

variable {F : Lin} [Tensor F] {k : SubField F} {a b : Letters F} {X Y : Sys F} {s s' : ℝ} {t : ℝ≥0}

theorem asSystem_eq (x : X.Over k ⊤) : asSystem k X = ⟨X, x⟩ := dite_eq_left x

namespace Letters

@[simp] theorem power_single : power k (.single X t) s = asSystem k X ^ ⌊s * t⌋₊ := Finsupp.prod_single_index (by simp)

theorem power_smul : power k (t • a) s = a.power k (s * t) := by
  simp only [power]; rw [Finsupp.prod_of_support_subset _ Finsupp.support_smul _ (by simp)]; simp [Finsupp.prod, mul_assoc]

theorem power_eq {u : Finset (Sys F)} (l : a.support ⊆ u) : a.power k s = ∏ X ∈ u, asSystem k X ^ ⌊s * a X⌋₊ :=
  Finsupp.prod_of_support_subset _ l _ (by simp)

theorem power_of_nonpos (h : s ≤ 0) : a.power k s = 1 :=
  Finset.prod_eq_one fun X _ => by simp [Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h (a X).coe_nonneg)]

theorem power_mul_dvd : a.power k s * b.power k s ∣ power k (a + b) s := by
  obtain h | h := le_total s 0
  · simp [power_of_nonpos h]
  rw [power_eq (Finsupp.support_mono (le_self_add : a ≤ a + b)), power_eq (Finsupp.support_mono (le_add_self : b ≤ a + b)), ← Finset.prod_mul_distrib]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun X _ => pow_add (asSystem k X) .. ▸ pow_dvd_pow _ (Nat.le_floor ?_)
  simpa [mul_add] using add_le_add (Nat.floor_le (a := s * a X) (by positivity)) (Nat.floor_le (a := s * b X) (by positivity))

theorem power_dvd (l : a ≤ b) : a.power k s ∣ b.power k s := add_tsub_cancel_of_le l ▸ (Dvd.intro _ rfl).trans power_mul_dvd

theorem power_dvd_of_le (l : s ≤ s') : a.power k s ∣ a.power k s' := Finset.prod_dvd_prod_of_dvd _ _ fun X _ => pow_dvd_pow _ (by gcongr)

theorem power_split (x : X.Over k ⊤) (y : Y.Over k ⊤) (p : t ≠ 0) :
    power k (a + .single (X * Y) t) (s - (t : ℝ)⁻¹) ∣ power k (a + .single X t + .single Y t) s := by
  classical
  have e : asSystem k X * asSystem k Y = asSystem k (X * Y) := by rw [asSystem_eq x, asSystem_eq y, asSystem_eq (x.mul y)]; rfl
  refine .trans ?_ ((mul_dvd_mul_right power_mul_dvd _).trans power_mul_dvd)
  rw [power_single, power_single, mul_assoc, ← mul_pow, e]
  generalize X * Y = Z
  rw [power, power, ← Finsupp.mul_prod_erase' _ Z _ (by simp), ← Finsupp.mul_prod_erase' a Z _ (by simp), mul_right_comm, ← pow_add]
  refine mul_dvd_mul (pow_dvd_pow _ (Nat.lt_succ_iff.1 ((Nat.floor_lt' (by simp)).2 ?_))) ?_
  · have : 0 ≤ (t : ℝ)⁻¹ * a Z := by positivity
    simp [sub_mul, mul_add, p]; linarith [Nat.lt_floor_add_one (s * a Z), Nat.lt_floor_add_one (s * t)]
  · rw [Finsupp.erase_add, Finsupp.erase_single, add_zero]; exact power_dvd_of_le (by simp)

variable [Complete F] {V : Hodge.Variety F} (f : a.Finite V)
include f

theorem Finite.power_val : (a.power V.const s).1 = ∏ X ∈ a.support, X ^ ⌊s * a X⌋₊ := by
  rw [power, Finsupp.prod, Submonoid.coe_finsetProd]
  exact Finset.prod_congr rfl fun X m => by rw [asSystem_eq (f X m).over.top]; rfl

theorem Finite.finite_power (s) : V.Finite (a.power V.const s).1 := f.power_val ▸ .prod fun X m => (f X m).pow _

theorem Finite.volume_power (s) : V.cls (a.power V.const s).1 ⬝ V.cls (a.power V.const s).1 ≤ a.cls V ⬝ a.cls V * s ^ 2 := by
  have n : Nef (a.cls V) := Finset.sum_induction _ Nef (fun _ _ => .add) (cls_one (V := V) ▸ nef_cls 1) fun X _ => (nef_cls X).smul (a X).2
  have l : V.cls (a.power V.const s).1 ≤ |s| • a.cls V := by
    rw [f.power_val, cls_prod fun X m => (f X m).pow _, Letters.cls, Finsupp.linearCombination_apply, Finsupp.smul_sum]
    refine Finset.sum_le_sum fun X m => ?_
    simp only [cls_pow (f X m), NNReal.smul_def, smul_smul]
    exact smul_le_smul_of_nonneg_right (le_trans (by gcongr; exact le_abs_self s) (Nat.floor_le (by positivity))) (nef_cls X).nonneg
  exact ((nef_cls _).dot_le l).trans ((dot_comm ..).trans_le (((n.smul (abs_nonneg s)).dot_le l).trans_eq (by simp [← mul_assoc]; ring)))

end Letters
end SteinbergRankThree.Gauss

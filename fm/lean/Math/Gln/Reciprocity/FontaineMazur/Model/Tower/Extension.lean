import Gln.Reciprocity.FontaineMazur.Model.Tower.Defs
import Gln.Reciprocity.FontaineMazur.Model.Rounding

noncomputable section

open NumberField IsDedekindDomain ProfileModel ValuedModule RankModule PlaceModule MetricLattice

namespace FontaineMazurTheory.Model

namespace Volume

variable {K L ι : Type} [Field K] [Field L] [Fintype ι] {f : K →+* L}

def divisible (φ : Formula K ι) (n : ℕ) (d : ι → ℕ) : List ι → ProfileModel.Expr K ι
  | [] => .lat φ n
  | i :: l => (divisible φ n d l).infComap (Matrix.selectionMatrix _ fun _ : Unit => i) (.lat .bot (d i))

omit [Fintype ι] in
theorem map_selection {R A : Type} [CommRing R] [CommRing A] (σ : R →+* A) (g : Unit → ι) :
    (Matrix.selectionMatrix R g).map σ = Matrix.selectionMatrix A g := by
  ext
  simp [Matrix.selectionMatrix]

theorem map_divisible (φ : Formula K ι) (n e : ℕ) (d : ι → ℕ) (l : List ι) :
    (divisible φ n d l).map f e = divisible (φ.map f) (e * n) (fun i => e * d i) l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [divisible, ih, map_selection]

variable [NumberField K] [NumberField L] {X : AdelicModel K} {Y : AdelicModel L}

theorem length_eval (X : AdelicModel K) (𝔭) (φ : Formula K ι) {n : ℕ} {d : ι → ℕ} (le : ∀ i, d i ≤ n) :
    length (X.lattices 𝔭).toIntegralStructure d (φ.eval X.toGaussianModel) =
      val ((divisible φ n d []).eval (X.lattices 𝔭)) -
        val ((divisible φ n d Finset.univ.toList).eval (X.lattices 𝔭)) := by
  have mem (l : List ι) (x) : x ∈ (divisible φ n d l).eval (X.lattices 𝔭) ↔
      x ∈ (X.lattices 𝔭).lattice (φ.eval X.toGaussianModel) n ∧
        ∀ i ∈ l, x i ∈ ((X.lattices 𝔭).ball (d i) Unit).toSubmodule := by
    induction l with
    | nil => simp [divisible]
    | cons i l ih =>
      simp [divisible, ih, IntegralStructure.lattice_bot, Function.comp_def, map_selection]
      tauto
  rw [length_eq_relVal _ _ le, relVal]
  refine sub_right_inj.2 (congrArg val (Sub.ext fun x => ?_))
  simp [mem]

theorem length_map (h : Extends f X Y) (𝔭) (φ : Formula K ι) (d : ι → ℕ) :
    ∑ 𝔓 ∈ above f 𝔭, 𝔓.normalizedLogNorm * length (Y.lattices 𝔓).toIntegralStructure
        (fun i => ram f 𝔓 * d i) ((φ.map f).eval Y.toGaussianModel) =
      𝔭.normalizedLogNorm * length (X.lattices 𝔭).toIntegralStructure d (φ.eval X.toGaussianModel) := by
  obtain ⟨n, le⟩ := Finite.exists_le d
  rw [length_eval X 𝔭 φ le, mul_sub, ← h.b, ← h.b, total, total, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun 𝔓 _ => ?_
  rw [length_eval Y 𝔓 _ fun i => Nat.mul_le_mul_left _ (le i), map_divisible, map_divisible, mul_sub]

theorem abs_volume_map_le (h : Extends f X Y) (𝔭) (φ : Formula K ι) (a : ι → ℝ) :
    |𝔭.normalizedLogNorm * volume (X.lattices 𝔭).toIntegralStructure a (φ.eval X.toGaussianModel) -
      ∑ 𝔓 ∈ above f 𝔭, 𝔓.normalizedLogNorm *
        volume (Y.lattices 𝔓).toIntegralStructure (ram f 𝔓 * a ·) ((φ.map f).eval Y.toGaussianModel)| ≤
      2 * Fintype.card ι * 𝔭.normalizedLogNorm := by
  obtain ⟨C, d, hd⟩ := exists_rounding a one_pos
  simp only [mul_one, Nat.cast_one] at hd
  have scale {x y t : ℝ} (h : |x| ≤ y) (ht : 0 < t) : |t * x| ≤ t * y := by
    rw [abs_mul, abs_of_pos ht]; gcongr
  have below := scale (abs_volume_sub_length_le (X.lattices 𝔭).toIntegralStructure hd
    (φ.eval X.toGaussianModel)) 𝔭.normalizedLogNorm_pos
  have each (𝔓) := scale (abs_volume_sub_length_le (Y.lattices 𝔓).toIntegralStructure
    (a := (ram f 𝔓 * a ·)) (C := ram f 𝔓 * C) (d := fun i => ram f 𝔓 * d i) (ε := ram f 𝔓) (fun i => by
      rw [Nat.cast_mul, ← mul_sub, ← mul_sub, abs_mul, Nat.abs_cast]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hd i))
    ((φ.map f).eval Y.toGaussianModel)) 𝔓.normalizedLogNorm_pos
  have all := (Finset.abs_sum_le_sum_abs _ (above f 𝔭)).trans (Finset.sum_le_sum fun 𝔓 _ => each 𝔓)
  simp only [mul_comm (Fintype.card ι : ℝ)] at all
  simp only [mul_sub, Finset.sum_sub_distrib, length_map h, h.a, ← mul_assoc, ← Finset.sum_mul, sum_ram] at all
  rw [abs_le] at below all ⊢
  constructor <;> linarith

variable (X ι) in
theorem denseRange_eval : DenseRange fun φ : Formula K ι => φ.eval X.toGaussianModel :=
  (X.isGenerated.dense ι).mono fun _ => Formula.exists_eq

variable (ι) in
theorem exists_app (h : Extends f X Y) : ∃ F : X.M.Sub ι → Y.M.Sub ι, Continuous F ∧
    ∀ φ : Formula K ι, F (φ.eval X.toGaussianModel) = (φ.map f).eval Y.toGaussianModel := by
  classical
  refine ((denseRange_eval ι X).exists_lipschitzWith_extension (C := 1) fun φ ψ => ?_).imp
    fun _ => .imp_left LipschitzWith.continuous
  have := h.a (φ.infComap 1 ψ)
  simp only [Formula.map, Formula.eval, Matrix.map_one _ f.map_zero f.map_one, Sub.infComap_one] at this
  simp only [dist_eq_val_add_sub, val_eq_dim, this, h.a, NNReal.coe_one, one_mul, le_refl]

end Volume

open Volume in
theorem nonempty_extension {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {f : K →+* L} {X : AdelicModel K} {Y : AdelicModel L} (h : ProfileModel.Extends f X Y) :
    Nonempty (Extension f X Y) := by
  choose F continuous hF using fun (ι : Type) [Fintype ι] => exists_app ι h
  have dims {ι : Type} [Fintype ι] (S : X.M.Sub ι) : val (F ι S) = val S :=
    (denseRange_eval ι X).induction_on S (isClosed_eq (by fun_prop) (by fun_prop)) fun φ => by
      rw [hF]; exact h.a φ
  have infComap {ι κ : Type} [Fintype ι] [Fintype κ] (S : X.M.Sub ι) (t : Matrix κ ι K) (T) :
      F ι (S.infComap t T) = (F ι S).infComap (t.map f) (F κ T) := by
    refine (denseRange_eval ι X).induction_on S (isClosed_eq (by fun_prop) (by fun_prop)) fun φ => ?_
    refine (denseRange_eval κ X).induction_on T (isClosed_eq (by fun_prop) (by fun_prop)) fun ψ => ?_
    rw [hF, hF]
    exact hF ι (φ.infComap t ψ)
  refine ⟨⟨⟨F _, .of_le_infComap fun S t T => (infComap S t T).le, fun S T => by rw [dims, dims]⟩, infComap,
    fun {ι κ _ _} S t T => ?_, fun g ι _ S => ?_, fun p => ?_, fun {ι _} S hS => ?_, fun {ι _} S hS => ?_,
    fun 𝔭 ι _ a S => ?_⟩⟩ <;> dsimp only
  · refine (denseRange_eval ι X).induction_on S (isClosed_eq (by fun_prop) (by fun_prop)) fun φ => ?_
    refine (denseRange_eval κ X).induction_on T (isClosed_eq (by fun_prop) (by fun_prop)) fun ψ => ?_
    rw [hF, hF]
    exact hF κ (φ.mapSup t ψ)
  · refine (denseRange_eval ι X).induction_on S (isClosed_eq (by fun_prop) (by fun_prop)) fun φ => ?_
    simp only [← Formula.eval_move, hF, Formula.map_move]
  · simpa using hF Unit (.box fun _ => p)
  · obtain ⟨φ, rfl⟩ := Formula.exists_eq hS
    rw [hF]
    exact Formula.mem _ _
  · obtain ⟨φ, rfl⟩ := Formula.exists_eq hS
    rw [hF]
    exact h.boxDeg_le (fun _ => one_pos) φ
  · refine (denseRange_eval ι X).induction_on S (isClosed_le (by fun_prop) (by fun_prop)) fun φ => ?_
    rw [hF]
    exact abs_volume_map_le h 𝔭 φ a

end FontaineMazurTheory.Model

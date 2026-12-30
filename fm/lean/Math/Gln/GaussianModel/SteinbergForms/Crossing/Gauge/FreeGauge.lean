import Gln.GaussianModel.SteinbergForms.Crossing.Gauge.Defs
import Gln.GaussianModel.SteinbergRankThree.Adic.BoundedOperators

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lifting FilledFibreForms Submodule
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Divisor (hodge)
open AddMonoidAlgebra (single single_mul_single)
open Poles (axis)

variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {S T : Set Site} {Z : Y.Pt → Bool} {ψ χ : Y.Pt → ℝ} {a b : Fin 2 → ℕ}
  {D : Poles n} {δ : ℝ}

theorem Poles.gap_axis (k) (i : Fin n) : (axis k i).gap = hodge n (Pi.single k 1) - .single (.coord k i) 1 := by
  simp only [gap_apply, div_single, Divisor.deg_single, hodge, Rat.cast_one]; congr 2; ext; simp [Pi.single_apply]

theorem Poles.exists_div (a) (D : Poles n) : ∃ E : Poles n, E.div = hodge n a - D.gap :=
  ⟨D + ∑ k, Pi.single k (Pi.single 0 (a k - deg D k)), by simp [gap_apply, hodge, Divisor.std_apply, deg_div]; abel⟩

theorem Fibre.height_gap (Y : Fibre n K) (a) (D : Poles n) : Y.gauss.height (hodge n a - D.gap) = 0 := by
  obtain ⟨E, e⟩ := Poles.exists_div a D
  have k (k i r) : Y.gauss.height (.single (.coord k i) r) = 0 := by rw [← Finsupp.smul_single_one, map_smul, Y.gauss_height, smul_zero]
  simp [← e, Poles.div, k]

theorem Fibre.low_of_mem {f} : f ∈ Y.sec S (hodge n a - D.gap) → Y.Low 0 f := fun ⟨g, i, _, e⟩ =>
  ⟨g, e, (integral_iff.2 i).vanishes.ae.mono fun _ h => Bop.norm_le_iff.2 (by rwa [Y.height_gap, sub_zero] at h)⟩

omit [NeZero n] in
theorem Fibre.pw_mem_sections_of_nonneg (p : 0 ≤ δ) : ↑(pw δ : Y.Pt → Bop K) ∈ Y.sec S 0 := ⟨_, integral_iff.1 ((Frames.List.Integral.one.vanishes.vanishes_power_mul δ).mono (by simpa)).integral, .pw, rfl⟩

theorem on_power_inv (δ S) : (Bop.power K δ)⁻¹.1.On S := On.mono ((on_iff Set.countable_empty).2 fun π _ => by
  have p : π • (Bop.power K δ).1 = _ := Bop.On.fixed (a := (Bop.power K δ).1) (Off.pw (S := .univ) (P := Unit) ()) (by simp)
  have : π • (Bop.power K δ)⁻¹.1 = _ := Units.eq_inv_of_mul_eq_one_left (u := Bop.power K δ) (by rw [← p, ← smul_mul', Units.mul_inv, smul_one])
  simpa using congr((Bop.val $this).graph)) (Set.empty_subset _)

namespace Free
variable [HasRationals K] (c : T.Countable)

variable (Y) in
def low (ψ : Y.Pt → ℝ) (a : Fin 2 → ℕ) : Submodule ℚ (Y.cox c).Sum := Submodule.span ℚ {s | ∃ D g, g.1 ∈ Y.sec T (hodge n a - Poles.gap D) ∧ Y.Low ψ g.1 ∧ single D g = s}

variable {c} {s t : (Y.cox c).Sum}

theorem single_mem {g : (Y.cox c).R} {E} (m : g.1 ∈ Y.sec T E) (e : hodge n a - D.gap = E) : single D g ∈ low Y c 0 a :=
  subset_span ⟨D, g, e ▸ m, Y.low_of_mem (e ▸ m), rfl⟩

theorem low_mul (p : s ∈ low Y c ψ a) (q : t ∈ low Y c χ b) : s * t ∈ low Y c (ψ + χ) (a + b) := span_mono (by
  rintro _ ⟨_, ⟨D, f, p, l, rfl⟩, _, ⟨E, g, q, k, rfl⟩, rfl⟩
  exact ⟨D + E, f * g, Y.mul_mem_sec p q (by rw [Divisor.hodge_plus, map_add]; abel), l.mul k, (single_mul_single ..).symm⟩) ((span_mul_span ..).le (mul_mem_mul p q))

theorem low_anti (l : χ ≤ ψ) : low Y c ψ a ≤ low Y c χ a := span_mono fun _ ⟨D, g, m, k, e⟩ => ⟨D, g, m, k.mono l, e⟩

variable (Y c)

abbrev nets : Nets (Fin 2) n where
  B := (Y.cox c).Sum
  sec := low Y c 0
  one_mem := single_mem (D := 0) (g := 1) Y.one_mem_sec (by simp)
  mul_mem p q := by simpa using low_mul p q
  x k i := single (axis k i) 1
  x_mem k i := single_mem (E := .single (.coord k i) 1) ⟨1, ⟨Y.one_mem (by simp), Y.ord_coord.mono fun y h => by
    simpa [Forms.weight] using Real.one_le_rpow Bop.one_lt.le ((h k).2 ⟨i, rfl⟩)⟩, .one, rfl⟩ (by simp [Poles.gap_axis])
  x_comm _ _ := AddMonoidAlgebra.single_commute (fun _ => .all ..) .one_left
  generates {a} k big := span_le (p := linearCombinations₂ _ _) |>.2 <| by
    rintro _ ⟨D, g, m, -, rfl⟩
    obtain ⟨E, e⟩ := Poles.exists_div (a + Pi.single k 1) D
    have d (l) : Poles.deg E l = (a + Pi.single k 1 : _ → ℕ) l := Rat.cast_injective (α := ℝ) (by rw [← Poles.deg_div, e]; simp [hodge])
    have := (Y.cox c).generates (D := E) (k := k) one_pos (fun l => by rw [d]; exact Nat.cast_nonneg _) (by rw [d, mul_one]; exact_mod_cast (big k).le.trans le_self_add)
      (show g.1 ∈ Y.sec T E.div from e ▸ m)
    refine iSup_le (a := (linearCombinations₂ _ _).comap (AddMonoidAlgebra.lsingle D)) (fun i g m => ?_) this
    refine ⟨Pi.single i (single (D - axis k i) g), fun j => ?_, by simp [Pi.single_apply (i := i) (x := single _ g), single_mul_single]⟩
    obtain rfl | ne := eq_or_ne j i
    · rw [Pi.single_eq_same]; exact single_mem m (by simp [e, Poles.gap_axis, Divisor.hodge_plus]; abel)
    · simp [ne]

def power (δ : ℝ) : (Y.cox c).R := ⟨(pw δ : Y.Pt → Bop K), pw δ, (Y.constOff _ (Off.pw (P := Unit) ())).2, rfl⟩

theorem val_power (δ) : (power Y c δ).1 = (pw δ : Y.Pt → Bop K) := rfl

variable {Y c} in
theorem exists_power_mul (m : s ∈ low Y c (fun _ => δ) a) : ∃ r ∈ low Y c 0 a, s = single 0 (power Y c δ) * r := by
  refine (span_le (p := (low Y c 0 a).map (.mulLeft ℚ (single 0 (power Y c δ)))).2 ?_ m).imp fun _ => And.imp_right .symm
  rintro _ ⟨D, g, ⟨f, i, o, e⟩, l, rfl⟩
  let u : Y.Pt → Bop K := fun _ => (Bop.power K δ)⁻¹.1
  have k : pw δ * (u * f) = f := funext fun _ => Units.mul_inv_cancel_left ..
  have m : ↑(u * f) ∈ Y.sec T (hodge n a - D.gap) := ⟨_, Fibre.integral_iff.1 (Frames.List.Vanishes.vanishes_of_power_mul (s := δ) (k.symm ▸ Y.gauss.vanishes_of_ae i.mem
    (by simpa only [Y.height_gap, add_zero, zero_sub] using! Y.low_coe.1 (e ▸ l))) (Y.mul_mem' (Y.const_mem _) i.mem)).integral, .mul (fun _ => on_power_inv δ _) o, rfl⟩
  exact ⟨single D ⟨_, Y.mem_germs m⟩, single_mem m rfl, (single_mul_single ..).trans (congrArg₂ _ (zero_add _) (Subtype.ext ((congrArg Germ.ofFun k).trans e)))⟩

variable (Z) (p : 0 < δ)

abbrev parts : (nets Y c).Parts where
  ϖ := single 0 (power Y c δ)
  ϖ_mem := single_mem (Y.pw_mem_sections_of_nonneg p.le) (by simp)
  ϖ_comm := AddMonoidAlgebra.single_commute (fun _ => .all ..) fun g => Subtype.ext (g.1.inductionOn (p := fun g => _ * g = g * _) fun f => congrArg Germ.ofFun (power_comm₂ δ f))
  ideal q := low Y c (if Z · = q then δ else 0)
  isIdeal _ := ⟨fun _ => low_anti fun _ => by dsimp; positivity, fun h k => by simpa using low_mul h k, fun h k => by simpa using low_mul h k⟩
  cover {q _ _ _ _} h k := exists_power_mul (low_anti (fun y => by cases q <;> cases e : Z y <;> simp [e]) (low_mul h k))

variable {Y c} (ρ : (Y.cox c).Action Y S) (res : ∀ g, ρ.res g = g.1) (le : S ⊆ T)

include res le in
theorem eval_mem (m : s ∈ low Y c ψ a) : ρ.eval s ∈ Y.sec S (hodge n a) ∧ Y.Low ψ (ρ.eval s) := by
  induction m using span_induction with
  | mem _ h =>
    obtain ⟨D, g, m, l, rfl⟩ := h
    rw [ρ.eval_single, res]
    exact ⟨Y.mul_mem_sec (Y.sec_anti le m) (ρ.unit_mem D), by simpa using l.mul (Y.low_of_mem (S := S) (a := 0) (D := -D) (by simpa using ρ.unit_mem D))⟩
  | zero => simpa using .zero
  | add _ _ _ _ h k => simpa using ⟨add_mem h.1 k.1, h.2.add k.2⟩
  | smul q s _ h =>
    have m := ρ.res_mem (((Y.cox c).sec 0).smul_mem q (Y.cox c).one_mem)
    rw [← smul_one_mul, map_mul, AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single, ρ.eval_single, ρ.unit.map_zero_eq_one, mul_one]
    exact ⟨Y.mul_mem_sec m h.1 (by simp), by simpa only [zero_add] using (Y.low_of_mem (S := S) (a := 0) (D := 0) (by simpa only [map_zero, Divisor.hodge_nought, sub_zero] using m)).mul h.2⟩

abbrev gauge : Gauge Y Z S where
  A := nets Y c
  parts := parts Y Z c p
  le := ρ.le
  φ := ρ.eval
  germ s := by
    induction s using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ h k => simpa using add_mem h k
    | single D g => rw [ρ.eval_single, res]; exact mul_mem (Y.germs_anti le g.2) (Y.mem_germs (ρ.unit_mem D))
  mem m := (eval_mem ρ res le m).1
  unit k i := ⟨ρ.unit.toMonoidHom.toHomUnits (.ofAdd (axis k i)), ((ρ.eval_single ..).trans (by simp)).symm, ρ.unit_mem _, by simpa using! ρ.unit_mem (-axis k i)⟩
  δ := δ
  pos := p
  scalar := ⟨Bop.power K δ, by simpa using Off.pw (S := .univ) (P := Unit) (), (ρ.eval_single ..).trans (by simp [res]; rfl), fun _ _ _ => by erw [diag_scalarMap, act_scalarMap]⟩
  low m := (eval_mem ρ res le m).2

end Free
end SteinbergForms.Filling

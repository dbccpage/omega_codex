import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.BoundedMaps
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Main
import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.SmallInMeasure

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology
open SteinbergRankThree (Bop Divisible)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Limit (Scaled)
variable [SteinbergRankThree.Datum] {I : Type} {𝒰 : Ultrafilter I} {K : Lin} [Tensor K] [ValuedField K] {a b : I → Bop K} {S : Set Site} {r : ℝ}

class IsScaled (V : ValuedPow 𝒰 1 K) : Prop where
  out : Scaled V

variable (𝒰 K) in
theorem exists_isScaled [Unbounded (𝒰 : Filter I)] : ∃ V : ValuedPow 𝒰 1 K, IsScaled V :=
  (exists_valuedProd 𝒰 (fun _ => K) (θ := fun _ => 1) (by simp)).imp fun _ h => ⟨fun _ => one_pos, h⟩

variable (𝒰) in
@[fun_prop] structure Limited (a : I → Bop K) : Prop where
  sites : ∃ S : Set Site, S.Countable ∧ ∀ i, (a i).On S
  le : ∃ C, ∀ᶠ i in 𝒰, ‖a i‖ ≤ C

namespace Limited

@[fun_prop] theorem const (c : Bop K) : Limited 𝒰 fun _ => c := ⟨c.exists_on.imp fun _ h => ⟨h.1, fun _ => h.2⟩, ‖c‖, by simp⟩

theorem map₂ {f : Bop K → Bop K → Bop K} (φ : ℝ → ℝ → ℝ) (o : ∀ {S x y}, x.On S → y.On S → (f x y).On S)
    (l : ∀ {x y C D}, ‖x‖ ≤ C → ‖y‖ ≤ D → ‖f x y‖ ≤ φ C D) : Limited 𝒰 a → Limited 𝒰 b → Limited 𝒰 fun i => f (a i) (b i)
  | ⟨⟨S, s, h⟩, _, p⟩, ⟨⟨T, t, k⟩, _, q⟩ =>
    ⟨⟨S ∪ T, s.union t, fun i => o ((h i).mono (by simp)) ((k i).mono (by simp))⟩, _, by filter_upwards [p, q] with _ using l⟩

@[fun_prop] theorem add (h : Limited 𝒰 a) (k : Limited 𝒰 b) : Limited 𝒰 fun i => a i + b i := map₂ (· + ·) .add norm_add_le_of_le h k
@[fun_prop] protected theorem sub (h : Limited 𝒰 a) (k : Limited 𝒰 b) : Limited 𝒰 fun i => a i - b i := map₂ (· + ·) .sub norm_sub_le_of_le h k
@[fun_prop] theorem mul (h : Limited 𝒰 a) (k : Limited 𝒰 b) : Limited 𝒰 fun i => a i * b i := map₂ (· * ·) .mul norm_mul_le_of_le h k
@[fun_prop] theorem neg (h : Limited 𝒰 a) : Limited 𝒰 fun i => -a i := by simpa using (const 0).sub h

@[fun_prop] theorem sum {α : Type*} (s : Finset α) {a : α → I → Bop K} (h : ∀ j ∈ s, Limited 𝒰 (a j)) : Limited 𝒰 fun i => ∑ j ∈ s, a j i := by
  simpa only [Finset.sum_fn] using Finset.sum_induction a (Limited 𝒰) (fun _ _ => add) (const 0) h

@[fun_prop] protected theorem perm (g : Equiv.Perm Site) (h : Limited 𝒰 a) : Limited 𝒰 fun i => g • a i :=
  let ⟨_, s, o⟩ := h.sites; ⟨⟨_, s.image g, fun i => (o i).perm g⟩, by simpa using h.le⟩

theorem exists_le (h : Limited 𝒰 a) : ∃ t : ℝ, ∀ᶠ i in 𝒰, Bop.Deep t (a i) :=
  let ⟨C, l⟩ := h.le; let ⟨t, e⟩ := Bop.exists_rpow (lt_max_of_lt_right one_pos : 0 < max C 1); ⟨t, l.mono fun _ l => (le_max_of_le_left l).trans (by rw [e])⟩

theorem tame (h : Limited 𝒰 a) : Tame 𝒰 (fun _ => 1) fun i => Bop.val (a i) :=
  let ⟨_, s, o⟩ := h.sites; let ⟨t, l⟩ := h.exists_le; .of_on (t := t) s o (l.mono fun _ l => by rw [mul_one]; exact Bop.norm_le_iff.1 l)

end Limited

variable (V : ValuedPow 𝒰 1 K)

open Classical in
def limitBoundedOperator (a : I → Bop K) : Bop V.K := if h : Limited 𝒰 a ∧ ∃ b, Tends V (fun i => Bop.val (a i)) (Bop.val b) then h.2.choose else 0

theorem limitBoundedOperator_of_not (h : ¬Limited 𝒰 a) : limitBoundedOperator V a = 0 := dite_eq_right (h ·.1)

variable [v : IsScaled V]

theorem Limited.tends (h : Limited 𝒰 a) : Tends V (fun i => Bop.val (a i)) (Bop.val (limitBoundedOperator V a)) := by
  obtain ⟨b, t⟩ := h.tame.exists_tends v.1
  have k : ∃ b, Tends V (fun i => Bop.val (a i)) (Bop.val b) := ⟨.mk b (t.exists_le v.1), t⟩
  rw [limitBoundedOperator, dite_eq_left ⟨h, k⟩]; exact k.choose_spec

variable {V} in
theorem Tends.limitBoundedOperator_eq {c} (t : Tends V (fun i => Bop.val (a i)) (Bop.val c)) (h : Limited 𝒰 a := by fun_prop) : limitBoundedOperator V a = c :=
  Bop.ext ((h.tends V).unique t (by simp))

@[simp] theorem limitBoundedOperator_zero : limitBoundedOperator V (fun _ => 0) = 0 := Tends.zero.limitBoundedOperator_eq
@[simp] theorem limitBoundedOperator_one : limitBoundedOperator V (fun _ => 1) = 1 := Tends.one.limitBoundedOperator_eq

theorem limitBoundedOperator_congr (e : ∀ᶠ i in 𝒰, a i = b i) (h : Limited 𝒰 a := by fun_prop) (k : Limited 𝒰 b := by fun_prop) : limitBoundedOperator V a = limitBoundedOperator V b :=
  Bop.ext ((h.tends V).unique (k.tends V) (e.mono fun _ => congrArg _))

theorem limitBoundedOperator_add (h : Limited 𝒰 a := by fun_prop) (k : Limited 𝒰 b := by fun_prop) : limitBoundedOperator V (fun i => a i + b i) = limitBoundedOperator V a + limitBoundedOperator V b :=
  Tends.limitBoundedOperator_eq ((h.tends V).add (k.tends V))

theorem limitBoundedOperator_mul (h : Limited 𝒰 a := by fun_prop) (k : Limited 𝒰 b := by fun_prop) : limitBoundedOperator V (fun i => a i * b i) = limitBoundedOperator V a * limitBoundedOperator V b :=
  Tends.limitBoundedOperator_eq ((h.tends V).comp (k.tends V))

theorem limitBoundedOperator_sub (h : Limited 𝒰 a := by fun_prop) (k : Limited 𝒰 b := by fun_prop) : limitBoundedOperator V (fun i => a i - b i) = limitBoundedOperator V a - limitBoundedOperator V b := by
  rw [eq_sub_iff_add_eq, ← limitBoundedOperator_add V]; simp

theorem limitBoundedOperator_neg (h : Limited 𝒰 a := by fun_prop) : limitBoundedOperator V (fun i => -a i) = -limitBoundedOperator V a := by simpa using limitBoundedOperator_sub V (.const 0) h

theorem limitBoundedOperator_sum {α : Type*} (s : Finset α) {a : α → I → Bop K} (h : ∀ j ∈ s, Limited 𝒰 (a j) := by intros; fun_prop) :
    limitBoundedOperator V (fun i => ∑ j ∈ s, a j i) = ∑ j ∈ s, limitBoundedOperator V (a j) :=
  Tends.limitBoundedOperator_eq (by simpa only [map_sum] using Tends.sum s fun j m => (h j m).tends V) (.sum s h)

theorem limitBoundedOperator_perm (g : Equiv.Perm Site) (a : I → Bop K) : limitBoundedOperator V (fun i => g • a i) = g • limitBoundedOperator V a := by
  by_cases h : Limited 𝒰 a
  · exact Tends.limitBoundedOperator_eq ((h.tends V).perm g)
  · rw [limitBoundedOperator_of_not V h, limitBoundedOperator_of_not V fun k => h (by simpa using k.perm g⁻¹), smul_zero]

theorem on_limitBoundedOperator (o : ∀ᶠ i in 𝒰, (a i).On S) : (limitBoundedOperator V a).On S := by
  by_cases h : Limited 𝒰 a
  exacts [(h.tends V).on o, by simp [limitBoundedOperator_of_not V h]]

theorem norm_limitBoundedOperator_le (l : ∀ᶠ i in 𝒰, ‖a i‖ ≤ r) : ‖limitBoundedOperator V a‖ ≤ r := by
  have p : 0 ≤ r := let ⟨_, l⟩ := l.exists; (norm_nonneg _).trans l
  by_cases h : Limited 𝒰 a
  · exact Bop.norm_le_of_forall p fun t k => (h.tends V).act_le v.1 (l.mono fun _ l => by rw [mul_one]; exact Bop.norm_le_iff.1 (l.trans k.le))
  · simpa [limitBoundedOperator_of_not V h]

theorem norm_limitBoundedOperator_le_of_tendsto {f : I → ℝ} (t : Tendsto f 𝒰 (𝓝 r)) (l : ∀ᶠ i in 𝒰, ‖a i‖ ≤ f i) : ‖limitBoundedOperator V a‖ ≤ r :=
  le_of_forall_gt_imp_ge_of_dense fun _ p => norm_limitBoundedOperator_le V (by filter_upwards [l, t.eventually_le_const p] with _ using le_trans)

theorem tendsto_len_limitBoundedOperator (s : ℝ) (h : Limited 𝒰 a := by fun_prop) :
    Tendsto (fun i => len (a i).lattice (ball s)) 𝒰 (𝓝 (len (limitBoundedOperator V a).lattice (ball s))) := by
  simpa [Bop.lattice] using (h.tends V).tendsto_len v.1 s

theorem limitBoundedOperator_eq_zero_iff (h : Limited 𝒰 a := by fun_prop) : limitBoundedOperator V a = 0 ↔ ∀ s, Tendsto (fun i => len (a i).lattice (ball s)) 𝒰 (𝓝 0) := by
  rw [← Bop.val_injective.eq_iff]; simpa [Bop.lattice] using (h.tends V).eq_zero_iff v.1

end SteinbergForms.Filling

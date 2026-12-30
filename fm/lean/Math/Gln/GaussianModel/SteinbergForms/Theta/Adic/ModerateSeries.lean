import Gln.GaussianModel.SteinbergForms.Theta.Adic.MatrixConfigurations
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.FormalMaps

noncomputable section
namespace SteinbergForms.Theta
open Filter Topology Maass SteinbergRankThree SteinbergRankThree.Half Matrix MvPowerSeries Abelian
open Finsupp (weight)

variable {ι ι' : Type} {ω ρ ρ' : ι → ℝ} {ν ν' η m n : ℝ}

def above (ω : ι → ℝ) (ν : ℝ) : Submodule Qbar (MvPowerSeries ι Qbar) where
  carrier := {f | ∀ d, weight ω d < ν → coeff d f = 0}
  zero_mem' := by simp
  add_mem' a b d l := by simp [a d l, b d l]
  smul_mem' c f a d l := by simp [a d l]

theorem above_anti (l : ν ≤ ν') : above ω ν' ≤ above ω ν := fun _ h d k => h d (k.trans_le l)

theorem mul_mem_above {f g} (a : f ∈ above ω ν) (b : g ∈ above ω ν') : f * g ∈ above ω (ν + ν') := fun d l => by
  classical
  refine (coeff_mul ..).trans (Finset.sum_eq_zero fun p m => ?_)
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 m, map_add] at l
  obtain l | l := lt_or_lt_of_add_lt_add l <;> simp [a _, b _, l]

variable [Fintype ι] [Fintype ι']

theorem weight_eq (ω : ι → ℝ) (d : ι →₀ ℕ) : weight ω d = ∑ i, d i * ω i := by simp [Finsupp.weight_apply, Finsupp.sum_fintype]

@[simp] theorem weight_const (c : ℝ) (d : ι →₀ ℕ) : weight (fun _ => c) d = d.degree * c := by simp [weight_eq, Finsupp.degree_eq_sum, Finset.sum_mul]

@[simp] theorem weight_smul (c : ℝ) (d : ι →₀ ℕ) : weight (c • ω) d = c * weight ω d := by simp [weight_eq, Finset.mul_sum, mul_left_comm]

theorem weight_le_weight (l : ρ ≤ ρ') (d : ι →₀ ℕ) : weight ρ d ≤ weight ρ' d := by rw [weight_eq, weight_eq]; gcongr; exact l _

theorem weight_mono (p : ∀ i, 0 < ω i) {d e : ι →₀ ℕ} (l : d ≤ e) : weight ω d ≤ weight ω e := by rw [weight_eq, weight_eq]; gcongr; exacts [(p _).le, l _]

theorem weight_nonneg (p : ∀ i, 0 < ω i) (d : ι →₀ ℕ) : 0 ≤ weight ω d := by simpa using weight_mono p (d := 0) (e := d) bot_le

theorem le_weight (p : ∀ i, 0 < ω i) (d : ι →₀ ℕ) (i) : d i * ω i ≤ weight ω d :=
  weight_eq ω d ▸ Finset.single_le_sum (f := fun i => d i * ω i) (fun i _ => mul_nonneg (by simp) (p i).le) (Finset.mem_univ i)

theorem exists_degree_le (p : ∀ i, 0 < ω i) : ∃ C > 0, ∀ d : ι →₀ ℕ, d.degree ≤ C * weight ω d :=
  let ⟨C, z, h⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i => (tendsto_id.atTop_mul_const (p i)).eventually_ge_atTop 1)).exists
  ⟨C, z, fun d => by simpa using weight_le_weight (ρ := fun _ => 1) (ρ' := C • ω) h d⟩

theorem finite_weight_lt (p : ∀ i, 0 < ω i) (ν : ℝ) : {d : ι →₀ ℕ | weight ω d < ν}.Finite :=
  let ⟨C, z, h⟩ := exists_degree_le p
  (Finsupp.finite_of_degree_le ⌊C * ν⌋₊).subset fun d l => Nat.le_floor ((h d).trans (mul_le_mul_of_nonneg_left l.out.le z.le))

theorem mem_above_zero (p : ∀ i, 0 < ω i) (f) : f ∈ above ω 0 := fun d l => ((weight_nonneg p d).not_gt l).elim

theorem mul_above (p : ∀ i, 0 < ω i) (g) {f} (h : f ∈ above ω ν) : g * f ∈ above ω ν := zero_add ν ▸ mul_mem_above (mem_above_zero p g) h

theorem exists_triangular {μ O k : Type*} [LinearOrder O] [CommRing k] (key : μ → O) (S : Finset μ) {s : μ → μ → k} (I : μ → AddSubgroup k) {t : μ → k}
    (one : ∀ d ∈ S, s d d = 1) (zero : ∀ d ∈ S, ∀ e ∈ S, e ≠ d → key e ≤ key d → s d e = 0) (mul : ∀ d ∈ S, ∀ e, ∀ c ∈ I d, c * s d e ∈ I e) (mem : ∀ e, t e ∈ I e) :
    ∃ c : μ → k, (∀ d, c d ∈ I d) ∧ ∀ e ∈ S, ∑ d ∈ S, c d * s d e = t e := by
  classical
  induction S using Finset.induction_on_max_value key with
  | empty => exact ⟨0, by simp⟩
  | insert a S n max ih =>
    simp only [Finset.forall_mem_insert] at one zero mul
    obtain ⟨c, m, h⟩ := ih one.2 (fun d h => (zero.2 d h).2) mul.2
    have old x e : ∑ d ∈ S, Function.update c a x d * s d e = ∑ d ∈ S, c d * s d e := Finset.sum_congr rfl (by grind)
    refine ⟨Function.update c a (t a - ∑ d ∈ S, c d * s d a), (Function.forall_update_iff c fun d x => x ∈ I d).2
      ⟨sub_mem (mem a) (sum_mem fun d h => mul.2 d h a _ (m d)), fun d _ => m d⟩, ?_⟩
    simp only [Finset.forall_mem_insert, Finset.sum_insert n, old]
    exact ⟨by simp [one.1], fun e k => by simp [zero.1.2 e k (ne_of_mem_of_not_mem k n) (max e k), h e k]⟩

variable [SteinbergRankThree.Datum] (num : Qbar →+* Cl) {𝕜 𝕜' : Coef}

def disc (𝕜 : Coef) (n : ℝ) : AddSubgroup Qbar where
  carrier := {x | num x ∈ 𝕜 ∧ ‖num x‖ ≤ Real.exp n}
  zero_mem' := by simp [Real.exp_nonneg]
  add_mem' a b := by rw [Set.mem_setOf, map_add]; exact ⟨add_mem a.1 b.1, (IsUltrametricDist.norm_add_le_max ..).trans (max_le a.2 b.2)⟩
  neg_mem' := by simp

def grows (𝕜 : Coef) (ρ : ι → ℝ) (n : ℝ) : AddSubgroup (MvPowerSeries ι Qbar) where
  carrier := {f | ∀ d, coeff d f ∈ disc num 𝕜 (n + weight ρ d)}
  zero_mem' _ := zero_mem _
  add_mem' a b d := add_mem (a d) (b d)
  neg_mem' a d := neg_mem (a d)

def Converges (f : MvPowerSeries ι Qbar) : Prop := ∀ᶠ B : Coef × ℕ in atTop, f ∈ grows num B.1 (fun _ => B.2) B.2

variable {σ : Scale} {κ μ μ' : σ → Type}

def Mild (f : ∀ i, κ i → MvPowerSeries ι Qbar) : Prop := ∀ᶠ B : Coef × ℕ in atTop, ∀ᶠ i in σ.𝒰, ∀ u, f i u ∈ grows num B.1 (fun _ => B.2) (B.2 * σ.N i)

variable {num}

theorem disc_mono {x} (h : x ∈ disc num 𝕜 m) (l : m ≤ n) (k : 𝕜 ≤ 𝕜' := by rfl) : x ∈ disc num 𝕜' n := ⟨k h.1, by grw [h.2, l]⟩

theorem disc_mul {x y} (a : x ∈ disc num 𝕜 m) (b : y ∈ disc num 𝕜 n) : x * y ∈ disc num 𝕜 (m + n) :=
  ⟨map_mul num x y ▸ mul_mem a.1 b.1, by grw [map_mul, norm_mul, a.2, b.2, Real.exp_add]⟩

theorem disc_one : 1 ∈ disc num 𝕜 0 := by constructor <;> simp

theorem eventually_large (𝕜 : Coef) (C : ℝ) : ∀ᶠ B : Coef × ℕ in atTop, 𝕜 ≤ B.1 ∧ C ≤ B.2 := (eventually_ge_atTop (𝕜, ⌈C⌉₊)).mono fun _ l => ⟨l.1, Nat.ceil_le.1 l.2⟩

variable (num) in
theorem eventually_disc (x) : ∀ᶠ B : Coef × ℕ in atTop, x ∈ disc num B.1 B.2 :=
  let ⟨𝕜, m⟩ := (Coef.eventually_mem (num x)).exists
  (eventually_large 𝕜 ‖num x‖).mono fun B l => ⟨l.1 m, by linarith [l.2, Real.add_one_le_exp B.2]⟩

section
variable {f g : MvPowerSeries ι Qbar}

theorem grows_mono (h : f ∈ grows num 𝕜 ρ m) (l : m ≤ n) (r : ρ ≤ ρ' := by rfl) (k : 𝕜 ≤ 𝕜' := by rfl) : f ∈ grows num 𝕜' ρ' n :=
  fun d => disc_mono (h d) (add_le_add l (weight_le_weight r d)) k

omit [Fintype ι] in
theorem grows_mul (a : f ∈ grows num 𝕜 ρ m) (b : g ∈ grows num 𝕜 ρ n) : f * g ∈ grows num 𝕜 ρ (m + n) := fun d => by
  classical
  rw [coeff_mul]
  exact sum_mem fun p h => disc_mono (disc_mul (a _) (b _)) (by rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 h, map_add]; linarith)

omit [Fintype ι] in
theorem grows_monomial {d c} (h : c ∈ disc num 𝕜 (n + weight ρ d)) : monomial d c ∈ grows num 𝕜 ρ n := fun e => by
  classical rw [coeff_monomial]; split <;> simp_all

omit [Fintype ι] in
theorem grows_one : 1 ∈ grows num 𝕜 ρ 0 := grows_monomial (by simpa using disc_one)

omit [Fintype ι] in
theorem grows_smul {c} (a : c ∈ disc num 𝕜 m) (b : f ∈ grows num 𝕜 ρ n) : c • f ∈ grows num 𝕜 ρ (m + n) := fun d => add_assoc m n _ ▸ disc_mul a (b d)

omit [Fintype ι] in
theorem grows_prod {s : Multiset (MvPowerSeries ι Qbar)} (h : ∀ f ∈ s, f ∈ grows num 𝕜 ρ n) : s.prod ∈ grows num 𝕜 ρ (s.card * n) := by
  induction s using Multiset.induction with
  | empty => simpa using grows_one
  | cons f s ih => rw [Multiset.forall_mem_cons] at h; simpa [add_mul, add_comm] using grows_mul h.1 (ih h.2)

namespace Converges

theorem of (h : f ∈ grows num 𝕜 ρ n) : Converges num f := by
  filter_upwards [eventually_large 𝕜 n, eventually_all.2 fun i => eventually_large 𝕜 (ρ i)] with B a b
  exact grows_mono h a.2 (fun i => (b i).2) a.1

theorem add (a : Converges num f) (b : Converges num g) : Converges num (f + g) := (a.and b).mono fun _ h => add_mem h.1 h.2
theorem sub (a : Converges num f) (b : Converges num g) : Converges num (f - g) := (a.and b).mono fun _ h => sub_mem h.1 h.2
theorem mul (a : Converges num f) (b : Converges num g) : Converges num (f * g) := let ⟨_, a, b⟩ := (a.and b).exists; of (grows_mul a b)

protected theorem monomial (d : ι →₀ ℕ) (c) : Converges num (monomial d c) :=
  let ⟨B, h⟩ := (eventually_disc num c).exists; of (grows_monomial (𝕜 := B.1) (n := B.2) (ρ := fun _ => 0) (by simpa))

theorem smul (a : Converges num f) (c : Qbar) : Converges num (c • f) := smul_eq_C_mul f c ▸ (Converges.monomial 0 c).mul a

theorem sum {α : Type} {s : Finset α} {f : α → MvPowerSeries ι Qbar} (h : ∀ a ∈ s, Converges num (f a)) : Converges num (∑ a ∈ s, f a) :=
  (s.eventually_all.2 h).mono fun _ => sum_mem

theorem ofMatrix (P : Matrix ι' ι Qbar) (i) : Converges num (Germ.ofMatrix P i) := sum fun _ _ => (Converges.monomial _ 1).smul _

theorem eventually_small (h : Converges num f) (p : ∀ i, 0 < ω i) (z : ∀ d, weight ω d ≤ m → coeff d f = 0) (n : ℝ) :
    ∀ᶠ B : Coef × ℕ in atTop, f ∈ grows num B.1 ((B.2 : ℝ) • ω) (n - B.2 * m) := by
  obtain ⟨⟨𝕜, B⟩, h⟩ := h.exists
  obtain ⟨C, -, c⟩ := exists_degree_le p
  obtain ⟨m', gap, l : m < m'⟩ := ((((finite_weight_lt p (m + 1)).inter_of_left {d | m < weight ω d}).eventually_all.2 fun d h => eventually_le_nhds h.2).and
    (eventually_le_nhds (lt_add_one m)) |>.filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Set.Ioi m))).exists
  filter_upwards [eventually_large 𝕜 (C * B), eventually_large 𝕜 ((B + C * B * m' - n) / (m' - m))] with t a b d
  obtain k | k := le_or_gt (weight ω d) m
  · simp [z d k]
  have g : m' ≤ weight ω d := (lt_or_ge _ _).elim (fun h => gap.1 d ⟨h, k⟩) gap.2.trans
  refine disc_mono (h d) ?_ a.1
  grw [weight_const, weight_smul, c]
  nlinarith [(div_le_iff₀ (sub_pos.2 l)).1 b.2, mul_le_mul_of_nonneg_right a.2 (sub_nonneg.2 g)]

theorem eventually_tiny (h : Converges num f) (z : constantCoeff f = 0) (n : ℝ) : ∀ᶠ B : Coef × ℕ in atTop, f ∈ grows num B.1 (fun _ => B.2) n := by
  simpa [Pi.smul_def] using h.eventually_small (ω := fun _ => 1) (m := 0) (by simp) (by simp [Finsupp.degree_eq_zero_iff, z]) n

theorem inv (h : Converges num f) : Converges num f⁻¹ := by
  classical
  obtain ⟨A, c⟩ := (eventually_disc num (constantCoeff f)⁻¹).exists
  obtain ⟨B, b, l⟩ := (((h.sub (.monomial 0 (constantCoeff f))).eventually_tiny (by simp) (-A.2)).and (eventually_ge_atTop A)).exists
  replace c := disc_mono c le_rfl l.1
  refine of (𝕜 := B.1) (ρ := fun _ => B.2) (n := A.2) fun d => ?_
  induction d using WellFoundedLT.induction with | _ d ih
  rw [coeff_inv]; split
  · simp_all
  rw [Finset.mul_sum]; refine sum_mem fun p m => ?_
  split
  swap; simp
  obtain rfl := Finset.HasAntidiagonal.mem_antidiagonal.1 m
  have b := b p.1
  rw [map_sub, coeff_monomial_ne (by rintro e; simp_all), sub_zero] at b
  exact disc_mono (disc_mul (neg_mem c) (disc_mul b (ih _ ‹_›))) (by rw [map_add]; linarith)

end Converges

theorem eventually_mono {x : Germ ι' ι Qbar} (h : ∀ i, Converges num (x i)) (C : ℝ) :
    ∀ᶠ B : Coef × ℕ in atTop, ∀ d, x.mono d ∈ grows num B.1 (fun _ => B.2) (-(d.degree * C)) := by
  filter_upwards [eventually_all.2 fun i => (h i).eventually_tiny (by simp) (-C)] with B h d
  induction d using exponent_induction with
  | zero => simpa using grows_one
  | step d i ih => simpa [add_mul, add_comm] using grows_mul ih (h i)

theorem exists_grows_pull {x : Germ ι' ι Qbar} (h : ∀ i, Converges num (x i)) (𝕜 : Coef) (C : ℝ) :
    ∃ 𝕜' ρ, ∀ {n f}, f ∈ grows num 𝕜 (fun _ => C) n → x.pull f ∈ grows num 𝕜' ρ n := by
  obtain ⟨B, b, l, -⟩ := ((eventually_mono h C).and (eventually_large 𝕜 0)).exists
  refine ⟨B.1, fun _ => B.2, fun m e => ?_⟩
  rw [x.coeff_pull]; exact sum_mem fun d _ => disc_mono (disc_mul (disc_mono (m d) le_rfl l) (b d e)) (by simp only [weight_const]; linarith)

theorem Converges.pull (a : Converges num f) {x : Germ ι' ι Qbar} (h : ∀ i, Converges num (x i)) : Converges num (x.pull f) :=
  let ⟨B, a⟩ := a.exists; let ⟨_, _, k⟩ := exists_grows_pull h B.1 B.2; .of (k a)
end

namespace Mild
variable {f g : ∀ i, κ i → MvPowerSeries ι Qbar}

theorem of (C : ℝ) (h : ∀ᶠ i in σ.𝒰, ∀ u, f i u ∈ grows num 𝕜 ρ (C * σ.N i)) : Mild num f := by
  filter_upwards [eventually_large 𝕜 C, eventually_all.2 fun i => eventually_large 𝕜 (ρ i)] with B a b
  exact h.mono fun i h u => grows_mono (h u) (by grw [a.2]) (fun i => (b i).2) a.1

theorem const {f : MvPowerSeries ι Qbar} (h : Converges num f) : Mild num fun i (_ : κ i) => f :=
  h.mono fun _ h => .of_forall fun i _ => grows_mono h (le_mul_of_one_le_right (by simp) (mod_cast σ.N_pos i))

omit [Fintype ι] in
theorem of_mem (h : Mild num f) {g : ∀ i, μ i → MvPowerSeries ι Qbar} (k : ∀ᶠ i in σ.𝒰, ∀ S : AddSubgroup _, (∀ u, f i u ∈ S) → ∀ v, g i v ∈ S) : Mild num g :=
  h.mono fun _ h => by filter_upwards [h, k] with i h k using k _ h

omit [Fintype ι] in
theorem comp (h : Mild num f) (e : ∀ i, μ i → κ i) : Mild num fun i v => f i (e i v) := h.of_mem (.of_forall fun _ _ h _ => h _)

theorem mul (a : Mild num f) (b : Mild num g) : Mild num fun i u => f i u * g i u :=
  let ⟨B, a, b⟩ := (a.and b).exists
  of (𝕜 := B.1) (ρ := fun _ => B.2) (B.2 + B.2) (by filter_upwards [a, b] with i a b u; rw [add_mul]; exact grows_mul (a u) (b u))

theorem pull (a : Mild num f) {x : Germ ι' ι Qbar} (h : ∀ i, Converges num (x i)) : Mild num fun i u => x.pull (f i u) :=
  let ⟨B, a⟩ := a.exists; let ⟨_, _, k⟩ := exists_grows_pull h B.1 B.2; of _ (a.mono fun _ a u => k (a u))

theorem prod {α : Type} {s : Set α} (fin : s.Finite) {g : α → MvPowerSeries ι Qbar} (c : ∀ a ∈ s, Converges num (g a)) (C : ℝ)
    (h : ∀ᶠ i in σ.𝒰, ∀ u, ∃ m : Multiset α, (∀ a ∈ m, a ∈ s) ∧ m.card ≤ C * σ.N i ∧ (m.map g).prod = f i u) : Mild num f := by
  obtain ⟨B, b⟩ := (fin.eventually_all.2 c).exists
  refine of (𝕜 := B.1) (ρ := fun _ => B.2) (C * B.2) (h.mono fun i h u => ?_)
  obtain ⟨m, a, l, e⟩ := h u
  exact e ▸ grows_mono (grows_prod (Multiset.forall_mem_map_iff.2 fun x h => b x (a x h))) (by grw [Multiset.card_map, l, mul_right_comm])

end Mild
end SteinbergForms.Theta

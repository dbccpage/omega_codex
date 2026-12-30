import Gln.GaussianModel.SteinbergForms.Canonical.Langton.WideSectionCones
import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.InfiniteMarkovInequality

noncomputable section
namespace SteinbergForms.Canonical.Langton
open CategoryTheory Round Cx Filter Finset
open Theory
open scoped NNReal

variable {σ : Type} {n : ℕ}

def omit' (k : Fin n) : List ℝ≥0 := omitted k (n - (k + 1))
def IsShort (n : ℕ) (γ : List ℝ≥0) : Prop := γ.length ≤ n ∧ ∀ a ∈ γ, a ≤ n + 1
theorem isShort_rates : IsShort n (rates 0 n) := ⟨by simp, fun _ m => (mem_rates m).2.trans (by simp)⟩

theorem isShort_omit (k : Fin n) : IsShort n (omit' k) := ⟨by simp [omit', omitted]; omega, fun a m => by
  obtain m | m := List.mem_append.1 m <;> exact (mem_rates m).2.trans (by norm_cast; omega)⟩

variable (σ n) in
theorem exists_control (c : ℕ) : ∃ (d : ℕ) (C : ℝ≥0), ∀ {𝔅 : Bundles σ} [𝔅.Perfect] {K : Theory 𝔅}, K.Dim n → ∀ Z j t {γ}, IsShort n γ →
    ((K.IteratedDerivative γ).tw j t).Small Z c (C * ∑ i ∈ Icc (j - d) (j + d), ∑ k : Fin n, ((K.IteratedDerivative (omit' k)).tw i t).h Z) := by
  let e := c + n * (reach n + 1) + n
  refine ⟨e + 4 * n, (cost n + (n + 1)) ^ n * (spread n e * ∑ k ∈ Iic n, lagrange n k), fun {𝔅 _ K} d Z j t γ s => ?_⟩
  have := d.tame
  generalize h : ∑ i ∈ Icc (j - (e + 4 * n : ℕ)) (j + (e + 4 * n : ℕ)), ∑ k : Fin n, ((K.IteratedDerivative (omit' k)).tw i t).h Z = m
  have p : 0 ≤ m := h ▸ sum_nonneg fun _ _ => sum_nonneg (by simp)
  have a := (d.tw j (t - n)).small (F := Z) (c := e) (m := (∑ k ∈ Iic n, lagrange n k : ℝ≥0) * m) (by positivity) fun i u k l => by
    let Φ : System 𝔅 := ⟨PUnit, fun _ => Z, fun _ _ f => f = 𝟙 _, fun _ => rfl, by simp +contextual⟩
    have := Φ.size (d.tw (j + i) t) p (fun k r o b v => .of_le fun _ => by
      grw [← h, ← single_le_sum (a := j + i + b) (fun _ _ => sum_nonneg (by simp)) (by rw [mem_Icc]; omega), ← single_le_sum (a := ⟨k, by omega⟩) (by simp) (by simp)]
      simp [omit', ← o, Φ]) (n - k) ⟨⟩
    grw [← single_le_sum (a := n - k) (by simp) (by simp)]
    exact le_of_forall_pos_le_add (by simpa [Φ, l.le, sub_add_eq_add_sub, add_sub_assoc] using this)
  have b := (d.tw j t).small_dim_iteratedDerivative (c := c) s.2 (by
    simpa only [tw_tw, add_zero, sub_add_cancel] using a.tw 0 (t := n) n (by simp) (k := c + γ.length * (reach n + 1)) (by grw [s.1]))
  refine fun i u r v => (iteratedDerivative_tw K .. ▸ b i u r v).trans ?_
  grw [s.1]; simp [mul_assoc]; exact le_add_of_nonneg_of_le (by simp) (by simp)

variable {𝔅 : Bundles σ}

def CohomologyTendsToZero (K : Theory 𝔅) (F : ℕ → Cx 𝔅) (P : ℤ → ℝ → Prop) : Prop :=
  ∀ c : ℕ, ∀ ε > 0, ∀ᶠ i in atTop, ∀ j (t : ℝ), j.natAbs ≤ c → |t| ≤ c → P j t → (K.tw j t).h (F i) ≤ ε

theorem CohomologyTendsToZero.gone {K : Theory 𝔅} {F P j t} (h : CohomologyTendsToZero K F P) (p : P j t := by constructor <;> first | omega | linarith) : Gone atTop (fun _ => K) F j t :=
  fun ε z => (h (j.natAbs + ⌈|t|⌉₊) ε z).mono fun _ h => h j t (by omega) (Nat.ceil_le.1 (by omega)) p

variable (σ n) in
theorem exists_vanishes : ∃ τ > 0, ∀ {𝔅 : Bundles σ} [𝔅.Perfect] {K : Theory 𝔅}, K.Dim n → ∀ {Z} j t t', |t' - t| ≤ τ →
    (∀ k : Fin n, ∀ a ≤ j, Gone atTop (fun _ : ℕ => K.IteratedDerivative (omit' k)) Z a t) → (∀ k : Fin n, ∀ a > j, Gone atTop (fun _ : ℕ => K.IteratedDerivative (omit' k)) Z a t') →
      CohomologyTendsToZero (K.IteratedDerivative (rates 0 n)) Z ⊤ := by
  obtain ⟨e, C, h⟩ := exists_control σ n (reach n + 1)
  obtain ⟨i, small⟩ := (eventually_η ((3 * e + 1) * (n * (cost n * C))) one_half_pos).exists
  refine ⟨η i, η_pos i, fun {𝔅 _ K} d Z j t t' u lo hi => ?_⟩
  have p := η_pos i
  have nn (s : Finset ℤ) (r) (a) (_ : a ∈ s) : 0 ≤ ∑ k : Fin n, ((K.IteratedDerivative (omit' k)).tw a t).h (Z r) := sum_nonneg (by simp)
  have top (k : Fin n) (a) (l : j + e < a) : Gone atTop (fun _ : ℕ => K.IteratedDerivative (omit' k)) Z a t :=
    ((Tiny.sum fun b (m : b ∈ Icc (a - e) (a + e)) => .sum fun k (_ : k ∈ univ) => hi k b (by rw [mem_Icc] at m; omega)).mul C.coe_nonneg).mono fun r => by
      simpa using h d (Z r) a t' (isShort_omit k) 0 (by simp) (t - t') (by grw [abs_sub_comm, u, η_le]; simp)
  let μ r := ∑ a ∈ Icc (j - e) (j + 2 * e), ∑ k : Fin n, ((K.IteratedDerivative (omit' k)).tw a t).h (Z r)
  have mid (k : Fin n) (a : ℤ) : Tiny atTop fun r => ((K.IteratedDerivative (omit' k)).tw a t).h (Z r) - η i * (cost n * (C * μ r)) := by
    have o r : 0 ≤ η i * (cost n * (C * μ r)) := by have : 0 ≤ μ r := sum_nonneg (nn _ r); positivity
    obtain l | l := le_or_gt a j; exact (lo k a l).mono fun r => sub_le_self _ (o r)
    obtain v | v := lt_or_ge (j + e) a; exact (top k a v).mono fun r => sub_le_self _ (o r)
    refine (hi k a l).mono fun r => ?_
    grw [h_le_near ((d.dim_iteratedDerivative _).tw a t) (h d (Z r) a t (isShort_omit k)) u, sum_le_sum_of_subset_of_nonneg
      (Icc_subset_Icc (by omega : j - e ≤ _) (by omega : _ ≤ j + 2 * e)) fun a m _ => nn _ r a m]
    simp [μ]
  have all : Tiny atTop μ := ((Tiny.sum fun a (_ : a ∈ Icc (j - e) (j + 2 * e)) => .sum fun k (_ : k ∈ univ) => mid k a).mul zero_le_two).mono fun r => by
    have := mul_le_mul_of_nonneg_right small.le (show 0 ≤ μ r from sum_nonneg (nn _ r))
    simp only [sum_sub_distrib, sum_const, show #(Icc (j - e) (j + 2 * e)) = 3 * e + 1 by simp; omega]
    change _ ≤ 2 * (μ r - _); simp; linarith
  intro c ε z
  obtain ⟨e, C', h⟩ := exists_control σ n (c + ⌈|t|⌉₊)
  have g (a : ℤ) (k : Fin n) := ((mid k a).add (((all.mul C.coe_nonneg).mul (cost n).coe_nonneg).mul p.le)).mono fun _ => (sub_add_cancel ..).ge
  refine ((Tiny.sum fun a (_ : a ∈ Icc (0 - e : ℤ) (0 + e)) => .sum fun k (_ : k ∈ univ) => g a k).mul C'.coe_nonneg ε z).mono fun r l a s x y _ => .trans ?_ l
  simpa using (h d (Z r) 0 t isShort_rates).tw 0 (t := -t) ⌈|t|⌉₊ (by simpa using Nat.le_ceil _) le_rfl (by simp) a x s y

structure IsSharp (K : Theory 𝔅) [𝔅.Perfect] (n : ℕ) (j : ℤ) (T : ℝ) {A E : ℕ → Cx 𝔅} (f : ∀ i, A i ⟶ E i) : Prop where
  low : CohomologyTendsToZero (K.IteratedDerivative (rates 0 n)) A (j < · ∧ T ≤ ·)
  high : CohomologyTendsToZero (K.IteratedDerivative (rates 0 n)) (cone <| f ·) (· ≤ j ∧ · ≤ T)
  low' (k : Fin n) : CohomologyTendsToZero (K.IteratedDerivative (omit' k)) A (j < · ∧ T ≤ ·)
  high' (k : Fin n) : CohomologyTendsToZero (K.IteratedDerivative (omit' k)) (cone <| f ·) (· < j ∧ · ≤ T)

theorem exists_sharp [𝔅.Perfect] {K : Theory 𝔅} (h : K.Cells) (d : K.Passes n) (j T) (E : ℕ → Cx 𝔅) : ∃ (A : ℕ → Cx 𝔅) (f : ∀ i, A i ⟶ E i), IsSharp K n j T f := by
  have := d.dim.tame
  choose p e using fun i => h.sharp d (j₀ := j) (t₀ := T) rfl (E i) (insert (rates 0 n) (univ.image (@omit' n))) i (η_pos i)
  have g {γ F} {P : ℤ → ℝ → Prop} (h : ∀ i a t, P a t → (a - j).natAbs ≤ i → |t - T| ≤ i → (((K.tw j T).IteratedDerivative γ).tw (a - j) (t - T)).h (F i) ≤ 2 * (0 + η i)) :
      CohomologyTendsToZero (K.IteratedDerivative γ) F P := fun c ε z => by
    filter_upwards [eventually_η 2 z, eventually_ge_atTop (c + j.natAbs), eventually_ge_atTop ⌈c + |T|⌉₊] with i x y u a t v w q
    exact le_trans (by simpa [mul_comm] using h i a t q (by omega) (by grw [abs_sub, w, Nat.ceil_le.1 u])) x.le
  have low {γ} (m) (a : Above γ (rates 0 n)) : CohomologyTendsToZero (K.IteratedDerivative γ) (p · |>.X) (j < · ∧ T ≤ ·) := g fun i _ _ q u v =>
    ((e i γ m _ u _ v 0).1 (kills_core_lowComplexes a (sub_pos.2 q.1) (sub_nonneg.2 q.2)).bound).trans (by linarith [η_pos i])
  refine ⟨_, (p · |>.b), low (by simp) .rfl, g fun i _ _ q u v => (e i _ (by simp) _ u _ v 0).2
    (high (h.spanned.tw j T) .rfl (fun _ m => (mem_rates m).1) (sub_nonpos.2 q.1) (sub_nonpos.2 q.2)),
    fun k => low (by simp) ?_, fun k => g fun i _ _ q u v => (e i _ (by simp) _ u _ v 0).2 ?_⟩
  · convert above_omitted k (n - (k + 1)) using 2; rfl; omega
  · have := high_omitted (E := E i) (h.spanned.tw j T) k (n - (k + 1)) (sub_neg.2 q.1) (sub_nonpos.2 q.2)
    rwa [Nat.add_sub_cancel' k.2] at this

variable (σ n) in
theorem exists_cuts : ∃ m > 0, ∃ k, ∀ {𝔅 : Bundles σ} [𝔅.Perfect] {K N : Theory 𝔅} {C}, K.Cells → K.Passes n → Bounds N (K.IteratedDerivative (rates 0 n)) (n * η k) C → HasCuts N m := by
  obtain ⟨τ, p, null⟩ := exists_vanishes σ n
  have o : 0 < τ / 21 := by positivity
  obtain ⟨k, small⟩ := (eventually_η n o).exists
  refine ⟨_, o, k, fun {𝔅 _ K N C} h d B j T E => ?_⟩
  obtain ⟨A, f, s⟩ := exists_sharp h d j T E
  obtain ⟨A', g, u⟩ := exists_sharp h d (j + 1) (T - τ) A
  obtain ⟨Z, e, v⟩ := exists_sharp h d (j - 1) (T + τ) (cone <| f ·)
  have x := null d.dim j (T - τ) T (by simp [abs_of_pos p]) (fun k _ _ => (u.high' k).gone) fun k _ _ => Gone.cone g (u.low' k).gone (s.low' k).gone
  have y := null d.dim (j - 1) T (T + τ) (by simp [abs_of_pos p]) (fun k _ _ => Gone.source e (s.high' k).gone (v.high' k).gone) fun k _ _ => (v.low' k).gone
  have wide {F G H P Q a t} (g : CohomologyTendsToZero (K.IteratedDerivative (rates 0 n)) G P) (h : CohomologyTendsToZero (K.IteratedDerivative (rates 0 n)) H Q) (b)
      (l : ∀ i (K : Theory 𝔅), K.h (F i) ≤ K.h (G i) + (K.tw b 0).h (H i)) (q : ∀ r, 0 ≤ r → r ≤ τ / 21 → P a (t + r) ∧ Q (a + b) (t + r)) :
      Gone late (fun _ => N) F a t := fun ε z => by
    obtain ⟨θ, z, w⟩ := exists_pos_mul_lt z (2 * C)
    let c := a.natAbs + b.natAbs + ⌈|t| + τ / 21⌉₊
    refine Nat.hyperfilter_le_atTop (((g c θ z).and (h c θ z)).mono fun i ⟨g, h⟩ => (B.tensor _ _ (θ + θ) fun r m => ?_).trans (by linarith))
    have n : r ≤ τ / 21 := by linarith [m.2]
    have v : |t + r| ≤ c := by grw [abs_add_le, abs_of_nonneg m.1, n]; exact Nat.ceil_le.1 (by omega)
    grw [← twist, ← tw, tw_tw, l, tw_tw, add_zero, add_zero, g _ _ (by omega) v (q r m.1 n).1, h _ _ (by omega) v (q r m.1 n).2]
  refine ⟨A, f, fun a t _ _ => wide s.low x 0 (by simp) ?_, fun a t _ _ => wide u.low x 0 (fun i K => by grw [h_le_cone _ (g i), le_source, tw_zero]) ?_,
    fun a t _ _ => wide s.high x 0 (by simp) ?_, fun a t _ _ => wide v.high y 0 (fun i K => by grw [h_le_cone _ (e i), le_source, tw_zero, add_comm]) ?_⟩ <;>
    exact fun _ _ _ => ⟨⟨by omega, by linarith⟩, trivial⟩

attribute [ext] Invariant

theorem Balanced.smul {K : Theory 𝔅} {W δ r} {S : Sides 𝔅 r} (β : Balanced K W δ S) (c : ℝ≥0) : Balanced (c • K) W (c • δ) S := by
  obtain ⟨_, h, e⟩ := β.exists_limit (K' := c • K) (l := pure ()) (fun _ => c) (fun _ => 𝔅.unit) (w := 0) (M := c) (by simp) (by simp) (by simp)
  convert h; ext F; exact tendsto_nhds_unique (by simp) (e F)

variable (σ n) in
theorem langton [Finite σ] : ∃ r ∈ Set.Ioc 0 (1 / 2), ∀ W : Window σ, W.Within r → ∃ (U : Window σ) (C : ℕ),
    ∀ {𝔅 : Bundles σ} [𝔅.Perfect] {K : Theory 𝔅} {δ} {S : Sides 𝔅 r}, Divisible 𝔅 → K.Cells → K.Passes n → Balanced K W δ S →
      ∀ F, Positive F → |δ F| ≤ C * defect K U F := by
  classical
  obtain ⟨m, p, k, cuts⟩ := exists_cuts σ n
  obtain ⟨r, ⟨o, le⟩, z⟩ : ∃ r : ℝ, ((2 * n + 1) * r < m ∧ r ≤ 1 / 2) ∧ 0 < r := (((((continuous_const_mul _).tendsto 0).eventually_lt_const (by simpa)).and
    (eventually_le_nhds one_half_pos)).filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := .Ioi 0))).exists
  refine ⟨r, ⟨z, le⟩, fun W w => ?_⟩
  by_contra! h
  choose 𝔅 P K δ S Q cells d β F pos h using fun i : Window σ × ℕ => h i.1 i.2
  have e i : 0 < |δ i (F i)| := (mul_nonneg (by simp) (size_nonneg ..)).trans_lt (h i)
  let c i : ℝ≥0 := (|δ i (F i)|).toNNReal⁻¹
  obtain ⟨N, x, y, u⟩ := exists_wide (l := atTop) (S := S) Q (fun i => (d i).dim.smul (c i)) k (rates 0 n) fun _ m => (mem_rates m).1
  have := u (unique_of_cuts ⟨z.le, p, n, x, o.le⟩ w fun i => cuts (C := (y i).choose * c i) (cells i) (d i) fun F m h => by
      have := (d i).dim.tame
      have s γ : (c i • K i).IteratedDerivative γ = c i • (K i).IteratedDerivative γ := by induction γ <;> simp [*]
      exact ((y i).choose_spec F (c i * m) fun t u => by grw [s, smul_tw, Theory.h, smul_ρ, ← h t (by simpa using u)]).trans_eq (mul_assoc ..).symm)
    (fun i => c i • δ i) (fun i => (β i).smul _) F pos fun j n v ε z => by
      filter_upwards [eventually_ge_atTop (({(j, v)} : Window σ), ⌈ε⁻¹⌉₊)] with i l
      have := (h i).le
      grw [defect, size, ← single_le_sum (a := (j, v)) (by simp) (by simpa [n] using l.1), ← Nat.ceil_le.1 l.2] at this
      · simpa [c, inv_mul_le_iff₀ (e i), mul_comm ε, inv_mul_le_iff₀ z] using this
      simp
  obtain ⟨i, l⟩ := (this _ one_half_pos).exists
  simp [c, (e i).ne'] at l; linarith

end SteinbergForms.Canonical.Langton

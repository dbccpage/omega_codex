import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.FormalMaps

noncomputable section

namespace SteinbergForms.Legs.Congr
open Abelian MvPowerSeries Filter Topology
open scoped NNReal

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] {R : Type} [CommRing R] {v : Valuation R ℝ≥0} {ρ ρ₁ : ι → ℝ≥0} {ρ' : κ → ℝ≥0} {c c' θ : ℝ≥0}
  {f g : MvPowerSeries ι R}

attribute [scoped instance 2000] AddCommGroup.toIntModule Ring.toIntAlgebra

scoped instance (priority := 3000) instModuleIntForallMvPowerSeries : Module ℤ (μ → MvPowerSeries ι R) := Algebra.toModule

def rad (ρ : ι → ℝ≥0) (d : ι →₀ ℕ) : ℝ≥0 := ∏ i, ρ i ^ d i

@[simp] theorem rad_zero : rad ρ 0 = 1 := by simp [rad]
@[simp] theorem rad_one (d : ι →₀ ℕ) : rad 1 d = 1 := by simp [rad]
@[simp] theorem rad_add (d e) : rad ρ (d + e) = rad ρ d * rad ρ e := by simp [rad, pow_add, Finset.prod_mul_distrib]
@[simp] theorem rad_single (i k) : rad ρ (.single i k) = ρ i ^ k := by classical simp [rad, Finsupp.single_apply]
theorem rad_const (d : ι →₀ ℕ) : rad (fun _ => c) d = c ^ d.degree := by rw [rad, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
theorem rad_pos (h : ∀ i, 0 < ρ i) (d) : 0 < rad ρ d := Finset.prod_pos fun i _ => pow_pos (h i) _
theorem rad_mono (h : ρ ≤ ρ₁) (d) : rad ρ d ≤ rad ρ₁ d := Finset.prod_le_prod fun i _ => pow_le_pow_left' (h i) _

variable (v) in
def IsBoundedOnPolydisc (ρ : ι → ℝ≥0) (c : ℝ≥0) (f : MvPowerSeries ι R) : Prop := ∀ d, v (coeff d f) * rad ρ d ≤ c

theorem le_one_iff : IsBoundedOnPolydisc v 1 c f ↔ ∀ d, v (coeff d f) ≤ c := by simp [IsBoundedOnPolydisc]

namespace IsBoundedOnPolydisc

theorem coeff_le (h : IsBoundedOnPolydisc v 1 c f) : ∀ d, v (coeff d f) ≤ c := le_one_iff.1 h
theorem mono (h : IsBoundedOnPolydisc v ρ c f) (l : c ≤ c') : IsBoundedOnPolydisc v ρ c' f := fun d => (h d).trans l
theorem anti (h : IsBoundedOnPolydisc v ρ₁ c f) (l : ρ ≤ ρ₁) : IsBoundedOnPolydisc v ρ c f := fun d => (mul_le_mul' le_rfl (rad_mono l d)).trans (h d)
theorem congr (h : IsBoundedOnPolydisc v ρ c f) (e : f = g) : IsBoundedOnPolydisc v ρ c g := e ▸ h
protected theorem zero : IsBoundedOnPolydisc v ρ c 0 := by simp [IsBoundedOnPolydisc]
protected theorem neg (h : IsBoundedOnPolydisc v ρ c f) : IsBoundedOnPolydisc v ρ c (-f) := by simpa [IsBoundedOnPolydisc] using h

theorem sum_le {β : Type*} {s : Finset β} {x : β → R} {r : ℝ≥0} (h : ∀ b ∈ s, v (x b) * r ≤ c) : v (∑ b ∈ s, x b) * r ≤ c := by
  obtain rfl | p := eq_zero_or_pos r
  · simp
  · exact (le_div_iff₀ p).1 (v.map_sum_le fun b m => (le_div_iff₀ p).2 (h b m))

protected theorem sum {β : Type*} {s : Finset β} {f : β → MvPowerSeries ι R} (h : ∀ b ∈ s, IsBoundedOnPolydisc v ρ c (f b)) : IsBoundedOnPolydisc v ρ c (∑ b ∈ s, f b) := fun d => by
  rw [map_sum]; exact sum_le fun b m => h b m d

protected theorem add (h : IsBoundedOnPolydisc v ρ c f) (h' : IsBoundedOnPolydisc v ρ c g) : IsBoundedOnPolydisc v ρ c (f + g) := by
  simpa using IsBoundedOnPolydisc.sum (v := v) (ρ := ρ) (c := c) (s := .univ) (f := ![f, g]) (by simp [h, h'])

protected theorem sub (h : IsBoundedOnPolydisc v ρ c f) (h' : IsBoundedOnPolydisc v ρ c g) : IsBoundedOnPolydisc v ρ c (f - g) := sub_eq_add_neg f g ▸ h.add h'.neg
theorem of_sub (h : IsBoundedOnPolydisc v ρ c (f - g)) (h' : IsBoundedOnPolydisc v ρ c g) : IsBoundedOnPolydisc v ρ c f := by simpa using h.add h'
theorem symm (h : IsBoundedOnPolydisc v ρ c (f - g)) : IsBoundedOnPolydisc v ρ c (g - f) := by simpa using h.neg
theorem trans {k} (h : IsBoundedOnPolydisc v ρ c (f - g)) (h' : IsBoundedOnPolydisc v ρ c (g - k)) : IsBoundedOnPolydisc v ρ c (f - k) := by simpa using h.add h'

protected theorem mul (h : IsBoundedOnPolydisc v ρ c f) (h' : IsBoundedOnPolydisc v ρ c' g) : IsBoundedOnPolydisc v ρ (c * c') (f * g) := fun d => by
  classical
  rw [coeff_mul]
  refine sum_le fun b m => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 m, map_mul, rad_add, mul_mul_mul_comm]
  exact mul_le_mul' (h _) (h' _)

theorem one_mul (h : IsBoundedOnPolydisc v ρ 1 f) (h' : IsBoundedOnPolydisc v ρ c g) : IsBoundedOnPolydisc v ρ c (f * g) := by simpa using h.mul h'
theorem mul_one (h : IsBoundedOnPolydisc v ρ c f) (h' : IsBoundedOnPolydisc v ρ 1 g) : IsBoundedOnPolydisc v ρ c (f * g) := by simpa using h.mul h'

protected theorem monomial (d) (r : R) : IsBoundedOnPolydisc v ρ (v r * rad ρ d) (monomial d r) := fun e => by
  classical
  rw [coeff_monomial]; split_ifs with h <;> simp [h]

protected theorem C (r : R) : IsBoundedOnPolydisc v ρ (v r) (C r) := by simpa using IsBoundedOnPolydisc.monomial (v := v) (ρ := ρ) 0 r
protected theorem one : IsBoundedOnPolydisc v ρ 1 1 := by simpa using IsBoundedOnPolydisc.C (v := v) (ρ := ρ) 1
protected theorem X (i) : IsBoundedOnPolydisc v ρ (ρ i) (X i) := by simpa [X_def] using IsBoundedOnPolydisc.monomial (v := v) (ρ := ρ) (.single i 1) 1
protected theorem smul {r : R} (l : v r ≤ c') (h : IsBoundedOnPolydisc v ρ c f) : IsBoundedOnPolydisc v ρ (c' * c) (r • f) := smul_eq_C_mul f r ▸ ((IsBoundedOnPolydisc.C r).mono l).mul h
theorem one_smul {r : R} (l : v r ≤ 1) (h : IsBoundedOnPolydisc v ρ c f) : IsBoundedOnPolydisc v ρ c (r • f) := by simpa using h.smul l

protected theorem pow (h : IsBoundedOnPolydisc v ρ c f) : ∀ k : ℕ, IsBoundedOnPolydisc v ρ (c ^ k) (f ^ k)
  | 0 => by simpa using IsBoundedOnPolydisc.one
  | k + 1 => by simpa only [pow_succ] using (h.pow k).mul h

theorem map_iff {σ : R →+* R} (e : ∀ x, v (σ x) = v x) : IsBoundedOnPolydisc v ρ c (f.map σ) ↔ IsBoundedOnPolydisc v ρ c f := by simp [IsBoundedOnPolydisc, e]

theorem of_deep {n} (h : IsBoundedOnPolydisc v 1 1 f) (m : f ∈ deep ι R n) (l : ∀ i, ρ i ≤ θ) (t : θ ≤ 1) : IsBoundedOnPolydisc v ρ (θ ^ n) f := fun d => by
  obtain o | o := lt_or_ge d.degree n
  · simp [mem_deep.1 m d o]
  · exact (mul_le_of_le_one_left' (h.coeff_le d)).trans ((rad_mono l d).trans ((rad_const d).trans_le (pow_le_pow_right_of_le_one' t o)))

theorem of_iter {β : Type*} {f : β → MvPowerSeries ι R} {r : β → ℝ≥0} (t : θ < 1) (b : ∀ a, IsBoundedOnPolydisc v ρ (c' / r a) (f a))
    (h : ∀ M, (∀ a, IsBoundedOnPolydisc v ρ (M / r a) (f a)) → ∀ a, IsBoundedOnPolydisc v ρ (max c (θ * M) / r a) (f a)) (a) : IsBoundedOnPolydisc v ρ (c / r a) (f a) := fun d => by
  have k (k : ℕ) : ∀ a, IsBoundedOnPolydisc v ρ (max c (θ ^ k * c') / r a) (f a) := by
    induction k with
    | zero => exact fun a => (b a).mono (by gcongr; simp)
    | succ k ih =>
      refine fun a => (h _ ih a).mono (div_le_div_of_nonneg_right (max_le (le_max_left ..) ?_) bot_le)
      rw [mul_max, pow_succ', mul_assoc]
      exact max_le_max (mul_le_of_le_one_left' t.le) le_rfl
  simpa using ge_of_tendsto' (((tendsto_const_nhds (x := c)).max ((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one t).mul_const c')).div_const (r a))
    fun j => k j a d

theorem of_lt_one {n : ℕ} (h : ∀ᶠ r in 𝓝[<] (1 : ℝ≥0), ∃ ρ, (∀ i, r ^ n ≤ ρ i) ∧ IsBoundedOnPolydisc v ρ (c / r ^ n) f) : IsBoundedOnPolydisc v 1 c f := le_one_iff.2 fun d => by
  have : (𝓝[<] (1 : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, one_pos⟩
  have t : Tendsto (· ^ n) (𝓝[<] (1 : ℝ≥0)) (𝓝 (1 ^ n)) := (continuous_pow n).continuousWithinAt
  simpa using le_of_tendsto_of_tendsto ((t.pow d.degree).const_mul (v (coeff d f))) ((tendsto_const_nhds (x := c)).div t (by simp))
    (h.mono fun r ⟨_, l, h⟩ => by simpa [rad_const] using h.anti l d)

theorem exists_top [LinearOrder ι] (h : IsBoundedOnPolydisc v 1 1 f) (l : ∀ i, ρ i ≤ θ) (t : θ < 1) {d} (p : 0 < v (coeff d f) * rad ρ d) :
    ∃ m, ∀ e, v (coeff e f) * rad ρ e ≤ v (coeff m f) * rad ρ m ∧ (toLex m < toLex e → v (coeff e f) * rad ρ e < v (coeff m f) * rad ρ m) := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one p t
  obtain ⟨m, hm, H⟩ := Set.exists_max_image {e | v (coeff d f) * rad ρ d ≤ v (coeff e f) * rad ρ e} (fun e => toLex (v (coeff e f) * rad ρ e, toLex e))
    ((Finsupp.finite_of_degree_le n).subset fun e he => le_of_not_ge fun o => hn.not_ge (le_trans he
      ((mul_le_of_le_one_left' (h.coeff_le e)).trans ((rad_mono l e).trans ((rad_const e).trans_le (pow_le_pow_right_of_le_one' t.le o)))))) ⟨d, le_refl (_ : ℝ≥0)⟩
  refine ⟨m, fun e => ?_⟩
  obtain o | o := lt_or_ge (v (coeff e f) * rad ρ e) (v (coeff m f) * rad ρ m)
  · exact ⟨o.le, fun _ => o⟩
  · obtain ⟨a, b⟩ := (Prod.Lex.toLex_le_toLex.1 (H e (le_trans hm o))).resolve_left o.not_gt
    exact ⟨a.le, fun k => (k.not_ge b).elim⟩

theorem cancel (h : IsBoundedOnPolydisc v ρ c (g * f)) (hg : IsBoundedOnPolydisc v 1 1 g) (hf : IsBoundedOnPolydisc v 1 1 f) (l : ∀ i, ρ i ≤ θ) (t : θ < 1) (p : 0 < c') {d}
    (u : c' ≤ v (coeff d g) * rad ρ d) : IsBoundedOnPolydisc v ρ (c / c') f := fun e => by
  obtain ⟨_, -⟩ := exists_wellFoundedLT ι
  obtain z | z := eq_zero_or_pos (v (coeff e f) * rad ρ e)
  · simp [z]
  obtain ⟨a, A⟩ := hg.exists_top l t (p.trans_le u)
  obtain ⟨b, B⟩ := hf.exists_top l t z
  rw [le_div_iff₀' p]
  refine (mul_le_mul' (u.trans (A d).1) (B e).1).trans (le_trans (le_of_eq ?_) (h (a + b)))
  rw [coeff_mul, v.map_sum_eq_of_lt (j := (a, b)) (by simp), map_mul, rad_add, mul_mul_mul_comm]
  rintro ⟨x, y⟩ m
  obtain ⟨s, n⟩ : x + y = a + b ∧ (x = a → y ≠ b) := by simpa using m
  refine lt_of_mul_lt_mul_right' (a := rad ρ (a + b)) ?_
  nth_rw 1 [← s]
  rw [map_mul, map_mul, rad_add, rad_add, mul_mul_mul_comm, mul_mul_mul_comm _ _ (rad ρ a)]
  obtain o | o | o := lt_trichotomy (toLex a) (toLex x)
  · exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos ((A x).2 o) (B y).1 bot_le (z.trans_le (B e).1)
  · obtain rfl : a = x := o
    exact (n rfl (add_left_cancel s)).elim
  · exact mul_lt_mul' (A x).1 ((B y).2 (lt_of_not_ge fun k => (add_lt_add_of_lt_of_le o k).ne (congrArg toLex s))) bot_le (p.trans_le (u.trans (A d).1))

end IsBoundedOnPolydisc

variable (v) in
def Maps (ρ : ι → ℝ≥0) (ρ' : μ → ℝ≥0) (ψ : Germ ι μ R) : Prop := ∀ i, IsBoundedOnPolydisc v ρ (ρ' i) (ψ i)

namespace Maps
variable {ψ χ : Germ ι κ R} {F : MvPowerSeries κ R}

protected theorem id : Maps v ρ ρ .id := IsBoundedOnPolydisc.X

theorem ofMatrix {ρ' : μ → ℝ≥0} {A : Matrix μ ι R} (h : ∀ i j, v (A i j) * ρ j ≤ ρ' i) : Maps v ρ ρ' (.ofMatrix A) := fun i =>
  .sum fun j _ => ((IsBoundedOnPolydisc.X j).smul le_rfl).mono (h i j)

theorem le_mono (h : Maps v ρ ρ' ψ) (d) : IsBoundedOnPolydisc v ρ (rad ρ' d) (ψ.mono d) := by
  induction d using exponent_induction with
  | zero => simpa using IsBoundedOnPolydisc.one
  | step d i ih => simpa using ih.mul (h i)

theorem le_sum {G : (κ →₀ ℕ) → MvPowerSeries ι R} (h : ∀ d, IsBoundedOnPolydisc v ρ (θ * rad ρ' d) (G d)) (l : IsBoundedOnPolydisc v ρ' c F) (s e) :
    v (∑ d ∈ s, coeff d F * coeff e (G d)) * rad ρ e ≤ θ * c := IsBoundedOnPolydisc.sum_le fun d _ => by
  grw [map_mul, mul_assoc, h d e, mul_left_comm, l d]

theorem pull (h : Maps v ρ ρ' ψ) (l : IsBoundedOnPolydisc v ρ' c F) : IsBoundedOnPolydisc v ρ c (ψ.pull F) := fun e => by
  simpa only [Germ.coeff_pull, one_mul] using le_sum (θ := 1) (G := ψ.mono) (by simpa using h.le_mono) l _ e

theorem comp {ρ'' : μ → ℝ≥0} {χ : Germ κ μ R} (h' : Maps v ρ' ρ'' χ) (h : Maps v ρ ρ' ψ) : Maps v ρ ρ'' (χ.comp ψ) := fun i => h.pull (h' i)

theorem pull_sub (h : Maps v ρ ρ' ψ) (h' : Maps v ρ ρ' χ) (s : ∀ i, IsBoundedOnPolydisc v ρ (θ * ρ' i) (ψ i - χ i)) (l : IsBoundedOnPolydisc v ρ' c F) :
    IsBoundedOnPolydisc v ρ (θ * c) (ψ.pull F - χ.pull F) := fun e => by
  have H (d) : IsBoundedOnPolydisc v ρ (θ * rad ρ' d) (ψ.mono d - χ.mono d) := by
    induction d using exponent_induction with
    | zero => simpa using IsBoundedOnPolydisc.zero
    | step d i ih =>
      exact (((ih.mul (h i)).mono (by simp [mul_assoc])).add (((h'.le_mono d).mul (s i)).mono (by simp [mul_left_comm]))).congr (by simp; ring)
  simpa only [map_sub, Germ.coeff_pull, mul_sub, Finset.sum_sub_distrib] using le_sum H l _ e

theorem pull_near (h : Maps v 1 1 ψ) (h' : Maps v 1 1 χ) (s : ∀ i, IsBoundedOnPolydisc v 1 θ (ψ i - χ i)) (l : IsBoundedOnPolydisc v 1 1 F) : IsBoundedOnPolydisc v 1 θ (ψ.pull F - χ.pull F) := by
  simpa using h.pull_sub (θ := θ) h' (by simpa using s) l

variable [DecidableEq ι] {ψ : Germ ι ι R}

theorem of_pull (h : Maps v ρ ρ ψ) (j : jacobian ψ = 1) (l : IsBoundedOnPolydisc v ρ c (ψ.pull f)) : IsBoundedOnPolydisc v ρ c f := fun d => by
  have this (n) : ∃ g, IsBoundedOnPolydisc v ρ c g ∧ f - g ∈ deep ι R n := by
    induction n with
    | zero => exact ⟨0, .zero, by simp⟩
    | succ n ih =>
      obtain ⟨g, a, b⟩ := ih
      refine ⟨_, (l.sub (h.pull a)).add a, ?_⟩
      convert neg_mem (Germ.pull_sub_mem (x := ψ) (y := .id) (n := 1) (fun i => by simpa [j] using ψ.sub_linear_mem i) b) using 1
      · rw [add_comm]
      · rw [Germ.id_pull, map_sub]; ring
  obtain ⟨g, a, b⟩ := this (d.degree + 1)
  rw [sub_eq_zero.1 ((map_sub _ _ _).symm.trans (mem_deep.1 b d (lt_add_one _)))]
  exact a d

theorem inv (h : Maps v ρ ρ ψ) {A} (e : A * jacobian ψ = 1) (m : Maps v ρ ρ (.ofMatrix A)) : Maps v ρ ρ ψ.inv := fun i => by
  have u : IsUnit (jacobian ψ) := .of_mul_eq_one_right _ e
  refine (h.comp m).of_pull (by simpa using mul_eq_one_comm.1 e) ?_
  rw [Germ.comp_pull, ← Germ.comp_apply, Germ.inv_comp u]
  exact m.pull (.X i)

end Maps

theorem IsBoundedOnPolydisc.of_mulVec [DecidableEq κ] {A : κ → κ → MvPowerSeries ι R} {w : κ → MvPowerSeries ι R} (a : ∀ i j, IsBoundedOnPolydisc v 1 1 (A i j))
    (o : ∀ i j, constantCoeff (A i j) = if i = j then 1 else 0) (h : ∀ i, IsBoundedOnPolydisc v 1 c (w i) ∨ IsBoundedOnPolydisc v 1 c (∑ j, A i j * w j)) (i) : IsBoundedOnPolydisc v 1 c (w i) := fun d => by
  have this (n) : ∀ i, ∃ g, IsBoundedOnPolydisc v 1 c g ∧ w i - g ∈ deep ι R n := by
    induction n with
    | zero => exact fun _ => ⟨0, .zero, by simp⟩
    | succ n ih =>
      choose g l b using ih
      refine fun i => (h i).elim (fun h => ⟨_, h, by simp⟩) fun h => ⟨_, (h.sub (.sum (s := .univ) fun j _ => (a i j).one_mul (l j))).add (l i), ?_⟩
      convert sum_mem (t := .univ) fun j _ => mul_mem_deep (b j) (mem_deep_one (f := (if i = j then 1 else 0) - A i j).2 (by simp [o])) using 1
      simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite, _root_.mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_comm (A i _)]
      ring
  obtain ⟨g, a, b⟩ := this (d.degree + 1) i
  rw [sub_eq_zero.1 ((map_sub _ _ _).symm.trans (mem_deep.1 b d (lt_add_one _)))]
  exact a d

end SteinbergForms.Legs.Congr

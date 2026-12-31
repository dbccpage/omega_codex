import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.TaylorAlongGraph

noncomputable section

namespace SteinbergRankThree.Lam

open Maass Half Filter Set Function

variable [Datum] {𝕜 : Coef}

section

variable {P Q : Type} [Leaf P] [Leaf Q] {f g : P → Cl}

theorem taylorPoly_eq_of_coeff {n x} (b : IsFn 𝕜 g) (h : ∀ d, (taylor x g).coeff d = if d.degree < n then (taylor x f).coeff d else 0) (a : IsFn 𝕜 f) :
    taylorPoly n x f = g := by
  obtain ⟨𝕜', l, m⟩ := ((eventually_ge_atTop 𝕜).and (Coef.eventually_has x)).exists
  have c : IsFn 𝕜' (taylorPoly n x f - g) := ((isLinear_taylorPoly m n).isFn (a.mono l)).sub (b.mono l)
  rw [← sub_eq_zero, ← c.taylor_eq_zero x, ← add_eq_right (b := taylor x g), ← c.taylor_add (b.mono l), sub_add_cancel]
  ext d; rw [h, coeff_taylorPoly]

theorem taylorPoly_one_eq (a : IsFn 𝕜 f) (x) : taylorPoly 1 x f = fun _ => f x := by
  classical
  obtain ⟨𝕜', l, m⟩ := ((eventually_ge_atTop 𝕜).and (Coef.eventually_has x)).exists
  refine taylorPoly_eq_of_coeff (isFn_const ((a.mono l).apply_mem m)) (fun d => ?_) (a.mono l)
  by_cases h : d = 0 <;> simp [MvPowerSeries.coeff_C, Finsupp.degree_eq_zero_iff, h, a.constantCoeff_taylor]

theorem taylorPoly_coord_mul (a : IsFn 𝕜 f) (n) (x : P) (v) :
    taylorPoly (n + 1) x ((fun z => coord z v - coord x v) * f) = (fun z => coord z v - coord x v) * taylorPoly n x f := by
  classical
  obtain ⟨𝕜', l, m⟩ := ((eventually_ge_atTop 𝕜).and (Coef.eventually_has x)).exists
  have b := (isLinear_taylorPoly m n).isFn (a.mono l)
  have c : IsFn 𝕜' fun z : P => coord z v - coord x v := (isFn_coord v).sub (isFn_const (m v))
  have e : taylor x (fun z : P => coord z v - coord x v) = .X v := by
    simpa [Pi.add_def, add_comm, eq_comm] using c.taylor_add (isFn_const (m v)) x
  refine taylorPoly_eq_of_coeff (f := _ * f) (g := _ * taylorPoly n x f) (c.mul b) (fun d => ?_) (c.mul (a.mono l))
  rw [c.taylor_mul b, c.taylor_mul (a.mono l), e]
  simp only [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul, coeff_taylorPoly]
  by_cases h : Finsupp.single v 1 ≤ d
  · obtain ⟨d, rfl⟩ := exists_add_of_le h; simp [Nat.one_add_le_iff]
  · simp only [h, ite_false, ite_self]

theorem comp_sub_comp_mem {I : Ideal (Fn 𝕜 Q)} {p q : Q → P} (a : IsFn 𝕜 p) (b : IsFn 𝕜 q)
    (h : ∀ v, ∃ e ∈ I, ∀ z, e.1 z = coord (p z) v - coord (q z) v) (k : IsFn 𝕜 f) : ∃ e ∈ I, ∀ z, e.1 z = f (p z) - f (q z) := by
  induction k using IsFn.induction with
  | const => exact ⟨0, by simp⟩
  | coord v => exact h v
  | wall w m =>
    choose e i h using h
    obtain ⟨c, -, k⟩ := Leaf.isWall w m
    refine ⟨⟨_, mem_Fn.2 (((isFn_wall_inv m).comp a).mul ((isFn_wall_inv m).comp b)).neg⟩ * ∑ v, ⟨_, mem_Fn.2 (isFn_algebraMap (c.2 v))⟩ * e v,
      I.mul_mem_left _ (sum_mem fun v _ => I.mul_mem_left _ (i v)), fun z => ?_⟩
    have : ∑ v, algebraMap _ Cl (c.2 v) * (e v).1 z = w (coord (p z)) - w (coord (q z)) := by simp [k, h, mul_sub, Algebra.smul_def]
    have := wall_ne_zero m (p z); have := wall_ne_zero m (q z)
    simp only [Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum, Pi.mul_apply, Finset.sum_apply, ‹∑ _, _ = _›]; field_simp; ring
  | add _ _ _ _ x y =>
    obtain ⟨⟨x, i, h⟩, y, j, k⟩ := And.intro x y
    exact ⟨_, add_mem i j, fun z => by simp [h, k]; ring⟩
  | mul f g c d x y =>
    obtain ⟨⟨x, i, h⟩, y, j, k⟩ := And.intro x y
    exact ⟨_, add_mem (I.mul_mem_left ⟨_, mem_Fn.2 (d.comp a)⟩ i) (I.mul_mem_left ⟨_, mem_Fn.2 (c.comp b)⟩ j), fun z => by simp [h, k]; ring⟩

end

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → Type} [∀ a, Leaf (P a)] {a : ι} {φ : (∀ a, P a) → P a}

variable (𝕜 a φ) in
structure IsGraph : Prop where
  isFn : IsFn 𝕜 φ
  indep (z y) : φ (update z a y) = φ z

namespace IsGraph

variable (h : IsGraph 𝕜 a φ) {f g : Fn 𝕜 (∀ a, P a)} {m n : ℕ}

def eqn (v : Var (P a)) : Fn 𝕜 (∀ a, P a) :=
  ⟨fun z => coord (z a) v - coord (φ z) v, mem_Fn.2 (((isFn_coord v).comp (isFn_apply a)).sub ((isFn_coord v).comp h.isFn))⟩

def ideal : Ideal (Fn 𝕜 (∀ a, P a)) := .span (range h.eqn)

def tay (n : ℕ) : Fn 𝕜 (∀ a, P a) →+ Fn 𝕜 (∀ a, P a) :=
  .mk' (fun f => ⟨taylorAlong n a φ f, mem_Fn.2 ((isLinear_taylorAlong h.isFn n).isFn (mem_Fn.1 f.2))⟩) fun f g =>
    Subtype.ext ((isLinear_taylorAlong h.isFn n).add (mem_Fn.1 f.2) (mem_Fn.1 g.2))

@[simp] theorem coe_tay (n f) : (h.tay n f).1 = taylorAlong n a φ f := rfl

theorem eqn_mem (v) : h.eqn v ∈ h.ideal := Ideal.subset_span ⟨v, rfl⟩

theorem eventually_slice (f : Fn 𝕜 (∀ a, P a)) (z a) : ∀ᶠ 𝕜' : Coef in atTop, IsFn 𝕜' fun y => f.1 (update z a y) := by
  filter_upwards [eventually_ge_atTop 𝕜, Coef.eventually_has z] with 𝕜' l m
  refine ((mem_Fn.1 f.2).mono l).comp (isFn_pi fun b => ?_)
  obtain rfl | n := eq_or_ne b a
  · simpa using isFn_id
  · simpa [n] using isFn_point (P := P a) (y := z b) fun v => m ⟨b, v⟩

theorem tay_zero (f) : h.tay 0 f = 0 := by ext; simp [taylorAlong]

theorem tay_one (f z) : (h.tay 1 f).1 z = f.1 (update z a (φ z)) :=
  let ⟨_, k⟩ := (eventually_slice f z a).exists; congrFun (taylorPoly_one_eq k _) _

theorem tay_eqn_mul (n v f) : h.tay (n + 1) (h.eqn v * f) = h.eqn v * h.tay n f := by
  ext z
  obtain ⟨_, k⟩ := (eventually_slice f z a).exists
  simpa [taylorAlong, eqn, h.indep, Pi.mul_def] using congrFun (taylorPoly_coord_mul k n (φ z) v) (z a)

theorem tay_mul (e : ∀ z y, g.1 (update z a y) = g.1 z) (n f) : h.tay n (g * f) = g * h.tay n f := by
  ext z
  obtain ⟨_, k, l, m⟩ := ((eventually_slice f z a).and ((eventually_ge_atTop 𝕜).and (Coef.eventually_has z))).exists
  simpa [taylorAlong, e, Pi.smul_def] using
    congrFun ((isLinear_taylorPoly ((h.isFn.mono l).has m) n).smul (((mem_Fn.1 g.2).mono l).apply_mem m) k) (z a)

theorem tay_succ_one (n) : h.tay (n + 1) 1 = 1 := by
  classical
  ext z
  refine congrFun (taylorPoly_eq_of_coeff (𝕜 := 𝕜) isFn_one (fun d => ?_) isFn_one) (z a)
  by_cases h : d = 0 <;> simp [MvPowerSeries.coeff_one, h]

theorem mem_ideal (e : ∀ z, f.1 (update z a (φ z)) = 0) : f ∈ h.ideal := by
  have q : IsFn 𝕜 fun z => update z a (φ z) := isFn_pi fun b => by
    obtain rfl | n := eq_or_ne b a
    · simpa using h.isFn
    · simpa [n] using isFn_apply (𝕜 := 𝕜) (A := P) b
  obtain ⟨g, m, k⟩ := comp_sub_comp_mem (I := h.ideal) isFn_id q (fun ⟨b, v⟩ => by
    obtain rfl | n := eq_or_ne b a
    exacts [⟨_, h.eqn_mem v, by simp [eqn]⟩, ⟨0, by simp [n]⟩]) (mem_Fn.1 f.2)
  convert m; ext z; simp [k, e]

theorem sub_tay_mem (n f) : f - h.tay n f ∈ h.ideal ^ n := by
  induction n generalizing f with
  | zero => simp
  | succ n i =>
    have k (z y) : (h.tay 1 f).1 (update z a y) = (h.tay 1 f).1 z := by simp [-coe_tay, tay_one, h.indep]
    obtain ⟨c, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 (h.mem_ideal (f := f - h.tay 1 f) fun z => by simp [-coe_tay, tay_one, h.indep])
    have k := h.tay_mul k (n + 1) 1
    rw [tay_succ_one, mul_one] at k
    have : f - h.tay (n + 1) f = ∑ v, h.eqn v * (c v - h.tay n (c v)) := by
      simp only [mul_sub, ← tay_eqn_mul, Finset.sum_sub_distrib, ← map_sum]
      simp only [mul_comm (h.eqn _), e, map_sub, k]; ring
    rw [this, pow_succ']; exact sum_mem fun v _ => Ideal.mul_mem_mul (h.eqn_mem v) (i _)

theorem tay_eq_zero : h.tay n f = 0 ↔ f ∈ h.ideal ^ n := by
  refine ⟨fun e => by simpa [e] using h.sub_tay_mem n f, fun m => ?_⟩
  induction n generalizing f with
  | zero => exact h.tay_zero f
  | succ n i =>
    rw [pow_succ'] at m
    refine Submodule.mul_induction_on m (fun x p y q => ?_) fun _ _ p q => by simp [p, q]
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 p
    rw [Finset.sum_mul, map_sum]
    exact Finset.sum_eq_zero fun v _ => by rw [mul_comm (c v), mul_assoc, tay_eqn_mul, i (Ideal.mul_mem_left _ _ q), mul_zero]

theorem tay_tay (l : m ≤ n) (f) : h.tay m (h.tay n f) = h.tay m f := by
  rw [eq_comm, ← sub_eq_zero, ← map_sub, tay_eq_zero]; exact Ideal.pow_le_pow_right l (h.sub_tay_mem n f)

theorem tay_mem (k : f ∈ h.ideal ^ m) (n) : h.tay n f ∈ h.ideal ^ m := by
  obtain l | l := le_total m n
  · simpa using sub_mem k (Ideal.pow_le_pow_right l (h.sub_tay_mem n f))
  · simp [h.tay_eq_zero.2 (Ideal.pow_le_pow_right l k)]

theorem map_mem_mul (Φ : Fn 𝕜 (∀ a, P a) →+ Fn 𝕜 (∀ a, P a)) (e : ∀ v f, Φ (h.eqn v * f) = h.eqn v * Φ f) {I J : Ideal _} (l : ∀ f ∈ I, Φ f ∈ J)
    (p : f ∈ h.ideal ^ n * I) : Φ f ∈ h.ideal ^ n * J := by
  induction n generalizing f with
  | zero => rw [pow_zero, one_mul] at *; exact l f p
  | succ r i =>
    rw [pow_succ', mul_assoc] at *
    refine Submodule.mul_induction_on p (fun x p y q => ?_) fun _ _ p q => by simpa using add_mem p q
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 p
    rw [Finset.sum_mul, map_sum]
    refine sum_mem fun v _ => ?_
    rw [mul_comm (c v), mul_assoc, e]
    exact Ideal.mul_mem_mul (h.eqn_mem v) (i (Ideal.mul_mem_left _ _ q))

end IsGraph

end SteinbergRankThree.Lam

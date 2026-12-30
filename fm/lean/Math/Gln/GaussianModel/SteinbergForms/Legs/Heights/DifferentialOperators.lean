import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.FormalMaps

noncomputable section
namespace SteinbergForms.Legs.Heights
open Abelian MvPowerSeries Finsupp

variable {σ ι κ k : Type} [Field k] {O : Subring k} {f g : MvPowerSeries ι k}

variable (ι O) in
def series : Subalgebra O (MvPowerSeries ι k) where
  carrier := {f | ∀ d, coeff d f ∈ O}
  add_mem' a b d := add_mem (a d) (b d)
  mul_mem' a b d := by classical rw [coeff_mul]; exact sum_mem fun _ _ => mul_mem (a _) (b _)
  algebraMap_mem' r d := by classical rw [MvPowerSeries.algebraMap_apply, coeff_C]; split_ifs; exacts [r.2, zero_mem _]

theorem mem_series : f ∈ series ι O ↔ ∀ d, coeff d f ∈ O := .rfl
theorem monomial_mem (d) {c} (h : c ∈ O) : monomial d c ∈ series ι O := fun e => by classical rw [coeff_monomial]; split_ifs; exacts [h, zero_mem _]
theorem X_mem (i) : X i ∈ series ι O := monomial_mem _ (one_mem _)

variable [Fintype ι]

theorem pull_mem {x : Germ σ ι k} (h : ∀ i, x i ∈ series σ O) (m : f ∈ series ι O) : x.pull f ∈ series σ O := fun e => by
  rw [Germ.coeff_pull]; exact sum_mem fun d _ => mul_mem (m d) (mem_series.1 (prod_mem fun i _ => pow_mem (h i) _) e)

theorem exists_sum_X (m : f ∈ series ι O) (z : constantCoeff f = 0) : ∃ g : ι → MvPowerSeries ι k,
    (∀ i, g i ∈ series ι O) ∧ f = ∑ i, X i * g i := by
  classical
  let c (d : ι →₀ ℕ) : Option ι := if h : d.support.Nonempty then h.choose else none
  let g (i : ι) : MvPowerSeries ι k := fun d => if c (d + single i 1) = some i then coeff (d + single i 1) f else 0
  have e i d : coeff d (g i) = if c (d + single i 1) = some i then coeff (d + single i 1) f else 0 := rfl
  refine ⟨g, fun i d => by rw [e]; split_ifs; exacts [m _, zero_mem _], ?_⟩
  ext d
  obtain rfl | n := eq_or_ne d 0
  · simpa
  have n := support_nonempty_iff.2 n
  have k : c d = n.choose := dite_eq_left n
  have l : single n.choose 1 ≤ d := single_le_iff.2 (Nat.pos_of_ne_zero (mem_support_iff.1 n.choose_spec))
  rw [map_sum, Finset.sum_eq_single n.choose _ (by simp)]
  · rw [X, coeff_monomial_mul, ite_eq_left l, e, tsub_add_cancel_of_le l, ite_eq_left k, one_mul]
  · intro i _ h
    rw [X, coeff_monomial_mul, ite_eq_right_iff, e]
    intro l; rw [tsub_add_cancel_of_le l, k, ite_eq_right (by simpa using h.symm), mul_zero]

def cut (e : κ →₀ ℕ) : MvPowerSeries (ι ⊕ κ) k →ₗ[k] MvPowerSeries ι k := ⟨⟨fun F d => coeff (d.sumElim e) F, fun _ _ => rfl⟩, fun _ _ => rfl⟩

omit [Fintype ι] in
theorem coeff_cut (e : κ →₀ ℕ) (d : ι →₀ ℕ) (F : MvPowerSeries _ k) : coeff d (cut e F) = coeff (d.sumElim e) F := rfl

omit [Fintype ι] in
theorem cut_pderiv (e : κ →₀ ℕ) (i : ι) (F : MvPowerSeries _ k) : cut e (pderiv (.inl i) F) = pderiv i (cut e F) := by
  classical
  ext d
  have : d.sumElim e + single (.inl i) 1 = (d + single i 1).sumElim e := by ext (_ | _) <;> simp [single_apply]
  simp [coeff_cut, coeff_pderiv, this]

open Classical in
omit [Fintype ι] in
theorem cut_monomial (e : κ →₀ ℕ) (a : ι →₀ ℕ) (b) (c : k) : cut e (monomial (a.sumElim b) c) = if e = b then monomial a c else 0 := by
  ext d
  have : d.sumElim e = a.sumElim b ↔ d = a ∧ e = b := by simp [Finsupp.ext_iff]
  by_cases h : e = b <;> simp only [coeff_cut, coeff_monomial, this] <;> simp [h, coeff_monomial]

theorem pull_monomial (x : Germ σ ι k) (d c) : x.pull (monomial d c) = c • ∏ i, x i ^ d i := by
  rw [Germ.pull_eq, subst_monomial x.hasSubst, Algebra.smul_def, prod_pow]

theorem monomial_eq_prod (d : ι →₀ ℕ) (c : k) : monomial d c = c • ∏ i, X i ^ d i := by simpa using pull_monomial .id d c

section
open WithPiTopology
local instance instUniformSpace_gaussianModel : UniformSpace k := ⊥
local instance instDiscreteUniformity_gaussianModel : DiscreteUniformity k := ⟨rfl⟩

theorem continuous_pull (x : Germ σ ι k) : Continuous x.pull := (continuous_subst (R := k) x.hasSubst).congr fun _ => (x.pull_eq _).symm

omit [Fintype ι] in
theorem continuous_cut (e : κ →₀ ℕ) : Continuous (cut (ι := ι) (k := k) e) := continuous_pi fun _ => continuous_coeff k _

omit [Fintype ι] in
theorem ext_monomial (T U : MvPowerSeries ι k →ₗ[k] MvPowerSeries σ k) (t : Continuous T) (u : Continuous U)
    (h : ∀ d c, T (monomial d c) = U (monomial d c)) (f) : T f = U f :=
  denseRange_toMvPowerSeries.induction_on f (isClosed_eq t u) fun g => by induction g using MvPolynomial.induction_on' <;> simp [*]

theorem pderiv_pull {x : Germ σ ι k} {s i} (h : ∀ j, pderiv s (x j) = x.pull (pderiv i (X j))) (f) : pderiv s (x.pull f) = x.pull (pderiv i f) := by
  have c {σ : Type} (s : σ) : Continuous (pderiv (R := k) s) := continuous_pi fun d =>
    ((continuous_coeff k (d + single s 1)).mul_const (d s + 1 : k)).congr fun f => (coeff_pderiv f d).symm
  refine denseRange_toMvPowerSeries.induction_on f (isClosed_eq ((c s).comp (continuous_pull x)) ((continuous_pull x).comp (c i))) fun g => ?_
  induction g using MvPolynomial.induction_on <;> simp_all

variable [Fintype σ] [Fintype κ]

theorem cut_pull (x : Germ σ ι k) (e : κ →₀ ℕ) (F) : cut e (((x.comp (.proj .inl)).pair (.proj .inr)).pull F) = x.pull (cut e F) := by
  classical
  have key (b : κ →₀ ℕ) (f : MvPowerSeries σ k) : cut e ((Germ.proj .inl).pull f * ∏ j, X (.inr j) ^ b j) = (if e = b then 1 else 0 : k) • f := by
    have t := (continuous_cut (k := k) e).comp ((continuous_pull (.proj (Sum.inl (α := σ)))).mul_const (∏ j, X (.inr j) ^ b j))
    generalize u : (∏ j, X (.inr j) ^ b j : MvPowerSeries (σ ⊕ κ) k) = y at t
    refine ext_monomial (cut e ∘ₗ LinearMap.mulRight k y ∘ₗ (Germ.proj .inl).pull.toLinearMap) ((if e = b then 1 else 0 : k) • .id)
      t (continuous_pi fun d => (continuous_coeff k d).const_mul _) (fun a c => ?_) f
    subst u
    have := cut_monomial e a b c
    rw [monomial_eq_prod] at this
    by_cases h : e = b <;> simpa [pull_monomial, h] using this
  refine ext_monomial (cut e ∘ₗ (Germ.pull _).toLinearMap) (x.pull.toLinearMap ∘ₗ cut e) ((continuous_cut e).comp (continuous_pull _))
    ((continuous_pull x).comp (continuous_cut e)) (fun d c => ?_) F
  obtain ⟨a, b, rfl⟩ : ∃ (a : ι →₀ ℕ) (b : κ →₀ ℕ), a.sumElim b = d := ⟨_, _, sumFinsuppEquivProdFinsupp.symm_apply_apply d⟩
  have := key b (∏ i, x i ^ a i)
  simp only [map_prod, map_pow] at this
  by_cases h : e = b <;> simp [pull_monomial, this, cut_monomial] <;> simp [h, pull_monomial]

theorem constantCoeff_cut (e : κ →₀ ℕ) (F : MvPowerSeries (ι ⊕ κ) k) : constantCoeff (cut e F) = coeff e ((Germ.pair 0 .id).pull F) := by
  classical
  refine congrArg (coeff e) (ext_monomial (σ := κ) (.pi fun e => coeff 0 ∘ₗ cut e) (Germ.pair (0 : Germ κ ι k) .id).pull.toLinearMap
    (continuous_pi fun e => (continuous_coeff k 0).comp (continuous_cut e)) (continuous_pull _) (fun d c => ?_) F)
  obtain ⟨a, b, rfl⟩ : ∃ (a : ι →₀ ℕ) (b : κ →₀ ℕ), a.sumElim b = d := ⟨_, _, sumFinsuppEquivProdFinsupp.symm_apply_apply d⟩
  have : (Germ.pair 0 .id).pull (monomial (a.sumElim b) c) = (0 : Germ κ ι k).pull (monomial a c) * monomial b 1 := by
    rw [pull_monomial, pull_monomial, monomial_eq_prod]; simp
  ext e
  change coeff 0 (cut e _) = coeff e (Germ.pull _ _)
  rw [this, Germ.zero_pull, cut_monomial]; by_cases h : e = b <;> simp [h, coeff_monomial e]
end

variable (ι O) in
structure Formal where
  log : Germ ι ι k
  exp : Germ ι ι k
  log_exp : log.comp exp = .id
  exp_log : exp.comp log = .id
  add : Germ (ι ⊕ ι) ι k
  add_mem (i : ι) : add i ∈ series _ O
  log_add (i : ι) : add.pull (log i) = (Germ.proj .inl).pull (log i) + (Germ.proj .inr).pull (log i)
  jacobian_mem (i j : ι) : jacobian exp i j ∈ O

def der (i : ι) : Module.End k (MvPowerSeries ι k) := (pderiv i).toLinearMap

omit [Fintype ι] in
@[simp] theorem der_apply (i) : der i f = pderiv i f := rfl

omit [Fintype ι] in
theorem coeff_der_pow (i n d) : coeff d ((der i ^ n : Module.End k _) f) = (d i + 1).ascFactorial n * coeff (d + single i n) f := by
  induction n generalizing f with
  | zero => simp
  | succ n h => rw [pow_succ, Module.End.mul_apply, h, der_apply, coeff_pderiv, single_add, Nat.ascFactorial_succ]; simp [add_assoc]; ring

omit [Fintype ι] in
theorem constantCoeff_der_pow (i n) : constantCoeff ((der i ^ n : Module.End k _) f) = n.factorial * coeff (single i n) f := by
  simpa using coeff_der_pow (f := f) i n 0

theorem coeff_single_pull [Fintype σ] (x : Germ σ ι k) (s) : coeff (single s 1) (x.pull f) = ∑ i, coeff (single i 1) f * jacobian x i s := by
  classical
  obtain ⟨y, e⟩ : ∃ y : Germ ι Unit k, y () = f - C (constantCoeff f) := ⟨⟨fun _ => f - C (constantCoeff f), by simp⟩, rfl⟩
  simpa [Germ.jacobian_apply, Matrix.mul_apply, coeff_C, e] using congr($(y.jacobian_comp x) () s)

namespace Formal
variable (G : Formal ι O)

@[simps] def mono {O' : Subring k} (l : O ≤ O') : Formal ι O' := { G with add_mem i d := l (G.add_mem i d), jacobian_mem i j := l (G.jacobian_mem i j) }

def ring : Subalgebra O (MvPowerSeries ι k) := (series ι O).comap (G.log.pull.restrictScalars O)

theorem mem_ring : f ∈ G.ring ↔ G.log.pull f ∈ series ι O := .rfl
@[simp] theorem exp_pull_log (f) : G.exp.pull (G.log.pull f) = f := by rw [← Germ.comp_pull, log_exp, Germ.id_pull]
@[simp] theorem log_pull_exp (f) : G.log.pull (G.exp.pull f) = f := by rw [← Germ.comp_pull, exp_log, Germ.id_pull]

variable {G}

theorem constantCoeff_mem (m : f ∈ G.ring) : constantCoeff f ∈ O := by simpa using G.mem_ring.1 m 0

variable (G) in
def shift (e : ι →₀ ℕ) : Module.End k (MvPowerSeries ι k) :=
  cut e ∘ₗ (Germ.pull ⟨fun i => X (.inl i) + (Germ.proj .inr).pull (G.log i), by simp⟩).toLinearMap

theorem shift_mem (m : f ∈ G.ring) (e) : G.shift e f ∈ G.ring := by
  rw [mem_ring, shift, LinearMap.comp_apply, ← cut_pull, AlgHom.toLinearMap_apply, ← Germ.comp_pull]
  have : cut e (G.add.pull (G.log.pull f)) ∈ series ι O := fun d => pull_mem G.add_mem (G.mem_ring.1 m) (d.sumElim e)
  convert this using 2
  rw [← Germ.comp_pull]; congr 2; ext1 i; simp [log_add, ← Germ.comp_pull]

theorem constantCoeff_shift (e) : constantCoeff (G.shift e f) = coeff e (G.log.pull f) := by
  rw [shift, LinearMap.comp_apply, constantCoeff_cut, AlgHom.toLinearMap_apply, ← Germ.comp_pull]; congr 3; ext1 i; simp [← Germ.comp_pull]

theorem commute_shift (e i) : Commute (G.shift e) (der i) := by
  classical
  have z (g : MvPowerSeries ι k) : pderiv (.inl i) ((Germ.proj (σ := ι ⊕ ι) .inr).pull g) = 0 := by
    have (d : ι →₀ ℕ) : pderiv (.inl i) ((Germ.proj (σ := ι ⊕ ι) (R := k) .inr).mono d) = 0 := by
      induction d using exponent_induction <;> simp [*]
    ext a
    simp only [coeff_pderiv, Germ.coeff_pull, Finset.sum_mul, mul_assoc]; simp only [← coeff_pderiv, this]; simp
  ext1 f
  simp only [shift, Module.End.mul_apply, LinearMap.comp_apply, der_apply, ← cut_pderiv, AlgHom.toLinearMap_apply]
  rw [pderiv_pull]
  intro j; by_cases h : j = i <;> simp [z, h]

theorem map_mem {T : Module.End k (MvPowerSeries ι k)} (c : ∀ e, Commute (G.shift e) T) (h : ∀ f ∈ G.ring, constantCoeff (T f) ∈ O) (m : f ∈ G.ring) :
    T f ∈ G.ring := G.mem_ring.2 fun e => by
  rw [← constantCoeff_shift, ← Module.End.mul_apply, c]; exact h _ (shift_mem m e)

theorem der_mem (i) (m : f ∈ G.ring) : der i f ∈ G.ring := map_mem (commute_shift · i) (fun f m => by
  rw [← pow_one (der i), constantCoeff_der_pow, ← G.exp_pull_log f, coeff_single_pull]
  exact mul_mem (natCast_mem ..) (sum_mem fun j _ => mul_mem (m _) (G.jacobian_mem ..))) m

theorem factorial_mem (m : f ∈ G.ring) (i) (n : ℕ) : n.factorial * coeff (single i n) f ∈ O := by
  rw [← constantCoeff_der_pow, Module.End.pow_apply]; exact constantCoeff_mem (G := G) (Function.Iterate.rec (· ∈ G.ring) m (fun _ => der_mem i) n)

variable (G) in
def hasse (p : ℕ) (i l : ι) : k := ∑ j, jacobian G.log l j * (p.factorial * coeff (single i p) (G.exp j))

theorem exp_mem (j) : G.exp j ∈ G.ring := by rw [mem_ring, ← Germ.pull_X, log_pull_exp]; exact X_mem j

variable [CharZero k] {p : ℕ} (prime : p.Prime)
include prime

theorem hasse_mem (m : f ∈ G.ring) (i) : (p.factorial * coeff (single i p) f - ∑ l, G.hasse p i l * coeff (single l 1) f) / p ∈ O := by
  classical
  have key {a b} (x : a ∈ G.ring) (y : b ∈ G.ring) (u : constantCoeff a = 0) (v : constantCoeff b = 0) : p.factorial * coeff (single i p) (a * b) / p ∈ O := by
    rw [coeff_mul, antidiagonal_single, Finset.sum_map, Finset.mul_sum, Finset.sum_div]
    refine sum_mem fun ⟨r, s⟩ e => ?_
    obtain rfl : r + s = p := by simpa using e
    obtain rfl | r0 := eq_or_ne r 0; · simp [u]
    obtain rfl | s0 := eq_or_ne s 0; · simp [v]
    obtain ⟨c, h⟩ := prime.dvd_choose_self s0 (by omega)
    convert mul_mem (natCast_mem O c) (mul_mem (factorial_mem x i r) (factorial_mem y i s)) using 1
    rw [← Nat.add_choose_mul_factorial_mul_factorial, h, div_eq_iff (mod_cast prime.ne_zero)]; simp; ring
  let c (j) := coeff (single j 1) (G.log.pull f)
  obtain ⟨g, a, e⟩ := exists_sum_X (O := O) (f := G.log.pull f - C (constantCoeff f) - ∑ j, c j • X j)
    (sub_mem (sub_mem m (monomial_mem 0 (constantCoeff_mem m))) (sum_mem fun j _ => Subalgebra.smul_mem _ (X_mem j) (⟨_, m _⟩ : O))) (by simp)
  have z (j) : constantCoeff (g j) = 0 := by
    have h (l) : coeff (single j 1) (X l * g l) = if j = l then constantCoeff (g l) else 0 := by
      by_cases h : j = l <;> simp [X, coeff_monomial_mul, h, single_apply]
    simpa [h, coeff_C, coeff_X, single_left_inj, c] using congr(coeff (single j 1) $e.symm)
  convert sum_mem (t := .univ) fun j _ => key (exp_mem j) (b := G.exp.pull (g j)) (by simpa [mem_ring] using a j) (by simp) (by simp [z]) using 1
  have := congr(coeff (single i p) (G.exp.pull $e))
  simp only [map_sub, map_sum, map_mul, map_smul, exp_pull_log, Germ.pull_X, Germ.pull_C, coeff_C, single_eq_zero, prime.ne_zero, ite_false, sub_zero] at this
  rw [← Finset.sum_div, ← Finset.mul_sum, ← this, mul_sub]; congr 2
  simp only [hasse, c, coeff_single_pull, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; congr! 2; ring

theorem frobenius_mem (m : f ∈ G.ring) (i) : ((p : k)⁻¹ • (der i ^ p - ∑ l, G.hasse p i l • der l) : Module.End k _) f ∈ G.ring :=
  map_mem (fun e => (((commute_shift e i).pow_right p).sub_right (.sum_right _ _ _ fun l _ => (commute_shift e l).smul_right _)).smul_right _)
    (fun f m => by
      have (l : ι) : constantCoeff (pderiv l f) = coeff (single l 1) f := by simpa using constantCoeff_der_pow (f := f) l 1
      simpa [constantCoeff_der_pow, this, div_eq_inv_mul] using hasse_mem prime m i) m

end Formal
end SteinbergForms.Legs.Heights

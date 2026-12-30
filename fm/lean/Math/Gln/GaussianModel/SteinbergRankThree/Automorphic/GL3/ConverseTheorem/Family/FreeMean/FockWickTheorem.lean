import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.FreeMean.Monomials
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.FreeMean.CauchyLittlewood
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.HeckePolynomialSize

noncomputable section
namespace AutomorphicGLn.Family.Free
open AutomorphicGLn.Statement AutomorphicGLn.Converse MvPolynomial Function
open scoped Classical

variable {k : Type} [Field k] {n : ℕ}

variable (k n) in
abbrev State := (Place k → Fin n → ℤ) → ℂ

def shifts : Multiplicative (Place k → Fin n → ℤ) →* Module.End ℂ (State k n) where
  toFun d := LinearMap.funLeft ℂ ℂ (· - d.toAdd)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [sub_sub]

def op : Converse.Poly k →ₐ[ℂ] Module.End ℂ (State k n) := (MonoidAlgebra.lift ℂ _ _ shifts).comp
  (aeval fun x => ∑ a, MonoidAlgebra.single (.ofAdd (Pi.single x.1 (Pi.single a ((x.2 : ℕ) : ℤ)))) 1)

variable {Φ Ψ : State k n} {v w : Place k} {l l' : ℤ}

theorem op_X (x : Power k) (Φ : State k n) (ν) : op (X x) Φ ν = ∑ a, Φ (ν - Pi.single x.1 (Pi.single a ((x.2 : ℕ) : ℤ))) := by
  simp [op, shifts]

def slice (Φ : State k n) (v : Place k) (ν : Place k → Fin n → ℤ) (μ : Fin n → ℤ) : ℂ := Φ (update ν v μ)

theorem op_X_eq (x : Power k) (Φ : State k n) (ν) : op (X x) Φ ν = mulPowerSum x.2 (slice Φ x.1 ν) (ν x.1) := by
  rw [op_X]
  refine Finset.sum_congr rfl fun a _ => congrArg Φ (funext fun u => ?_)
  by_cases e : u = x.1 <;> simp [e]

def atOne (v : Place k) (T : ((Fin n → ℤ) → ℂ) → (Fin n → ℤ) → ℂ) (Φ : State k n) : State k n := fun ν => T (slice Φ v ν) (ν v)

theorem slice_atOne (T) (ν) : slice (atOne v T Φ) v ν = T (slice Φ v ν) := by
  ext μ; unfold atOne slice; simp

theorem slice_op (x : Power k) (ν) : slice (op (X x) Φ) x.1 ν = mulPowerSum x.2 (slice Φ x.1 ν) := by
  rw [← slice_atOne (mulPowerSum x.2)]; congr 1; exact funext (op_X_eq x Φ)

structure Good (v : Place k) (Φ : State k n) : Prop where
  alt (ν) : Alt (slice Φ v ν)
  nonneg (ν) : Φ ν ≠ 0 → ∀ i, 0 ≤ ν v i

theorem Good.op_X (h : Good v Φ) (x : Power k) : Good v (op (X x) Φ) where
  alt ν := by
    by_cases e : x.1 = v
    · subst e; rw [slice_op]; exact (h.alt ν).mulPowerSum_alternating _
    intro σ μ
    simp only [slice, op_X_eq, mulPowerSum, update_of_ne e, Finset.mul_sum, update_comm (Ne.symm e)]
    exact Finset.sum_congr rfl fun a _ => h.alt _ σ μ
  nonneg ν z i := by
    rw [Free.op_X] at z
    obtain ⟨a, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
    have := h.nonneg _ z i
    by_cases e : v = x.1 <;> by_cases c : i = a <;> simp [e, c] at this ⊢ <;> omega

theorem ne_zero_of_add {a b : ℂ} (h : a + b ≠ 0) : a ≠ 0 ∨ b ≠ 0 := by grind

theorem Good.add (h : Good v Φ) (h' : Good v Ψ) : Good v (Φ + Ψ) :=
  ⟨fun ν σ μ => (congrArg₂ (· + ·) (h.alt ν σ μ) (h'.alt ν σ μ)).trans (mul_add _ _ _).symm,
    fun ν z => (ne_zero_of_add z).elim (h.nonneg ν) (h'.nonneg ν)⟩

theorem Good.smul (h : Good v Φ) (c : ℂ) : Good v (c • Φ) :=
  ⟨fun ν σ μ => (congrArg (c * ·) (h.alt ν σ μ)).trans (mul_left_comm _ _ _), fun ν z => h.nonneg ν (right_ne_zero_of_mul z)⟩

theorem Good.zero : Good v (0 : State k n) := ⟨fun _ _ _ => (mul_zero _).symm, fun _ z => (z rfl).elim⟩

variable (n) in
def fil (v w : Place k) (l : ℤ) : Submodule ℂ (State k n) where
  carrier := {Φ | Good v Φ ∧ Good w Φ ∧ ∀ ν, Φ ν ≠ 0 → height (ν w) ≤ l}
  zero_mem' := ⟨.zero, .zero, fun _ z => (z rfl).elim⟩
  add_mem' h h' := ⟨h.1.add h'.1, h.2.1.add h'.2.1, fun ν z => (ne_zero_of_add z).elim (h.2.2 ν) (h'.2.2 ν)⟩
  smul_mem' c _ h := ⟨h.1.smul c, h.2.1.smul c, fun ν z => h.2.2 ν (right_ne_zero_of_mul z)⟩

theorem fil_mono (h : Φ ∈ fil n v w l) (le : l ≤ l') : Φ ∈ fil n v w l' := ⟨h.1, h.2.1, fun ν z => (h.2.2 ν z).trans le⟩

theorem low_slice (h : Φ ∈ fil n v w l) (ν) : Low l (slice Φ w ν) :=
  ⟨h.2.1.alt ν, fun z => by simpa using h.2.1.nonneg _ z, fun z => by simpa using h.2.2 _ z⟩

theorem op_monomial_mem (h : Φ ∈ fil n v w l) (a) : op (monomial a 1) Φ ∈ fil n v w (l + expo w a) := by
  induction a using monomial_induction with
  | zero => simpa
  | step x a ih =>
    rw [monomial_step, map_mul, Module.End.mul_apply]
    refine ⟨ih.1.op_X x, ih.2.1.op_X x, fun ν z => ?_⟩
    rw [op_X] at z
    obtain ⟨i, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
    have := ih.2.2 _ z
    by_cases e : x.1 = w
    · simp [e, height_sub, exponent_single] at this ⊢; omega
    · simpa [e, Ne.symm e, exponent_single] using this

theorem eq_sum_smul (B : Converse.Poly k) : B = ∑ a ∈ B.support, B.coeff a • monomial a (1 : ℂ) := by
  simp [smul_monomial]

theorem op_mem (h : Φ ∈ fil n v w l) {B : Converse.Poly k} (hB : ∀ a ∈ B.support, l + expo w a ≤ l') : op B Φ ∈ fil n v w l' := by
  rw [eq_sum_smul B, map_sum, LinearMap.sum_apply]
  refine sum_mem fun a ha => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (fil_mono (op_monomial_mem h a) (hB a ha))

def ann (x : Power k) : Module.End ℂ (State k n) where
  toFun := atOne x.1 (mulPowerSumAdjoint x.2)
  map_add' _ _ := by ext; simp [atOne, mulPowerSumAdjoint, slice, ite_add_zero, Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [atOne, mulPowerSumAdjoint, slice, Finset.mul_sum]

theorem ann_apply (x : Power k) (Φ : State k n) (ν) : ann x Φ ν = mulPowerSumAdjoint x.2 (slice Φ x.1 ν) (ν x.1) := rfl

theorem of_ann_ne_zero {x : Power k} {ν} (z : ann x Φ ν ≠ 0) :
    ∃ a, 0 ≤ ν x.1 a ∧ Φ (update ν x.1 (ν x.1 + Pi.single a ((x.2 : ℕ) : ℤ))) ≠ 0 := by
  rw [ann_apply, mulPowerSumAdjoint] at z
  obtain ⟨a, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
  exact ⟨a, ite_ne_right_iff.1 z⟩

theorem Good.ann (h : Good v Φ) (x : Power k) : Good v (ann x Φ) where
  alt ν := by
    by_cases e : x.1 = v
    · subst e; exact slice_atOne (Φ := Φ) (mulPowerSumAdjoint x.2) ν ▸ (h.alt ν).mulPowerSumAdjoint_alternating _
    intro σ μ
    simp only [slice, ann_apply, mulPowerSumAdjoint, update_of_ne e, Finset.mul_sum, update_comm (Ne.symm e), mul_ite, mul_zero]
    exact Finset.sum_congr rfl fun a _ => if_congr .rfl (h.alt _ σ μ) rfl
  nonneg ν z i := by
    obtain ⟨a, ha, z⟩ := of_ann_ne_zero z
    have := h.nonneg _ z i
    by_cases e : v = x.1 <;> by_cases c : i = a <;> simp [e, c] at this ⊢ <;> omega

theorem ann_mem {x : Power k} (h : Φ ∈ fil n v x.1 l) : ann x Φ ∈ fil n v x.1 (l - (x.2 : ℕ)) := by
  refine ⟨h.1.ann x, h.2.1.ann x, fun ν z => ?_⟩
  obtain ⟨a, -, z⟩ := of_ann_ne_zero z
  have := h.2.2 _ z
  rw [update_self, height_add] at this; omega

theorem ann_op_X {x : Power k} (h : Φ ∈ fil n v x.1 l) {y : Power k} (hl : l + expo x.1 (.single y 1) ≤ n) :
    ann x (op (X y) Φ) = op (X y) (ann x Φ) + (if y = x then ((x.2 : ℕ) : ℂ) else 0) • Φ := by
  ext ν
  by_cases e : y.1 = x.1
  · obtain ⟨u, i⟩ := y
    obtain rfl : u = x.1 := e
    rw [ann_apply, slice_op (x.1, i), (low_slice h ν).commutator (by simpa [exponent_single] using hl), Pi.add_apply, op_X_eq]
    congr 1
    · exact congrArg (mulPowerSum _ · _) (slice_atOne _ _).symm
    · simp [slice, Prod.ext_iff]
  · have : y ≠ x := fun c => e (c ▸ rfl)
    simp only [this, ite_false, zero_smul, add_zero, ann_apply, op_X_eq, mulPowerSumAdjoint, mulPowerSum, slice, update_of_ne e,
      update_of_ne (Ne.symm e), update_comm e, Finset.ite_sum_zero]
    exact Finset.sum_comm

theorem ann_op {x : Power k} (h : Φ ∈ fil n v x.1 l) {B : Converse.Poly k} (hB : ∀ a ∈ B.support, l + expo x.1 a ≤ n) :
    ann x (op B Φ) = op B (ann x Φ) + ((x.2 : ℕ) : ℂ) • op (pderiv x B) Φ := by
  have key (a) (ha : l + expo x.1 a ≤ n) : ann x (op (monomial a 1) Φ) =
      op (monomial a 1) (ann x Φ) + ((x.2 : ℕ) : ℂ) • op (pderiv x (monomial a 1)) Φ := by
    induction a using monomial_induction with
    | zero => simp
    | step y a ih =>
      rw [map_add] at ha
      rw [monomial_step, map_mul, Module.End.mul_apply, ann_op_X (op_monomial_mem h a) (by omega), ih (by omega),
        Derivation.leibniz]
      generalize monomial a (1 : ℂ) = b
      by_cases e : y = x <;> simp [e, add_assoc]
  rw [eq_sum_smul B]
  simp only [map_sum, LinearMap.sum_apply, Finset.smul_sum, ← Finset.sum_add_distrib, Derivation.map_smul, map_smul,
    LinearMap.smul_apply]
  exact Finset.sum_congr rfl fun a ha => by rw [key a (hB a ha), smul_add, smul_comm]

def diagSum (Φ : State k n) : ℂ := total fun μ => Φ fun _ => μ

theorem diagSum_add (h : Φ ∈ fil n v w l) (h' : Ψ ∈ fil n v w l') (c : ℂ) : diagSum (Φ + c • Ψ) = diagSum Φ + c * diagSum Ψ := by
  have s {Φ l} (h : Φ ∈ fil n v w l) := (summable_of_low (Φ := fun μ => Φ fun _ => μ)
    fun μ z => ⟨h.1.nonneg _ z, h.2.2 _ z⟩).indicator {ν | StrictAnti ν}
  refine (((s h).hasSum.add ((s h').hasSum.mul_left c)).congr_fun fun μ => ?_).tsum_eq
  simp only [Set.indicator_apply]; split_ifs <;> simp

def Only (v w : Place k) (Φ : State k n) : Prop := ∀ ν ν', ν v = ν' v → ν w = ν' w → Φ ν = Φ ν'

theorem Only.op (h : Only v w Φ) (B) : Only v w (op B Φ) := by
  induction B using MvPolynomial.induction_on with
  | C c => intro ν ν' e e'; simp [h ν ν' e e']
  | add b B h1 h2 => intro ν ν' e e'; simp [h1 ν ν' e e', h2 ν ν' e e']
  | mul_X B x ih =>
    intro ν ν' e e'
    simp only [mul_comm B, map_mul, Module.End.mul_apply, op_X]
    exact Finset.sum_congr rfl fun a _ => ih _ _ (by simp [e]) (by simp [e'])

theorem Only.ann {x : Power k} (h : Only v x.1 Φ) : Only v x.1 (ann x Φ) := fun ν ν' e e' => by
  rw [ann_apply, ann_apply, e']
  congr 1; ext μ
  exact h _ _ (by simp [update_apply, e]) (by simp)

variable [NumberField k]

theorem diagSum_op_X {x : Power k} (h : Φ ∈ fil n x.1 (bar x.1) l) (only : Only x.1 (bar x.1) Φ)
    (hl : l + expo (bar x.1) (.single x 1) ≤ n) : diagSum (op (X x) Φ) = drift x * diagSum Φ + diagSum (ann (conjPower x) Φ) := by
  simp only [diagSum, op_X_eq, ann_apply, conjPower_fst, conjPower_snd, drift]
  by_cases e : bar x.1 = x.1
  · rw [e] at h only hl ⊢
    have s (ν) : slice Φ x.1 ν = fun μ => Φ fun _ => μ := funext fun μ => only _ _ (by simp) (by simp)
    simp only [s, true_and]
    exact (s 0 ▸ low_slice h 0).total_inert x.2.pos (by simpa [exponent_single] using hl)
  · have s (ν μ) : slice Φ (bar x.1) (fun _ => ν) μ = slice Φ x.1 (fun _ => μ) ν :=
      only _ _ (by simp [Ne.symm e]) (by simp [e])
    have := total_split (Ψ := fun ν => slice Φ (bar x.1) fun _ => ν) (fun _ => low_slice h _)
      (fun μ => by simpa only [s] using h.1.alt _) (fun ν μ z => by simpa [Ne.symm e] using h.1.nonneg _ z) x.2
    simpa [e, s] using this

theorem diagSum_normal [IsImaginaryQuadratic k]
    (h : Φ ∈ fil n v (bar v) l) (only : Only v (bar v) Φ) {a} (hl : l + expo (bar v) a ≤ n) (lt : l < expo v a) :
    diagSum (op (normal (monomial a 1)) Φ) = 0 := by
  induction e : expo v a using Nat.strong_induction_on generalizing a l Φ with | _ m ih
  by_cases neg : l < 0
  · have : Φ = 0 := funext fun ν => by_contra fun z => by
      have := height_nonneg ((h.2.1.alt ν).injective (ν := ν (bar v)) (by simpa [slice] using z)) (h.2.1.nonneg ν z)
      have := h.2.2 ν z; omega
    simp [this, diagSum, total]
  obtain ⟨x, hx, rfl⟩ := (exponent_pos_iff (v := v) (a := a)).1 (by omega)
  obtain ⟨a, rfl⟩ := exists_step hx
  rw [map_add] at hl
  simp only [map_add, exponent_single, ite_true] at lt e
  have pos := x.2.pos
  have h' := ann_mem (x := conjPower x) h
  have z := ih _ (by omega) h' (only.ann (x := conjPower x)) (a := a) (by omega) (by rw [conjPower_snd]; omega) rfl
  have any {Φ l} (h : Φ ∈ fil n x.1 (bar x.1) l) (B : Converse.Poly k) := op_mem (B := B) (l' := l + (B.support.sup (expo (bar x.1)) : ℕ)) h
    fun a ha => by have := Finset.le_sup (f := expo (bar x.1)) ha; omega
  have wt (a') (ha : a' ∈ (normal (monomial a 1)).support) : l + expo (bar x.1) a' ≤ l + expo (bar x.1) a := by
    have := exponent_mono₂ (v := bar x.1) ((normal_monomial_le a).1 a' ha); omega
  have e1 := diagSum_op_X (op_mem h wt) (only.op _) (by omega)
  rw [ann_op (x := conjPower x) h fun a' ha => (wt a' ha).trans (by omega), diagSum_add (any h' _) (any h _), z] at e1
  have e2 : X x * normal (monomial a 1) = (normal (X x * monomial a 1) + drift x • normal (monomial a 1)) +
      ((x.2 : ℕ) : ℂ) • pderiv (conjPower x) (normal (monomial a 1)) := by
    rw [normal_X_mul, pderiv_normal, ← C_mul', ← C_mul']; ring
  have add (b B : Converse.Poly k) (c : ℂ) : diagSum (op (b + c • B) Φ) = diagSum (op b Φ) + c * diagSum (op B Φ) := by
    rw [map_add, map_smul]; exact diagSum_add (any h _) (any h _) c
  rw [← Module.End.mul_apply, ← map_mul, e2, add, add, conjPower_snd] at e1
  rw [monomial_step]; linear_combination e1

end AutomorphicGLn.Family.Free

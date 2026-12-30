import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.CMFieldBases
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.GermsOverNumberFields

noncomputable section
namespace SteinbergForms.Abelian.Torus.Power
open NumberField Function Matrix Formal
open scoped Classical
set_option linter.unusedSectionVars false

variable {V ι κ M : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Fintype κ] [Field M] [NumberField M] [IsCMField M]
  {A : Torus V ι} (α : A.Power κ M) (φ : Qbar →+* Qbar) (P : QPlace) {σ : M →+* Qbar} {β β' : ℕ → Qbar} {n m : ℕ}

@[simp] theorem steps_zero : α.steps φ σ 0 = 0 := rfl
theorem steps_one : α.steps φ σ 1 = if σ ∈ Set.range α.type then 1 else 0 := by rw [steps, Nat.count_one]; congr
@[simp] theorem steps_type (i) : α.steps φ (α.type i) 1 = 1 := by simp [steps_one]
theorem steps_le (j) : α.steps φ σ j ≤ j := Nat.count_le _
theorem steps_add (j l) : α.steps φ σ (j + l) = α.steps φ σ l + α.steps φ (turn φ l σ) j := by
  rw [add_comm (α.steps ..)]; simp only [steps, Nat.count_add', turn_add]

structure Host where
  Λ : Submodule ℤ V
  [lattice : Λ.IsLattice ℚ]
  b : κ → V
  frame : α.Frame Λ P.p b
  X : Model A Λ P

attribute [instance] Host.lattice

def curve (σ : M →+* Qbar) (a : V) : (ℕ → Qbar) →+ ι → ℕ → Qbar :=
  .mk' (fun β i => ExtendByZero.hom Qbar (P.p ^ ·) fun j => if turn φ j σ = α.type i then α.coord a i * β j / P.p ^ α.steps φ σ j else 0)
    fun _ _ => funext fun i => by rw [Pi.add_apply, ← map_add]; congr 1; ext; simp [ite_add_ite, mul_add, add_div]

variable {α φ P}

theorem curve_pow (a i j) : α.curve φ P σ a β i (P.p ^ j) = if turn φ j σ = α.type i then α.coord a i * β j / P.p ^ α.steps φ σ j else 0 :=
  by simp [curve, (Nat.pow_right_injective P.prime.two_le).extend_apply]

theorem curve_eq_zero {d} (h : ¬∃ j, P.p ^ j = d) (a i) : α.curve φ P σ a β i d = 0 := by simp [curve, extend_apply' _ _ _ h]

theorem curve_eq_mul {μ : ι → ℕ → Qbar} (h : ∀ i j, turn φ j σ = α.type i → β' j = μ i (P.p ^ j) * β j) (a) :
    α.curve φ P σ a β' = μ * α.curve φ P σ a β := by
  ext i d
  obtain ⟨j, rfl⟩ | z := em (∃ j, P.p ^ j = d)
  · simp +contextual [curve_pow, h i j, mul_left_comm, mul_div_assoc]
  · simp [curve_eq_zero z]

variable (α φ P) in
def good (σ : M →+* Qbar) (n : ℕ) : AddSubgroup (ℕ → Qbar) := ⨅ (H : α.Host P) (k), (H.X.curves n).comap (α.curve φ P σ (H.b k))

theorem mem_good : β ∈ α.good φ P σ n ↔ ∀ (H : α.Host P) k, α.curve φ P σ (H.b k) β ∈ H.X.curves n := by simp [good]
theorem good_anti (h : m ≤ n) : α.good φ P σ n ≤ α.good φ P σ m := fun _ a => mem_good.2 fun H k => Model.curves_anti h (mem_good.1 a H k)

theorem good_mul {μ : ι → ℕ → Qbar} (g : β ∈ α.good φ P σ n) (m : ∀ H : α.Host P, μ ∈ H.X.mult)
    (h : ∀ i j, turn φ j σ = α.type i → β' j = μ i (P.p ^ j) * β j) : β' ∈ α.good φ P σ n :=
  mem_good.2 fun H k => curve_eq_mul h _ ▸ (m H).2 n _ (mem_good.1 g H k)

theorem good_congr (g : β ∈ α.good φ P σ n) (h : ∀ j, turn φ j σ ∈ Set.range α.type → β' j = β j) : β' ∈ α.good φ P σ n :=
  good_mul g (fun _ => one_mem _) fun i j e => by simpa using h j ⟨i, e.symm⟩

theorem good_scale (g : β ∈ α.good φ P σ n) (c : P.ring) : (fun j => c.1 ^ P.p ^ j * β j) ∈ α.good φ P σ n :=
  good_mul g (fun _ => Model.pow_mem_mult c) fun _ _ _ => rfl

theorem curve_spread (z : σ ∈ Set.range α.type → β 0 = 0) (h : ∀ j, β (j + 1) = P.p ^ α.steps φ σ 1 * β' j) (a) :
    α.curve φ P σ a β = Model.spread P.p (α.curve φ P (φ.comp σ) a β') := by
  ext i d
  obtain ⟨_ | j, rfl⟩ | k := em (∃ j, P.p ^ j = d)
  · rw [curve_pow]; simpa [Model.spread, P.prime.ne_one] using fun e : σ = α.type i => Or.inr (z ⟨i, e.symm⟩)
  · rw [curve_pow, steps_add, h, pow_succ, pow_add, mul_left_comm, mul_div_mul_left _ _ (pow_ne_zero _ P.p_ne_zero)]
    simp [Model.spread, P.prime.ne_zero, curve_pow, turn_succ]; congr
  · rw [curve_eq_zero k, Model.spread, eq_comm, ite_eq_right_iff]
    exact fun l => curve_eq_zero (fun ⟨j, e⟩ => k ⟨j + 1, by rw [pow_succ, e, Nat.div_mul_cancel l]⟩) ..

theorem good_spread (z : σ ∈ Set.range α.type → β 0 = 0) (h : ∀ j, β (j + 1) = P.p ^ α.steps φ σ 1 * β' j) :
    β ∈ α.good φ P σ (P.p * n) ↔ β' ∈ α.good φ P (φ.comp σ) n := by simp only [mem_good, curve_spread z h, Model.spread_mem]

theorem good_defect (g : β ∈ α.good φ P σ 0) (n) : Pi.single 0 (P.p * β 0) ∈ α.good φ P σ n := mem_good.2 fun H k => by
  convert Model.defect_mem (mem_good.1 g H k) n using 1
  exact curve_eq_mul (μ := fun _ d => if P.p ∣ d then 0 else P.p) (fun i j _ => by cases j <;> simp [P.prime.ne_one]) _

theorem good_succ_iff (g : β ∈ α.good φ P σ 0) :
    (fun j => P.p ^ α.steps φ σ 1 * β j) ∈ α.good φ P σ (P.p * n) ↔ (fun j => β (j + 1)) ∈ α.good φ P (φ.comp σ) n :=
  (add_mem_cancel_right (neg_mem (good_defect g _))).symm.trans (good_spread (by rintro ⟨i, rfl⟩; simp) (by simp))

theorem good_shift (g : β ∈ α.good φ P σ 0) (l) : (fun j => β (j + l)) ∈ α.good φ P (turn φ l σ) 0 := by
  induction l generalizing σ β with
  | zero => exact g
  | succ l h => exact h ((good_succ_iff (n := 0) g).1 (by simpa [Pi.mul_def] using nsmul_mem g (P.p ^ α.steps φ σ 1)))

theorem good_shift_iff (g : β ∈ α.good φ P σ 0) (l) :
    (fun j => P.p ^ α.steps φ σ l * β j) ∈ α.good φ P σ (P.p ^ l * n) ↔ (fun j => β (j + l)) ∈ α.good φ P (turn φ l σ) n := by
  induction l generalizing σ β with
  | zero => simp
  | succ l h =>
    refine .trans ?_ ((good_succ_iff (β := fun j => P.p ^ α.steps φ (turn φ 1 σ) l * β j)
      (by simpa [Pi.mul_def] using nsmul_mem g (P.p ^ α.steps φ (turn φ 1 σ) l))).trans (h (good_shift g 1)))
    rw [steps_add, pow_succ', pow_add]; simp only [mul_assoc]

theorem good_div {i} (g : β ∈ α.good φ P (α.type i) 0) (z : β 0 = 0) {l} (h : 0 < l) : (fun j => β (j + l) / P.p) ∈ α.good φ P (turn φ l (α.type i)) 0 := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  exact good_shift ((good_spread (n := 0) (β' := fun j => β (j + 1) / P.p) (fun _ => z) (by simp [mul_div_cancel₀ _ P.p_ne_zero])).1 g) l

variable [A.Algebraic]

theorem good_act (f : P.Frobenius 1 φ) (g : β ∈ α.good φ P σ n) {x} (h : P.v (σ x) ≤ 1) : (fun j => turn φ j σ x * β j) ∈ α.good φ P σ n := by
  obtain ⟨y, z, u, e⟩ := P.exists_fraction h
  refine good_mul g (fun H => mul_mem (H.frame.type_mem _ y) (Model.inv_mem_mult (H.frame.type_mem _ z))) fun i j t => ?_
  have : z ≠ 0 := by rintro rfl; simp at u
  simp [← t, f.v_turn, u, ← e, this]

theorem Host.mem_curves (H G : α.Host P) {y} (m : y ∈ H.X.curves n) (k l) :
    (fun i d => α.coord (G.b l) i * ((α.base H.b)⁻¹ *ᵥ (y · d)) (α.idx i k)) ∈ G.X.curves n := by
  convert H.frame.mem_curves G.X (a := Pi.single k (G.b l)) (fun j x i => ?_) m using 3 with i d
  · refine .trans ?_ (congrFun (mulVec_mulVec ..) i)
    rw [base_mulVec, Fintype.sum_eq_single k (by simp +contextual)]; simp
  · by_cases e : j = k
    exacts [by simpa [e] using G.frame.act_mem i l, by simp [e]]

theorem Host.solve (H : α.Host P) (z) : (α.base H.b)⁻¹ *ᵥ α.base H.b *ᵥ z = z := by
  rw [mulVec_mulVec, nonsing_inv_mul _ ((α.isUnit_base H.frame.exists_eq).map detMonoidHom), one_mulVec]

theorem curve_eq_base (b : κ → V) (k j) : (α.curve φ P σ (b k) β · (P.p ^ j)) =
    α.base b *ᵥ fun i => if α.col i = k then if turn φ j σ = α.type i then β j / P.p ^ α.steps φ σ j else 0 else 0 := by
  ext; simp [base_mulVec, curve_pow, mul_div_assoc]

theorem Host.mem_good (H : α.Host P) (k) : β ∈ α.good φ P σ n ↔ α.curve φ P σ (H.b k) β ∈ H.X.curves n := by
  refine Power.mem_good.trans ⟨fun h => h H k, fun h G l => ?_⟩
  convert H.mem_curves G h k l using 1
  ext i d
  obtain ⟨j, rfl⟩ | z := em (∃ j, P.p ^ j = d)
  · rw [curve_eq_base, H.solve]; simp [curve_pow, mul_div_assoc]
  · simp [curve_eq_zero z, mulVec]

def Host.lie (H : α.Host P) : Matrix ι ι Qbar := (α.base H.b)⁻¹ * jacobian H.X.log

theorem Host.isUnit_lie (H : α.Host P) : IsUnit H.lie := (isUnit_nonsing_inv_iff.2 (α.isUnit_base H.frame.exists_eq)).mul H.X.isUnit_jacobian

theorem Host.lie_coeffs (H : α.Host P) (x) : (α.base H.b)⁻¹ *ᵥ (H.X.coeffs x · 1) = H.lie *ᵥ fun k => (jacobian x.germ k ()).1 :=
  (congrArg _ (funext (H.X.coeffs_one x))).trans (mulVec_mulVec ..)

theorem Host.lie_curve (H : α.Host P) {x i} (e : H.X.coeffs x = α.curve φ P (α.type i) (H.b (α.col i)) β) :
    (H.lie *ᵥ fun k => (jacobian x.germ k ()).1) = Pi.single i (β 0) := by
  rw [← lie_coeffs, e, ← pow_zero P.p, curve_eq_base, H.solve]
  ext j; simp only [Pi.single_apply, α.index_eq_iff (i := j), ← ite_and]; simp [eq_comm, and_comm]

theorem Host.exists_good (H : α.Host P) (s : P.Separates M) (f : P.Frobenius 1 φ) (r : ι → P.ring) (i) :
    ∃ β ∈ α.good φ P (α.type i) 0, β ∈ numbers ℕ ∧ β 0 = (H.lie *ᵥ fun k => (r k).1) i := by
  let x : H.X.law.Pt Unit := ⟨.ofMatrix (.of fun k _ => r k)⟩
  let z d := (α.base H.b)⁻¹ *ᵥ (H.X.coeffs x · d)
  refine ⟨fun j => P.p ^ α.steps φ (α.type i) j * ∑ k, if α.type k = turn φ j (α.type i) ∧ α.col k = α.col i then z (P.p ^ j) k else 0,
    Power.mem_good.2 fun G l => ?_, numbers_mul (numbers_pow ..) (numbers_sum fun k => numbers_ite (numbers_sum fun l => numbers_mul (numbers_const _) ?_)), ?_⟩
  · have c := Model.cuts_forall fun y => Model.cuts_small (sub_mem (Model.pow_mem_mult (s.emb (α.type i) y)) (G.frame.type_mem G.X y))
    convert c.2 0 _ (Model.cuts_typical.2 0 _ (H.mem_curves G (Model.curves_anti zero_le (H.X.coeffs_mem x)) (α.col i) l)) using 1
    ext k d
    obtain ⟨j, rfl⟩ | n := em (∃ j, P.p ^ j = d)
    swap; · simp [curve_eq_zero n, n]
    have : turn φ j (α.type i) = α.type k ↔ ∀ y : 𝓞 M, P.v (α.type i y ^ P.p ^ j - α.type k y) < 1 :=
      (s.turn_eq_iff f).trans (forall_congr' fun y => by rw [← map_pow P.res, P.res_eq_res]; rfl)
    by_cases e : turn φ j (α.type i) = α.type k <;> simp [curve_pow, ← this, e, ← idx_eq_iff, z, mul_div_assoc, P.prime.ne_zero, -mul_eq_mul_left_iff]
  · exact numbers_comp (Germ.Defined.comp (x := x.germ.map P.ring.subtype) H.X.log_field (by simpa [x] using Germ.defined_ofMatrix _) l) _
  · simp [← idx_eq_iff, z, H.lie_coeffs, x]

end SteinbergForms.Abelian.Torus.Power

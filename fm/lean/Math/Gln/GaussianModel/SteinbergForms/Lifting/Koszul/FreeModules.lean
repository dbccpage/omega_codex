import Gln.GaussianModel.SteinbergForms.Lifting.Koszul.HomologyLength
import Gln.GaussianModel.SteinbergForms.Lifting.Statements
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

noncomputable section

namespace SteinbergForms.Lifting.poly
open CategoryTheory Limits RamanujanBound Preadditive Degrees Koszul
open Finset hiding sum_comp
open MvPolynomial hiding C

variable {r a b : ℕ} {C : Type*} [Category* C] [Abelian C] {p : MvPolynomial (Fin r) ℚ} {L Y : C}

theorem mem_X (a) (i : Fin r) : X i ∈ (poly r).hom a (a + 1) := Forms.mem_hom (A := poly r) (isHomogeneous_X ℚ i)

theorem isChain (r a : ℕ) : (poly r).degrees.IsChain (a + ·) X := ⟨fun i _ => mem_X _ i, fun _ _ => .all ..⟩

@[reducible] def shift (k : ℕ) : (poly r).Mod C ⥤ (poly r).Mod C where
  obj P := P.comap _ (.id _) (k + ·) fun m => by obtain rfl | ⟨_, rfl, h⟩ := Forms.hom_cases m; exacts [zero_mem _, Forms.mem_hom h (add_assoc ..)]
  map u := ⟨fun _ => u.app _, fun m => u.comm <| by obtain rfl | ⟨_, rfl, h⟩ := Forms.hom_cases m; exacts [zero_mem _, Forms.mem_hom h (add_assoc ..)]⟩

instance : (shift a : (poly r).Mod C ⥤ _).Additive where

def monomials (r a : ℕ) : Finset (Fin r →₀ ℕ) := univ.finsuppAntidiag a

theorem card_monomials : #(monomials r a) = (r + a - 1).choose a := by simp [monomials, card_finsuppAntidiag_nat_eq_choose]

theorem mem_monomials {m} : m ∈ monomials r a ↔ m.degree = a := by simp [monomials, Finsupp.degree_eq_sum]

theorem monomial_mem (m : monomials r a) : monomial m.1 1 ∈ (poly r).sec a := isHomogeneous_monomial _ (mem_monomials.1 m.2)

section
variable [Linear ℚ C]

def gen (L : C) (a : ℕ) : MvPolynomial (Fin r) ℚ →ₗ[ℚ] (L ⟶ ⨁ fun _ : monomials r a => L) where
  toFun p := biproduct.lift fun m => p.coeff m • 𝟙 L
  map_add' _ _ := by ext; simp [add_smul]
  map_smul' _ _ := by ext; simp [mul_smul]

theorem gen_ext {f g : (⨁ fun _ : monomials r a => L) ⟶ Y} (h : ∀ p ∈ (poly r).sec a, gen L a p ≫ f = gen L a p ≫ g) : f = g := by
  refine biproduct.hom_ext' _ _ fun m => ?_
  rw [show biproduct.ι _ m = gen L a (monomial m.1 1) by ext k; by_cases e : m = k <;> simp [gen, e], h _ (monomial_mem m)]

def ofFun (a : ℕ) (φ : MvPolynomial (Fin r) ℚ → (L ⟶ Y)) : (⨁ fun _ : monomials r a => L) ⟶ Y := biproduct.desc fun m => φ (monomial m.1 1)

theorem gen_ofFun {φ : MvPolynomial (Fin r) ℚ → (L ⟶ Y)} (m : p ∈ (poly r).sec a)
    (h : ∀ p ∈ (poly r).sec a, ∀ q ∈ (poly r).sec a, φ (p + q) = φ p + φ q) : gen L a p ≫ ofFun a φ = φ p := by
  let f : (poly r).sec a →+ (L ⟶ Y) := .mk' (φ ·) fun p q => h _ p.2 _ q.2
  have : ∑ k : monomials r a, p.coeff k • (⟨_, monomial_mem k⟩ : (poly r).sec a) = ⟨p, m⟩ := by
    refine Subtype.ext ((Submodule.coe_sum ..).trans ((sum_coe_sort _ fun k => p.coeff k • monomial k (1 : ℚ)).trans (MvPolynomial.ext _ _ fun k => ?_)))
    simpa [coeff_sum, mem_monomials] using fun e => (IsHomogeneous.coeff_eq_zero m e).symm
  refine .trans ?_ (congrArg f this)
  rw [map_sum]
  exact biproduct.lift_desc.trans (sum_congr rfl fun k _ => .trans (by simp [f]) (map_rat_smul f ..).symm)

def op (L : C) (a b : ℕ) (l : MvPolynomial (Fin r) ℚ →ₗ[ℚ] MvPolynomial (Fin r) ℚ) := ofFun a fun p => gen L b (l p)

@[reassoc] theorem gen_op (m : p ∈ (poly r).sec a) (l) : gen L a p ≫ op L a b l = gen L b (l p) := gen_ofFun m (by simp)

@[reassoc] theorem gen_map (f : L ⟶ Y) : gen L a p ≫ (biproduct.map fun _ => f) = f ≫ gen Y a p := by ext; simp [gen]

theorem hom_zero : (poly r).hom 0 a = (poly r).sec a := Forms.hom_eq _ (zero_add a)

theorem mul_mem_sec {s} (h : s ∈ (poly r).hom a b) (m : p ∈ (poly r).sec a) : s * p ∈ (poly r).sec b :=
  hom_zero.le ((poly r).degrees.mul_mem h (hom_zero.ge m))

variable (r) in
@[reducible] def free : C ⥤ (poly r).Mod C where
  obj L := {
    obj a := ⨁ fun _ : monomials r a => L
    act a b s := op L a b (.mulLeft ℚ s)
    act_one _ := gen_ext fun _ m => by simp [gen_op m]
    act_add _ _ := gen_ext fun _ m => by simp [gen_op m, add_mul]
    act_mul _ k := gen_ext fun _ m => by simp [gen_op m, gen_op_assoc m, gen_op (mul_mem_sec k m)] }
  map f := ⟨fun _ => biproduct.map fun _ => f, fun _ => gen_ext fun _ m => by simp only [gen_op_assoc m, gen_map, gen_map_assoc, gen_op m]⟩

instance : (free r : C ⥤ _).Additive where

def counit (P : (poly r).Mod C) : (free r).obj (P.obj 0) ⟶ P where
  app a := ofFun a (P.act 0 a)
  comm h := gen_ext fun _ m => by
    have k {a p} (m : p ∈ (poly r).sec a) := gen_ofFun (φ := P.act 0 a) m fun _ p _ q => P.act_add (hom_zero.ge p) (hom_zero.ge q)
    simp only [gen_op_assoc m, LinearMap.mulLeft_apply, k (mul_mem_sec h m), reassoc_of% k m, P.act_mul h (hom_zero.ge m)]

@[reassoc] theorem gen_counit (P : (poly r).Mod C) (m : p ∈ (poly r).sec a) : gen _ a p ≫ (counit P).app a = P.act 0 a p :=
  gen_ofFun m fun _ p _ q => P.act_add (hom_zero.ge p) (hom_zero.ge q)

theorem counit_comm {P Q : (poly r).Mod C} (u : P ⟶ Q) : counit P ≫ u = (free r).map (u.app 0) ≫ counit Q :=
  Mod.hom_ext fun _ => gen_ext fun _ m => by simp only [Mod.comp_app, gen_counit_assoc P m, gen_map_assoc, gen_counit Q m, u.comm (hom_zero.ge m)]

def relations : (poly r).Mod C ⥤ (poly r).Mod C where
  obj P := kernel (counit P)
  map u := kernel.map _ _ _ _ (counit_comm u)
  map_id _ := (cancel_mono (kernel.ι _)).1 <| by rw [kernel.lift_ι, Mod.id_app, (free r).map_id, Category.id_comp, Category.comp_id]
  map_comp _ _ := (cancel_mono (kernel.ι _)).1 <| by
    rw [kernel.lift_ι, Mod.comp_app, (free r).map_comp, Category.assoc, kernel.lift_ι, kernel.lift_ι_assoc, Category.assoc]

instance : (relations : (poly r).Mod C ⥤ _).Additive := ⟨fun {_ Q u v} => show kernel.map _ (counit Q) _ _ (counit_comm (u + v)) =
    kernel.map _ _ _ _ (counit_comm u) + kernel.map _ _ _ _ (counit_comm v) from (cancel_mono (kernel.ι _)).1 <| by
  rw [add_comp, kernel.lift_ι, kernel.lift_ι, kernel.lift_ι, Mod.add_app, (free r).map_add, comp_add]⟩

abbrev syzygy : (poly r).Mod C ⥤ (poly r).Mod C := relations ⋙ shift 1

theorem syzygy_obj (P : (poly r).Mod C) : syzygy.obj P = (shift 1).obj (kernel (counit P)) := rfl

end

abbrev diff (P : (poly r).Mod C) (b j : ℕ) := up (fun i => P.act b (b + 1) (X i)) j

theorem diff_diff (P : (poly r).Mod C) (b j) : diff P b j ≫ diff P (b + 1) (j + 1) = 0 :=
  up_up (fun _ _ => P.act_comm (.all ..) (mem_X _ _) (mem_X _ _) (mem_X _ _) (mem_X _ _)) j

variable [SemiLength C]

theorem defect_nonneg (w) (P : (poly r).Mod C) : 0 ≤ defect w P := sum_nonneg fun a _ => P.homology_nonneg (isChain r a)

theorem defect_mono (P : (poly r).Mod C) : Monotone (defect · P) := fun _ _ h =>
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun a _ _ => P.homology_nonneg (isChain r a)

theorem defect_short {M N P : (poly r).Mod C} {u : M ⟶ N} {v : N ⟶ P} (h : Mod.IsShort u v) (w) : defect w M ≤ defect w N + defect w P ∧
    defect w N ≤ defect w M + defect w P ∧ defect w P ≤ defect w M + defect w N := by
  simp only [defect, ← sum_add_distrib]
  refine ⟨?_, ?_, ?_⟩ <;> exact sum_le_sum fun a _ => by linarith [h.homology (isChain r a)]

theorem defect_add (k w) (P : (poly r).Mod C) : defect (k + w) P = defect k P + defect w ((shift k).obj P) :=
  (sum_range_add ..).trans (congrArg _ (sum_congr rfl fun a _ => congrArg (P.homology · X) (funext (add_assoc k a))))

def cycles (P : (poly r).Mod C) (b j : ℕ) : ℝ := r.choose j * len (P.obj b) - rank (diff P b j)

theorem gap_zero (P : (poly r).Mod C) (a) : gap (P.diff (a + ·) X) 0 = cycles P a 0 := congrArg (· - _) (by simp)

theorem gap_succ (P : (poly r).Mod C) (a j) : gap (P.diff (a + ·) X) (j + 1) = cycles P (a + j + 1) (j + 1) - rank (diff P (a + j) j) :=
  congrArg (· - _ - _) (by simp [add_assoc])

theorem cycles_nonneg (P : (poly r).Mod C) (b j) : 0 ≤ cycles P b j := by simpa [cycles] using rank_le_src (diff P b j)

theorem rank_le_cycles (P : (poly r).Mod C) (b j) : rank (diff P b j) ≤ cycles P (b + 1) (j + 1) := by
  simpa [cycles, le_sub_iff_add_le] using rank_add_rank_le (diff_diff P b j)

variable [Linear ℚ C] (L)

theorem rank_nsmul_id {k : ℕ} (h : k ≠ 0) : rank (k • 𝟙 L) = len L := by rw [← Nat.cast_smul_eq_nsmul ℚ, rank_smul (by simpa), rank_id]

theorem cycles_free_zero [NeZero r] (b) : cycles ((free r).obj L) b 0 = 0 := by
  have := rank_comp_le_left (diff ((free r).obj L) b 0) (down (fun i => op L (b + 1) b (pderiv i).toLinearMap) 0)
  rw [up_down_zero, show ∑ i, _ = (b + r) • 𝟙 _ from gen_ext fun p m => ?_] at this
  · exact le_antisymm (by simpa [cycles, rank_nsmul_id, NeZero.ne r] using this) (cycles_nonneg ..)
  simp only [comp_sum, gen_op_assoc m, LinearMap.mulLeft_apply, gen_op (mul_mem_sec (mem_X _ _) m), ← map_sum]
  simp [sum_add_distrib, IsHomogeneous.sum_X_mul_pderiv m, add_smul, -nsmul_eq_mul]

theorem cycles_free (b j) : cycles ((free r).obj L) (b + 1) (j + 1) = rank (diff ((free r).obj L) b j) := by
  let c (b) (i : Fin r) := op L (b + 1) b (pderiv i).toLinearMap
  have := (rank_add_le ..).trans (add_le_add (rank_comp_le_left (diff ((free r).obj L) (b + 1) (j + 1)) (down (c _) _))
    (rank_comp_le_right (down (c b) j) (diff ((free r).obj L) b j)))
  have d {p} (m : p ∈ (poly r).sec (b + 1)) (i) : pderiv i p ∈ (poly r).sec b := IsHomogeneous.pderiv m
  rw [up_down (𝟙 _) fun i k => gen_ext fun p m => ?_, show ∑ i, _ = (b + 1) • 𝟙 _ from gen_ext fun p m => ?_, ← add_smul] at this
  · exact le_antisymm (by simpa [cycles, rank_nsmul_id, add_comm (rank (diff _ b j))] using this) (rank_le_cycles ..)
  · simp only [comp_sum, c, gen_op_assoc m, Derivation.coeFn_coe, gen_op (d m _), ← map_sum, LinearMap.mulLeft_apply, IsHomogeneous.sum_X_mul_pderiv m]
    simp [-nsmul_eq_mul]
  · simp only [comp_add, c, gen_op_assoc m, Derivation.coeFn_coe, gen_op (d m _), LinearMap.mulLeft_apply, gen_op (mul_mem_sec (mem_X _ _) m)]
    by_cases e : i = k <;> simp [e]

theorem defect_free [NeZero r] (w) : defect w ((free r).obj L) = 0 := sum_eq_zero fun a _ => (Mod.homology_eq ..).trans <| sum_eq_zero fun
  | 0, _ => (gap_zero ..).trans (cycles_free_zero ..)
  | _ + 1, _ => (gap_succ ..).trans (sub_eq_zero.2 (cycles_free ..))

theorem defect_shift_free [NeZero r] (k w) : defect w ((shift k).obj ((free r).obj L)) = 0 := by
  linarith [defect_add k w ((free r).obj L), defect_free (r := r) L k, defect_free (r := r) L (k + w)]

end SteinbergForms.Lifting.poly

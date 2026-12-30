import Gln.GaussianModel.SteinbergForms.Crossing.Eigenform.HeckeOperator
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.SpecialLinear
noncomputable section
namespace SteinbergForms.Definite.Wang.Signs
open Filter Topology Crossing Matrix
open Matrix.SpecialLinearGroup (toGL)
open scoped MatrixGroups commutatorElement
variable [Base] {K : Type} [NormedField K]

def torus : (Fin n → Kˣ) →* GL (Fin n) K := (Units.map (diagonalRingHom (Fin n) K).toMonoidHom).comp MulEquiv.piUnits.symm.toMonoidHom

@[simp] theorem val_torus (d : Fin n → Kˣ) : (torus d).1 = diagonal fun i => (d i).1 := rfl

def homothety : Kˣ →* GL (Fin n) K := Units.map (algebraMap K (Mat K)).toMonoidHom

theorem homothety_comm (c : Kˣ) (g) : Commute (homothety c) g := Units.ext (Algebra.commutes c.1 g.1)

def corner (ϖ : Kˣ) (j i : Fin n) : Kˣ := if i < j then ϖ else 1

variable [IsUltrametricDist K] (ϖ : Kˣ)

variable (K) in
def vertex : Subgroup (GL (Fin n) K) := homothety.range ⊔ integralGL K

theorem torus_mem {d : Fin n → Kˣ} (h : ∀ i, ‖(d i).1‖ = 1) : torus d ∈ integralGL K := by
  have k {d : Fin n → Kˣ} (h : ∀ i, ‖(d i).1‖ = 1) : (torus d).1 ∈ integralMat K := fun i j => by by_cases e : i = j <;> simp [e, h]
  exact ⟨k h, k (d := d⁻¹) (by simpa)⟩

theorem exists_perm (σ : Equiv.Perm (Fin n)) : ∃ w ∈ integralGL K, ∀ d, w * torus d = torus (d ∘ σ) * w := by
  have k (σ : Equiv.Perm (Fin n)) : σ.toPEquiv.toMatrix ∈ integralMat K := fun i j => by rw [PEquiv.toMatrix_apply]; split <;> simp
  have e : σ.toPEquiv.toMatrix * σ.symm.toPEquiv.toMatrix = (1 : Mat K) := by simp [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans]
  refine ⟨⟨_, _, e, mul_eq_one_comm.1 e⟩, ⟨k _, k _⟩, fun d => ?_⟩
  ext i j
  by_cases e : σ i = j <;> simp [e]

theorem transvection_mem {i j : Fin n} (h : i ≠ j) {c : K} (l : ‖c‖ ≤ 1) : toGL (.transvection h c) ∈ integralGL K := by
  have k {c : K} (l : ‖c‖ ≤ 1) : (SpecialLinearGroup.transvection h c).1 ∈ integralMat K := fun r s => by
    rw [SLn.transvection_apply]; exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (by split <;> simp) (by split <;> simp [l]))
  exact ⟨k l, show (SpecialLinearGroup.transvection h c)⁻¹.1 ∈ integralMat K by rw [SpecialLinearGroup.transvection_inv]; exact k (by simpa)⟩

theorem integral_mem_nhds : (integralGL K : Set (GL (Fin n) K)) ∈ 𝓝 1 := IsOpen.mem_nhds (Submonoid.isOpen_units <| isOpen_iff_eventually.2 fun x m =>
  eventually_all.2 fun i => eventually_all.2 fun j => by
    simpa using ((continuous_id.matrix_elem i j).tendsto x).eventually_mem ((IsUltrametricDist.isOpen_closedBall 0 one_ne_zero).mem_nhds (by simpa using m i j))) (one_mem _)

def chamber : Subgroup (GL (Fin n) K) where
  carrier := {g | ∃ σ : Equiv.Perm (Fin n), ∀ j, (torus (corner ϖ (σ j)))⁻¹ * g * torus (corner ϖ j) ∈ vertex K}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := fun ⟨σ, a⟩ ⟨τ, b⟩ => ⟨σ * τ, fun j => by simpa [mul_assoc] using mul_mem (a (τ j)) (b j)⟩
  inv_mem' := fun ⟨σ, a⟩ => ⟨σ.symm, fun j => by simpa [mul_assoc] using inv_mem (a (σ.symm j))⟩

theorem torus_mem_chamber {d} (m : torus d ∈ vertex K) : torus d ∈ chamber ϖ := ⟨1, fun j => by
  rwa [← map_inv, ← map_mul, ← map_mul, Equiv.Perm.one_apply, inv_mul_cancel_comm]⟩

theorem homothety_mem (c) : homothety c ∈ chamber ϖ := torus_mem_chamber ϖ (d := fun _ => c) (Subgroup.mem_sup_left ⟨c, rfl⟩)

theorem chamber_mem_nhds : (chamber ϖ : Set (GL (Fin n) K)) ∈ 𝓝 1 :=
  (eventually_all.2 fun j => (Continuous.tendsto' (f := fun g => (torus (corner ϖ j))⁻¹ * g * torus (corner ϖ j)) (by fun_prop) 1 1 (by simp)).eventually_mem
    integral_mem_nhds).mono fun _ m => ⟨1, fun j => Subgroup.mem_sup_right (m j)⟩

theorem relIndex_chamber : (vertex K).relIndex (chamber ϖ) ≠ 0 := by
  choose σ m using fun q : chamber ϖ ⧸ (vertex K).subgroupOf _ => q.out.2
  have : Finite _ := .of_injective (σ · 0) fun a b (e : σ a 0 = σ b 0) => by
    rw [← a.out_eq', ← b.out_eq']
    exact QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf, e, mul_assoc, show corner ϖ 0 = 1 from rfl] using mul_mem (inv_mem (m a 0)) (m b 0))
  exact Subgroup.index_ne_zero_of_finite

theorem exists_turning (j) : ∃ w ∈ integralGL K, torus (corner ϖ j) * w ∈ chamber ϖ := by
  obtain ⟨w, mem, e⟩ := exists_perm (K := K) (.subRight j)
  refine ⟨w, mem, .addRight j, fun i => ?_⟩
  rw [mul_assoc, mul_assoc, e, ← mul_assoc, ← mul_assoc, ← map_inv, ← map_mul, ← map_mul]
  refine Subgroup.mul_mem_sup ⟨if n ≤ i.1 + j.1 then ϖ else 1, congrArg torus (a₁ := fun _ => _) (funext fun k => ?_)⟩ mem
  have a := Fin.val_add_eq_ite i j
  have b := Fin.val_add_eq_ite (k - j) j
  rw [sub_add_cancel] at b
  simp only [Pi.mul_apply, Pi.inv_apply, Function.comp_apply, corner, Equiv.coe_addRight, Equiv.subRight_apply, Fin.lt_def]
  generalize i + j = x, k - j = y at *
  split_ifs at * <;> first | omega | simp

theorem exists_det (gen : ∀ x : Kˣ, ∃ k : ℤ, ‖x.1‖ = ‖ϖ.1‖ ^ k) (g : GL (Fin n) K) : ∃ j ∈ chamber ϖ, j.det = g.det ∧ (g ∈ integralGL K → j ∈ integralGL K) := by
  have unit {x : Kˣ} (e : ‖x.1‖ = 1) : ∃ j ∈ chamber ϖ, j.det = x ∧ j ∈ integralGL K :=
    have m := torus_mem (d := Pi.mulSingle 0 x) fun i => by by_cases z : i = 0 <;> simp [z, e]
    ⟨_, torus_mem_chamber ϖ (Subgroup.mem_sup_right m), Units.ext (by simp [← Units.coe_prod]), m⟩
  by_cases m : g ∈ integralGL K
  · simpa only [m, true_imp_iff] using unit (x := g.det) (norm_det_integral m)
  obtain ⟨r, mem, e⟩ : ∃ r ∈ chamber ϖ, ‖r.det.1‖ = ‖ϖ.1‖ := let ⟨w, i, m⟩ := exists_turning ϖ 1; ⟨_, m, by
    have this (i : Fin n) : i < 1 ↔ i = 0 := by rw [Fin.lt_def, Fin.val_one', Nat.mod_eq_of_lt (by have := two_le_m; unfold n; omega)]; simp
    simp [norm_det_integral i, corner, this, apply_ite Units.val, -norm_prod]⟩
  obtain ⟨k, p⟩ := gen g.det
  obtain ⟨j, i, d, -⟩ := unit (x := g.det / r.det ^ k) (by
    rw [Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val, norm_div, norm_zpow, e, ← p, div_self (norm_ne_zero_iff.2 g.det.ne_zero)])
  exact ⟨j * r ^ k, mul_mem i (zpow_mem mem k), by rw [map_mul, map_zpow, d, div_mul_cancel], m.elim⟩

theorem eq_top_of_face (small : ‖ϖ.1‖ < 1) {H : Subgroup SL(n, K)} (int : ∀ g, toGL g ∈ integralGL K → g ∈ H)
    (face : ∀ g, (∀ j ≠ 0, (torus (corner ϖ j))⁻¹ * toGL g * torus (corner ϖ j) ∈ integralGL K) → g ∈ H) : H = ⊤ := by
  let R (c : K) (i j : Fin n) := ∃ h : i ≠ j, .transvection h c ∈ H
  have mul {a b i j k} (h : i ≠ k) : R a i j → R b j k → R (a * b) i k := fun ⟨p, x⟩ ⟨q, y⟩ =>
    ⟨h, SLn.commutator_transvection p q h a b ▸ mul_mem (mul_mem (mul_mem x y) (inv_mem x)) (inv_mem y)⟩
  have low {c i j} (h : i ≠ j) (l : ‖c‖ ≤ 1) : R c i j := ⟨h, int _ (transvection_mem h l)⟩
  have row {c i j k} (r : R c i j) (h : i ≠ k) : R c i k := (eq_or_ne j k).elim (· ▸ r) fun z => mul_one c ▸ mul h r (low z norm_one.le)
  have col {c i j k} (r : R c j k) (h : i ≠ k) : R c i k := (eq_or_ne i j).elim (· ▸ r) fun z => one_mul c ▸ mul h (low z norm_one.le) r
  have ne : Fin.last m ≠ 0 := Fin.last_pos'.ne'
  have start : R ϖ.1⁻¹ (.last m) 0 := ⟨ne, face _ fun j z => by
    convert transvection_mem (K := K) ne norm_one.le
    rw [← map_inv]; ext r s
    simp only [Units.val_mul, val_torus, diagonal_mul, mul_diagonal, SpecialLinearGroup.coe_GL_coe_matrix, SLn.transvection_apply]
    obtain ⟨rfl, rfl⟩ | h := em (Fin.last m = r ∧ 0 = s)
    · simp only [ne]; simp [corner, j.le_last.not_gt, Fin.pos_iff_ne_zero, z]
    · simp only [h]; by_cases e : r = s <;> simp [e]⟩
  have big {i j} (h : i ≠ j) : R ϖ.1⁻¹ i j := let ⟨_, a, b⟩ := exists_third_index (.last m) i; row (col (row start a) b.symm) h
  have all (r : ℕ) : ∀ c : K, ‖ϖ.1 ^ r * c‖ ≤ 1 → ∀ i j, i ≠ j → R c i j := by
    induction r with
    | zero => exact fun c l _ _ h => low h (by simpa using l)
    | succ r ih => exact fun c l i j h => let ⟨k, a, b⟩ := exists_third_index i j
        inv_mul_cancel_left₀ ϖ.ne_zero c ▸ mul h (big a) (ih _ (by rwa [← mul_assoc, ← pow_succ]) k j b)
  refine SLn.eq_top_of_transvection fun i j h c => ?_
  obtain ⟨r, l⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one small).mul_const c).norm.eventually_le_const (u := 1) (by simp)).exists
  exact (all r c l i j h).2

theorem exists_mean (small : ‖ϖ.1‖ < 1) : ∃ r : Fin n → GL (Fin n) K, (∀ i, r i ∈ chamber ϖ) ∧
    ∀ {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : GL (Fin n) K →* Module.End ℂ W) (v : W), (∀ g ∈ vertex K, ρ g v = v) →
      (∀ g ∈ chamber ϖ, ρ g (∑ i, ρ (r i) v) = ∑ i, ρ (r i) v) ∧ (∑ i, ρ (r i) v = 0 → ∀ g, ρ (toGL g) v = v) := by
  choose w int mem using exists_turning ϖ
  refine ⟨_, mem, fun {W} _ _ ρ v fix => ?_⟩
  have same {a b} (m : a⁻¹ * b ∈ vertex K) : ρ b v = ρ a v := by rw [← mul_inv_cancel_left a b, map_mul, Module.End.mul_apply, fix _ m]
  simp only [map_mul, Module.End.mul_apply, fix _ (Subgroup.mem_sup_right (int _))]
  refine ⟨fun g ⟨σ, m⟩ => (map_sum ..).trans (Fintype.sum_equiv σ _ _ fun j => by simpa only [map_mul] using! same (by simpa only [mul_assoc] using m j : _ * (g * _) ∈ _)), fun zero g => ?_⟩
  let _ := MulAction.compHom W (ρ.comp toGL)
  refine (eq_top_of_face ϖ small (H := MulAction.stabilizer _ v) (fun _ m => fix _ (Subgroup.mem_sup_right m)) fun g m => ?_).ge (Subgroup.mem_top g)
  have : ∑ j, (ρ (toGL g * torus (corner ϖ j)) v - ρ (torus (corner ϖ j)) v) = 0 := by simp [← map_sum, zero]
  rw [Fintype.sum_eq_single 0 fun j z => sub_eq_zero.2 (same (Subgroup.mem_sup_right (by simpa only [mul_assoc] using m j z))), show corner ϖ 0 = 1 from rfl] at this
  exact show ρ (toGL g) v = v by simpa [sub_eq_zero] using this

end SteinbergForms.Definite.Wang.Signs

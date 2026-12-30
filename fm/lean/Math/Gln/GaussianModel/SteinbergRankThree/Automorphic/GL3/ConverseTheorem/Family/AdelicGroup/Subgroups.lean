import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup.CongruenceSubgroups

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField IsDedekindDomain Filter Topology
open scoped Pointwise Matrix

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}
  {a b g u κ : G k n} {S S' : Set (Option (Place k))} {v : Place k} {ψ : AddChar (Adele k) Circle}

open Grp

def transp (g : G k n) : G k n :=
  ⟨g.1ᵀ, g⁻¹.1ᵀ, by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]⟩

@[simp] theorem transp_apply (g : G k n) (i j) : transp g i j = g j i := rfl
theorem transp_mul (a b : G k n) : transp (a * b) = transp b * transp a := Units.ext (Matrix.transpose_mul _ _)
theorem transp_inv (g : G k n) : transp g⁻¹ = (transp g)⁻¹ := rfl
@[simp] theorem transp_transp (g : G k n) : transp (transp g) = g := rfl
theorem Grp.transp_one : transp (1 : G k n) = 1 := Units.ext Matrix.transpose_one

def invTranspose₃ : G k n →* G k n := ⟨⟨fun g => transp g⁻¹, transp_one⟩, fun a b => transp_mul b⁻¹ a⁻¹⟩

theorem invTranspose_eq (g : G k n) : invTranspose₃ g = transp g⁻¹ := rfl
@[simp] theorem invTranspose_invTranspose₁₂ (g : G k n) : invTranspose₃ (invTranspose₃ g) = g := rfl

theorem Grp.one_symm (i j) : (1 : G k n) i j = (1 : G k n) j i := by simp [Matrix.one_apply, eq_comm]

theorem Grp.transp_sub_one (i j) : ((transp g).1 - 1) i j = (g.1 - 1) j i := congrArg (g j i - ·) (one_symm i j)

theorem _root_.AutomorphicGLn.Statement.Adelic.HasOrder.transp {j} (h : HasOrder g v j) : HasOrder (Family.transp g) v j :=
  ⟨fun _ _ => h.1 _ _, by rw [← h.2, ← Matrix.det_transpose g.1]; rfl⟩

theorem transp_mem_At (h : g ∈ SubgroupAtPlaces k n S) : transp g ∈ SubgroupAtPlaces k n S := fun w hw => by
  cases w <;> intro i j <;> rw [one_symm] <;> exact h _ hw j i

theorem transp_mem_maximalCompact (h : g ∈ Kmax k n) : transp g ∈ Kmax k n :=
  ⟨Matrix.transpose_mem_unitaryGroup_iff.2 h.1, fun v => (h.2 v).transp⟩

theorem transp_mem_Cong {S e} (h : g ∈ Cong k n S e) : transp g ∈ Cong k n S e :=
  ⟨transp_mem_At h.1, fun v => ⟨(h.2 v).1.transp, fun i j => by rw [transp_sub_one]; exact (h.2 v).2 j i⟩⟩

theorem mem_Uni : u ∈ Uni k n ↔ u.1.BlockTriangular id ∧ ∀ i, u i i = 1 := by
  refine ⟨fun h => ⟨fun i j l => ?_, fun i => by simpa using h i i le_rfl⟩, fun h i j l => ?_⟩
  · simpa [Matrix.one_apply_ne (ne_of_gt l : i ≠ j)] using h i j l.le
  · rcases l.eq_or_lt with rfl | l
    · simpa using h.2 j
    · simpa [Matrix.one_apply_ne l.ne'] using h.1 l

theorem det_of_mem_Uni (h : u ∈ Uni k n) : u.1.det = 1 := by
  simp [Matrix.det_of_isUpperTriangular (mem_Uni.1 h).1, (mem_Uni.1 h).2]

theorem Uni_le_Mir : Uni k n ≤ MirabolicSubgroup₄ k n := fun _ h i j e => h i j (by omega)

theorem mul_apply_of_mem_Mir (ha : a ∈ MirabolicSubgroup₄ k n) (g : G k n) {i : Fin n} (h : i.1 + 1 = n) (j) : (a * g) i j = g i j := by
  simp [Matrix.mul_apply, ha i _ h, Matrix.one_apply]

theorem Grp.radical_mul (ha : a ∈ radical k n r) (hb : b ∈ radical k n r) : a.1 * b.1 = a.1 + b.1 - 1 := by
  have : (a.1 - 1) * (b.1 - 1) = 0 := Matrix.ext fun i j => by
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases h : r ≤ l.1
    · exact mul_eq_zero_of_right _ (sub_eq_zero.2 (hb l j (by omega)))
    · exact mul_eq_zero_of_left (sub_eq_zero.2 (ha i l (by omega))) _
  rw [← sub_eq_zero, ← this]
  noncomm_ring

variable (k n) in
def Rad (r : ℕ) : Subgroup (G k n) where
  carrier := radical k n r
  one_mem' _ _ _ := rfl
  mul_mem' ha hb i j h := by simp [radical_mul ha hb, ha i j h, hb i j h]
  inv_mem' {a} ha i j h := by
    rw [Units.inv_eq_of_mul_eq_one_right (a := 1 + 1 - a.1) (by rw [mul_sub, radical_mul ha ha, mul_add, mul_one, sub_sub_cancel])]
    simp [ha i j h]

theorem Grp.corner_iff : g ∈ corner k n ↔ g ∈ MirabolicSubgroup₄ k n ∧ transp g ∈ MirabolicSubgroup₄ k n :=
  ⟨fun h => ⟨fun i j e => h i j (.inl e), fun i j e => (h j i (.inr e)).trans (one_symm _ _)⟩,
    fun h i j e => e.elim (h.1 i j) fun e => (h.2 j i e).trans (one_symm _ _)⟩

variable (k n) in
def Corner : Subgroup (G k n) where
  carrier := corner k n
  one_mem' _ _ _ := rfl
  mul_mem' ha hb := by
    rw [corner_iff] at *
    exact ⟨mul_mem ha.1 hb.1, by rw [transp_mul]; exact mul_mem hb.2 ha.2⟩
  inv_mem' ha := corner_iff.2 ⟨inv_mem (corner_iff.1 ha).1, inv_mem (corner_iff.1 ha).2⟩

theorem Rad_le_Uni : Rad k n r ≤ Uni k n := fun _ h i j e => h i j (by omega)
theorem coe_mul_of_mem_Rad (ha : a ∈ Rad k n r) (hb : b ∈ Rad k n r) : (a * b).1 = a.1 + b.1 - 1 := radical_mul ha hb

theorem commute_of_mem_Rad (ha : a ∈ Rad k n r) (hb : b ∈ Rad k n r) : Commute a b :=
  Units.ext (by rw [coe_mul_of_mem_Rad ha hb, coe_mul_of_mem_Rad hb ha, add_comm])

theorem Grp.part_entry {i j} (h : g i j = (1 : G k n) i j) : part S g i j = (1 : G k n) i j := by simp [part_apply, h]

theorem part_mem_Uni (S) (h : g ∈ Uni k n) : part S g ∈ Uni k n := fun i j e => part_entry (h i j e)

theorem Grp.part_mem_near {c} (h : g ∈ near n v c) : part S g ∈ near n v c := by
  by_cases hv : some v ∈ S
  · exact near_of_agree h (agree_part hv g)
  · exact near_of_agree (one_mem _) (agree_part_one hv g)

theorem Grp.part_mem_At' (h : g ∈ SubgroupAtPlaces k n S') : part S g ∈ SubgroupAtPlaces k n S' := by
  rw [mem_At_iff_part] at h ⊢
  rw [part_part, Set.inter_comm, ← part_part, h]

theorem part_mem_maximalCompact (S) (h : g ∈ Kmax k n) : part S g ∈ Kmax k n := by
  classical
  exact ⟨by rw [infPart_part]; split_ifs; exacts [h.1, one_mem _], fun v => (part_mem_near (mem_near_one (h.2 v))).1⟩

theorem part_mem_principalCongruenceAdelic (S) {q} (h : g ∈ PrincipalCongruenceAdelic k n q) : part S g ∈ PrincipalCongruenceAdelic k n q :=
  Grp.mem_principalCongruenceAdelic.2 ⟨mem_At_finite_iff.1 (part_mem_At' (mem_At_finite_iff.2 h.1)), fun v => part_mem_near ((Grp.mem_principalCongruenceAdelic.1 h).2 v)⟩

theorem part_mem_Cong (S) {T e} (h : g ∈ Cong k n T e) : part S g ∈ Cong k n T e :=
  ⟨part_mem_At' h.1, fun v => part_mem_near (h.2 v)⟩

def ofGlobal : GL (Fin n) k →* G k n := Matrix.GeneralLinearGroup.map (principal k)

@[simp] theorem ofGlobal_apply (γ : GL (Fin n) k) (i j) : ofGlobal γ i j = principal k (γ i j) := rfl
theorem ofGlobal_mem (γ : GL (Fin n) k) : ofGlobal γ ∈ global k n := ⟨γ, rfl⟩

theorem mem_global_iff : g ∈ global k n ↔ ∀ i j, ∃ x, principal k x = g i j := by
  refine ⟨by rintro ⟨γ, rfl⟩ i j; exact ⟨_, rfl⟩, fun h => ?_⟩
  choose x hx using h
  have e : (principal k).mapMatrix (.of x) = g.1 := Matrix.ext hx
  refine ⟨.mkOfDetNeZero (.of x) fun h => (Matrix.isUnits_det_units g).ne_zero ?_, Units.ext e⟩
  rw [← e, ← RingHom.map_det, h, map_zero]

theorem Grp.real_entry (h : g ∈ real k n) (i j) : g i j ∈ realAdeles k := by
  obtain ⟨a, rfl⟩ := h
  exact (a i j).2

theorem Grp.mem_real (h : ∀ i j, g i j ∈ realAdeles k) (hd : g⁻¹.1.det ∈ realAdeles k) : g ∈ real k n := by
  let b : Matrix (Fin n) (Fin n) (realAdeles k) := .of fun i j => ⟨g i j, h i j⟩
  refine ⟨.mk'' b (.of_mul_eq_one_right ⟨_, hd⟩ (Subtype.ext ?_)), Units.ext rfl⟩
  exact (congrArg (g⁻¹.1.det * ·) ((realAdeles k).subtype.map_det b)).trans (det_inv_mul g)

theorem mem_real_iff [IsImaginaryQuadratic k] : g ∈ real k n ↔ ∀ i j, g i j ∈ realAdeles k :=
  ⟨real_entry, fun h => mem_real h (inv_mem_realAdeles (t := Matrix.GeneralLinearGroup.det g) (det_mem h))⟩

theorem mem_global_real_iff [IsImaginaryQuadratic k] : g ∈ global k n ⊓ real k n ↔ ∀ i j, ∃ x : ℚ, principal k x = g i j := by
  rw [Subgroup.mem_inf, mem_global_iff, mem_real_iff]
  refine ⟨fun h i j => ?_, fun h => ?_⟩
  · obtain ⟨x, e⟩ := h.1 i j
    obtain ⟨x, rfl⟩ := principal_mem_realAdeles_iff.1 (e ▸ h.2 i j)
    exact ⟨x, e⟩
  · choose x hx using h
    exact ⟨fun i j => ⟨_, hx i j⟩, fun i j => hx i j ▸ ratCast_mem_realAdeles _⟩

theorem Grp.idem_real (hS : ∀ v ∈ S, ∀ w, under w = under v → w ∈ S) : idem S ∈ realAdeles k := by
  convert idem_mem_realAdeles (k := k) (under '' S)
  exact Set.ext fun w => ⟨fun h => ⟨w, h, rfl⟩, fun ⟨v, h, e⟩ => hS v h w e.symm⟩

theorem part_mem_real [IsImaginaryQuadratic k] (hS : ∀ v ∈ S, ∀ w, under w = under v → w ∈ S) (h : g ∈ real k n) : part S g ∈ real k n :=
  mem_real_iff.2 fun i j => by
    rw [part_apply]
    exact add_mem (one_entry_mem _ i j) (mul_mem (idem_real hS) (sub_mem (real_entry h i j) (one_entry_mem _ i j)))

theorem transp_mem_global (h : g ∈ global k n) : transp g ∈ global k n :=
  mem_global_iff.2 fun i j => mem_global_iff.1 h j i

theorem transp_mem_real (h : g ∈ real k n) : transp g ∈ real k n :=
  mem_real (fun i j => real_entry h j i) (det_mem fun i j => real_entry (inv_mem h) j i)

theorem coe_torus (t : Fin n → (Adele k)ˣ) : (torus t).1 = Matrix.diagonal fun i => (t i).1 := rfl
theorem torus_apply (t : Fin n → (Adele k)ˣ) (i j) : torus t i j = if i = j then (t i).1 else 0 := rfl
theorem torus_mul_apply (t) (g : G k n) (i j) : (torus t * g : G k n) i j = (t i).1 * g i j := by simp [coe_torus]
theorem mul_torus_apply (t) (g : G k n) (i j) : (g * torus t : G k n) i j = g i j * (t j).1 := by simp [coe_torus]
theorem det_torus (t : Fin n → (Adele k)ˣ) : (torus t).1.det = ∏ i, (t i).1 := by simp [coe_torus]

theorem torus_conj_mem_Uni (t) (h : u ∈ Uni k n) : torus t * u * (torus t)⁻¹ ∈ Uni k n := fun i j l => by
  rw [← map_inv, mul_torus_apply, torus_mul_apply, h i j l]
  by_cases e : i = j <;> simp [e]

theorem Grp.torus_entry_mem {R : Subring (Adele k)} {t : Fin n → (Adele k)ˣ} (h : ∀ i, (t i).1 ∈ R) (i j) : torus t i j ∈ R := by
  rw [torus_apply]; split_ifs; exacts [h i, zero_mem _]

theorem Grp.val_inv (t : (Adele k)ˣ) (v : Place k) : Valued.v (t⁻¹.1.2 v) = (Valued.v (t.1.2 v))⁻¹ := by
  rw [← compAt_apply, map_units_inv, map_inv₀, compAt_apply]

theorem Grp.fst_inv (t : (Adele k)ˣ) : t⁻¹.1.1 = (t.1.1)⁻¹ := map_units_inv (RingHom.fst ℂ _) t

theorem Grp.fst_ne_zero (t : (Adele k)ˣ) : t.1.1 ≠ 0 := (t.isUnit.map (RingHom.fst ℂ _)).ne_zero

theorem Grp.val_pos (t : (Adele k)ˣ) (v : Place k) : 0 < Valued.v (t.1.2 v) :=
  (Valuation.pos_iff _).2 (t.isUnit.map (compAt v)).ne_zero

theorem torus_mem_maximalCompact_iff {t} : torus t ∈ Kmax k n ↔ ∀ i, ‖(t i).1.1‖ = 1 ∧ ∀ v, Valued.v ((t i).1.2 v) = 1 := by
  rw [forall_and]
  refine and_congr ?_ (forall_hasOrder_iff.trans ⟨fun h i v => ?_, fun h => ?_⟩)
  · rw [show (infPart (torus t)).1 = Matrix.diagonal fun i => (t i).1.1 from Matrix.diagonal_map rfl,
      Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one, Matrix.diagonal_eq_diagonal_iff]
    refine forall_congr' fun i => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.mul_conj']
    norm_cast
    exact pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero
  · have h1 := h.1 i i v
    have h2 := h.2 i i v
    rw [torus_apply, ite_eq_left rfl] at h1
    rw [← map_inv, torus_apply, ite_eq_left rfl, Pi.inv_apply, val_inv, inv_le_one₀ (val_pos _ _)] at h2
    exact h1.antisymm h2
  · rw [← map_inv]
    exact ⟨torus_entry_mem (R := intAdeles k) fun i v => (h i v).le,
      torus_entry_mem (R := intAdeles k) fun i v => by rw [Pi.inv_apply, val_inv, h, inv_one]⟩

theorem torus_mem_real [IsImaginaryQuadratic k] {t} : torus t ∈ real k n ↔ ∀ i, (t i).1 ∈ realAdeles k :=
  mem_real_iff.trans ⟨fun h i => by simpa [torus_apply] using h i i, torus_entry_mem⟩

theorem torus_realUnit_mem_real [IsImaginaryQuadratic k] (x : Fin n → ℝ) (d : Fin n → {d : ℚ // 0 < d}) :
    (torus fun i => realUnit k (x i) (d i)) ∈ real k n := torus_mem_real.2 fun _ => realUnit_mem_realAdeles _ _

theorem commute_torus_const (z : (Adele k)ˣ) (g : G k n) : Commute (torus fun _ => z) g :=
  Units.ext (Matrix.ext fun i j => by rw [torus_mul_apply, mul_torus_apply, mul_comm])

theorem mem_scalars_iff : g ∈ scalars k n ↔ ∃ x, g = torus fun _ => realUnit k x 1 := by
  have e (x : ℝ) : (realUnit k x 1).1 = ((Real.exp x : ℂ), 1) :=
    Prod.ext rfl (by change algebraMap k _ ((1 : ℚ) : k) = 1; simp)
  simp only [Units.ext_iff, coe_torus, e]
  exact ⟨fun ⟨z, hz, h⟩ => ⟨Real.log z, by rw [h, Real.exp_log hz]⟩, fun ⟨x, h⟩ => ⟨_, Real.exp_pos x, h⟩⟩

end AutomorphicGLn.Family

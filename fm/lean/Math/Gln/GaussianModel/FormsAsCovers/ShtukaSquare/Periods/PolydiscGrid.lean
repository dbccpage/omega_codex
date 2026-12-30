import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Periods.ApproximatingUnits
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Periods.Defs

noncomputable section
namespace FormsAsCovers.Blur.Periods
open Grand Set Filter Topology NumberField Hodge Matrix
open Homog (IsStable integralSublattice)
open GaussianFoundations.Ideles (Place)

variable {n : ℕ} [HasField n] {c : Chain n} {v : Place (Fld n)} {B L : Set (Vectors v)} {a : (Fld n)ˣ} {ρ : ℝ}
  {m : Matrix (Fin (frank n)) (Fin (frank n)) (v.adicCompletion (Fld n))} {o : Fin (frank n)} {e : Fin (frank n) → ℕ} {K N : ℕ}

local notation "α" => FinitePlace.embedding v (Units.val a)

theorem mem_up {y} : y ∈ up a N B ↔ α ^ N • y ∈ B := by rw [up, mem_ofPred_eq]

def cut (m : Matrix (Fin (frank n)) (Fin (frank n)) (v.adicCompletion (Fld n))) : Set (Vectors v) := {y | ∀ i, ‖m i ⬝ᵥ y‖ ≤ 1}

theorem cut_one : cut 1 = {y : Vectors v | ‖y‖ ≤ 1} := Set.ext fun y =>
  (pi_norm_le_iff_of_nonneg (x := (1 : Matrix _ _ _) *ᵥ y) zero_le_one).symm.trans (by rw [one_mulVec]; rfl)

theorem cut_eq : cut m = (m *ᵥ ·) ⁻¹' cut 1 := by rw [cut_one]; exact Set.ext fun y => (pi_norm_le_iff_of_nonneg (x := m *ᵥ y) zero_le_one).symm

theorem image_inv (g : GL (Fin (frank n)) (v.adicCompletion (Fld n))) (B : Set (Vectors v)) : (g⁻¹.1 *ᵥ ·) '' B = (g.1 *ᵥ ·) ⁻¹' B :=
  congrFun (image_eq_preimage_of_inverse (fun _ => by simp) fun _ => by simp) B

theorem isStable_cut (z : m.det ≠ 0) : IsStable (cut m) where
  toIsLattice := by have := isLattice_of (GeneralLinearGroup.mkOfDetNeZero m z)⁻¹; rwa [latticeOf, image_inv, ← cut_one, ← cut_eq] at this
  smul_mem t h i := by grw [dotProduct_smul, norm_smul, t, h i, one_mul]

variable (c a m) in
def IsLeast (i : Fin (frank n)) : Prop := lam v c (integralSublattice (up a (frank n + 2) (cut m)) (m i)) ≤ lam v c (cut m) + frank n * c.fieldAnomaly a

theorem exists_isLeast (small : ‖α‖ < 1) (h : Over c v a) (z : m.det ≠ 0) : ∃ i, IsLeast c a m i := by
  have l := isStable_up (a := a) (isStable_cut z) (frank n + 2)
  by_contra! far
  have key (s : Finset (Fin (frank n))) : ∃ B, IsStable B ∧ (∀ y ∈ B, ∀ i ∈ s, ‖m i ⬝ᵥ y‖ ≤ 1) ∧ lam v c (cut m) + frank n * c.fieldAnomaly a < lam v c B + s.card * c.fieldAnomaly a := by
    induction s using Finset.induction with
    | empty => exact ⟨_, l, by simp, by rw [lam_up h.1 (isStable_cut z)]; simp [h.pos]⟩
    | insert i s o ih =>
      obtain ⟨B, b, cut, lt⟩ := ih
      have l' := l.isStable_integralSublattice (m i)
      refine ⟨_, ⟨l'.1.inter b.1, fun t m => ⟨l'.smul_mem t m.1, b.smul_mem t m.2⟩⟩, fun y m => Finset.forall_mem_insert .. |>.2 ⟨m.1.2, cut y m.2⟩, ?_⟩
      rw [Finset.card_insert_of_notMem o]; push_cast
      obtain le | le := min_le_iff.1 (h.min_lam_le l'.1 b.1 small (l'.smul_subset small.le) (b.smul_subset small.le)) <;>
        linarith [not_le.1 (far i), mul_nonneg s.card.cast_nonneg h.pos.le]
  obtain ⟨B, b, cut, lt⟩ := key .univ
  exact (h.lam_mono b.1 (isStable_cut z).1 fun y m i => cut y m i (by simp)).not_gt (by simpa using lt)

theorem Approx.lam_le {ξ φ} (A : Approx ρ L a ξ φ) (h : Over c v a) (b : IsStable B) (s : B ⊆ L) (i : ∀ y ∈ B, ‖ξ ⬝ᵥ y‖ ≤ 1) :
    lam v c B ≤ c.val φ + (c.fieldAnomaly a + gaussianMass (whole c) ρ) := by simpa only [show integralSublattice B ξ = B from inter_eq_left.2 i] using (A h b s).1

theorem Approx.le_lam {i φ} (A : Approx ρ L a (m i) φ) (h : Over c v a) (p : 0 < ρ) (z : m.det ≠ 0) (s : up a (frank n + 2) (cut m) ⊆ L) (l : IsLeast c a m i) :
    c.val φ ≤ lam v c (cut m) + (frank n + 1) * (c.fieldAnomaly a + gaussianMass (whole c) ρ) := by
  unfold IsLeast at l
  linarith [(A h (isStable_up (isStable_cut z) _) s).2 (by rw [lam_up h.1 (isStable_cut z)]; push_cast; linarith [h.pos]),
    mul_nonneg (frank n).cast_nonneg (gaussianMass_nonneg (whole c) p)]

theorem abs_hull_le {y : _ → Exponent n} (small : ‖α‖ < 1) (A : ∀ i, Approx ρ L a (m i) (y i)) (h : Over c v a) (p : 0 < ρ) (z : m.det ≠ 0)
    (s : up a (frank n + 2) (cut m) ⊆ L) : |hull y (-c.val) + lam v c (cut m)| ≤ (frank n + 1) * (c.fieldAnomaly a + gaussianMass (whole c) ρ) := by
  obtain ⟨i, l⟩ := exists_isLeast small h z
  have : Nonempty (Fin (frank n)) := ⟨i⟩
  obtain ⟨j, e⟩ := exists_hull y (-c.val)
  have le := le_hull y i (-c.val)
  rw [AddMonoidHom.neg_apply] at e le
  have := (A j).lam_le h (isStable_cut z) (subset_trans (by simpa [up] using up_subset small (isStable_cut z) subset_rfl (frank n + 2).zero_le) s) fun y m => m j
  exact abs_le.2 ⟨by linarith [(A i).le_lam h p z s l], by linarith [mul_nonneg (frank n).cast_nonneg (add_nonneg h.pos.le (gaussianMass_nonneg (whole c) p))]⟩

variable (v o) in
def form (i : Fin (frank n)) (j : ℕ) : Vectors v := Pi.single i 1 - (j : v.adicCompletion (Fld n)) • Pi.single o 1

@[simp] theorem form_dot (i j) (y : Vectors v) : form v o i j ⬝ᵥ y = y i - j * y o := by simp [form]

variable (v a o e N) in
def disc : Matrix (Fin (frank n)) (Fin (frank n)) (v.adicCompletion (Fld n)) := .of fun i => (α ^ if i = o then 0 else N)⁻¹ • form v o i (e i)

theorem disc_apply (i) : disc v a o e N i = (α ^ if i = o then 0 else N)⁻¹ • form v o i (e i) := rfl

variable (v a) in
theorem embedding_ne : α ≠ 0 := (map_ne_zero _).2 a.ne_zero

theorem mem_disc {y} : y ∈ cut (disc v a o e N) ↔ ∀ i, ‖y i - e i * y o‖ ≤ ‖α‖ ^ if i = o then 0 else N := forall_congr' fun i => by
  rw [disc_apply, smul_dotProduct, form_dot, norm_smul, norm_inv, norm_pow, inv_mul_le_one₀ (pow_pos (norm_pos_iff.2 (embedding_ne v a)) _)]

theorem det_disc (z : e o = 0) : (disc v a o e N).det = (α ^ ((frank n - 1) * N))⁻¹ := by
  refine (det_mul_column _ (.of fun i => form v o i (e i))).trans ?_
  rw [det_eq_of_forall_row_eq_smul_add_const (B := 1) (fun i => -(e i : v.adicCompletion (Fld n))) o (by simp [z])
    fun i j => by simp [form, one_apply, Pi.single_apply, eq_comm, sub_eq_add_neg, neg_ite], Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  simp [Finset.sum_ite, Finset.filter_ne']

theorem det_disc_ne (z : e o = 0) : (disc v a o e N).det ≠ 0 := by rw [det_disc z]; exact inv_ne_zero (pow_ne_zero _ (embedding_ne v a))

theorem norm_sub_le_of {x y : v.adicCompletion (Fld n)} {r} (h : ‖x‖ ≤ r) (k : ‖y‖ ≤ r) (j : ℤ) : ‖x - j * y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le h (by grw [norm_neg, norm_mul, IsUltrametricDist.norm_intCast_le_one, one_mul, k]))

theorem disc_subset (small : ‖α‖ < 1) (z : e o = 0) : cut (disc v a o e N) ⊆ cut 1 := fun y m => by
  have l (i) := (mem_disc.1 m i).trans (pow_le_one₀ (norm_nonneg _) small.le)
  rw [cut_one]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simpa [z] using norm_sub_le_of (l i) (l o) (-e i)

theorem norm_form_le {y : Vectors v} (m : y ∈ cut 1) (i) (j : ℕ) : ‖y i - j * y o‖ ≤ 1 := by
  rw [cut_one] at m; simpa using norm_sub_le_of ((norm_le_pi_norm y i).trans m) ((norm_le_pi_norm y o).trans m) j

theorem subset_disc (small : ‖α‖ < 1) : cut 1 ⊆ up a N (cut (disc v a o e N)) := fun y m => by
  rw [mem_up, mem_disc]; intro i
  simp only [Pi.smul_apply, smul_eq_mul]
  grw [mul_left_comm, ← mul_sub, norm_mul, norm_form_le m, mul_one, norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg _) small.le (by split <;> omega)

theorem lam_disc (small : ‖α‖ < 1) (h : Over c v a) (z : e o = 0) (N : ℕ) :
    lam v c (cut (disc v a o e N)) ≤ lam v c (cut 1) ∧ lam v c (cut 1) ≤ lam v c (cut (disc v a o e N)) + N * c.fieldAnomaly a :=
  have l := isStable_cut (det_disc_ne (v := v) (a := a) (N := N) z)
  have k := (isStable_cut (v := v) (m := 1) (by simp)).1
  ⟨h.lam_mono l.1 k (disc_subset small z), (h.lam_mono k (isStable_up l N).1 (subset_disc small)).trans_eq (lam_up h.1 l N)⟩

variable (o K) in
def points : Finset (Fin (frank n) → ℕ) := Fintype.piFinset fun i => .range (if i = o then 1 else K + 1)

theorem of_mem_points (m : e ∈ points o K) : e o = 0 ∧ ∀ i, e i < K + 1 := by
  simp only [points, Fintype.mem_piFinset, Finset.mem_range] at m; exact ⟨by simpa using m o, fun i => (m i).trans_le (by split <;> omega)⟩

theorem zero_mem_points : 0 ∈ points o K := by simp only [points, Fintype.mem_piFinset, Finset.mem_range]; intro i; split <;> simp

theorem card_points : (points o K).card = (K + 1) ^ (frank n - 1) := by simp [points, Finset.prod_ite, Finset.filter_ne']

variable (v a o K N) in
structure Leg (ε : Chain n → ℝ) (z : Exponent n) : Prop where
  frame : ∀ e ∈ points o K, ∃ y : _ → Exponent n, y o = z ∧ ∀ c, Over c v a → |hull y (-c.val) + lam v c (cut (disc v a o e N))| ≤ ε c
  zoom : ∀ e ∈ points o K, ∃ y : _ → Exponent n, y o = z ∧ ∀ c, Over c v a → |hull y (-c.val) + lam v c (cut 1)| ≤ ε c ∧
    ∀ i ≠ o, lam v c (cut (disc v a o e N)) + N * c.fieldAnomaly a ≤ c.val (y i) + ε c
  peak : ∀ e ∈ points o K, ∃ ℓ, ∀ c, Over c v a → (frank n * (K + 1) : ℕ) * lam v c (cut 1) ≤ c.val ℓ + ε c ∧
    (∀ e' ∈ points o K, e' ≠ e → (frank n * (K + 1) : ℕ) * lam v c (cut (disc v a o e' N)) + N * c.fieldAnomaly a ≤ c.val ℓ + ε c) ∧
    (c.val ℓ ≤ (frank n * (K + 1) : ℕ) * c.val z + ε c ∨ (frank n * (K + 1) : ℕ) * (lam v c (cut (disc v a o e N)) - c.val z) + N * c.fieldAnomaly a ≤ ε c)
  le : ∀ e ∈ points o K, ∀ c, Over c v a → (frank n * (K + 1) : ℕ) * (lam v c (cut (disc v a o e N)) - c.val z) ≤ ε c
  chart : ∀ e ∈ points o K, ∀ c, Over c v a → IsLeast c a (disc v a o e N) o → c.val z ≤ lam v c (cut (disc v a o e N)) + ε c

theorem near_first {i j φ z} {C : ℕ} (A : Approx ρ L a (form v o i j) φ) (Z : Approx ρ L a (form v o o 0) z) (small : ‖α‖ < 1) (h : Over c v a) (zero : e o = 0) (ne : i ≠ o)
    (far : ‖α‖ ^ C ≤ ‖(j - e i : v.adicCompletion (Fld n))‖) (s : up a N (cut (disc v a o e N)) ⊆ L) :
    c.val φ ≤ c.val z + C * c.fieldAnomaly a + 2 * (c.fieldAnomaly a + gaussianMass (whole c) ρ) ∨
      lam v c (cut (disc v a o e N)) + N * c.fieldAnomaly a ≤ c.val z + (C + 2) * c.fieldAnomaly a + gaussianMass (whole c) ρ := by
  have l := isStable_cut (det_disc_ne (v := v) (a := a) (N := N) zero)
  have b := isStable_up (a := a) l N
  have := h.lam_mono (b.isStable_integralSublattice (form v o i j)).1 (isStable_up (a := a) (b.isStable_integralSublattice (form v o o 0)) C).1 fun y ⟨m, k⟩ => by
    refine ⟨b.smul_mem ((norm_pow _ C).trans_le (pow_le_one₀ (norm_nonneg _) small.le)) m, ?_⟩
    rw [mem_up, mem_disc] at m
    replace m := m i
    simp only [Pi.smul_apply, smul_eq_mul, ne, ite_false, mem_ofPred_eq, form_dot] at m k ⊢
    rw [mul_left_comm, ← mul_sub, norm_mul, norm_pow, mul_le_iff_le_one_right (pow_pos (norm_pos_iff.2 (embedding_ne v a)) _)] at m
    grw [Nat.cast_zero, zero_mul, sub_zero, norm_mul, norm_pow, far, ← norm_mul, ← norm_sub_le_of m k 1]
    exact (congrArg _ (by push_cast; ring)).le
  rw [lam_up h.1 (b.isStable_integralSublattice _)] at this
  have z := (Z h b s).1
  exact (lt_or_ge _ _).imp (fun l => by linarith [(A h b s).2 l]) fun (k : lam v c (up a N (cut (disc v a o e N))) ≤
    lam v c (integralSublattice (up a N (cut (disc v a o e N))) (form v o i j)) + c.fieldAnomaly a) => by linarith [lam_up (a := a) h.1 l N]

theorem exists_leg [NeZero n] (good : (latticeDenominator n : 𝓞 (Fld n)) ∉ v.asIdeal) (small : ‖α‖ < 1) (K : ℕ) :
    ∀ᶠ C : ℕ in atTop, ∀ o N, ∀ ρ > 0, ∃ z, Leg v a o K N (fun c => C * (c.fieldAnomaly a + gaussianMass (whole c) ρ)) z := by
  classical
  obtain ⟨C₀, far⟩ : ∃ C : ℕ, ∀ i j : Fin (K + 1), i ≠ j → ‖α‖ ^ C ≤ ‖((i : ℕ) - (j : ℕ) : v.adicCompletion (Fld n))‖ :=
    (eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun o =>
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) small).eventually_le_const (by simpa [sub_eq_zero, Fin.ext_iff] using o)).exists
  filter_upwards [eventually_ge_atTop (frank n + 1), eventually_ge_atTop (frank n * (K + 1) * (C₀ + 2))] with C one two o N ρ pρ
  have std := isStable_cut (v := v) (m := 1) (by simp)
  choose! ψ A using fun ξ => exists_approx (ξ := ξ) good small (isStable_up (a := a) std (N + (frank n + 2))) pρ
  have row {e : _ → ℕ} (z : e o = 0) (N i) := A (disc v a o e N i) fun q => det_disc_ne z (det_eq_zero_of_row_eq_zero i (congrFun q))
  have first {e : _ → ℕ} (z : e o = 0) (N) : disc v a o e N o = form v o o 0 := by simp [disc_apply, z]
  have Z := first (e := 0) rfl 0 ▸ row (e := 0) rfl 0 o
  have A {i} (ne : i ≠ o) (j) := A (form v o i j) (Function.ne_iff.2 ⟨i, by simp [form, ne]⟩)
  have sub {e : _ → ℕ} (z : e o = 0) (N' j) (l : j ≤ N + (frank n + 2)) := up_subset small std (disc_subset (N := N') small z) l
  have pu {c} (h : Over c v a) : 0 ≤ c.fieldAnomaly a + gaussianMass (whole c) ρ := add_nonneg h.pos.le (gaussianMass_nonneg _ pρ)
  have grow {c} (h : Over c v a) {j} (l : j ≤ C) := mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (pu h)
  have low {c} (h : Over c v a) {i j φ} (A : Approx ρ (up a (N + (frank n + 2)) (cut 1)) a (form v o i j) φ) :=
    A.lam_le h std (by simpa [up] using up_subset small std subset_rfl (Nat.zero_le (N + (frank n + 2)))) fun y m => by simpa using norm_form_le m i j
  have vanish {c} (h : Over c v a) {e : _ → ℕ} (z : e o = 0) {i} (ne : i ≠ o) :
      lam v c (cut (disc v a o e N)) + N * c.fieldAnomaly a ≤ c.val (ψ (form v o i (e i))) + (c.fieldAnomaly a + gaussianMass (whole c) ρ) := by
    have l := isStable_cut (det_disc_ne (v := v) (a := a) (N := N) z)
    refine (lam_up h.1 l N).symm.trans_le ((A ne _).lam_le h (isStable_up l N) (sub z N N (by omega)) fun y m => ?_)
    simpa only [disc_apply, ne, ite_false, dotProduct_smul, smul_dotProduct, smul_inv_smul₀ (pow_ne_zero N (embedding_ne v a))] using m i
  have frame {c} (h : Over c v a) {e : _ → ℕ} (z : e o = 0) (N) := (abs_hull_le small (row z N) h pρ (det_disc_ne z) (sub z N _ (by omega))).trans (mod_cast grow h one :
    (frank n + 1) * (c.fieldAnomaly a + gaussianMass (whole c) ρ) ≤ C * (c.fieldAnomaly a + gaussianMass (whole c) ρ))
  have three : frank n * (K + 1) ≤ C := (Nat.le_mul_of_pos_right _ (by omega)).trans two
  refine ⟨ψ (form v o o 0), ?_, ?_, ?_, ?_, ?_⟩ <;> intro e m <;> obtain ⟨z, lt⟩ := of_mem_points m
  · exact ⟨_, congrArg ψ (first z N), fun c h => frame h z N⟩
  · refine ⟨fun i => ψ (disc v a o e 0 i), congrArg ψ (first z 0), fun c h => ⟨?_, fun i ne => ?_⟩⟩
    · have := lam_disc small h z 0
      exact le_antisymm this.1 (by simpa using this.2) ▸ frame h z 0
    · have := grow h (j := 1) (by omega)
      simp only [disc_apply, ite_self, pow_zero, inv_one, one_smul, Nat.cast_one] at this ⊢; linarith [vanish h z ne]
  · let f (p : Fin (frank n) × Fin (K + 1)) := if p.1 = o ∨ p.2 = e p.1 then ψ (form v o o 0) else ψ (form v o p.1 p.2)
    refine ⟨∑ p, f p, fun c h => ?_⟩
    have lo (p) : lam v c (cut 1) ≤ c.val (f p) + (c.fieldAnomaly a + gaussianMass (whole c) ρ) := by
      simp only [f]; split; exacts [low h Z, low h (A (by tauto) _)]
    have sum {x y : Fin (frank n) × Fin (K + 1) → ℝ} (l : ∀ p, x p ≤ y p) := Finset.sum_le_sum (s := .univ) fun p _ => l p
    have const (x : ℝ) : ∑ _p : Fin (frank n) × Fin (K + 1), x = (frank n * (K + 1) : ℕ) * x := by simp
    rw [map_sum]
    refine ⟨?_, fun e' m' ne => ?_, or_iff_not_imp_right.2 fun big => ?_⟩
    · have := sum lo
      rw [Finset.sum_add_distrib, const, const] at this; linarith [grow h three]
    · obtain ⟨z', lt'⟩ := of_mem_points m'
      obtain ⟨i, ne⟩ := Function.ne_iff.1 ne
      have io : i ≠ o := by rintro rfl; omega
      have := sum (x := fun p => lam v c (cut (disc v a o e' N)) + if p = (i, ⟨_, lt' i⟩) then N * c.fieldAnomaly a else 0)
        (y := fun p => c.val (f p) + (c.fieldAnomaly a + gaussianMass (whole c) ρ)) fun p => by
          split
          · subst p; simpa only [f, io, ne, or_self, ite_false] using vanish h z' io
          · linarith [lo p, lam_disc small h z' N]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, const, const, Fintype.sum_ite_eq'] at this; linarith [grow h three]
    · have big : c.val (ψ (form v o o 0)) + (C₀ + 2) * (c.fieldAnomaly a + gaussianMass (whole c) ρ) < lam v c (cut (disc v a o e N)) + N * c.fieldAnomaly a := not_le.1 fun l => big <| by
        have p : (1 : ℝ) ≤ (frank n * (K + 1) : ℕ) := mod_cast Nat.mul_pos o.pos K.succ_pos
        have := grow h two
        rw [Nat.cast_mul, Nat.cast_add C₀, Nat.cast_ofNat] at this
        linarith [mul_le_mul_of_nonneg_left l (zero_le_one.trans p), mul_le_mul_of_nonneg_right p (mul_nonneg N.cast_nonneg h.pos.le)]
      have heat := gaussianMass_nonneg (whole c) pρ
      have := sum (x := fun p => c.val (f p)) (y := fun _ => c.val (ψ (form v o o 0)) + (C₀ + 2) * (c.fieldAnomaly a + Hodge.gaussianMass (whole c) ρ)) fun p => by
        simp only [f]; split
        · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (pu h))
        obtain ⟨io, ne⟩ := not_or.1 ‹_›
        obtain l | l := near_first (A io p.2) Z small h z io (far p.2 ⟨_, lt p.1⟩ (Fin.ne_of_val_ne ne)) (sub z N N (by omega)) <;> linarith [mul_nonneg C₀.cast_nonneg heat]
      have two := grow h two
      rw [const] at this; push_cast at this two ⊢; linarith
  · exact fun c h => le_trans (mul_le_mul_of_nonneg_left (by linarith [low h Z, lam_disc small h z N]) (Nat.cast_nonneg _)) (grow h three)
  · intro c h l
    have := (row z N o).le_lam h pρ (det_disc_ne z) (sub z N _ (by omega)) l
    have one := grow h one
    rw [first z] at this; push_cast at one; linarith

end FormsAsCovers.Blur.Periods

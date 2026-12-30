import Gln.GaussianModel.RankTwo.Lattices.IntegralMatrices
import Gln.GaussianModel.RankTwo.Lattices.DegreeOnePrimes

noncomputable section
namespace RankTwoForms.Lattices
open Matrix Filter Topology NumberField
open scoped MatrixGroups
variable {g h : G}

theorem size_dil (r : Leg) : size (dil r) = ‖r.root‖ + ‖r⁻¹.root‖ := by simp [size_eq, coe_dil]
theorem size_dil_le (r : Leg) : size (dil r) ≤ 2 * r.skew * max (fldRoot r) (fldRoot r)⁻¹ := by
  have o : 1 ≤ max (fldRoot r) (fldRoot r)⁻¹ := by simpa [one_le_inv₀ (Real.exp_pos _)] using le_total ..
  have := r.skew_pos
  grw [size_dil, Leg.norm_root_le, Leg.norm_root_le, Leg.skew_inv, Leg.coe_inv, fldRoot_inv, max_le o le_sup_left, max_le o le_sup_right]; linarith
theorem size_dil_real {r : ℝ} (p : 0 < r) : size (dil (.real r)) ≤ 2 * max (√r) (√r)⁻¹ := by
  have k {r : ℝ} (o : 1 ≤ r) : max (fldRoot r) (fldRoot r)⁻¹ ≤ √r :=
    max_le (fldRoot_le_sqrt o) ((inv_le_one_of_one_le₀ (one_le_fldRoot o)).trans (by simpa))
  grw [size_dil_le, Leg.skew_real, Leg.coe_real p, mul_one]; gcongr 1
  obtain o | o := le_total 1 r
  exacts [le_max_of_le_left (k o), le_max_of_le_right (by simpa [fldRoot_inv, and_comm] using k ((one_le_inv₀ p).2 o))]
theorem size_dil_prime (p : RayPrime) : size (dil p.leg) ≤ 2 * Leg.maxSkew * fldRoot p.1 := by
  have o := one_le_fldRoot (r := p.1) (mod_cast p.2.pos)
  grw [size_dil_le, p.skew_le, p.coe_leg, max_eq_left ((inv_le_one_of_one_le₀ o).trans o)]
theorem dil_le_exp : ∃ C > 0, ∀ r : Leg, size (dil r) ≤ 2 * Real.exp (C * ‖r‖) ∧ move (dil r) ≤ 2 * (Real.exp (C * ‖r‖) - 1) := by
  refine Leg.norm_archLog_le.imp fun C ⟨p, k⟩ => ⟨p, fun r => ?_⟩
  have h (s : Leg) : ‖s.root‖ ≤ Real.exp (C * ‖s‖) ∧ ‖s.root - 1‖ ≤ Real.exp (C * ‖s‖) - 1 := by
    suffices ‖s.root - 1‖ ≤ _ from ⟨by linarith [norm_sub_norm_le s.root 1, norm_one (α := Adele)], this⟩
    refine max_le (ArchOf.norm_le_iff.2 fun v => ?_) (by simp; positivity)
    grw [Leg.norm_eq, ← k, ← ArchOf.norm_apply_le _ v, ← half_le_self (norm_nonneg (archLog s.log v))]
    simpa [Leg.root, inv_mul_eq_div] using Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (archLog s.log v / 2) 1
  have a := h r; have b := h r⁻¹
  rw [norm_inv'] at b
  simp [size_eq, move_eq, coe_dil]; constructor <;> linarith
theorem exists_dil (r : Leg) : ∃ t u : Adele, t * u = 1 ∧ r.val = t ^ 2 ∧ r⁻¹.val = u ^ 2 ∧ (dil r).1 = !![t, 0; 0, u] :=
  ⟨_, _, r.root_mul_inv, r.root_sq.symm, r⁻¹.root_sq.symm, rfl⟩
theorem conj_dil (r : Leg) (g : G) : ((dil r)⁻¹ * g * dil r).1 = !![g 0 0, g 0 1 * r⁻¹.val; r.val * g 1 0, g 1 1] := by
  obtain ⟨t, u, k, a, b, e⟩ := exists_dil r
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp only [mul_entry, inv_entries, e, a, b] <;> simp <;> grind

def atPlace (v : InfinitePlace Fld) : G →* SL(2, ℂ) := SpecialLinearGroup.map ((ArchOf.eval v).toRingHom.comp (RingHom.fst Arch ModN))
def atLevel : G →* SL(2, ModN) := SpecialLinearGroup.map (RingHom.snd Arch ModN)
@[simp] theorem atPlace_apply (v g i j) : atPlace v g i j = (g i j).1 v := rfl
@[simp] theorem atLevel_apply (g i j) : atLevel g i j = (g i j).2 := rfl
def atArch : G →* SL(2, Arch) := SpecialLinearGroup.map (RingHom.fst Arch ModN)
@[simp] theorem atArch_apply (g i j) : atArch g i j = (g i j).1 := rfl
def ofParts (a : SL(2, Arch)) (k : SL(2, ModN)) : G := ⟨.of fun i j => (a i j, k i j), (det_fin_two _).trans (Prod.ext (det_eq a) (det_eq k))⟩
@[simp] theorem ofParts_apply (a k i j) : ofParts a k i j = (a i j, k i j) := rfl
@[simp] theorem atArch_ofParts (a k) : atArch (ofParts a k) = a := rfl
@[simp] theorem atLevel_ofParts (a k) : atLevel (ofParts a k) = k := rfl
theorem ext_parts (a : ∀ v, atPlace v g = atPlace v h) (k : atLevel g = atLevel h) : g = h :=
  Matrix.SpecialLinearGroup.ext _ _ fun i j => Prod.ext (ArchOf.ext fun v => congr($(a v) i j)) congr($k i j)

def IdentityComponent : Subgroup G := atLevel.ker
theorem mem_identityComponent_iff_atLevel_eq_one : g ∈ IdentityComponent ↔ atLevel g = 1 := .rfl
instance : IdentityComponent.Normal := atLevel.normal_ker
theorem mem_identityComponent_of_move_lt_one (l : move g < 1) : g ∈ IdentityComponent := Matrix.SpecialLinearGroup.ext _ _ fun i j => by
  simpa [sub_eq_zero, one_apply, apply_ite Prod.snd] using Adele.snd_eq_zero ((abs_le_nrm _ i j).trans_lt l)
@[simp] theorem dil_mem_identityComponent (r) : dil r ∈ IdentityComponent := by rw [mem_identityComponent_iff_atLevel_eq_one]; entries [coe_dil]
theorem isClopen_identityComponent : IsClopen (IdentityComponent : Set G) :=
  have o := IdentityComponent.isOpen_of_mem_nhds (g := 1) (((continuous_move.tendsto' 1 0 move_one).eventually_lt_const one_pos).mono fun _ => mem_identityComponent_of_move_lt_one)
  ⟨IdentityComponent.isClosed_of_isOpen o, o⟩
theorem mem_identityComponent_iff : g ∈ IdentityComponent ↔ ∃ a b c d, lower (Adele.inf a) * upper (Adele.inf b) * lower (Adele.inf c) * upper (Adele.inf d) = g := by
  have k a b c d : atLevel (lower (Adele.inf a) * upper (Adele.inf b) * lower (Adele.inf c) * upper (Adele.inf d)) = 1 := by entries []
  refine ⟨fun m => ?_, fun ⟨a, b, c, d, e⟩ => e ▸ k ..⟩
  obtain ⟨a, b, c, d, rfl⟩ := elementary g
  exact ⟨a.1, b.1, c.1, d.1, ext_parts (fun v => by entries []) ((k ..).trans m.symm)⟩
theorem isPathConnected_identityComponent : IsPathConnected (IdentityComponent : Set G) := by
  convert isPathConnected_range (f := fun z : Arch × Arch × Arch × Arch =>
    lower (Adele.inf z.1) * upper (Adele.inf z.2.1) * lower (Adele.inf z.2.2.1) * upper (Adele.inf z.2.2.2)) (by fun_prop)
  ext; simp only [SetLike.mem_coe, mem_identityComponent_iff, Set.mem_range, Prod.exists]
theorem mem_of_inf {S : Submonoid G} (u : ∀ x, upper (Adele.inf x) ∈ S) (l : ∀ x, lower (Adele.inf x) ∈ S) (m : g ∈ IdentityComponent) : g ∈ S := by
  obtain ⟨a, b, c, d, rfl⟩ := mem_identityComponent_iff.1 m
  exact mul_mem (mul_mem (mul_mem (l a) (u b)) (l c)) (u d)
theorem exists_elementary (g : G) : ∃ a b c d, lower a * upper b * lower c * upper d = g := elementary g
theorem surjective_mod {I : Ideal FldInt} (n : I ≠ ⊥) : Function.Surjective (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)) := fun g => by
  have := I.finiteQuotientOfFreeOfNeBot n
  have := elementary g
  simp only [Ideal.Quotient.mk_surjective.exists] at this
  obtain ⟨a, b, c, d, rfl⟩ := this
  exact ⟨lower a * upper b * lower c * upper d, by entries []⟩
theorem exists_even_level (k) : ∃ γ ∈ IntMat.even, atLevel (ofInt γ) = k := by
  have := elementary k
  simp only [toModN_surjective.exists] at this
  obtain ⟨a, b, c, d, rfl⟩ := this
  exact ⟨.slide a * .upper b * .slide c * .upper d, by simp [IntMat.mul_mem_even], by entries []⟩
theorem exists_mul_mem_identityComponent (g : G) : ∃ γ, g * ofInt γ ∈ IdentityComponent := (exists_even_level (atLevel g)⁻¹).imp fun γ e => by simp [mem_identityComponent_iff_atLevel_eq_one, e.2]
@[simp] theorem sheetMatrix_mem_identityComponent (e) : sheetMatrix e ∈ IdentityComponent :=
  (Matrix.SpecialLinearGroup.ext _ _ (sheetMatrix_snd e) : atLevel (sheetMatrix e) = atLevel 1).trans (map_one _)
@[simp] theorem heckeMatrix_mem_identityComponent (r) : hop r ∈ IdentityComponent := mul_mem (by simp) (by simp)
theorem size_slide_le (x) : size (slide x) ≤ 2 + ‖toAdele auxMu‖ * ‖x‖ := by grw [slide, size_lower, norm_mul_le]
theorem move_slide_le (x) : move (slide x) ≤ ‖toAdele auxMu‖ * ‖x‖ := by grw [slide, move_lower, norm_mul_le]
theorem one_le_norm_mu : 1 ≤ ‖toAdele auxMu‖ := one_le_norm_toAdele auxMu_ne_zero

abbrev Plane := Fin 2 → Adele
variable {y : Plane}

def Unimodular (y : Plane) : Prop := IsCoprime (y 0) (y 1)
def markAt (y : Plane) (v : InfinitePlace Fld) : ℝ := max ‖(y 0).1 v‖ ‖(y 1).1 v‖
def markLen (y : Plane) : ℝ := (∏ v, markAt y v ^ v.mult) ^ (fldDeg : ℝ)⁻¹

theorem unimodular_iff : Unimodular y ↔ (∀ v, 0 < markAt y v) ∧ IsCoprime (y 0).2 (y 1).2 := by
  have k v : 0 < markAt y v ↔ IsCoprime ((y 0).1 v) ((y 1).1 v) := by simp [markAt]
  simp only [k]
  refine ⟨fun h => ⟨fun v => h.map ((ArchOf.eval v).toRingHom.comp (RingHom.fst ..)), h.map (RingHom.snd ..)⟩, fun ⟨h, c, d, e⟩ => ?_⟩
  let n : Arch := (.ofReal fun v => ‖(y 0).1 v‖ ^ 2 + ‖(y 1).1 v‖ ^ 2)⁻¹
  refine ⟨(n * star (y 0).1, c), (n * star (y 1).1, d), Prod.ext (ArchOf.ext fun v => ?_) e⟩
  have : ‖(y 0).1 v‖ ^ 2 + ‖(y 1).1 v‖ ^ 2 ≠ 0 := by rcases (h v).ne_zero_or_ne_zero with _ | _ <;> positivity
  simpa [n, mul_assoc, Complex.conj_mul', mul_add] using inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 this)
theorem Unimodular.markAt_pos (h : Unimodular y) (v) : 0 < markAt y v := (unimodular_iff.1 h).1 v
theorem isOpen_unimodular : IsOpen {y | Unimodular y} := by
  simp only [unimodular_iff, Set.ofPred_and, Set.ofPred_forall, markAt]
  exact (isOpen_iInter_of_finite fun v => isOpen_lt (by fun_prop) (by fun_prop)).inter
    ((isOpen_discrete {z : ModN × ModN | IsCoprime z.1 z.2}).preimage (f := fun y : Plane => ((y 0).2, (y 1).2)) (by fun_prop))
theorem Unimodular.smul (h : Unimodular y) {x : Adele} (u : IsUnit x) : Unimodular (x • y) := (isCoprime_mul_unit_left u ..).2 h
theorem Unimodular.mulVec (h : Unimodular y) (g : G) : Unimodular (g.1 *ᵥ y) := IsCoprime.mulVecSL h g
theorem markAt_nonneg (y v) : 0 ≤ markAt y v := le_max_of_le_left (norm_nonneg _)
theorem le_markAt (y : Plane) (i v) : ‖(y i).1 v‖ ≤ markAt y v := by fin_cases i <;> simp [markAt]
theorem markAt_le (y v) : markAt y v ≤ ‖y‖ := by apply max_le <;> exact (Adele.norm_apply_le ..).trans (norm_le_pi_norm ..)
theorem markAt_smul (x : Adele) (y v) : markAt (x • y) v = ‖x.1 v‖ * markAt y v := by simp [markAt, mul_max_of_nonneg]
theorem markAt_mulVec_le (g : G) (y v) : markAt (g.1 *ᵥ y) v ≤ size g * markAt y v := by
  have := markAt_nonneg y v
  have k i : ‖((g.1 *ᵥ y) i).1 v‖ ≤ (‖g i 0‖ + ‖g i 1‖) * markAt y v := by
    simpa [mulVec, add_mul] using norm_add_le_of_le (norm_mul_le_of_le ((g i 0).norm_apply_le v) (le_markAt y 0 v))
      (norm_mul_le_of_le ((g i 1).norm_apply_le v) (le_markAt y 1 v))
  apply max_le <;> grw [k, size_eq] <;> gcongr ?_ * _ <;> simp <;> positivity
@[fun_prop] theorem continuous_markAt (v) : Continuous (markAt · v) := by unfold markAt; fun_prop
@[fun_prop] theorem continuous_markLen : Continuous markLen := Continuous.rpow_const (by fun_prop) (by simp)
theorem markLen_nonneg (y) : 0 ≤ markLen y := Real.rpow_nonneg (Finset.prod_nonneg fun _ _ => pow_nonneg (markAt_nonneg ..) _) _
theorem markLen_pow (y) : markLen y ^ fldDeg = ∏ v, markAt y v ^ v.mult := 
  Real.rpow_inv_natCast_pow (Finset.prod_nonneg fun _ _ => pow_nonneg (markAt_nonneg ..) _) fldDeg_pos.ne'
theorem Unimodular.markLen_pos (h : Unimodular y) : 0 < markLen y := Real.rpow_pos_of_pos (Finset.prod_pos fun v _ => pow_pos (h.markAt_pos v) _) _
theorem markLen_le (y) : markLen y ≤ ‖y‖ := le_of_pow_le_pow_left₀ fldDeg_pos.ne' (norm_nonneg _) <| by
  rw [markLen_pow, pow_fldDeg]; gcongr; exacts [fun _ _ => pow_nonneg (markAt_nonneg ..) _, markAt_nonneg .., markAt_le ..]
theorem le_markLen {R : ℝ} (h : ∀ v, R ≤ markAt y v) : R ≤ markLen y := (le_total R 0).elim (·.trans (markLen_nonneg _)) fun _ =>
  le_of_pow_le_pow_left₀ fldDeg_pos.ne' (markLen_nonneg _) (by rw [markLen_pow, pow_fldDeg]; gcongr; apply h)
theorem markLen_smul_pow (x : Adele) (y) : markLen (x • y) ^ fldDeg = archNorm x.1 * markLen y ^ fldDeg := by
  simp only [markLen_pow, markAt_smul, mul_pow, Finset.prod_mul_distrib, archNorm_apply]
theorem markLen_root_smul (r : Leg) (y) : markLen (r.root • y) = fldRoot (r * auxNorm r.cls) * markLen y := by
  rw [← pow_left_inj₀ (markLen_nonneg _) (mul_nonneg (Real.exp_nonneg _) (markLen_nonneg _)) fldDeg_pos.ne', markLen_smul_pow, mul_pow, r.archNorm_root]
  congr 1; rw [Real.sqrt_eq_iff_eq_sq (mul_pos r.pos (auxNorm_pos _)).le (by positivity), ← pow_mul', fldRoot_pow (by simp)]
theorem markLen_smul (r : Leg) (y) : markLen (r.val • y) = fldRoot (r * auxNorm r.cls) ^ 2 * markLen y := by
  rw [← r.root_mul_self, mul_smul, markLen_root_smul, markLen_root_smul]; ring
theorem markLen_mulVec_le (g : G) (y) : markLen (g.1 *ᵥ y) ≤ size g * markLen y :=
  le_of_pow_le_pow_left₀ fldDeg_pos.ne' (mul_nonneg (size_pos g).le (markLen_nonneg _)) <| by
    simp only [mul_pow, markLen_pow]; simp only [pow_fldDeg, ← Finset.prod_mul_distrib, ← mul_pow]
    gcongr; exacts [fun _ _ => pow_nonneg (markAt_nonneg ..) _, markAt_nonneg .., markAt_mulVec_le ..]

def mark (g : G) : Plane := fun i => g i 1
def coMark (y : Plane) : Plane := fun i =>
  (.of (fun v => star (![(y 1).1 v, -(y 0).1 v] i) / (‖(y 0).1 v‖ ^ 2 + ‖(y 1).1 v‖ ^ 2 : ℝ))
    (fun v r => by rw [Complex.div_ofReal_im]; fin_cases i <;> simp [ArchOf.im_eq_zero _ r]),
    (Classical.epsilon fun x : Fin 2 → ModN => x 0 * (y 1).2 - (y 0).2 * x 1 = 1) i)
theorem sq_markAt_le (y : Plane) (v) : markAt y v ^ 2 ≤ ‖(y 0).1 v‖ ^ 2 + ‖(y 1).1 v‖ ^ 2 := by
  rcases max_choice ‖(y 0).1 v‖ ‖(y 1).1 v‖ with e | e <;> simp [markAt, e]
theorem sq_pos_of_ne (h : Unimodular y) (v) : 0 < ‖(y 0).1 v‖ ^ 2 + ‖(y 1).1 v‖ ^ 2 := (pow_pos (h.markAt_pos v) 2).trans_le (sq_markAt_le ..)
theorem det_coMark (h : Unimodular y) : coMark y 0 * y 1 - y 0 * coMark y 1 = 1 := by
  refine Prod.ext (ArchOf.ext fun v => ?_) (Classical.epsilon_spec (p := fun x : Fin 2 → ModN => x 0 * (y 1).2 - (y 0).2 * x 1 = 1) ?_)
  · have := Complex.ofReal_ne_zero.2 (sq_pos_of_ne h v).ne'
    simp [coMark, ← Complex.mul_conj'] at this ⊢; grind
  · obtain ⟨a, b, e⟩ := (unimodular_iff.1 h).2
    exact ⟨![b, -a], by simp; linear_combination e⟩
theorem markAt_coMark (y v) : markAt (coMark y) v ≤ (markAt y v)⁻¹ := by
  have : markAt (coMark y) v = markAt y v / (‖(y 0).1 v‖ ^ 2 + ‖(y 1).1 v‖ ^ 2) := by
    simp (disch := positivity) only [markAt, coMark, ArchOf.of_apply, norm_div, Complex.norm_of_nonneg, max_div_div_right]; simp [max_comm]
  obtain z | z := (markAt_nonneg y v).eq_or_lt'
  · simp [this, z]
  · grw [this, ← sq_markAt_le]; simp [sq]
theorem norm_coMark_le {r : ℝ} (p : 0 < r) (h : ∀ v, r ≤ markAt y v) : ‖coMark y‖ ≤ max 1 r⁻¹ :=
  (pi_norm_le_iff_of_nonempty _).2 fun i => (Adele.norm_le_iff le_sup_left).2 fun v => le_max_of_le_right (by grw [le_markAt, markAt_coMark, ← h v])
theorem coMark_root_smul (r : Leg) (y) : coMark (r.root • y) = r⁻¹.root • coMark y := by
  refine funext fun i => Prod.ext (ArchOf.ext fun v => ?_) (by simp [coMark])
  have e : r.root.1 v * r⁻¹.root.1 v = 1 := congr($(r.root_mul_inv).1 v)
  have n := left_ne_zero_of_mul_eq_one e
  have := (map_ne_zero (starRingEnd ℂ)).2 n
  fin_cases i <;> simp [coMark, mul_pow, ← mul_add, ← Complex.mul_conj' (r.root.1 v), eq_inv_of_mul_eq_one_right e] <;> field_simp
theorem coMark_smul (r : Leg) (y) : coMark (r.val • y) = r⁻¹.val • coMark y := by simp only [← Leg.root_mul_self, mul_smul, coMark_root_smul]
theorem continuousOn_coMark : ContinuousOn coMark {y | Unimodular y} := by
  refine continuousOn_pi.2 fun i => .prodMk (ArchOf.isClosedEmbedding_coe.continuousOn_iff.2 <| continuousOn_pi.2 fun v => .div ?_ (by fun_prop) fun y h => mod_cast (sq_pos_of_ne h v).ne') ?_
  · fin_cases i <;> simp <;> fun_prop
  · exact ((continuous_of_discreteTopology (f := fun z : Fin 2 → ModN => (Classical.epsilon fun x : Fin 2 → ModN => x 0 * z 1 - z 0 * x 1 = 1) i)).comp
      (f := fun (y : Plane) j => (y j).2) (by fun_prop)).continuousOn

open Classical in
def horo (y : Plane) (θ : Adele) : G :=
  dite (α := G) (Unimodular y) (fun h => ⟨!![coMark y 0, y 0; coMark y 1, y 1], (det_fin_two_of ..).trans (det_coMark h)⟩) (fun _ => 1) * slide θ
def angle (g : G) : Adele := Leg.mu⁻¹.val * (coMark (mark g) 0 * g 1 0 - coMark (mark g) 1 * g 0 0)
theorem mu_mul_angle (g : G) : auxMu * angle g = coMark (mark g) 0 * g 1 0 - coMark (mark g) 1 * g 0 0 := by
  rw [angle, ← Leg.val_mu, ← mul_assoc, Leg.val_mul_inv, one_mul]

theorem mark_ne_zero (g : G) : Unimodular (mark g) := g.isCoprime_col 1
theorem mark_mul (g h : G) : mark (g * h) = g.1 *ᵥ mark h := rfl
@[simp] theorem mark_mul_slide (g : G) (θ) : mark (g * slide θ) = mark g := funext fun _ => by simp [mark, Matrix.mul_apply]
theorem mark_mul_dil (g : G) (r) : mark (g * dil r) = r⁻¹.root • mark g := funext fun _ => by simp [mark, Matrix.mul_apply, coe_dil, mul_comm]
theorem markLen_mul_dil (g : G) (r) : markLen (mark (g * dil r)) = markLen (mark g) / fldRoot (r * auxNorm r.cls) := by
  rw [mark_mul_dil, markLen_root_smul, Leg.coe_inv, show r⁻¹.cls = -r.cls from rfl, auxNorm_neg, ← mul_inv, fldRoot_inv, inv_mul_eq_div]
theorem norm_mark_le (g : G) : ‖mark g‖ ≤ size g := (pi_norm_le_iff_of_nonempty _).2 fun _ => abs_le_size ..
theorem inv_size_le (g : G) (v) : (size g)⁻¹ ≤ markAt (mark g) v := (inv_le_iff_one_le_mul₀' (size_pos g)).2 <| by
  grw [← size_inv, ← markAt_mulVec_le, ← mark_mul, inv_mul_cancel]; simp [markAt, mark]
theorem horo_add (y θ t) : horo y (θ + t) = horo y θ * slide t := by simp only [horo, slide_add, mul_assoc]
theorem coe_horo (h : Unimodular y) (θ) : (horo y θ).1 = !![coMark y 0 + y 0 * (auxMu * θ), y 0; coMark y 1 + y 1 * (auxMu * θ), y 1] := by
  rw [horo, Matrix.SpecialLinearGroup.coe_mul]; simp [h]
theorem mark_horo (h : Unimodular y) (θ) : mark (horo y θ) = y := by funext i; fin_cases i <;> simp [mark, coe_horo h]
theorem angle_horo (h : Unimodular y) (θ) : angle (horo y θ) = θ := by simp [angle, mark_horo h, coe_horo h]; have := det_coMark h; have := Leg.val_mu ▸ Leg.mu.val_inv_mul; grind
@[simp] theorem horo_mark (g : G) : horo (mark g) (angle g) = g := by
  have a : _ * g 1 1 - g 0 1 * _ = _ := det_coMark (mark_ne_zero g)
  have d := det_eq g
  entries [coe_horo (mark_ne_zero g), mark, mu_mul_angle] <;> grind
theorem angle_mul_slide (g : G) (θ) : angle (g * slide θ) = angle g + θ := by
  simpa [horo_add] using angle_horo (mark_ne_zero g) (angle g + θ)
theorem angle_mul_dil (g : G) (r) : angle (g * dil r) = r.val * angle g := by
  simp [angle, mark_mul_dil, coMark_root_smul, Matrix.mul_apply, coe_dil, ← r.root_sq]; ring
theorem horo_mul_dil (h : Unimodular y) (θ r) : horo y θ * dil r = horo (r⁻¹.root • y) (r.val * θ) := by
  rw [← horo_mark (_ * _), mark_mul_dil, angle_mul_dil, mark_horo h, angle_horo h]
theorem angle_apply (g : G) (v) : (auxMu * angle g).1 v =
    ((g 0 0).1 v * star ((g 0 1).1 v) + (g 1 0).1 v * star ((g 1 1).1 v)) / (‖(g 0 1).1 v‖ ^ 2 + ‖(g 1 1).1 v‖ ^ 2 : ℝ) := by
  rw [mu_mul_angle]; simp [coMark, mark]; ring
theorem angle_apply_le (g : G) (v) : (‖(auxMu * angle g).1 v‖ + 1) * markAt (mark g) v ≤ size g := by
  have p := (mark_ne_zero g).markAt_pos v
  have k i j := norm_mul_le_of_le ((le_markAt _ i v).trans (markAt_coMark (mark g) v)) ((g j 0).norm_apply_le v)
  have a : ‖(auxMu * angle g).1 v‖ ≤ _ := le_of_eq_of_le (by rw [mu_mul_angle]; rfl) (norm_sub_le_of_le (k 0 1) (k 1 0))
  have b : markAt (mark g) v ≤ _ := (max_le_max ((g 0 1).norm_apply_le v) ((g 1 1).norm_apply_le v)).trans (max_le_add_of_nonneg (by simp) (by simp))
  rw [← mul_add, le_inv_mul_iff₀ p] at a
  linarith [size_eq g]
theorem size_le_mark (g : G) : size g ≤ 2 * (‖coMark (mark g)‖ + ‖mark g‖ * (‖auxMu * angle g‖ + 1)) := by
  conv_lhs => rw [← horo_mark g, size_eq, coe_horo (mark_ne_zero g)]
  have a i := norm_le_pi_norm (mark g) i
  have k i := norm_add_le_of_le (norm_le_pi_norm (coMark (mark g)) i) (norm_mul_le_of_le (a i) (le_refl ‖auxMu * angle g‖))
  simp only [Matrix.of_apply, Matrix.cons_val]; linarith [a 0, a 1, k 0, k 1]
@[fun_prop] theorem continuous_mark : Continuous mark := by unfold mark; fun_prop
@[fun_prop] theorem continuous_angle : Continuous angle := by
  have c := continuous_pi_iff.1 (continuousOn_coMark.comp_continuous continuous_mark mark_ne_zero)
  exact continuous_const.mul (((c 0).mul (by fun_prop)).sub ((c 1).mul (by fun_prop)))
theorem continuousOn_horo : ContinuousOn (fun z : Plane × Adele => horo z.1 z.2) {z | Unimodular z.1} := by
  have c i : ContinuousOn (fun z : Plane × Adele => coMark z.1 i) {z | Unimodular z.1} :=
    (continuousOn_pi.1 continuousOn_coMark i).comp continuousOn_fst fun _ => id
  refine IsInducing.subtypeVal.continuousOn_iff.2 (.congr (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_) fun z h => coe_horo h z.2)
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop
theorem measurable_horo : Measurable fun z : Plane × Adele => horo z.1 z.2 := by
  classical
  simpa using continuousOn_horo.measurable_piecewise (g := fun z => horo z.1 z.2)
    (.congr (f := fun z => slide z.2) (by fun_prop) fun z (h : ¬Unimodular _) => by simp [horo, h]) (measurable_fst isOpen_unimodular.measurableSet)
attribute [irreducible] horo
@[fun_prop] theorem measurable_horo' {X : Type*} [MeasurableSpace X] {y : X → Plane} {θ : X → Adele} (a : Measurable y) (b : Measurable θ) :
    Measurable fun x => horo (y x) (θ x) := measurable_horo.comp (a.prodMk b)

end RankTwoForms.Lattices

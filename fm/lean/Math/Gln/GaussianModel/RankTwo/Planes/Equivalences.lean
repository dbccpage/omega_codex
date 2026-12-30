import Gln.GaussianModel.RankTwo.Planes.Problem

noncomputable section
namespace RankTwoForms.Planes
open Real Lattices
open GaussianFoundations.Motives (Qbar)
open scoped MatrixGroups
variable {P Q : Problem} {B g v : G} {s w s' w' a b : Leg} {h l l' R : ℝ} {α : Qbar} {e e' : Cls}

theorem abs_int_le {K : Type} [Field K] [NumberField K] (𝔭) (x : NumberField.RingOfIntegers K) : NumberField.HeightOneSpectrum.adicAbv (R := NumberField.RingOfIntegers K) K 𝔭 x ≤ 1 :=
  (WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal 𝔭)).2 (𝔭.valuation_le_one x)

theorem column_nonneg (g j) : 0 ≤ column g j := by unfold column; positivity
theorem column_add (g) : column g 0 + column g 1 ≤ size g := by
  rw [size_eq, column, column]; linarith [norm_fst_le (g 0 0), norm_fst_le (g 0 1), norm_fst_le (g 1 0), norm_fst_le (g 1 1)]

theorem column_le (g) : ∀ j, column g j ≤ size g :=
  Fin.forall_fin_two.2 ⟨by linarith [column_add g, column_nonneg g 1], by linarith [column_add g, column_nonneg g 0]⟩

theorem abs_le_column (g : G) (j i u) : ‖(g i j).1 u‖ ≤ column g j := (ArchOf.norm_apply_le _ u).trans (by revert i; simp [column])

theorem column_mul_le (v g : G) (j) : column (v * g) j ≤ size v * column g j := by
  have k (x y : Adele) : ‖(x * y).1‖ ≤ ‖x‖ * ‖y.1‖ := (norm_mul_le x.1 y.1).trans (by gcongr; exact norm_fst_le x)
  simp only [column, mul_entry, size_eq, Prod.fst_add]
  grw [norm_add_le, norm_add_le, k, k, k, k]
  rw [← sub_nonneg]; ring_nf; positivity

theorem norm_root_le (t : Leg) : ‖t.root.1‖ ≤ t.skew * fldRoot t := ArchOf.norm_le_iff.2 fun v => (t.norm_root_apply v).2

theorem column_dil_zero (g : G) (t : Leg) : column (g * dil t) 0 ≤ t.skew * column g 0 * fldRoot t := by
  have e i : (g * dil t) i 0 = g i 0 * t.root := by simp [mul_entry, coe_dil, -Matrix.SpecialLinearGroup.coe_mul]
  simp only [column, e, Prod.fst_mul]
  grw [norm_mul_le, norm_mul_le, norm_root_le]; linarith

theorem column_dil_one (g : G) (t : Leg) : column (g * dil t) 1 ≤ t.skew * column g 1 / fldRoot t := by
  have e i : (g * dil t) i 1 = g i 1 * t⁻¹.root := by simp [mul_entry, coe_dil, -Matrix.SpecialLinearGroup.coe_mul]
  simp only [column, e, Prod.fst_mul]
  grw [norm_mul_le, norm_mul_le, norm_root_le]
  rw [Leg.skew_inv, Leg.coe_inv, fldRoot_inv]
  exact le_of_eq (by ring)

theorem IsBoundedSheet.neg (h : IsBoundedSheet e) : IsBoundedSheet (-e) := fun i => (abs_neg _).trans_le (h i)
theorem isBoundedSheet_lift (c : RayClass) : IsBoundedSheet c.lift := fun i => by simpa [RayClass.lift, -ZMod.natCast_val] using ZMod.val_le _
theorem isBoundedSheet_cls (p : RayPrime) : IsBoundedSheet p.cls := fun i => by simpa [p.cls_apply] using (p.natCls_lt i).le
theorem finite_isBoundedSheet : {e | IsBoundedSheet e}.Finite :=
  (Set.finite_Icc (fun i => -(datum.ord i : ℤ)) (datum.ord ·)).subset fun _ h => ⟨fun i => neg_le_of_abs_le (h i), fun i => le_of_abs_le (h i)⟩

namespace Problem

@[simp] theorem scale_one : P.scale 1 1 = P := by ext : 1 <;> simp
@[simp] theorem translate_one : P.translate 1 = P := by ext : 1 <;> simp
theorem translate_translate : (P.translate g).translate v = P.translate (v * g) := by simp [translate, mul_assoc]
theorem scale_scale : (P.scale s w).scale a b = P.scale (a * s) (b * w) := by simp [scale, mul_assoc]
theorem translate_scale : (P.scale a b).translate v = (P.translate v).scale a b := rfl
@[simp] theorem translate_mk {i : DefaultSheet} : translate ⟨B, s, w, α⟩ v = ⟨v * B, s, w, α⟩ := rfl
@[simp] theorem scale_mk {i : DefaultSheet} : scale ⟨B, s, w, α⟩ a b = ⟨B, a * s, b * w, α⟩ := rfl
@[simp] theorem translate_ofPoint : (ofPoint g s w e).translate v = ofPoint (v * g) s w e := by simp [ofPoint, mul_assoc]

theorem point_ofPoint : (ofPoint g s w e).point = g := by rw [point, ofPoint_B, ofPoint_s, ofPoint_w, ← inv_div s w, dil_inv, inv_mul_cancel_right]

abbrev stretch (P : Problem) (a b : Leg) : Problem := on (P.sheet + (b / a).cls) (P.B * dil (b / a)) (a * P.s) (b * P.w) 0

theorem ofPoint_point : ofPoint P.point (a * P.s) (b * P.w) (P.sheet + (P.s / P.w).cls) = P.stretch a b := by
  have e : P.s / P.w * (b * P.w / (a * P.s)) = b / a := by ext : 1; simp only [Leg.log_mul, Leg.log_div]; abel
  rw [ofPoint, point, mul_assoc, ← dil_mul, add_assoc, stretch, ← e]; rfl

theorem ofPoint_self (z : P.α = 0) : ofPoint P.point P.s P.w (P.sheet + (P.s / P.w).cls) = P := by
  simpa [stretch, ← z] using! P.ofPoint_point (a := 1) (b := 1)

theorem ofPoint_mul_dil : ofPoint (B * dil (s / w)) s w (s / w).cls = ⟨B, s, w, 0⟩ := by simpa using! ofPoint_self (P := ⟨B, s, w, 0⟩) rfl

theorem ofPoint_mul_dil' : ofPoint (B * dil (s / w)) (a * s) (b * w) (s / w).cls = on (b / a).cls (B * dil (b / a)) (a * s) (b * w) 0 := by
  simpa [stretch] using! ofPoint_point (P := ⟨B, s, w, 0⟩) (a := a) (b := b)

theorem scale_ofPoint : (ofPoint g s w e).scale a b = ofPoint (g * dil (a / b)) (a * s) (b * w) (e + (a / b).cls) := by
  have e : a / b * (b * w / (a * s)) = w / s := by ext : 1; simp only [Leg.log_mul, Leg.log_div]; abel
  rw [ofPoint, ofPoint, mul_assoc, ← dil_mul, add_assoc, ← e]; rfl

theorem stretch_ofPoint : (ofPoint g s w e).stretch a b = ofPoint g (a * s) (b * w) e := by
  rw [ofPoint, ofPoint, mul_div_mul_comm, mul_comm (b / a), dil_mul, ← mul_assoc]; exact ext rfl rfl rfl rfl (add_assoc ..)

end Problem

abbrev Beside (h : ℝ) (a b : Leg) : Prop := ∃ u, ‖b / (.unit u * a)‖ ≤ h

theorem Beside.abs_le (k : Beside h a b) : |a.log.1 - b.log.1| ≤ h := k.elim fun _ l => by
  rw [abs_sub_comm, ← zero_add a.log.1]; exact le_sup_left.trans l

theorem exists_unit_near (k : dist (posn a.log) (posn b.log) ≤ h) (o : h < 4⁻¹ := by linarith) : ∃ u, ‖b / (.unit u * a)‖ ≤ h := by
  rw [dist_comm, dist_eq_norm, ← map_sub] at k
  obtain ⟨z, rfl⟩ : ∃ z, b = .exp z * a := ⟨b.log - a.log, by ext : 1; simp⟩
  rw [Leg.log_mul, add_sub_cancel_right, Leg.log_exp, norm_prod_le_iff, norm_prod_le_iff] at k
  have p := (norm_nonneg _).trans k.1
  have : rayClass 0 = rayClass z.2.2 := by_contra fun n => o.not_ge (by simpa [RayClass.norm_eq, Ne.symm (map_zero rayClass ▸ n)] using k.2.2)
  choose c e using rayClass_eq_iff.1 this
  refine ⟨(fun i => round (z.2.1 i), c), ?_⟩
  rw [mul_div_mul_right_eq_div, Leg.norm_eq, norm_prod_le_iff, norm_prod_le_iff, pi_norm_le_iff_of_nonneg p, pi_norm_le_iff_of_nonneg p]
  exact ⟨by simpa [Leg.unit] using k.1, fun i => by simpa [Leg.unit, UnitAddCircle.norm_eq] using (norm_le_pi_norm _ i).trans k.2.1, by simp [Leg.unit, ← e, p]⟩

namespace Near

theorem nonneg (n : Near h P Q) : 0 ≤ h := by
  induction n with
  | close l => exact (norm_nonneg' _).trans l
  | _ => linarith

theorem refl : Near 0 P P := by simpa using close (P := P) (v := 1) (a := 1) (b := 1) (h := 0) (by simp) (by simp) (by simp)

theorem of_move (v) : Near (move v) P (P.translate v) := by
  simpa using close (P := P) (v := v) (a := 1) (b := 1) (by simp [move_nonneg]) (by simp [move_nonneg]) le_rfl

theorem of_scale (k : ‖a‖ ≤ h) (k' : ‖b‖ ≤ h) : Near h P (P.scale a b) := by
  simpa using close (P := P) (v := 1) k k' (by simpa using (norm_nonneg' _).trans k)

theorem of_legs {i : DefaultSheet} (k : ‖s'.log - s.log‖ ≤ h) (k' : ‖w'.log - w.log‖ ≤ h) : Near h ⟨B, s, w, α⟩ ⟨B, s', w', α⟩ := by
  simpa using of_scale (P := ⟨B, s, w, α⟩) (a := s' / s) (b := w' / w) k k'

theorem triangular (l : (w : ℝ) ≤ s) {γ : IntMat} (e : γ 0 1 = 0) : Near 0 ⟨B * ofInt γ, s, w, 0⟩ ⟨B, s, w, 0⟩ := basis γ l (by simp [e])
theorem lower (l : (w : ℝ) ≤ s) (n : FldInt) : Near 0 ⟨B * slide (n : Adele), s, w, 0⟩ ⟨B, s, w, 0⟩ := ofInt_slide n ▸ triangular l (by simp)
theorem upper (l : (w : ℝ) ≤ s) (n : FldInt) : Near 0 ⟨B * upper (n : Adele), s, w, α⟩ ⟨B, s, w, α + intEmb n⟩ := ofInt_upper n ▸ basis _ l (by simp)
theorem upper_int (l : (w : ℝ) ≤ s) (n : ℤ) : Near 0 ⟨B * Lattices.upper (n : Adele), s, w, α⟩ ⟨B, s, w, α + n⟩ := by simpa using upper l n
theorem upper_nat (l : (w : ℝ) ≤ s) (n : ℕ) : Near 0 ⟨B * Lattices.upper (n : Adele), s, w, α⟩ ⟨B, s, w, α + n⟩ := by simpa using upper l n

theorem rational (l : (w : ℝ) ≤ s) {γ : IntMat} (n : γ 1 1 ≠ 0) : Near 0 ⟨B * ofInt γ, s, w, 0⟩ ⟨B, s, w, intEmb (γ 0 1) / intEmb (γ 1 1)⟩ :=
  have : intEmb (γ 1 1) ≠ 0 := by simpa [intEmb]
  basis γ l (by simp [mul_div_cancel₀, this])

theorem sheet (l : (w : ℝ) ≤ s) (e) {α'} (m : (datum.emb (omegaMat e 1 0) * α + datum.emb (omegaMat e 1 1)) * α' = datum.emb (omegaMat e 0 0) * α + datum.emb (omegaMat e 0 1)) :
    Near 0 ⟨B * sheetMatrix e, s, w, α⟩ (.on e B s w α') := carry (e := 0) (omegaMat e) l (by simp [← sheetMatrix.eq_1]) m

theorem upper_on (l : (w : ℝ) ≤ s) (x : AuxInt) (m : x.1 ∈ auxPow (-e)) : Near 0 (.on e (B * Lattices.upper (auxAdele x)) s w α) (.on e B s w (α + datum.emb x)) := by
  rw [← show ofAux (Lattices.upper x) = Lattices.upper (auxAdele x) by entries []]
  exact carry _ l (carries_self_iff.2 (by simp [m, FractionalIdeal.zero_mem, show auxPow 0 = 1 by simp [auxPow], FractionalIdeal.one_mem_one])) (by simp)

theorem carries (l : (w : ℝ) ≤ s) (c : Carries g 0 e) {x : Fld} (m : toArch x * (g 1 1).1 = (g 0 1).1) : Near 0 ⟨B * g, s, w, 0⟩ (.on e B s w (datum.emb x)) := by
  obtain ⟨δ, γ, n, rfl⟩ : ∃ (δ : _) (γ : IntMat), γ 1 1 ≠ 0 ∧ ofAux δ * ofInt γ = g := by
    obtain ⟨δ, rfl | rfl⟩ := c.exists_aux
    · exact ⟨δ, 1, by simp⟩
    refine ⟨δ * (Lattices.lower (algebraMap _ _ auxMu))⁻¹, .slide 1 * .fricke, by simp, ?_⟩
    simp [show ofAux (Lattices.lower (algebraMap _ _ auxMu)) = slide 1 by entries [], mul_assoc]
  have z : (γ 1 1 : Fld) ≠ 0 := by simpa
  have : (δ 1 0 * (γ 0 1 / γ 1 1) + δ 1 1 : Fld) * x = δ 0 0 * (γ 0 1 / γ 1 1) + δ 0 1 := by
    suffices x * (δ 1 0 * γ 0 1 + δ 1 1 * γ 1 1 : Fld) = δ 0 0 * γ 0 1 + δ 0 1 * γ 1 1 by field_simp; linear_combination this
    refine toArch.injective ((γ.leg⁻¹.isUnit_root.map (RingHom.fst ..)).mul_left_cancel ?_)
    simp only [mul_entry, ofAux_apply, ofInt_apply, Prod.fst_add, Prod.fst_mul, auxAdele_fst, toAdele_fst] at m
    simp only [map_add, map_mul, RingHom.coe_fst]; linear_combination m
  simpa [mul_assoc] using (rational (B := B * ofAux δ) l n).trans (carry (e := 0) (e' := e) (α' := datum.emb x) δ l
    (by simpa [Carries] using c.mul (carries_zero.2 (ofInt_mem γ⁻¹))) (by simpa only [map_add, map_mul, map_div₀] using! congrArg datum.emb this))

theorem exists_direction (e) : ∃ (A : G) (α : Fld), ∀ (B) (s w : Leg), (w : ℝ) ≤ s → Near 0 (.on e B s w 0) ⟨B * A, s, w, datum.emb α⟩ := by
  obtain ⟨γ, m, n⟩ : ∃ γ : SL(2, AuxInt), (sheetMatrix e)⁻¹ * ofAux γ ∈ Γ ∧ γ 0 0 ≠ 0 := by
    by_cases z : omegaMat e 0 0 = 0; swap
    · exact ⟨_, by simp [sheetMatrix], z⟩
    refine ⟨omegaMat e * Lattices.lower (algebraMap _ _ auxMu), ?_, ?_⟩
    · rw [map_mul, sheetMatrix, inv_mul_cancel_left]; convert ofInt_mem (.slide 1); entries []
    · have := det_eq (omegaMat e)
      have : algebraMap _ AuxInt auxMu ≠ 0 := by simp
      rw [mul_entry]; simp [z]; grind
  have n : datum.emb (γ 0 0) ≠ 0 := by simpa
  exact ⟨ofAux γ, -γ 0 1 / γ 0 0, fun B s w l => (carry (e := 0) γ l (by simpa) (by simp [mul_div_cancel₀ _ n])).symm⟩

theorem near_ofPoint_of_position_eq (x : posn s.log = posn s'.log) (y : posn w.log = posn w'.log) : Near 0 (.ofPoint g s w e) (.ofPoint g s' w' e) := by
  obtain ⟨k, rfl⟩ := Leg.position_log_eq_iff.1 x.symm
  obtain ⟨l, rfl⟩ := Leg.position_log_eq_iff.1 y.symm
  rw [mul_comm s', mul_comm w']; exact unit k l

theorem stretch {a' b' : Leg} (x : posn a.log = posn a'.log) (y : posn b.log = posn b'.log) : Near 0 (P.stretch a b) (P.stretch a' b') := by
  simp only [← Problem.ofPoint_point]; apply near_ofPoint_of_position_eq <;> simp only [Leg.log_mul, map_add, x, y]

theorem translate (n : Near h P Q) (v) : Near (size v ^ 2 * h) (P.translate v) (Q.translate v) := by
  induction n with
  | @close P u a b h k k' m =>
    have : h ≤ size v ^ 2 * h := le_mul_of_one_le_left ((norm_nonneg' _).trans k) (by nlinarith [two_le_size v])
    convert close (P := P.translate v) (v := v * u * v⁻¹) (k.trans this) (k'.trans this) ((move_conj_le ..).trans (by gcongr)) using 1
    simp [Problem.translate, mul_assoc]
  | @basis B _ _ _ _ γ l e => simpa [mul_assoc] using basis (B := v * B) γ l e
  | @carry B _ _ _ _ _ _ γ l m e => simpa [mul_assoc] using carry (B := v * B) γ l m e
  | @mirrorOn B _ _ e => simpa [mul_assoc] using mirrorOn (B := v * B) e
  | unit k l => simpa using unit k l
  | legs k a b => simpa using legs k a b
  | symm _ i => exact i.symm
  | trans _ _ i j => exact mul_add (size v ^ 2) _ _ ▸ i.trans j
  | mono _ l i => exact i.mono (by gcongr)

theorem scale (n : Near h P Q) (t : Leg) : Near h (P.scale t t) (Q.scale t t) := by
  induction n with
  | @close P u a b h k k' m => convert close (P := P.scale t t) k k' m using 1; simp [Problem.scale, Problem.translate, mul_left_comm]
  | basis γ l e => exact basis γ (by rw [Leg.coe_mul, Leg.coe_mul]; gcongr 1) e
  | carry γ l m e => exact carry γ (by rw [Leg.coe_mul, Leg.coe_mul]; gcongr 1) m e
  | mirrorOn e => exact mirrorOn e
  | unit k l => simpa [Problem.scale_ofPoint, mul_left_comm t] using unit k l
  | legs k a b => exact legs k (by rw [Leg.coe_mul, Leg.coe_mul, a]) (by rw [mul_mul_mul_comm, b, mul_left_comm, mul_mul_mul_comm t])
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j
  | mono _ l i => exact i.mono l

theorem unit_sq {i : DefaultSheet} (k) : Near 0 ⟨B, .unit k ^ 2 * s, w, α⟩ ⟨B, s, w, α⟩ := legs k (by rw [Leg.coe_mul, Leg.coe_pow, Leg.coe_unit, one_pow, one_mul]) (mul_assoc ..)

theorem unit_dil (k) (x : s' = .unit k * s) (y : e' = e - (Leg.unit k).cls := by simp [Leg.unit, Pi.zero_def]) :
    Near 0 (.on e' (B * (dil (.unit k))⁻¹) s' w 0) (.on e B s w 0) := by
  simpa [x, y, Problem.stretch, dil_inv, sub_eq_add_neg] using stretch (P := .on e B s w 0) (a := .unit k) (a' := 1) (b := 1) (by simp [-posn_apply]) rfl

theorem scale_of_beside (k : Beside h a b) : Near h (P.scale a a) (P.scale b b) := by
  obtain ⟨u, l⟩ := k
  refine zero_add h ▸ .trans (Q := P.scale (.unit u * a) (.unit u * a)) (.symm (legs u (by rw [mul_assoc, Leg.coe_mul, Leg.coe_unit, one_mul]) ?_)) ?_
  · rw [sq]; ac_rfl
  · simpa only [Problem.scale_scale, div_mul_cancel] using of_scale (P := P.scale (.unit u * a) (.unit u * a)) l l

theorem scale_of_dist (k : dist (posn a.log) (posn b.log) ≤ h) (o : h < 4⁻¹ := by linarith) : Near h (P.scale a a) (P.scale b b) :=
  scale_of_beside (exists_unit_near k o)

end Near

namespace Problem

theorem Bound.mono (h : P.Bound l) (le : l ≤ l') : P.Bound l' := let ⟨β, ℓ, a, b, c⟩ := h; ⟨β, ℓ, a, b, c.trans le⟩
theorem Size.mono (h : P.Size l) (le : l ≤ l') : P.Size l' := let ⟨Q, n, b, z⟩ := h; ⟨Q, n, b.mono (mul_le_mul_of_nonneg_left le sizeConst_pos.le), z⟩
theorem Size.congr (h : P.Size l) (n : Near 0 Q P) : Q.Size l := let ⟨R, m, b⟩ := h; ⟨R, by simpa using n.trans m, b⟩

theorem nonempty_embedding : Nonempty (Qbar →+* ℂ) :=
  have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  ⟨(IsAlgClosed.lift : Qbar →ₐ[ℚ] ℂ).toRingHom⟩

theorem exists_embedding (φ : Fld →+* ℂ) : ∃ σ : Qbar →+* ℂ, σ.comp datum.emb = φ :=
  letI := datum.emb.toAlgebra
  letI := φ.toAlgebra
  have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic Fld Qbar := .tower_top (K := ℚ) _
  ⟨(IsAlgClosed.lift : Qbar →ₐ[Fld] ℂ).toRingHom, AlgHom.comp_algebraMap _⟩

theorem Bound.exists (h : P.Bound l) : ∃ (β : Qbar) (ℓ : ℝ), 0 ≤ ℓ ∧ P.Denominator β ∧
    (∀ (σ : Qbar →+* ℂ) (v : NumberField.InfinitePlace Fld), σ.comp datum.emb = v.embedding → ∀ i, ‖σ β * ((P.B i 0).1 v * σ P.α + (P.B i 1).1 v)‖ ≤ ℓ) ∧
    P.s * log (2 + ℓ / fldRoot (P.s / P.w)) + P.w * log (2 + column P.B 0 * fldRoot (P.s / P.w)) ≤ l :=
  let ⟨β, ℓ, a, b, c⟩ := h
  let ⟨σ, e⟩ := exists_embedding (Classical.arbitrary (NumberField.InfinitePlace Fld)).embedding
  ⟨β, ℓ, (norm_nonneg _).trans (b σ _ e 0), a, b, c⟩

theorem Bound.pos (h : P.Bound l) : 0 < l := by
  obtain ⟨β, ℓ, n, -, b, c⟩ := h.exists
  have := column_nonneg P.B 0
  have k {x : ℝ} (h : 0 ≤ x) : 0 < log (2 + x) := log_pos (by linarith)
  exact (add_pos (mul_pos P.s.pos (k (by positivity))) (mul_pos P.w.pos (k (by positivity)))).trans_le c

theorem Size.pos (h : P.Size l) : 0 < l := let ⟨_, _, b, _⟩ := h; pos_of_mul_pos_right b.pos sizeConst_pos.le
theorem Bound.size (h : P.Bound l) (z : IsBoundedSheet P.sheet := by exact isBoundedSheet_zero) : P.Size l :=
  ⟨P, .refl, h.mono (le_mul_of_one_le_left h.pos.le (one_le_two.trans two_le_sizeConst)), z⟩

theorem log_two_add_le {c x : ℝ} (h : 1 ≤ c) (p : 0 ≤ x) : log (2 + c * x) ≤ 2 * c * log (2 + x) := by
  have a : log (2 + c * x) ≤ log c + log (2 + x) := by
    rw [← log_mul (by positivity) (by positivity)]; gcongr 1; linarith
  have b : log 2 ≤ log (2 + x) := by gcongr; linarith
  nlinarith [log_two_gt_d9, log_le_sub_one_of_pos (one_pos.trans_le h)]

theorem Bound.translate (h : P.Bound l) (v) : (P.translate v).Bound (2 * Lattices.size v * l) := by
  obtain ⟨β, ℓ, n, a, b, c⟩ := h.exists
  have := column_nonneg P.B 0
  have := column_nonneg (v * P.B) 0
  have o := one_le_two.trans (two_le_size v)
  refine ⟨β, Lattices.size v * ℓ, ⟨a.1, a.2, a.3, a.4⟩, fun σ u e i => ?_, ?_⟩
  · have k j : ‖(v i j).1 u‖ ≤ ‖v i j‖ := (ArchOf.norm_apply_le _ u).trans (norm_fst_le _)
    have : ‖v i 0‖ + ‖v i 1‖ ≤ Lattices.size v := by rw [size_eq]; fin_cases i <;> simp <;> positivity
    calc _ = ‖(v i 0).1 u * (σ β * ((P.B 0 0).1 u * σ P.α + (P.B 0 1).1 u)) + (v i 1).1 u * (σ β * ((P.B 1 0).1 u * σ P.α + (P.B 1 1).1 u))‖ := by
          simp only [translate_B, translate_α, mul_entry, Prod.fst_add, Prod.fst_mul, ArchOf.add_apply, ArchOf.mul_apply]; congr 1; ring
      _ ≤ _ := by grw [norm_add_le, norm_mul _ (_ * _), norm_mul ((v i 1).1 u), b σ u e, b σ u e, k, k, ← this, add_mul]
  · simp only [translate_s, translate_w, translate_B]
    grw [column_mul_le, mul_div_assoc, mul_assoc, log_two_add_le o (by positivity), log_two_add_le o (by positivity), ← c]
    exact le_of_eq (by ring)

theorem Size.translate (h : P.Size l) (v) : (P.translate v).Size (2 * size v * l) :=
  let ⟨Q, n, b, z⟩ := h; ⟨Q.translate v, by simpa using n.translate v, (b.translate v).mono (by linarith), z⟩

theorem bound_ordinary {i : DefaultSheet} : Bound ⟨B, s, w, 0⟩ (s * log (2 + column B 1 / fldRoot (s / w)) + w * log (2 + column B 0 * fldRoot (s / w))) := by
  refine ⟨1, _, ⟨one_ne_zero, isIntegral_one, by simp [isIntegral_zero], fun 𝔭 k p _ _ => ⟨1, fun m => ?_, ?_⟩⟩, fun σ u _ i => by simpa using abs_le_column B 1 i u, le_rfl⟩
  · simp [(Ideal.eq_top_iff_one _).2 m, Nat.not_prime_one] at p
  · cases k <;> simp [isIntegral_one, isIntegral_zero]

theorem size_ordinary : Size ⟨B, s, w, 0⟩ (s * log (2 + column B 1 / fldRoot (s / w)) + w * log (2 + column B 0 * fldRoot (s / w))) := bound_ordinary.size

theorem size_column : (ofPoint g s w).Size (s * log (2 + column g 1) + w * log (2 + column g 0)) := by
  obtain ⟨t, e, l, low⟩ : ∃ t : Leg, posn w.log = posn (t * s).log ∧ t.skew ≤ max 1 Leg.maxSkew ∧ IsBoundedSheet t.cls :=
    ⟨.exp (posn (w.log - s.log)).lift, by simp [-posn_apply], le_max_of_le_right (Leg.skew_le_maxSkew (Leg.norm_lift_le _)), isBoundedSheet_lift _⟩
  have n : ((t * s : Leg) : ℝ) = w := congrArg (exp ·.1) e.symm
  have r : fldRoot (s / w) = (fldRoot t)⁻¹ := by rw [← n, Leg.coe_mul, div_mul_cancel_right₀ s.pos.ne', fldRoot, log_inv, neg_div, exp_neg]
  have o := le_max_left 1 Leg.maxSkew
  have := t.skew_pos
  have := column_nonneg g 0
  have := column_nonneg g 1
  have := column_nonneg (g * dil t) 0
  have := column_nonneg (g * dil t) 1
  refine ⟨ofPoint g s (t * s), .near_ofPoint_of_position_eq rfl e, bound_ordinary.mono ?_, by simpa⟩
  rw [n, r, mul_div_cancel_right]
  grw [column_dil_zero, column_dil_one, l]
  rw [div_inv_eq_mul, div_mul_cancel₀ _ (exp_ne_zero _), mul_inv_cancel_right₀ (exp_ne_zero _)]
  grw [log_two_add_le o ‹_›, log_two_add_le o ‹_›, sizeConst]; linarith

theorem log_two_add_size (g : G) : log (2 + size g) ≤ 2 * log (size g) := by
  have := two_le_size g
  rw [two_mul, ← log_mul (by positivity) (by positivity)]; gcongr 1; nlinarith

theorem half_le_log_size (g : G) : 1 / 2 ≤ log (size g) := by linarith [log_two_gt_d9, log_le_log two_pos (two_le_size g)]

theorem size_ofPoint : (ofPoint g s w).Size (2 * (s + w) * log (size g)) := by
  have := column_nonneg g 0
  have := column_nonneg g 1
  refine size_column.mono ?_
  grw [column_le, column_le, log_two_add_size]; linarith

theorem one_le_root (l : (w : ℝ) ≤ s) : 1 ≤ fldRoot (s / w) := one_le_exp (div_nonneg (log_nonneg ((one_le_div w.pos).2 l)) (by positivity))

theorem size_short (l : (w : ℝ) ≤ s) (h : size B ≤ R * fldRoot (s / w)) : Size ⟨B, s, w, 0⟩ (4 * s * log (2 + R)) := by
  have q := w.pos
  have r : (1 : ℝ) ≤ s / w := (one_le_div q).2 l
  have o : 0 < R := pos_of_mul_pos_left ((size_pos B).trans_le h) (by positivity)
  have := column_nonneg B 0
  have := column_nonneg B 1
  have m : fldRoot (s / w) * fldRoot (s / w) ≤ s / w := by
    have : (1 : ℝ) ≤ fldDeg := mod_cast fldDeg_pos
    have z := log_nonneg r
    rw [← exp_add, ← le_log_iff_exp_le (by positivity)]; grw [← this]; linarith
  have a : log (2 + column B 1 / fldRoot (s / w)) ≤ log (2 + R) := by
    gcongr 2; rw [div_le_iff₀ (by positivity)]; exact (column_le ..).trans h
  have b : log (2 + column B 0 * fldRoot (s / w)) ≤ log (2 + R) + log (s / w) := by
    rw [← log_mul (by positivity) (by positivity)]; gcongr 1
    grw [column_le, h, mul_assoc, m]; linarith
  have c : 1 / 2 ≤ log (2 + R) := by linarith [log_two_gt_d9, log_le_log two_pos (by linarith : 2 ≤ 2 + R)]
  refine size_ordinary.mono ?_
  grw [a, b, log_le_self (x := s / w) (by positivity), mul_add (w : ℝ), mul_div_cancel₀ _ q.ne']; nlinarith

theorem size_line (l : (w : ℝ) ≤ s) : Size ⟨B, s, w, 0⟩ (8 * s * log (size B)) := by
  refine (size_short l (le_mul_of_one_le_right (size_pos B).le (one_le_root l))).mono ?_
  grw [log_two_add_size]; linarith

theorem exists_bound (P : Problem) : ∃ l, P.Bound l := by
  have alg (x : Qbar) : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).2 ((AlgebraicClosure.isAlgebraic ℚ).1 x)
  choose d n i using fun k => (alg (Ring.choose P.α k)).exists_integral_multiple
  obtain ⟨f, f0, z⟩ := alg P.α
  let β := ∏ k ∈ Finset.range (⌊(P.s : ℝ) / P.w⌋₊ + 2), d k
  obtain ⟨ℓ, b⟩ := (((f.rootSet_finite ℂ).prod (Set.finite_univ (α := Fin 2 × NumberField.InfinitePlace Fld))).image
    fun x => ‖(β : ℂ) * ((P.B x.2.1 0).1 x.2.2 * x.1 + (P.B x.2.1 1).1 x.2.2)‖).bddAbove
  have this k (l : k < ⌊(P.s : ℝ) / P.w⌋₊ + 2) : IsIntegral ℤ (β ^ k * Ring.choose P.α k) := by
    rcases eq_or_ne k 0 with rfl | o; · simp [isIntegral_one]
    obtain ⟨c, e⟩ : d k ∣ β ^ k := dvd_pow (Finset.dvd_prod_of_mem _ (Finset.mem_range.2 l)) o
    convert (isIntegral_intCast c).mul (i k) using 1
    rw [← Int.cast_pow, e, zsmul_eq_mul]; push_cast; ring
  refine ⟨_, β, ℓ, ⟨Int.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun k _ => n k), isIntegral_intCast _, by simpa using this 1 (by omega),
    fun 𝔭 k p _ l => ⟨1, fun m => ?_, by simpa using this k (by have := Nat.le_floor l; omega)⟩⟩, fun σ u _ j => ?_, le_rfl⟩
  · simp [(Ideal.eq_top_iff_one _).2 m, Nat.not_prime_one] at p
  · exact b ⟨(σ P.α, j, u), ⟨Polynomial.mem_rootSet.2 ⟨f0, (Polynomial.aeval_algHom_apply σ.toIntAlgHom _ f).trans ((map_eq_zero σ).2 (by convert z; congr!))⟩, trivial⟩, by simp⟩

theorem exists_size (P : Problem) (z : P.α = 0 ∨ IsBoundedSheet P.sheet := by first | exact .inl rfl | exact .inr isBoundedSheet_zero | simp [*]) : ∃ l, P.Size l := by
  refine z.elim (fun z => ?_) fun z => P.exists_bound.imp fun _ b => b.size z
  have n := Near.stretch (P := P) (a := 1) (a' := 1) (b := 1) (b' := .exp (0, 0, (rayClass P.sheet).lift - P.sheet)) rfl (by simp)
  rw [← ofPoint_point, one_mul, one_mul, ofPoint_self z] at n
  exact (exists_bound _).imp fun _ b => (b.size (by simpa [Leg.cls] using isBoundedSheet_lift _)).congr n

end Problem

end RankTwoForms.Planes

import Gln.GaussianModel.RankTwo.Lattices.IdentityComponent

noncomputable section
namespace RankTwoForms.Lattices.PrimeDilation
open scoped MatrixGroups nonZeroDivisors
variable {k m n : ℕ} {a b c e e' e'' : Cls} {x y : AuxInt} {X Y : SL(2, AuxInt)} {p : RayPrime}

def In (n : ℕ) (a : Cls) (x : AuxInt) : Prop := x.1 ∈ ((datum.aux none).asIdeal : FractionalIdeal FldInt⁰ Fld) ^ n * auxPow a

theorem pow_add' (a b) : auxPow (a + b) = auxPow a * auxPow b := by
  simp only [auxPow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (by simpa using (datum.aux i).ne_bot) ..
theorem In.mono (h : In m a x) (l : n ≤ m) (u : ∀ i, b i ≤ a i) : In n b x := by
  obtain ⟨d, rfl⟩ : ∃ d : _ → ℕ, a = b + fun i => (d i : ℤ) := ⟨fun i => (a i - b i).toNat, by ext i; simp [u]⟩
  refine (?_ : (_ : FractionalIdeal _ _) ≤ _) h
  rw [pow_add']
  exact mul_le_mul' (pow_le_pow_right_of_le_one' FractionalIdeal.coeIdeal_le_one l)
    (mul_le_of_le_one_right' (Finset.prod_le_one fun i _ => by simpa using pow_le_one' FractionalIdeal.coeIdeal_le_one _))
theorem In.mul (h : In m a x) (g : In n b y) (l : k ≤ m + n := by omega) (u : ∀ i, c i ≤ a i + b i := by intro; (try dsimp); omega) : In k c (x * y) :=
  .mono (a := a + b) (by rw [In, pow_add, pow_add', mul_mul_mul_comm]; exact FractionalIdeal.mul_mem_mul h g) l u
theorem In.add (h : In n a x) (g : In n a y) : In n a (x + y) := Submodule.add_mem _ h g
theorem in_zero : In 0 a x ↔ x.1 ∈ auxPow a := by simp [In]
theorem in_int (t : FldInt) : In 0 0 (algebraMap _ _ t) := by simpa [In, auxPow] using FractionalIdeal.coe_mem_one FldInt⁰ (P := Fld) t
theorem coe_prod {ι : Type} [Fintype ι] (I : ι → Ideal FldInt) : ((∏ i, I i : Ideal FldInt) : FractionalIdeal FldInt⁰ Fld) = ∏ i, ↑(I i) :=
  map_prod (FractionalIdeal.coeIdealHom _ _) ..
theorem in_mu : In 1 1 (algebraMap _ _ auxMu) := by
  have := FractionalIdeal.mem_coeIdeal_of_mem FldInt⁰ (P := Fld) (Ideal.mem_span_singleton_self datum.mu)
  rw [datum.span_mu, coe_prod] at this; simpa [In, auxPow, auxMu] using this
theorem span_gen (p : RayPrime) : FractionalIdeal.spanSingleton FldInt⁰ (p.gen : Fld) = p.asIdeal * auxPow p.cls := by
  rw [← FractionalIdeal.coeIdeal_span_singleton, p.span_gen_eq, FractionalIdeal.coeIdeal_mul, coe_prod]
  simp [auxPow, p.cls_apply, FractionalIdeal.coeIdeal_pow]
theorem in_gen (p : RayPrime) : In 0 p.cls (algebraMap _ _ p.gen) :=
  in_zero.2 ((span_gen p).trans_le (mul_le_of_le_one_left' FractionalIdeal.coeIdeal_le_one) (FractionalIdeal.mem_spanSingleton_self ..))
theorem exists_in (x : AuxInt) (a) : ∃ m : ℕ, In 0 a (x * algebraMap _ _ auxMu ^ m) := by
  obtain ⟨n, t, e⟩ := IsLocalization.Away.surj auxMu x
  have k (m : ℕ) : In 0 (fun _ => m) (x * algebraMap _ _ auxMu ^ (n + m)) := by
    induction m with
    | zero => exact e ▸ in_int t
    | succ m h => rw [← add_assoc, pow_succ, ← mul_assoc]; exact h.mul in_mu
  obtain ⟨m, l⟩ := Finite.exists_le fun i => (a i).toNat
  exact ⟨_, (k m).mono le_rfl fun i => by simpa using l i⟩

theorem residue_mu (p : RayPrime) : p.residue auxMu ≠ 0 := mt p.mem_ideal.2 p.mu_notMem
def res (p : RayPrime) : AuxInt →+* ZMod p.1 := IsLocalization.Away.lift auxMu (residue_mu p).isUnit
@[simp] theorem res_int (t : FldInt) : res p (algebraMap _ _ t) = p.residue t := IsLocalization.Away.lift_eq ..
theorem aux_injective : Function.Injective auxAdele := fun _ _ e => Subtype.ext (toArch.injective (congrArg Prod.fst e))

theorem exists_div_int {t} (m : t ∈ p.asIdeal) : ∃ y, algebraMap _ _ p.gen * y = algebraMap _ _ t ∧ In 0 (-p.cls) y := by
  obtain ⟨y, e⟩ : algebraMap _ AuxInt p.gen ∣ algebraMap _ _ t := by
    have : p.gen ∣ t * ∏ i, auxMu ^ p.natCls i := Ideal.mem_span_singleton.1 <| p.span_gen_eq ▸ Ideal.mul_mem_mul m (Ideal.prod_mem_prod fun i _ =>
      Ideal.pow_mem_pow (Ideal.dvd_span_singleton.1 ((Finset.dvd_prod_of_mem _ (Finset.mem_univ (some i))).trans datum.span_mu.symm.dvd)) _)
    simpa [Finset.prod_pow_eq_pow_sum, (IsLocalization.Away.algebraMap_pow_isUnit auxMu _).dvd_mul_right] using map_dvd (algebraMap _ AuxInt) this
  refine ⟨y, e.symm, in_zero.2 ?_⟩
  have := FractionalIdeal.mem_coeIdeal_of_mem FldInt⁰ (P := Fld) m
  rw [show (p.asIdeal : FractionalIdeal FldInt⁰ Fld) = (p.asIdeal : FractionalIdeal FldInt⁰ Fld) * auxPow (p.cls + -p.cls) by simp [auxPow], pow_add', ← mul_assoc, ← span_gen] at this
  obtain ⟨z, h, k⟩ := FractionalIdeal.mem_singleton_mul.1 this
  rwa [show y.1 = z from mul_left_cancel₀ (a := (p.gen : Fld)) (by simp) ((congrArg Subtype.val e).symm.trans k)]
theorem In.exists_div (h : In 0 a x) (z : res p x = 0) : ∃ y, algebraMap _ _ p.gen * y = x ∧ In 0 (a - p.cls) y := by
  obtain ⟨n, t, e⟩ := IsLocalization.Away.surj auxMu x
  obtain ⟨y, k, -⟩ := exists_div_int (p.mem_ideal.2 (by simpa [z] using congrArg (res p) e.symm))
  obtain ⟨y, rfl⟩ := (IsLocalization.Away.algebraMap_pow_isUnit auxMu n).dvd_mul_right.1 ⟨y, e.trans k.symm⟩
  obtain ⟨m, g⟩ := exists_in y (a - p.cls)
  obtain ⟨r, q, i, o⟩ := p.ideal.isMaximal.exists_inv (mt (p.ideal.isPrime.mem_of_pow_mem m) p.mu_notMem)
  obtain ⟨w, d, f⟩ := exists_div_int i
  refine ⟨y, rfl, ?_⟩
  convert In.add (n := 0) (a := a - p.cls) (g.mul (in_int r)) (h.mul f)
  apply_fun algebraMap _ AuxInt at o; simp at o
  linear_combination -y * o - y * d

structure Fits (e e' : Cls) (X : SL(2, AuxInt)) : Prop where
  a : In 0 (fun i => (e i - e' i + 1) / 2) (X 0 0)
  b : In 0 (fun i => -(e i + e' i) / 2) (X 0 1)
  c : In 1 (fun i => (e i + e' i + 2) / 2) (X 1 0)
  d : In 0 (fun i => (e' i - e i + 1) / 2) (X 1 1)

theorem Fits.mul (h : Fits e' e'' X) (g : Fits e e' Y) : Fits e e'' (X * Y) := by
  constructor <;> rw [mul_entry]
  exacts [.add (h.a.mul g.a) (h.b.mul g.c), .add (h.a.mul g.b) (h.b.mul g.d), .add (h.c.mul g.a) (h.d.mul g.c), .add (h.c.mul g.b) (h.d.mul g.d)]
theorem fits_zero : Fits 0 e X ↔ ∀ i j, (X i j).1 ∈ sheetEntryIdeal e i j := by
  rw [show Fits 0 e X ↔ (_ ∧ _) ∧ _ ∧ _ from ⟨fun h => ⟨⟨h.1, h.2⟩, h.3, h.4⟩, fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩⟩]
  simp [In, sheetEntryIdeal, neg_add_eq_sub]
theorem fits_omega (e) : Fits 0 e (omegaMat e) := fits_zero.2 (omegaMat_mem e)
theorem Fits.carries (h : Fits e e' X) : Carries (ofAux X) e e' := by
  simpa [sheetMatrix] using (carries_of_mem (fits_zero.1 (h.mul (fits_omega e)))).mul (carries_sheetMatrix e).inv

def toAux : SL(2, FldInt) →* SL(2, AuxInt) := Matrix.SpecialLinearGroup.map (algebraMap _ _)
@[simp] theorem toAux_apply (γ i j) : toAux γ i j = algebraMap _ _ (γ i j) := rfl
@[simp] theorem ofAux_toAux (γ) : ofAux (toAux γ) = ofSL γ := by entries []
theorem fits_int {γ : SL(2, FldInt)} (m : auxMu ∣ γ 1 0) : Fits 0 0 (toAux γ) := ⟨in_int _, in_int _, by
  obtain ⟨t, e⟩ := m; rw [toAux_apply, e, map_mul]; exact in_mu.mul (in_int t), in_int _⟩

theorem Fits.conj (h : Fits e e' X) (z : res p (X 0 1) = 0) : Carries ((dil p.leg)⁻¹ * ofAux X * dil p.leg) (e + p.cls) (e' + p.cls) := by
  obtain ⟨y, k, g⟩ := h.b.exists_div z
  obtain ⟨Y, d⟩ : ∃ Y : SL(2, AuxInt), Y.1 = !![X 0 0, y; algebraMap _ _ p.gen * X 1 0, X 1 1] :=
    ⟨⟨_, by rw [Matrix.det_fin_two_of]; linear_combination det_eq X - X 1 0 * k⟩, rfl⟩
  convert Fits.carries (X := Y) ?_
  · have := p.val_leg ▸ p.leg.val_mul_inv
    apply ext_entries <;> rw [conj_dil] <;> simp [d, ← k, mul_right_comm _ (auxAdele y), this]
  · constructor <;> rw [d]
    exacts [h.a.mono le_rfl (by intro; dsimp; omega), g.mono le_rfl (by intro; dsimp; omega), (in_gen p).mul h.c, h.d.mono le_rfl (by intro; dsimp; omega)]
theorem Fits.squeeze (h : Fits 0 0 X) (z : res p (X 0 0) = 0) : Carries ((dil p.leg)⁻¹ * ofAux X * (dil p.leg)⁻¹) (-p.cls) p.cls := by
  obtain ⟨y, k, g⟩ := h.a.exists_div z
  obtain ⟨Y, d⟩ : ∃ Y : SL(2, AuxInt), Y.1 = !![y, X 0 1; X 1 0, algebraMap _ _ p.gen * X 1 1] :=
    ⟨⟨_, by rw [Matrix.det_fin_two_of]; linear_combination det_eq X + X 1 1 * k⟩, rfl⟩
  convert Fits.carries (X := Y) ?_
  · obtain ⟨t, u, o, v, -, e⟩ := exists_dil p.leg
    rw [p.val_leg] at v
    entries [d, ← k, e, v] <;> grind only
  · constructor <;> rw [d]
    exacts [g.mono le_rfl (by intro; dsimp; omega), h.b.mono le_rfl (by simp), h.c.mono le_rfl (by simp), (in_gen p).mul h.d]

theorem conj_mem {γ : IntMat} (m : γ 0 1 ∈ p.asIdeal) : Carries ((dil p.leg)⁻¹ * ofInt γ * dil p.leg) p.cls p.cls := by
  rw [p.mem_ideal] at m
  obtain ⟨δ, d, rfl | rfl⟩ := γ.cases
  · simpa using (fits_int d).conj (p := p) (by simpa using m)
  · have := ((fits_int d).squeeze (p := p) (by simpa [Matrix.mul_apply] using m)).mul (carries_fricke _)
    rw [mul_assoc _ _ fricke, ← dil_inv, dil_mul_fricke] at this
    simpa [dil_inv, mul_assoc] using this

theorem exists_turn (p : RayPrime) (e) : ∃ γ, Carries ((dil p.leg)⁻¹ * (sheetMatrix e * ofInt γ) * dil p.leg) p.cls (e + p.cls) := by
  obtain ⟨X, h, n⟩ : ∃ X, Fits 0 e X ∧ res p (X 0 0) ≠ 0 := by
    by_contra! k
    have a := k _ (fits_omega e)
    have b := k _ ((fits_omega e).mul (fits_int (γ := lower auxMu) (by simp)))
    simp only [mul_entry] at b; simp [a, residue_mu] at b
    simpa [a, b] using congrArg (res p) (det_eq (omegaMat e))
  have g := h.mul (fits_int (γ := upper ((-res p (X 0 1) / res p (X 0 0)).val : FldInt)) (by simp))
  obtain ⟨γ, k⟩ := range_ofInt.ge g.carries
  exact ⟨γ, by simpa [k] using g.conj (p := p) (by rw [mul_entry]; simp [-ZMod.natCast_val, ZMod.natCast_zmod_val, mul_div_cancel₀ _ n])⟩

theorem mem_of_carries {γ : G} (h : Carries γ e e') (i j) {t : FldInt} (k : p.gen * γ i j = t) : t ∈ p.asIdeal := by
  obtain ⟨x, d⟩ : ∃ x, auxAdele x = auxMu * γ i j ^ 2 := by
    obtain ⟨δ, rfl | rfl⟩ := h.exists_aux
    · exact ⟨algebraMap _ _ auxMu * δ i j ^ 2, by simp⟩
    have := Leg.mu.root_mul_inv
    refine ⟨![algebraMap _ _ auxMu * δ i 1, δ i 0] j ^ 2, ?_⟩
    rw [mul_entry]; fin_cases j <;> simp [← mu_root_sq] <;> grind only
  have : algebraMap _ _ p.gen ^ 2 * x = algebraMap _ _ (auxMu * t ^ 2) := aux_injective (by simp [d, ← k]; ring)
  simpa [p.mem_ideal, residue_mu] using congrArg (res p) this

theorem exists_integral (p : RayPrime) : ∃ (u : Adele) (D : FldInt), D ≠ 0 ∧ u ^ 2 = D ∧ ∀ i j, ∃ t : FldInt, toAdele t = u * hop p.leg i j := by
  obtain ⟨⟨_, m, rfl⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (.powers auxMu) fun z : Fin 2 × Fin 2 => omegaMat p.cls z.1 z.2
  refine ⟨p.leg.root * toAdele auxMu ^ m, p.gen * (auxMu ^ m) ^ 2, by simp, by simp [mul_pow, Leg.root_sq], fun i j => ?_⟩
  obtain ⟨t, e⟩ := h (i, j)
  replace e : toAdele t = toAdele auxMu ^ m * sheetMatrix p.leg.cls i j := by simpa [Algebra.smul_def, sheetMatrix] using congrArg auxAdele e
  refine ⟨![p.gen, 1] i * t, ?_⟩
  have := p.leg.root_mul_inv
  rw [hop, mul_entry]; fin_cases i <;> simp [coe_dil, e, ← p.leg.root_sq.trans p.val_leg] <;> grind only

theorem nu_pow_mem (p : RayPrime) (k : ℕ) : ((p.nu ^ k : FldInt) : Fld) ∈ auxPow (p.leg ^ k).cls := by
  induction k with
  | zero => rw [pow_zero p.leg]; exact in_zero.1 (in_int (p.nu ^ 0))
  | succ k h => rw [pow_succ, pow_succ]; exact (pow_add' ..).ge (FractionalIdeal.mul_mem_mul h (p.mem_auxIdeal.1 p.nu_mem))

end RankTwoForms.Lattices.PrimeDilation

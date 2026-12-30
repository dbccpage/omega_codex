import Gln.GaussianModel.RankTwo.Points.Rows.Defs
import Gln.GaussianModel.RankTwo.Points.Rows.SizesAtPlaces
import Gln.GaussianModel.RankTwo.Planes.Equivalences
import Gln.GaussianModel.RankTwo.Lattices.PrimeDilation

noncomputable section
namespace RankTwoForms.Points.Rows
open GaussianFoundations Maass Planes Lattices Lattices.PrimeDilation
open GaussianFoundations.Motives (Qbar)
open scoped MatrixGroups
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {p : RayPrime} {z w : Qbar} {X : Type*} {A : G → Qbar → X} {g B : G}

def Invariant (A : G → Qbar → X) : Prop :=
  ∀ B (γ : IntMat) (α α' : Qbar), (intEmb (γ 1 0) * α + intEmb (γ 1 1)) * α' = intEmb (γ 0 0) * α + intEmb (γ 0 1) → A (B * ofInt γ) α = A B α'

theorem det_farOmega (p) : farOmega p 0 0 * farOmega p 1 1 - farOmega p 0 1 * farOmega p 1 0 = 1 := by
  simpa [farOmega] using congrArg (datum.emb ·.1) (det_eq (omegaMat (-p.cls)))

theorem farDir_spec (p α) : ∃ d ≠ 0, farDir p α * d = farOmega p 1 1 * α - farOmega p 0 1 ∧
    (intEmb auxMu * intEmb (farShift p α) * farDir p α + 1) * d = farOmega p 0 0 - farOmega p 1 0 * α := by
  have n : farOmega p 0 0 - farOmega p 1 0 * α - intEmb (auxMu * farShift p α) * (farOmega p 1 1 * α - farOmega p 0 1) ≠ 0 := by
    have := det_farOmega p; have := intEmb_ne_zero p.mu_notMem
    unfold farShift; split_ifs <;> simp only [mul_one, mul_zero, map_zero] <;> grind
  have e : farDir p α * _ = _ := div_mul_cancel₀ _ n
  exact ⟨_, n, e, by rw [add_mul, mul_assoc, e, map_mul]; ring⟩

theorem near_far (p : RayPrime) (g α) {s w : Leg} (l : (w : ℝ) ≤ s) : Near 0 ⟨g * farMat p α, s, w, farDir p α⟩ (.on (-p.cls) (g * dil p.leg⁻¹) s w α) := by
  have e : ofAux (lower (algebraMap _ _ (auxMu * farShift p α))) = ofInt (.slide (farShift p α)) := by rw [ofInt_slide]; entries [slide]
  obtain ⟨d, n, a, b⟩ := farDir_spec p α
  have := Near.carry (B := g * dil p.leg⁻¹) (α := farDir p α) (α' := α) (e := 0) (e' := -p.cls)
    (omegaMat (-p.cls) * lower (algebraMap _ _ (auxMu * farShift p α))) l (by rw [map_mul, e, ← sheetMatrix]; simp [-ofInt_slide]) (by
      simp [Matrix.mul_apply, ← farOmega.eq_1, intEmb] at b ⊢
      exact mul_right_cancel₀ n (by linear_combination (farOmega p 1 0 * α - farOmega p 0 0) * a + (farOmega p 1 1 * α - farOmega p 0 1) * b))
  rw [map_mul, e] at this; simpa only [farMat, hop, mul_assoc] using! this

theorem onFar_member (Y : Rules W) {m : Member} (l : m.scale 1 ≤ m.scale 0 * p.1) (g α) :
    onFar p (fun B z => Y.member (Line.direction B (p.leg, 1) z) m) g α = Y.member (far p (g, α)) m := by
  simpa [onFar, Rules.member, Member.problem, mul_assoc, Line.direction] using
    Y.dist_near (near_far p (m.g * g) α (s := m.leg 0 * p.leg) (w := m.leg 1) (by simpa))

theorem no_pole (p) (h : IsIntegral ℤ z) : farOmega p 1 0 * z + farOmega p 1 1 ≠ 0 := fun e => by
  have d := det_farOmega p
  obtain ⟨x, rfl⟩ : ∃ x, datum.emb x = z := ⟨-omegaMat (-p.cls) 1 1 / omegaMat (-p.cls) 1 0, by simp only [map_div₀, map_neg, ← farOmega.eq_1]; grind⟩
  obtain ⟨y, rfl⟩ : ∃ y : FldInt, algebraMap _ _ y = x := ⟨⟨x, (isIntegral_algHom_iff datum.emb.toIntAlgHom datum.emb.injective).1 h⟩, rfl⟩
  have f := fits_omega (-p.cls)
  have k : In 1 (fun i => -|p.cls i| - 2) (omegaMat (-p.cls) 1 0 * (omegaMat (-p.cls) 0 0 * algebraMap _ _ (-y) + omegaMat (-p.cls) 0 1 * algebraMap FldInt _ (-1))) :=
    f.c.mul (n := 0) (b := fun i => p.cls i / 2) ((f.a.mul (in_int _)).add (f.b.mul (in_int _))) le_rfl fun i => by have := abs_nonneg (p.cls i); dsimp; omega
  rw [show omegaMat (-p.cls) 1 0 * _ = 1 from Subtype.ext (datum.emb.injective (by simp [← farOmega.eq_1]; linear_combination d - farOmega p 0 0 * e)), In, pow_one] at k
  have := FractionalIdeal.count_mono Fld (datum.aux none) one_ne_zero (FractionalIdeal.one_le.2 k)
  have n (i) : ((datum.aux i).asIdeal : FractionalIdeal (nonZeroDivisors FldInt) Fld) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.2 (datum.aux i).ne_bot
  rw [FractionalIdeal.count_mul _ _ (n _) (auxPow_eq _ ▸ auxAll_ne_zero _), auxPow, FractionalIdeal.count_prod _ _ _ _ fun _ _ => zpow_ne_zero _ (n _)] at this
  classical simp [FractionalIdeal.count_zpow, FractionalIdeal.count_maximal, datum.aux_injective.eq_iff, FractionalIdeal.count_one] at this

theorem onFar_ofLine (p) (A : G → Qbar → X) (B) (h : IsIntegral ℤ z) : onFar p A (ofLine p B z).1 (ofLine p B z).2 = A B z := by
  have n := no_pole p h
  have d := det_farOmega p
  have e : (ofLine p B z).2 * _ = _ := div_mul_cancel₀ _ n
  have k : farOmega p 0 0 ≠ farOmega p 1 0 * (ofLine p B z).2 := by grind
  have s : farShift p (ofLine p B z).2 = 0 := by simp [farShift, k]
  refine congrArg₂ A (by rw [farMat, s]; simp [ofLine]) ?_
  simp only [farDir, s, mul_zero, map_zero]; grind

theorem gaussRoot_spec (p : ℕ) : IsPrimitiveRoot (gaussRoot p) (p ^ p + 1) := (HasEnoughRootsOfUnity.exists_primitiveRoot Qbar _).choose_spec

theorem onFar_root (p : RayPrime) (A : G → Qbar → X) (B) (k : ℕ) :
    onFar p A (ofLine p B (gaussRoot p ^ k)).1 (ofLine p B (gaussRoot p ^ k)).2 = A B (gaussRoot p ^ k) :=
  onFar_ofLine p A B (((gaussRoot_spec p).isIntegral (Nat.succ_pos _)).pow k)

theorem onFar_gaussAt (p) (A : G → Qbar → X) (g k) : onFar p A (gaussAt p g k).1 (gaussAt p g k).2 = A (basis (farLine p g)) (gaussRoot p ^ k) := onFar_root ..

def auxEmb : AuxInt →+* Qbar := datum.emb.comp AuxInt.val.toRingHom

@[simp] theorem auxEmb_int (a) : auxEmb (algebraMap _ _ a) = intEmb a := rfl

theorem exists_fraction (p : RayPrime) (x : AuxInt) : ∃ a u, u ∉ p.asIdeal ∧ auxEmb x = intEmb a / intEmb u ∧ (res p x = 0 ↔ a ∈ p.asIdeal) := by
  obtain ⟨n, a, e⟩ := IsLocalization.Away.surj auxMu x
  have u : auxMu ^ n ∉ p.asIdeal := by simp [p.mem_ideal]
  refine ⟨a, _, u, (eq_div_iff (intEmb_ne_zero u)).2 (by simpa using congrArg auxEmb e), ?_⟩
  rw [p.mem_ideal, ← res_int, ← e]; simp

theorem powers_auxEmb (x) : Powers (IntegralAtPrime W p) (auxEmb x) := by
  obtain ⟨a, u, n, e, -⟩ := exists_fraction p x
  rw [e, div_eq_mul_inv]; exact (powers_intEmb a).mul (powers_intEmb_inv n)

theorem onRow_div {x y} (a : res p x = 0) (b : res p y ≠ 0) : auxEmb y ≠ 0 ∧ OnRow p (auxEmb x / auxEmb y) := by
  obtain ⟨⟨m, u, hu, e, h⟩, n, v, hv, f, k⟩ := And.intro (exists_fraction p x) (exists_fraction p y)
  obtain ⟨t, d⟩ := p.dvd_mul_nu.2 (h.1 a)
  have hn := mt k.2 b
  refine ⟨f ▸ div_ne_zero (intEmb_ne_zero hn) (intEmb_ne_zero hv), t * v, u * n * p.nu, p.ideal.2.mul_notMem (p.ideal.2.mul_notMem hu hn) p.nu_notMem, ?_⟩
  have := intEmb_ne_zero p.nu_notMem
  rw [e, f, ← map_mul, ← mul_assoc, ← d]; simp only [map_mul]; field_simp

variable (W p) in
structure Moves (A : G → Qbar → X) (g B : G) (j : ℕ) (γ γ' : Matrix (Fin 2) (Fin 2) Qbar) : Prop where
  powers (a b) : Powers (IntegralAtPrime W p) (γ a b)
  powers' (a b) : Powers (IntegralAtPrime W p) (γ' a b)
  inv : γ' * γ = 1
  row (z : Qbar) : OnRow p z → ∃ w, OnRow p w ∧ (γ 1 0 * z + γ 1 1) * (w + j) = γ 0 0 * z + γ 0 1 ∧ onFar p A g z = A B (w + j)

theorem Invariant.exists_moves (h : Invariant A) {j : ℕ} (l : B = farLine p g) (r : ((B * ofInt (.upper j) * hop p.leg : G) : Lattices.Lat) = g) :
    ∃ γ γ', Moves W p A g B j γ γ' := by
  obtain ⟨⟨δ, l⟩, γ, r⟩ := And.intro (mk_eq_mk.1 l) (mk_eq_mk.1 r)
  let M := δ.mat.map (algebraMap _ AuxInt) * (omegaMat (-p.cls))⁻¹.1
  have u : IsUnit M.det := by
    rw [Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe, mul_one, ← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_fin_two, δ.det_eq]
    exact IsLocalization.Away.isUnit_of_dvd auxMu δ.det_dvd
  have c : res p (M 0 1 - j * M 1 1) = 0 := by
    have e : ofInt δ * ofAux (omegaMat (-p.cls))⁻¹ = ofInt (.upper j) * (dil p.leg * (sheetMatrix p.cls * ofInt γ) * dil p.leg⁻¹) := by
      rw [map_inv, mul_inv_eq_iff_eq_mul, ← mul_right_inj B, l, ← r]; simp only [hop, mul_assoc]; rfl
    let y := omegaMat p.cls 0 0 * algebraMap _ _ (γ 0 1) + omegaMat p.cls 0 1 * algebraMap _ _ (γ 1 1)
    have a (i) : auxAdele (M i 1) = δ.leg.root * (ofInt δ * ofAux (omegaMat (-p.cls))⁻¹) i 1 := by
      simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Lattices.mul_entry, Matrix.map_apply, map_add, map_mul, auxAdele_int, ofAux_apply, IntMat.coe_apply]; ring
    have b : auxAdele y = γ.leg.root * (sheetMatrix p.cls * ofInt γ) 0 1 := by
      simp only [y, Lattices.mul_entry, map_add, map_mul, auxAdele_int, sheetMatrix, ofAux_apply, IntMat.coe_apply]; ring
    have : (M 0 1 - j * M 1 1) ^ 2 * algebraMap _ _ γ.det = algebraMap _ _ p.gen ^ 2 * y ^ 2 * algebraMap _ _ δ.det := aux_injective <| by
      simp only [map_mul, map_pow, map_sub, map_natCast, auxAdele_int, a, b, e, ← IntMat.val_leg, ← p.val_leg, ← Leg.root_sq]
      generalize sheetMatrix p.cls * ofInt γ = N
      simp only [Lattices.mul_entry]; simp [coe_dil]; ring
    have k : p.residue γ.det ≠ 0 := ne_zero_of_dvd_ne_zero p.residue_mu (map_dvd _ γ.det_dvd)
    simpa [k] using congrArg (res p) this
  refine ⟨M.map auxEmb, M⁻¹.map auxEmb, fun _ _ => powers_auxEmb _, fun _ _ => powers_auxEmb _, by simp [← Matrix.map_mul, M.nonsing_inv_mul u], ?_⟩
  rintro z ⟨m, v, n, e⟩
  have d := (u.map (res p)).ne_zero
  simp only [Matrix.det_fin_two, map_sub, map_mul, map_natCast] at c d
  obtain ⟨o, row⟩ := onRow_div (p := p) (x := (M 0 0 - j * M 1 0) * algebraMap _ _ (p.gen * m) + (M 0 1 - j * M 1 1) * algebraMap _ _ v)
    (y := M 1 0 * algebraMap _ _ (p.gen * m) + M 1 1 * algebraMap _ _ v) (by simp [c])
    (by simpa [← p.mem_ideal, n] using fun z : res p (M 1 1) = 0 => d (by simp_all))
  have q := mul_div_cancel₀ (auxEmb ((M 0 0 - j * M 1 0) * algebraMap _ _ (p.gen * m) + (M 0 1 - j * M 1 1) * algebraMap _ _ v)) o
  generalize auxEmb _ / auxEmb _ = w at q row
  rw [eq_div_iff (intEmb_ne_zero n)] at e
  have rel : (auxEmb (M 1 0) * z + auxEmb (M 1 1)) * (w + j) = auxEmb (M 0 0) * z + auxEmb (M 0 1) := mul_right_cancel₀ (intEmb_ne_zero n) <| by
    simp only [map_add, map_sub, map_mul, auxEmb_int, map_natCast, ← e] at q; linear_combination q
  refine ⟨w, row, rel, ?_⟩
  obtain ⟨d, n, a, b⟩ := farDir_spec p z
  rw [onFar, farMat, ← mul_assoc, ← l, mul_assoc, ← map_mul]
  apply h
  have o (i j) : auxEmb (omegaMat (-p.cls) i j) = farOmega p i j := rfl
  simp [M, Matrix.mul_apply, Matrix.adjugate_fin_two, o] at rel ⊢
  apply mul_right_cancel₀ n
  linear_combination rel + (intEmb (δ 1 0) * (w + j) - intEmb (δ 0 0)) * a + (intEmb (δ 1 1) * (w + j) - intEmb (δ 0 1)) * b

end RankTwoForms.Points.Rows

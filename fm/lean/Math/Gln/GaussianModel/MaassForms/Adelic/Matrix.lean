import Gln.GaussianModel.MaassForms.Adelic.AdeleRing

noncomputable section
namespace Maass.Adelic
open Filter Topology Matrix
open scoped MatrixGroups Pointwise
attribute [-simp] Padic.eq_padicNorm

section
variable {R S : Type} [CommRing R] [CommRing S]

def pairMat : Matrix (Fin 2) (Fin 2) R × Matrix (Fin 2) (Fin 2) S →* Matrix (Fin 2) (Fin 2) (R × S) where
  toFun g := .of fun i j => (g.1 i j, g.2 i j)
  map_one' := by ext i j : 1; obtain rfl | h := eq_or_ne i j <;> simp [*]
  map_mul' _ _ := by ext <;> simp [Matrix.mul_apply]

@[simp] theorem pairMat_apply (g : Matrix (Fin 2) (Fin 2) R × Matrix (Fin 2) (Fin 2) S) (i j) : pairMat g i j = (g.1 i j, g.2 i j) := rfl
@[simp] theorem det_pairMat (g : Matrix (Fin 2) (Fin 2) R × Matrix (Fin 2) (Fin 2) S) : (pairMat g).det = (g.1.det, g.2.det) := by simp [det_fin_two]

def pairGL : GL (Fin 2) R × GL (Fin 2) S →* GL (Fin 2) (R × S) := (Units.map pairMat).comp MulEquiv.prodUnits.symm.toMonoidHom
def pairSL : SL(2, R) × SL(2, S) →* SL(2, R × S) :=
  .mk' (fun g => ⟨pairMat (g.1.1, g.2.1), by simp⟩) fun g h => Subtype.ext (pairMat.map_mul (g.1.1, g.2.1) (h.1.1, h.2.1))

@[simp] theorem coe_pairGL (g : GL (Fin 2) R × GL (Fin 2) S) : (pairGL g).1 = pairMat (g.1.1, g.2.1) := rfl
@[simp] theorem coe_pairSL (g : SL(2, R) × SL(2, S)) : (pairSL g).1 = pairMat (g.1.1, g.2.1) := rfl
theorem pairSL_map (g : SL(2, R × S)) : pairSL (g.map (RingHom.fst R S), g.map (RingHom.snd R S)) = g := rfl

def upper (x : R) : SL(2, R) := ⟨!![1, x; 0, 1], by simp⟩
def lower (x : R) : SL(2, R) := ⟨!![1, 0; x, 1], by simp⟩

@[simp] theorem coe_upper (x : R) : (upper x).1 = !![1, x; 0, 1] := rfl
@[simp] theorem coe_lower (x : R) : (lower x).1 = !![1, 0; x, 1] := rfl
theorem upper_add (x y : R) : upper (x + y) = upper x * upper y := Subtype.ext (by simp [add_comm])
theorem lower_add (x y : R) : lower (x + y) = lower x * lower y := Subtype.ext (by simp)
@[simp] theorem upper_zero : upper (0 : R) = 1 := Subtype.ext one_fin_two.symm
@[simp] theorem lower_zero : lower (0 : R) = 1 := Subtype.ext one_fin_two.symm
@[simp] theorem map_upper (f : R →+* S) (x) : (upper x).map f = upper (f x) := by ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] theorem map_lower (f : R →+* S) (x) : (lower x).map f = lower (f x) := by ext i j; fin_cases i <;> fin_cases j <;> simp

variable [TopologicalSpace R] [TopologicalSpace S]

@[fun_prop] theorem continuous_upper : Continuous (upper (R := R)) := continuous_induced_rng.2 (show Continuous fun x : R => !![1, x; 0, 1] by fun_prop)
@[fun_prop] theorem continuous_lower : Continuous (lower (R := R)) := continuous_induced_rng.2 (show Continuous fun x : R => !![1, 0; x, 1] by fun_prop)
@[fun_prop] theorem continuous_pairMat : Continuous (pairMat (R := R) (S := S)) :=
  continuous_matrix fun i j => (continuous_fst.matrix_elem i j).prodMk (continuous_snd.matrix_elem i j)
@[fun_prop] theorem continuous_pairSL : Continuous (pairSL (R := R) (S := S)) :=
  continuous_induced_rng.2 (continuous_pairMat.comp (continuous_subtype_val.prodMap continuous_subtype_val))
@[fun_prop] theorem continuous_pairGL : Continuous (pairGL (R := R) (S := S)) :=
  Units.continuous_iff.2 ⟨continuous_pairMat.comp (Units.continuous_val.prodMap Units.continuous_val),
    continuous_pairMat.comp (Units.continuous_coe_inv.prodMap Units.continuous_coe_inv)⟩

instance instSecondCountableTopologyMatrixFinOfNatNat [SecondCountableTopology R] : SecondCountableTopology (Matrix (Fin 2) (Fin 2) R) := inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → R))
instance instLocallyCompactSpaceMatrixFinOfNatNat [LocallyCompactSpace R] : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) R) := inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → R))
instance instSecondCountableTopologySpecialLinearGroupFinOfNatNat [SecondCountableTopology R] : SecondCountableTopology SL(2, R) := IsInducing.subtypeVal.secondCountableTopology
instance instSecondCountableTopologyGeneralLinearGroupFinOfNatNat [SecondCountableTopology R] : SecondCountableTopology (GL (Fin 2) R) :=
  have := (MulOpposite.opHomeomorph (M := Matrix (Fin 2) (Fin 2) R)).symm.secondCountableTopology
  Units.isInducing_embedProduct.secondCountableTopology
instance instLocallyCompactSpaceSpecialLinearGroupFinOfNatNatOfIsTopologicalRingOfT1Space [IsTopologicalRing R] [T1Space R] [LocallyCompactSpace R] : LocallyCompactSpace SL(2, R) :=
  Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace
end

variable (ℓ : ℕ) [Fact ℓ.Prime]

def RationalGLUnitDet : Subgroup (GL (Fin 2) ℚ) where
  carrier := {γ | ‖(γ.1.det : ℚ_[ℓ])‖ = 1}
  one_mem' := by simp
  mul_mem' {a b} (h : _ = _) (k : _ = _) := by simp [h, k]
  inv_mem' {a} (h : _ = _) := by simp [h]

def AdelicGLRationalDet : Subgroup (GL (Fin 2) (𝔸 ℓ)) where
  carrier := {g | ∃ q : ℚ, ‖(q : ℚ_[ℓ])‖ = 1 ∧ g.1.det = algebraMap ℚ _ q}
  one_mem' := ⟨1, by simp [-Prod.algebraMap_apply]⟩
  mul_mem' := fun ⟨q, a, b⟩ ⟨r, c, d⟩ => ⟨q * r, by simp [a, c], by rw [Units.val_mul, det_mul, b, d, map_mul]⟩
  inv_mem' {g} := fun ⟨q, a, b⟩ => ⟨q⁻¹, by simp [a], left_inv_eq_right_inv (a := g.1.det) (by rw [← det_mul, g.inv_mul, det_one])
    (by rw [b, ← map_mul, mul_inv_cancel₀ (by rintro rfl; simp at a), map_one])⟩

variable {ℓ}

theorem mem_rationalGLUnitDet {γ} : γ ∈ RationalGLUnitDet ℓ ↔ ‖(γ.1.det : ℚ_[ℓ])‖ = 1 := .rfl
theorem mem_ratUnitDetSubgroup_iff {g} : g ∈ AdelicGLRationalDet ℓ ↔ ∃ q : ℚ, ‖(q : ℚ_[ℓ])‖ = 1 ∧ g.1.det = algebraMap ℚ _ q := .rfl

theorem exists_int {q : ℚ} (a : ‖(q : ℚ_[ℓ])‖ ≤ 1) (b : algebraMap ℚ _ q ∈ Zhat ℓ) : ∃ n : ℤ, q = n := by
  refine ⟨q.num, (Rat.coe_int_num_of_den_eq_one (Nat.eq_one_iff_not_exists_prime_dvd.2 fun p h d => ?_)).symm⟩
  have := Fact.mk h
  have c : ‖(q : ℚ_[p])‖ ≤ 1 := by
    obtain rfl | n := eq_or_ne p ℓ
    exacts [a, mem_box_one.1 b ⟨p, h, n⟩]
  exact (PadicInt.norm_natCast_lt_one_iff.2 d).ne (PadicInt.isUnit_iff.1 (PadicInt.isUnit_den q c))

theorem eventually_eq_zero : ∀ᶠ x : 𝔸 ℓ in 𝓝 0, ∀ q : ℚ, ‖(q : ℚ_[ℓ])‖ ≤ 1 → x = algebraMap ℚ _ q → q = 0 := by
  filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos) ((isOpen_Zhat (ℓ := ℓ)).mem_nhds (zero_mem _))]
  rintro _ ⟨a, b⟩ q h rfl
  obtain ⟨n, rfl⟩ := exists_int h b
  have : |(n : ℝ)| < 1 := by simpa using a
  exact_mod_cast Int.abs_lt_one_iff.1 (mod_cast this)

theorem eventually_det_eq_one : ∀ᶠ g in 𝓝 1, g ∈ AdelicGLRationalDet ℓ → g.1.det = 1 := by
  have : Tendsto (fun g : GL (Fin 2) (𝔸 ℓ) => g.1.det - 1) (𝓝 1) (𝓝 0) := (Units.continuous_val.matrix_det.sub continuous_const).tendsto' _ _ (by simp)
  filter_upwards [this.eventually eventually_eq_zero] with g h ⟨q, a, b⟩
  have := h (q - 1) (by simpa [a, sub_eq_add_neg] using Padic.nonarchimedean (q : ℚ_[ℓ]) (-1)) (by rw [b, map_sub, map_one])
  rw [b, sub_eq_zero.1 this, map_one]

theorem isClosed_ratUnitDetSubgroup : IsClosed (AdelicGLRationalDet ℓ : Set (GL (Fin 2) (𝔸 ℓ))) := isClosed_iff_frequently.2 fun g h => by
  obtain ⟨V, n, k⟩ := exists_nhds_split_inv (eventually_det_eq_one (ℓ := ℓ))
  have h := h.and_eventually ((continuous_mul_const g⁻¹).tendsto' g 1 (by simp) n)
  obtain ⟨a, m, v⟩ := h.exists
  have : (g / a).1.det = 1 := tendsto_nhds_unique_of_frequently_eq ((Units.continuous_val.comp (continuous_div_right' a)).matrix_det.tendsto g)
    tendsto_const_nhds (h.mono fun b h => by have := k _ h.2 _ v; rw [mul_div_mul_right_eq_div] at this; exact this (div_mem h.1 m))
  simpa using mul_mem (show g / a ∈ AdelicGLRationalDet ℓ from ⟨1, by simp, by rw [this, map_one]⟩) m

instance : LocallyCompactSpace (AdelicGLRationalDet ℓ) := isClosed_ratUnitDetSubgroup.locallyCompactSpace
instance : SecondCountableTopology (AdelicGLRationalDet ℓ) := IsInducing.subtypeVal.secondCountableTopology

instance : (AdelicGLRationalDet ℓ).Normal := ⟨fun g ⟨q, a, b⟩ h => ⟨q, a, (det_units_conj h g.1).trans b⟩⟩

def slToAdelicGL : SL(2, 𝔸 ℓ) →* AdelicGLRationalDet ℓ := SpecialLinearGroup.toGL.codRestrict _ fun g => ⟨1, by simp [-Prod.algebraMap_apply]⟩
def rationalAdelicGL : GL (Fin 2) ℚ →* GL (Fin 2) (𝔸 ℓ) := GeneralLinearGroup.map (algebraMap ℚ _)
def realGL : GL (Fin 2) ℝ →* GL (Fin 2) (𝔸 ℓ) := pairGL.comp (.inl _ _)
def finiteAdelicGL : GL (Fin 2) (Af ℓ) →* GL (Fin 2) (𝔸 ℓ) := pairGL.comp (.inr _ _)
def rationalToAdelicGL : RationalGLUnitDet ℓ →* AdelicGLRationalDet ℓ := (rationalAdelicGL.comp (RationalGLUnitDet ℓ).subtype).codRestrict _ fun γ => ⟨_, γ.2, (RingHom.map_det _ _).symm⟩

@[simp] theorem coe_slToAdelicGL (g : SL(2, 𝔸 ℓ)) : (slToAdelicGL g).1.1 = g.1 := rfl
@[simp] theorem coe_rationalAdelicGL (γ) : (rationalAdelicGL γ).1 = γ.1.map (algebraMap ℚ (𝔸 ℓ)) := rfl
@[simp] theorem coe_rationalToAdelicGL (γ : RationalGLUnitDet ℓ) : (rationalToAdelicGL γ).1 = rationalAdelicGL γ.1 := rfl
@[simp] theorem coe_realGL (g) : (realGL (ℓ := ℓ) g).1 = pairMat (g.1, 1) := rfl
@[simp] theorem coe_finiteAdelicGL (g : GL (Fin 2) (Af ℓ)) : (finiteAdelicGL g).1 = pairMat (1, g.1) := rfl

def slToRationalGL : SL(2, ℚ) →* RationalGLUnitDet ℓ := SpecialLinearGroup.toGL.codRestrict _ fun g => by simp [mem_rationalGLUnitDet]
def intSLToRationalGL : SL(2, ℤ) →* RationalGLUnitDet ℓ := slToRationalGL.comp (SpecialLinearGroup.map (Int.castRingHom ℚ))
def RationalGLUnitDet.mk (γ : Matrix (Fin 2) (Fin 2) ℚ) (h : ‖(γ.det : ℚ_[ℓ])‖ = 1) : RationalGLUnitDet ℓ := ⟨.mkOfDetNeZero γ (fun e => by simp [e] at h), h⟩

@[simp] theorem coe_slToRationalGL (γ) : (slToRationalGL (ℓ := ℓ) γ).1.1 = γ.1 := rfl
@[simp] theorem coe_intSLToRationalGL (γ) : (intSLToRationalGL (ℓ := ℓ) γ).1.1 = γ.1.map Int.cast := rfl
@[simp] theorem RationalGLUnitDet.coe_mk (γ h) : (RationalGLUnitDet.mk (ℓ := ℓ) γ h).1.1 = γ := rfl

variable (ℓ) in
def stab (n : ℤ) : Subgroup (RationalGLUnitDet ℓ) where
  carrier := {γ | ‖(γ.1 0 0 : ℚ_[ℓ])‖ ≤ 1 ∧ ‖(ℓ ^ n * γ.1 0 1 : ℚ_[ℓ])‖ ≤ 1 ∧ ‖(γ.1 1 0 / ℓ ^ n : ℚ_[ℓ])‖ ≤ 1 ∧ ‖(γ.1 1 1 : ℚ_[ℓ])‖ ≤ 1}
  one_mem' := by simp
  mul_mem' := fun ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ => by
    have z : (ℓ ^ n : ℚ_[ℓ]) ≠ 0 := zpow_ne_zero _ (NeZero.ne _)
    have k {x y z w t : ℚ_[ℓ]} (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) (c : ‖z‖ ≤ 1) (d : ‖w‖ ≤ 1) (e : t = x * y + z * w) : ‖t‖ ≤ 1 :=
      e ▸ (PadicInt.subring ℓ).add_mem (mul_mem (s := PadicInt.subring ℓ) a b) (mul_mem (s := PadicInt.subring ℓ) c d)
    refine ⟨k a a' b c' ?_, k a b' b d' ?_, k c a' d c' ?_, k c b' d d' ?_⟩ <;> simp [Matrix.mul_apply] <;> field_simp
  inv_mem' {γ} h := by
    have := mem_rationalGLUnitDet.1 γ.2
    simp_all [inv_def, adjugate_fin_two]

end Maass.Adelic

import Gln.GaussianModel.MaassForms.Adelic.Unipotent
import Gln.GaussianModel.MaassForms.Curve.Group

noncomputable section
namespace Maass.Adelic
open Filter Topology Matrix MeasureTheory
open scoped MatrixGroups Pointwise
variable (ℓ : ℕ) [Fact ℓ.Prime]

def Bare : Type := AdelicGLRationalDet ℓ ⧸ (Subgroup.center (GL (Fin 2) (𝔸 ℓ))).subgroupOf (AdelicGLRationalDet ℓ)
deriving Group, TopologicalSpace, IsTopologicalGroup

instance : LocallyCompactSpace (Bare ℓ) := QuotientGroup.instLocallyCompactSpace _
instance : SecondCountableTopology (Bare ℓ) := QuotientGroup.instSecondCountableTopology _
instance : T3Space (Bare ℓ) := QuotientGroup.instT3Space _ (hN := by
  have := Set.isClosed_centralizer (Set.univ : Set (GL (Fin 2) (𝔸 ℓ)))
  rw [Set.centralizer_univ] at this; exact this.preimage continuous_subtype_val)
instance : MeasurableSpace (Bare ℓ) := borel _
instance : BorelSpace (Bare ℓ) := ⟨rfl⟩

def Bare.mk : AdelicGLRationalDet ℓ →* Bare ℓ := QuotientGroup.mk' _

instance : (Measure.haar : Measure (Bare ℓ)).IsMulRightInvariant := ⟨fun g => by
  have : Measure.modularCharacter (g ^ 2) = 1 := by
    obtain ⟨g, rfl⟩ : ∃ h, Bare.mk ℓ h = g := QuotientGroup.mk_surjective g
    obtain ⟨s, e⟩ := exists_sq_eq g.1
    rw [← character_eq_one (Measure.modularCharacter.comp ((Bare.mk ℓ).comp slToAdelicGL)) s, ← map_pow]
    refine congrArg Measure.modularCharacter (show Bare.mk ℓ (slToAdelicGL s) = Bare.mk ℓ (g ^ 2) from QuotientGroup.eq.2 ?_).symm
    refine GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.2 ⟨g.1.1.det, ?_⟩
    exact ((Units.inv_mul_eq_iff_eq_mul (slToAdelicGL s).1).2 (e.trans (smul_eq_mul_diagonal ..))).symm
  rw [map_pow, pow_eq_one_iff_of_nonneg zero_le two_ne_zero] at this
  rw [Measure.map_right_mul_eq_modularCharacterFun_smul, show Measure.modularCharacterFun g = 1 from this, one_smul]⟩

theorem exists_haar (Λ : Subgroup (Bare ℓ)) : ∃ μ : Measure (Bare ℓ), μ.IsHaarMeasure ∧ μ.IsMulRightInvariant ∧
    ∀ s, Countable Λ → IsFundamentalDomain Λ.op s μ → μ s ≠ ⊤ → μ s = 2⁻¹ := by
  by_cases h : ∃ s : Set (Bare ℓ), Countable Λ ∧ IsFundamentalDomain Λ.op s .haar ∧ Measure.haar s ≠ ⊤
  · obtain ⟨s, _, f, t⟩ := h
    have z := f.measure_ne_zero (NeZero.ne _)
    have n : 2⁻¹ / Measure.haar s ≠ 0 := by simpa
    refine ⟨(2⁻¹ / Measure.haar s) • .haar, .smul _ n (by finiteness), inferInstance, fun s' _ f' _ => ?_⟩
    rw [Measure.smul_apply, (f'.mono (Measure.absolutelyContinuous_smul n)).measure_eq f, smul_eq_mul, ENNReal.div_mul_cancel z t]
  · exact ⟨.haar, inferInstance, inferInstance, fun s a b c => (h ⟨s, a, b, c⟩).elim⟩

def 𝔾 : HaarGroup :=
  have h := exists_haar ℓ ((stab ℓ 0).map ((Bare.mk ℓ).comp rationalToAdelicGL))
  { carrier := Bare ℓ, measure := ⟨h.choose⟩, borel := ⟨rfl⟩, haar := h.choose_spec.1, right := h.choose_spec.2.1 }

abbrev G : Type := 𝔾 ℓ

variable {ℓ}

def cls : AdelicGLRationalDet ℓ →* G ℓ := QuotientGroup.mk' _
theorem isOpenQuotientMap_cls : IsOpenQuotientMap (cls (ℓ := ℓ)) := QuotientGroup.isOpenQuotientMap_mk
theorem cls_surjective : Function.Surjective (cls (ℓ := ℓ)) := isOpenQuotientMap_cls.surjective
@[fun_prop] theorem continuous_cls : Continuous (cls (ℓ := ℓ)) := isOpenQuotientMap_cls.continuous

theorem cls_eq_cls {g h : AdelicGLRationalDet ℓ} : cls g = cls h ↔ ∃ z : 𝔸 ℓ, h.1.1 = z • g.1.1 := by
  refine QuotientGroup.eq.trans (GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.trans (exists_congr fun z => ?_))
  rw [eq_comm]; exact (Units.inv_mul_eq_iff_eq_mul g.1).trans (by rw [smul_eq_mul_diagonal]; rfl)

def ofSL : SL(2, 𝔸 ℓ) →* G ℓ := cls.comp slToAdelicGL
def real : SL(2, ℝ) →* G ℓ := ofSL.comp (pairSL.comp (.inl _ _))
def fin : SL(2, Af ℓ) →* G ℓ := ofSL.comp (pairSL.comp (.inr _ _))
def rat : RationalGLUnitDet ℓ →* G ℓ := cls.comp rationalToAdelicGL
theorem real_mul_fin (r) (u : SL(2, Af ℓ)) : real r * fin u = ofSL (pairSL (r, u)) := by simp [real, fin, ← map_mul]
theorem commute_real_fin (r) (u : SL(2, Af ℓ)) : Commute (real r) (fin u) := ((MonoidHom.commute_inl_inr r u).map pairSL).map ofSL

@[fun_prop] theorem continuous_ofSpecialLinear : Continuous (ofSL (ℓ := ℓ)) := continuous_cls.comp (SpecialLinearGroup.continuous_toGL.subtype_mk _)
@[fun_prop] theorem continuous_real : Continuous (real (ℓ := ℓ)) := continuous_ofSpecialLinear.comp (continuous_pairSL.comp (.prodMk_left 1))
@[fun_prop] theorem continuous_fin : Continuous (fin (ℓ := ℓ)) := continuous_ofSpecialLinear.comp (continuous_pairSL.comp (.prodMk_right 1))

open Classical in
def finPart (γ : Matrix (Fin 2) (Fin 2) ℚ) : G ℓ :=
  if h : ∃ g : AdelicGLRationalDet ℓ, g.1.1 = pairMat (√(γ.det : ℚ) • 1, γ.map (algebraMap ℚ _)) then cls h.choose else 1

def conj : GL (Fin 2) (𝔸 ℓ) →* MulAut (G ℓ) :=
  letI : MulDistribMulAction (GL (Fin 2) (𝔸 ℓ)) (G ℓ) :=
    let f (h : GL (Fin 2) (𝔸 ℓ)) : G ℓ →* G ℓ := QuotientGroup.map _ _ (MulAut.conjNormal h).toMonoidHom fun g m =>
      Subgroup.Normal.conj_mem (H := Subgroup.center _) inferInstance _ m h
    { smul h := f h
      one_smul := cls_surjective.forall.2 fun g => congrArg cls (by simp)
      mul_smul a b := cls_surjective.forall.2 fun g => congrArg cls (by simp)
      smul_mul h := (f h).map_mul
      smul_one h := (f h).map_one }
  MulDistribMulAction.toMulAut _ _

theorem conj_cls (h) (g : AdelicGLRationalDet ℓ) : conj h (cls g) = cls (MulAut.conjNormal h g) := rfl
theorem conj_coe (h : AdelicGLRationalDet ℓ) (g : G ℓ) : conj h.1 g = cls h * g * (cls h)⁻¹ := by obtain ⟨g, rfl⟩ := cls_surjective g; rfl

@[fun_prop] theorem continuous_conj : Continuous fun p : GL (Fin 2) (𝔸 ℓ) × G ℓ => conj p.1 p.2 :=
  (IsOpenQuotientMap.id.prodMap isOpenQuotientMap_cls).continuous_comp_iff.1 <| continuous_cls.comp <|
    Continuous.subtype_mk (f := fun p : GL (Fin 2) (𝔸 ℓ) × AdelicGLRationalDet ℓ => p.1 * p.2 * p.1⁻¹) (by fun_prop) _

variable (ℓ)

def Γ : Subgroup (G ℓ) := rat.range
def Γv (n : ℤ) : Subgroup (G ℓ) := (stab ℓ n).map rat
def Γe : Subgroup (G ℓ) := (stab ℓ 0 ⊓ stab ℓ 1).map rat

theorem volume_domain {s : Set (G ℓ)} (c : Countable (Γv ℓ 0)) (f : IsFundamentalDomain (Γv ℓ 0).op s) (t : volume s ≠ ⊤) : volume s = 2⁻¹ :=
  (exists_haar ℓ ((stab ℓ 0).map ((Bare.mk ℓ).comp rationalToAdelicGL))).choose_spec.2.2 s c f t

def order (B C : ℕ) : Submonoid (Matrix (Fin 2) (Fin 2) (Af ℓ)) where
  carrier := {g | g 0 0 ∈ Zhat ℓ ∧ g 0 1 ∈ box ℓ B ∧ g 1 0 ∈ box ℓ C ∧ g 1 1 ∈ Zhat ℓ}
  one_mem' := by simp
  mul_mem' := fun ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ => by
    simp only [Set.mem_ofPred_eq, Matrix.mul_apply, Fin.sum_univ_two]
    exact ⟨add_mem (mul_mem a a') (mul_mem (box_le_Zhat b) (box_le_Zhat c')), add_mem (Zhat_mul a b') (mul_Zhat b d'),
      add_mem (mul_Zhat c a') (Zhat_mul d c'), add_mem (mul_mem (box_le_Zhat c) (box_le_Zhat b')) (mul_mem d d')⟩

def DiagonalModLevelUnits (M : ℕ) : Subgroup (GL (Fin 2) (Af ℓ)) := (order ℓ M M).units

def level (B C : ℕ) : Subgroup (G ℓ) := ((order ℓ B C).units.comap SpecialLinearGroup.toGL).map fin

abbrev U (M : ℕ) : Subgroup (G ℓ) := level ℓ M M

def principal (M : ℕ) : Subgroup SL(2, Af ℓ) where
  carrier := {g | ∀ i j, (g.1 - 1) i j ∈ box ℓ M}
  one_mem' := by simp
  mul_mem' {g h} a b i j := by
    rw [show (g * h).1 - 1 = (g.1 - 1) * (h.1 - 1) + (g.1 - 1) + (h.1 - 1) by change g.1 * h.1 - 1 = _; noncomm_ring]
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply]
    exact add_mem (add_mem (sum_mem fun k _ => mul_Zhat (a i k) (box_le_Zhat (b k j))) (a i j)) (b i j)
  inv_mem' {g} a := by simp_all [Fin.forall_fin_two, adjugate_fin_two]

def V (M : ℕ) : Subgroup (G ℓ) := (principal ℓ M).map fin

def hecke (M p : ℕ) : Option (Fin p) → G ℓ
  | some b => finPart !![p, M * ℓ * b.1; 0, 1]
  | none => finPart !![1, 0; 0, p]

def heckeSet (M p : ℕ) : Set (G ℓ) := DoubleCoset.doubleCoset (finPart !![1, 0; 0, p]) (U ℓ M) (U ℓ M)

variable {ℓ}

structure OfLevel (M : ℕ) (φ : G ℓ → ℝ) : Prop where
  mul_right : ∀ u ∈ U ℓ M, ∀ g, φ (g * u) = φ g
  conj : ∀ h ∈ DiagonalModLevelUnits ℓ M, ∀ g, φ (conj (finiteAdelicGL h) g) = φ g

structure Smooth (φ : G ℓ → ℝ) : Prop where
  continuous : Continuous φ
  compact : HasCompactSupport φ
  invariant : ∀ᶠ u in 𝓝 1, ∀ g, φ (g * fin u) = φ g
  smooth (g) : ∃ F : (Fin 2 → Fin 2 → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ r, φ (g * real r) = F r

end Maass.Adelic

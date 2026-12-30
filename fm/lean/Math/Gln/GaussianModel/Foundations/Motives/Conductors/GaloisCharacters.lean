import Gln.GaussianModel.Foundations.Motives.Arithmetic.FrobeniusInertia

noncomputable section
namespace GaussianFoundations.Motives.Conductors
open NumberField Filter Topology Set MulAction
open scoped Pointwise
variable {p : ℕ} {U : Subgroup GalQ}

def IsChar (f : GalQ → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (π : GalQ →* Matrix ι ι ℂ), IsOpen (π.ker : Set GalQ) ∧ ∀ g, f g = (π g).trace

theorem isChar_fixed (o : IsOpen (U : Set GalQ)) : IsChar fun g => (fixedBy (GalQ ⧸ U) g).ncard := by
  classical
  have := U.quotient_finite_of_isOpen o
  let _ := Fintype.ofFinite (GalQ ⧸ U)
  have : U.FiniteIndex := U.finiteIndex_of_finite_quotient
  refine ⟨GalQ ⧸ U, inferInstance, inferInstance, Matrix.permMatrixHom.comp (toPermHom ..), Subgroup.isOpen_mono (H₁ := U.normalCore) (fun g m => ?_)
    (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.normalCore_isClosed (U.isClosed_of_isOpen o))), fun g => ?_⟩
  · rw [U.normalCore_eq_ker] at m; exact (congrArg Matrix.permMatrixHom m).trans (MonoidHom.map_one _)
  · refine .trans ?_ (Matrix.trace_permutation _).symm
    beta_reduce; rw [← fixedBy_inv]; rfl

theorem isChar_hom (χ : GalQ →* ℂ) (o : IsOpen (χ.ker : Set GalQ)) : IsChar χ :=
  ⟨Unit, inferInstance, inferInstance, (Matrix.scalar Unit).toMonoidHom.comp χ, Subgroup.isOpen_mono (fun g => by simp +contextual) o, by simp⟩

theorem exists_cyclotomic (m : ℕ) [NeZero m] : ∃ c : GalQ →* (ZMod m)ˣ, IsOpen (c.ker : Set GalQ) ∧
    ∀ p : ℕ, p.Prime → p.Coprime m → inertia p ≤ c.ker ∧ ∀ σ, IsFrobenius p σ → (c σ).1 = p := by
  obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qbar m
  have key {σ : GalQ} {n : ℕ} : (h.autToPow ℚ σ).1 = n ↔ (h.autToPow ℚ σ).1.val ≡ n [MOD m] := by simp [← ZMod.natCast_eq_natCast_iff]
  have pow {R : Type} [CommRing R] {ζ : R} (h : IsPrimitiveRoot ζ m) {i j : ℕ} : ζ ^ i = ζ ^ j → i ≡ j [MOD m] :=
    fun e => h.eq_orderOf ▸ (h.isOfFinOrder (NeZero.ne m)).pow_eq_pow_iff_modEq.1 e
  have o : IsOpen ((h.autToPow ℚ).ker : Set GalQ) := Subgroup.isOpen_mono (H₁ := stabilizer GalQ ζ)
    (fun σ e => Units.ext (by simpa using (key (σ := σ) (n := 1)).2 (pow h (by simpa using e)))) (GalQ.isOpen_apply ζ ζ)
  refine ⟨_, o, fun p hp c => ?_⟩
  suffices ∀ (σ : GalQ) (n : ℕ) (𝔭 : Ideal (𝓞 Qbar)), 𝔭.IsPrime → (p : 𝓞 Qbar) ∈ 𝔭 → (∀ x, σ • x - x ^ n ∈ 𝔭) → (h.autToPow ℚ σ).1 = n from
    ⟨(inertia_le (Subgroup.isClosed_of_isOpen _ o)).2 fun σ ⟨𝔭, i, k, e⟩ => Units.ext (by simpa using this σ 1 𝔭 i k (by simpa)),
      fun σ ⟨𝔭, i, k, e⟩ => this σ p 𝔭 i k e⟩
  intro σ n 𝔭 _ k e
  have : CharP (𝓞 Qbar ⧸ 𝔭) p := (CharP.charP_iff_prime_eq_zero hp).2 (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 k)
  have : NeZero (m : 𝓞 Qbar ⧸ 𝔭) := NeZero.of_not_dvd _ (hp.coprime_iff_not_dvd.1 c)
  refine key.2 (pow (ζ := Ideal.Quotient.mk 𝔭 h.toInteger) (Polynomial.isRoot_cyclotomic_iff.1 (by
    simpa only [Polynomial.map_cyclotomic] using (h.toInteger_isPrimitiveRoot.isRoot_cyclotomic (NeZero.pos m)).map (f := Ideal.Quotient.mk 𝔭))) ?_)
  rw [← map_pow, ← map_pow, ← Ideal.Quotient.eq.2 (e _)]
  exact congrArg _ (RingOfIntegers.ext (h.autToPow_spec ℚ σ))

theorem exists_fixed (o : IsOpen (U : Set GalQ)) : ∃ F : IntermediateField ℚ Qbar, NumberField F ∧ F.fixingSubgroup = U := by
  have e : (IntermediateField.fixedField U).fixingSubgroup = U := InfiniteGalois.fixingSubgroup_fixedField ⟨U, U.isClosed_of_isOpen o⟩
  have := (InfiniteGalois.isOpen_iff_finite (IntermediateField.fixedField U)).1 (by rwa [e])
  exact ⟨_, {}, e⟩

theorem exists_mod_inertia {A : Set GalQ} (c : IsCompact A) {x : GalQ}
    (h : ∀ U : Subgroup GalQ, U.Normal → IsOpen (U : Set GalQ) → inertia p ≤ U → ∃ a ∈ A, a⁻¹ * x ∈ U) : ∃ a ∈ A, a⁻¹ * x ∈ inertia p := by
  suffices x ∈ A * (inertia p : Set GalQ) by obtain ⟨a, m, i, k, rfl⟩ := this; exact ⟨a, m, by simpa⟩
  by_contra n
  obtain ⟨E, _, g, s⟩ := GalQ.exists_field
    (((c.mul (isClosed_inertia p).isCompact).isClosed.preimage (continuous_const_mul x)).compl_mem_nhds (x := 1) (by simpa using n))
  have := (InfiniteGalois.normal_iff_isGalois E).2 g
  obtain ⟨a, m, k⟩ := h (inertia p ⊔ E.fixingSubgroup) inferInstance (Subgroup.isOpen_mono le_sup_right E.fixingSubgroup_isOpen) le_sup_left
  obtain ⟨i, k, u, l, e⟩ := Subgroup.mem_sup_of_normal_right.1 k
  exact s (inv_mem l : u⁻¹ ∈ E.fixingSubgroup) ⟨a, m, i, k, by simp [eq_mul_inv_iff_mul_eq, mul_assoc, e]⟩

theorem exists_test (hp : p.Prime) [U.Normal] (o : IsOpen (U : Set GalQ)) (le : inertia p ≤ U) {σ} (h : IsFrobenius p σ) :
    ∃ (m : ℕ) (_ : NeZero m) (V : Subgroup GalQ), p.Coprime m ∧ IsOpen (V : Set GalQ) ∧ inertia p ≤ V ∧ σ ∈ V ∧ ∀ g (j : ℕ),
      ((exists_cyclotomic m).choose g).1 = p ^ j → (fixedBy (GalQ ⧸ V) g).Nonempty →
        (fixedBy (GalQ ⧸ V) g).ncard ≤ (fixedBy (GalQ ⧸ V) (σ ^ j)).ncard ∧ ∃ x, (x * σ ^ j * x⁻¹)⁻¹ * g ∈ U := by
  have := U.quotient_finite_of_isOpen o
  have n := U.index_ne_zero_of_finite
  have l := Nat.one_lt_pow n hp.one_lt
  have : NeZero (p ^ U.index - 1) := ⟨by omega⟩
  have cop : p.Coprime (p ^ U.index - 1) := .coprime_dvd_left (dvd_pow_self p n) ((Nat.coprime_self_sub_right l.le).2 (by simp))
  refine ⟨_, this, ?_⟩
  obtain ⟨oc, k⟩ := (exists_cyclotomic (p ^ U.index - 1)).choose_spec
  generalize (exists_cyclotomic (p ^ U.index - 1)).choose = c at *
  obtain ⟨i, k⟩ := k p hp cop
  let f := (QuotientGroup.mk' U).prod c
  let V := (Subgroup.zpowers (f σ)).comap f
  have sub : U ⊓ c.ker ≤ V := le_trans (by simp [f, MonoidHom.ker_prod]) (Subgroup.ker_le_comap ..)
  have oV := Subgroup.isOpen_mono sub (o.inter oc)
  have mem : σ ∈ V := Subgroup.mem_zpowers _
  have inj {g} (m : g ∈ V) (e : c g = 1) : f g = 1 := by
    obtain ⟨j, m⟩ := (isOfFinOrder_of_finite (f σ)).mem_powers_iff_mem_zpowers.2 m
    have d : p ^ U.index - 1 ∣ p ^ j - 1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos)).1
      ((ZMod.natCast_eq_natCast_iff ..).1 (by simpa [f, e, k σ h] using congrArg (·.2.1) m.symm))
    rw [Nat.dvd_iff_mod_eq_zero, Nat.pow_sub_one_mod_pow_sub_one] at d
    obtain ⟨j, rfl⟩ : U.index ∣ j := Nat.dvd_of_mod_eq_zero (by_contra fun n => by have := Nat.one_lt_pow n hp.one_lt; omega)
    refine Prod.ext (m ▸ (QuotientGroup.eq_one_iff (σ ^ (U.index * j))).2 ?_) e
    exact pow_mul' σ .. ▸ U.pow_index_mem _
  refine ⟨V, cop, oV, (le_inf le i).trans sub, mem, fun g j e ⟨x, fix⟩ => ?_⟩
  have fixed {g x : GalQ} : (x : GalQ ⧸ V) ∈ fixedBy _ g ↔ x⁻¹ * (g * x) ∈ V := eq_comm.trans QuotientGroup.eq
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  replace e : c g = c σ ^ j := Units.ext (by simp [e, k σ h])
  have eq : f g = f (x * σ ^ j * x⁻¹) := by
    simpa [inv_mul_eq_iff_eq_mul, eq_mul_inv_iff_mul_eq] using inj (mul_mem (inv_mem (pow_mem mem j)) (fixed.1 fix)) (by simp [e])
  have := V.quotient_finite_of_isOpen oV
  refine ⟨ncard_le_ncard_of_injOn (x⁻¹ • ·) (QuotientGroup.mk_surjective.forall.2 fun y m => (fixed (x := x⁻¹ * y)).2 ?_) (MulAction.injective _).injOn,
    x, QuotientGroup.eq.1 (congrArg (·.1) eq.symm)⟩
  simpa [V, eq, mul_assoc] using fixed.1 m

end GaussianFoundations.Motives.Conductors

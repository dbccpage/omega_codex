import Gln.GaussianModel.QuaternionForms.ModularCurves.QSeries.Expansion

noncomputable section
namespace QuaternionForms.Modular
open HahnSeries UpperHalfPlane MulAction
open scoped Manifold MatrixGroups

def holomorphic : Subalgebra ℂ (ℍ → ℂ) where
  carrier := {f | MDiff f}
  mul_mem' := MDifferentiable.mul
  add_mem' := MDifferentiable.add
  algebraMap_mem' _ := mdifferentiable_const

instance : NoZeroDivisors holomorphic :=
  ⟨fun {f g} e => ((UpperHalfPlane.mul_eq_zero_iff f.2 g.2).1 (congrArg Subtype.val e)).imp Subtype.ext Subtype.ext⟩

instance : IsDomain holomorphic := NoZeroDivisors.to_isDomain _

structure IsModular (f : ℍ → ℂ) : Prop where
  holo : MDiff f
  finite : (Set.range fun (γ : SL(2, ℤ)) τ => f (γ • τ)).Finite
  moderate (γ : SL(2, ℤ)) : Moderate fun τ => f (γ • τ)

theorem mdiff_smul {f : ℍ → ℂ} (h : MDiff f) (γ : SL(2, ℤ)) : MDiff fun τ : ℍ => f (γ • τ) :=
  h.comp (mdifferentiable_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ γ) (by simp))

def modular : Subalgebra ℂ (ℍ → ℂ) where
  carrier := {f | IsModular f}
  mul_mem' h k := ⟨h.holo.mul k.holo, (h.finite.mul k.finite).subset (Set.range_subset_iff.2 fun γ => ⟨_, ⟨γ, rfl⟩, _, ⟨γ, rfl⟩, rfl⟩),
    fun γ => (h.moderate γ).mul (k.moderate γ)⟩
  add_mem' h k := ⟨h.holo.add k.holo, (h.finite.add k.finite).subset (Set.range_subset_iff.2 fun γ => ⟨_, ⟨γ, rfl⟩, _, ⟨γ, rfl⟩, rfl⟩),
    fun γ => (h.moderate γ).add (k.moderate γ)⟩
  algebraMap_mem' c := ⟨mdifferentiable_const, Set.finite_range_const (c := fun _ => c), fun _ => (expands_C c).moderate⟩

def Fn : Type := modular
deriving CommRing, Algebra ℂ

namespace Fn

instance : FunLike Fn ℍ ℂ := ⟨Subtype.val, Subtype.val_injective⟩

def mk (f : ℍ → ℂ) (h : IsModular f) : Fn := ⟨f, h⟩

variable {f g : Fn} {γ : SL(2, ℤ)} {τ : ℍ} {c : ℂ}

theorem isModular (f : Fn) : IsModular f := Subtype.prop f
@[ext] theorem ext (h : ∀ τ, f τ = g τ) : f = g := DFunLike.ext _ _ h
@[simp] theorem coe_mk (f h) : ⇑(mk f h) = f := rfl
@[simp] theorem coe_add : ⇑(f + g) = ⇑f + ⇑g := rfl
@[simp] theorem coe_sub : ⇑(f - g) = ⇑f - ⇑g := rfl
@[simp] theorem coe_mul : ⇑(f * g) = ⇑f * ⇑g := rfl
@[simp] theorem coe_pow (n : ℕ) : ⇑(f ^ n) = ⇑f ^ n := rfl
@[simp] theorem coe_zero : ⇑(0 : Fn) = 0 := rfl
@[simp] theorem coe_one : ⇑(1 : Fn) = 1 := rfl
@[simp] theorem coe_smul : ⇑(c • f) = c • ⇑f := rfl
@[simp] theorem algebraMap_apply : algebraMap ℂ Fn c τ = c := rfl

instance : SMul SL(2, ℤ) Fn := ⟨fun γ f => mk (fun τ => f (γ⁻¹ • τ)) ⟨mdiff_smul f.isModular.holo _,
  f.isModular.finite.subset (Set.range_subset_iff.2 fun δ => ⟨γ⁻¹ * δ, by simp only [mul_smul]⟩),
  fun δ => by simpa only [mul_smul] using f.isModular.moderate (γ⁻¹ * δ)⟩⟩

theorem smul_apply : (γ • f) τ = f (γ⁻¹ • τ) := rfl

instance : MulSemiringAction SL(2, ℤ) Fn where
  one_smul _ := ext fun _ => by rw [smul_apply, inv_one, one_smul]
  mul_smul _ _ _ := ext fun _ => by simp only [smul_apply, mul_inv_rev, mul_smul]
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

instance : SMulCommClass SL(2, ℤ) ℂ Fn := ⟨fun _ _ _ => rfl⟩

theorem finite_orbit (f : Fn) : (orbit SL(2, ℤ) f).Finite :=
  (f.isModular.finite.preimage DFunLike.coe_injective.injOn).subset (Set.range_subset_iff.2 fun γ => ⟨γ⁻¹, rfl⟩)

instance (f : Fn) : (stabilizer SL(2, ℤ) f).FiniteIndex :=
  ⟨by rw [index_stabilizer]; exact Set.ncard_ne_zero_of_mem (mem_orbit_self f) f.finite_orbit⟩

theorem shift_smul {h : ℕ} : ModularGroup.T ^ h • f = f ↔ ∀ τ, f ((h : ℝ) +ᵥ τ) = f τ := by
  rw [eq_comm, ← inv_smul_eq_iff, Fn.ext_iff]
  simp only [smul_apply, inv_inv, ← zpow_natCast, modular_T_zpow_smul, Int.cast_natCast]

theorem exists_period (f : Fn) : ∃ h > 0, ∀ γ : SL(2, ℤ), ModularGroup.T ^ h • γ • f = γ • f :=
  ⟨(stabilizer SL(2, ℤ) f).normalCore.index, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, fun γ => by
    simpa only [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, inv_inv] using (stabilizer SL(2, ℤ) f).normalCore.pow_index_mem ModularGroup.T γ⁻¹⟩

theorem exists_expands (f : Fn) : ∃ F, Expands f F := by
  obtain ⟨h, p, e⟩ := f.exists_period
  exact Modular.exists_expands p f.isModular.holo (shift_smul.1 (by simpa using e 1)) (by simpa only [one_smul] using f.isModular.moderate 1)

end Fn

def ex : Fn →+* Ser := .mk'
  { toFun f := f.exists_expands.choose
    map_one' := (Fn.exists_expands 1).choose_spec.unique (expands_C 1)
    map_mul' f g := (f * g).exists_expands.choose_spec.unique (f.exists_expands.choose_spec.mul g.exists_expands.choose_spec) }
  fun f g => (f + g).exists_expands.choose_spec.unique (f.exists_expands.choose_spec.add g.exists_expands.choose_spec)

theorem Fn.expands (f : Fn) : Expands f (ex f) := f.exists_expands.choose_spec

theorem ex_injective : Function.Injective ex := fun f g e => DFunLike.coe_injective (f.expands.eq (e ▸ g.expands))

@[simp] theorem ex_eq_zero {f : Fn} : ex f = 0 ↔ f = 0 := map_eq_zero_iff _ ex_injective

instance : IsDomain Fn := ex_injective.isDomain

theorem ex_algebraMap (c : ℂ) : ex (algebraMap ℂ Fn c) = C c := (Fn.expands _).unique (expands_C c)

theorem ex_smul (c : ℂ) (f : Fn) : ex (c • f) = C c * ex f := by rw [Algebra.smul_def, map_mul, ex_algebraMap]

theorem ex_aeval (f : Fn) (Q : Polynomial ℂ) : ex (Q.aeval f) = Q.eval₂ C (ex f) := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂]; congr 1; exact RingHom.ext ex_algebraMap

theorem ex_mem_grid {f : Fn} {h : ℕ} : ex f ∈ grid h ↔ ModularGroup.T ^ h • f = f :=
  Iff.trans ⟨f.expands.periodic, f.expands.mem_grid⟩ Fn.shift_smul.symm

def exAt (γ : SL(2, ℤ)) : Fn →+* Ser := ex.comp (MulSemiringAction.toRingHom _ _ γ)

theorem exAt_apply (γ : SL(2, ℤ)) (f : Fn) : exAt γ f = ex (γ • f) := rfl

@[simp] theorem exAt_one (f : Fn) : exAt 1 f = ex f := by rw [exAt_apply, one_smul]

@[simp] theorem exAt_eq_zero {γ : SL(2, ℤ)} {f : Fn} : exAt γ f = 0 ↔ f = 0 := by rw [exAt_apply, ex_eq_zero, smul_eq_zero_iff_eq]

theorem exAt_algebraMap (γ : SL(2, ℤ)) (c : ℂ) : exAt γ (algebraMap ℂ Fn c) = C c := ex_algebraMap c

theorem exAt_smul (γ : SL(2, ℤ)) (c : ℂ) (f : Fn) : exAt γ (c • f) = C c * exAt γ f := ex_smul c (γ • f)

theorem isModular_of_eq {g : ℍ → ℂ} (hg : MDiff g) {a b : Fn} (nb : b ≠ 0) {m : ℕ} (hm : m ≠ 0) (e : ∀ τ, b τ * g τ ^ m = a τ) : IsModular g := by
  refine ⟨hg, ?_, fun γ => (γ⁻¹ • b).expands.moderate_of_mul (mt exAt_eq_zero.1 nb) hm ?_⟩
  · let i (f : Fn) : holomorphic := ⟨f, f.isModular.holo⟩
    classical
    refine ((b.finite_orbit.biUnion fun b _ => a.finite_orbit.biUnion fun a _ =>
      (.C (i b) * .X ^ m - .C (i a) : Polynomial holomorphic).roots.toFinset.finite_toSet).image holomorphic.val).subset (Set.range_subset_iff.2 fun γ =>
        ⟨⟨_, mdiff_smul hg γ⟩, Set.mem_biUnion (mem_orbit b γ⁻¹) (Set.mem_biUnion (mem_orbit a γ⁻¹) ?_), rfl⟩)
    refine Multiset.mem_toFinset.2 (Polynomial.mem_roots'.2 ⟨fun z => nb ((smul_eq_zero_iff_eq γ⁻¹).1 ?_), ?_⟩)
    · have : i (γ⁻¹ • b) = 0 := by simpa [Polynomial.coeff_C, hm] using congrArg (·.coeff m) z
      exact DFunLike.coe_injective (congrArg Subtype.val this :)
    · simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X_pow, sub_eq_zero]
      exact Subtype.ext (funext fun τ => show b (γ⁻¹⁻¹ • τ) * g (γ • τ) ^ m = a (γ⁻¹⁻¹ • τ) by rw [inv_inv, e])
  · simpa only [Pi.mul_def, Pi.pow_apply, Fn.smul_apply, inv_inv, e] using a.isModular.moderate γ

end QuaternionForms.Modular

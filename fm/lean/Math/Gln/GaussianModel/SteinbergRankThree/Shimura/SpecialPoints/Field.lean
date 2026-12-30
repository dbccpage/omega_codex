import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Defs
import Gln.GaussianModel.SteinbergRankThree.Shimura.SpecialPoints.ReducedCubic
import Gln.GaussianModel.Foundations.Statement.GaloisSystems

noncomputable section
namespace SteinbergRankThree
open Half GaussianFoundations GaussianFoundations.Motives Topology Polynomial

variable [Datum]

@[irreducible] def qbar : Qbar →+* Cl := have := AlgebraicClosure.isAlgebraic ℚ; (IsAlgClosed.lift (R := ℚ) (S := Qbar) (M := Cl)).toRingHom

omit [Datum] in
theorem Special.exists_root_eq {F K : Type} [Field F] [Field K] (ι : Qbar →+* K) (i : F →+* Qbar) {f : F[X]} (n : f ≠ 0) {c}
    (h : f.eval₂ (ι.comp i) c = 0) : ∃ β, ι β = c ∧ f.eval₂ i β = 0 := by
  obtain ⟨β, rfl⟩ := (IsAlgClosed.splits (f.map i)).mem_range_of_isRoot (map_ne_zero n) (i := ι) (x := c) (by rwa [IsRoot, map_map, eval_map])
  exact ⟨β, rfl, by rwa [← hom_eval₂, _root_.map_eq_zero] at h⟩

theorem exists_toQbar {F : Type} [Field F] [NumberField F] (f : F →+* Cl) : ∃ i : F →+* Qbar, qbar.comp i = f := by
  choose i e _ using fun a => Special.exists_root_eq qbar (Rat.castHom Qbar) (minpoly.ne_zero (.of_finite ℚ a)) (c := f a)
    (by rw [Subsingleton.elim (qbar.comp _) (f.comp (algebraMap ℚ F)), ← hom_eval₂, ← aeval_def]; simp)
  refine ⟨⟨⟨⟨i, ?_⟩, fun _ _ => ?_⟩, ?_, fun _ _ => ?_⟩, RingHom.ext e⟩ <;> exact qbar.injective (by simp [e])

def toQbar {F : Type} [Field F] [NumberField F] (f : F →+* Cl) : F →+* Qbar := (exists_toQbar f).choose

@[simp] theorem qbar_toQbar {F : Type} [Field F] [NumberField F] (f : F →+* Cl) (a) : qbar (toQbar f a) = f a :=
  RingHom.congr_fun (exists_toQbar f).choose_spec a

def embE : E →+* Qbar := toQbar ((algebraMap ℚ_[ℓ] Cl).comp embL)

namespace Half.Hs
variable {z : Hs} {m n : M3 ℚ_[ℓ]} {α β : Cl}

def Eigen (z : Hs) (m : M3 ℚ_[ℓ]) (α : Cl) : Prop := ∀ i, z.form (m i) = α * z.vec i

theorem Eigen.vecMul (h : z.Eigen m α) (a) : z.form (Matrix.vecMul a m) = α * z.form a := by
  rw [form_vecMul, form_apply z a]; simp [h _, Finset.mul_sum]

theorem Eigen.eq (h : z.Eigen m α) : z.form (m 2) = α := by simpa using h 2
theorem Eigen.mul (h : z.Eigen m α) (k : z.Eigen n β) : z.Eigen (m * n) (α * β) := fun i => (k.vecMul (m i)).trans (by rw [h i]; ring)

theorem Eigen.add (h : z.Eigen m α) (k : z.Eigen n β) : z.Eigen (m + n) (α + β) :=
  fun i => (z.form.map_add (m i) (n i)).trans (by rw [h i, k i, add_mul])

theorem eigen_algebraMap (z : Hs) (c) : z.Eigen (algebraMap ℚ_[ℓ] _ c) (algebraMap _ _ c) := fun i => by
  simp [form_apply, Matrix.algebraMap_matrix_apply, ← Algebra.smul_def]

def field (z : Hs) : Subalgebra E D where
  carrier := {δ | ∃ α, ∀ i, z.form (matL δ i) = α * z.vec i}
  mul_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, by rw [map_mul]; exact Eigen.mul a b⟩
  add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, by rw [map_add]; exact Eigen.add a b⟩
  algebraMap_mem' a := ⟨_, by rw [matL_algebraMap]; exact z.eigen_algebraMap (embL a)⟩

theorem mem_field_iff {δ : Dˣ} : δ.1 ∈ z.field ↔ unitMat δ • z = z := by
  simp only [Hs.ext_iff, funext_iff, vec_smul, inv_mul_eq_iff_eq_mul₀ (factor_ne_zero (unitMat δ) z)]
  exact ⟨fun ⟨_, h⟩ => by obtain rfl := Eigen.eq h; exact h, fun h => ⟨_, h⟩⟩

theorem Eigen.conj (h : z.Eigen m α) (γ : GL (Fin 3) ℚ_[ℓ]) : (γ • z).Eigen (γ.1 * m * γ⁻¹.1) α := fun i => by
  rw [form_smul, vec_smul, ← Matrix.mul_apply_eq_vecMul, Units.inv_mul_cancel_right, Matrix.mul_apply_eq_vecMul, h.vecMul, mul_left_comm]

theorem Eigen.eigen_smul_conj {δ} (h : z.Eigen (matL δ) α) (γ : Dˣ) : (unitMat γ • z).Eigen (matL (γ * δ * γ⁻¹.1)) α := by
  rw [map_mul, map_mul]; exact h.conj (unitMat γ)

theorem conj_mem_field {δ} (h : δ ∈ z.field) (γ : Dˣ) : γ * δ * γ⁻¹.1 ∈ (unitMat γ • z).field := h.imp fun _ h => Eigen.eigen_smul_conj h γ

theorem eigen_of_mem {δ} (h : δ ∈ z.field) : z.Eigen (matL δ) (z.form (matL δ 2)) := by obtain ⟨_, h⟩ := h; rwa [Eigen.eq h]

def eigenvalue (z : Hs) : z.field →+* Cl where
  toFun a := z.form (matL a 2)
  map_one' := by simp
  map_mul' a b := by simpa using ((eigen_of_mem a.2).mul (eigen_of_mem b.2)).eq
  map_zero' := by simp; rfl
  map_add' a b := by simpa using ((eigen_of_mem a.2).add (eigen_of_mem b.2)).eq

theorem isField_field (z : Hs) : IsField z.field := by
  let := divisionRingOfFiniteDimensional E z.field
  exact ⟨exists_pair_ne _, fun a b => z.eigenvalue.injective (by simp [mul_comm]), fun h => FiniteDimensional.exists_mul_eq_one E h⟩

theorem field_ne_top (z : Hs) : z.field ≠ ⊤ := fun e => by
  obtain ⟨a, n⟩ := exists_notMem_bot_subalgebra
  exact n (Algebra.IsCentral.out (Subalgebra.mem_center_iff.2 fun b =>
    congrArg Subtype.val (z.isField_field.mul_comm ⟨b, by simp [e]⟩ ⟨a, by simp [e]⟩)))

theorem adjoin_eq_field {δ} (m : δ ∈ z.field) (n : δ ∉ (⊥ : Subalgebra E D)) : Algebra.adjoin E {δ} = z.field := adjoin_eq_of_notMem_bot_of_ne_top n m z.field_ne_top

end Half.Hs

@[ext] structure Special where
  pt : Hs
  exists_inert : ∃ δ ∈ pt.field, Inert δ

namespace Special
variable (x : Special)

instance : MulAction Dˣ Special where
  smul δ x := ⟨unitMat δ • x.pt, have ⟨_, m, i⟩ := x.exists_inert; ⟨_, Hs.conj_mem_field m δ, i.conj δ⟩⟩
  one_smul x := Special.ext (show unitMat 1 • x.pt = _ by simp)
  mul_smul a b x := Special.ext (show unitMat (a * b) • x.pt = unitMat a • unitMat b • x.pt by simp [mul_smul])

@[simp] theorem pt_smul (δ : Dˣ) : (δ • x).pt = unitMat δ • x.pt := rfl

theorem smul_eq_iff {δ : Dˣ} : δ • x = x ↔ δ.1 ∈ x.pt.field := by rw [Hs.mem_field_iff, Special.ext_iff, pt_smul]

theorem isField : IsField x.pt.field := x.pt.isField_field

def F : Type := x.pt.field

instance instFieldF : Field x.F := letI : Ring x.F := inferInstanceAs (Ring x.pt.field); IsField.toField (R := x.F) x.isField
instance : Algebra E x.F := inferInstanceAs (Algebra E x.pt.field)

def incl : x.F →ₐ[E] D := x.pt.field.val

theorem range_incl : x.incl.range = x.pt.field := x.pt.field.range_val
theorem incl_injective : Function.Injective x.incl := Subtype.val_injective
@[simp] theorem incl_mem (a) : x.incl a ∈ x.pt.field := a.2
theorem exists_incl {δ} (m : δ ∈ x.pt.field) : ∃ a, x.incl a = δ := ⟨⟨δ, m⟩, rfl⟩
theorem exists_generator : ∃ a, Inert (x.incl a) := have ⟨δ, m, i⟩ := x.exists_inert; ⟨⟨δ, m⟩, i⟩

@[simp] theorem finrank : Module.finrank E x.F = 3 :=
  have ⟨_, m, i⟩ := x.exists_inert; finrank_subalgebraD (fun e => i.1 (e ▸ m)) x.pt.field_ne_top

instance : NumberField x.F := have := Module.finite_of_finrank_eq_succ x.finrank; .of_module_finite E _

theorem minpoly_of_notMem {a} (n : x.incl a ∉ (⊥ : Subalgebra E D)) : minpoly E a = poly (x.incl a) := by
  rw [← minpoly_eq n, minpoly.algHom_eq _ x.incl_injective]

theorem reducedNorm_incl_eq_norm (a) : divisionReducedNorm (x.incl a) = Algebra.norm E a := by
  by_cases n : x.incl a ∈ (⊥ : Subalgebra E D)
  · obtain ⟨b, e⟩ := Algebra.mem_bot.1 n
    obtain rfl := x.incl_injective ((x.incl.commutes b).trans e)
    simp
  · let b := Module.finBasisOfFinrankEq E _ x.finrank
    have := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (.of_finite E a)) (Algebra.leftMulMatrix b a).charpoly_monic
      (minpoly.algHom_eq _ (Algebra.leftMulMatrix_injective b) a ▸ Matrix.minpoly_dvd_charpoly _) (by simp [x.minpoly_of_notMem n])
    rw [Algebra.norm_eq_matrix_det b, Matrix.det_eq_sign_charpoly_coeff, this, x.minpoly_of_notMem n]
    norm_num [poly]

theorem mem_field_iff {δ a : D} (m : δ ∈ x.pt.field) (n : δ ∉ (⊥ : Subalgebra E D)) : a ∈ x.pt.field ↔ Commute a δ := by
  rw [← Hs.adjoin_eq_field m n, mem_adjoinD n, Commute.symm_iff]

theorem adjoin_eq_top {a} (n : x.incl a ∉ (⊥ : Subalgebra E D)) : Algebra.adjoin E {a} = ⊤ :=
  Subalgebra.map_injective x.incl_injective (by simp [range_incl, Hs.adjoin_eq_field (x.incl_mem a) n])

def eig : x.F →+* Cl where
  toFun a := x.pt.form (matL (x.incl a) 2)
  map_one' := x.pt.eigenvalue.map_one
  map_mul' := x.pt.eigenvalue.map_mul
  map_zero' := x.pt.eigenvalue.map_zero
  map_add' := x.pt.eigenvalue.map_add

theorem eigen (a) : x.pt.Eigen (matL (x.incl a)) (x.eig a) := Hs.eigen_of_mem (x.incl_mem a)
theorem form_incl (a i) : x.pt.form (matL (x.incl a) i) = x.eig a * x.pt.vec i := x.eigen a i

theorem form_mul_incl (δ a i) : x.pt.form (matL (δ * x.incl a) i) = x.eig a * x.pt.form (matL δ i) := by
  rw [map_mul]; exact (x.eigen a).vecMul _

@[simp] theorem eig_algebraMap (a : E) : x.eig (algebraMap E _ a) = algebraMap ℚ_[ℓ] Cl (embL a) := by
  rw [← (x.eigen _).eq, AlgHom.commutes, matL_algebraMap, (x.pt.eigen_algebraMap _).eq]

def emb : x.F →+* Qbar := toQbar x.eig

@[simp] theorem qbar_emb (a) : qbar (x.emb a) = x.eig a := qbar_toQbar ..
theorem emb_comp : x.emb.comp (algebraMap E x.F) = embE := RingHom.ext fun a => qbar.injective (by simp [embE])
@[simp] theorem emb_algebraMap (a) : x.emb (algebraMap E x.F a) = embE a := RingHom.congr_fun x.emb_comp a

theorem exists_conj (γ : Dˣ) : ∃ e : x.F ≃ₐ[E] (γ • x).F, ∀ a, (γ • x).incl (e a) = γ * x.incl a * γ⁻¹.1 := by
  choose f e using fun a => (γ • x).exists_incl (Hs.conj_mem_field (x.incl_mem a) γ)
  obtain ⟨g, rfl⟩ : ∃ g : x.F →ₐ[E] (γ • x).F, g = f := by
    refine ⟨⟨⟨⟨⟨f, ?_⟩, fun _ _ => ?_⟩, ?_, fun _ _ => ?_⟩, fun _ => ?_⟩, rfl⟩ <;>
      exact (γ • x).incl_injective (by simp [e, mul_assoc, mul_add, add_mul, Algebra.commutes])
  exact ⟨.ofBijective g ⟨g.injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := g.toLinearMap) (by simp)).1 g.injective⟩, e⟩

def conj (γ : Dˣ) : x.F ≃ₐ[E] (γ • x).F := (x.exists_conj γ).choose

@[simp] theorem incl_conj (γ : Dˣ) (a) : (γ • x).incl (x.conj γ a) = γ * x.incl a * γ⁻¹.1 := (x.exists_conj γ).choose_spec a

@[simp] theorem eig_conj (γ : Dˣ) (a) : (γ • x).eig (x.conj γ a) = x.eig a := by
  rw [← ((γ • x).eigen _).eq, incl_conj]; exact ((x.eigen a).eigen_smul_conj γ).eq

@[simp] theorem emb_conj (γ : Dˣ) (a) : (γ • x).emb (x.conj γ a) = x.emb a := qbar.injective (by simp)

end Special
end SteinbergRankThree

import Gln.Reciprocity.FontaineMazur.Local.Periods.Matrix
import Gln.Reciprocity.FontaineMazur.Local.Parameters.HaarMean

noncomputable section

open Filter Topology Matrix FontaineMazurTheory.Character FontaineMazurTheory.Local.Periods
open FontaineMazurTheory.DeRham.Kummer (deRham)
open scoped Kronecker

namespace FontaineMazurTheory.Local.Parameters.AtEll

variable {ℓ : ℕ} [Fact ℓ.Prime] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {f : Gal(Ω/ℚ) → PadicAlgCl ℓ}

local notation "𝕜" => PadicAlgCl ℓ

variable (ℓ Ω) in
def basic : Submonoid (Gal(Ω/ℚ) → 𝕜) where
  carrier := {f | ∃ u : Gal(Ω/ℚ) → ℚ_[ℓ], Continuous u ∧ u ∈ deRham (ℓ := ℓ) Ω ⊤ ∧ (fun g => algebraMap _ 𝕜 (u g)) = f}
  one_mem' := ⟨1, continuous_const, one_mem _, funext fun _ => map_one _⟩
  mul_mem' := by
    rintro _ _ ⟨u, c, m, rfl⟩ ⟨v, c', m', rfl⟩
    exact ⟨u * v, c.mul c', mul_mem m m', funext fun _ => map_mul ..⟩

variable (ℓ Ω) in
def functions : Subalgebra 𝕜 (Gal(Ω/ℚ) → 𝕜) := Algebra.adjoin 𝕜 (basic ℓ Ω)

theorem mem_functions {u : Gal(Ω/ℚ) → ℚ_[ℓ]} (c : Continuous u) (m : u ∈ deRham (ℓ := ℓ) Ω ⊤) :
    (fun g => algebraMap _ 𝕜 (u g)) ∈ functions ℓ Ω := Algebra.subset_adjoin ⟨u, c, m, rfl⟩

theorem mem_functions_iff : f ∈ functions ℓ Ω ↔ ∃ (d : ℕ) (a : Fin d → 𝕜) (u : Fin d → Gal(Ω/ℚ) → ℚ_[ℓ]),
    (∀ i, Continuous (u i) ∧ u i ∈ deRham (ℓ := ℓ) Ω ⊤) ∧ ∀ g, f g = ∑ i, u i g • a i := by
  refine ⟨fun h => ?_, fun ⟨d, a, u, h, e⟩ => ?_⟩
  · rw [← Subalgebra.mem_toSubmodule, functions, Algebra.adjoin_eq_span, Submonoid.closure_eq, Submodule.mem_span_set'] at h
    obtain ⟨d, a, v, rfl⟩ := h
    choose u c m e using fun i => (v i).2
    exact ⟨d, a, u, fun i => ⟨c i, m i⟩, fun g => by simp [← e, Algebra.smul_def, mul_comm]⟩
  · convert sum_mem (t := .univ) fun i _ => (functions ℓ Ω).smul_mem (mem_functions (h i).1 (h i).2) (a i)
    ext g; simp [e, Algebra.smul_def, mul_comm]

theorem continuous_form (h : f ∈ functions ℓ Ω) (l : 𝕜 →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) : Continuous fun g => l (f g) := by
  obtain ⟨d, a, u, h, e⟩ := mem_functions_iff.1 h
  simp only [e, map_sum, map_smul]
  exact continuous_finset_sum _ fun i _ => (h i).1.mul continuous_const

theorem mem_deRhamAlgClosure (h : f ∈ functions ℓ Ω) : f ∈ deRhamAlgClosure ℓ Ω := by
  obtain ⟨d, a, u, h, e⟩ := mem_functions_iff.1 h
  convert sum_mem (t := .univ) fun i _ => mul_mem_deRhamAlgClosure (h i).2 (const_mem_deRhamAlgClosure (a i))
  ext g; simp [e, Algebra.smul_def]

theorem inv_mem_functions (h : f ∈ functions ℓ Ω) : (fun g => f g⁻¹) ∈ functions ℓ Ω :=
  have ⟨d, a, u, h, e⟩ := mem_functions_iff.1 h
  mem_functions_iff.2 ⟨d, a, fun i g => u i g⁻¹, fun i => ⟨(h i).1.comp continuous_inv, inv_mem_deRham (h i).2⟩, fun _ => e _⟩

theorem eventually_mem_adjoin (h : f ∈ functions ℓ Ω) : ∀ᶠ s : Finset 𝕜 in atTop, ∀ g, f g ∈ IntermediateField.adjoin ℚ_[ℓ] (s : Set 𝕜) := by
  obtain ⟨d, a, u, -, e⟩ := mem_functions_iff.1 h
  filter_upwards [eventually_all.2 fun i => eventually_ge_atTop ({a i} : Finset 𝕜)] with s m g
  rw [e]
  exact sum_mem fun i _ => IntermediateField.smul_mem _ (IntermediateField.subset_adjoin _ _ (Finset.singleton_subset_iff.1 (m i)))

theorem cyclotomic_mem [IsAlgClosed Ω] : ⇑(inverseCyclotomic Ω ℓ) ∈ functions ℓ Ω :=
  mem_functions (u := tate ℓ Ω) ((algebraMap_isometry ℚ_[ℓ] 𝕜).comp_continuous_iff.1
    (isTate_inverseCyclotomic (Ω := Ω) (ℓ := ℓ)).isArithmetic.continuous) tate_mem_deRham

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  (ρ : Gal(Ω/ℚ) →* Matrix n n (PadicAlgCl ℓ)) (ρ' : Gal(Ω/ℚ) →* Matrix m m (PadicAlgCl ℓ))

def IsAdmissible : Prop := ∀ i j, (ρ · i j) ∈ functions ℓ Ω

@[simps] def kron : Gal(Ω/ℚ) →* Matrix (n × m) (n × m) 𝕜 where
  toFun g := ρ g ⊗ₖ ρ' g
  map_one' := by simp
  map_mul' _ _ := by simp [mul_kronecker_mul]

@[simps] def dual : Gal(Ω/ℚ) →* Matrix n n 𝕜 where
  toFun g := (ρ g⁻¹)ᵀ
  map_one' := by simp
  map_mul' _ _ := by simp

@[simps] def twist (w : ℕ) : Gal(Ω/ℚ) →* Matrix n n 𝕜 where
  toFun g := inverseCyclotomic Ω ℓ g ^ w • ρ g
  map_one' := by simp
  map_mul' _ _ := by rw [map_mul, map_mul, mul_pow, smul_mul_smul_comm]

variable {ρ ρ'}

theorem IsAdmissible.form (h : IsAdmissible ρ) (l : Matrix n n 𝕜 →ₗ[𝕜] 𝕜) : (fun g => l (ρ g)) ∈ functions ℓ Ω := by
  convert sum_mem (t := .univ) fun i _ => sum_mem (t := .univ) fun j _ => (functions ℓ Ω).smul_mem (h i j) (l (single i j 1)) with g
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm (l _)]
  simp only [← smul_eq_mul, ← map_smul, ← map_sum]
  simp only [smul_single, smul_eq_mul, mul_one, ← matrix_eq_sum_single]

theorem IsAdmissible.kron (h : IsAdmissible ρ) (k : IsAdmissible ρ') : IsAdmissible (kron ρ ρ') := fun i j => mul_mem (h i.1 j.1) (k i.2 j.2)

theorem IsAdmissible.dual (h : IsAdmissible ρ) : IsAdmissible (dual ρ) := fun i j => inv_mem_functions (h j i)

theorem IsAdmissible.twist [IsAlgClosed Ω] (h : IsAdmissible ρ) (w : ℕ) : IsAdmissible (twist ρ w) :=
  fun i j => mul_mem (pow_mem cyclotomic_mem w) (h i j)

section

variable (ℓ) (H : Subgroup Gal(Ω/ℚ)) [Fintype (Gal(Ω/ℚ) ⧸ H)] [DecidableEq (Gal(Ω/ℚ) ⧸ H)]

@[simps] def perm : Gal(Ω/ℚ) →* Matrix (Gal(Ω/ℚ) ⧸ H) (Gal(Ω/ℚ) ⧸ H) 𝕜 where
  toFun g := .of fun x y => if g • y = x then 1 else 0
  map_one' := by ext; simp [one_apply, eq_comm]
  map_mul' _ _ := by ext; simp [mul_apply, mul_smul]

omit [IsGalois ℚ Ω] in
theorem trace_perm (g) : (perm ℓ H g).trace = fixedCount H g := by simp [trace, fixedCount, Fintype.card_subtype]

variable {H} (isOpen : IsOpen (H : Set Gal(Ω/ℚ)))
include isOpen

omit [Fintype (Gal(Ω/ℚ) ⧸ H)] [DecidableEq (Gal(Ω/ℚ) ⧸ H)] in
theorem exists_level : ∃ N : Level Ω, ∀ g ∈ N, ∀ x : Gal(Ω/ℚ) ⧸ H, g • x = x :=
  (ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen H.one_mem).imp fun N sub g m =>
    QuotientGroup.forall_mk.2 fun x => (QuotientGroup.eq.2 (sub (mul_assoc x⁻¹ g x ▸ N.isNormal'.conj_mem' g m x))).symm

theorem isAdmissible_perm : IsAdmissible (perm ℓ H) := fun x y => by
  obtain ⟨N, fixes⟩ := exists_level isOpen
  have := QuotientGroup.discreteTopology isOpen
  simpa using mem_functions (ℓ := ℓ) (u := fun g : Gal(Ω/ℚ) => if g • y = x then 1 else 0)
    ((continuous_of_discreteTopology (f := fun z => if z = x then (1 : ℚ_[ℓ]) else 0)).comp (continuous_id.smul continuous_const))
    (mem_deRham_of_level N fun u m g => by simp only [mul_smul, fixes u m])

end

end FontaineMazurTheory.Local.Parameters.AtEll

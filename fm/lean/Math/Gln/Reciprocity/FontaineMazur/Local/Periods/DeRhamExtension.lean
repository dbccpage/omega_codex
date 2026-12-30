import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.DeRhamLattice
import Gln.Reciprocity.FontaineMazur.Local.Level
import Gln.Reciprocity.FontaineMazur.Local.Monodromy.Purity

noncomputable section

open Matrix Filter FontaineMazurTheory.Character FontaineMazurTheory.Character.Linear FontaineMazurTheory.Traces.Galois
open FontaineMazurTheory.DeRham.Kummer hiding dual
open scoped Kronecker

namespace FontaineMazurTheory.Local.Periods

variable {n : Type} [Fintype n] [DecidableEq n]

section

variable {Γ k : Type} [Group Γ] [Field k] {H U : Subgroup Γ} {ρ : Γ → Matrix n n k} {a : Γ}

variable (H ρ) in
structure IsRep : Prop where
  one : ρ 1 = 1
  mul : ∀ {a b}, a ∈ H → b ∈ H → ρ (a * b) = ρ a * ρ b
  zero : ∀ {a}, a ∉ H → ρ a = 0

namespace IsRep

variable (h : IsRep H ρ)
include h

theorem mul_left (ha : a ∈ H) (b) : ρ (a * b) = ρ a * ρ b := by
  by_cases hb : b ∈ H
  · exact h.mul ha hb
  · rw [h.zero hb, h.zero (by rwa [mul_mem_cancel_left ha]), mul_zero]

theorem mul_right (ha : a ∈ H) (b) : ρ (b * a) = ρ b * ρ a := by
  by_cases hb : b ∈ H
  · exact h.mul hb ha
  · rw [h.zero hb, h.zero (by rwa [mul_mem_cancel_right ha]), zero_mul]

theorem inv_mul (ha : a ∈ H) : ρ a⁻¹ * ρ a = 1 := by rw [← h.mul_right ha, inv_mul_cancel, h.one]

theorem exists_induced [H.FiniteIndex] : ∃ (m : ℕ) (R : Γ →* Matrix (Fin m) (Fin m) k) (π : Matrix n (Fin m) k) (s : Matrix (Fin m) n k),
    (∀ g, π * R g * s = ρ g) ∧ (∀ g ∈ H, π * R g = ρ g * π) ∧ (∀ p q, ∃ a b i j, ∀ g, R g p q = ρ (a * g * b) i j) ∧
      ∀ g, (R g).trace = ind H (fun g => (ρ g).trace) g := by
  obtain ⟨m, x, hx⟩ := exists_isTransversal (le_top (a := H))
  let e := (Fintype.equivFin (Fin m × n)).symm
  have key (a b c d) : ∑ q, ρ (a * x (e q).1) c (e q).2 * ρ ((x (e q).1)⁻¹ * b) (e q).2 d = ρ (a * b) c d := by
    obtain ⟨i, mem, unique⟩ := hx.existsUnique b trivial
    rw [e.sum_comp fun q => ρ (a * x q.1) c q.2 * ρ ((x q.1)⁻¹ * b) q.2 d, Fintype.sum_prod_type,
      Fintype.sum_eq_single i fun j ne => by simp [h.zero (mt (unique j) ne)]]
    exact (congrFun₂ (h.mul_right mem (a * x i)) c d).symm.trans (by simp [mul_assoc])
  have one (p q : Fin m × n) : ρ ((x p.1)⁻¹ * x q.1) p.2 q.2 = if p = q then 1 else 0 := by
    by_cases same : p.1 = q.1
    · simp [Prod.ext_iff, same, h.one, one_apply]
    · rw [h.zero fun mem => same ((hx.existsUnique _ trivial).unique mem (by simp))]; simp [Prod.ext_iff, same]
  have key' (a g b c d) := key a (g * b) c d
  simp only [← mul_assoc] at key'
  refine ⟨_, ⟨⟨fun g => .of fun p q => ρ ((x (e p).1)⁻¹ * g * x (e q).1) (e p).2 (e q).2, ?_⟩, fun _ _ => ?_⟩,
    .of fun c q => ρ (1 * x (e q).1) c (e q).2, .of fun p c => ρ ((x (e p).1)⁻¹ * 1) (e p).2 c, fun g => ?_, fun g hg => ?_,
    fun _ _ => ⟨_, _, _, _, fun _ => rfl⟩, fun g => ?_⟩
  · ext; simp [one, one_apply]
  · ext; simp only [mul_apply, of_apply, key', ← mul_assoc]
  · ext; simp only [MonoidHom.coe_mk, OneHom.coe_mk, mul_apply, of_apply, key', key]; simp
  · ext; simp only [MonoidHom.coe_mk, OneHom.coe_mk, mul_apply, of_apply, key']; simp [h.mul_left hg, mul_apply]
  · rw [hx.ind_eq fun a ha g => by rw [h.mul_right ha, trace_mul_comm, ← h.mul_left ha, mul_inv_cancel_left]]
    exact (e.sum_comp fun q => ρ ((x q.1)⁻¹ * g * x q.1) q.2 q.2).trans (Fintype.sum_prod_type _)

end IsRep

end

variable {ℓ : ℕ} [Fact ℓ.Prime] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {H : Subgroup Gal(Ω/ℚ)} {w : ℕ}
  {ρ : Gal(Ω/ℚ) → Matrix n n ℚ_[ℓ]} {f : Gal(Ω/ℚ) → ℚ_[ℓ]}

theorem inv_mem_deRham (h : f ∈ deRham (ℓ := ℓ) Ω ⊤) : (fun g => f g⁻¹) ∈ deRham (ℓ := ℓ) Ω ⊤ :=
  mem_deRham.2 fun e => inv_mem_admissibleAlong (mem_deRham.1 h e)

theorem mem_deRham_of_level (U : Level Ω) (h : ∀ u ∈ U, ∀ g, f (u * g) = f g) : f ∈ deRham (ℓ := ℓ) Ω ⊤ := mem_deRham.2 fun e => by
  obtain ⟨x, -, finite, fixes⟩ := exists_generator U.Fixed e
  refine mem_admissibleAlong.2 <| mem_admissible_of_cosets (α := action ℓ) (f := fun g => f (decomposition e g))
    Algebra.mem_top finite fun γ =>
    ⟨_, Subalgebra.algebraMap_mem _ (algebraMap ℚ_[ℓ] (DeRhamPeriods ℓ) (f (decomposition e γ))), fun g hg => ?_⟩
  obtain ⟨σ, hσ⟩ := fixes g hg
  rw [map_mul, h _ (hσ ▸ U.fixingSubgroup_eq.le fun y => σ.commutes y)]; rfl

variable (Ω ℓ) in
def tate : Gal(Ω/ℚ) →* ℚ_[ℓ] := (algebraMap ℤ_[ℓ] ℚ_[ℓ]).toMonoidHom.comp (normCharacter Ω ℓ)

theorem algebraMap_tate (g) : algebraMap _ (PadicAlgCl ℓ) (tate ℓ Ω g) = inverseCyclotomic Ω ℓ g := rfl

variable (Ω ℓ) in
def deRhamAlgClosure : Submodule (PadicAlgCl ℓ) (Gal(Ω/ℚ) → PadicAlgCl ℓ) where
  carrier := {f | ∀ l : PadicAlgCl ℓ →ₗ[ℚ_[ℓ]] ℚ_[ℓ], (fun g => l (f g)) ∈ deRham (ℓ := ℓ) Ω ⊤}
  zero_mem' l := Subalgebra.algebraMap_mem _ (l 0)
  add_mem' h k l := by simp only [Pi.add_apply, map_add]; exact add_mem (h l) (k l)
  smul_mem' c _ h l := h (l ∘ₗ .mulLeft _ c)

theorem mul_mem_deRhamAlgClosure (h : f ∈ deRham (ℓ := ℓ) Ω ⊤) {F} (k : F ∈ deRhamAlgClosure ℓ Ω) :
    (fun g => algebraMap _ (PadicAlgCl ℓ) (f g) * F g) ∈ deRhamAlgClosure ℓ Ω := fun l => by
  simp only [← Algebra.smul_def, map_smul]; exact mul_mem h (k l)

theorem const_mem_deRhamAlgClosure (c : PadicAlgCl ℓ) : (fun _ => c) ∈ deRhamAlgClosure ℓ Ω := fun l => Subalgebra.algebraMap_mem _ (l c)

theorem form_mem_deRhamAlgClosure {ρ : Gal(Ω/ℚ) → Matrix n n (PadicAlgCl ℓ)} (h : ∀ i j, (ρ · i j) ∈ deRhamAlgClosure ℓ Ω)
    (φ : Matrix n n (PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ] PadicAlgCl ℓ) : (fun g => φ (ρ g)) ∈ deRhamAlgClosure ℓ Ω := by
  convert sum_mem (t := .univ) fun i _ => sum_mem (t := .univ) fun j _ => Submodule.smul_mem _ (φ (single i j 1)) (h i j) with g
  conv_lhs => rw [matrix_eq_sum_single (ρ g)]
  simp only [map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm (φ _)]
  simp only [← smul_eq_mul, ← map_smul, smul_single]; simp

variable (H ρ) in
structure IsDeRhamRep : Prop extends IsRep H ρ where
  isOpen : IsOpen (H : Set Gal(Ω/ℚ))
  continuous : Continuous ρ
  mem : ∀ a b i j, (fun g => ρ (a * g * b) i j) ∈ deRham (ℓ := ℓ) Ω ⊤

variable (H w ρ) in
structure IsGeometric : Prop extends IsDeRhamRep H ρ where
  isArithmetic : ∃ bad, IsArithmetic bad H w fun g => algebraMap _ (PadicAlgCl ℓ) (ρ g).trace

theorem isDeRhamRep_of_hom (R : Gal(Ω/ℚ) →* Matrix n n ℚ_[ℓ]) (cont : Continuous R) (h : ∀ i j, (R · i j) ∈ deRham (ℓ := ℓ) Ω ⊤) :
    IsDeRhamRep ⊤ R := ⟨⟨R.map_one, fun _ _ => R.map_mul .., by simp⟩, isOpen_univ, cont, fun a b i j => by
  convert sum_mem (t := .univ) fun d _ => sum_mem (t := .univ) fun c _ => Subalgebra.smul_mem _ (h c d) (R a i c * R b d j) with g
  simp [mul_apply, Finset.sum_mul, mul_right_comm]⟩

theorem IsDeRhamRep.finiteIndex (h : IsDeRhamRep H ρ) : H.FiniteIndex :=
  have := H.quotient_finite_of_isOpen h.isOpen
  H.finiteIndex_of_finite_quotient

theorem IsGeometric.square (h : IsGeometric H w ρ) : IsGeometric H (w + w) fun g => ρ g ⊗ₖ ρ g where
  one := by simp [h.one]
  mul ha hb := by rw [h.mul ha hb, mul_kronecker_mul]
  zero ha := by simp [h.zero ha]
  isOpen := h.isOpen
  continuous := continuous_matrix fun _ _ => (h.continuous.matrix_elem ..).mul (h.continuous.matrix_elem ..)
  mem a b i j := mul_mem (h.mem a b i.1 j.1) (h.mem a b i.2 j.2)
  isArithmetic := h.isArithmetic.imp fun _ ar => by simp only [trace_kronecker, map_mul]; exact ar.mul ar

theorem IsGeometric.indicator (h : IsGeometric H w ρ) (U : Level Ω) (le : U.toSubgroup ≤ H) :
    IsGeometric U.toSubgroup w ((U.toSubgroup : Set Gal(Ω/ℚ)).indicator ρ) where
  one := (Set.indicator_of_mem (one_mem _) _).trans h.one
  mul ha hb := by
    rw [Set.indicator_of_mem ha, Set.indicator_of_mem hb, Set.indicator_of_mem (mul_mem ha hb), h.mul (le ha) (le hb)]
  zero ha := Set.indicator_of_notMem ha _
  isOpen := U.isOpen
  continuous := U.isClopen.continuous_indicator h.continuous
  mem a b i j := by
    classical
    convert mul_mem (h.mem a b i j) (mem_deRham_of_level (f := fun g => if U.res (a * g * b) = 1 then 1 else 0) U fun u hu g => by
      simp only [map_mul, U.res_eq_one.2 hu, one_mul]) with g
    have e : U.res (a * g * b) = 1 ↔ a * g * b ∈ (U.toSubgroup : Set _) := U.res_eq_one
    simp only [Pi.mul_apply, e, Set.indicator_apply]
    split_ifs <;> simp
  isArithmetic := by
    obtain ⟨bad, ar⟩ := h.isArithmetic
    obtain ⟨bad', inertia, sub⟩ := ((eventually_inertiaOutside_le U.isOpen).and (eventually_ge_atTop bad)).exists
    refine ⟨bad', ?_⟩
    convert (ar.mono sub).restrict le U.isOpen inertia with g
    exact (congrFun (Set.indicator_comp_of_zero (g := fun X : Matrix n n ℚ_[ℓ] => algebraMap _ (PadicAlgCl ℓ) X.trace) (by simp)) g).symm

variable [IsAlgClosed Ω]

theorem tate_mem_deRham : ⇑(tate ℓ Ω) ∈ deRham (ℓ := ℓ) Ω ⊤ := mem_deRham.2 fun e =>
  mem_admissibleAlong.2 (admissible_le_top (mem_admissibleAlong.1 (mem_deRham.1 (normCharacter_mem_deRham (ℓ := ℓ)) e)))

variable (ρ w) in
def twistedDual (g : Gal(Ω/ℚ)) : Matrix n n ℚ_[ℓ] := tate ℓ Ω g ^ w • (ρ g⁻¹)ᵀ

theorem IsDeRhamRep.dual (h : IsDeRhamRep H ρ) (w : ℕ) : IsDeRhamRep H (twistedDual w ρ) where
  one := by simp [twistedDual, h.one]
  mul ha hb := by simp [twistedDual, h.mul (inv_mem hb) (inv_mem ha), smul_smul, mul_pow, mul_comm]
  zero ha := by simp [twistedDual, h.zero (mt inv_mem_iff.1 ha)]
  isOpen := h.isOpen
  continuous := by
    have : Continuous (tate ℓ Ω) := continuous_subtype_val.comp (continuous_normCharacter ..)
    exact (this.pow w).smul (h.continuous.comp continuous_inv).matrix_transpose
  mem a b i j := by
    convert mul_mem (pow_mem (Subalgebra.smul_mem _ tate_mem_deRham (tate ℓ Ω (a * b))) w) (inv_mem_deRham (h.mem b⁻¹ a⁻¹ j i)) with g
    simp [twistedDual, mul_assoc, mul_comm (tate ℓ Ω g)]

theorem IsGeometric.dual (h : IsGeometric H w ρ) : IsGeometric H w (twistedDual w ρ) :=
  ⟨h.toIsDeRhamRep.dual w, h.isArithmetic.imp fun _ ar => by
    simpa only [twistedDual, trace_smul, trace_transpose, smul_eq_mul, map_mul, map_pow, algebraMap_tate] using
      ar.dual (isTate_inverseCyclotomic Ω ℓ)⟩

end FontaineMazurTheory.Local.Periods

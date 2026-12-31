import Gln.Results.Clauses.AbelianVarieties.Statements.HomomorphismSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory AlgebraicGeometry MonObj Matrix

namespace ComplexTorusLattice
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V] (b : Module.Basis (Fin n) ℝ V)

def ratVec : (Fin n → ℚ) →+ V where
  toFun x := b.equivFun.symm fun i => (x i : ℝ)
  map_zero' := by
    rw [LinearEquiv.map_eq_zero_iff]
    ext i
    simp
  map_add' x y := by
    rw [← map_add]
    congr 1
    ext i
    simp

theorem repr_ratVec (x : Fin n → ℚ) (i : Fin n) : b.repr (ratVec b x) i = x i :=
  congrFun (b.equivFun.apply_symm_apply fun i => (x i : ℝ)) i

theorem mem_lattice (v : V) : v ∈ Submodule.span ℤ (Set.range b) ↔ ∀ i, ∃ a : ℤ, b.repr v i = a := by
  rw [b.mem_span_iff_repr_mem ℤ]
  exact forall_congr' fun i => exists_congr fun a => by simp [eq_comm]

theorem exists_int_matrix (T : V →ₗ[ℝ] V) (hT : ∀ v ∈ Submodule.span ℤ (Set.range b), T v ∈ Submodule.span ℤ (Set.range b)) :
    ∃ r : Matrix (Fin n) (Fin n) ℤ, r.map (Int.cast : ℤ → ℝ) = LinearMap.toMatrix b b T := by
  have h : ∀ i j, ∃ a : ℤ, b.repr (T (b j)) i = a := fun i j => (mem_lattice b _).1 (hT _ (Submodule.subset_span ⟨j, rfl⟩)) i
  choose r hr using h
  refine ⟨Matrix.of r, ?_⟩
  ext i j
  simp [LinearMap.toMatrix_apply, hr]

theorem ratVec_mulVec (T : V →ₗ[ℝ] V) (r : Matrix (Fin n) (Fin n) ℤ) (hr : r.map (Int.cast : ℤ → ℝ) = LinearMap.toMatrix b b T) (x : Fin n → ℚ) :
    ratVec b (r.map Int.cast *ᵥ x) = T (ratVec b x) := by
  refine b.ext_elem fun i => ?_
  rw [repr_ratVec, ← LinearMap.toMatrix_mulVec_repr b b, ← hr]
  simp [Matrix.mulVec, dotProduct, repr_ratVec]

theorem exists_denominator (x : Fin n → ℚ) : ∃ m : ℕ, 0 < m ∧ ∀ i, ∃ a : ℤ, (m • x) i = a := by
  refine ⟨∏ i, (x i).den, Finset.prod_pos fun i _ => (x i).den_pos, fun i => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ i)
  refine ⟨c * (x i).num, ?_⟩
  rw [hc, Pi.smul_apply, nsmul_eq_mul, Nat.cast_mul, _root_.mul_comm ((x i).den : ℚ), _root_.mul_assoc, Rat.den_mul_eq_num]
  simp
end ComplexTorusLattice

open ComplexTorusLattice in
theorem torus : St_torus := by
  intro g M _ b e he hk
  let q : Multiplicative (Fin (2 * g) → ℚ) →* M := e.comp (ratVec b).toMultiplicative
  have hq : ∀ x, q (.ofAdd x) = e (.ofAdd (ratVec b x)) := fun _ => rfl
  let I : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) := (LinearMap.lsmul ℂ (Fin g → ℂ) Complex.I).restrictScalars ℝ
  have hI : ∀ v, I v = Complex.I • v := fun _ => rfl
  have hq1 : ∀ x, q (.ofAdd x) = 1 ↔ ∀ i, ∃ a : ℤ, x i = a := fun x => by
    rw [hq, hk, mem_lattice]
    refine forall_congr' fun i => exists_congr fun a => ?_
    rw [repr_ratVec, ← Rat.cast_intCast, Rat.cast_inj]
  refine ⟨q, LinearMap.toMatrix b b I, hq1, fun y => ⟨?_, ?_⟩, ?_, fun u T hT => ?_⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨m, hm, h⟩ := exists_denominator x.toAdd
    exact ⟨m, hm, by rw [← map_pow]; exact (hq1 _).2 h⟩
  · rintro ⟨m, hm, h⟩
    obtain ⟨v, rfl⟩ := he y
    rw [← map_pow] at h
    choose a ha using (mem_lattice b _).1 ((hk (m • v.toAdd)).1 h)
    refine ⟨.ofAdd fun i => (a i : ℚ) / m, ?_⟩
    have hv : ratVec b (fun i => (a i : ℚ) / m) = v.toAdd := b.ext_elem fun i => by
      have h1 := ha i
      rw [map_nsmul, Finsupp.nsmul_apply, nsmul_eq_mul] at h1
      have h2 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
      rw [repr_ratVec]
      push_cast
      rw [← h1]
      field_simp
    rw [hq, hv]
    rfl
  · rw [← LinearMap.toMatrix_comp b b b, ← LinearMap.toMatrix_id b, ← map_neg]
    congr 1
    refine LinearMap.ext fun v => ?_
    simp [hI, smul_smul]
  · have h0 : u 1 = 1 := by simpa using (hT 0).symm
    obtain ⟨r, hr⟩ := exists_int_matrix b T fun v hv => (hk _).1 (by rw [hT, (hk v).2 hv, h0])
    refine ⟨r, fun x => by rw [hq, hq, ratVec_mulVec b T r hr, hT], fun h => ?_, fun h => ?_⟩
    · rw [hr, ← LinearMap.toMatrix_comp b b b, ← LinearMap.toMatrix_comp b b b]
      congr 1
      exact LinearMap.ext h
    · rw [hr, ← LinearMap.toMatrix_comp b b b, ← LinearMap.toMatrix_comp b b b, ← map_neg]
      congr 1
      exact LinearMap.ext h

theorem torsion_points (h₁ : St_count) (h₂ : St_dimension) : St_torsion_points := by
  intro K Ω _ _ _ _ κ A
  let w : specAlong (κ.comp (algebraMap K (AlgebraicClosure K))) ⟶ specAlong (algebraMap K (AlgebraicClosure K)) :=
    Over.homMk (Spec.map (CommRingCat.ofHom κ)) (Spec.map_comp (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) (CommRingCat.ofHom κ)).symm
  let em : A.BarPt →* (specAlong (κ.comp (algebraMap K (AlgebraicClosure K))) ⟶ A.X) := MonoidHom.mk' (fun y => w ≫ y) fun x y => MonObj.comp_mul _ _ _
  have hepi : Epi (Spec.map (CommRingCat.ofHom κ)) := by
    let := κ.toAlgebra
    exact Flat.epi_of_flat_of_surjective (Spec.map (CommRingCat.ofHom (algebraMap (AlgebraicClosure K) Ω)))
  have hl : ∀ y, (em y).left = Spec.map (CommRingCat.ofHom κ) ≫ y.left := fun _ => rfl
  have hinj : Function.Injective em := fun x y h =>
    Over.OverMorphism.ext ((cancel_epi (Spec.map (CommRingCat.ofHom κ))).1 ((hl x).symm.trans ((congrArg (·.left) h).trans (hl y))))
  refine ⟨em, hinj, hl, fun z n hn hz => ?_⟩
  obtain ⟨g, hg, -⟩ := h₂ K A
  have hK : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have c₁ := h₁ K _ (algebraMap K (AlgebraicClosure K)) A g n hg hK
  have c₂ := h₁ K Ω (κ.comp (algebraMap K (AlgebraicClosure K))) A g n hg hK
  have := Nat.finite_of_card_ne_zero (c₂.trans_ne (pow_pos hn _).ne')
  let F : {y : A.BarPt // y ^ n = 1} → {y : specAlong (κ.comp (algebraMap K (AlgebraicClosure K))) ⟶ A.X // y ^ n = 1} :=
    fun y => ⟨em y.1, by rw [← map_pow, y.2, map_one]⟩
  have hF : Function.Injective F := fun x y h => Subtype.ext (hinj (congrArg Subtype.val h))
  obtain ⟨y, hy⟩ := (hF.bijective_of_nat_card_le (c₂.trans c₁.symm).le).2 ⟨z, hz⟩
  exact ⟨y.1, congrArg Subtype.val hy⟩

end MainClauses.AbelianCuspForms

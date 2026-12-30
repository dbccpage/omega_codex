import Gln.GaussianModel.AllRanks.Chain.Structure

noncomputable section
namespace FormsAsCovers.Tube
open Grand Grand.𝔸 NumberField
open Matrix hiding vec
variable {n : ℕ} (c : Chain n)

def ι : (Fin n → ℤ) →+ Euc (Fin n) := .mk' (fun v => WithLp.toLp 2 fun i => v i) fun _ _ => by ext; simp

def diag : (Fin n → ℤ) →+ Fin n → 𝔸 := .mk' (fun v i => v i) fun _ _ => by ext1; simp

variable (n) in
def grid : AddSubgroup (Euc (Fin n)) := ι.range

def points (t : ℝ) : AddSubgroup (Euc (Fin n)) where
  carrier := {u | ∃ x ∈ c.group 1 t, real x = u ∧ finite x ∈ lattice (Fin n) 1}
  zero_mem' := ⟨0, zero_mem _, by simp, by simp⟩
  add_mem' := fun ⟨x, a, b, d⟩ ⟨y, a', b', d'⟩ => ⟨x + y, add_mem a a', by simp [b, b'], by simpa using add_mem d d'⟩
  neg_mem' := fun ⟨x, a, b, d⟩ => ⟨-x, neg_mem a, by simp [b], by simpa using d⟩

def enter (u : Euc (Fin n)) : ℝ := sInf {t | u ∈ points c t}

def stay (L : AddSubgroup (Euc (Fin n))) : Set ℝ := {t | t ∈ c.times 1 ∧ points c t = L}

structure Stays : Prop where
  sharp : c.z = 0
  nonempty : (stay c (grid n)).Nonempty

def start : ℝ := sInf (stay c (grid n))

def stop : ℝ := sSup (stay c (grid n))

def duration : ℝ := stop c - start c

def age (v : Fin n → ℤ) : ℝ := if v = 0 then 0 else start c - enter c (ι v)

def Accurate (N : ℕ) : Prop := ∀ v, ∃ x ∈ c.group 1 (start c), real x = ι v ∧ finite (x - diag v) ∈ lattice (Fin n) N

variable [HasField n]

variable (n) in
structure Coords where
  vec : (Fin (frank n) → 𝓞 (Fld n)) ≃+ (Fin n → ℤ)
  covec : (Fin (frank n) → 𝓞 (Fld n)) ≃+ (Fin n → ℤ)
  tr : 𝓞 (Fld n) →+ ℤ
  pair (w v) : covec w ⬝ᵥ vec v = tr (w ⬝ᵥ v)
  basis : Module.Basis (Fin (fdeg n)) ℤ (𝓞 (Fld n))
  cobasis : Module.Basis (Fin (fdeg n)) ℤ (𝓞 (Fld n))
  vec_restrictionIndexEquiv (v p) : vec v (restrictionIndexEquiv n p) = basis.repr (v p.1) p.2
  covec_restrictionIndexEquiv (v p) : covec v (restrictionIndexEquiv n p) = cobasis.repr (v p.1) p.2
  mat : GL (Fin n) ℚ
  mat_vec (v) : (mat.1 *ᵥ fun i => vec v i) = restrictionCoordinates n fun i => v i

def blocks (b : Module.Basis (Fin (fdeg n)) ℤ (𝓞 (Fld n))) : (Fin (frank n) → 𝓞 (Fld n)) ≃+ (Fin n → ℤ) where
  toFun v i := b.equivFun (v ((restrictionIndexEquiv n).symm i).1) ((restrictionIndexEquiv n).symm i).2
  invFun u i := b.equivFun.symm fun a => u (restrictionIndexEquiv n (i, a))
  left_inv _ := by simp only [Equiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  right_inv _ := by simp only [LinearEquiv.apply_symm_apply, Prod.mk.eta, Equiv.apply_symm_apply]
  map_add' _ _ := by ext; simp

theorem exists_mat (e : (Fin (frank n) → 𝓞 (Fld n)) ≃+ (Fin n → ℤ)) : ∃ g : GL (Fin n) ℚ, ∀ v, (g.1 *ᵥ fun i => e v i) = restrictionCoordinates n fun i => v i := by
  let f : (Fin n → ℤ) →+ Fin n → ℚ := .mk' (fun u => restrictionCoordinates n fun i => e.symm u i) fun _ _ => by rw [← map_add (restrictionCoordinates n), map_add e.symm]; rfl
  let A : Matrix (Fin n) (Fin n) ℚ := .of fun i j => f (Pi.single j 1) i
  have k (u : Fin n → ℤ) : (A *ᵥ fun i => u i) = f u := by
    conv_rhs => rw [pi_eq_sum_univ' u]; simp only [map_sum, map_zsmul]
    ext; simp [A, mulVec, dotProduct, mul_comm]
  have u : IsUnit A := mulVec_surjective_iff_isUnit.1 fun q => by
    obtain ⟨d, z, h⟩ := exists_integral_multiples ℤ ℚ (L := Fld n) (Set.finite_range ((restrictionCoordinates n).symm q)).toFinset
    let v (j) : 𝓞 (Fld n) := ⟨_, h ((restrictionCoordinates n).symm q j) (by simp)⟩
    refine ⟨(d : ℚ)⁻¹ • fun i => (e v i : ℚ), ?_⟩
    rw [mulVec_smul, k, inv_smul_eq_iff₀ (by simpa), Int.cast_smul_eq_zsmul]
    simp only [f, AddMonoidHom.mk'_apply, e.symm_apply_apply]
    exact (map_zsmul (restrictionCoordinates n) d ((restrictionCoordinates n).symm q)).trans (congrArg _ ((restrictionCoordinates n).apply_symm_apply q))
  exact ⟨u.unit, fun v => (k _).trans (by simp [f])⟩

variable [IsPrincipalIdealRing (𝓞 (Fld n))]

variable (n) in
theorem exists_selfDual : ∃ t : 𝓞 (Fld n) →ₗ[ℤ] ℤ, Function.Surjective ((LinearMap.mul ℤ (𝓞 (Fld n))).compr₂ t) := by
  classical
  obtain ⟨δ, e⟩ := (FractionalIdeal.isPrincipal (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (nonZeroDivisors (𝓞 (Fld n))) (Fld n)))).1
  have m (x : Fld n) : (∀ a : 𝓞 (Fld n), ∃ m : ℤ, m = Algebra.trace ℚ _ (x * a)) ↔ ∃ a : 𝓞 (Fld n), a • δ = x := by
    rw [← Submodule.mem_span_singleton, ← e, FractionalIdeal.mem_coe, FractionalIdeal.mem_dual one_ne_zero]
    simp [FractionalIdeal.mem_one_iff]
  choose t h using (m δ).2 ⟨1, one_smul ..⟩
  refine ⟨(AddMonoidHom.mk' t fun a b => Int.cast_injective (α := ℚ) (by simp [h, mul_add])).toIntLinearMap, fun l => ?_⟩
  let x := ((Algebra.traceForm ℚ (Fld n)).toDual (traceForm_nondegenerate ..)).symm ((integralBasis _).constr ℚ fun i => (l (RingOfIntegers.basis _ i) : ℚ))
  have k (a : 𝓞 (Fld n)) : (l a : ℚ) = Algebra.trace ℚ _ (x * a) := by
    rw [← Algebra.traceForm_apply, LinearMap.BilinForm.apply_toDual_symm_apply]
    conv_lhs => rw [← (RingOfIntegers.basis _).sum_repr a]; simp only [map_sum, map_smul]
    simp [integralBasis_repr_apply]
  obtain ⟨a, o⟩ := (m x).1 fun a => ⟨_, k a⟩
  refine ⟨a, LinearMap.ext fun b => Int.cast_injective ((h (a * b)).trans ?_)⟩
  rw [k, ← o, Algebra.smul_def]; congr 1; push_cast; ring

instance : Nonempty (Coords n) := by
  let b := Module.finBasisOfFinrankEq ℤ (𝓞 (Fld n)) (n := fdeg n) (RingOfIntegers.rank _)
  obtain ⟨t, s⟩ := exists_selfDual n
  let e := LinearEquiv.ofBijective _ ⟨OrzechProperty.injective_of_surjective_of_injective b.toDual _ b.toDual_injective s, s⟩
  obtain ⟨g, h⟩ := exists_mat (blocks b)
  refine ⟨blocks b, blocks (b.dualBasis.map e.symm), t, fun w v => ?_, b, b.dualBasis.map e.symm, by simp [blocks], by simp [blocks], g, h⟩
  rw [dotProduct, dotProduct, sum_restrictionIndexEquiv, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← b.sum_repr (v i)]; simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_zsmul]
  simp [blocks, show ∀ x y, e x y = t (x * y) from fun _ _ => rfl, mul_comm]

variable (n) in
def coords : Coords n := Classical.arbitrary _

def view (h : GL (Fin n) 𝔸) : Chain n := (h * ratGL (coords n).mat)⁻¹ • c

def left (i : Fin (frank n)) : ℝ := age c ((coords n).vec (Pi.single i 1))

def right (i : Fin (frank n)) : ℝ := age c.mirror ((coords n).covec (Pi.single i 1))

def term (i : Fin (frank n)) : ℝ := duration c + left c i + right c i

def position (h : GL (Fin n) 𝔸) : ℝ := -Real.log (absDet h)

structure Twice {I : Type} (τ : ℝ) (x : I → ℝ) : Prop where
  le : ∃ i, x i ≤ τ
  lt (j) : x j < τ → ∃ i ≠ j, x i ≤ x j

def Tropical (τ : ℝ → ℝ) : Prop := ∀ h ∈ linearGL n, Stays (view c h) → Twice (τ (position h)) (term (view c h))

end FormsAsCovers.Tube

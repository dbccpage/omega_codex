import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLifts₂
open Matrix
open ShtukaTheory.Abelian (HomologyBasisIndex)
open ComplexMultiplication (Tor)

variable {g n : ℕ}

def third (a : HomologyBasisIndex g → Fin 3) : Tor g := fun i => ((((a i : ℕ) : ℚ) / 3 : ℚ) : AddCircle (1 : ℚ))

theorem nsmul_third (a : HomologyBasisIndex g → Fin 3) : 3 • third a = 0 := by
  funext i
  rw [Pi.smul_apply, third, ← AddCircle.coe_nsmul, Pi.zero_apply, AddCircle.coe_eq_zero_iff]
  exact ⟨(a i : ℕ), by simp only [nsmul_eq_mul, zsmul_eq_mul]; push_cast; ring⟩

theorem third_injective : Function.Injective (third (g := g)) := fun a b h => by
  funext i
  have h1 : ((((a i : ℕ) : ℚ) / 3 - ((b i : ℕ) : ℚ) / 3 : ℚ) : AddCircle (1 : ℚ)) = 0 := by
    rw [AddCircle.coe_sub, sub_eq_zero]
    exact congrFun h i
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff _).1 h1
  have h2 : ((3 * k : ℤ) : ℚ) = (((a i : ℕ) : ℤ) - ((b i : ℕ) : ℤ) : ℤ) := by
    rw [zsmul_eq_mul] at hk
    push_cast
    linarith
  have h3 := Int.cast_injective h2
  have := (a i).2
  have := (b i).2
  apply Fin.ext
  omega

theorem Rules.map {R S : Type} [CommRing R] [CommRing S] {T : Tor g → HomogeneousSquareMatrix n R} (h : Rules T) (φ : R →+* S) :
    Rules fun c => (T c).map φ where
  zero := by rw [h.zero, Matrix.map_one _ φ.map_zero φ.map_one]
  mul c c' hc hc' := by
    obtain ⟨ω, h1, h2⟩ := h.mul c c' hc hc'
    refine ⟨φ ω, by rw [← map_pow, h1, map_one], ?_⟩
    rw [← Matrix.map_mul, h2]
    ext i k
    simp
  comm c hc h0 := by
    obtain ⟨c', ω, h1, h2, h3⟩ := h.comm c hc h0
    refine ⟨c', φ ω, h1, by simpa using congrArg φ h2, ?_⟩
    rw [← Matrix.map_mul, ← Matrix.map_mul, h3]
    ext i k
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]

section
variable {k : Type} [Field k] {T : Tor g → HomogeneousSquareMatrix n k}

theorem Rules.trace_eq_zero (h : Rules T) (h3 : (3 : k) ≠ 0) {c : Tor g} (hc : 3 • c = 0) (h0 : c ≠ 0) : (T c).trace = 0 := by
  obtain ⟨c', ω, h1, h2, h4⟩ := h.comm c hc h0
  obtain ⟨ω', h5, h6⟩ := h.mul c' (-c') h1 (by rw [smul_neg, h1, neg_zero])
  rw [add_neg_cancel, h.zero] at h6
  have hB : T c' * (ω' ^ 5 • T (-c')) = 1 := by
    rw [Matrix.mul_smul, h6, smul_smul, ← pow_succ, h5, one_smul]
  have hB' := mul_eq_one_comm.1 hB
  have h7 := congrArg (fun M => (M * (ω' ^ 5 • T (-c'))).trace) h4
  rw [Matrix.mul_assoc, hB, Matrix.mul_one, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hB',
    Matrix.one_mul, smul_eq_mul] at h7
  have h8 : 3 * (T c).trace = 0 := by linear_combination (ω + 2) * h7 + (T c).trace * h2
  exact (mul_eq_zero.1 h8).resolve_left h3

theorem Rules.linearIndependent (h : Rules T) (h3 : (3 : k) ≠ 0) (hn : n + 1 = 3 ^ g) :
    LinearIndependent k fun a : HomologyBasisIndex g → Fin 3 => T (third a) := by
  rw [Fintype.linearIndependent_iff]
  intro l hl b
  have hb : 3 • (-third b) = 0 := by rw [smul_neg, nsmul_third, neg_zero]
  have h1 := congrArg (fun M => (M * T (-third b)).trace) hl
  simp only [Finset.sum_mul, Matrix.trace_sum, Matrix.zero_mul, Matrix.trace_zero] at h1
  rw [Finset.sum_eq_single b] at h1
  · obtain ⟨ω, h5, h6⟩ := h.mul _ _ (nsmul_third b) hb
    rw [Matrix.smul_mul, h6, add_neg_cancel, h.zero, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, hn,
      smul_eq_mul, smul_eq_mul] at h1
    have hω : ω ≠ 0 := by
      rintro rfl
      simp at h5
    have : ((3 ^ g : ℕ) : k) ≠ 0 := by
      push_cast
      exact pow_ne_zero _ h3
    exact (mul_eq_zero.1 h1).resolve_right (mul_ne_zero hω this)
  · intro a _ hab
    obtain ⟨ω, -, h6⟩ := h.mul _ _ (nsmul_third a) hb
    rw [Matrix.smul_mul, h6, Matrix.trace_smul, Matrix.trace_smul, h.trace_eq_zero h3 (by rw [smul_add, nsmul_third, hb, add_zero])
      fun e => hab (third_injective (add_neg_eq_zero.1 e)), smul_zero, smul_zero]
  · simp

theorem Rules.span_eq_top (h : Rules T) (h3 : (3 : k) ≠ 0) (hn : n + 1 = 3 ^ g) {P : Fin (n + 1) → k} {i : Fin (n + 1)} (hi : P i ≠ 0) :
    Submodule.span k (Set.range fun a : HomologyBasisIndex g → Fin 3 => T (third a) *ᵥ P) = ⊤ := by
  have top := (h.linearIndependent h3 hn).span_eq_top_of_card_eq_finrank' (by
    rw [Module.finrank_matrix, Fintype.card_fun, Fintype.card_sum, Module.finrank_self]
    simp only [Fintype.card_fin]
    rw [hn, pow_add, mul_one])
  have all (M : HomogeneousSquareMatrix n k) : M *ᵥ P ∈ Submodule.span k (Set.range fun a : HomologyBasisIndex g → Fin 3 => T (third a) *ᵥ P) := by
    have hM : M ∈ Submodule.span k (Set.range fun a : HomologyBasisIndex g → Fin 3 => T (third a)) := top ▸ Submodule.mem_top
    induction hM using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact Submodule.subset_span ⟨a, rfl⟩
    | zero => rw [Matrix.zero_mulVec]; exact zero_mem _
    | add x y _ _ hx hy => rw [Matrix.add_mulVec]; exact add_mem hx hy
    | smul a x _ hx => rw [Matrix.smul_mulVec]; exact Submodule.smul_mem _ _ hx
  rw [eq_top_iff]
  intro v _
  convert all (of fun r s => if s = i then v r / P i else 0) using 1
  funext r
  simp [Matrix.mulVec, dotProduct, hi]

theorem Rules.exists_basis (h : Rules T) (h3 : (3 : k) ≠ 0) (hn : n + 1 = 3 ^ g) {P : Fin (n + 1) → k} {i : Fin (n + 1)} (hi : P i ≠ 0) :
    ∃ c : Fin (n + 1) → Tor g, (∀ s, 3 • c s = 0) ∧ IsUnit (of fun r s => (T (c s) *ᵥ P) r) := by
  have := Submodule.exists_fun_fin_finrank_span_eq k (Set.range fun a : HomologyBasisIndex g → Fin 3 => T (third a) *ᵥ P)
  rw [h.span_eq_top h3 hn hi, finrank_top, Module.finrank_fin_fun] at this
  obtain ⟨f, hf, -, li⟩ := this
  choose a ha using hf
  refine ⟨fun s => third (a s), fun s => nsmul_third _, Matrix.linearIndependent_cols_iff_isUnit.1 ?_⟩
  convert li using 1
  funext s
  exact ha s
end

theorem aSpan : ThetaGroupResidueIrreducible := by
  rintro g n O _ _ T P hn h3 h ⟨i, hi⟩
  let φ := IsLocalRing.residue O
  obtain ⟨c, hc, hu⟩ := (h.map φ).exists_basis (by simpa only [map_ofNat] using (h3.map φ).ne_zero) hn (P := φ ∘ P) (i := i)
    (hi.map φ).ne_zero
  refine ⟨c, hc, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det] at hu ⊢
  rw [← isUnit_map_iff φ, RingHom.map_det]
  convert hu using 2
  ext r s
  exact RingHom.map_mulVec φ (T (c s)) P r

end AbelianMotives.ClassicalResults₂.CanonicalLifts₂

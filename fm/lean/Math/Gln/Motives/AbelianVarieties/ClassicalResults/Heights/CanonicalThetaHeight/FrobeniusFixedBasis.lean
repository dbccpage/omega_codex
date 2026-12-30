import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.ValuationRing

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
open ShtukaTheory.Abelian Matrix Polynomial Finset

namespace BasisAux

theorem exists_reduction {p : ℕ} {v : AbsoluteValue Qbar ℝ} (hv : IsPrimeOver p v) :
    ∃ (O : ValuationSubring Qbar) (k : Type) (_ : Field k) (_ : IsAlgClosed k) (_ : CharP k p) (ρ : O →+* k),
      (∀ a, a ∈ O ↔ v a ≤ 1) ∧ (∀ a : O, ρ a ≠ 0 ↔ v a = 1) ∧
      ∀ σ, IsFrob v p σ → ∃ s : O →+* O, (∀ a, (s a : Qbar) = σ a) ∧ ∀ a, ρ (s a) = ρ a ^ p := by
  obtain ⟨O, hO, hm, -, hs, hk⟩ := VersalFamily.val p v hv
  have : Fact p.Prime := ⟨hv.prime⟩
  obtain ⟨ρ, hρ⟩ := hk (AlgebraicClosure (ZMod p))
  refine ⟨O, _, inferInstance, inferInstance, inferInstance, ρ, hO, fun a => ?_, fun σ hσ => ?_⟩
  · rw [Ne, ← RingHom.mem_ker, hρ, hm, not_lt]
    exact ⟨fun h => le_antisymm ((hO _).1 a.2) h, fun h => h.ge⟩
  · obtain ⟨s, h⟩ := hs p σ hσ
    refine ⟨s, fun a => (h a).1, fun a => ?_⟩
    have h2 := (h a).2
    rwa [← hρ, RingHom.mem_ker, map_sub, map_pow, sub_eq_zero] at h2

theorem splits (O : ValuationSubring Qbar) {f : O[X]} (hf : f.Monic) : f.Splits := by
  refine (IsAlgClosed.splits (f.map (algebraMap O Qbar))).of_splits_map_of_injective Subtype.val_injective fun a ha => ?_
  have h : IsIntegral O a := ⟨f, hf, by
    have := (mem_roots'.1 ha).2
    rwa [IsRoot.def, eval_map] at this⟩
  exact IsIntegrallyClosed.isIntegral_iff.1 h

variable {k : Type} [Field k] {p : ℕ}

theorem exists_teichmuller {O : ValuationSubring Qbar} (ρ : O →+* k) {q : ℕ} (hq : 1 < q) {a : k} (ha : a ^ q = a) :
    ∃ ζ : O, ζ ^ q = ζ ∧ ρ ζ = a := by
  have hm : (X ^ q - X : O[X]).Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hq)
  have h0 := (hm.map ρ).ne_zero
  have h1 : a ∈ ((X ^ q - X : O[X]).map ρ).roots := by
    rw [mem_roots h0]
    simp [ha]
  rw [(splits O hm).roots_map_of_ne_zero h0, Multiset.mem_map] at h1
  obtain ⟨ζ, h2, h3⟩ := h1
  have h4 := (mem_roots'.1 h2).2
  refine ⟨ζ, ?_, h3⟩
  simpa [sub_eq_zero] using h4

theorem teichmuller_unique {O : Type} [CommRing O] [IsDomain O] (ρ : O →+* k) {q : ℕ} (hq : (q : k) = 0) {ζ η : O}
    (hζ : ζ ^ q = ζ) (hη : η ^ q = η) (h : ρ ζ = ρ η) : ζ = η := by
  by_contra hne
  have h1 := geom_sum₂_mul ζ η q
  rw [hζ, hη] at h1
  have h2 := congrArg ρ (mul_right_cancel₀ (sub_ne_zero.2 hne) (h1.trans (one_mul _).symm))
  simp only [map_sum, map_mul, map_pow, h, map_one] at h2
  rw [geom_sum₂_self, hq, zero_mul] at h2
  exact zero_ne_one h2

theorem exists_trace_one [IsAlgClosed k] [Fact p.Prime] [CharP k p] {f : ℕ} (hf : 0 < f) :
    ∃ β : k, β ^ p ^ f = β ∧ ∑ i ∈ range f, β ^ p ^ i = 1 := by
  have hp : p.Prime := Fact.out
  have hc : (∑ i ∈ range f, X ^ p ^ i - 1 : k[X]).coeff 1 = 1 := by
    rw [coeff_sub, finsetSum_coeff, sum_eq_single 0]
    · simp [coeff_one]
    · intro i _ hi
      rw [coeff_X_pow, ite_eq_right (Nat.one_lt_pow hi hp.one_lt).ne]
    · intro h
      exact absurd (mem_range.2 hf) h
  have hd := le_degree_of_ne_zero (hc.trans_ne one_ne_zero)
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root (∑ i ∈ range f, X ^ p ^ i - 1 : k[X]) (fun h => by rw [h] at hd; exact absurd hd (by decide))
  have h1 : ∑ i ∈ range f, β ^ p ^ i = 1 := by
    simpa [eval_finsetSum, sub_eq_zero] using hβ
  refine ⟨β, ?_, h1⟩
  have h2 : ∑ i ∈ range f, β ^ p ^ (i + 1) = 1 := by
    have := congrArg (frobenius k p) h1
    simpa only [map_sum, map_one, frobenius_def, ← pow_mul, ← pow_succ] using this
  have h3 := sum_range_succ (fun i => β ^ p ^ i) f
  rw [sum_range_succ', h1, h2, pow_zero, pow_one] at h3
  exact (add_left_cancel h3).symm

theorem reduction_pow {O : Type} [CommRing O] {ρ : O →+* k} {s : O →+* O} (hs : ∀ a, ρ (s a) = ρ a ^ p) (i : ℕ) (a : O) :
    ρ ((s ^ i) a) = ρ a ^ p ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', RingHom.coe_mul, Function.comp_apply, hs, ih, ← pow_mul, ← pow_succ]

theorem exists_matrix [IsAlgClosed k] [Fact p.Prime] [CharP k p] {O : ValuationSubring Qbar} {ρ : O →+* k} {s : O →+* O}
    (hs : ∀ a, ρ (s a) = ρ a ^ p) {f r : ℕ} (hf : 0 < f) (G : Matrix (Fin r) (Fin r) O) (hG : ∀ i j, (s ^ f) (G i j) = G i j)
    (hd : ρ G.det ≠ 0) : ∃ Z : Matrix (Fin r) (Fin r) O, (∀ i j, Z i j ^ p ^ f = Z i j) ∧
      ρ.mapMatrix (∑ m ∈ range f, (G * Z).map ⇑(s ^ m)) = 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨β, hβ, hβ1⟩ := exists_trace_one (k := k) (p := p) hf
  rw [RingHom.map_det] at hd
  have h1 := Matrix.mul_nonsing_inv _ hd.isUnit
  have h2 : (iterateFrobenius k p f).mapMatrix (ρ.mapMatrix G) = ρ.mapMatrix G := by
    ext i j
    change ρ (G i j) ^ p ^ f = ρ (G i j)
    rw [← reduction_pow hs, hG]
  have h3 := congrArg (iterateFrobenius k p f).mapMatrix h1
  rw [map_mul, map_one, h2] at h3
  have h4 := Matrix.inv_eq_right_inv h3
  have h5 (i j) : (β * (ρ.mapMatrix G)⁻¹ i j) ^ p ^ f = β * (ρ.mapMatrix G)⁻¹ i j := by
    rw [mul_pow, hβ]
    congr 1
    exact (congrFun (congrFun h4 i) j).symm
  choose Z hZ hZ' using fun i j => exists_teichmuller ρ (Nat.one_lt_pow hf.ne' hp.one_lt) (h5 i j)
  refine ⟨Matrix.of Z, hZ, ?_⟩
  have h6 : ρ.mapMatrix (G * Matrix.of Z) = β • 1 := by
    have : ρ.mapMatrix (Matrix.of Z) = β • (ρ.mapMatrix G)⁻¹ := Matrix.ext hZ'
    rw [map_mul, this, Matrix.mul_smul, h1]
  ext i j
  have h7 : ρ ((G * Matrix.of Z) i j) = β * (1 : Matrix (Fin r) (Fin r) k) i j := congrFun (congrFun h6 i) j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, map_sum]
  simp only [Matrix.map_apply, reduction_pow hs, h7]
  by_cases h : i = j
  · subst h
    simpa using hβ1
  · simp [Matrix.one_apply_ne h, hp.ne_zero]

theorem iterate_factorial {α : Type} {F : α → α} (hF : Function.Injective F) {S : Finset α} {s : ℕ} (hs : S.card ≤ s)
    (hS : ∀ x ∈ S, F x ∈ S) {x : α} (hx : x ∈ S) : F^[s.factorial] x = x := by
  let F' : S → S := fun y => ⟨F y, hS _ y.2⟩
  have h1 : Function.Injective F' := fun a b h => Subtype.ext (hF (congrArg Subtype.val h))
  have h2 := Function.isPeriodicPt_factorial_card_of_mem_periodicPts (h1.mem_periodicPts ⟨x, hx⟩)
  rw [Fintype.card_coe] at h2
  have h3 : Function.Semiconj Subtype.val F' F := fun _ => rfl
  exact ((h2.trans_dvd (Nat.factorial_dvd_factorial hs)).map h3).eq

theorem root_of_pow {K : Type} [Field K] {ζ : K} {q : ℕ} (hq : 1 < q) (h : ζ ^ q = ζ) : Root ζ := by
  by_cases h0 : ζ = 0
  · exact Or.inl h0
  · refine Or.inr ⟨q - 1, by omega, mul_right_cancel₀ h0 ?_⟩
    rw [← pow_succ, Nat.sub_add_cancel hq.le, h, one_mul]

end BasisAux

open BasisAux in
theorem lBasis : LBasis := by
  intro r s
  refine ⟨s.factorial * r, fun p v S Γ₀ hv hS hint hF hcol hdet => ?_⟩
  have hf := s.factorial_pos
  suffices h : ∃ Γ : Matrix (Fin r) (Fin r) Qbar, v Γ.det = 1 ∧ (∀ σ, IsFrob v p σ → Γ.map σ = Γ) ∧
      ∀ j, ∃ (ζ : Fin s.factorial × Fin r → Qbar) (P : Fin s.factorial × Fin r → Fin r → Qbar),
        (∀ k, Root (ζ k) ∧ P k ∈ S) ∧ Γᵀ j = ∑ k, ζ k • P k by
    obtain ⟨Γ, h1, h2, h3⟩ := h
    refine ⟨Γ, h1, h2, fun j => ?_⟩
    obtain ⟨ζ, P, h4, h5⟩ := h3 j
    exact ⟨ζ ∘ finProdFinEquiv.symm, P ∘ finProdFinEquiv.symm, fun k => h4 _,
      h5.trans (finProdFinEquiv.symm.sum_comp fun k => ζ k • P k).symm⟩
  by_cases hex : ∃ σ, IsFrob v p σ
  swap
  · refine ⟨Γ₀, hdet, fun σ hσ => absurd ⟨σ, hσ⟩ hex, fun j => ?_⟩
    refine ⟨fun k => if k = (⟨0, hf⟩, j) then 1 else 0, fun _ => Γ₀ᵀ j, fun k => ⟨?_, hcol j⟩, by simp⟩
    by_cases h : k = (⟨0, hf⟩, j)
    · exact Or.inr ⟨1, one_pos, by simp [h]⟩
    · exact Or.inl (ite_eq_right h)
  obtain ⟨σ₀, hσ₀⟩ := hex
  obtain ⟨O, k, _, _, _, ρ, hO, hρ, hs⟩ := exists_reduction hv
  have : Fact p.Prime := ⟨hv.prime⟩
  obtain ⟨s₀, hs₀, hs₀'⟩ := hs σ₀ hσ₀
  let G : Matrix (Fin r) (Fin r) O := Matrix.of fun i j => ⟨Γ₀ i j, (hO _).2 (hint _ (hcol j) i)⟩
  let F : (Fin r → Qbar) → Fin r → Qbar := fun P => σ₀ ∘ P
  have hFS : ∀ P ∈ S, F P ∈ S := fun P hP => (hF σ₀ σ₀ hσ₀ hσ₀ P hP).1
  have hit (m : ℕ) (j) : F^[m] (Γ₀ᵀ j) ∈ S ∧ ∀ i, F^[m] (Γ₀ᵀ j) i = (s₀ ^ m) (G i j) := by
    induction m with
    | zero => exact ⟨hcol j, fun _ => rfl⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨hFS _ ih.1, fun i => ?_⟩
      rw [pow_succ', RingHom.coe_mul, Function.comp_apply, hs₀, ← ih.2]
      rfl
  have hG (i j) : (s₀ ^ s.factorial) (G i j) = G i j := by
    apply Subtype.ext
    rw [← (hit _ j).2, iterate_factorial (F := F) σ₀.injective.comp_left hS hFS (hcol j)]
    rfl
  have hd : ρ G.det ≠ 0 := by
    rw [hρ, ← hdet]
    exact congrArg v (O.subtype.map_det G)
  obtain ⟨Z, hZ, hZ'⟩ := exists_matrix hs₀' hf G hG hd
  have hq : 1 < p ^ s.factorial := Nat.one_lt_pow hf.ne' hv.prime.one_lt
  have hq' : ((p ^ s.factorial : ℕ) : k) = 0 := by
    rw [Nat.cast_pow, CharP.cast_eq_zero, zero_pow hf.ne']
  have hr (t : O →+* O) {ζ : O} (h : ζ ^ p ^ s.factorial = ζ) : t ζ ^ p ^ s.factorial = t ζ := by rw [← map_pow, h]
  refine ⟨O.subtype.mapMatrix (∑ m ∈ range s.factorial, (G * Z).map ⇑(s₀ ^ m)), ?_, fun σ hσ => ?_, fun j => ?_⟩
  · rw [← RingHom.map_det]
    refine (hρ _).1 ?_
    rw [RingHom.map_det, hZ', det_one]
    exact one_ne_zero
  · obtain ⟨t, ht, ht'⟩ := hs σ hσ
    ext i j
    refine (ht _).symm.trans (congrArg Subtype.val ?_)
    have h1 (m : ℕ) : t ((s₀ ^ m) ((G * Z) i j)) = (s₀ ^ (m + 1)) ((G * Z) i j) := by
      rw [pow_succ', RingHom.coe_mul, Function.comp_apply]
      simp only [Matrix.mul_apply, map_sum, map_mul]
      refine sum_congr rfl fun l _ => ?_
      congr 1
      · apply Subtype.ext
        rw [ht, hs₀, ← (hit m l).2]
        exact congrFun (hF σ σ₀ hσ hσ₀ _ (hit m l).1).2 i
      · exact teichmuller_unique ρ hq' (hr _ (hr _ (hZ l j))) (hr _ (hr _ (hZ l j))) (by rw [ht', hs₀'])
    have h2 : (s₀ ^ s.factorial) ((G * Z) i j) = (G * Z) i j := by
      simp only [Matrix.mul_apply, map_sum, map_mul, hG]
      refine sum_congr rfl fun l _ => ?_
      congr 1
      exact teichmuller_unique ρ hq' (hr _ (hZ l j)) (hZ l j) (by rw [reduction_pow hs₀', ← map_pow, hZ])
    have h3 := sum_range_succ (fun m => (s₀ ^ m) ((G * Z) i j)) s.factorial
    rw [sum_range_succ', h2, pow_zero, RingHom.coe_one, id] at h3
    simp only [Matrix.sum_apply, Matrix.map_apply, map_sum, h1]
    exact add_right_cancel h3
  · refine ⟨fun m => (s₀ ^ (m.1 : ℕ)) (Z m.2 j), fun m => F^[m.1] (Γ₀ᵀ m.2), fun m => ⟨root_of_pow hq ?_, (hit _ _).1⟩, ?_⟩
    · exact congrArg Subtype.val (hr _ (hZ m.2 j))
    · funext i
      rw [Finset.sum_apply, Fintype.sum_prod_type, transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply,
        map_sum, sum_range]
      refine sum_congr rfl fun m _ => ?_
      simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, Pi.smul_apply, smul_eq_mul, (hit _ _).2]
      exact sum_congr rfl fun l _ => mul_comm _ _

end AbelianMotives.ClassicalResults₂.CanonicalThetaHeight

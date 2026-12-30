import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open Matrix NumberField

namespace PairAlg
variable {N n : ℕ}

theorem rat_mul (x y : SquareMatrix₁₄ N ℚ) : rat ℂ (x * y) = rat ℂ x * rat ℂ y := Matrix.map_mul (f := Rat.castHom ℂ)

def extend (μ : SquareMatrix₁₄ N ℚ →ₗ[ℚ] ℂ) (τ : ℂ →+* ℂ) : SquareMatrix₁₄ N ℂ →ₗ[ℂ] ℂ where
  toFun x := ∑ i, ∑ j, x i j * τ (μ (single i j 1))
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum, mul_assoc]

theorem extend_rat (μ : SquareMatrix₁₄ N ℚ →ₗ[ℚ] ℂ) (τ : ℂ →+* ℂ) (x : SquareMatrix₁₄ N ℚ) : extend μ τ (rat ℂ x) = τ (μ x) := by
  conv_rhs => rw [matrix_eq_sum_single x]
  simp only [map_sum]
  change ∑ i, ∑ j, (x i j : ℂ) * τ (μ (single i j 1)) = _
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show single i j (x i j) = x i j • single i j (1 : ℚ) by simp, map_smul, Rat.smul_def, map_mul, map_ratCast]

theorem span_two {M : Type} [AddCommGroup M] [Module ℂ M] (S : Set (SquareMatrix₁₄ N ℂ)) (f : SquareMatrix₁₄ N ℂ →ₗ[ℂ] SquareMatrix₁₄ N ℂ →ₗ[ℂ] M)
    (h : ∀ x ∈ S, ∀ y ∈ S, f x y = 0) {x y : SquareMatrix₁₄ N ℂ} (hx : x ∈ Submodule.span ℂ S) (hy : y ∈ Submodule.span ℂ S) : f x y = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy => exact h x hx y hy
    | zero => simp
    | add y y' _ _ a b => simp [a, b]
    | smul c y _ a => simp [a]
  | zero => simp
  | add y y' _ _ a b => simp [a, b]
  | smul c y _ a => simp [a]

theorem conj_mem (S : Set (SquareMatrix₁₄ N ℚ)) (c : ℂ →+* ℂ) {x : SquareMatrix₁₄ N ℂ} (hx : x ∈ Submodule.span ℂ (rat ℂ '' S)) :
    x.map c ∈ Submodule.span ℂ (rat ℂ '' S) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    exact Submodule.subset_span ⟨y, hy, by ext i j; simp⟩
  | zero => rw [Matrix.map_zero _ (map_zero c)]; exact zero_mem _
  | add y y' _ _ a b => rw [Matrix.map_add _ (map_add c)]; exact add_mem a b
  | smul t y _ a =>
    rw [show (t • y).map c = c t • y.map c by ext i j; simp]
    exact Submodule.smul_mem _ _ a

theorem conj_eigen (c : ℂ →+* ℂ) (x : SquareMatrix₁₄ N ℚ) (a : ℂ) (M : Matrix (Fin N) (Fin n) ℂ) (h : rat ℂ x * M = a • M) :
    rat ℂ x * M.map c = c a • M.map c := by
  have := congrArg (fun M => M.map c) h
  simp only [Matrix.map_mul] at this
  rw [show (rat ℂ x).map c = rat ℂ x by ext i j; simp] at this
  rw [this]; ext i j; simp

theorem ne_zero (hn : 0 < n) {A : Matrix (Fin N) (Fin n) ℂ} {B : Matrix (Fin n) (Fin N) ℂ} (h : B * A = 1) : A ≠ 0 := by
  rintro rfl
  have := congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩
  simp at this

section
variable {K : Subfield ℂ} {d : ℕ} {W : K → SquareMatrix₁₄ N ℂ} {A : Fin d → Matrix (Fin N) (Fin n) ℂ} {B : Fin d → Matrix (Fin n) (Fin N) ℂ}

theorem sum_eigen (s : Finset K) (c : K → ℂ) (M : Matrix (Fin N) (Fin n) ℂ) (h : ∀ a : K, W a * M = (a : ℂ) • M) :
    (∑ a ∈ s, c a • W a) * M = (∑ a ∈ s, c a * a) • M := by
  simp [Matrix.sum_mul, h, Finset.sum_smul, smul_smul]

theorem coeff (hn : 0 < n) (hd : 0 < d) (h1 : ∀ k, B k * A k = 1) (h0 : ∀ k l, k ≠ l → B k * A l = 0)
    (he : ∀ k (a : K), W a * A k = (a : ℂ) • A k) (hs : ∑ k, A k * B k ∈ Submodule.span ℂ (Set.range W)) :
    ∃ (s : Finset K) (c : K → ℂ), ∑ k, A k * B k = ∑ a ∈ s, c a • W a ∧ ∑ a ∈ s, c a * a = 1 := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hs
  refine ⟨c.support, c, hc.symm, ?_⟩
  have e := sum_eigen c.support c _ (he ⟨0, hd⟩)
  have e' : (∑ k, A k * B k) * A ⟨0, hd⟩ = (1 : ℂ) • A ⟨0, hd⟩ := by
    rw [Matrix.sum_mul, Finset.sum_eq_single ⟨0, hd⟩]
    · rw [Matrix.mul_assoc, h1, Matrix.mul_one, one_smul]
    · intro k _ hk
      rw [Matrix.mul_assoc, h0 _ _ hk, Matrix.mul_zero]
    · simp
  rw [← hc] at e'
  exact smul_left_injective ℂ (ne_zero hn (h1 _)) (e.symm.trans e')

theorem eigen_sum (he : ∀ k (a : K), W a * A k = (a : ℂ) • A k) (a : K) : W a * ∑ k, A k * B k = (a : ℂ) • ∑ k, A k * B k := by
  simp [Matrix.mul_sum, ← Matrix.mul_assoc, he, Finset.smul_sum]

theorem value [NumberField K] (hW : ∀ a b, W (a * b) = W a * W b) (e : SquareMatrix₁₄ N ℂ) (s : Finset K) (c : K → ℂ) (hs : e = ∑ a ∈ s, c a • W a)
    (h1 : ∑ a ∈ s, c a * a = 1) (he : ∀ a : K, W a * e = (a : ℂ) • e) (ν : SquareMatrix₁₄ N ℂ →ₗ[ℂ] ℂ) (τ : ℂ →+* ℂ) (m : (K →+* ℂ) → ℂ)
    (hν : ∀ a, ν (W a) = ∑ φ : K →+* ℂ, m φ * τ (φ a)) (φ₀ : K →+* ℂ) (h₀ : ∀ a, τ (φ₀ a) = a) : ν e = m φ₀ := by
  classical
  have li := (linearIndependent_monoidHom K ℂ).comp (fun φ : K →+* ℂ => ((τ.comp φ : K →+* ℂ) : K →* ℂ))
    fun φ φ' h => RingHom.ext fun a => τ.injective (DFunLike.congr_fun h a)
  have := Fintype.linearIndependent_iff.1 li (fun φ => m φ * (∑ a ∈ s, c a * τ (φ a)) - if φ = φ₀ then ν e else 0) ?_ φ₀
  · simp only [h₀, h1, ite_true, mul_one] at this
    exact (sub_eq_zero.1 this).symm
  · funext b
    have e1 : ν (W b * e) = b * ν e := by rw [he, map_smul, smul_eq_mul]
    have e2 : ν (W b * e) = ∑ φ : K →+* ℂ, m φ * (∑ a ∈ s, c a * τ (φ a)) * τ (φ b) := by
      rw [hs]
      simp only [Finset.mul_sum, mul_smul_comm, ← hW, map_sum, map_smul, hν, smul_eq_mul, Finset.sum_mul, map_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [Finset.sum_apply]
    change ∑ φ : K →+* ℂ, (m φ * (∑ a ∈ s, c a * τ (φ a)) - if φ = φ₀ then ν e else 0) * τ (φ b) = 0
    simp only [sub_mul, Finset.sum_sub_distrib, ← e2, e1, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, h₀]
    ring
end
end PairAlg
open PairAlg

theorem stPairAlg (hI : StIso) : StPairAlg := by
  intro F E _ _ N n d d' D μ z w r m A B hn hd hd' htr hz hw descentField1 hμz hμw h1 hD hzA hwA hse hsπ h0 h0'
  have : Countable F := Countable.of_equiv _ (Module.finBasis ℚ F).equivFun.toEquiv.symm
  have hZ (a b : F) : rat ℂ (z (a * b)) = rat ℂ (z a) * rat ℂ (z b) := by rw [map_mul, rat_mul]
  have hW (a b : E) : rat ℂ (w (a * b)) = rat ℂ (w a) * rat ℂ (w b) := by rw [map_mul, rat_mul]
  obtain ⟨s, c, hs, hc⟩ := coeff hn hd (fun k => h1 (.inl k)) h0 hzA hse
  obtain ⟨s', c', hs', hc'⟩ := coeff hn hd' (fun k => h1 (.inr k)) h0' hwA hsπ
  have le : E ≤ F := by
    intro x hx
    refine hI.2 F x fun σ hσ => ?_
    set a : E := ⟨x, hx⟩
    set τ : ℂ →+* ℂ := (σ : ℂ ≃+* ℂ).toRingHom
    set l : Fin d ⊕ Fin d' := .inl ⟨0, hd⟩
    set l' : Fin d ⊕ Fin d' := .inr ⟨0, hd'⟩
    have one (k) : (B k).map τ * (A k).map τ = 1 := by
      rw [← Matrix.map_mul, h1, Matrix.map_one _ (map_zero τ) (map_one τ)]
    have e1 : (∑ k, A (.inl k) * B (.inl k)) * (A l).map τ = (A l).map τ := by
      rw [hs, sum_eigen, hc, one_smul]
      intro b
      rw [conj_eigen τ _ _ _ (hzA _ b), show τ b = b from hσ b b.2]
    obtain ⟨k, hk⟩ : ∃ k, B (.inl k) * (A l).map τ ≠ 0 := by
      by_contra! h
      refine ne_zero hn (one l) ?_
      rw [← e1]
      simp [Matrix.sum_mul, Matrix.mul_assoc, h]
    have e2 : B l' * ∑ k, A (.inr k) * B (.inr k) = B l' := by
      rw [Matrix.mul_sum, Finset.sum_eq_single ⟨0, hd'⟩]
      · rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
      · intro k _ hk
        rw [← Matrix.mul_assoc, h0' _ _ hk.symm, Matrix.zero_mul]
      · simp
    have e3 (b : E) : B l' * rat ℂ (w b) = (b : ℂ) • B l' := by
      have : (∑ k, A (.inr k) * B (.inr k)) * rat ℂ (w b) = rat ℂ (w b) * ∑ k, A (.inr k) * B (.inr k) := by
        rw [hs']
        simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← hW, mul_comm b]
      conv_lhs => rw [← e2, Matrix.mul_assoc, this, eigen_sum (W := fun a => rat ℂ (w a)) hwA, Matrix.mul_smul, e2]
    have e4 := span_two _ ((LinearMap.mul ℂ (SquareMatrix₁₄ N ℂ)).compr₂ (LinearMap.mulLeftRight ℂ (rat ℂ (w a), rat ℂ (w 1)) -
      LinearMap.mulLeftRight ℂ (rat ℂ (w 1), rat ℂ (w a)))) ?_ (hD l' (.inl k)) (conj_mem _ τ (hD l l'))
    · simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.sub_apply, LinearMap.mulLeftRight_apply, sub_eq_zero,
        Matrix.map_mul] at e4
      have e5 (b b' : E) : B l' * (rat ℂ (w b) * (A l' * B (.inl k) * ((A l).map τ * (B l').map τ)) * rat ℂ (w b')) * (A l').map τ =
          ((b : ℂ) * τ b') • (B (.inl k) * (A l).map τ) := by
        calc _ = (B l' * rat ℂ (w b)) * A l' * (B (.inl k) * (A l).map τ) * ((B l').map τ * (rat ℂ (w b') * (A l').map τ)) := by
              simp only [Matrix.mul_assoc]
          _ = _ := by
              rw [e3, conj_eigen τ _ _ _ (hwA _ b'), Matrix.smul_mul, h1, Matrix.mul_smul, one]
              simp [smul_smul, mul_comm]
      have e6 := e5 a 1
      rw [e4, e5] at e6
      change τ a = a
      simpa using smul_left_injective ℂ hk e6
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.sub_apply, LinearMap.mulLeftRight_apply, sub_eq_zero,
        ← rat_mul]
      rw [descentField1 a _ (D.mul_mem hp hq)]
  refine ⟨le, fun φ => ?_⟩
  obtain ⟨Φ, hΦ⟩ := hI.1 ℂ ∅ F φ F.subtype
    (fun x => isAlgebraic_algebraMap (⟨x, Subalgebra.algebraMap_mem _ x⟩ : Algebra.adjoin ℂ ((∅ : Finset ℂ) : Set ℂ)))
    φ.injective F.subtype.injective
  set ν := extend μ Φ.toRingHom
  have v1 := value hZ _ s c hs hc (eigen_sum hzA) ν Φ.toRingHom (fun φ => (d * r φ : ℕ))
    (fun a => by rw [extend_rat, hμz]; simp) φ hΦ
  have v2 := value hW _ s' c' hs' hc' (eigen_sum hwA) ν Φ.toRingHom (fun φ => m φ)
    (fun a => by rw [extend_rat, hμw]; simp) (φ.comp (Subfield.inclusion le)) (fun a => hΦ _)
  have same (k l) : ν (A k * B k) = ν (A l * B l) := by
    have := span_two _ ((LinearMap.mul ℂ (SquareMatrix₁₄ N ℂ) - (LinearMap.mul ℂ (SquareMatrix₁₄ N ℂ)).flip).compr₂ ν) ?_ (hD k l) (hD l k)
    · simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.sub_apply, LinearMap.flip_apply, map_sub, sub_eq_zero] at this
      have e (k l) : A k * B l * (A l * B k) = A k * B k := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (B l), h1, Matrix.one_mul]
      rwa [e, e] at this
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.sub_apply, LinearMap.flip_apply, map_sub, sub_eq_zero,
        ← rat_mul]
      rw [extend_rat, extend_rat, htr p hp q hq]
  rw [map_sum, Finset.sum_congr rfl fun k _ => same _ (.inl ⟨0, hd⟩)] at v1 v2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] at v1 v2
  rw [mul_left_cancel₀ (Nat.cast_ne_zero.2 hd.ne') v1] at v2
  exact_mod_cast v2.symm

end AbelianMotives.ClassicalResults₂.HalfTwist₂

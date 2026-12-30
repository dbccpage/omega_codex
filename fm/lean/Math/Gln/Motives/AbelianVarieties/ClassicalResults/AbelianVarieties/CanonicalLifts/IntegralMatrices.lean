import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.TorsionPoints

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLifts₂
open Matrix
open ShtukaTheory.Abelian (Same HomologyBasisIndex Qbar intMat Family)
open ComplexMultiplication (Mx Tor cls act point Induces Carries Conj)
open SiegelFamily (Pts Frames)

namespace IntegralAux

theorem root (orb : AOrbit) (O : ValuationSubring Qbar) (e : Qbar →+* ℂ) (u : O) {w : ℂ} {k : ℕ} (hk : 0 < k) (h : w ^ k = e u) :
    ∃ l : O, e l = w := by
  have alg : w ∈ Set.range e := by
    refine orb e w ((Polynomial.nthRoots k (e u)).toFinset.finite_toSet.countable.mono ?_)
    rintro _ ⟨τ, hτ, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots hk, ← map_pow, h]
    exact RingHom.congr_fun hτ _
  obtain ⟨l, rfl⟩ := alg
  have hl : l ^ k = u := e.injective (by rw [map_pow, h])
  refine ⟨⟨l, ?_⟩, rfl⟩
  rw [← O.valuation_le_one_iff, ← pow_le_one_iff hk.ne', ← map_pow, hl]
  exact O.valuation_le_one u

theorem primitive {n : ℕ} (O : ValuationSubring Qbar) (Q : Fin (n + 1) → Qbar) (hQ : Q ≠ 0) :
    ∃ (c : Qbar) (P : Fin (n + 1) → O), c ≠ 0 ∧ (∃ i, IsUnit (P i)) ∧ ∀ i, (P i : Qbar) = c * Q i := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (Q i)
  have h0 : Q i ≠ 0 := fun z => hQ (funext fun k => by
    have := hi k
    rw [z, map_zero, le_zero_iff] at this
    exact (map_eq_zero _).1 this)
  refine ⟨(Q i)⁻¹, fun k => ⟨(Q i)⁻¹ * Q k, ?_⟩, inv_ne_zero h0, ⟨i, ?_⟩, fun _ => rfl⟩
  · obtain ⟨a, ha⟩ := (O.valuation_le_iff _ _).1 (hi k)
    rw [← ha, mul_comm (a : Qbar), inv_mul_cancel_left₀ h0]
    exact a.2
  · exact ⟨1, Subtype.ext (inv_mul_cancel₀ h0).symm⟩

theorem third {g : ℕ} {c : Tor g} (h : 3 • c = 0) : ∃ a : HomologyBasisIndex g → ℤ, cls (fun i => (a i : ℚ) / (3 : ℕ)) = c := by
  obtain ⟨b, rfl⟩ := CalcAux.cls_surj c
  have h3 : cls (b + b + b) = cls 0 := by
    rw [CalcAux.cls_add, CalcAux.cls_add, CalcAux.cls_zero, ← h, three'_nsmul]
  choose a ha using CalcAux.cls_eq.1 h3
  refine ⟨a, congrArg cls (funext fun i => ?_)⟩
  have := ha i
  simp only [Pi.add_apply, Pi.zero_apply] at this
  push_cast
  linarith

variable {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ} {X : Family ℓ g}

theorem scalar (mv : FMoves) (ca : Calc X) (Φ : Frames X 3) (z : Pts X) {M : HomogeneousSquareMatrix X.n ℂ} (hM : IsUnit M)
    (h : ∀ t P, IsPt X z t P → IsPt X z t (M *ᵥ P)) : ∃ C : ℂ, C • M = 1 := by
  have one : intMat ℝ (1 : Mx g ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  have act1 (t : Tor g) : act 1 t = t := funext fun i => by
    simp [act, Matrix.one_apply]
  have m := (ca.moves (L := LinearMap.id) 0 z.2 z.2 isUnit_one hM (fun a => by rw [one, one_mulVec]; rfl)).2
    fun t P hP => by
      rw [CalcAux.cls_zero, add_zero] at hP
      rw [act1]
      exact h t P hP
  have z0 : (fun i => ((0 : HomologyBasisIndex g → ℚ) i : ℝ)) = 0 := funext fun i => by simp
  rw [z0] at m
  obtain ⟨-, -, C, -, hC⟩ := mv ℓ g X Φ z z M 0 1 m
  refine ⟨C, Matrix.ext fun i k => sub_eq_zero.1 ?_⟩
  refine Fintype.linearIndependent_iff.1 (Φ.fr z).indep ((C • M - 1) i) (funext fun w => ?_) k
  obtain ⟨a, rfl⟩ := (X.period z).surjective w
  have := hC a
  rw [one, one_mulVec, map_zero, inner_zero_left, mul_zero, neg_zero, Complex.exp_zero, mul_one, add_zero] at this
  have e : (C • M - 1) *ᵥ (Φ.fr z).θ (X.period z a) = 0 := by
    rw [sub_mulVec, one_mulVec, smul_mulVec, ← this, sub_self]
  have := congrFun e i
  simpa [mulVec, dotProduct] using this

theorem origin (orb : AOrbit) (ca : Calc X) (cj : Conj X) {x : Fin X.m → Qbar} (e : Qbar →+* ℂ) (on : X.IsPointOfBase (e ∘ x)) :
    ∃ Q : Fin (X.n + 1) → Qbar, IsPt X (e ∘ x) 0 (e ∘ Q) := by
  obtain ⟨P', hP'⟩ := ca.ex _ 0 on
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (ca.ne hP')
  have hi' : P' i ≠ 0 := hi
  obtain ⟨P, hP, h1⟩ : ∃ P, IsPt X (e ∘ x) 0 P ∧ P i = 1 := ⟨_, ca.smul hP' (inv_ne_zero hi'), inv_mul_cancel₀ hi'⟩
  have key (k) : P k ∈ Set.range e := by
    refine orb e _ ((Set.countable_singleton (P k)).mono ?_)
    rintro _ ⟨τ, hτ, rfl⟩
    obtain ⟨κ, hκ, -⟩ := cj _ τ on
    have fix : τ ∘ e ∘ x = e ∘ x := funext fun j => RingHom.congr_fun hτ _
    have := ca.conj hκ hP
    rw [fix, map_zero] at this
    have mi := CalcAux.minors ((ca.same on this hP).2 rfl) k i
    simpa [h1] using mi
  choose Q hQ using key
  exact ⟨Q, (funext hQ : e ∘ Q = P) ▸ hP⟩

theorem matrix (mv : FMoves) (orb : AOrbit) (ca : Calc X) (Φ : Frames X 3) (li : CanonicalThetaHeight.Lin Φ) (O : ValuationSubring Qbar)
    {x : Fin X.m → Qbar} (e : Qbar →+* ℂ) (on : X.IsPointOfBase (e ∘ x)) (int : ∀ i, x i ∈ O) {ι T} (H : Heis X (e ∘ x) ι T) {c : Tor g}
    (hc : 3 • c = 0) : ∃ S : HomogeneousSquareMatrix X.n O, T c = S.map (e.comp O.subtype) := by
  obtain ⟨a, ha⟩ := third hc
  obtain ⟨U, hU, hw⟩ := li O x e ⟨_, on⟩ a rfl int
  set f := (e.comp O.subtype).mapMatrix (m := Fin (X.n + 1)) with hf
  have hU' : IsUnit (f U) := hU.map f
  have hT : IsUnit (T c) := IsUnit.of_pow_eq_one (H.cube c hc) (by norm_num)
  have add (t P) (hP : IsPt X (e ∘ x) t P) : IsPt X (e ∘ x) (t + c) (f U *ᵥ P) := by
    obtain ⟨b, rfl, hP⟩ := hP
    refine ⟨b + fun i => (a i : ℚ) / (3 : ℕ), by rw [CalcAux.cls_add, ha], ?_⟩
    have s₁ := CalcAux.mulVec_same hU' (CalcAux.trans hP (Φ.theta ⟨_, on⟩ _))
    have s₂ := CalcAux.trans s₁ (CalcAux.symm (hw _))
    have s₃ := CalcAux.trans s₂ (CalcAux.symm (Φ.theta ⟨_, on⟩ _))
    rw [Φ.period, CanonicalThetaHeight.rat, ← map_add] at s₃
    have : (fun i => (((b + fun i => (a i : ℚ) / (3 : ℕ) : HomologyBasisIndex g → ℚ) i : ℚ) : ℝ)) =
        (fun i => (b i : ℝ)) + fun i => (((a i : ℚ) / (3 : ℕ) : ℚ) : ℝ) := funext fun i => Rat.cast_add _ _
    rw [point, this]
    exact s₃
  obtain ⟨C, hC⟩ := scalar mv ca Φ ⟨_, on⟩ (hT.mul (hT.mul hU')) fun t P hP => by
    have := H.add c _ _ hc (H.add c _ _ hc (add t P hP))
    rw [mulVec_mulVec, mulVec_mulVec, mul_assoc, add_assoc, add_assoc, ← three_nsmul, hc, add_zero] at this
    exact this
  have hTU : T c = C • f U := by
    rw [← mul_one (T c), ← hC, Matrix.mul_smul, ← mul_assoc, ← mul_assoc, ← pow_three', H.cube c hc, one_mul]
  obtain ⟨V, hV⟩ := (hU.pow 3).exists_right_inv
  have h3 : f V = C ^ 3 • (1 : HomogeneousSquareMatrix X.n ℂ) := by
    have : T c ^ 3 * f V = C ^ 3 • 1 := by rw [hTU, smul_pow, Matrix.smul_mul, ← map_pow, ← map_mul, hV, map_one]
    rwa [H.cube c hc, one_mul] at this
  obtain ⟨l, hl⟩ := root orb O e (V 0 0) (w := C) (k := 3) (by norm_num) (by simpa [hf] using (congrFun (congrFun h3 0) 0).symm)
  refine ⟨l • U, ?_⟩
  rw [hTU, ← hl]
  ext i k
  simp [hf]

end IntegralAux

open IntegralAux in
theorem fIntegral (ca : TorsionPointCalculus) (he : SymmetricBundleHeisenbergGroup) (mv : FMoves) (orb : AOrbit) : FIntegral := by
  intro ℓ _ g X Φ O x e ι T cj li on int H
  have ca := ca ℓ g X Φ
  have on' : X.IsPointOfBase (e ∘ x) := fun q hq => by
    have := congrArg e.toRatAlgHom (on q hq)
    rw [map_zero, ← AlgHom.comp_apply, MvPolynomial.comp_aeval] at this
    exact this
  have R := ((he ℓ g X Φ ⟨_, on'⟩).2 ι T H).2.1
  set f := (e.comp O.subtype).mapMatrix (m := Fin (X.n + 1)) with hf
  have ex (c : Tor g) : ∃ S : HomogeneousSquareMatrix X.n O, 3 • c = 0 → T c = f S := by
    by_cases hc : 3 • c = 0
    · exact (matrix mv orb ca Φ li O e on' int H hc).imp fun _ h _ => h
    · exact ⟨1, fun h => absurd h hc⟩
  choose T₀ hT using ex
  have i₁ : Function.Injective (e.comp O.subtype) := e.injective.comp Subtype.val_injective
  have inj : Function.Injective f := Matrix.map_injective i₁
  have sm (l : O) (S : HomogeneousSquareMatrix X.n O) : f (l • S) = e l • f S := by
    ext i k
    simp [hf]
  obtain ⟨Q, hQ⟩ := origin orb ca cj e on'
  obtain ⟨s, P, hs, hP, hPQ⟩ := primitive O Q fun z => ca.ne hQ (funext fun i => by simp [z])
  refine ⟨T₀, P, ⟨inj ?_, fun c c' hc hc' => ?_, fun c hc h0 => ?_⟩, hT, hP, ?_⟩
  · rw [← hT 0 (smul_zero _), R.zero, map_one]
  · obtain ⟨ω, h6, h⟩ := R.mul c c' hc hc'
    obtain ⟨l, rfl⟩ := root orb O e 1 (by norm_num) (h6.trans (map_one e).symm)
    refine ⟨l, i₁ (by rw [map_pow, map_one]; exact h6), inj ?_⟩
    rw [map_mul, sm, ← hT c hc, ← hT c' hc', ← hT _ (by rw [smul_add, hc, hc', add_zero]), h]
  · obtain ⟨c', ω, hc', h2, h⟩ := R.comm c hc h0
    have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * h2
    obtain ⟨l, rfl⟩ := root orb O e 1 (by norm_num) (h3.trans (map_one e).symm)
    refine ⟨c', l, hc', i₁ (by rw [map_add, map_add, map_pow, map_one, map_zero]; exact h2), inj ?_⟩
    rw [map_mul, sm, map_mul, ← hT c hc, ← hT c' hc', h]
  · have : (fun i => e (P i)) = e s • (e ∘ Q) := funext fun i => by simp [hPQ]
    rw [this]
    exact ca.smul hQ ((map_ne_zero e).2 hs)

end AbelianMotives.ClassicalResults₂.CanonicalLifts₂

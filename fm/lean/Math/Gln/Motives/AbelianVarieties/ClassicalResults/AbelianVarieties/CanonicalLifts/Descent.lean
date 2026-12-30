import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLifts₂
open Matrix Polynomial
open ShtukaTheory.Abelian (Same HomologyBasisIndex Qbar GalQ intMat Family IsPrimeOver IsFrob DeligneModule)
open ComplexMultiplication (Mx Tor cls act Carries)

namespace DescendAux
variable {g : ℕ}

theorem act_mul (A B : Mx g ℤ) (t : Tor g) : act (A * B) t = act A (act B t) := by
  funext i
  simp only [act, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem act_one (t : Tor g) : act 1 t = t := by
  funext i
  simp [act, Matrix.one_apply]

theorem nsmul_act {n : ℕ} {t : Tor g} (A : Mx g ℤ) (h : n • t = 0) : n • act A t = 0 := by
  funext i
  simp only [act, Pi.smul_apply, Finset.smul_sum, Pi.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : n • t k = 0 := congrFun h k
  rw [smul_comm, this, smul_zero]

theorem period (A : Mx g ℤ) (h : (A.det : ZMod 3) ≠ 0) : ∃ m, 0 < m ∧ ∀ t : Tor g, 3 • t = 0 → act (A ^ m) t = t := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let φ : Mx g ℤ →+* Mx g (ZMod 3) := (Int.castRingHom (ZMod 3)).mapMatrix
  obtain ⟨u, hu⟩ : IsUnit (φ A) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
    exact h.isUnit
  refine ⟨orderOf u, orderOf_pos u, fun t ht => ?_⟩
  have e : φ (A ^ orderOf u - 1) = 0 := by
    rw [map_sub, map_pow, map_one, ← hu, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, sub_self]
  refine Eq.trans ?_ (act_one t)
  funext i
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨w, hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 (congrFun (congrFun e i) k)
  have h3 : 3 • t k = 0 := congrFun ht k
  rw [← sub_eq_zero, ← sub_smul, ← Matrix.sub_apply, hw, mul_comm, mul_smul, natCast_zsmul, h3, smul_zero]

theorem ext_of_torsion {p : ℕ} (hp : 1 < p) {A B : Mx g ℤ} (h : ∀ (t : Tor g) (m : ℕ), ¬ p ∣ m → m • t = 0 → act A t = act B t) : A = B := by
  ext i k
  set d := A i k - B i k with hd
  set m : ℕ := p * d.natAbs + 1 with hm
  have m0 : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have nd : ¬ p ∣ m := fun h => by
    have := Nat.le_of_dvd one_pos ((Nat.dvd_add_right (dvd_mul_right p _)).1 h)
    omega
  have tm : m • ((((m : ℚ)⁻¹ : ℚ)) : AddCircle (1 : ℚ)) = 0 := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_inv_cancel₀ m0, AddCircle.coe_period]
  have := congrFun (h (Pi.single k (((m : ℚ)⁻¹ : ℚ) : AddCircle (1 : ℚ))) m nd (by rw [← Pi.single_smul, tm, Pi.single_zero])) i
  simp only [act, Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
  rw [← sub_eq_zero, ← sub_smul, ← hd, ← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff] at this
  obtain ⟨n, hn⟩ := this
  rw [zsmul_eq_mul, zsmul_eq_mul, mul_one, eq_mul_inv_iff_mul_eq₀ m0] at hn
  have dv : (m : ℤ) ∣ d := ⟨n, by rw [mul_comm]; exact_mod_cast hn.symm⟩
  have : d = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dv (by rw [Int.natAbs_natCast]; nlinarith)
  omega

theorem rational {n : ℕ} {O K L : Type} [CommRing O] [Field K] [Field L] (a b : O →+* K) (e : K →+* L) (w : ℕ → HomogeneousSquareMatrix n O) (γ : HomogeneousSquareMatrix n L)
    (u : IsUnit (w 0)) (h : ∀ l, γ * ((w l).map a).map e = ((w (l + 1)).map b).map e) :
    ∃ γ₀ : HomogeneousSquareMatrix n K, γ₀.map e = γ ∧ ∀ l, γ₀ * (w l).map a = (w (l + 1)).map b := by
  obtain ⟨w', hw⟩ := u.exists_right_inv
  have k : ((w 1).map b * w'.map a).map e = γ := by
    rw [Matrix.map_mul, ← h 0, mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul, hw, Matrix.map_one _ a.map_zero a.map_one,
      Matrix.map_one _ e.map_zero e.map_one, mul_one]
  refine ⟨_, k, fun l => Matrix.map_injective e.injective ?_⟩
  show (_ * _ : HomogeneousSquareMatrix n K).map e = _
  rw [Matrix.map_mul, k, h]

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Family ℓ g}

theorem on_comp {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] (e : K →+* L) {x : Fin X.m → K} (on : X.IsPointOfBase x) : X.IsPointOfBase (e ∘ x) :=
  fun q hq => by
    have := congrArg e.toRatAlgHom (on q hq)
    rw [map_zero, ← AlgHom.comp_apply, MvPolynomial.comp_aeval] at this
    exact this

theorem pt_move (C : Calc X) {z z' γ s t P} (hz : X.IsPointOfBase z) (hz' : X.IsPointOfBase z') (m : Moves X z z' γ 0 s) (h : IsPt X z t P) :
    IsPt X z' (act s t) (γ *ᵥ P) := by
  obtain ⟨L, hL⟩ := m.linear
  have e : (fun i => ((0 : HomologyBasisIndex g → ℚ) i : ℝ)) = 0 := by funext i; simp
  exact (C.moves 0 hz hz' m.unit m.frame hL).1 (e ▸ m) t P (by rwa [show cls (0 : HomologyBasisIndex g → ℚ) = 0 from rfl, add_zero])

theorem det_ne {p : ℕ} {P : ℤ[X]} {j : ℝ[X]} (D : DeligneModule g p P j) (hp : p.Prime) (h3 : 3 < p) : (D.F.det : ZMod 3) ≠ 0 := fun h => by
  have e := congrArg Matrix.det D.similitude
  rw [det_mul, det_mul, ← Nat.cast_smul_eq_nsmul ℤ, det_smul, D.principal, mul_one, mul_one] at e
  have d : (3 : ℤ) ∣ (p : ℤ) ^ Fintype.card (HomologyBasisIndex g) := e ▸ Dvd.dvd.mul_left ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 h) _
  have d' : 3 ∣ p := by exact_mod_cast Int.prime_three.dvd_of_dvd_pow d
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 d'
  omega

end DescendAux
open DescendAux

theorem fDescend (val : VersalFamily.LVal) (aut : VersalFamily.EmbeddingsDifferByEndomorphism) (calc' : TorsionPointCalculus) (heis : SymmetricBundleHeisenbergGroup) (pre : DeligneModuleMemberExistence) (int : FIntegral) (step : DescentDatumMatrix)
    (span : ThetaGroupResidueIrreducible) (res : AResolvent) : FDescend := by
  intro ℓ _ g X Φ p Q j D v e hv h3 ne o hj x f cj lin sl fl pq hx
  have C : Calc X := calc' ℓ g X Φ
  obtain ⟨-, mv, is⟩ := pre ℓ g X Φ p Q j D v e hv h3 ne o hj
  obtain ⟨O, hO, -, un, -⟩ := val p v hv
  have on := pq.1
  have one := on_comp e on
  have hp : Pre Φ D ⟨e ∘ x, one⟩ f := by
    obtain ⟨-, ⟨z, _⟩, rfl, h⟩ := pq
    exact h
  obtain ⟨ι, T, H, -⟩ := (heis ℓ g X Φ ⟨e ∘ x, one⟩).1 hp.symm
  obtain ⟨T₀, P₀, R, hT, uP, hP⟩ := int ℓ g X Φ O x e ι T cj lin on (fun i => (hO _).2 (hx i)) H
  obtain ⟨c, hc, uw⟩ := span g X.n O T₀ P₀ Φ.card
    (by exact_mod_cast un 3 fun h => absurd (Nat.le_of_dvd (by norm_num) h) (by omega)) R uP
  obtain ⟨f₁, hf⟩ := hp.unit.exists_left_inv
  obtain ⟨F₁, hF, dF⟩ : ∃ F₁ : Mx g ℤ, F₁ * f = f * D.F ∧ F₁.det = D.F.det := by
    refine ⟨f * D.F * f₁, by rw [mul_assoc, hf, mul_one], ?_⟩
    rw [det_mul_comm, ← mul_assoc, hf, one_mul]
  obtain ⟨m, m0, hm⟩ := period F₁ (dF ▸ det_ne D hv.prime h3)
  let w : ℕ → HomogeneousSquareMatrix X.n O := fun l => of fun i k => (T₀ (act (F₁ ^ l) (c k)) *ᵥ P₀) i
  have u0 : IsUnit (w 0) := by simpa only [w, pow_zero, act_one] using uw
  obtain ⟨B, uB, hB⟩ := res p v O X.n m w hv hO m0 u0 (by simp only [w, pow_zero, act_one, hm _ (hc _)])
  obtain ⟨B', hB'⟩ := uB.exists_left_inv
  obtain ⟨x', on', int', mo, last⟩ := sl Qbar O e x B' (fun i => P₀ i) on (fun i => (hO _).2 (hx i))
    (IsUnit.of_mul_eq_one B hB') hP
  have one' := on_comp e on'
  obtain ⟨s, M⟩ : ∃ s, Moves X (e ∘ x) (e ∘ x') (B'.map (e.comp O.subtype)) 0 s := mo (RingHom.id ℂ)
  have cm := is x' (s * f) ⟨on', ⟨_, one'⟩, rfl, mv ⟨_, one⟩ ⟨_, one'⟩ _ s f M hp⟩
  have hx' (i) : v (x' i) ≤ 1 := (hO _).1 (int' i)
  refine ⟨x', s * f, cm, hx', fun σ hσ => ?_⟩
  obtain ⟨τ, hτ'⟩ := aut e (e.comp (σ : Qbar →+* Qbar))
  have hτ (a) : τ (e a) = e (σ a) := RingHom.congr_fun hτ' a
  obtain ⟨κ, hκ, -⟩ := cj _ τ one
  obtain ⟨κ', hκ', -⟩ := cj _ τ one'
  obtain ⟨γ, u, N, fix, comm, hu⟩ := step ℓ g X Φ p Q j D v e hv h3 ne o hj x f F₁ ι T _ σ τ κ fl pq hx hF H hP hσ hτ hκ
  let b : O →+* ℂ := e.comp O.subtype
  have hw (l) : γ * ((w l).map ((σ : Qbar →+* Qbar).comp O.subtype)).map e = ((w (l + 1)).map O.subtype).map e := by
    have col (t : Tor g) (ht : 3 • t = 0) : b ∘ (T₀ t *ᵥ P₀) = T t *ᵥ fun i => e (P₀ i) := by
      funext i
      rw [hT t ht]
      exact RingHom.map_mulVec b _ _ i
    ext i k
    have ht := nsmul_act (F₁ ^ l) (hc k)
    have k1 : γ *ᵥ (τ ∘ (b ∘ (T₀ (act (F₁ ^ l) (c k)) *ᵥ P₀))) = b ∘ (T₀ (act (F₁ ^ (l + 1)) (c k)) *ᵥ P₀) := by
      rw [col _ ht, col _ (nsmul_act _ (hc k)), pow_succ', act_mul]
      conv_rhs => rw [← fix]
      rw [mulVec_mulVec, ← comm _ ht, ← mulVec_mulVec]
      exact congrArg _ (funext fun i => RingHom.map_mulVec τ _ _ i)
    refine Eq.trans ?_ (congrFun k1 i)
    rw [Matrix.mul_apply, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun r _ => congrArg (γ i r * ·) ?_
    exact (hτ (w l r k)).symm
  obtain ⟨γ₀, hγ, hγ'⟩ := rational _ _ e w γ u0 hw
  have fixB : γ * B.map (τ.comp b) = B.map b := by
    have := congrArg (fun A : HomogeneousSquareMatrix X.n Qbar => A.map e) (hB σ γ₀ hσ hγ')
    simp only [Matrix.map_mul, hγ] at this
    refine Eq.trans (congrArg (γ * ·) ?_) this
    ext i k
    exact hτ _
  have key : B'.map b * γ = B'.map (τ.comp b) := by
    have r : B.map (τ.comp b) * B'.map (τ.comp b) = 1 := by
      rw [← Matrix.map_mul, mul_eq_one_comm.1 hB', Matrix.map_one _ (map_zero _) (map_one _)]
    rw [← mul_one γ, ← r, ← mul_assoc γ, fixB, ← mul_assoc, ← Matrix.map_mul, hB', Matrix.map_one _ (map_zero _) (map_one _), one_mul]
  obtain ⟨s', M'⟩ : ∃ s', Moves X (τ ∘ e ∘ x) (τ ∘ e ∘ x') (B'.map (τ.comp b)) 0 s' := mo τ
  have N' := C.comp N M
  rw [key] at N'
  have N'' := C.comp (C.inv M') N'
  rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 M'.frame)] at N''
  have eq : τ ∘ e ∘ x' = e ∘ x' := last τ (RingHom.id ℂ) _ N''
  have eq' : σ ∘ x' = x' := funext fun i => e.injective ((hτ _).symm.trans (congrFun eq i))
  have tor (t) : κ' (act s t) = act (s * u) (κ t) := by
    obtain ⟨P, h⟩ := C.ex _ t one
    have h1 := C.conj hκ' (pt_move C one one' M h)
    have h2 := pt_move C (on_comp τ one) one' N' (C.conj hκ h)
    rw [eq] at h1
    refine (C.same one' h1 h2).1 ⟨C.ne h1, 1, ?_⟩
    rw [one_smul]
    exact funext fun i => RingHom.map_mulVec τ _ _ i
  obtain ⟨f', -, gal, tor'⟩ := fl p Q j D v e x' (s * f) σ τ κ' hv ne o hj.2 cm hx' hσ hτ hκ'
  have fin : f' * D.F = s * f * D.F := ext_of_torsion hv.prime.one_lt fun t n hn ht => by
    rw [← tor' t n hn ht, act_mul, tor, act_mul, hu _ n hn (nsmul_act f ht), mul_assoc, ← hF, act_mul, act_mul]
  exact ⟨eq', by rw [gal, eq', fin]⟩

end AbelianMotives.ClassicalResults₂.CanonicalLifts₂

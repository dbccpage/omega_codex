import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.FrobeniusShimuraTaniyama
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.CanonicalLiftFrobenius
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.UnimodularFactor

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
open Matrix Polynomial
open ShtukaTheory.Abelian (HomologyBasisIndex Qbar GalQ intMat Family DeligneModule IsPrimeOver IsFrob intMat_mul)
open ComplexMultiplication

theorem exists_denominator {ℓ : ℕ} [Fact ℓ.Prime] (hI : FIsogeny ℓ) (hA : ATrace) {g p : ℕ} {X : Family ℓ g} {Q j}
    {D : DeligneModule g p Q j} {e x f} {Δ r : ℕ} {w} {ρ : GalQ} {S} {θ : Mx g ℚ} (B : Basic' X) (T : Transport X) (tr : FrobTrace X)
    (G : Gram D.F Q Δ) (cm : IsCM X D e x f) (keep : Keeps Q j e ρ) (mv : IsMove X x e ρ S) (hw : IsPrimeOver r w) (ne : r ≠ ℓ)
    (nd : ¬ r ∣ Δ) (int : ∀ i, w (x i) ≤ 1) (fr : IsFrob w (r ^ 0) ρ)
    (hθ : (S * intMat ℤ_[ℓ] f).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) = θ.map ((↑) : ℚ → ℚ_[ℓ])) :
    ∃ (n : ℕ) (U : Mx g ℤ), ¬ r ∣ n ∧ intMat ℚ U = n • θ := by
  obtain ⟨u, s, hu, cop, cu, hs⟩ := hI g p X Q j D e x f ρ S r B T G.sep cm keep mv hw.prime.pos
  obtain ⟨hx, hf, sim⟩ := cm
  have cx : Isog.IsComplexLinear₂ (X.period (e ∘ x)) (intMat ℝ f) (aeval (intMat ℝ D.F) j) := sim.complex
  have cu : Isog.IsComplexLinear₂ (X.period (e ∘ ρ ∘ x)) (intMat ℝ u) (aeval (intMat ℝ D.F) j) := cu
  let ι : Mx g ℤ_[ℓ] →+* Mx g ℚ_[ℓ] := PadicInt.Coe.ringHom.mapMatrix
  have hs' : ι (S * intMat ℤ_[ℓ] f) = intMat ℚ_[ℓ] u * aeval (intMat ℚ_[ℓ] D.F) s := hs
  have key (i : ℕ) : ∃ t : ℤ, (u.det : ℚ_[ℓ]) * (intMat ℚ_[ℓ] D.F ^ i * aeval (intMat ℚ_[ℓ] D.F) s).trace = t := by
    have adj : D.F ^ i * u.adjugate * u = u.det • D.F ^ i := by
      rw [mul_assoc, adjugate_mul, Matrix.mul_smul, mul_one]
    have e₁ : f * (D.F ^ i * u.adjugate) * u = f * (u.det • D.F ^ i) := by rw [mul_assoc, adj]
    have e₂ : (u.det • D.F ^ i) * D.F = D.F * (u.det • D.F ^ i) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, pow_mul_comm']
    obtain ⟨L, hL⟩ := Isog.IsComplexLinear₂.exists_linear (A := intMat ℝ (f * (D.F ^ i * u.adjugate))) (Isog.isUnit_intMat ℝ hu) cu <| by
      rw [Isog.cast_eq ℝ e₁]
      exact cx.mul (Isog.mul_aeval (Isog.cast_eq ℝ e₂) j)
    obtain ⟨t, ht⟩ := tr r 0 w ρ x e S _ L hw ne hx int fr mv hL
    rw [intMat_mul, mul_assoc, trace_mul_comm, mul_assoc] at ht
    have h₁ : (ι (intMat ℤ_[ℓ] (D.F ^ i * u.adjugate) * (S * intMat ℤ_[ℓ] f))).trace = t :=
      ((AddMonoidHom.map_trace PadicInt.Coe.ringHom _).symm.trans (congrArg _ ht)).trans (map_intCast _ t)
    have h₂ : intMat ℚ_[ℓ] (u.det • D.F ^ i) = u.det • intMat ℚ_[ℓ] D.F ^ i :=
      (map_zsmul (Int.castRingHom ℚ_[ℓ]).mapMatrix _ _).trans (congrArg _ (map_pow _ _ _))
    rw [map_mul, hs', Isog.map_intMat, ← mul_assoc, ← intMat_mul, adj, h₂, smul_mul_assoc, trace_smul, zsmul_eq_mul] at h₁
    exact ⟨t, h₁⟩
  obtain ⟨a, ha, sa⟩ := hA g D.F Q ℚ_[ℓ] (aeval (intMat ℚ_[ℓ] D.F) s) G.sep D.root (aeval_mem_adjoin_singleton _ _) fun i => by
    obtain ⟨t, ht⟩ := key i
    refine ⟨t / u.det, ?_⟩
    have : (u.det : ℚ_[ℓ]) ≠ 0 := Int.cast_ne_zero.2 hu
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, eq_div_iff this, mul_comm, ht]
  let c : Mx g ℚ →+* Mx g ℚ_[ℓ] := (Rat.castHom ℚ_[ℓ]).mapMatrix
  have sa' : aeval (intMat ℚ_[ℓ] D.F) s = c a := sa
  have eθ : θ = intMat ℚ u * a := by
    have inj : Function.Injective c := Matrix.map_injective (Rat.castHom ℚ_[ℓ]).injective
    refine inj ?_
    rw [map_mul, Isog.map_intMat, ← sa', ← hs, hθ]
    rfl
  obtain ⟨v, hv⟩ := G.dual (u.det • a) (zsmul_mem ha _) fun i => by
    obtain ⟨t, ht⟩ := key i
    refine ⟨t, (Rat.castHom ℚ_[ℓ]).injective ?_⟩
    have : (Rat.castHom ℚ_[ℓ]) (intMat ℚ D.F ^ i * a).trace = (c (intMat ℚ D.F ^ i * a)).trace :=
      AddMonoidHom.map_trace (Rat.castHom ℚ_[ℓ]) _
    rw [mul_smul_comm, trace_smul, map_zsmul, this, map_mul, map_pow, Isog.map_intMat, ← sa', zsmul_eq_mul, ht, map_intCast]
  refine ⟨Δ * u.det.natAbs, u.det.sign • (u * v), fun d => ?_, ?_⟩
  · refine ((hw.prime.dvd_mul).1 d).elim nd fun d => ?_
    exact (Nat.prime_iff_prime_int.1 hw.prime).not_isUnit (cop.isUnit_of_dvd' (Int.natCast_dvd.2 d) dvd_rfl)
  · have : intMat ℚ (u.det.sign • (u * v)) = u.det.sign • intMat ℚ (u * v) := map_zsmul (Int.castRingHom ℚ).mapMatrix _ _
    rw [this, intMat_mul, ← hv, eθ, mul_smul_comm, mul_smul_comm, smul_comm, smul_smul, Int.sign_mul_self_eq_natAbs,
      natCast_zsmul, mul_smul]

theorem fInertia (hT : FTransport 2) (hF : FFrobenius 2) (hI : FIsogeny 2) (hA : ATrace) : FInertia := by
  intro X g hg B pair conj tr red et p Q j D e x f Δ r w ρ σ κ G h hw ne nd int fr hσ car
  obtain ⟨-, -, transport⟩ := hT g (X g) B
  have abs := fr.abs_apply hw one_ne_zero
  have on' := h.on.gal ρ
  obtain ⟨S, hS⟩ : ∃ S, IsMove (X g) x e ρ S := (B.isUnit_betti on' e).dvd
  have fr₀ : IsFrob w (r ^ 0) ρ := by rwa [pow_zero]
  have keeps : Keeps Q j e ρ := fun a k l => by rwa [G.fixed r w ρ hw nd fr a k]
  obtain ⟨θ, -, sim, hθ⟩ := hF X g p Q j D e x f r 0 w ρ S hg B pair (transport conj) tr G.sep h keeps hS hw ne int fr₀
  rw [pow_zero] at sim
  obtain ⟨n, U₀, rn, hU₀⟩ := exists_denominator hI hA B (transport conj) tr G h keeps hS hw ne nd int fr₀ hθ
  have n0 : n ≠ 0 := fun z => rn (z ▸ dvd_zero r)
  obtain ⟨i, fi⟩ := h.unit.exists_right_inv
  have if' : i * f = 1 := mul_eq_one_comm.1 fi
  obtain ⟨U, hn⟩ : ∃ U : Mx g ℤ, ∀ a b, ((U * f) a b : ℚ) = n * θ a b := by
    refine ⟨U₀ * i, fun a b => ?_⟩
    rw [mul_assoc, if', mul_one, ← nsmul_eq_mul]
    exact congrFun (congrFun hU₀ a) b
  have Uθ : intMat ℝ (U * f) = n • θ.map ((↑) : ℚ → ℝ) := by
    ext a b
    simpa using congrArg ((↑) : ℚ → ℝ) (hn a b)
  have US : intMat ℤ_[2] U = n • S := by
    have : intMat ℤ_[2] (U * f) = n • (S * intMat ℤ_[2] f) := by
      ext a b
      have k : (((S * intMat ℤ_[2] f) a b : ℤ_[2]) : ℚ_[2]) = θ a b := congrFun (congrFun hθ a) b
      have l := congrArg ((↑) : ℚ → ℚ_[2]) (hn a b)
      simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast, ← k] at l
      rw [Matrix.smul_apply, nsmul_eq_mul]
      change (((U * f) a b : ℤ) : ℤ_[2]) = _
      refine Subtype.ext ?_
      rw [PadicInt.coe_mul, PadicInt.coe_natCast, ← l]
      exact map_intCast PadicInt.Coe.ringHom _
    rw [← mul_one U, ← fi, ← mul_assoc, intMat_mul, this, smul_mul_assoc, mul_assoc, ← intMat_mul, fi, OrdinaryFrobeniusFactorisation.intMat_one, mul_one]
  obtain ⟨LU, hLU, -⟩ := OrdinaryFrobeniusFactorisation.induces_of_similar h (c := U) (Uθ ▸ OrdinaryFrobeniusFactorisation.similar_nsmul sim n)
  have kill (t : Tor g) (m : ℕ) (hm : ¬ r ∣ m) (ht : m • t = 0) : act U t = n • κ t := by
    obtain ⟨a, rfl⟩ := OrdinaryFrobeniusFactorisation.cls_surjective t
    obtain ⟨b, hb⟩ := OrdinaryFrobeniusFactorisation.cls_surjective (κ (cls a))
    have vm : w m = 1 := by
      exact_mod_cast (OrdinaryFrobeniusFactorisation.coprime_iff hw m).1 (Nat.isCoprime_iff_coprime.2 (hw.prime.coprime_iff_not_dvd.2 hm).symm)
    have one : Induces (X g) (e ∘ ρ ∘ x) (e ∘ ρ ∘ x) 1 1 := fun a => by rw [OrdinaryFrobeniusFactorisation.intMat_one, one_mulVec]; rfl
    have := et r w (ρ ∘ x) e _ _ (m ^ g) _ hw on' (fun i => (abs _).trans_le (int i)) (OrdinaryFrobeniusFactorisation.induces_pow one m 0)
      (by simp) (by simp [vm]) ?_ (red r 0 w ρ x e S σ κ U LU n hw ne h.on int fr₀ hS hσ car hLU US a b hb.symm)
    · rwa [OrdinaryFrobeniusFactorisation.cls_eq, hb, sub_eq_zero] at this
    · rw [OrdinaryFrobeniusFactorisation.cls_eq, hb, pow_zero, OrdinaryFrobeniusFactorisation.nsmul_act, OrdinaryFrobeniusFactorisation.act_one, smul_sub, ← OrdinaryFrobeniusFactorisation.act_nsmul, ht, OrdinaryFrobeniusFactorisation.act_zero, smul_comm,
        ← map_nsmul κ m, ht, map_zero, smul_zero, sub_zero]
  obtain ⟨c, rfl⟩ := Unimodular.dvd_of_kills n0.bot_lt U fun t ht => by rw [kill t n rn ht, ← map_nsmul, ht, map_zero]
  have cθ : intMat ℝ (c * f) = θ.map ((↑) : ℚ → ℝ) := by
    rw [smul_mul_assoc, OrdinaryFrobeniusFactorisation.intMat_nsmul] at Uθ
    exact OrdinaryFrobeniusFactorisation.nsmul_cancel n0 Uθ
  rw [← cθ] at sim
  obtain ⟨L, hL, nL⟩ := OrdinaryFrobeniusFactorisation.induces_of_similar h sim
  obtain ⟨ψ, dψ, hψ⟩ := B.principal (h.on.map e)
  obtain ⟨ψ', dψ', hψ'⟩ := B.principal (on'.map e)
  have sc := congrArg det (OrdinaryFrobeniusFactorisation.form_induces (r := 1) hL (by exact_mod_cast nL) hψ hψ')
  rw [one_smul, det_mul, dψ] at sc
  refine ⟨c * f, ⟨on', ((isUnit_iff_isUnit_det _).2 (.of_mul_eq_one_right _ sc)).mul h.unit, sim⟩, fun t m hm ht => ?_⟩
  obtain ⟨s, hs⟩ := Unimodular.divisible n0.bot_lt (act f t)
  have := kill s (m * n) (fun d => ((hw.prime.dvd_mul).1 d).elim hm rn)
    (by rw [mul_smul, hs, ← OrdinaryFrobeniusFactorisation.act_nsmul, ht, OrdinaryFrobeniusFactorisation.act_zero])
  rw [OrdinaryFrobeniusFactorisation.nsmul_act, ← OrdinaryFrobeniusFactorisation.act_nsmul, ← map_nsmul, hs] at this
  rw [OrdinaryFrobeniusFactorisation.act_mul, this]

end AbelianMotives.ClassicalResults₂.CanonicalLiftHeight

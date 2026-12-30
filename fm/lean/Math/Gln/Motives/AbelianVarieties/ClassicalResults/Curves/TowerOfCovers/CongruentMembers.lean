import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Basic

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open ShtukaTheory.Abelian Matrix Pre

variable {R : Type} [CommRing R] {n g : ℕ} {M : Pre R n} {ℓ : ℕ} [Fact ℓ.Prime]

namespace RealCongruent

theorem coe_mulVec_div (F : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]) (a : HomologyBasisIndex g → ℤ_[ℓ]) (c : ℚ_[ℓ]) :
    (fun i => ((F *ᵥ a) i : ℚ_[ℓ]) / c) = F.map (↑) *ᵥ fun i => (a i : ℚ_[ℓ]) / c := by
  funext i
  have : (((F *ᵥ a) i : ℤ_[ℓ]) : ℚ_[ℓ]) = ∑ k, (F i k : ℚ_[ℓ]) * a k := map_sum PadicInt.Coe.ringHom _ _
  simp only [this, Finset.sum_div, mul_div_assoc]
  rfl

theorem tor_coe {ω : R →+* Qbar} {tor : (HomologyBasisIndex g → ℚ_[ℓ]) →+ M.Pt ω} (h : M.IsTate tor) (a : HomologyBasisIndex g → ℤ_[ℓ]) (j : ℕ) :
    ℓ ^ j • tor (fun i => a i / ℓ ^ j) = 0 := by
  rw [← map_nsmul, h.1, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have : (ℓ : ℚ_[ℓ]) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)
  rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow, mul_div_cancel₀ _ this]
  exact (a i).2

section
variable {s : M.Setup g} {ω : R →+* Qbar} {tor : (HomologyBasisIndex g → ℚ_[ℓ]) →+ M.Pt ω} {C : Tower ℓ g (n + 1)} (c : s.Real tor C)

theorem pow_smul_Q (j : ℕ) : ℓ ^ j • c.Q j = c.Q 0 := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, mul_smul, c.lim.step, ih]

def valueHom (C : Tower ℓ g (n + 1)) (a : HomologyBasisIndex g → ℤ_[ℓ]) : C.A →+* Qbar :=
  (PowerSeries.constantCoeff.comp C.taylor.toRingHom).comp (C.deck a).toAlgHom.toRingHom

theorem origin_const (C : Tower ℓ g (n + 1)) :
    (PowerSeries.constantCoeff.comp C.taylor.toRingHom).comp (algebraMap Qbar C.A) = RingHom.id Qbar := by
  refine RingHom.ext fun x => ?_
  change PowerSeries.constantCoeff (C.taylor (algebraMap Qbar C.A x)) = x
  rw [AlgHom.commutes, ← PowerSeries.C_eq_algebraMap, PowerSeries.constantCoeff_C]

theorem valueHom_const (C : Tower ℓ g (n + 1)) (a) (x : Qbar) : valueHom C a (algebraMap Qbar C.A x) = x := by
  change (PowerSeries.constantCoeff.comp C.taylor.toRingHom) (C.deck a (algebraMap Qbar C.A x)) = x
  rw [AlgEquiv.commutes]
  exact DFunLike.congr_fun (origin_const C) x

theorem valueHom_maps (a : HomologyBasisIndex g → ℤ_[ℓ]) (j : ℕ) : M.Maps (valueHom C a) (c.Q j) (tor fun i => a i / ℓ ^ j) := by
  have h := (c.taylor_zero j).add ((maps_map (α := algebraMap Qbar C.A) rfl (tor fun i => a i / ℓ ^ j)).of_comp
    ((Maps.id _).congr (origin_const C).symm))
  rw [zero_add] at h
  exact (c.deck a j).comp h

theorem fn_eq_t (hM : M.IsModel g) {S : Type} [CommRing S] {φ : R →+* S} {j : ℕ} (B : M.Rep φ s.σ s.υ (ℓ ^ j)) {α : B.B →+* C.A}
    (h : M.Maps α B.Q (c.Q j)) : α (B.fn s.τ) = C.t := by
  rw [hM.rep_fn B h (p' := c.p) (by rw [pow_smul_Q]; exact c.lim.fits.1) c.lim.fits.2.1, Tower.t, c.y]
  rfl

end

theorem exists_section (hM : M.IsModel g) (s : M.Setup g) {K : Type} [Field K] (O : Subring K) [IsIntegrallyClosed O]
    [IsFractionRing O K] {φ : R →+* O} {ω : R →+* K} {N : ℕ} (hN : IsUnit (N : O)) (B : M.Rep φ s.σ s.υ N) (Q : M.Pt ω)
    (hQ : N • Q = 0) (η : B.B →+* K) (hη : η.comp (algebraMap O B.B) = O.subtype) (h : M.Maps η B.Q Q) :
    ∃ (ε : B.B →+* O) (P : M.Pt φ), ε.comp (algebraMap O B.B) = RingHom.id O ∧ ε (B.fn s.τ) = 0 ∧ M.Maps ε B.Q P ∧
      M.Maps O.subtype P Q ∧ O.subtype.comp ε = η := by
  have hω : O.subtype.comp φ = ω := by rw [← h.base, ← hη]; rfl
  obtain ⟨D, _, _, Q₀, _, -, -, h0, H⟩ := hM.div (0 : M.Pt φ) N hN
  obtain ⟨δ, ⟨hδ, hδQ⟩, -⟩ := H K O.subtype ω Q (by rw [hQ]; exact Maps.zero hω)
  have mem (d : D) : δ d ∈ O := by
    let δ' : D →ₐ[O] K := ⟨δ, fun x => DFunLike.congr_fun hδ x⟩
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((Algebra.IsIntegral.isIntegral (R := O) d).map δ')
    exact (show (y : K) = δ d from hy) ▸ y.2
  let δ₀ : D →+* O := δ.codRestrict O mem
  have e₀ : δ₀.comp (algebraMap O D) = RingHom.id O := RingHom.ext fun x => Subtype.ext (DFunLike.congr_fun hδ x)
  have e₁ : δ₀.comp ((algebraMap O D).comp φ) = φ := by rw [← RingHom.comp_assoc, e₀, RingHom.id_comp]
  have hP := maps_map e₁ Q₀
  generalize M.map δ₀ e₁ Q₀ = P at hP
  have hN0 : N • P = 0 := ((h0.comp (hP.nsmul N)).congr e₀).unique (Maps.id _)
  have hPQ : M.Maps O.subtype P Q := hP.of_comp hδQ
  have hf : M.Fits s.σ s.υ (N • P) (φ ∘ s.o) := hN0 ▸ (hM.origin_fits s φ).1
  obtain ⟨ε, ⟨h1, h2⟩, -⟩ := B.univ O (RingHom.id O) φ P _ rfl hf
  refine ⟨ε, P, h1, ?_, h2, hPQ, hM.rep_ext B ?_ (h2.comp hPQ) h⟩
  · rw [hM.rep_fn B h2 hf.1 hf.2.1, (hM.origin_fits s φ).2]
  · rw [RingHom.comp_assoc, h1, hη, RingHom.comp_id]

theorem exists_compare (hM : M.IsModel g) (hE : PencilExpand M g) (s : M.Setup g) {O T : Type} [CommRing O] [CommRing T]
    {φ φ' : R →+* O} {N : ℕ} (hN : IsUnit (N : O)) (B : M.Rep φ s.σ s.υ N) (B' : M.Rep φ' s.σ s.υ N) (β : B.B →+* T)
    (hβ : (β.comp (algebraMap O B.B)).comp φ' = β.comp ((algebraMap O B.B).comp φ)) :
    ∃ γ : B'.B →+* T, γ.comp (algebraMap O B'.B) = β.comp (algebraMap O B.B) ∧ γ (B'.fn s.τ) = β (B.fn s.τ) ∧
      ∀ (T₀ k : Type) [CommRing T₀] [Field k] (π : O →+* T₀) (ρ : T₀ →+* k) [IsLocalHom ρ] (κ : T →+* T₀) (ε : B.B →+* O)
        (ε' : B'.B →+* O) (P : M.Pt φ) (P' : M.Pt φ') (χ : R →+* k) (P₀ : M.Pt χ),
        ε.comp (algebraMap O B.B) = RingHom.id O → ε'.comp (algebraMap O B'.B) = RingHom.id O → ε (B.fn s.τ) = 0 →
        ε' (B'.fn s.τ) = 0 → M.Maps ε B.Q P → M.Maps ε' B'.Q P' → κ.comp β = π.comp ε → M.Maps (ρ.comp π) P P₀ →
        M.Maps (ρ.comp π) P' P₀ → κ.comp γ = π.comp ε' := by
  have hQ := maps_map (α := β) rfl B.Q
  generalize M.map β rfl B.Q = Q at hQ
  have hf := hM.fits_map (hQ.nsmul N) B.fits
  obtain ⟨γ, ⟨h1, h2⟩, -⟩ := B'.univ T _ _ Q _ hβ hf
  have ht : γ (B'.fn s.τ) = β (B.fn s.τ) := by rw [hM.rep_fn B' h2 hf.1 hf.2.1, hM.rep_fn B hQ hf.1 hf.2.1]
  refine ⟨γ, h1, ht, fun T₀ k _ _ π ρ _ κ ε ε' P P' χ P₀ e e' t t' m m' hκ r r' => ?_⟩
  have base : (κ.comp γ).comp (algebraMap O B'.B) = (π.comp ε').comp (algebraMap O B'.B) := by
    rw [RingHom.comp_assoc, h1, ← RingHom.comp_assoc, hκ, RingHom.comp_assoc, e, RingHom.comp_assoc, e']
  refine ((hE s.σ s.τ s.υ s.pencil O φ' N hN T₀).2 B').2 k ρ _ _ base ?_ ?_ ?_
  · rw [RingHom.comp_apply, ht, ← RingHom.comp_apply, hκ, RingHom.comp_apply, t, map_zero]
  · rw [RingHom.comp_apply, t', map_zero]
  · refine hM.rep_ext B' (Q' := P₀) (by rw [RingHom.comp_assoc, base]; rfl) ?_ (m'.comp r')
    have : M.Maps (ρ.comp κ) Q P₀ := hQ.of_comp ((m.comp r).congr (by rw [RingHom.comp_assoc, ← hκ]; rfl))
    exact h2.comp this

end RealCongruent

open RealCongruent in
theorem realCongruent_of (hM : M.IsModel g) (hV : LValuation) (hB : RepBasic M) (hE : PencilExpand M g) (hR : RealModel M g ℓ) :
    RealCongruent M g ℓ := by
  intro s p v φ φ' ω ω' tor tor' C C' c c' F j ϖ hp hne hω hω' hF hϖ hc
  obtain ⟨_, _, hu, k, _, _, ρ, -, _, hρ⟩ := hV p v hp
  have hN : IsUnit ((ℓ ^ j : ℕ) : integers v) := hu _ fun h =>
    hne ((Nat.prime_dvd_prime_iff_eq hp.prime Fact.out).1 (hp.prime.dvd_of_dvd_pow h))
  obtain ⟨B⟩ := hB.nonempty φ s.σ s.υ _ hN
  obtain ⟨B'⟩ := hB.nonempty φ' s.σ s.υ _ hN
  obtain ⟨α, hα⟩ := hR s p v φ ω tor C c j B hp hne hω
  obtain ⟨α', hα'⟩ := hR s p v φ' ω' tor' C' c' j B' hp hne hω'
  let I : Ideal (C.model v j) := Ideal.span {algebraMap _ (C.model v j) ϖ}
  let β : B.B →+* C.model v j ⧸ I := (Ideal.Quotient.mk I).comp α.toAlgHom.toRingHom
  have βc (x) : β (algebraMap _ B.B x) = Ideal.Quotient.mk I (algebraMap _ _ x) := congrArg (Ideal.Quotient.mk I) (α.commutes x)
  obtain ⟨γ, h1, h2, h3⟩ := exists_compare hM hE s hN B B' β (RingHom.ext fun r => by
    change β (algebraMap _ _ (φ' r)) = β (algebraMap _ _ (φ r))
    rw [βc, βc, eq_comm, Ideal.Quotient.eq, ← map_sub, Ideal.mem_span_singleton]
    exact map_dvd _ (hc r))
  let γ' : B'.B →ₐ[integers v] C.model v j ⧸ I := ⟨γ, fun x => (DFunLike.congr_fun h1 x).trans (βc x)⟩
  refine ⟨γ'.comp α'.symm.toAlgHom, fun f' f => ?_⟩
  obtain ⟨b, rfl⟩ := α.surjective f
  obtain ⟨b', rfl⟩ := α'.surjective f'
  have hψ : γ'.comp α'.symm.toAlgHom (α' b') = γ b' := congrArg γ (α'.symm_apply_apply b')
  rw [hψ]
  refine ⟨fun e' e => ?_, fun e a => ?_⟩
  · obtain rfl : b = B.fn s.τ := α.injective (Subtype.ext (e.trans (fn_eq_t c hM B hα).symm))
    obtain rfl : b' = B'.fn s.τ := α'.injective (Subtype.ext (e'.trans (fn_eq_t c' hM B' hα').symm))
    exact h2
  obtain ⟨ε, P, e1, e2, e3, e4, e5⟩ := exists_section hM s (integers v) hN B _ (tor_coe c.tate a j) _
    (RingHom.ext fun x => (congrArg (fun y : C.model v j => valueHom C a y.1) (α.commutes x)).trans (valueHom_const C a x))
    (hα.comp (valueHom_maps c a j))
  obtain ⟨ε', P', e1', e2', e3', e4', e5'⟩ := exists_section hM s (integers v) hN B' _ (tor_coe c'.tate (F *ᵥ a) j) _
    (RingHom.ext fun x => (congrArg (fun y : C'.model v j => valueHom C' (F *ᵥ a) y.1) (α'.commutes x)).trans
      (valueHom_const C' _ x)) (hα'.comp (valueHom_maps c' (F *ᵥ a) j))
  have hρϖ : ρ ϖ = 0 := (hρ ϖ).2 hϖ
  have hker (x : integers v) (h : ϖ ∣ x) : ρ x = 0 := by obtain ⟨y, rfl⟩ := h; rw [map_mul, hρϖ, zero_mul]
  rw [coe_mulVec_div] at e4'
  obtain ⟨P₀, r, r'⟩ := hF k ρ hρ (RingHom.ext fun r => sub_eq_zero.1 ((map_sub ρ _ _).symm.trans (hker _ (hc r)))) _ P P' e4 e4'
  let J : Ideal (integers v) := Ideal.span {ϖ}
  let ρ' : integers v ⧸ J →+* k := Ideal.Quotient.lift J ρ fun x h => hker x (Ideal.mem_span_singleton.1 h)
  have : IsLocalHom ρ' := ⟨fun x h => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (IsLocalHom.map_nonunit (f := ρ) x h).map _⟩
  let κ : C.model v j ⧸ I →+* integers v ⧸ J :=
    Ideal.Quotient.lift I ((Ideal.Quotient.mk J).comp (ε.comp α.symm.toAlgHom.toRingHom)) fun x h => by
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 h
      rw [map_mul]
      refine mul_eq_zero_of_left ?_ _
      change Ideal.Quotient.mk J (ε (α.symm (algebraMap _ _ ϖ))) = 0
      rw [AlgEquiv.commutes, show ε (algebraMap _ _ ϖ) = ϖ from DFunLike.congr_fun e1 ϖ, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self ϖ
  have hκ : κ.comp β = (Ideal.Quotient.mk J).comp ε :=
    RingHom.ext fun x => congrArg (fun y => Ideal.Quotient.mk J (ε y)) (α.symm_apply_apply x)
  have key := DFunLike.congr_fun (h3 _ k (Ideal.Quotient.mk J) ρ' κ ε ε' P P' _ P₀ e1 e1' e2 e2' e3 e3' hκ r r') b'
  have : Ideal.Quotient.mk J (ε b) = Ideal.Quotient.mk J (ε' b') :=
    (DFunLike.congr_fun hκ b).symm.trans ((congrArg κ e.symm).trans key)
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 this)
  have v1 : C.value a (α b) = (ε b : Qbar) := (DFunLike.congr_fun e5 b).symm
  have v2 : C'.value (F *ᵥ a) (α' b') = (ε' b' : Qbar) := (DFunLike.congr_fun e5' b').symm
  rw [v1, v2, ← AddSubgroupClass.coe_sub, hy, Subring.coe_mul, map_mul]
  exact mul_le_of_le_one_right (v.nonneg _) ((mem_integers hp.ultra).1 y.2)

end AbelianMotives.ClassicalResults₂.Cv

import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Basic
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.AdicCompletion.Completeness

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open ShtukaTheory.Abelian Pre
open Curves (Reduces' Poles')
open scoped LaurentSeries PowerSeries Polynomial

namespace Reduces

variable {R S : Type} [CommRing R] [CommRing S] {g n : ℕ} {M : Pre R n}

theorem div_of_section {φ : R →+* S} {P : M.Pt φ} {N : ℕ} {B : Type} [CommRing B] [Algebra S B]
    {Q : M.Pt ((algebraMap S B).comp φ)} (h : M.Maps (algebraMap S B) P (N • Q)) (γ : B →ₐ[S] S) : ∃ Q' : M.Pt φ, N • Q' = P := by
  have e : γ.toRingHom.comp (algebraMap S B) = RingHom.id S := RingHom.ext fun x => γ.commutes x
  have e' : γ.toRingHom.comp ((algebraMap S B).comp φ) = φ := by rw [← RingHom.comp_assoc, e]; rfl
  exact ⟨M.map _ e' Q, ((h.comp ((maps_map e' Q).nsmul N)).congr e).unique (Maps.id P)⟩

theorem div_field (hM : M.IsModel g) {K : Type} [Field K] [IsAlgClosed K] {φ : R →+* K} (P : M.Pt φ) {N : ℕ}
    (hN : IsUnit (N : K)) : ∃ Q : M.Pt φ, N • Q = P := by
  obtain ⟨B, _, _, Q, _, _, _, h, -⟩ := hM.div P N hN
  have : Nontrivial B := (FaithfulSMul.algebraMap_injective K B).nontrivial
  obtain ⟨𝔪, _⟩ := Ideal.exists_maximal B
  exact div_of_section h ((IsAlgClosed.lift (R := K) (S := B ⧸ 𝔪) (M := K)).comp (Ideal.Quotient.mkₐ K 𝔪))

theorem div_series (hM : M.IsModel g) {K : Type} [Field K] [IsAlgClosed K] {φ : R →+* K⟦X⟧} (P : M.Pt φ) {N : ℕ}
    (hN : IsUnit (N : K)) : ∃ Q : M.Pt φ, N • Q = P := by
  obtain ⟨B, _, _, Q, _, _, _, h, H⟩ := hM.div P N (by simpa using hN.map (PowerSeries.C (R := K)))
  obtain ⟨Q₀, h₀⟩ := div_field hM (M.map (PowerSeries.constantCoeff (R := K)) rfl P) hN
  obtain ⟨α, ⟨hα, -⟩, -⟩ := H K PowerSeries.constantCoeff _ Q₀ (h₀ ▸ maps_map rfl P)
  let f : B →ₐ[K⟦X⟧] K⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : K⟦X⟧)} :=
    { (Ideal.Quotient.mk _).comp ((PowerSeries.C (R := K)).comp α) with
      commutes' x := by
        change Ideal.Quotient.mk _ (PowerSeries.C ((α.comp (algebraMap K⟦X⟧ B)) x)) = Ideal.Quotient.mk _ x
        rw [hα, Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
        simp }
  obtain ⟨γ, -⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete f
  exact div_of_section h γ

theorem exists_system {G : Type} [AddCommGroup G] {ℓ : ℕ} (h : ∀ P : G, ∃ Q, ℓ • Q = P) (j : ℕ) (P : G) :
    ∃ W : ℕ → G, (∀ m, ℓ • W (m + 1) = W m) ∧ W j = P ∧ W 0 = ℓ ^ j • P := by
  choose D hD using h
  have key (m : ℕ) : ℓ ^ m • D^[m] P = P := by
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', pow_succ, mul_smul, hD, ih]
  exact ⟨fun m => ℓ ^ j • D^[m] P, fun m => by
    simp only [Function.iterate_succ_apply']; rw [smul_comm, hD], key j, rfl⟩

theorem mem_range_of_finite {B A F : Type} [CommRing B] [Algebra S B] [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field F]
    [Algebra A F] [IsFractionRing A F] {t : B} (h : (Polynomial.aeval (R := S) t).toRingHom.Finite) (γ : B →+* F) (ψ : S →+* A)
    (x : A) (e : γ.comp (algebraMap S B) = (algebraMap A F).comp ψ) (ht : γ t = algebraMap A F x) (f : B) :
    ∃ y, algebraMap A F y = γ f := by
  have h1 := (h.to_isIntegral f).map γ
  have h2 : γ.comp (Polynomial.aeval (R := S) t).toRingHom = (algebraMap A F).comp (Polynomial.eval₂RingHom ψ x) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simpa using RingHom.congr_fun e a
    · simpa using ht
  rw [h2] at h1
  exact IsIntegrallyClosed.isIntegral_iff.1 h1.of_comp

section charts
variable {L F : Type} [CommRing F] {φ : R →+* S} {l l' : V n R} {μ : L → V n R} {N : ℕ}

theorem fits_smul (hM : M.IsModel g) {χ : R →+* F} {P : M.Pt χ} {p : V n F} (h : M.Fits l μ P p) {c : F}
    (hc : c * lin χ l' p = 1) : M.Fits l' μ P (c • p) ∧ lin χ l (c • p) = c :=
  ⟨⟨hM.has_smul h.1 (Units.mkOfMulEqOne c _ hc), by rw [lin_smul, hc], fun k => by rw [lin_smul, h.2.2 k, mul_zero]⟩,
    by rw [lin_smul, h.2.1, mul_one]⟩

def Same (B : M.Rep φ l μ N) (B' : M.Rep φ l' μ N) (γ : B.B →+* F) (γ' : B'.B →+* F) : Prop :=
  γ.comp (algebraMap S _) = γ'.comp (algebraMap S _) ∧ ∃ (χ : R →+* F) (Q : M.Pt χ), M.Maps γ B.Q Q ∧ M.Maps γ' B'.Q Q

variable {B : M.Rep φ l μ N} {B' : M.Rep φ l' μ N}

theorem Same.symm {γ : B.B →+* F} {γ' : B'.B →+* F} (h : Same B B' γ γ') : Same B' B γ' γ :=
  let ⟨e, χ, Q, a, b⟩ := h; ⟨e.symm, χ, Q, b, a⟩

theorem Same.mul (hM : M.IsModel g) {γ : B.B →+* F} {γ' : B'.B →+* F} (h : Same B B' γ γ') :
    γ' (B'.fn l) * γ (B.fn l') = 1 := by
  obtain ⟨-, χ, Q, a, b⟩ := h
  have ha := hM.fits_map (a.nsmul N) B.fits
  have hb := hM.fits_map (b.nsmul N) B'.fits
  obtain ⟨c, hc⟩ := (hM.has_iff ha.1 hb.1).1 rfl
  have := hb.2.1
  rw [hc, Units.smul_def, lin_smul] at this
  rw [Rep.fn, Rep.fn, map_lin a.1, map_lin b.1, hc, Units.smul_def, lin_smul, ha.2.1, mul_one, this]

theorem exists_same (hM : M.IsModel g) (B' : M.Rep φ l' μ N) (γ : B.B →+* F) {c : F} (hc : c * γ (B.fn l') = 1) :
    ∃ γ', Same B B' γ γ' := by
  have a := maps_map (M := M) (α := γ) rfl B.Q
  rw [Rep.fn, map_lin rfl] at hc
  obtain ⟨γ', ⟨e, b⟩, -⟩ := B'.univ F (γ.comp (algebraMap S _)) _ _ _ rfl
    (fits_smul hM (hM.fits_map (a.nsmul N) B.fits) hc).1
  exact ⟨γ', e.symm, _, _, a, b⟩

theorem exists_frac (hM : M.IsModel g) (hB : RepBasic M) (B' : M.Rep φ l' μ N) (f : B.B) : ∃ (k : ℕ) (f' : B'.B),
    ∀ (γ : B.B →+* F) (γ' : B'.B →+* F), Same B B' γ γ' → γ f * γ' (B'.fn l) ^ k = γ' f' := by
  obtain ⟨e, χ, Q, a, b, -⟩ := hB.overlap B B'
  obtain ⟨k, f', hf⟩ := IsLocalization.Away.surj (B'.fn l) (e (algebraMap B.B _ f))
  refine ⟨k, f', fun γ γ' h => ?_⟩
  have hu : IsUnit (γ' (B'.fn l)) := IsUnit.of_mul_eq_one _ (h.mul hM)
  obtain ⟨eq, χ', Q', a', b'⟩ := h
  let δ : Localization.Away (B'.fn l) →+* F := IsLocalization.Away.lift (B'.fn l) hu
  have hδ : δ.comp (algebraMap B'.B _) = γ' := IsLocalization.Away.lift_comp _ hu
  have h1 : δ.comp (e.toAlgHom.toRingHom.comp (algebraMap B.B _)) = γ := by
    refine hM.rep_ext B ?_ (a.comp (b.of_comp (b'.congr hδ.symm))) a'
    rw [eq, ← hδ]
    ext x
    change δ (e (algebraMap B.B _ (algebraMap S _ x))) = δ (algebraMap B'.B _ (algebraMap S _ x))
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, e.commutes]
  have := congrArg δ hf
  rw [map_mul, map_pow] at this
  rw [← h1, ← hδ]
  exact this

end charts

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem eq_of_norm_le {j a b : ℕ} (ha : a < ℓ ^ j) (hb : b < ℓ ^ j) (h : ‖(a / ℓ ^ j - b / ℓ ^ j : ℚ_[ℓ])‖ ≤ 1) : a = b := by
  have h0 : (0 : ℝ) < ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).pos
  rw [← sub_div, norm_div, Padic.norm_p_pow, div_le_one (zpow_pos h0 _)] at h
  have h1 : ‖(((a : ℤ) - b : ℤ) : ℚ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(j : ℤ)) := by simpa using h
  rw [Padic.norm_int_le_pow_iff_dvd] at h1
  exact ((Nat.modEq_iff_dvd.2 (by exact_mod_cast h1)).eq_of_lt_of_lt hb ha).symm

theorem exists_points (hM : M.IsModel g) (s : M.Setup g) {ω : R →+* Qbar} {tor : (HomologyBasisIndex g → ℚ_[ℓ]) →+ M.Pt ω} (ht : M.IsTate tor)
    (j : ℕ) {d : ℕ} (hd : s.Count ω d) : ∃ Q : Fin (d * (ℓ ^ j) ^ (2 * g)) → M.Pt ω, Function.Injective Q ∧
      ∀ i, ∃ p, M.Fits s.τ s.υ (ℓ ^ j • Q i) p ∧ lin ω s.σ p = 0 := by
  have hℓ : ℓ ≠ 0 := (Fact.out : ℓ.Prime).ne_zero
  have h1 (p : M.poles ω s.σ s.τ s.υ) : ∃ Q : M.Pt ω, M.Fits s.τ s.υ (ℓ ^ j • Q) p.1 := by
    obtain ⟨P, hP⟩ := hM.exists_fits p.2.1 p.2.2.1 p.2.2.2.2
    obtain ⟨Q, rfl⟩ := div_field hM P (N := ℓ ^ j) (Nat.cast_ne_zero.2 (pow_ne_zero j hℓ)).isUnit
    exact ⟨Q, hP⟩
  choose Q hQ using h1
  let T (a : HomologyBasisIndex g → Fin (ℓ ^ j)) : M.Pt ω := tor fun i => ((a i : ℕ) : ℚ_[ℓ]) / ℓ ^ j
  have hT (a) : ℓ ^ j • T a = 0 := by
    rw [← map_nsmul, ht.1, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have : ((ℓ : ℚ_[ℓ]) ^ j) ≠ 0 := pow_ne_zero j (Nat.cast_ne_zero.2 hℓ)
    simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow, mul_div_cancel₀ _ this]
    exact_mod_cast Padic.norm_int_le_one (p := ℓ) ((a i : ℕ) : ℤ)
  have hT' : Function.Injective T := fun a b h => by
    rw [← sub_eq_zero, ← map_sub, ht.1, pi_norm_le_iff_of_nonneg zero_le_one] at h
    exact funext fun i => Fin.ext (eq_of_norm_le (a i).2 (b i).2 (h i))
  let W (x : M.poles ω s.σ s.τ s.υ × (HomologyBasisIndex g → Fin (ℓ ^ j))) : M.Pt ω := Q x.1 + T x.2
  have hW (x) : M.Fits s.τ s.υ (ℓ ^ j • W x) x.1.1 := by
    rw [smul_add, hT, add_zero]; exact hQ x.1
  have hW' : Function.Injective W := by
    rintro ⟨p, a⟩ ⟨q, b⟩ h
    have h2 := hW (q, b)
    rw [← h] at h2
    obtain rfl : p = q := Subtype.ext (hM.coords_unique (hW (p, a)).1 h2.1 (hW (p, a)).2.1 h2.2.1)
    exact Prod.ext rfl (hT' (add_left_cancel h))
  have hc : Nat.card (M.poles ω s.σ s.τ s.υ × (HomologyBasisIndex g → Fin (ℓ ^ j))) = d * (ℓ ^ j) ^ (2 * g) := by
    rw [Nat.card_prod, hd]; simp [two_mul]
  rw [← hc]
  by_cases h0 : Nat.card (M.poles ω s.σ s.τ s.υ × (HomologyBasisIndex g → Fin (ℓ ^ j))) = 0
  · rw [h0]; exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  · let e := (Nat.equivFinOfCardPos h0).symm
    exact ⟨W ∘ e, hW'.comp e.injective, fun i => ⟨_, hW (e i), (e i).1.2.2.2.1⟩⟩

theorem single_mul : (HahnSeries.single (-1) 1 * HahnSeries.single 1 1 : Qbar⸨X⸩) = 1 := by
  rw [HahnSeries.single_mul_single]; simp

theorem exists_pole (hM : M.IsModel g) {s : M.Setup g} {ω : R →+* Qbar} {tor : (HomologyBasisIndex g → ℚ_[ℓ]) →+ M.Pt ω} {C} (c : s.Real tor C)
    (j : ℕ) {χ : R →+* Qbar⟦X⟧} (hχ : PowerSeries.C.comp ω = χ) (Q : M.Pt χ) (p : V n Qbar⟦X⟧)
    (hp : M.Fits s.τ s.υ (ℓ ^ j • Q) p) (hσ : lin χ s.σ p = .X) :
    ∃ b, C.IsPole b ∧ M.Maps b (c.Q j) (M.map (algebraMap Qbar⟦X⟧ Qbar⸨X⸩) rfl Q) := by
  obtain ⟨W, hW, hj, h0⟩ := exists_system (fun P : M.Pt χ => div_series hM P (N := ℓ)
    (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero).isUnit) j Q
  rw [← h0] at hp
  have h1 := hM.fits_map (maps_map (α := algebraMap Qbar⟦X⟧ Qbar⸨X⸩) rfl (W 0)) hp
  obtain ⟨h2, h3⟩ := fits_smul hM (l' := s.σ) (c := HahnSeries.single (-1) 1) h1 (by
    rw [← map_lin rfl, hσ, ← single_mul]; congr 1; exact PowerSeries.coe_X)
  obtain ⟨b, ⟨e, hb⟩, -⟩ := c.lim.univ Qbar⸨X⸩ ((algebraMap Qbar⟦X⟧ Qbar⸨X⸩).comp PowerSeries.C) _
    (fun m => M.map (algebraMap Qbar⟦X⟧ Qbar⸨X⸩) rfl (W m)) _ (by rw [← hχ]; rfl)
    (fun m => by rw [← map_nsmul, hW]) h2
  refine ⟨b, ⟨fun a => (RingHom.congr_fun e a).trans (PowerSeries.coe_C a), ?_⟩, hj ▸ hb j⟩
  have h4 := hM.fits_map (hb 0) c.lim.fits
  have h5 : C.t = lin _ s.τ c.p := c.y 0
  rw [h5, map_lin (hb 0).1, hM.coords_unique h4.1 h2.1 h4.2.1 h2.2.1, h3]

theorem system_eq {G : Type} [AddCommGroup G] {ℓ : ℕ} {W : ℕ → G} (h : ∀ m, ℓ • W (m + 1) = W m) (j : ℕ) : ℓ ^ j • W j = W 0 := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, mul_smul, h, ih]

theorem coeff_of_mul {x y : Qbar⸨X⸩} {a : ℤ} {k : ℕ} (h : x * HahnSeries.single a 1 ^ k = y) (m : ℤ) :
    y.coeff m = x.coeff (m - k * a) := by
  rw [← h, HahnSeries.single_pow, HahnSeries.coeff_mul_single]; simp

end Reduces

open Reduces in
theorem realReduces_of {R : Type} [CommRing R] {n g : ℕ} {M : Pre R n} {ℓ : ℕ} [Fact ℓ.Prime] (hM : M.IsModel g)
    (hV : LValuation) (hB : RepBasic M) (hF : PencilFinite M g) (hE : PencilEtale M g) (hX : PencilExpand M g)
    (hm : RealModel M g ℓ) : RealReduces M g ℓ := by
  intro s p v φ ω tor C c j d hv hp hω hd
  obtain ⟨_, _, hu, k, _, _, ρ, -, _, hρ⟩ := hV p v hv
  have hN : IsUnit ((ℓ ^ j : ℕ) : integers v) := hu _ fun h =>
    hp ((Nat.prime_dvd_prime_iff_eq hv.prime Fact.out).1 (hv.prime.dvd_of_dvd_pow h))
  obtain ⟨B⟩ := hB.nonempty φ s.σ s.υ (ℓ ^ j) hN
  obtain ⟨B'⟩ := hB.nonempty φ s.τ s.υ (ℓ ^ j) hN
  obtain ⟨α, hα⟩ := hm s p v φ ω tor C c j B hv hp hω
  have := ((hE _ _ _ s.pencil _ φ _ hN).2 B).1
  refine ⟨Algebra.Smooth.of_equiv α, ?_⟩
  have fin := ((hF _ _ _ s.pencil.symm _ φ _ hN).2 B').1
  obtain ⟨hX1, hX2⟩ := (hX _ _ _ s.pencil.symm _ φ _ hN (integers v)).2 B'
  set a : B.B →+* C.A := (C.model v j).val.toRingHom.comp α.toAlgHom.toRingHom with ha
  have a1 (f) : a f = (α f).1 := rfl
  have a2 (x : integers v) : a (algebraMap _ _ x) = algebraMap Qbar C.A x := by rw [a1, α.commutes]; rfl
  have a3 : a (B.fn s.τ) = C.t := by
    rw [hM.rep_fn B hα (p' := c.p) (by rw [system_eq c.lim.step]; exact c.lim.fits.1) c.lim.fits.2.1]
    exact (c.y 0).symm
  let ι : (integers v)⟦X⟧ →+* Qbar⸨X⸩ := (algebraMap Qbar⟦X⟧ Qbar⸨X⸩).comp (PowerSeries.map (integers v).subtype)
  have hι (y) (m : ℤ) : (ι y).coeff m = if m < 0 then 0 else (PowerSeries.coeff m.natAbs y).1 := by
    refine (PowerSeries.coeff_coe _ m).trans ?_
    rw [PowerSeries.coeff_map]; rfl
  obtain ⟨Q, hQ, hQ'⟩ := exists_points hM s c.tate j hd
  have key (i) : ∃ (χ : B'.B →+* integers v) (β : B'.B →+* (integers v)⟦X⟧) (b : C.A →+* Qbar⸨X⸩),
      χ.comp (algebraMap _ _) = RingHom.id _ ∧ χ (B'.fn s.σ) = 0 ∧ M.Maps ((integers v).subtype.comp χ) B'.Q (Q i) ∧
      PowerSeries.constantCoeff.comp β = χ ∧ β (B'.fn s.σ) = .X ∧ C.IsPole b ∧ Same B B' (b.comp a) (ι.comp β) := by
    obtain ⟨q, hq, hσ⟩ := hQ' i
    obtain ⟨χ₀, ⟨e, h₀⟩, -⟩ := B'.univ Qbar (integers v).subtype ω (Q i) q hω hq
    have z : χ₀ (B'.fn s.σ) = 0 := (hM.rep_fn B' h₀ hq.1 hq.2.1 _).trans hσ
    have mem (f) : χ₀ f ∈ integers v := by
      obtain ⟨y, hy⟩ := mem_range_of_finite (A := integers v) fin χ₀ (RingHom.id _) 0 e (by rw [z, map_zero]) f
      exact hy ▸ y.2
    let χ : B'.B →+* integers v := χ₀.codRestrict _ mem
    have e' (x) : χ (algebraMap _ _ x) = x := Subtype.ext (RingHom.congr_fun e x)
    have z' : χ (B'.fn s.σ) = 0 := Subtype.ext z
    obtain ⟨β, ⟨b1, b2, b3⟩, -⟩ := hX1 χ z'
    let β' := (PowerSeries.map (integers v).subtype).comp β
    have b4 (x : integers v) : β' (algebraMap _ _ x) = PowerSeries.C x.1 := by
      change PowerSeries.map (integers v).subtype (β _) = _
      rw [b3, e', PowerSeries.map_C]; rfl
    have m1 := maps_map (M := M) (α := β') rfl B'.Q
    obtain ⟨b, hb, hb'⟩ := exists_pole hM c j (by rw [← hω]; exact RingHom.ext fun r => (b4 (φ r)).symm) _ _
      (hM.fits_map (m1.nsmul _) B'.fits) (by
        rw [← map_lin rfl]
        change PowerSeries.map (integers v).subtype (β (B'.fn s.σ)) = _
        rw [b2, PowerSeries.map_X])
    refine ⟨χ, β, b, RingHom.ext e', z', h₀, b1, b2, hb, RingHom.ext fun x => ?_, _, _, hα.comp hb',
      (m1.comp (maps_map (α := algebraMap Qbar⟦X⟧ Qbar⸨X⸩) rfl _)).congr rfl⟩
    change b (a (algebraMap _ _ x)) = algebraMap Qbar⟦X⟧ Qbar⸨X⸩ (β' (algebraMap _ _ x))
    rw [a2, hb.1, b4]
    exact (PowerSeries.coe_C _).symm
  choose χ β b k1 k2 k3 k4 k5 k6 k7 using key
  refine ⟨b, k6, fun i m f hf => ?_, fun i i' hi => ?_⟩
  · obtain ⟨f₀, h₀⟩ := α.surjective ⟨f, hf⟩
    obtain ⟨e, f', H⟩ := exists_frac (F := Qbar⸨X⸩) hM hB B' f₀
    have h1 := H _ _ (k7 i)
    have h2 : (ι.comp (β i)) (B'.fn s.σ) = HahnSeries.single 1 1 := by
      change algebraMap Qbar⟦X⟧ Qbar⸨X⸩ (PowerSeries.map _ (β i _)) = _
      rw [k5, PowerSeries.map_X]; exact PowerSeries.coe_X
    rw [h2, RingHom.comp_apply, a1, h₀, RingHom.comp_apply] at h1
    have h3 := coeff_of_mul h1 (m + e * 1)
    rw [add_sub_cancel_right, hι] at h3
    rw [← h3, ← mem_integers hv.ultra]
    split_ifs
    exacts [zero_mem _, Subtype.property _]
  · have h1 : ρ.comp (χ i) ≠ ρ.comp (χ i') := fun h => by
      have := hX2 k ρ _ _ ((k1 i).trans (k1 i').symm) (k2 i) (k2 i') h
      exact hi (hQ ((k3 i).unique (this ▸ k3 i')))
    obtain ⟨f', h2⟩ := DFunLike.ne_iff.1 h1
    obtain ⟨e, f, H⟩ := exists_frac (F := Qbar⸨X⸩) hM hB B f'
    have H' (b) (hb : C.IsPole b) (γ) (h : Same B B' (b.comp a) γ) (m : ℤ) : (b (α f).1).coeff m = (γ f').coeff (m + e) := by
      have h1 := H _ _ h.symm
      rw [RingHom.comp_apply, a3, hb.2] at h1
      exact (coeff_of_mul h1 m).trans (by congr 1; ring)
    refine ⟨(α f).1, (α f).2, e, fun b hb m hm => ?_, ?_⟩
    · have ht : (b.comp a) (B.fn s.τ) = HahnSeries.single (-1) 1 := by rw [RingHom.comp_apply, a3, hb.2]
      obtain ⟨γ, h⟩ := exists_same hM B' (b.comp a) (c := HahnSeries.single 1 1) (by rw [ht, mul_comm, single_mul])
      have h3 := h.mul hM
      rw [ht] at h3
      obtain ⟨y, hy⟩ := mem_range_of_finite (A := Qbar⟦X⟧) fin γ (PowerSeries.C.comp (integers v).subtype) .X
        (by
          rw [← h.1]
          refine RingHom.ext fun x => ?_
          change b (a (algebraMap _ _ x)) = _
          rw [a2, hb.1]
          exact (PowerSeries.coe_C _).symm)
        ((left_inv_eq_right_inv h3 single_mul).trans PowerSeries.coe_X.symm) f'
      rw [H' b hb γ h, ← hy]
      exact (PowerSeries.coeff_coe _ _).trans (ite_eq_left (by omega))
    · have h4 (i) : (b i (α f).1).coeff (-e) = (χ i f').1 := by
        rw [H' _ (k6 i) _ (k7 i), RingHom.comp_apply, hι, ← k4]
        simp
      rw [h4, h4]
      have h5 := (mem_integers hv.ultra).1 (χ i f' - χ i' f').2
      have h6 := mt (hρ (χ i f' - χ i' f')).2 (by rw [map_sub, sub_eq_zero]; exact h2)
      exact le_antisymm h5 (not_lt.1 h6)

end AbelianMotives.ClassicalResults₂.Cv

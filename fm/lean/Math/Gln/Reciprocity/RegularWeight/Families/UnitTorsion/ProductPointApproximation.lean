import Mathlib
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Trunc
section

open Filter

noncomputable section
namespace Classicality
namespace IntegralPointAssembly

theorem ultrafilter_eventually_const {β : Type} [Finite β] (U : Ultrafilter ℕ) (u : ℕ → β) : ∃ b, ∀ᶠ n in (U : Filter ℕ), u n = b := by
  by_contra hne
  have h1 : ∀ b, ∀ᶠ n in (U : Filter ℕ), u n ≠ b := fun b => Ultrafilter.eventually_not.2 (not_exists.1 hne b)
  obtain ⟨n, hn⟩ := (Filter.eventually_all.2 h1).exists
  exact hn (u n) rfl

theorem assemble {R : ℕ → Type} [∀ n, CommRing (R n)] {F : Type} [NormedCommRing F] (U : Ultrafilter ℕ)
    (k : ∀ n, Ideal (R n)) (C : ℕ) (S0 : Set ℕ) (hS0 : S0 ∈ U)
    (hfin : ∀ n ∈ S0, Finite (R n ⧸ k n) ∧ Nat.card (R n ⧸ k n) ≤ C)
    (Y : (∀ n, R n) →+* F) (ε : ℝ) (hy1 : ∀ b, ‖Y b‖ ≤ 1)
    (hk : ∀ b : ∀ n, R n, (∀ᶠ n in (U : Filter ℕ), b n ∈ k n) → ‖Y b‖ ≤ ε) :
    ∃ x : ∀ n, R n → F, (∀ᶠ n in (U : Filter ℕ), (∀ b ∈ k n, ‖x n b‖ ≤ ε) ∧ (∀ b, ‖x n b‖ ≤ 1) ∧
      ‖x n 1 - 1‖ ≤ ε ∧ ∀ b b', ‖x n (b + b') - (x n b + x n b')‖ ≤ ε ∧ ‖x n (b * b') - x n b * x n b'‖ ≤ ε) ∧
    ∀ b : ∀ n, R n, ∀ᶠ n in (U : Filter ℕ), ‖x n (b n) - Y b‖ ≤ ε := by
  classical
  have henc : ∀ n, ∃ e : R n ⧸ k n → Fin (C + 1), n ∈ S0 → Function.Injective e := by
    intro n
    by_cases hn : n ∈ S0
    · obtain ⟨hf, hc⟩ := hfin n hn
      haveI := hf
      let q := Finite.equivFin (R n ⧸ k n)
      have hle : Nat.card (R n ⧸ k n) ≤ C + 1 := by omega
      exact ⟨fun u => Fin.castLE hle (q u), fun _ => (Fin.castLE_injective hle).comp q.injective⟩
    · exact ⟨fun _ => 0, fun h => absurd h hn⟩
  choose e he using henc
  let dec : ∀ n, Fin (C + 1) → R n ⧸ k n := fun n => Function.invFun (e n)
  have hde : ∀ n ∈ S0, ∀ u, dec n (e n u) = u := fun n hn u => Function.leftInverse_invFun (he n hn) u
  let lift : ∀ n, R n ⧸ k n → R n := fun n => Function.surjInv Ideal.Quotient.mk_surjective
  let β : Fin (C + 1) → ∀ n, R n := fun q n => lift n (dec n q)
  have hmkβ : ∀ q m, Ideal.Quotient.mk (k m) (β q m) = dec m q := fun q m => Function.surjInv_eq _ _
  let D : ℕ → (Fin (C + 1) → Fin (C + 1) → Fin (C + 1)) × (Fin (C + 1) → Fin (C + 1) → Fin (C + 1)) ×
      Fin (C + 1) × Fin (C + 1) :=
    fun n => (fun a b => e n (dec n a + dec n b), fun a b => e n (dec n a * dec n b), e n 0, e n 1)
  obtain ⟨d, hd⟩ := ultrafilter_eventually_const U D
  have hS : ∀ᶠ n in (U : Filter ℕ), n ∈ S0 ∧ D n = d := (show ∀ᶠ n in (U : Filter ℕ), n ∈ S0 from hS0).and hd
  have hdm : ∀ m, m ∈ S0 ∧ D m = d → (∀ a a', dec m (d.1 a a') = dec m a + dec m a') ∧
      (∀ a a', dec m (d.2.1 a a') = dec m a * dec m a') ∧ dec m d.2.2.1 = 0 ∧ dec m d.2.2.2 = 1 := by
    rintro m ⟨hm, hDm⟩
    rw [← hDm]
    exact ⟨fun a a' => hde m hm _, fun a a' => hde m hm _, hde m hm _, hde m hm _⟩
  have hen : ∀ n, n ∈ S0 ∧ D n = d → (∀ u u', e n (u + u') = d.1 (e n u) (e n u')) ∧
      (∀ u u', e n (u * u') = d.2.1 (e n u) (e n u')) ∧ e n 0 = d.2.2.1 ∧ e n 1 = d.2.2.2 := by
    rintro n ⟨hn, hDn⟩
    rw [← hDn]
    refine ⟨fun u u' => ?_, fun u u' => ?_, rfl, rfl⟩
    · show e n (u + u') = e n (dec n (e n u) + dec n (e n u'))
      rw [hde n hn, hde n hn]
    · show e n (u * u') = e n (dec n (e n u) * dec n (e n u'))
      rw [hde n hn, hde n hn]
  have hsmall : ∀ b : ∀ m, R m, (∀ m, m ∈ S0 ∧ D m = d → Ideal.Quotient.mk (k m) (b m) = 0) → ‖Y b‖ ≤ ε :=
    fun b hb => hk b (hS.mono fun m hm => Ideal.Quotient.eq_zero_iff_mem.1 (hb m hm))
  let x : ∀ n, R n → F := fun n r => Y (β (e n (Ideal.Quotient.mk (k n) r)))
  refine ⟨x, hS.mono fun n hn => ⟨fun b hb => ?_, fun b => hy1 _, ?_, fun b b' => ⟨?_, ?_⟩⟩, fun b => ?_⟩
  · show ‖Y (β (e n (Ideal.Quotient.mk (k n) b)))‖ ≤ ε
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hb, (hen n hn).2.2.1]
    exact hsmall _ fun m hm => by rw [hmkβ, (hdm m hm).2.2.1]
  · show ‖Y (β (e n (Ideal.Quotient.mk (k n) 1))) - 1‖ ≤ ε
    rw [map_one, (hen n hn).2.2.2]
    have h1 := hsmall (β d.2.2.2 - 1) fun m hm => by
      rw [Pi.sub_apply, map_sub, hmkβ, (hdm m hm).2.2.2, Pi.one_apply, map_one, sub_self]
    rwa [map_sub, map_one] at h1
  · show ‖Y (β (e n (Ideal.Quotient.mk (k n) (b + b')))) - (Y (β (e n (Ideal.Quotient.mk (k n) b))) +
      Y (β (e n (Ideal.Quotient.mk (k n) b'))))‖ ≤ ε
    rw [map_add, (hen n hn).1]
    have h1 := hsmall (β (d.1 (e n (Ideal.Quotient.mk (k n) b)) (e n (Ideal.Quotient.mk (k n) b'))) -
        (β (e n (Ideal.Quotient.mk (k n) b)) + β (e n (Ideal.Quotient.mk (k n) b')))) fun m hm => by
      rw [Pi.sub_apply, Pi.add_apply, map_sub, map_add, hmkβ, hmkβ, hmkβ, (hdm m hm).1, sub_self]
    rwa [map_sub, map_add] at h1
  · show ‖Y (β (e n (Ideal.Quotient.mk (k n) (b * b')))) - Y (β (e n (Ideal.Quotient.mk (k n) b))) *
      Y (β (e n (Ideal.Quotient.mk (k n) b')))‖ ≤ ε
    rw [map_mul, (hen n hn).2.1]
    have h1 := hsmall (β (d.2.1 (e n (Ideal.Quotient.mk (k n) b)) (e n (Ideal.Quotient.mk (k n) b'))) -
        (β (e n (Ideal.Quotient.mk (k n) b)) * β (e n (Ideal.Quotient.mk (k n) b')))) fun m hm => by
      rw [Pi.sub_apply, Pi.mul_apply, map_sub, map_mul, hmkβ, hmkβ, hmkβ, (hdm m hm).2.1, sub_self]
    rwa [map_sub, map_mul] at h1
  · obtain ⟨q0, hq0⟩ := ultrafilter_eventually_const U (fun n => e n (Ideal.Quotient.mk (k n) (b n)))
    have hb := hk (β q0 - b) ((hS.and hq0).mono fun m hm => by
      have hqm : e m (Ideal.Quotient.mk (k m) (b m)) = q0 := hm.2
      rw [← Ideal.Quotient.eq_zero_iff_mem, Pi.sub_apply, map_sub, hmkβ, ← hqm, hde m hm.1.1, sub_self])
    filter_upwards [hq0] with n hn
    have hqn : e n (Ideal.Quotient.mk (k n) (b n)) = q0 := hn
    show ‖Y (β (e n (Ideal.Quotient.mk (k n) (b n)))) - Y b‖ ≤ ε
    rw [hqn, ← map_sub]
    exact hb

end IntegralPointAssembly
end Classicality
end
end
section

open IsDedekindDomain FractionalIdeal nonZeroDivisors

set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality.UnitSpanElements
variable {K : Type*} [Field K] (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]

def spn (x : Kˣ) : FractionalIdeal R⁰ K := spanSingleton R⁰ (x : K)

theorem spn_ne_zero (x : Kˣ) : spn R x ≠ 0 := by
  simp [spn, spanSingleton_eq_zero_iff]

theorem principalSpan_mul (x y : Kˣ) : spn R (x * y) = spn R x * spn R y := by
  simp [spn, spanSingleton_mul_spanSingleton]

theorem spn_one_eq_one : spn R (1 : Kˣ) = 1 := by
  simp [spn]

def vv (x : Kˣ) : HeightOneSpectrum R →₀ ℤ :=
  Finsupp.ofSupportFinite (fun v => count K v (spn R x)) (Filter.eventually_cofinite.mp (finite_factors _))

theorem vv_eq_count_spn (x : Kˣ) (v : HeightOneSpectrum R) : vv R x v = count K v (spn R x) := rfl

def vh : Additive Kˣ →+ (HeightOneSpectrum R →₀ ℤ) where
  toFun x := vv R x.toMul
  map_zero' := by
    ext v; simp only [toMul_zero, vv_eq_count_spn, spn_one_eq_one, Finsupp.coe_zero, Pi.zero_apply]; exact count_one K v
  map_add' x y := by
    ext v; simp only [toMul_add, vv_eq_count_spn, Finsupp.add_apply, principalSpan_mul]
    exact count_mul K v (spn_ne_zero _ _) (spn_ne_zero _ _)

theorem vh_ofMul_eq_count_spn (x : Kˣ) (v : HeightOneSpectrum R) : vh R (Additive.ofMul x) v = count K v (spn R x) := rfl


theorem exists_pi [Fintype (ClassGroup R)] (v : HeightOneSpectrum R) :
    ∃ π : Kˣ, spn R π = (v.asIdeal : FractionalIdeal R⁰ K) ^ Fintype.card (ClassGroup R) := by
  have h0 : v.asIdeal ≠ 0 := v.ne_bot
  have hm : v.asIdeal ^ Fintype.card (ClassGroup R) ∈ (Ideal R)⁰ :=
    pow_mem (mem_nonZeroDivisors_of_ne_zero h0) _
  have hp : (v.asIdeal ^ Fintype.card (ClassGroup R)).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff hm]
    have : ClassGroup.mk0 ⟨_, hm⟩ = (ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero h0⟩) ^ Fintype.card (ClassGroup R) := by
      rw [← map_pow]; rfl
    rw [this, pow_card_eq_one]
  obtain ⟨g, hg⟩ := hp
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp only [Submodule.span_singleton_eq_bot.mpr rfl] at hg
    exact pow_ne_zero _ h0 (by simpa using hg)
  have hk : algebraMap R K g ≠ 0 := (IsFractionRing.injective R K).ne_iff.mpr hg0 |>.trans_eq (map_zero _) |> fun h => by simpa using h
  refine ⟨Units.mk0 _ hk, ?_⟩
  simp only [spn, Units.val_mk0]
  rw [← coeIdeal_span_singleton, ← coeIdeal_pow, hg]


variable [Fintype (ClassGroup R)]

def pv (v : HeightOneSpectrum R) : Kˣ := (exists_pi (K := K) R v).choose

theorem spn_pv (v : HeightOneSpectrum R) :
    spn R (pv (K := K) R v) = (v.asIdeal : FractionalIdeal R⁰ K) ^ Fintype.card (ClassGroup R) :=
  (exists_pi R v).choose_spec

theorem vh_ofMul_pv (v : HeightOneSpectrum R) :
    vh R (Additive.ofMul (pv (K := K) R v)) = Fintype.card (ClassGroup R) • Finsupp.single v 1 := by
  classical
  ext w
  rw [vh_ofMul_eq_count_spn, spn_pv, count_pow, count_maximal]
  by_cases h : v = w <;> simp [h, Finsupp.single_apply]

def ph : (HeightOneSpectrum R →₀ ℤ) →+ Additive Kˣ :=
  Finsupp.liftAddHom fun v => zmultiplesHom _ (Additive.ofMul (pv (K := K) R v))

theorem vh_comp_ph : (vh R).comp (ph (K := K) R) = Fintype.card (ClassGroup R) • AddMonoidHom.id _ := by
  apply Finsupp.addHom_ext
  intro v k
  simp only [AddMonoidHom.comp_apply, ph, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, map_zsmul, vh_ofMul_pv,
    AddMonoidHom.smul_apply, AddMonoidHom.id_apply]
  rw [smul_comm, Finsupp.smul_single, smul_eq_mul, mul_one]

def uh : Additive Kˣ →+ Additive Kˣ := Fintype.card (ClassGroup R) • AddMonoidHom.id _ - (ph (K := K) R).comp (vh R)

theorem vh_uh_eq_zero (x : Additive Kˣ) : vh R (uh R x) = 0 := by
  have := congrArg (fun f => f (vh R x)) (vh_comp_ph (K := K) R)
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply] at this
  simp [uh, map_sub, map_nsmul, this]


omit [Fintype (ClassGroup R)] in
theorem spn_eq_one_of_vh_eq_zero {x : Kˣ} (hx : vh R (Additive.ofMul x) = 0) : spn R x = 1 := by
  rw [← finprod_heightOneSpectrum_factorization' (hI := spn_ne_zero R x)]
  have : ∀ v : HeightOneSpectrum R, count K v (spn R x) = 0 := fun v => by
    rw [← vh_ofMul_eq_count_spn, hx]; rfl
  simp [this]

omit [Fintype (ClassGroup R)] in
theorem exists_unit {x : Kˣ} (hx : vh R (Additive.ofMul x) = 0) :
    ∃ u : Rˣ, Units.map (algebraMap R K : R →* K) u = x := by
  have h := spn_eq_one_of_vh_eq_zero R hx
  rw [spn, ← spanSingleton_one, spanSingleton_eq_spanSingleton] at h
  obtain ⟨z, hz⟩ := h
  refine ⟨z⁻¹, Units.ext ?_⟩
  rw [Units.smul_def, Algebra.smul_def] at hz
  simp only [Units.coe_map, MonoidHom.coe_coe]
  have hu : algebraMap R K ((z⁻¹ : Rˣ) : R) * algebraMap R K (z : R) = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  calc algebraMap R K ((z⁻¹ : Rˣ) : R) = algebraMap R K ((z⁻¹ : Rˣ) : R) * (algebraMap R K (z : R) * x) := by rw [hz, mul_one]
    _ = x := by rw [← mul_assoc, hu, one_mul]

omit [Fintype (ClassGroup R)] in
theorem vh_units_map_eq_zero (ε : Rˣ) : vh R (Additive.ofMul (Units.map (algebraMap R K : R →* K) ε)) = 0 := by
  have h : spn R (Units.map (algebraMap R K : R →* K) ε) = 1 := by
    rw [spn, ← spanSingleton_one, spanSingleton_eq_spanSingleton]
    refine ⟨ε⁻¹, ?_⟩
    rw [Units.smul_def, Algebra.smul_def]
    simp only [Units.coe_map, MonoidHom.coe_coe]
    rw [← map_mul, Units.inv_mul, map_one]
  ext v
  rw [vh_ofMul_eq_count_spn, h]
  exact count_one K v

omit [Fintype (ClassGroup R)] in
theorem map_inj : Function.Injective (Units.map (algebraMap R K : R →* K)) := by
  intro a b h
  exact Units.ext (IsFractionRing.injective R K (by simpa using congrArg Units.val h))

def uc (x : Kˣ) : Rˣ := (exists_unit R (vh_uh_eq_zero (K := K) R (Additive.ofMul x))).choose

theorem units_map_uc_eq_uh (x : Kˣ) : Units.map (algebraMap R K : R →* K) (uc R x) = (uh (K := K) R (Additive.ofMul x)).toMul :=
  (exists_unit R (vh_uh_eq_zero (K := K) R (Additive.ofMul x))).choose_spec

def um : Kˣ →* Rˣ where
  toFun := uc R
  map_one' := map_inj (K := K) R (by
    have h1 : uh (K := K) R (Additive.ofMul (1 : Kˣ)) = 0 := map_zero _
    rw [units_map_uc_eq_uh, h1, MonoidHom.map_one]; rfl)
  map_mul' x y := map_inj (K := K) R (by
    have h2 : uh (K := K) R (Additive.ofMul (x * y)) = uh R (Additive.ofMul x) + uh R (Additive.ofMul y) := by
      rw [ofMul_mul, map_add]
    rw [MonoidHom.map_mul, units_map_uc_eq_uh, units_map_uc_eq_uh, units_map_uc_eq_uh, h2, toMul_add])

theorem um_apply_unit (ε : Rˣ) : um (K := K) R (Units.map (algebraMap R K : R →* K) ε) = ε ^ Fintype.card (ClassGroup R) := by
  apply map_inj (K := K) R
  change Units.map _ (uc R _) = _
  rw [units_map_uc_eq_uh, map_pow]
  simp [uh, vh_units_map_eq_zero]

end Classicality.UnitSpanElements
end
end
section

noncomputable section
namespace Classicality.UnitLatticeFiniteIndex

theorem fin_idx (r h : ℕ) (hh : 0 < h) (S : Subgroup (Multiplicative (Fin r → ℤ))) (hS : ∀ y, y ^ h ∈ S) :
    S.FiniteIndex := by
  have hsurj : Function.Surjective (fun y : Fin r → Fin h =>
      (QuotientGroup.mk (Multiplicative.ofAdd (fun i => ((y i : ℕ) : ℤ))) : Multiplicative (Fin r → ℤ) ⧸ S)) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H z =>
      have hh' : (0 : ℤ) < h := by exact_mod_cast hh
      refine ⟨fun i => ⟨((Multiplicative.toAdd z i) % (h : ℤ)).toNat, ?_⟩, ?_⟩
      · have h1 := Int.emod_nonneg (Multiplicative.toAdd z i) hh'.ne'
        have h2 := Int.emod_lt_of_pos (Multiplicative.toAdd z i) hh'
        omega
      · rw [QuotientGroup.eq]
        convert hS (Multiplicative.ofAdd (fun i => Multiplicative.toAdd z i / h)) using 1
        apply Multiplicative.toAdd.injective
        funext i
        have h1 := Int.emod_nonneg (Multiplicative.toAdd z i) hh'.ne'
        have h3 := Int.emod_add_ediv_mul (Multiplicative.toAdd z i) h
        simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_pow, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, nsmul_eq_mul]
        rw [Int.toNat_of_nonneg h1]
        linarith
  have : Finite (Multiplicative (Fin r → ℤ) ⧸ S) := Finite.of_surjective _ hsurj
  exact Subgroup.finiteIndex_of_finite_quotient


def rl {r : ℕ} {G : Type*} [CommGroup G] (ν₁ : G →* Multiplicative (Fin r → ℤ)) : Submodule ℤ (Fin r → ℤ) where
  carrier := {v | Multiplicative.ofAdd v ∈ ν₁.range}
  add_mem' {a b} ha hb := by
    show Multiplicative.ofAdd (a + b) ∈ ν₁.range
    rw [ofAdd_add]; exact mul_mem ha hb
  zero_mem' := by
    show Multiplicative.ofAdd 0 ∈ ν₁.range
    rw [ofAdd_zero]; exact one_mem _
  smul_mem' c v hv := by
    show Multiplicative.ofAdd (c • v) ∈ ν₁.range
    rw [ofAdd_zsmul]; exact zpow_mem hv c

theorem lat (r h : ℕ) (hh : 0 < h) {G : Type*} [CommGroup G] (ν₁ : G →* Multiplicative (Fin r → ℤ)) (Uo : Subgroup G)
    (hp : ∀ y, y ^ h ∈ Uo.map ν₁) :
    ∃ ν₀ : G →* Multiplicative (Fin r → ℤ), Function.Surjective ν₀ ∧ ∀ y, y ^ h ∈ Uo.map ν₀ := by
  have hmem : ∀ v : Fin r → ℤ, h • v ∈ rl ν₁ := by
    intro v
    obtain ⟨u, -, hu⟩ := hp (Multiplicative.ofAdd v)
    exact ⟨u, by rw [hu, ofAdd_nsmul]⟩
  have hr : Module.finrank ℤ (rl ν₁) = r := by
    apply le_antisymm
    · simpa using Submodule.finrank_le (rl ν₁)
    · let f : (Fin r → ℤ) →ₗ[ℤ] rl ν₁ :=
        { toFun := fun v => ⟨h • v, hmem v⟩
          map_add' := fun a b => by ext1; simp [smul_add]
          map_smul' := fun c a => by ext1; simp; ring }
      have hf : Function.Injective f := by
        intro a b hab
        have := congrArg Subtype.val hab
        simp only [f, LinearMap.coe_mk, AddHom.coe_mk] at this
        exact smul_right_injective _ (by omega) this
      simpa using LinearMap.finrank_le_finrank_of_injective hf
  let b := Module.finBasisOfFinrankEq ℤ (rl ν₁) hr
  let F : G →* Multiplicative (Fin r → ℤ) :=
    { toFun := fun g => Multiplicative.ofAdd (b.equivFun ⟨Multiplicative.toAdd (ν₁ g), ⟨g, rfl⟩⟩)
      map_one' := by
        have : (⟨Multiplicative.toAdd (ν₁ 1), ⟨1, rfl⟩⟩ : rl ν₁) = 0 := by ext1; simp
        simp only [this, map_zero, ofAdd_zero]
      map_mul' := fun x y => by
        have : (⟨Multiplicative.toAdd (ν₁ (x * y)), ⟨x * y, rfl⟩⟩ : rl ν₁) =
            ⟨Multiplicative.toAdd (ν₁ x), ⟨x, rfl⟩⟩ + ⟨Multiplicative.toAdd (ν₁ y), ⟨y, rfl⟩⟩ := by ext1; simp
        simp only [this, map_add, ofAdd_add] }
  have hF : ∀ x y, ν₁ x = ν₁ y → F x = F y := by
    intro x y hxy
    simp only [F, MonoidHom.coe_mk, OneHom.coe_mk]
    congr 3
  have hs : Function.Surjective F := by
    intro y
    obtain ⟨g, hg⟩ := (b.equivFun.symm (Multiplicative.toAdd y)).2
    refine ⟨g, ?_⟩
    simp only [F, MonoidHom.coe_mk, OneHom.coe_mk]
    have : (⟨Multiplicative.toAdd (ν₁ g), ⟨g, rfl⟩⟩ : rl ν₁) = b.equivFun.symm (Multiplicative.toAdd y) := by
      ext1; simp [hg]
    rw [this, LinearEquiv.apply_symm_apply, ofAdd_toAdd]
  refine ⟨F, hs, fun y => ?_⟩
  obtain ⟨g, rfl⟩ := hs y
  obtain ⟨u, hu, hu'⟩ := hp (ν₁ g)
  exact ⟨u, hu, by rw [← map_pow]; exact hF _ _ (by rw [hu', map_pow])⟩


theorem coords {G : Type*} [CommGroup G] {M : Type*} {_ : AddCommMonoid M} {_ : Module ℤ M} {r : ℕ}
    (b : Module.Basis (Fin r) ℤ M) (f : G → M) (hf1 : f 1 = 0) (hfm : ∀ x y, f (x * y) = f x + f y)
    (hs : Function.Surjective f) : ∃ d : G →* Multiplicative (Fin r → ℤ), Function.Surjective d := by
  let d : G →* Multiplicative (Fin r → ℤ) :=
    { toFun := fun g => Multiplicative.ofAdd ⇑(b.repr (f g)),
      map_one' := by simp [hf1],
      map_mul' := fun x y => by simp [hfm] }
  refine ⟨d, ?_⟩
  intro y
  obtain ⟨g, hg⟩ := hs (b.repr.symm (Finsupp.equivFunOnFinite.symm (Multiplicative.toAdd y)))
  refine ⟨g, ?_⟩
  simp only [d, MonoidHom.coe_mk, OneHom.coe_mk, hg, LinearEquiv.apply_symm_apply]
  simp

end Classicality.UnitLatticeFiniteIndex
end
end
section

noncomputable section
namespace Classicality
namespace LyingOverPointExistence

variable {T₀ T M K : Type} [CommRing T₀] [CommRing T] [AddCommGroup M] [Module T M] [Field K] [IsAlgClosed K]

abbrev SubringGeneratedByRange (φ : T₀ →+* T) (S : Set T) : Subring T := Subring.closure (Set.range φ ∪ S)

def toGeneratedSubring (φ : T₀ →+* T) (S : Set T) : T₀ →+* SubringGeneratedByRange φ S :=
  φ.codRestrict (SubringGeneratedByRange φ S) (fun b => Subring.subset_closure (Or.inl ⟨b, rfl⟩))

def generatedSubringAnnihilator (φ : T₀ →+* T) (S : Set T) (x : M) : Ideal (SubringGeneratedByRange φ S) :=
  Ideal.comap (SubringGeneratedByRange φ S).subtype (Submodule.span T {x}).annihilator

theorem mem_generatedSubringAnnihilator {φ : T₀ →+* T} {S : Set T} {x : M} (t : SubringGeneratedByRange φ S) : t ∈ generatedSubringAnnihilator φ S x ↔ (t : T) • x = 0 := by
  simp [generatedSubringAnnihilator]

def toAnnihilatorQuotient (φ : T₀ →+* T) (S : Set T) (x : M) : T₀ →+* SubringGeneratedByRange φ S ⧸ generatedSubringAnnihilator φ S x :=
  (Ideal.Quotient.mk (generatedSubringAnnihilator φ S x)).comp (toGeneratedSubring φ S)

theorem toAnnihilatorQuotient_isIntegral (φ : T₀ →+* T) (S : Set T) (x : M)
    (hS : ∀ t ∈ S, ∃ P : Polynomial T₀, P.Monic ∧ ∀ v : M, (P.eval₂ φ t) • v = 0) : (toAnnihilatorQuotient φ S x).IsIntegral := by
  let _ := (toAnnihilatorQuotient φ S x).toAlgebra
  suffices h : ∀ (y : T) (hy : y ∈ SubringGeneratedByRange φ S), IsIntegral T₀ (Ideal.Quotient.mk (generatedSubringAnnihilator φ S x) ⟨y, hy⟩) by
    rintro ⟨⟨y, hy⟩⟩
    exact h y hy
  intro y hy
  induction hy using Subring.closure_induction with
  | mem y hy =>
    rcases hy with ⟨b, rfl⟩ | hy
    · exact isIntegral_algebraMap (x := b)
    · obtain ⟨P, hP, hPv⟩ := hS y hy
      refine ⟨P, hP, ?_⟩
      have e1 : P.eval₂ (algebraMap T₀ (SubringGeneratedByRange φ S ⧸ generatedSubringAnnihilator φ S x)) (Ideal.Quotient.mk (generatedSubringAnnihilator φ S x) ⟨y, Subring.subset_closure (Or.inr hy)⟩)
          = Ideal.Quotient.mk (generatedSubringAnnihilator φ S x) (P.eval₂ (toGeneratedSubring φ S) ⟨y, Subring.subset_closure (Or.inr hy)⟩) := by
        rw [Polynomial.hom_eval₂]; rfl
      have e2 : ((P.eval₂ (toGeneratedSubring φ S) ⟨y, Subring.subset_closure (Or.inr hy)⟩ : SubringGeneratedByRange φ S) : T) = P.eval₂ φ y := by
        have := Polynomial.hom_eval₂ P (toGeneratedSubring φ S) (SubringGeneratedByRange φ S).subtype ⟨y, Subring.subset_closure (Or.inr hy)⟩
        exact this
      rw [e1, Ideal.Quotient.eq_zero_iff_mem, mem_generatedSubringAnnihilator, e2]
      exact hPv x
  | zero => exact isIntegral_zero
  | one => exact isIntegral_one
  | add a b ha hb iha ihb => exact iha.add ihb
  | neg a ha iha => exact iha.neg
  | mul a b ha hb iha ihb => exact iha.mul ihb

theorem exists_point (φ : T₀ →+* T) (S : Set T) (z : T₀ →+* K) (x : M)
    (hS : ∀ t ∈ S, ∃ P : Polynomial T₀, P.Monic ∧ ∀ v : M, (P.eval₂ φ t) • v = 0)
    (hz : ∀ b, φ b • x = 0 → z b = 0) :
    ∃ z' : SubringGeneratedByRange φ S →+* K, (∀ b, z' (toGeneratedSubring φ S b) = z b) ∧ ∀ t : SubringGeneratedByRange φ S, (t : T) • x = 0 → z' t = 0 := by
  let ψ := toAnnihilatorQuotient φ S x
  have hint := toAnnihilatorQuotient_isIntegral φ S x hS
  letI : Algebra T₀ (SubringGeneratedByRange φ S ⧸ generatedSubringAnnihilator φ S x) := ψ.toAlgebra
  haveI : Algebra.IsIntegral T₀ (SubringGeneratedByRange φ S ⧸ generatedSubringAnnihilator φ S x) := ⟨hint⟩
  haveI : (RingHom.ker z).IsPrime := RingHom.ker_isPrime z
  have hle : (⊥ : Ideal (SubringGeneratedByRange φ S ⧸ generatedSubringAnnihilator φ S x)).comap (algebraMap T₀ _) ≤ RingHom.ker z := by
    intro b hb
    rw [Ideal.mem_comap, Ideal.mem_bot] at hb
    have hb' : Ideal.Quotient.mk (generatedSubringAnnihilator φ S x) (toGeneratedSubring φ S b) = 0 := hb
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_generatedSubringAnnihilator] at hb'
    exact hz b hb'
  obtain ⟨Q, -, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker z) ⊥ hle
  haveI := hQ
  let J₀ : Ideal T₀ := Q.comap ψ
  have hJ : J₀ = RingHom.ker z := hQc
  let g : T₀ ⧸ J₀ →+* K := Ideal.Quotient.lift J₀ z (fun a ha => by rw [hJ] at ha; exact ha)
  have hg : Function.Injective g := by
    refine (injective_iff_map_eq_zero g).2 fun a ha => ?_
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.eq_zero_iff_mem, hJ]
    exact ha
  let qm : T₀ ⧸ J₀ →+* (SubringGeneratedByRange φ S ⧸ generatedSubringAnnihilator φ S x) ⧸ Q := Ideal.quotientMap Q ψ le_rfl
  letI : Algebra (T₀ ⧸ J₀) ((SubringGeneratedByRange φ S ⧸ generatedSubringAnnihilator φ S x) ⧸ Q) := qm.toAlgebra
  letI : Algebra (T₀ ⧸ J₀) K := g.toAlgebra
  haveI : Module.IsTorsionFree (T₀ ⧸ J₀) ((SubringGeneratedByRange φ S ⧸ generatedSubringAnnihilator φ S x) ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr Ideal.quotientMap_injective
  haveI : Module.IsTorsionFree (T₀ ⧸ J₀) K := Module.isTorsionFree_iff_algebraMap_injective.mpr hg
  haveI : Algebra.IsIntegral (T₀ ⧸ J₀) ((SubringGeneratedByRange φ S ⧸ generatedSubringAnnihilator φ S x) ⧸ Q) := ⟨RingHom.IsIntegral.quotient ψ hint⟩
  let L := IsAlgClosed.lift (R := T₀ ⧸ J₀) (S := (SubringGeneratedByRange φ S ⧸ generatedSubringAnnihilator φ S x) ⧸ Q) (M := K)
  refine ⟨L.toRingHom.comp ((Ideal.Quotient.mk Q).comp (Ideal.Quotient.mk (generatedSubringAnnihilator φ S x))), ?_, ?_⟩
  · intro b
    have e : (Ideal.Quotient.mk Q) (Ideal.Quotient.mk (generatedSubringAnnihilator φ S x) (toGeneratedSubring φ S b)) =
        algebraMap (T₀ ⧸ J₀) _ (Ideal.Quotient.mk J₀ b) := (Ideal.quotientMap_mk (f := ψ) (H := le_rfl)).symm
    show L ((Ideal.Quotient.mk Q) (Ideal.Quotient.mk (generatedSubringAnnihilator φ S x) (toGeneratedSubring φ S b))) = z b
    rw [e, L.commutes]
    rfl
  · intro t ht
    have : Ideal.Quotient.mk (generatedSubringAnnihilator φ S x) t = 0 := by rw [Ideal.Quotient.eq_zero_iff_mem, mem_generatedSubringAnnihilator]; exact ht
    simp [this]



theorem norm_root_le {K R : Type} [NormedField K] [IsUltrametricDist K] [CommRing R] (z : R →+* K)
    (hz : ∀ b, ‖z b‖ ≤ 1) (P : Polynomial R) (hP : P.Monic) (a : K) (ha : P.eval₂ z a = 0) : ‖a‖ ≤ 1 := by
  by_contra h
  push_neg at h
  set d := P.natDegree with hd
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at ha
  have hlead : P.coeff d = 1 := hP
  rw [hlead, map_one, one_mul] at ha
  have heq : a ^ d = -∑ i ∈ Finset.range d, z (P.coeff i) * a ^ i := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact ha
  cases hd0 : d with
  | zero =>
    rw [hd0] at heq
    simp at heq
  | succ k =>
    rw [hd0] at heq
    have hb : ‖∑ i ∈ Finset.range (k + 1), z (P.coeff i) * a ^ i‖ ≤ ‖a‖ ^ k := by
      apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
      intro i hi
      rw [norm_mul, norm_pow]
      have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      calc ‖z (P.coeff i)‖ * ‖a‖ ^ i ≤ 1 * ‖a‖ ^ k := by
            apply mul_le_mul (hz _) (pow_le_pow_right₀ h.le hi') (by positivity) zero_le_one
        _ = ‖a‖ ^ k := one_mul _
    have h2 : ‖a ^ (k + 1)‖ ≤ ‖a‖ ^ k := by rw [heq, norm_neg]; exact hb
    rw [norm_pow, pow_succ] at h2
    have hpos : 0 < ‖a‖ ^ k := by positivity
    nlinarith

end LyingOverPointExistence
end Classicality
end
end
section

noncomputable section
namespace Classicality
namespace TorsionAnnihilatorNormBound

theorem krull_step {B : Type} [CommRing B] (I G : Ideal B) [IsNoetherianRing (B ⧸ I)] (u : B)
    (hu : ∀ i, u ∈ G ^ i ⊔ I) : ∃ γ ∈ G, (1 - γ) * u ∈ I := by
  let q := Ideal.Quotient.mk I
  have hmem : q u ∈ (⨅ i : ℕ, (G.map q) ^ i • ⊤ : Submodule (B ⧸ I) (B ⧸ I)) := by
    rw [Submodule.mem_iInf]
    intro i
    rw [Ideal.smul_eq_mul, Ideal.mul_top, ← Ideal.map_pow]
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hu i)
    have hb0 : q b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hb
    rw [map_add, hb0, add_zero]
    exact Ideal.mem_map_of_mem q ha
  obtain ⟨⟨r, hr⟩, hr'⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff (G.map q) (q u)).mp hmem
  obtain ⟨γ, hγ, rfl⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp hr
  refine ⟨γ, hγ, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, map_one, sub_mul, one_mul]
  have : q γ * q u = q u := hr'
  rw [this, sub_self]

variable {B₀ B M K : Type} [CommRing B₀] [CommRing B] [AddCommGroup M] [Module B M]
  [NormedField K] [IsUltrametricDist K] [IsAlgClosed K]

abbrev torsionPowersMul (p : ℕ) (σ : B) (M : Type) [AddCommGroup M] [Module B M] : Submodule B M :=
  Submodule.torsion' B M (Submonoid.powers ((p : B) * σ))

theorem smul_torsion_mkQ_eq_zero_iff (p : ℕ) (σ : B) (x : M) (y : B) :
    y • (torsionPowersMul p σ M).mkQ x = 0 ↔ ∃ e : ℕ, (((p : B) * σ) ^ e * y) • x = 0 := by
  rw [← LinearMap.map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_torsion'_iff]
  constructor
  · rintro ⟨⟨a, e, rfl⟩, ha⟩
    exact ⟨e, by rw [mul_smul]; exact ha⟩
  · rintro ⟨e, he⟩
    exact ⟨⟨((p : B) * σ) ^ e, ⟨e, rfl⟩⟩, by rw [Submonoid.smul_def, ← mul_smul]; exact he⟩

def toTop (φ : B₀ →+* B) : B →+* Subring.closure (Set.range φ ∪ Set.univ) :=
  (RingHom.id B).codRestrict _ (fun y => Subring.subset_closure (Or.inr (Set.mem_univ y)))

theorem norm_span_lt {r : ℕ} (g : Fin r → B) (zz : B →+* K) (h1 : ∀ y, ‖zz y‖ ≤ 1) (hg : ∀ k, ‖zz (g k)‖ < 1)
    (γ : B) (hγ : γ ∈ Ideal.span (Set.range g)) : ‖zz γ‖ < 1 := by
  obtain ⟨a, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hγ
  rw [map_sum]
  rcases isEmpty_or_nonempty (Fin r) with hr | hr
  · simp
  · obtain ⟨i, -, hi⟩ := IsUltrametricDist.exists_norm_finset_sum_le (Finset.univ : Finset (Fin r))
      (fun k => zz (a k * g k))
    refine lt_of_le_of_lt hi ?_
    rw [map_mul, norm_mul]
    calc ‖zz (a i)‖ * ‖zz (g i)‖ ≤ 1 * ‖zz (g i)‖ := mul_le_mul_of_nonneg_right (h1 _) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hg i

theorem core (φ : B₀ →+* B) (z : B₀ →+* K) (p : ℕ) (hp : (p : K) ≠ 0) (I : Ideal B) (c : ℕ)
    (hI1 : ∀ y ∈ I, ∀ x : M, ((p : B) ^ c * y) • x = 0)
    (hI2 : ∀ y : B, (∀ x : M, ∃ e : ℕ, ((p : B) ^ e * y) • x = 0) → y ∈ I)
    [IsNoetherianRing (B ⧸ I)]
    (hint : ∀ y : B, ∃ P : Polynomial B₀, P.Monic ∧ P.eval₂ φ y ∈ I)
    (hz1 : ∀ b, ‖z b‖ ≤ 1) (σ₀ τ₀ : B₀) (k : ℕ) {r : ℕ} (g : Fin r → B)
    (hu : ∀ i, φ σ₀ ^ k * φ τ₀ ∈ Ideal.span (Set.range g) ^ i ⊔ I) (hτ : z τ₀ ≠ 0)
    (hg : ∀ z' : B →+* K, (∀ b, z' (φ b) = z b) → (∀ b, (∀ x : M, b • x = 0) → z' b = 0) → ∀ j, ‖z' (g j)‖ < 1)
    (x : M) : ∃ b, z b ≠ 0 ∧ ∃ e : ℕ, (φ (b * σ₀ ^ e)) • x = 0 := by
  by_contra hne
  push_neg at hne
  obtain ⟨γ, hγ, hγu⟩ := krull_step I _ _ hu
  let N := torsionPowersMul p (φ σ₀) M
  have hS : ∀ t ∈ (Set.univ : Set B), ∃ P : Polynomial B₀, P.Monic ∧ ∀ v : M ⧸ N, (P.eval₂ φ t) • v = 0 := by
    intro t _
    obtain ⟨P, hP, hPI⟩ := hint t
    refine ⟨P, hP, fun v => ?_⟩
    obtain ⟨m, rfl⟩ := N.mkQ_surjective v
    refine (smul_torsion_mkQ_eq_zero_iff p (φ σ₀) m _).mpr ⟨c, ?_⟩
    have : ((p : B) * φ σ₀) ^ c * P.eval₂ φ t = φ σ₀ ^ c * ((p : B) ^ c * P.eval₂ φ t) := by ring
    rw [this, mul_smul, hI1 _ hPI m, smul_zero]
  have hz : ∀ b, φ b • N.mkQ x = 0 → z b = 0 := by
    intro b hb
    obtain ⟨e, he⟩ := (smul_torsion_mkQ_eq_zero_iff p (φ σ₀) x _).mp hb
    have hb' : φ (b * (p : B₀) ^ e * σ₀ ^ e) • x = 0 := by
      have : φ (b * (p : B₀) ^ e * σ₀ ^ e) = ((p : B) * φ σ₀) ^ e * φ b := by
        simp only [map_mul, map_pow, map_natCast]; ring
      rw [this]; exact he
    by_contra hzb
    have h2 : z (b * (p : B₀) ^ e) ≠ 0 := by
      rw [map_mul, map_pow, map_natCast]; exact mul_ne_zero hzb (pow_ne_zero _ hp)
    exact hne _ h2 e hb'
  obtain ⟨z', hz'1, hz'2⟩ := LyingOverPointExistence.exists_point (K := K) φ Set.univ z (N.mkQ x) hS hz
  let zz : B →+* K := z'.comp (toTop φ)
  have hzzφ : ∀ b, zz (φ b) = z b := fun b => hz'1 b
  have hzzx : ∀ y : B, y • N.mkQ x = 0 → zz y = 0 := fun y hy => hz'2 (toTop φ y) hy
  have hkill : ∀ y : B, (∀ m : M, y • m = 0) → zz y = 0 := fun y hy =>
    hzzx y (by rw [← LinearMap.map_smul, hy, map_zero])
  have hpK : zz (p : B) ≠ 0 := by rw [map_natCast]; exact hp
  have hIz : ∀ y ∈ I, zz y = 0 := by
    intro y hy
    have := hkill _ (hI1 y hy)
    rw [map_mul, map_pow] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hpK)
  have hcomp : zz.comp φ = z := RingHom.ext hzzφ
  have hzz1 : ∀ y, ‖zz y‖ ≤ 1 := by
    intro y
    obtain ⟨P, hP, hPI⟩ := hint y
    have h0 := hIz _ hPI
    rw [Polynomial.hom_eval₂, hcomp] at h0
    exact LyingOverPointExistence.norm_root_le z hz1 P hP _ h0
  have hgk := hg zz hzzφ hkill
  have hγ1 : zz (1 - γ) ≠ 0 := by
    intro h0
    rw [map_sub, map_one, sub_eq_zero] at h0
    have := norm_span_lt g zz hzz1 hgk γ hγ
    rw [← h0, norm_one] at this
    exact lt_irrefl _ this
  let w : B := (p : B) ^ c * (1 - γ) * φ τ₀
  have hw : w • N.mkQ x = 0 := by
    refine (smul_torsion_mkQ_eq_zero_iff p (φ σ₀) x w).mpr ⟨k, ?_⟩
    have : ((p : B) * φ σ₀) ^ k * w = (p : B) ^ k * ((p : B) ^ c * ((1 - γ) * (φ σ₀ ^ k * φ τ₀))) := by ring
    rw [this, mul_smul, hI1 _ hγu x, smul_zero]
  have := hzzx w hw
  simp only [w, map_mul, map_pow, hzzφ] at this
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hpK) hγ1) hτ this

end TorsionAnnihilatorNormBound
end Classicality
end
end
section

noncomputable section
namespace Classicality
namespace ScaledBinomialSeriesPower
open Polynomial

def scale₃ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a : S) : Polynomial R →+* Polynomial S :=
  eval₂RingHom (C.comp f) (C a * X)

theorem coeff_scl_eq_pow_mul {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a : S) (p : Polynomial R) (d : ℕ) :
    (scale₃ f a p).coeff d = a ^ d * f (p.coeff d) := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => rw [map_add, coeff_add, hp, hr, coeff_add, map_add, mul_add]
  | monomial k c =>
    simp only [scale₃, coe_eval₂RingHom, eval₂_monomial, RingHom.coe_comp, Function.comp]
    rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : d = k
    · subst h; simp [mul_comm]
    · simp [h, Ne.symm h]

def bS (m K : ℕ) : Polynomial ℚ := ∑ k ∈ Finset.range (K + 1), C (Ring.choose (1 / m : ℚ) k) * X ^ k

theorem binomialSeries_pow_nat (r : ℚ) (k : ℕ) :
    (PowerSeries.binomialSeries ℚ r) ^ k = PowerSeries.binomialSeries ℚ ((k : ℚ) * r) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← PowerSeries.binomialSeries_add]; congr 1; push_cast; ring

theorem coeff_bS_pow_eq_coeff_one_add_X (m K : ℕ) (hm : 0 < m) (d : ℕ) (hd : d ≤ K) :
    ((bS m K) ^ m).coeff d = ((1 : Polynomial ℚ) + X).coeff d := by
  set f := PowerSeries.binomialSeries ℚ (1 / m : ℚ)
  have hf : f ^ m = (((1 : Polynomial ℚ) + X : Polynomial ℚ) : PowerSeries ℚ) := by
    rw [binomialSeries_pow_nat, show ((m : ℚ) * (1 / m : ℚ)) = ((1 : ℕ) : ℚ) by
      rw [mul_one_div_cancel (by exact_mod_cast hm.ne')]; simp]
    rw [PowerSeries.binomialSeries_nat]; simp
  have htr : PowerSeries.trunc (K + 1) f = bS m K := by
    ext j
    rw [PowerSeries.coeff_trunc]
    simp only [bS, finsetSum_coeff, coeff_C_mul_X_pow, f, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one]
    by_cases hj : j < K + 1
    · rw [if_pos hj, Finset.sum_eq_single j (fun b _ hb => if_neg (Ne.symm hb)) (fun h => absurd (Finset.mem_range.2 hj) h),
        if_pos rfl]
    · rw [if_neg hj, Finset.sum_eq_zero]
      intro b hb; rw [if_neg]; intro h; subst h; exact hj (Finset.mem_range.1 hb)
  have key : PowerSeries.trunc (K + 1) (((bS m K : Polynomial ℚ) : PowerSeries ℚ) ^ m) =
      PowerSeries.trunc (K + 1) (((1 : Polynomial ℚ) + X : Polynomial ℚ) : PowerSeries ℚ) := by
    rw [← htr, PowerSeries.trunc_trunc_pow, hf]
  have h1 := congrArg (fun p : Polynomial ℚ => p.coeff d) key
  simp only [PowerSeries.coeff_trunc, if_pos (Nat.lt_succ_of_le hd), Polynomial.coeff_coe] at h1
  rw [← Polynomial.coe_pow, Polynomial.coeff_coe] at h1
  exact h1

end ScaledBinomialSeriesPower
end Classicality
end
end

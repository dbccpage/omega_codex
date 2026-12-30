import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.Transport.Newton
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.Transport.Laurent

noncomputable section
namespace ShtukaTheory.Abelian.Transport
open Polynomial
open scoped LaurentSeries

variable {O A A' R : Type} [CommRing O] [CommRing A] [CommRing A'] [CommRing R] [Algebra O A] [Algebra O A']
  {t : A} {t' : A'} {D D' K : ℕ} {δ : O[X]}

theorem Poles.ord_of_isExp [Algebra.FiniteType O A] (P : Poles O t D) (un : Unramified O t (aeval t δ)) (monic : δ.Monic)
    (loc : ∀ a : R, IsUnit a ∨ IsNilpotent a) {ρ : O →+* R} {α : A →+* R⸨X⸩} (h : IsExp t ρ α) {f : A}
    (hf : ∀ i, Ord K (P.b i f)) : Ord K (α f) := by
  intro n hn
  nontriviality R
  obtain ⟨M, hM⟩ := Ideal.exists_maximal R
  let _ := Ideal.Quotient.field M
  obtain ⟨i, hi⟩ := P.exists_eq (h.map (Ideal.Quotient.mk M))
  have h' := (P.isExp i).map ρ
  have : α = (lmap ρ).comp (P.b i) := by
    refine un.ext (fun c => (h.const c).trans (h'.const c).symm) (h.var.trans h'.var.symm) (h'.isUnit monic)
      fun f z => isUnit_add_one fun n => (loc _).resolve_left fun u => ?_
    have e : lmap (Ideal.Quotient.mk M) (α f) = lmap (Ideal.Quotient.mk M) ((lmap ρ).comp (P.b i) f) := congr($hi f).symm
    have := u.map (Ideal.Quotient.mk M)
    rw [← coeff_lmap, map_mul, map_sub, e, sub_self, zero_mul] at this
    exact not_isUnit_zero this
  simp [this, hf i n hn]

theorem transport [Algebra.Smooth O A'] (P : Poles O t D) (P' : Poles O t' D') (E : Derivation O A' A')
    (hE : E t' = aeval t' δ) (un : Unramified O t' (aeval t' δ)) (monic : δ.Monic) (unit : IsUnit (δ.coeff 0)) {ϖ : O}
    (rank : ∀ a : O, IsUnit a ∨ ∃ n, ϖ ∣ a ^ n) (φ : A' →ₐ[O] A ⧸ Ideal.span {algebraMap O A ϖ})
    (ht : φ t' = Ideal.Quotient.mk _ t) {f' : A'} (hK : P.k ≤ K) (hf : ∀ i, Ord K (P'.b i f')) (j : ℕ) :
    ∃ f, (∀ i, Ord (2 * j * δ.natDegree + K) (P.b i f)) ∧
      ∀ (e : A →ₐ[O] PowerSeries O) (e' : A' →ₐ[O] PowerSeries O), e t = .X → e' t' = .X →
        (∀ g' g, φ g' = Ideal.Quotient.mk _ g → ϖ ∣ (e g).constantCoeff - (e' g').constantCoeff) →
        ∀ m, ϖ ^ j ∣ (e f - e' (aeval t' δ ^ (2 * j) * f')).coeff m := by
  obtain ⟨f, H⟩ := exists_transport E hE φ ht j f'
  obtain ⟨R, _, ρ, surj, ker⟩ : ∃ (R : Type) (_ : CommRing R) (ρ : O →+* R), Function.Surjective ρ ∧ ∀ a, ρ a = 0 ↔ ϖ ^ j ∣ a :=
    ⟨_, _, Ideal.Quotient.mk (.span {ϖ ^ j}), Ideal.Quotient.mk_surjective, Ideal.Quotient.eq_zero_iff_dvd _⟩
  have nil : ρ ϖ ^ j = 0 := by rw [← map_pow, ker]
  have loc (a : R) : IsUnit a ∨ IsNilpotent a := by
    obtain ⟨a, rfl⟩ := surj a
    refine (rank a).imp (.map ρ) fun ⟨n, h⟩ => ⟨n * j, ?_⟩
    rw [← map_pow, ker, pow_mul]
    exact pow_dvd_pow_of_dvd h j
  obtain ⟨g, hg⟩ := P.lower (K := 2 * j * δ.natDegree + K) (f := f) (ϖ ^ j) (le_add_left hK) fun i n hn => by
    have h := (P.isExp i).map ρ
    obtain ⟨α, c, v, -, e⟩ := H _ ((lmap ρ).comp (P.b i)) (by rw [h.const, HahnSeries.single_pow]; simp [nil]) (h.isUnit monic)
    have := ((h.ord δ).pow (2 * j)).mul
      (P'.ord_of_isExp un monic loc (α := α) ⟨fun a => (c a).trans (h.const a), v.trans h.var⟩ hf) n hn
    rw [← e] at this
    exact (ker _).1 this
  refine ⟨_, hg, fun e e' et et' same m => ?_⟩
  let π := PowerSeries.map ρ
  have ed : e (aeval t δ) = e' (aeval t' δ) := by rw [← aeval_algHom_apply, ← aeval_algHom_apply, et, et']
  have ud : IsUnit (π (e' (aeval t' δ))) := .map _ <| PowerSeries.isUnit_iff_constantCoeff.2 <| by
    rw [← aeval_algHom_apply, et', show aeval PowerSeries.X δ = (δ : PowerSeries O) from δ.eval₂_C_X_eq_coe]
    simpa using unit
  have eϖ : π (e (algebraMap O A ϖ)) = .C (ρ ϖ) := by rw [e.commutes]; exact PowerSeries.map_C ρ ϖ
  have ej : π (e (algebraMap O A ϖ)) ^ j = 0 := by rw [eϖ, ← map_pow, nil, map_zero]
  obtain ⟨α, c, v, near, eq⟩ := H _ (π.comp e.toRingHom) ej (ed ▸ ud :)
  have : α = π.comp e'.toRingHom := by
    refine un.ext (fun a => by simp [c]) (by simp [v, et, et']) ud fun g' z => PowerSeries.isUnit_iff_constantCoeff.2 ?_
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (φ g')
    obtain ⟨a, ha⟩ := near g' g hg.symm
    obtain ⟨b, hb⟩ := same g' g hg.symm
    change _ - π (e g) = π (e _) * a at ha
    rw [eϖ] at ha
    replace ha := congrArg PowerSeries.constantCoeff ha
    replace hb := congrArg ρ hb
    simp only [map_sub, map_mul, map_add, map_one, PowerSeries.constantCoeff_C] at ha hb ⊢
    have : (α g').constantCoeff - (π.comp e'.toRingHom g').constantCoeff = ρ ϖ * (a.constantCoeff + ρ b) := by
      rw [mul_add, ← ha, ← hb]
      exact (sub_add_sub_cancel _ _ _).symm
    exact IsNilpotent.isUnit_add_one ⟨j, by rw [this, mul_pow, mul_pow, nil]; simp⟩
  rw [this] at eq
  change π (e f) = π (e _) ^ _ * π (e' f') at eq
  rw [← ker, ← PowerSeries.coeff_map]
  change (π _).coeff m = 0
  simp only [map_sub, map_mul, map_pow, ej, eq, ed, zero_mul, map_zero, sub_zero, sub_self]

end ShtukaTheory.Abelian.Transport

import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.Transport.Newton
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.Transport.Laurent
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.Defs

noncomputable section
namespace ShtukaTheory.Abelian.Transport
open Polynomial Tower
open scoped LaurentSeries

theorem exists_factor {A R S : Type} [CommRing A] [CommRing R] [CommRing S] (ι : R →+* S) (inj : Function.Injective ι)
    (e : A →+* S) (h : ∀ a, ∃ r, ι r = e a) : ∃ e' : A →+* R, ∀ a, ι (e' a) = e a := by
  choose f hf using h
  exact ⟨⟨⟨⟨f, inj (by simp [hf])⟩, fun _ _ => inj (by simp [hf])⟩, inj (by simp [hf]), fun _ _ => inj (by simp [hf])⟩, hf⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] {g r d n : ℕ} {T : Tower ℓ g r} {δ : Qbar[X]} {v : AbsoluteValue Qbar ℝ}

theorem exists_lift (u : IsNonarchimedean v) {p : Qbar[X]} (h : ∀ m, v (p.coeff m) ≤ 1) :
    ∃ q : (integers v)[X], q.map (algebraMap _ _) = p :=
  (mem_lifts p).1 ((lifts_iff_coeff_lifts p).2 fun m => ⟨⟨_, (mem_integers u).2 (h m)⟩, rfl⟩)

variable (T d δ v n) in
structure Good (t : T.model v n) : Prop where
  ultra : IsNonarchimedean v
  gen : T.Generic d δ
  red : T.Reduces d v n
  val : t.1 = T.t

theorem exists_good (u : IsNonarchimedean v) (G : T.Generic d δ) (R : T.Reduces d v n) : ∃ t, Good d n T δ v t :=
  ⟨⟨T.t, (mem_model u).2 ⟨G.t_mem, fun m => by rw [G.taylor_t, PowerSeries.coeff_X]; split_ifs <;> simp⟩⟩, u, G, R, rfl⟩

namespace Good
variable {t : T.model v n} (H : Good d n T δ v t)
include H

theorem val_aeval (q : (integers v)[X]) : (aeval t q).1 = aeval T.t (q.map (algebraMap _ Qbar)) := by
  rw [aeval_map_algebraMap, ← H.val]
  exact (aeval_algHom_apply (T.model v n).val t q).symm

theorem level (f : T.model v n) : f.1 ∈ T.level n := ((mem_model H.ultra).1 f.2).1

theorem coeff_mem (f : T.model v n) (m : ℕ) : (T.taylor f).coeff m ∈ integers v :=
  (mem_integers H.ultra).2 (((mem_model H.ultra).1 f.2).2 m)

theorem rel (f : Option (Fin (d * (ℓ ^ n) ^ (2 * g))) → T.model v n) :
    ∃ Q : _ → (integers v)[X], (∃ l m, (Q l).coeff m = 1) ∧ ∑ l, aeval t (Q l) * f l = 0 := by
  obtain ⟨b, -, basis, -⟩ := H.gen.split n
  choose P hP using fun l => (basis _ (H.level (f l))).exists
  obtain ⟨Q, sum, l₀, ne⟩ := (Fintype.not_linearIndependent_iff (R := Qbar[X]) (v := P)).1 fun h => by
    simpa using h.fintype_card_le_finrank
  obtain ⟨⟨l, m⟩, mem, max⟩ := (Finset.univ.sigma fun l => (Q l).support).exists_max_image (fun a => v ((Q a.1).coeff a.2))
    (Finset.sigma_nonempty.2 ⟨l₀, by simpa⟩)
  have pos : (Q l).coeff m ≠ 0 := by simpa using mem
  choose q hq using fun l' => exists_lift H.ultra (p := C ((Q l).coeff m)⁻¹ * Q l') fun m' => by
    by_cases z : (Q l').coeff m' = 0
    · simp [z]
    rw [coeff_C_mul, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (max ⟨l', m'⟩ (by simpa)) (v.nonneg _)
  refine ⟨q, ⟨l, m, Subtype.ext ?_⟩, Subtype.ext ?_⟩
  · have := congr(($(hq l)).coeff m)
    rwa [coeff_map, coeff_C_mul, inv_mul_cancel₀ pos] at this
  · have : ∑ l, aeval T.t (Q l) * f l = 0 := by
      simp only [← hP, Finset.mul_sum, ← mul_assoc, ← map_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := congrFun sum i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      rw [← Finset.sum_mul, ← map_sum, this, map_zero, zero_mul]
    simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, H.val_aeval, hq, map_mul, mul_assoc, ← Finset.mul_sum, this,
      mul_zero, ZeroMemClass.coe_zero]

theorem poles : Nonempty (Poles (integers v) t (d * (ℓ ^ n) ^ (2 * g))) := by
  obtain ⟨b, k, pole, int, lead⟩ := H.red.poles
  have inj : Function.Injective (lmap (integers v).subtype) := fun z w e =>
    HahnSeries.ext (funext fun m => Subtype.ext congr(($e).coeff m))
  choose β hβ using fun i => exists_factor _ inj ((b i).comp (T.model v n).val.toRingHom) fun f =>
    ⟨⟨fun m => ⟨_, (mem_integers H.ultra).2 (int i m f f.2)⟩, (b i f).isPWO_support.mono fun _ h e => h (Subtype.ext e)⟩, rfl⟩
  have e (i f m) : ((β i f).coeff m).1 = (b i f).coeff m := congr(($(hβ i f)).coeff m)
  choose u mem ord lead using lead
  refine ⟨β, fun i => ⟨fun c => inj ?_, inj ?_⟩, k, fun i => ⟨u i, mem i⟩,
    fun i i' m hm => Subtype.ext ((e ..).trans (ord i _ (pole i') m hm)), fun i i' => Subtype.ext ?_, H.rel⟩
  · rw [hβ, lmap_single]; exact (pole i).1 c
  · rw [hβ, lmap_single]; exact (congrArg (b i) H.val).trans (pole i).2
  · rw [e, lead]; split_ifs <;> rfl

theorem poleLE {D K : ℕ} (P : Poles (integers v) t D) {f} (h : ∀ i, Ord K (P.b i f)) : T.PoleLE f K := by
  intro b pole m hm
  obtain ⟨i, e⟩ := P.exists_eq (ρ := (integers v).subtype) (α := b.comp (T.model v n).val.toRingHom)
    ⟨fun c => pole.1 c, (congrArg b H.val).trans pole.2⟩
  exact congr(($e f).coeff m).symm.trans (congrArg Subtype.val (h i m hm))

theorem derivation {q : (integers v)[X]} (hq : q.map (algebraMap _ _) = δ) :
    ∃ E : Derivation (integers v) (T.model v n) (T.model v n), E t = aeval t q := by
  have (f : T.model v n) : ∃ f' : T.model v n, T.taylor f' = δ * PowerSeries.derivative (T.taylor f) := by
    obtain ⟨f', mem, e⟩ := H.gen.derivation _ (H.level f)
    refine ⟨⟨f', (mem_model H.ultra).2 ⟨mem, fun m => (mem_integers H.ultra).1 ?_⟩⟩, e⟩
    rw [e, PowerSeries.coeff_mul]
    refine sum_mem fun i _ => mul_mem ?_ ?_
    · rw [coeff_coe, ← hq, coeff_map]; exact (q.coeff _).2
    · rw [PowerSeries.coeff_derivative]; exact mul_mem (H.coeff_mem f _) (add_mem (natCast_mem _ _) (one_mem _))
  choose E hE using this
  have inj {a b : T.model v n} (h : T.taylor a = T.taylor b) : a = b := Subtype.ext (H.gen.injective h)
  refine ⟨.mk' ⟨⟨E, fun a b => inj (by simp [hE, mul_add])⟩, fun c a => inj ?_⟩ fun a b => inj ?_, inj ?_⟩
  · refine (hE _).trans ?_
    change _ * PowerSeries.derivative (T.taylor (c.1 • a.1)) = T.taylor (c.1 • (E a).1)
    rw [map_smul T.taylor, map_smul T.taylor, hE, Derivation.map_smul, mul_smul_comm]
  · change T.taylor (E _) = T.taylor (a.1 * E b + b.1 * E a)
    simp only [hE, MulMemClass.coe_mul, map_mul, map_add, Derivation.leibniz, smul_eq_mul]
    ring
  · refine (hE _).trans ?_
    rw [H.val_aeval, hq, H.gen.taylor_aeval, H.val, H.gen.taylor_t]
    simp

theorem unramified (E : Derivation (integers v) (T.model v n) (T.model v n)) : Unramified (integers v) t (E t) := by
  have := H.gen.isDomain
  have := H.red.smooth
  have : CharZero T.A := Algebra.charZero_of_charZero Qbar _
  have : CharZero (T.model v n) := (T.model v n).val.toRingHom.charZero
  refine fun f => ⟨E f, smul_D E ?_⟩
  obtain ⟨N, hN⟩ := exists_injective_nat (Option (Fin (d * (ℓ ^ n) ^ (2 * g))))
  obtain ⟨Q, ⟨l, m, one⟩, sum⟩ := H.rel fun l => f ^ N l
  refine ⟨(∑ l, monomial (N l) (Q l)).map (aeval t).toRingHom, fun z => ?_, fun i => ⟨_, (coeff_map _ _).symm⟩, ?_⟩
  · have : aeval t (Q l) = 0 := by
      have := congr(($z).coeff (N l))
      simp only [coeff_map, finsetSum_coeff, coeff_monomial, hN.eq_iff, Finset.sum_ite_eq'] at this
      simpa using this
    have := congr((T.taylor ($this).1).coeff m)
    rw [H.val_aeval, H.gen.taylor_aeval] at this
    simp [one] at this
  · simp only [Polynomial.map_sum, eval_finsetSum, map_monomial, eval_monomial]
    exact sum

theorem expansion (a : HomologyBasisIndex g → ℤ_[ℓ]) : ∃ e : T.model v n →ₐ[integers v] PowerSeries (integers v), e t = .X ∧
    ∀ f m, ((e f).coeff m).1 = (T.taylor (T.deck a f)).coeff m := by
  have inj := PowerSeries.map_injective (integers v).subtype Subtype.val_injective
  obtain ⟨e, he⟩ := exists_factor _ inj ((T.taylor.comp (T.deck a).toAlgHom).toRingHom.comp (T.model v n).val.toRingHom)
    fun f => ⟨.mk fun m => ⟨_, H.coeff_mem ⟨_, H.red.deck_mem a f f.2⟩ m⟩, by ext; simp⟩
  replace he (f : T.model v n) : PowerSeries.map (integers v).subtype (e f) = T.taylor (T.deck a f) := he f
  refine ⟨⟨e, fun c => inj ((he _).trans ?_)⟩, inj ((he _).trans ?_), fun f m => by rw [← he]; rfl⟩
  · change T.taylor (T.deck a (algebraMap Qbar _ c.1)) = PowerSeries.map _ (.C c)
    rw [AlgEquiv.commutes, AlgHom.commutes, PowerSeries.map_C]; rfl
  · rw [H.val, H.gen.deck_t, H.gen.taylor_t, PowerSeries.map_X]

theorem bounded {G : Theta.Germs (Theta.Tors ℓ (HomologyBasisIndex g) n)} (F : T.Frame d G) :
    ∃ M : ℝ, ∀ f : T.model v n, ∃ P : _ → Qbar[X], ∑ i, aeval T.t (P i) * F.f i = f ∧ ∀ i m, v ((P i).coeff m) ≤ M := by
  obtain ⟨s, u, hu⟩ := H.red.finite
  choose P hP using fun l => (F.basis _ (H.level (u l))).exists
  have (p : Qbar[X]) : ∃ M : ℝ, ∀ (q : (integers v)[X]) m, v ((q.map (algebraMap _ _) * p).coeff m) ≤ M := by
    induction p using Polynomial.induction_on' with
    | add p p' a b =>
      obtain ⟨M, a⟩ := a
      obtain ⟨M', b⟩ := b
      exact ⟨M + M', fun q m => by rw [mul_add, coeff_add]; exact (v.add_le _ _).trans (add_le_add (a q m) (b q m))⟩
    | monomial k c =>
      refine ⟨v c, fun q m => ?_⟩
      rw [← C_mul_X_pow_eq_monomial, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C, coeff_map]
      split_ifs
      · rw [map_mul]; exact mul_le_of_le_one_left (v.nonneg _) ((mem_integers H.ultra).1 (q.coeff _).2)
      · simp
  choose M hM using this
  obtain ⟨M₀, le⟩ := Finite.exists_le fun i => ∑ l, M (P l i)
  refine ⟨M₀, fun f => ?_⟩
  obtain ⟨Q, hQ⟩ := hu f f.2
  refine ⟨fun i => ∑ l, (Q l).map (algebraMap _ _) * P l i, ?_, fun i m => ?_⟩
  · rw [← hQ]
    simp only [map_sum, map_mul, aeval_map_algebraMap, Finset.sum_mul, ← hP, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  · rw [finsetSum_coeff]
    exact (v.sum_le _ _).trans ((Finset.sum_le_sum fun l _ => hM _ _ _).trans (le i))

end Good
end ShtukaTheory.Abelian.Transport

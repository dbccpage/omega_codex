import Gln.GaussianModel.Foundations.Statement.Towers
import Gln.GaussianModel.Foundations.Integers.PrimeIntervals
import Gln.GaussianModel.Foundations.Places.Basic

noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Places Set Sheaf Lin.Sub
open Integers (placesOver locDist integral_placesOver)
variable {L : Lin} [World L] [Sheaves L] [Places L] (D : PrimeDivisors L Nat.Primes)

namespace Values

structure IsDepth (U : Set Nat.Primes) (J : L.Place → ℝ) : Prop where
  nonneg (v) : 0 ≤ J v
  integrable : Integrable J
  exists_prime : ∀ᵐ v, J v ≠ 0 → ∃ p ∈ U, D.ord p v ≠ 0

def Reduces (U : Set Nat.Primes) (d c : ℝ) (F : L.Sheaf Unit) : Prop :=
  ∃ J, IsDepth D U J ∧ d ≤ ∫ v, J v ∧ ∀ᵐ v, lenTo F v (J v) ≤ c * J v

end Values
open Values

structure Vanishes (U : Set Nat.Primes) (d : ℝ) (X K : L.Sub Unit) : Prop where
  left : Bdl X
  right : Bdl K
  reduces : Reduces D U d (rk K) (sheaf X ⊔ sheaf K)

variable {D} {U U' : Set Nat.Primes} {J J' : L.Place → ℝ} {a b c c' d d' : ℝ} {F G : L.Sheaf Unit} {X Y K : L.Sub Unit} {v : L.Place}

namespace Values

theorem ae_one_prime (D : PrimeDivisors L Nat.Primes) : ∀ᵐ v, ∀ p q, D.ord p v ≠ 0 → D.ord q v ≠ 0 → p = q := by
  refine ae_all_iff.2 fun p => ae_all_iff.2 fun q => ?_
  by_cases e : p = q
  · simp [e]
  filter_upwards [order_inf (D.div_nonneg p) (D.div_nonneg q), order_smul (D.div_nonneg p) le_rfl] with v h z hp hq
  rw [zero_smul, zero_mul] at z
  rw [D.div_inf e, z] at h
  exact (min_choice (D.ord p v) (D.ord q v)).elim (fun k => (hp (h.trans k).symm).elim) fun k => (hq (h.trans k).symm).elim

theorem lenTo_le_of_le (h : lenTo F v b ≤ c * b) (ha : 0 ≤ a) (l : a ≤ b) : lenTo F v a ≤ c * a := by
  have h1 := lenTo_le F v ha
  have h2 := le_lenTo_sub F v ha l
  rcases le_total (Nat.card Unit - tail F v a) c with k | k <;> nlinarith

theorem lenTo_of_reductionLE (hX : Bdl X) (hK : Bdl K) (ha : 0 < a) (h : ReductionLE v a X K) : lenTo (sheaf X ⊔ sheaf K) v a = rk K * a := by
  have i : IntervalIntegrable (fun t => Nat.card Unit - tail (sheaf X ⊔ sheaf K) v (t * a)) volume 0 1 :=
    intervalIntegrable_const.sub ((antitone_tail _ v).comp_monotone (monotone_mul_right_of_nonneg ha.le)).intervalIntegrable
  rw [ReductionLE, locDist, tailOf_eq _ (Bdl.prod hX hK), sheaf_prod hX hK, ← Lin.Sub.sup_eq_map] at h
  simp only [sub_sub _ (rk X)] at h
  rw [intervalIntegral.integral_sub (i.const_mul 2) intervalIntegrable_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_right (fun t => Nat.card Unit - tail (sheaf X ⊔ sheaf K) v t) ha.ne', zero_mul, one_mul,
    intervalIntegral.integral_of_le ha.le, ← lenTo] at h
  simp only [smul_eq_mul, intervalIntegral.integral_const, sub_zero, one_mul] at h
  rw [mul_comm, ← inv_mul_eq_iff_eq_mul₀ ha.ne']; linarith

namespace IsDepth

theorem zero : IsDepth D U fun _ => 0 := ⟨by simp, by simp, by simp⟩

theorem mono (h : IsDepth D U J) (l : U ⊆ U') : IsDepth D U' J :=
  ⟨h.1, h.2, h.3.mono fun _ k n => (k n).imp fun _ m => ⟨l m.1, m.2⟩⟩

theorem add (h : IsDepth D U J) (h' : IsDepth D U J') : IsDepth D U fun v => J v + J' v := by
  refine ⟨fun v => add_nonneg (h.1 v) (h'.1 v), h.2.add h'.2, ?_⟩
  filter_upwards [h.3, h'.3] with v k k' n
  by_cases e : J v = 0
  exacts [k' (by simpa [e] using n), k e]

theorem mul (h : IsDepth D U J) (p : 0 ≤ c) : IsDepth D U fun v => c * J v :=
  ⟨fun v => mul_nonneg p (h.1 v), h.2.const_mul c, h.3.mono fun _ k n => k (right_ne_zero_of_mul n)⟩

theorem ae_nonneg (h : IsDepth D U J) : 0 ≤ᵐ[volume] J := .of_forall h.1

theorem disjoint (h : IsDepth D U J) (h' : IsDepth D U' J') (d : Disjoint U U') : ∀ᵐ v, J v = 0 ∨ J' v = 0 := by
  filter_upwards [h.3, h'.3, ae_one_prime D] with v k k' e
  by_contra! n
  obtain ⟨⟨p, hp, a⟩, q, hq, b⟩ := And.intro (k n.1) (k' n.2)
  exact d.ne_of_mem hp hq (e p q a b)

theorem lenMod_add (h : IsDepth D U J) (h' : IsDepth D U' J') (d : Disjoint U U') (F : L.Sheaf Unit) :
    lenMod (fun v => J v + J' v) F = lenMod J F + lenMod J' F := by
  rw [lenMod, lenMod, lenMod, ← integral_add (integrable_lenTo F h.2) (integrable_lenTo F h'.2)]
  exact integral_congr_ae ((h.disjoint h' d).mono fun v k => by rcases k with k | k <;> simp [k])

theorem lenMod_le (h : IsDepth D U J) (k : ∀ᵐ v, lenTo F v (J v) ≤ c * J v) : lenMod J F ≤ c * ∫ v, J v :=
  (integral_mono_ae (integrable_lenTo F h.2) (h.2.const_mul c) k).trans (integral_const_mul ..).le

end IsDepth

theorem ae_placesOver {p} {Q : L.Place → Prop} : (∀ᵐ v ∂placesOver D p, Q v) ↔ ∀ᵐ v, 0 < D.ord p v → Q v := by
  rw [placesOver, ae_withDensity_iff (measurable_order _).ennreal_ofReal]; simp

theorem isDepth_ord {p} {Δ : L.Place → ℝ} (h : ∀ v, 0 ≤ Δ v) (i : Integrable Δ (placesOver D p)) :
    IsDepth D {p} (fun v => Δ v * D.ord p v) ∧ ∫ v, Δ v * D.ord p v = ∫ v, Δ v ∂placesOver D p := by
  refine ⟨⟨fun v => mul_nonneg (h v) (order_nonneg ..), ?_, .of_forall fun v n => ⟨p, rfl, right_ne_zero_of_mul n⟩⟩, by
    simp only [integral_placesOver, mul_comm]⟩
  simpa [order_nonneg] using (integrable_withDensity_iff (measurable_order _).ennreal_ofReal (by simp)).1 i

namespace Reduces

theorem zero (h : d ≤ 0) : Reduces D U d c F := ⟨_, .zero, by simpa, by simp⟩

theorem mono (h : Reduces D U d c F) (u : U ⊆ U') (l : d' ≤ d) (k : c ≤ c') (s : G ≤ F) : Reduces D U' d' c' G :=
  h.imp fun _ h => ⟨h.1.mono u, l.trans h.2.1, h.2.2.mono fun v e =>
    ((lenTo_mono s v le_rfl).trans e).trans (mul_le_mul_of_nonneg_right k (h.1.1 v))⟩

theorem exact (h : Reduces D U d c F) (p : 0 ≤ d) : ∃ J, IsDepth D U J ∧ ∫ v, J v = d ∧ ∀ᵐ v, lenTo F v (J v) ≤ c * J v := by
  obtain rfl | p := p.eq_or_lt
  · exact ⟨_, .zero, by simp, by simp⟩
  obtain ⟨J, h, l, e⟩ := h
  have q := p.trans_le l
  have k := h.mul (div_pos p q).le
  exact ⟨_, k, by rw [integral_const_mul]; field_simp, e.mono fun v e =>
    lenTo_le_of_le e (k.1 v) (mul_le_of_le_one_left (h.1 v) ((div_le_one q).2 l))⟩

theorem max_zero (h : Reduces D U d c F) : Reduces D U (max d 0) c F :=
  h.imp fun _ h => ⟨h.1, max_le h.2.1 (integral_nonneg h.1.1), h.2.2⟩

theorem add (h : Reduces D U d c F) (h' : Reduces D U' d' c F) (k : Disjoint U U') : Reduces D (U ∪ U') (d + d') c F := by
  obtain ⟨⟨J, h, l, e⟩, J', h', l', e'⟩ := And.intro h h'
  refine ⟨_, (h.mono subset_union_left).add (h'.mono subset_union_right), by rw [integral_add h.2 h'.2]; linarith, ?_⟩
  filter_upwards [e, e', h.disjoint h' k] with v e e' z
  rcases z with z | z <;> simpa [z]

theorem of_depths (P : Finset Nat.Primes) (Δ : Nat.Primes → L.Place → ℝ) (h : ∀ p ∈ P, ∀ v, 0 ≤ Δ p v)
    (i : ∀ p ∈ P, Integrable (Δ p) (placesOver D p))
    (e : ∀ p ∈ P, ∀ᵐ v ∂placesOver D p, 0 < Δ p v → 0 < D.ord p v → lenTo F v (Δ p v * D.ord p v) ≤ c * (Δ p v * D.ord p v)) :
    Reduces D P (∑ p ∈ P, ∫ v, Δ p v ∂placesOver D p) c F := by
  induction P using Finset.cons_induction with
  | empty => exact .zero le_rfl
  | cons p P n ih =>
    simp only [Finset.forall_mem_cons] at h i e
    rw [Finset.coe_cons, Finset.sum_cons, insert_eq]
    have k := isDepth_ord h.1 i.1
    refine .add ⟨_, k.1, k.2.ge, (ae_placesOver.1 e.1).mono fun v e => ?_⟩ (ih h.2 i.2 e.2) (by simpa)
    obtain z | a := (h.1 v).eq_or_lt
    · simp [← z]
    obtain z | b := (order_nonneg (D.div p) v).eq_or_lt
    · simp [PrimeDivisors.ord, ← z]
    exact e b a b

end Reduces
end Values

namespace Vanishes

theorem zero (hX : Bdl X) (hK : Bdl K) (h : d ≤ 0) : Vanishes D U d X K := ⟨hX, hK, .zero h⟩

theorem bot (hK : Bdl K) (n : U.Nonempty) : Vanishes D U d ⊥ K := by
  obtain ⟨p, hp⟩ := n
  refine ⟨Bdl.bot, hK, (Reduces.of_depths (c := rk K) (F := sheaf K) {p} (fun _ _ => |d|) (by simp) (by simp) fun _ _ =>
    .of_forall fun v a b => (lenTo_sheaf hK v (by positivity)).le).mono (by simpa) (by simp [le_abs_self]) le_rfl (by simp)⟩

theorem mono (h : Vanishes D U d X K) (u : U ⊆ U') (l : d' ≤ d) : Vanishes D U' d' X K := ⟨h.1, h.2, h.3.mono u l le_rfl le_rfl⟩

theorem of_le (h : Vanishes D U d X K) (b : Bdl Y) (l : Y ≤ X) : Vanishes D U d Y K :=
  ⟨b, h.2, h.3.mono le_rfl le_rfl le_rfl (sup_le_sup_right (sheaf_mono h.1 l) _)⟩

theorem add (h : Vanishes D U d X K) (h' : Vanishes D U' d' X K) (k : Disjoint U U') : Vanishes D (U ∪ U') (d + d') X K :=
  ⟨h.1, h.2, h.3.add h'.3 k⟩

theorem inf (h : Vanishes D U d X K) (h' : Vanishes D U' d' Y K) (k : Disjoint U U') : Vanishes D (U ∪ U') (d + d') (X ⊓ Y) K :=
  (h.of_le (Bdl.inf h.1 h'.1) inf_le_left).add (h'.of_le (Bdl.inf h.1 h'.1) inf_le_right) k

theorem of_depths (hX : Bdl X) (hK : Bdl K) (P : Finset Nat.Primes) (Δ : Nat.Primes → L.Place → ℝ) (h : ∀ p ∈ P, ∀ v, 0 ≤ Δ p v)
    (i : ∀ p ∈ P, Integrable (Δ p) (placesOver D p)) (e : ∀ p ∈ P, ∀ᵐ v ∂placesOver D p, 0 < Δ p v → ReductionLE v (Δ p v * D.ord p v) X K) :
    Vanishes D P (∑ p ∈ P, ∫ v, Δ p v ∂placesOver D p) X K :=
  ⟨hX, hK, .of_depths P Δ h i fun p m => (e p m).mono fun _ e a b => (lenTo_of_reductionLE hX hK (mul_pos a b) (e a)).le⟩

theorem of_primes (hX : Bdl X) (hK : Bdl K) (P : Finset Nat.Primes) (Δ : Nat.Primes → ℝ)
    (e : ∀ p ∈ P, 0 < Δ p → ∀ᵐ v ∂placesOver D p, ReductionLE v (Δ p * D.ord p v) X K) : Vanishes D P (∑ p ∈ P, Δ p) X K := by
  refine (of_depths hX hK P (fun p _ => max (Δ p) 0) (by simp) (by simp) fun p m => ?_).mono le_rfl (Finset.sum_le_sum (by simp))
  rcases le_or_gt (Δ p) 0 with l | l
  · simp [l]
  · exact (e p m l).mono fun v e _ => by simpa [l.le]

end Vanishes
end GaussianFoundations.Motives

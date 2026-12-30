import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.CoefficientAnnihilator
import Mathlib
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Matrix.ColumnRowPartitioned
section
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace CosetSumHecke
open LeftCosetSum
variable {S G : Type} [CommRing S] [Group G] (K : Subgroup G)

def cosetSumHom (g : G) : MonoidAlgebra S G →+ S where
  toFun := leftCosetCoeffSum K g
  map_zero' := csum_map_zero K g
  map_add' := csum_map_add K g

theorem csum_finset_sum {ι : Type} (s : Finset ι) (f : ι → MonoidAlgebra S G) (g : G) :
    leftCosetCoeffSum K g (∑ i ∈ s, f i) = ∑ i ∈ s, leftCosetCoeffSum K g (f i) :=
  map_sum (cosetSumHom K g) f s

theorem csum_eq_of_inv_mul_mem {g g' : G} (h : g⁻¹ * g' ∈ K) (x : MonoidAlgebra S G) : leftCosetCoeffSum K g x = leftCosetCoeffSum K g' x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [csum_map_zero]
  | add x y hx hy => rw [csum_map_add, csum_map_add, hx, hy]
  | single m r =>
    rw [csum_single_eq_ite, csum_single_eq_ite]
    have e : g'⁻¹ * m = (g⁻¹ * g')⁻¹ * (g⁻¹ * m) := by group
    have : g⁻¹ * m ∈ K ↔ g'⁻¹ * m ∈ K := by
      rw [e, Subgroup.mul_mem_cancel_left _ (inv_mem h)]
    simp only [this]

theorem csum_single_one_mul (g a : G) (x : MonoidAlgebra S G) :
    leftCosetCoeffSum K g (MonoidAlgebra.single a 1 * x) = leftCosetCoeffSum K (a⁻¹ * g) x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [csum_map_zero]
  | add x y hx hy => rw [mul_add, csum_map_add, csum_map_add, hx, hy]
  | single m r =>
    rw [MonoidAlgebra.single_mul_single, one_mul, csum_single_eq_ite, csum_single_eq_ite, mul_inv_rev, inv_inv, mul_assoc]

theorem cosetSum_mul_single (g d : G) (hd : ∀ k, k ∈ K ↔ d * k * d⁻¹ ∈ K) (x : MonoidAlgebra S G) :
    leftCosetCoeffSum K g (x * MonoidAlgebra.single d 1) = leftCosetCoeffSum K (g * d⁻¹) x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [csum_map_zero]
  | add x y hx hy => rw [add_mul, csum_map_add, csum_map_add, hx, hy]
  | single m r =>
    rw [MonoidAlgebra.single_mul_single, mul_one, csum_single_eq_ite, csum_single_eq_ite]
    have e : d * (g⁻¹ * (m * d)) * d⁻¹ = (g * d⁻¹)⁻¹ * m := by group
    simp only [hd (g⁻¹ * (m * d)), e]

theorem sub_mem_iff (x y : MonoidAlgebra S G) :
    x - y ∈ (Level.triv S K).ideal ↔ ∀ g, leftCosetCoeffSum K g x = leftCosetCoeffSum K g y := by
  rw [mem_iff]; simp only [leftCosetCoeffSum_sub, sub_eq_zero]

theorem hecke_of {t : MonoidAlgebra S G} (ht : ∀ k ∈ K, MonoidAlgebra.single k 1 * t - t ∈ (Level.triv S K).ideal) :
    t ∈ (Level.triv S K).hecke := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    have e : ((Level.triv S K).χ k).val = 1 := rfl
    show (MonoidAlgebra.single k.1 1 - MonoidAlgebra.single 1 ((Level.triv S K).χ k).val) * t ∈ _
    rw [e, ← MonoidAlgebra.one_def, sub_mul, one_mul]
    exact ht k.1 k.2
  | zero => rw [zero_mul]; exact zero_mem _
  | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
  | smul a y _ hy => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hy

theorem mem_orb (δ g : G) : ((g : G ⧸ K) ∈ MulAction.orbit K (δ : G ⧸ K)) ↔ ∃ k ∈ K, (k * δ)⁻¹ * g ∈ K := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a.1, a.2, QuotientGroup.eq.1 ?_⟩
    rw [← ha]; rfl
  · rintro ⟨k, hk, h⟩
    exact ⟨⟨k, hk⟩, (QuotientGroup.eq.2 h).symm ▸ rfl⟩

theorem csum_doubleCoset (δ : G) (hO : (MulAction.orbit K (δ : G ⧸ K)).Finite) (g : G) :
    leftCosetCoeffSum K g (ArithmeticGroupCohomology.dbl S (MonoidHom.id G) K δ) = if (g : G ⧸ K) ∈ MulAction.orbit K (δ : G ⧸ K) then 1 else 0 := by
  unfold ArithmeticGroupCohomology.dbl
  rw [finsum_mem_eq_finite_toFinset_sum _ hO, csum_finset_sum]
  have e : ∀ h ∈ hO.toFinset, leftCosetCoeffSum K g (MonoidAlgebra.single ((MonoidHom.id G) h.out) (1 : S)) =
      if (g : G ⧸ K) = h then 1 else 0 := by
    intro h _
    rw [csum_single_eq_ite, MonoidHom.id_apply]
    congr 1
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq]
  simp only [Set.Finite.mem_toFinset]

theorem orb_left {δ : G} {k : G} (hk : k ∈ K) (g : G) :
    ((k * g : G) : G ⧸ K) ∈ MulAction.orbit K (δ : G ⧸ K) ↔ (g : G ⧸ K) ∈ MulAction.orbit K (δ : G ⧸ K) := by
  rw [mem_orb, mem_orb]
  constructor
  · rintro ⟨a, ha, h⟩
    refine ⟨k⁻¹ * a, mul_mem (inv_mem hk) ha, ?_⟩
    have e : (k⁻¹ * a * δ)⁻¹ * g = (a * δ)⁻¹ * (k * g) := by group
    rw [e]; exact h
  · rintro ⟨a, ha, h⟩
    refine ⟨k * a, mul_mem hk ha, ?_⟩
    have e : (k * a * δ)⁻¹ * (k * g) = (a * δ)⁻¹ * g := by group
    rw [e]; exact h

theorem dbl_hecke (δ : G) (hO : (MulAction.orbit K (δ : G ⧸ K)).Finite) :
    ArithmeticGroupCohomology.dbl S (MonoidHom.id G) K δ ∈ (Level.triv S K).hecke := by
  refine hecke_of K fun k hk => (sub_mem_iff K _ _).2 fun g => ?_
  rw [csum_single_one_mul, csum_doubleCoset K δ hO, csum_doubleCoset K δ hO, orb_left K (inv_mem hk)]

theorem dbl_diam (δ d : G) (hO : (MulAction.orbit K (δ : G ⧸ K)).Finite) (hd : ∀ k, k ∈ K ↔ d * k * d⁻¹ ∈ K)
    (hc : d * δ = δ * d) :
    MonoidAlgebra.single d 1 * ArithmeticGroupCohomology.dbl S (MonoidHom.id G) K δ - ArithmeticGroupCohomology.dbl S (MonoidHom.id G) K δ * MonoidAlgebra.single d 1 ∈
      (Level.triv S K).ideal := by
  refine (sub_mem_iff K _ _).2 fun g => ?_
  rw [csum_single_one_mul, cosetSum_mul_single K g d hd, csum_doubleCoset K δ hO, csum_doubleCoset K δ hO]
  have hd' : ∀ k, k ∈ K ↔ d⁻¹ * k * d ∈ K := fun k => by
    rw [hd (d⁻¹ * k * d)]; group
  have hc' : δ⁻¹ * d = d * δ⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hc, mul_assoc, mul_inv_cancel, mul_one]
  have hc'' : δ⁻¹ * d⁻¹ = d⁻¹ * δ⁻¹ := by rw [← mul_inv_rev, ← mul_inv_rev, hc]
  congr 1
  apply propext
  rw [mem_orb, mem_orb]
  constructor
  · rintro ⟨a, ha, h⟩
    refine ⟨d * a * d⁻¹, (hd a).1 ha, ?_⟩
    have e : (d * a * d⁻¹ * δ)⁻¹ * (g * d⁻¹) = d * ((a * δ)⁻¹ * (d⁻¹ * g)) * d⁻¹ := by
      rw [mul_inv_rev, mul_inv_rev, mul_inv_rev, inv_inv, mul_inv_rev]
      calc δ⁻¹ * (d * (a⁻¹ * d⁻¹)) * (g * d⁻¹) = (δ⁻¹ * d) * (a⁻¹ * d⁻¹ * g * d⁻¹) := by group
        _ = (d * δ⁻¹) * (a⁻¹ * d⁻¹ * g * d⁻¹) := by rw [hc']
        _ = _ := by group
    rw [e]; exact (hd _).1 h
  · rintro ⟨a, ha, h⟩
    refine ⟨d⁻¹ * a * d, (hd' a).1 ha, ?_⟩
    have e : (d⁻¹ * a * d * δ)⁻¹ * (d⁻¹ * g) = d⁻¹ * ((a * δ)⁻¹ * (g * d⁻¹)) * d := by
      rw [mul_inv_rev, mul_inv_rev, mul_inv_rev, inv_inv, mul_inv_rev]
      calc δ⁻¹ * (d⁻¹ * (a⁻¹ * d)) * (d⁻¹ * g) = (δ⁻¹ * d⁻¹) * (a⁻¹ * g * d⁻¹) * d := by group
        _ = (d⁻¹ * δ⁻¹) * (a⁻¹ * g * d⁻¹) * d := by rw [hc'']
        _ = _ := by group
    rw [e]; exact (hd' _).1 h

end CosetSumHecke
end WeightedShifting
end
end
section
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace CosetSumTruncation
open LeftCosetSum CosetSumHecke
variable {S G H : Type} [CommRing S] [Group G] [Group H]

theorem map_ideal (f : H →* G) (K' : Subgroup H) (K : Subgroup G) (hf : ∀ k ∈ K', f k ∈ K)
    {x : MonoidAlgebra S H} (hx : x ∈ (Level.triv S K').ideal) :
    MonoidAlgebra.mapDomain f x ∈ (Level.triv S K).ideal := by
  show MonoidAlgebra.mapDomainRingHom S f x ∈ _
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    have e : ((Level.triv S K').χ k).val = 1 := rfl
    show MonoidAlgebra.mapDomainRingHom S f (MonoidAlgebra.single k.1 1 - MonoidAlgebra.single 1 ((Level.triv S K').χ k).val) ∈ _
    rw [e, map_sub]
    show MonoidAlgebra.mapDomain f (MonoidAlgebra.single k.1 1) - MonoidAlgebra.mapDomain f (MonoidAlgebra.single 1 1) ∈ _
    rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, map_one]
    exact Ideal.subset_span ⟨⟨f k.1, hf _ k.2⟩, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul a y _ hy => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hy

theorem cosetSum_mapDomain_subtype (K : Subgroup G) (P : Subgroup G) (x : MonoidAlgebra S P) (h : P) :
    leftCosetCoeffSum K (h : G) (MonoidAlgebra.mapDomain P.subtype x) = leftCosetCoeffSum (K.comap P.subtype) h x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [LeftCosetSum.csum_map_zero]
  | add x y hx hy => rw [MonoidAlgebra.mapDomain_add, csum_map_add, csum_map_add, hx, hy]
  | single m r =>
    rw [MonoidAlgebra.mapDomain_single, csum_single_eq_ite, csum_single_eq_ite, Subgroup.mem_comap]
    simp only [Subgroup.coe_subtype, map_mul, map_inv]
    congr

theorem of_sub (K : Subgroup G) (P : Subgroup G) {x : MonoidAlgebra S P}
    (hx : MonoidAlgebra.mapDomain P.subtype x ∈ (Level.triv S K).ideal) : x ∈ (Level.triv S (K.comap P.subtype)).ideal :=
  (mem_iff _ x).2 fun h => by rw [← cosetSum_mapDomain_subtype]; exact (mem_iff _ _).1 hx _

def trunc (p : H → Prop) (x : MonoidAlgebra S H) : MonoidAlgebra S H := MonoidAlgebra.ofCoeff (x.coeff.filter p)

theorem trunc_add (p : H → Prop) (x y : MonoidAlgebra S H) : trunc p (x + y) = trunc p x + trunc p y := by
  unfold trunc; rw [MonoidAlgebra.coeff_add, Finsupp.filter_add, MonoidAlgebra.ofCoeff_add]

theorem trunc_single (p : H → Prop) (m : H) (r : S) :
    trunc p (MonoidAlgebra.single m r) = if p m then MonoidAlgebra.single m r else 0 := by
  unfold trunc
  rw [MonoidAlgebra.coeff_single]
  split_ifs with h
  · rw [Finsupp.filter_single_of_pos _ h]; rfl
  · rw [Finsupp.filter_single_of_neg _ h]; rfl

theorem trunc_supp (p : H → Prop) (x : MonoidAlgebra S H) : ∀ h ∈ (trunc p x).coeff.support, p h := by
  intro h hh
  unfold trunc at hh
  rw [MonoidAlgebra.coeff_ofCoeff, Finsupp.support_filter, Finset.mem_filter] at hh
  exact hh.2

theorem csum_trunc_eq_ite (K : Subgroup H) (p : H → Prop) (hp : ∀ g k, k ∈ K → (p (g * k) ↔ p g)) (g : H)
    (x : MonoidAlgebra S H) : leftCosetCoeffSum K g (trunc p x) = if p g then leftCosetCoeffSum K g x else 0 := by
  induction x using MonoidAlgebra.induction_linear with
  | zero =>
    have : trunc p (0 : MonoidAlgebra S H) = 0 := by
      unfold trunc; rw [MonoidAlgebra.coeff_zero, Finsupp.filter_zero]; rfl
    rw [this, LeftCosetSum.csum_map_zero]; simp
  | add x y hx hy => rw [trunc_add, csum_map_add, csum_map_add, hx, hy]; split_ifs <;> simp
  | single m r =>
    rw [trunc_single, csum_single_eq_ite]
    by_cases hm : g⁻¹ * m ∈ K
    · have e : p m ↔ p g := by
        have := hp g _ hm
        rwa [mul_inv_cancel_left] at this
      split_ifs with h1 h2 h2 <;> simp_all [csum_single_eq_ite, LeftCosetSum.csum_map_zero]
    · split_ifs <;> simp_all [csum_single_eq_ite, LeftCosetSum.csum_map_zero]

theorem sub_trunc (K : Subgroup H) (p : H → Prop) (hp : ∀ g k, k ∈ K → (p (g * k) ↔ p g))
    (x : MonoidAlgebra S H) (hx : ∀ g, ¬ p g → leftCosetCoeffSum K g x = 0) : x - trunc p x ∈ (Level.triv S K).ideal :=
  (sub_mem_iff K _ _).2 fun g => by
    rw [csum_trunc_eq_ite K p hp]
    split_ifs with h
    · rfl
    · exact hx g h

end CosetSumTruncation
end WeightedShifting
end
end
section
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace CosetSumMap
open LeftCosetSum CosetSumHecke
variable {S P L : Type} [CommRing S] [Group P] [Group L]

theorem csum_mapDomain (pr : P →* L) (KL : Subgroup L) (l : L) (x : MonoidAlgebra S P) :
    leftCosetCoeffSum KL l (MonoidAlgebra.mapDomain pr x) =
      ∑ t ∈ x.coeff.support.filter (fun t => l⁻¹ * pr t ∈ KL), x.coeff t := by
  rw [csum_eq_sum_ite, Finset.sum_filter]
  show (Finsupp.mapDomain pr x.coeff).sum _ = _
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by split_ifs <;> simp)]
  rfl

theorem key (pr : P →* L) (KP : Subgroup P) (KL : Subgroup L) (hpr : ∀ k ∈ KP, pr k ∈ KL) (U : Subgroup P)
    (x : MonoidAlgebra ℤ P) (hinv : ∀ u ∈ U, MonoidAlgebra.single u 1 * x - x ∈ (Level.triv ℤ KP).ideal)
    (hrel : ∀ g ∈ x.coeff.support, ∀ g' ∈ x.coeff.support, (pr g)⁻¹ * pr g' ∈ KL → ∃ u ∈ U, (u * g)⁻¹ * g' ∈ KP)
    (hx : MonoidAlgebra.mapDomain pr x ∈ (Level.triv ℤ KL).ideal) : x ∈ (Level.triv ℤ KP).ideal := by
  have inv : ∀ u ∈ U, ∀ a, leftCosetCoeffSum KP (u * a) x = leftCosetCoeffSum KP a x := by
    intro u hu a
    have := (sub_mem_iff KP _ _).1 (hinv u⁻¹ (inv_mem hu)) a
    rw [csum_single_one_mul, inv_inv] at this
    exact this
  refine (mem_iff KP x).2 fun g => ?_
  by_cases hg : ∃ h ∈ x.coeff.support, g⁻¹ * h ∈ KP
  swap
  · push Not at hg
    unfold leftCosetCoeffSum
    refine Finset.sum_eq_zero fun t ht => ?_
    rw [Finset.mem_filter] at ht
    exact absurd ht.2 (hg t ht.1)
  obtain ⟨h, hh, ghk⟩ := hg
  rw [csum_eq_of_inv_mul_mem KP ghk]
  set T := x.coeff.support.filter (fun t => (pr h)⁻¹ * pr t ∈ KL) with hT
  have h0 := (mem_iff KL _).1 hx (pr h)
  rw [csum_mapDomain] at h0
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun t => (QuotientGroup.mk t : P ⧸ KP)) (t := T.image fun t => (QuotientGroup.mk t : P ⧸ KP))
    (fun t ht => Finset.mem_image_of_mem _ ht)] at h0
  have fib : ∀ c ∈ T.image (fun t => (QuotientGroup.mk t : P ⧸ KP)),
      ∑ t ∈ T with (QuotientGroup.mk t : P ⧸ KP) = c, x.coeff t = leftCosetCoeffSum KP h x := by
    intro c hc
    obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.1 hc
    rw [hT, Finset.mem_filter] at ht₀
    obtain ⟨u, hu, hut⟩ := hrel h hh t₀ ht₀.1 ht₀.2
    rw [← inv u hu h, csum_eq_of_inv_mul_mem KP hut]
    unfold leftCosetCoeffSum
    rw [hT, Finset.filter_filter]
    refine Finset.sum_congr (Finset.filter_congr fun t ht => ?_) fun _ _ => rfl
    rw [QuotientGroup.eq]
    constructor
    · rintro ⟨-, h2⟩
      rw [← inv_mem_iff, mul_inv_rev, inv_inv]; exact h2
    · intro h2
      refine ⟨?_, by rw [← inv_mem_iff, mul_inv_rev, inv_inv]; exact h2⟩
      have e : (pr h)⁻¹ * pr t = ((pr h)⁻¹ * pr t₀) * pr (t₀⁻¹ * t) := by
        rw [map_mul, map_inv]; group
      rw [e]; exact mul_mem ht₀.2 (hpr _ h2)
  rw [Finset.sum_congr rfl fib, Finset.sum_const] at h0
  have hne : (T.image fun t => (QuotientGroup.mk t : P ⧸ KP)).card ≠ 0 := by
    refine Finset.card_ne_zero.2 ⟨_, Finset.mem_image_of_mem _ (a := h) ?_⟩
    rw [hT, Finset.mem_filter]
    exact ⟨hh, by rw [inv_mul_cancel]; exact one_mem _⟩
  exact (smul_eq_zero.1 h0).resolve_left hne

end CosetSumMap
end WeightedShifting
end
end
section
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace ParabolicHeckeCommutation
open LeftCosetSum CosetSumHecke CosetSumTruncation CosetSumMap
variable {S G L : Type} [CommRing S] [Group G] [Group L]

theorem single_mul_sub_mem_ideal_of_mem_hecke {K : Subgroup G} {t : MonoidAlgebra S G} (ht : t ∈ (Level.triv S K).hecke) {k : G} (hk : k ∈ K) :
    MonoidAlgebra.single k 1 * t - t ∈ (Level.triv S K).ideal := by
  have hg : MonoidAlgebra.single k (1 : S) - 1 ∈ (Level.triv S K).ideal := by
    rw [MonoidAlgebra.one_def]; exact Ideal.subset_span ⟨⟨k, hk⟩, rfl⟩
  have := ht _ hg
  rwa [sub_mul, one_mul] at this

theorem map_int_ideal {K : Subgroup G} {x : MonoidAlgebra ℤ G} (hx : x ∈ (Level.triv ℤ K).ideal) :
    MonoidAlgebra.mapRingHom G (Int.castRingHom S) x ∈ (Level.triv S K).ideal := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    show MonoidAlgebra.mapRingHom G (Int.castRingHom S)
      (MonoidAlgebra.single k.1 1 - MonoidAlgebra.single 1 ((Level.triv ℤ K).χ k).val) ∈ _
    have e : ((Level.triv ℤ K).χ k).val = 1 := rfl
    rw [e, map_sub, MonoidAlgebra.mapRingHom_single, MonoidAlgebra.mapRingHom_single, map_one]
    exact Ideal.subset_span ⟨k, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul a y _ hy => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hy

theorem map_int_dbl (K : Subgroup G) (δ : G) (hO : (MulAction.orbit K (δ : G ⧸ K)).Finite) :
    MonoidAlgebra.mapRingHom G (Int.castRingHom S) (ArithmeticGroupCohomology.dbl ℤ (MonoidHom.id G) K δ) = ArithmeticGroupCohomology.dbl S (MonoidHom.id G) K δ := by
  unfold ArithmeticGroupCohomology.dbl
  rw [finsum_mem_eq_finite_toFinset_sum _ hO, finsum_mem_eq_finite_toFinset_sum _ hO, map_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [MonoidAlgebra.mapRingHom_single, map_one]

theorem comm_par (K : Subgroup G) (P : Subgroup G) (pr : P →* L) (KL : Subgroup L)
    (hpr : ∀ k ∈ K.comap P.subtype, pr k ∈ KL) (U : Subgroup P) (hU : U ≤ K.comap P.subtype) (D : P → Prop)
    (hDm : ∀ g g', D g → D g' → D (g * g')) (hDr : ∀ g k, k ∈ K.comap P.subtype → (D (g * k) ↔ D g))
    (hDrel : ∀ g g', D g → D g' → (pr g)⁻¹ * pr g' ∈ KL → ∃ u ∈ U, (u * g)⁻¹ * g' ∈ K.comap P.subtype)
    (t₁ t₂ : MonoidAlgebra ℤ G) (h₁ : t₁ ∈ (Level.triv ℤ K).hecke) (h₂ : t₂ ∈ (Level.triv ℤ K).hecke)
    (a₁ a₂ : MonoidAlgebra ℤ L) (ha₁ : a₁ ∈ (Level.triv ℤ KL).hecke) (ha₂ : a₂ ∈ (Level.triv ℤ KL).hecke)
    (ha : a₁ * a₂ - a₂ * a₁ ∈ (Level.triv ℤ KL).ideal) (c₁ c₂ : ℤ)
    (hD₁ : ∀ g : P, ¬ D g → leftCosetCoeffSum K (g : G) t₁ = 0) (hD₂ : ∀ g : P, ¬ D g → leftCosetCoeffSum K (g : G) t₂ = 0)
    (o₁ o₂ : MonoidAlgebra ℤ P)
    (ho₁ : t₁ - MonoidAlgebra.mapDomain P.subtype o₁ ∈ (Level.triv ℤ K).ideal)
    (ho₂ : t₂ - MonoidAlgebra.mapDomain P.subtype o₂ ∈ (Level.triv ℤ K).ideal)
    (hp₁ : MonoidAlgebra.mapDomain pr o₁ - c₁ • a₁ ∈ (Level.triv ℤ KL).ideal)
    (hp₂ : MonoidAlgebra.mapDomain pr o₂ - c₂ • a₂ ∈ (Level.triv ℤ KL).ideal) :
    t₁ * t₂ - t₂ * t₁ ∈ (Level.triv ℤ K).ideal := by
  set KP := K.comap P.subtype
  have mds : ∀ {M N : Type} [Group M] [Group N] (f : M →* N) (x y : MonoidAlgebra ℤ M),
      MonoidAlgebra.mapDomain f (x - y) = MonoidAlgebra.mapDomain f x - MonoidAlgebra.mapDomain f y :=
    fun f x y => map_sub (MonoidAlgebra.mapDomainRingHom ℤ f) x y
  have mdm : ∀ {M N : Type} [Group M] [Group N] (f : M →* N) (x y : MonoidAlgebra ℤ M),
      MonoidAlgebra.mapDomain f (x * y) = MonoidAlgebra.mapDomain f x * MonoidAlgebra.mapDomain f y :=
    fun f x y => map_mul (MonoidAlgebra.mapDomainRingHom ℤ f) x y
  have step : ∀ (t : MonoidAlgebra ℤ G), t ∈ (Level.triv ℤ K).hecke → ∀ (c : ℤ) (a : MonoidAlgebra ℤ L)
      (o : MonoidAlgebra ℤ P), (∀ g : P, ¬ D g → leftCosetCoeffSum K (g : G) t = 0) →
      t - MonoidAlgebra.mapDomain P.subtype o ∈ (Level.triv ℤ K).ideal →
      MonoidAlgebra.mapDomain pr o - c • a ∈ (Level.triv ℤ KL).ideal →
      t - MonoidAlgebra.mapDomain P.subtype (trunc D o) ∈ (Level.triv ℤ K).ideal ∧
      MonoidAlgebra.mapDomain pr (trunc D o) - c • a ∈ (Level.triv ℤ KL).ideal ∧
      trunc D o ∈ (Level.triv ℤ KP).hecke := by
    intro t ht c a o hD ho hp
    have e1 : o - trunc D o ∈ (Level.triv ℤ KP).ideal := sub_trunc KP D hDr o fun g hg => by
      rw [← cosetSum_mapDomain_subtype K P o g, ← (sub_mem_iff K _ _).1 ho g]; exact hD g hg
    have j1 := map_ideal P.subtype KP K (fun k hk => hk) e1
    have p1 := map_ideal pr KP KL hpr e1
    rw [mds] at j1 p1
    have A : t - MonoidAlgebra.mapDomain P.subtype (trunc D o) ∈ (Level.triv ℤ K).ideal := by
      have := add_mem ho j1
      rwa [sub_add_sub_cancel] at this
    refine ⟨A, ?_, ?_⟩
    · have := sub_mem hp p1
      rwa [sub_sub_sub_cancel_left] at this
    · refine hecke_of KP fun k hk => of_sub K P ?_
      rw [mds, mdm, MonoidAlgebra.mapDomain_single]
      have e : MonoidAlgebra.single (P.subtype k) 1 * MonoidAlgebra.mapDomain P.subtype (trunc D o) -
          MonoidAlgebra.mapDomain P.subtype (trunc D o) = (MonoidAlgebra.single (P.subtype k) 1 * t - t) -
          MonoidAlgebra.single (P.subtype k) 1 * (t - MonoidAlgebra.mapDomain P.subtype (trunc D o)) +
          (t - MonoidAlgebra.mapDomain P.subtype (trunc D o)) := by
        rw [mul_sub]; abel
      rw [e]
      exact add_mem (sub_mem (single_mul_sub_mem_ideal_of_mem_hecke ht hk) (Ideal.mul_mem_left _ _ A)) A
  obtain ⟨A₁, B₁, C₁⟩ := step t₁ h₁ c₁ a₁ o₁ hD₁ ho₁ hp₁
  obtain ⟨A₂, B₂, C₂⟩ := step t₂ h₂ c₂ a₂ o₂ hD₂ ho₂ hp₂
  set q₁ := trunc D o₁
  set q₂ := trunc D o₂
  have suppD : ∀ g ∈ (q₁ * q₂ - q₂ * q₁).coeff.support, D g := by
    intro g hg
    rw [MonoidAlgebra.coeff_sub] at hg
    rcases Finset.mem_union.1 (Finsupp.support_sub hg) with h | h <;>
    · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.1 (MonoidAlgebra.support_coeff_mul_subset _ _ h)
      exact hDm _ _ (trunc_supp D _ a ha) (trunc_supp D _ b hb)
  have hxh : q₁ * q₂ - q₂ * q₁ ∈ (Level.triv ℤ KP).hecke := sub_mem (mul_mem C₁ C₂) (mul_mem C₂ C₁)
  have hb₁ : c₁ • a₁ ∈ (Level.triv ℤ KL).hecke := Subalgebra.smul_mem _ ha₁ c₁
  have hb₂ : c₂ • a₂ ∈ (Level.triv ℤ KL).hecke := Subalgebra.smul_mem _ ha₂ c₂
  have prod : ∀ (p₁ p₂ b₁ b₂ : MonoidAlgebra ℤ L), p₁ - b₁ ∈ (Level.triv ℤ KL).ideal → p₂ - b₂ ∈ (Level.triv ℤ KL).ideal →
      b₂ ∈ (Level.triv ℤ KL).hecke → p₁ * p₂ - b₁ * b₂ ∈ (Level.triv ℤ KL).ideal := by
    intro p₁ p₂ b₁ b₂ h1 h2 hb
    have e : p₁ * p₂ - b₁ * b₂ = p₁ * (p₂ - b₂) + (p₁ - b₁) * b₂ := by rw [mul_sub, sub_mul]; abel
    rw [e]; exact add_mem (Ideal.mul_mem_left _ _ h2) (hb _ h1)
  have hpx : MonoidAlgebra.mapDomain pr (q₁ * q₂ - q₂ * q₁) ∈ (Level.triv ℤ KL).ideal := by
    rw [mds, mdm, mdm]
    have X := prod _ _ _ _ B₁ B₂ hb₂
    have Y := prod _ _ _ _ B₂ B₁ hb₁
    have Z : c₁ • a₁ * (c₂ • a₂) - c₂ • a₂ * (c₁ • a₁) = (c₁ * c₂) • (a₁ * a₂ - a₂ * a₁) := by
      rw [smul_sub, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm c₂ c₁]
    have W : (c₁ * c₂) • (a₁ * a₂ - a₂ * a₁) ∈ (Level.triv ℤ KL).ideal := zsmul_mem ha _
    rw [← Z] at W
    have := add_mem (sub_mem X Y) W
    convert this using 1
    abel
  have hx := key pr KP KL hpr U (q₁ * q₂ - q₂ * q₁) (fun u hu => single_mul_sub_mem_ideal_of_mem_hecke hxh (hU hu))
    (fun g hg g' hg' h => hDrel g g' (suppD g hg) (suppD g' hg') h) hpx
  have jx := map_ideal P.subtype KP K (fun k hk => hk) hx
  rw [mds, mdm, mdm] at jx
  have prodG : ∀ (t t' : MonoidAlgebra ℤ G) (o o' : MonoidAlgebra ℤ P), t - MonoidAlgebra.mapDomain P.subtype o ∈ (Level.triv ℤ K).ideal →
      t' - MonoidAlgebra.mapDomain P.subtype o' ∈ (Level.triv ℤ K).ideal → t' ∈ (Level.triv ℤ K).hecke →
      t * t' - MonoidAlgebra.mapDomain P.subtype o * MonoidAlgebra.mapDomain P.subtype o' ∈ (Level.triv ℤ K).ideal := by
    intro t t' o o' h1 h2 ht'
    have e : t * t' - MonoidAlgebra.mapDomain P.subtype o * MonoidAlgebra.mapDomain P.subtype o' =
      (t - MonoidAlgebra.mapDomain P.subtype o) * t' + MonoidAlgebra.mapDomain P.subtype o * (t' - MonoidAlgebra.mapDomain P.subtype o') := by
      rw [mul_sub, sub_mul]; abel
    rw [e]; exact add_mem (ht' _ h1) (Ideal.mul_mem_left _ _ h2)
  have := add_mem (sub_mem (prodG _ _ _ _ A₁ A₂ h₂) (prodG _ _ _ _ A₂ A₁ h₁)) jx
  convert this using 1
  abel

end ParabolicHeckeCommutation
end WeightedShifting
end
end
section
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace ProductHeckeMembership
open LeftCosetSum CosetSumHecke CosetSumTruncation ParabolicHeckeCommutation
variable {S G₁ G₂ : Type} [CommRing S] [Group G₁] [Group G₂]

theorem monoidAlgebra_mapDomain_mul₂ {M N : Type} [Group M] [Group N] (f : M →* N) (x y : MonoidAlgebra S M) :
    MonoidAlgebra.mapDomain f (x * y) = MonoidAlgebra.mapDomain f x * MonoidAlgebra.mapDomain f y :=
  map_mul (MonoidAlgebra.mapDomainRingHom S f) x y
theorem monoidAlgebra_mapDomain_sub₂ {M N : Type} [Group M] [Group N] (f : M →* N) (x y : MonoidAlgebra S M) :
    MonoidAlgebra.mapDomain f (x - y) = MonoidAlgebra.mapDomain f x - MonoidAlgebra.mapDomain f y :=
  map_sub (MonoidAlgebra.mapDomainRingHom S f) x y

theorem inl_inr_comm (a : MonoidAlgebra S G₁) (b : MonoidAlgebra S G₂) :
    MonoidAlgebra.mapDomain (MonoidHom.inl G₁ G₂) a * MonoidAlgebra.mapDomain (MonoidHom.inr G₁ G₂) b =
      MonoidAlgebra.mapDomain (MonoidHom.inr G₁ G₂) b * MonoidAlgebra.mapDomain (MonoidHom.inl G₁ G₂) a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [MonoidAlgebra.mapDomain_add, add_mul, mul_add, hx, hy]
  | single g r =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [MonoidAlgebra.mapDomain_add, add_mul, mul_add, hx, hy]
    | single h s =>
      rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, mul_comm r s]
      congr 1
      ext <;> simp

theorem inl_hecke (K₁ : Subgroup G₁) (K₂ : Subgroup G₂) {t : MonoidAlgebra S G₁} (ht : t ∈ (Level.triv S K₁).hecke) :
    MonoidAlgebra.mapDomain (MonoidHom.inl G₁ G₂) t ∈ (Level.triv S (K₁.prod K₂)).hecke := by
  refine hecke_of _ fun k hk => ?_
  rw [Subgroup.mem_prod] at hk
  set T := MonoidAlgebra.mapDomain (MonoidHom.inl G₁ G₂) t
  have e1 : MonoidAlgebra.single k (1 : S) = MonoidAlgebra.mapDomain (MonoidHom.inl G₁ G₂) (MonoidAlgebra.single k.1 1) *
      MonoidAlgebra.mapDomain (MonoidHom.inr G₁ G₂) (MonoidAlgebra.single k.2 1) := by
    rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single, one_mul]
    congr 1; ext <;> simp
  have e2 : MonoidAlgebra.single k (1 : S) * T - T =
      MonoidAlgebra.mapDomain (MonoidHom.inl G₁ G₂) (MonoidAlgebra.single k.1 1) *
        (T * (MonoidAlgebra.mapDomain (MonoidHom.inr G₁ G₂) (MonoidAlgebra.single k.2 1) - 1)) +
      MonoidAlgebra.mapDomain (MonoidHom.inl G₁ G₂) (MonoidAlgebra.single k.1 1 * t - t) := by
    rw [e1, monoidAlgebra_mapDomain_sub₂, monoidAlgebra_mapDomain_mul₂, mul_assoc, ← inl_inr_comm, mul_sub, mul_sub, mul_one, ← mul_assoc]
    abel
  rw [e2]
  refine add_mem (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ ?_)) (map_ideal _ K₁ _ (fun x hx => ?_) (single_mul_sub_mem_ideal_of_mem_hecke ht hk.1))
  · rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.one_def]
    exact Ideal.subset_span ⟨⟨MonoidHom.inr G₁ G₂ k.2, Subgroup.mem_prod.2 ⟨one_mem K₁, hk.2⟩⟩, rfl⟩
  · exact Subgroup.mem_prod.2 ⟨hx, one_mem _⟩

theorem inr_hecke (K₁ : Subgroup G₁) (K₂ : Subgroup G₂) {t : MonoidAlgebra S G₂} (ht : t ∈ (Level.triv S K₂).hecke) :
    MonoidAlgebra.mapDomain (MonoidHom.inr G₁ G₂) t ∈ (Level.triv S (K₁.prod K₂)).hecke := by
  refine hecke_of _ fun k hk => ?_
  rw [Subgroup.mem_prod] at hk
  set T := MonoidAlgebra.mapDomain (MonoidHom.inr G₁ G₂) t
  have e1 : MonoidAlgebra.single k (1 : S) = MonoidAlgebra.mapDomain (MonoidHom.inr G₁ G₂) (MonoidAlgebra.single k.2 1) *
      MonoidAlgebra.mapDomain (MonoidHom.inl G₁ G₂) (MonoidAlgebra.single k.1 1) := by
    rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single, one_mul]
    congr 1; ext <;> simp
  have e2 : MonoidAlgebra.single k (1 : S) * T - T =
      MonoidAlgebra.mapDomain (MonoidHom.inr G₁ G₂) (MonoidAlgebra.single k.2 1) *
        (T * (MonoidAlgebra.mapDomain (MonoidHom.inl G₁ G₂) (MonoidAlgebra.single k.1 1) - 1)) +
      MonoidAlgebra.mapDomain (MonoidHom.inr G₁ G₂) (MonoidAlgebra.single k.2 1 * t - t) := by
    rw [e1, monoidAlgebra_mapDomain_sub₂, monoidAlgebra_mapDomain_mul₂, mul_assoc, inl_inr_comm, mul_sub, mul_sub, mul_one, ← mul_assoc]
    abel
  rw [e2]
  refine add_mem (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ ?_)) (map_ideal _ K₂ _ (fun x hx => ?_) (single_mul_sub_mem_ideal_of_mem_hecke ht hk.2))
  · rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.one_def]
    exact Ideal.subset_span ⟨⟨MonoidHom.inl G₁ G₂ k.1, Subgroup.mem_prod.2 ⟨hk.1, one_mem K₂⟩⟩, rfl⟩
  · exact Subgroup.mem_prod.2 ⟨one_mem _, hx⟩

end ProductHeckeMembership
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace IdealSupPowers


theorem sup_pow_le {R : Type} [CommRing R] (I J : Ideal R) (k : ℕ) :
    ∀ n m, n + m = k → (I ⊔ J) ^ (k + 1) ≤ I ^ (n + 1) ⊔ J ^ (m + 1) := by
  induction k with
  | zero =>
    intro n m h
    obtain ⟨rfl, rfl⟩ : n = 0 ∧ m = 0 := by omega
    simp
  | succ k ih =>
    intro n m h
    rw [pow_succ', Ideal.sup_mul]
    apply sup_le
    · rcases n with _ | n
      · exact le_sup_of_le_left (by rw [zero_add, pow_one]; exact Ideal.mul_le_left)
      · calc I * (I ⊔ J) ^ (k + 1) ≤ I * (I ^ (n + 1) ⊔ J ^ (m + 1)) :=
              Ideal.mul_mono_right (ih n m (by omega))
          _ ≤ I ^ (n + 1 + 1) ⊔ J ^ (m + 1) := by
              rw [Ideal.mul_sup, ← pow_succ']
              exact sup_le_sup_left Ideal.mul_le_right _
    · rcases m with _ | m
      · exact le_sup_of_le_right (by rw [zero_add, pow_one]; exact Ideal.mul_le_left)
      · calc J * (I ⊔ J) ^ (k + 1) ≤ J * (I ^ (n + 1) ⊔ J ^ (m + 1)) :=
              Ideal.mul_mono_right (ih n m (by omega))
          _ ≤ I ^ (n + 1) ⊔ J ^ (m + 1 + 1) := by
              rw [Ideal.mul_sup, ← pow_succ']
              exact sup_le_sup_right Ideal.mul_le_right _

theorem finset_pow {R P : Type} [CommRing R] (A : P → Ideal R) (e : P → ℕ) (F : Finset P) :
    (⨆ i ∈ F, A i) ^ (1 + ∑ i ∈ F, (e i - 1)) ≤ ⨆ i ∈ F, A i ^ e i := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert j F hj ih =>
    rw [Finset.iSup_insert, Finset.iSup_insert, Finset.sum_insert hj]
    rcases hej : e j with _ | n
    · simp
    · calc (A j ⊔ ⨆ i ∈ F, A i) ^ (1 + (n + 1 - 1 + ∑ i ∈ F, (e i - 1)))
          = (A j ⊔ ⨆ i ∈ F, A i) ^ ((n + ∑ i ∈ F, (e i - 1)) + 1) := by congr 1; omega
        _ ≤ A j ^ (n + 1) ⊔ (⨆ i ∈ F, A i) ^ (∑ i ∈ F, (e i - 1) + 1) := sup_pow_le _ _ _ _ _ rfl
        _ ≤ A j ^ (n + 1) ⊔ ⨆ i ∈ F, A i ^ e i := sup_le_sup_left (by rw [add_comm]; exact ih) _


theorem key {R P : Type} [CommRing R] (h : R) (Z : Ideal R) (N : ℕ) (A₁ A₂ : P → Ideal R) (W : Finset P) (Q : Ideal R)
    (h1 : ∀ j ∈ W, Ideal.span {h ^ N} * A₁ j ^ N ≤ Z) (h2 : ∀ j ∈ W, Ideal.span {h ^ N} * A₂ j ^ N ≤ Z) (hQ : Q ≤ Z) :
    ∀ y ∈ (⨆ j ∈ W, A₁ j) ⊔ (⨆ j ∈ W, A₂ j) ⊔ Q, (h * y) ^ (2 * (W.card * (N - 1)) + 1 + N) ∈ Z := by
  intro y hy
  set T : Ideal R := Z.colon (Ideal.span {h ^ N}) with hT
  have hmem : ∀ r : R, (∀ s ∈ Ideal.span {h ^ N}, s * r ∈ Z) → r ∈ T := by
    intro r hr
    rw [hT, Submodule.mem_colon]
    intro s hs
    rw [smul_eq_mul, mul_comm]
    exact hr s hs
  have hA : ∀ A : P → Ideal R, (∀ j ∈ W, Ideal.span {h ^ N} * A j ^ N ≤ Z) →
      (⨆ j ∈ W, A j) ^ (W.card * (N - 1) + 1) ≤ T := by
    intro A hA'
    have := finset_pow A (fun _ => N) W
    simp only [Finset.sum_const, smul_eq_mul] at this
    rw [add_comm]
    refine le_trans this (iSup₂_le fun j hj => ?_)
    intro r hr
    exact hmem r fun s hs => hA' j hj (Ideal.mul_mem_mul hs hr)
  have hQT : Q ≤ T := fun r hr => hmem r fun s _ => Z.mul_mem_left s (hQ hr)
  have hpow : ((⨆ j ∈ W, A₁ j) ⊔ (⨆ j ∈ W, A₂ j) ⊔ Q) ^ (2 * (W.card * (N - 1)) + 1) ≤ T := by
    have e1 := sup_pow_le ((⨆ j ∈ W, A₁ j) ⊔ (⨆ j ∈ W, A₂ j)) Q (2 * (W.card * (N - 1)))
      (2 * (W.card * (N - 1))) 0 rfl
    have e2 := sup_pow_le (⨆ j ∈ W, A₁ j) (⨆ j ∈ W, A₂ j) (2 * (W.card * (N - 1)))
      (W.card * (N - 1)) (W.card * (N - 1)) (two_mul _).symm
    rw [zero_add, pow_one] at e1
    exact le_trans e1 (sup_le (le_trans e2 (sup_le (hA A₁ h1) (hA A₂ h2))) hQT)
  have hyT : y ^ (2 * (W.card * (N - 1)) + 1) ∈ T := hpow (Ideal.pow_mem_pow hy _)
  rw [hT, Submodule.mem_colon] at hyT
  have h3 := hyT (h ^ N) (Ideal.mem_span_singleton_self _)
  rw [smul_eq_mul] at h3
  have : (h * y) ^ (2 * (W.card * (N - 1)) + 1 + N) =
      (h ^ (2 * (W.card * (N - 1)) + 1) * y ^ N) * (y ^ (2 * (W.card * (N - 1)) + 1) * h ^ N) := by ring
  rw [this]
  exact Z.mul_mem_left _ h3

end IdealSupPowers
end WeightedShifting
end
end
section
open Polynomial
namespace WeightedShifting
namespace BorderedDeterminant
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
def borderedMatrix₃ (A : Matrix ι ι R) (r c : ι → R) (d : R) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R :=
  Matrix.fromBlocks A (Matrix.of fun i (_ : Unit) => c i) (Matrix.of fun (_ : Unit) j => r j) (Matrix.of fun _ _ => d)

theorem det_bord_of_isLeftRegular (A : Matrix ι ι R) (r c : ι → R) (d : R) (hA : IsLeftRegular A.det) :
    (borderedMatrix₃ A r c d).det = A.det * d - ∑ k, ∑ l, r l * A.adjugate l k * c k := by
  set Q : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R :=
    Matrix.fromBlocks 1 (-(A.adjugate * Matrix.of fun i (_ : Unit) => c i)) 0 (Matrix.of fun _ _ => A.det) with hQdef
  have hQ : Q.det = A.det := by
    rw [hQdef, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_unique, one_mul, Matrix.of_apply]
  have hBQ : borderedMatrix₃ A r c d * Q = Matrix.fromBlocks A 0 (Matrix.of fun (_ : Unit) j => r j)
      (Matrix.of fun _ _ => A.det * d - ∑ k, ∑ l, r l * A.adjugate l k * c k) := by
    rw [borderedMatrix₃, hQdef, Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · rw [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_adjugate]
      ext i j
      simp [Matrix.mul_apply, mul_comm]
    · simp
    · ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.neg_apply, Matrix.of_apply, Finset.univ_unique,
        Finset.sum_singleton]
      rw [Finset.sum_comm, sub_eq_add_neg, add_comm, mul_comm d, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [mul_neg, Finset.mul_sum]
      simp only [mul_assoc]
  apply hA
  have h2 := congrArg Matrix.det hBQ
  rw [Matrix.det_mul, hQ, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_unique (Matrix.of fun (_ : Unit) (_ : Unit) => A.det * d - ∑ k, ∑ l, r l * A.adjugate l k * c k),
    Matrix.of_apply] at h2
  simpa only [mul_comm] using h2

theorem det_borderedMatrix₂ (A : Matrix ι ι R) (r c : ι → R) (d : R) :
    (borderedMatrix₃ A r c d).det = A.det * d - ∑ k, ∑ l, r l * A.adjugate l k * c k := by
  set g : Matrix ι ι R[X] := A.map Polynomial.C + (Polynomial.X : R[X]) • (1 : Matrix ι ι R[X]) with hg
  have hreg : IsLeftRegular g.det := by
    refine (Polynomial.Monic.isRegular ?_).left
    simp only [hg, Polynomial.Monic.def, ← Polynomial.leadingCoeff_det_X_one_add_C A, add_comm]
  have key := det_bord_of_isLeftRegular g (fun l => Polynomial.C (r l)) (fun k => Polynomial.C (c k)) (Polynomial.C d) hreg
  set f : R[X] →+* R := Polynomial.evalRingHom 0 with hf
  have hfg : f.mapMatrix g = A := by
    ext i j
    simp [hg, hf]
  have hfb : f.mapMatrix (borderedMatrix₃ g (fun l => Polynomial.C (r l)) (fun k => Polynomial.C (c k)) (Polynomial.C d)) =
      borderedMatrix₃ A r c d := by
    rw [← hfg]
    ext (i | i) (j | j) <;> simp [borderedMatrix₃, hf]
  have h2 := congrArg f key
  rw [RingHom.map_det, hfb] at h2
  rw [h2]
  simp only [map_sub, map_mul, map_sum, RingHom.map_det, hfg]
  congr 1
  · simp [hf]
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have h3 : f (g.adjugate l k) = A.adjugate l k := by
      rw [← hfg, ← RingHom.map_adjugate]
      rfl
    rw [h3]
    simp [hf]

end BorderedDeterminant
end WeightedShifting
end
section
open Polynomial Matrix
namespace WeightedShifting
namespace CharpolyDerivative
variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

theorem derivative_det (A : Matrix n n R[X]) :
    derivative A.det = ∑ i, (A.updateCol i (fun r => derivative (A r i))).det := by
  simp only [det_apply, map_sum, Units.smul_def, map_zsmul, derivative_prod_finset]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm]
  simp only [updateCol_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [updateCol_ne (Finset.ne_of_mem_erase hj)]

theorem derivative_charpoly (M : Matrix n n R) :
    derivative M.charpoly = (adjugate (charmatrix M)).trace := by
  rw [Matrix.charpoly, derivative_det, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (fun r => derivative (charmatrix M r i)) = Pi.single i 1 := by
    funext r
    by_cases hr : r = i
    · subst hr; simp
    · simp [hr]
  rw [h, ← cramer_apply, cramer_eq_adjugate_mulVec]
  simp [diag]

end CharpolyDerivative
end WeightedShifting
end
section
open Polynomial Matrix
namespace WeightedShifting
namespace NewtonIdentitiesCharpoly
variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def coeffAdj (M : Matrix n n R) (k : ℕ) : Matrix n n R :=
  Matrix.of fun a b => (adjugate (charmatrix M) a b).coeff k

noncomputable def coeffXAdj (M : Matrix n n R) (k : ℕ) : Matrix n n R :=
  Matrix.of fun a b => (X * adjugate (charmatrix M) a b).coeff k

theorem coeffXAdj_eq (M : Matrix n n R) (l : ℕ) :
    coeffXAdj M l = M.charpoly.coeff l • (1 : Matrix n n R) + M * coeffAdj M l := by
  ext a b
  have h := congrArg (fun P : Matrix n n R[X] => (P a b).coeff l) (mul_adjugate (charmatrix M))
  simp only [mul_apply, charmatrix_apply, sub_mul, Finset.sum_sub_distrib, diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, coeff_sub, finsetSum_coeff, coeff_C_mul, Matrix.smul_apply,
    Matrix.one_apply] at h
  simp only [coeffXAdj, coeffAdj, of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, mul_apply,
    smul_eq_mul]
  rw [← Matrix.charpoly] at h
  by_cases hab : a = b
  · subst hab; simp only [if_true, smul_eq_mul, mul_one] at h ⊢; linear_combination h
  · simp only [hab, if_false, smul_zero, coeff_zero, mul_zero] at h ⊢; linear_combination h

theorem trace_coeffXAdj (M : Matrix n n R) (l : ℕ) : (coeffXAdj M l).trace = l * M.charpoly.coeff l := by
  cases l with
  | zero => simp [coeffXAdj, Matrix.trace]
  | succ k =>
    have e : (coeffXAdj M (k + 1)).trace = ((adjugate (charmatrix M)).trace).coeff k := by
      simp [coeffXAdj, Matrix.trace, coeff_X_mul, finsetSum_coeff]
    rw [e, ← CharpolyDerivative.derivative_charpoly, coeff_derivative]
    push_cast; ring

theorem coeffAdj_eq_succ (M : Matrix n n R) (k : ℕ) : coeffAdj M k = coeffXAdj M (k + 1) := by
  ext a b; simp [coeffAdj, coeffXAdj, coeff_X_mul]

theorem coeffAdj_expand (M : Matrix n n R) (l L : ℕ) : coeffAdj M l =
    ∑ i ∈ Finset.range L, M.charpoly.coeff (l + 1 + i) • M ^ i + M ^ L * coeffAdj M (l + L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [ih, coeffAdj_eq_succ M (l + L), coeffXAdj_eq, Finset.sum_range_succ, mul_add, Matrix.mul_smul, mul_one,
      ← mul_assoc, ← pow_succ, show l + (L + 1) = l + 1 + L by omega]
    abel_nf

theorem coeffAdj_eventually_zero (M : Matrix n n R) : ∃ L0, ∀ k ≥ L0, coeffAdj M k = 0 := by
  refine ⟨Finset.univ.sup (fun p : n × n => (adjugate (charmatrix M) p.1 p.2).natDegree) + 1, fun k hk => ?_⟩
  ext a b
  simp only [coeffAdj, of_apply, Matrix.zero_apply]
  apply coeff_eq_zero_of_natDegree_lt
  have := Finset.le_sup (f := fun p : n × n => (adjugate (charmatrix M) p.1 p.2).natDegree) (Finset.mem_univ (a, b))
  simp only at this
  omega

theorem newton_charpoly (M : Matrix n n R) (l : ℕ) : ∃ L0, ∀ L ≥ L0,
    ((Fintype.card n : R) - l) * M.charpoly.coeff l +
      ∑ i ∈ Finset.range L, M.charpoly.coeff (l + 1 + i) * (M ^ (i + 1)).trace = 0 := by
  obtain ⟨L0, h0⟩ := coeffAdj_eventually_zero M
  refine ⟨L0, fun L hL => ?_⟩
  have h1 := trace_coeffXAdj M l
  rw [coeffXAdj_eq, coeffAdj_expand M l L, h0 (l + L) (by omega), mul_zero, add_zero, Matrix.mul_sum, trace_add,
    trace_smul, trace_one, trace_sum] at h1
  simp only [Matrix.mul_smul, ← pow_succ', trace_smul, smul_eq_mul] at h1
  linear_combination h1

end NewtonIdentitiesCharpoly
end WeightedShifting
end
section
open Polynomial Matrix
namespace WeightedShifting
namespace NewtonFactorialCoefficients
variable {A : Type*} [CommRing A] [Nontrivial A]

theorem coeff_big {m : ℕ} (Y : Matrix (Fin m) (Fin m) A) {l : ℕ} (hl : m < l) : Y.charpoly.coeff l = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  rw [charpoly_natDegree_eq_dim, Fintype.card_fin]; exact hl

theorem coeff_top {m : ℕ} (Y : Matrix (Fin m) (Fin m) A) : Y.charpoly.coeff m = 1 := by
  have h := (charpoly_monic Y).coeff_natDegree
  rwa [charpoly_natDegree_eq_dim, Fintype.card_fin] at h

theorem term_zero {m : ℕ} (Y Z : Matrix (Fin m) (Fin m) A)
    (hYZ : ∀ k, 1 ≤ k → k ≤ m → (Y ^ k).trace = (Z ^ k).trace) (k : ℕ) (hk : k + 1 ≤ m)
    (ih : ∀ j < k + 1, j ≤ m → (j.factorial : A) * (Y.charpoly.coeff (m - j) - Z.charpoly.coeff (m - j)) = 0)
    (i : ℕ) : (k.factorial : A) * (Y.charpoly.coeff (m - (k + 1) + 1 + i) * (Y ^ (i + 1)).trace -
      Z.charpoly.coeff (m - (k + 1) + 1 + i) * (Z ^ (i + 1)).trace) = 0 := by
  by_cases hi : i ≤ k
  · rw [hYZ (i + 1) (by omega) (by omega)]
    have e : m - (k + 1) + 1 + i = m - (k - i) := by omega
    obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial (Nat.sub_le k i)
    have h := ih (k - i) (by omega) (by omega)
    rw [e, hq, Nat.cast_mul]
    linear_combination ((q : A) * (Z ^ (i + 1)).trace) * h
  · rw [coeff_big Y (by omega), coeff_big Z (by omega)]; ring

theorem key_fact {m : ℕ} (Y Z : Matrix (Fin m) (Fin m) A)
    (hYZ : ∀ k, 1 ≤ k → k ≤ m → (Y ^ k).trace = (Z ^ k).trace) :
    ∀ k ≤ m, (k.factorial : A) * (Y.charpoly.coeff (m - k) - Z.charpoly.coeff (m - k)) = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  rcases k with _ | k
  · simp [coeff_top]
  · obtain ⟨L1, h1⟩ := NewtonIdentitiesCharpoly.newton_charpoly Y (m - (k + 1))
    obtain ⟨L2, h2⟩ := NewtonIdentitiesCharpoly.newton_charpoly Z (m - (k + 1))
    have e1 := h1 (max L1 L2) (le_max_left _ _)
    have e2 := h2 (max L1 L2) (le_max_right _ _)
    rw [Fintype.card_fin] at e1 e2
    have ec : ((m : A) - ((m - (k + 1) : ℕ) : A)) = (k : A) + 1 := by rw [Nat.cast_sub hk]; push_cast; ring
    rw [ec] at e1 e2
    have hs : (k.factorial : A) * ∑ i ∈ Finset.range (max L1 L2),
        (Y.charpoly.coeff (m - (k + 1) + 1 + i) * (Y ^ (i + 1)).trace -
          Z.charpoly.coeff (m - (k + 1) + 1 + i) * (Z ^ (i + 1)).trace) = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun i _ => term_zero Y Z hYZ k hk (fun j hj hjm => ih j hj hjm) i
    rw [Finset.sum_sub_distrib] at hs
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast
    linear_combination (k.factorial : A) * (e1 - e2) - hs

end NewtonFactorialCoefficients
end WeightedShifting
end
section
set_option linter.unusedVariables false
noncomputable section
open Matrix
namespace WeightedShifting
namespace GramAdjugateSpan

lemma gram_adj {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] (U Pm : Matrix ι ι A) :
    U * (Uᵀ * Pm * U).adjugate * (Uᵀ * Pm) = (Uᵀ * Pm * U).det • (1 : Matrix ι ι A) := by
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib]
  have h1 : U * U.adjugate = U.det • 1 := Matrix.mul_adjugate U
  have h2 : Uᵀ.adjugate * Uᵀ = Uᵀ.det • 1 := Matrix.adjugate_mul _
  have h3 : Pm.adjugate * Pm = Pm.det • 1 := Matrix.adjugate_mul _
  have e : U * (U.adjugate * (Pm.adjugate * Uᵀ.adjugate)) * (Uᵀ * Pm) =
      (U * U.adjugate) * Pm.adjugate * (Uᵀ.adjugate * Uᵀ) * Pm := by simp only [Matrix.mul_assoc]
  rw [e, h1, h2]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
  rw [h3, smul_smul, Matrix.det_mul, Matrix.det_mul]
  congr 1; ring

variable {A : Type} [CommRing A] {m : ℕ}

def traceGramMatrix₂ (u : Fin m × Fin m → Matrix (Fin m) (Fin m) A) : Matrix (Fin m × Fin m) (Fin m × Fin m) A :=
  Matrix.of fun k l => (u k * u l).trace

def matrixOfColumns (u : Fin m × Fin m → Matrix (Fin m) (Fin m) A) : Matrix (Fin m × Fin m) (Fin m × Fin m) A :=
  Matrix.of fun q k => u k q.1 q.2

def swapPermutationMatrix : Matrix (Fin m × Fin m) (Fin m × Fin m) A := Matrix.of fun q q' => if q' = q.swap then 1 else 0

lemma gram_eq (u : Fin m × Fin m → Matrix (Fin m) (Fin m) A) :
    traceGramMatrix₂ u = (matrixOfColumns u)ᵀ * swapPermutationMatrix * matrixOfColumns u := by
  ext k l
  simp only [traceGramMatrix₂, matrixOfColumns, swapPermutationMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.trace,
    Matrix.diag, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_prod_type]
  have e : ∀ a b : Fin m, (∑ q : Fin m × Fin m, if (a, b) = q.swap then u k q.1 q.2 else 0) = u k b a := by
    intro a b
    rw [Finset.sum_eq_single (b, a)]
    · simp
    · intro q _ hq; rw [if_neg]; intro h; apply hq; rw [← Prod.swap_swap q, ← h]; rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [e]
  rw [Finset.sum_comm]

lemma span_gram (u : Fin m × Fin m → Matrix (Fin m) (Fin m) A) (X : Matrix (Fin m) (Fin m) A) :
    ∃ c : Fin m × Fin m → A, (traceGramMatrix₂ u).det • X = ∑ k, c k • u k := by
  let v : Fin m × Fin m → A := fun q => X q.1 q.2
  refine ⟨(traceGramMatrix₂ u).adjugate *ᵥ (((matrixOfColumns u)ᵀ * swapPermutationMatrix) *ᵥ v), ?_⟩
  have key : (matrixOfColumns u) *ᵥ ((traceGramMatrix₂ u).adjugate *ᵥ (((matrixOfColumns u)ᵀ * swapPermutationMatrix) *ᵥ v)) = (traceGramMatrix₂ u).det • v := by
    have h := congrArg (fun Z => Z *ᵥ v) (gram_adj (matrixOfColumns u) swapPermutationMatrix)
    beta_reduce at h
    rw [← gram_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h
    exact h
  ext i j
  have hij := congrFun key (i, j)
  simp only [Matrix.mulVec, dotProduct, matrixOfColumns, Matrix.of_apply, Pi.smul_apply, v] at hij
  rw [Matrix.smul_apply, ← hij, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

end GramAdjugateSpan
end WeightedShifting
end
end
section
namespace WeightedShifting
namespace GramTraceIdentity
variable {R : Type} [CommRing R] {m : ℕ}

theorem det_mul_pad {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix (ι ⊕ Unit) ι R) (B : Matrix ι (ι ⊕ Unit) R) :
    (A * B).det = 0 := by
  have e : A * B = Matrix.fromCols A (0 : Matrix (ι ⊕ Unit) Unit R) * Matrix.fromRows B (0 : Matrix Unit (ι ⊕ Unit) R) := by
    rw [Matrix.fromCols_mul_fromRows]; simp
  rw [e, Matrix.det_mul, Matrix.det_eq_zero_of_column_eq_zero (Sum.inr ()) (fun i => by simp), zero_mul]

def tracePairGramMatrix (Y Z : (Fin m × Fin m) ⊕ Unit → Matrix (Fin m) (Fin m) R) : Matrix (Fin m × Fin m) (Fin m × Fin m) R :=
  Matrix.of fun l k => (Y (Sum.inl l) * Z (Sum.inl k)).trace

theorem tr_ident (Y Z : (Fin m × Fin m) ⊕ Unit → Matrix (Fin m) (Fin m) R) :
    (tracePairGramMatrix Y Z).det * (Y (Sum.inr ()) * Z (Sum.inr ())).trace =
      ∑ k, ∑ l, (Y (Sum.inr ()) * Z (Sum.inl l)).trace * (tracePairGramMatrix Y Z).adjugate l k * (Y (Sum.inl k) * Z (Sum.inr ())).trace := by
  have h := BorderedDeterminant.det_borderedMatrix₂ (tracePairGramMatrix Y Z) (fun k => (Y (Sum.inr ()) * Z (Sum.inl k)).trace)
    (fun l => (Y (Sum.inl l) * Z (Sum.inr ())).trace) (Y (Sum.inr ()) * Z (Sum.inr ())).trace
  have e : BorderedDeterminant.borderedMatrix₃ (tracePairGramMatrix Y Z) (fun k => (Y (Sum.inr ()) * Z (Sum.inl k)).trace)
      (fun l => (Y (Sum.inl l) * Z (Sum.inr ())).trace) (Y (Sum.inr ()) * Z (Sum.inr ())).trace =
      (Matrix.of fun a (x : Fin m × Fin m) => Y a x.1 x.2) * (Matrix.of fun (x : Fin m × Fin m) b => Z b x.2 x.1) := by
    ext (a | a) (b | b) <;>
      simp [BorderedDeterminant.borderedMatrix₃, tracePairGramMatrix, Matrix.mul_apply, Matrix.trace, Fintype.sum_prod_type]
  rw [e, det_mul_pad] at h
  exact sub_eq_zero.1 h.symm

end GramTraceIdentity
end WeightedShifting
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace WeightedShifting
namespace ReproducingFormulaEvaluation
section
variable {F : Type} [NormedField F] [IsUltrametricDist F] {H : Type} [Group H]

def CoeffNormBounded (u : MonoidAlgebra F H) (r : ℝ) : Prop := ∀ h, ‖u.coeff h‖ ≤ r

def evA (a : H → F) : MonoidAlgebra F H →ₗ[F] F :=
  (Finsupp.linearCombination F a).comp (MonoidAlgebra.coeffLinearEquiv F).toLinearMap

theorem evalFunctional_single (a : H → F) (x : H) (c : F) : evA a (MonoidAlgebra.single x c) = c * a x := by
  simp [evA, Finsupp.linearCombination_single]

theorem single_eq_smul (x : H) (c : F) : MonoidAlgebra.single x c = c • MonoidAlgebra.single x (1 : F) := by
  rw [MonoidAlgebra.smul_single', mul_one]

theorem expand (u : MonoidAlgebra F H) :
    u = ∑ x ∈ u.coeff.support, u.coeff x • MonoidAlgebra.single x (1 : F) := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single u]
  rw [Finsupp.sum]; exact Finset.sum_congr rfl fun x _ => single_eq_smul x _

theorem lin_bd (Φ : MonoidAlgebra F H →ₗ[F] F) {ε r : ℝ} (hε : 0 ≤ ε) (hr : 0 ≤ r)
    (h : ∀ x, ‖Φ (MonoidAlgebra.single x 1)‖ ≤ ε) {u : MonoidAlgebra F H} (hu : CoeffNormBounded u r) : ‖Φ u‖ ≤ r * ε := by
  rw [expand u, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x _ => ?_
  rw [map_smul, smul_eq_mul, norm_mul]
  exact mul_le_mul (hu x) (h x) (norm_nonneg _) hr

theorem bil_bd (Φ : MonoidAlgebra F H →ₗ[F] MonoidAlgebra F H →ₗ[F] F) {ε r s : ℝ} (hε : 0 ≤ ε) (hr : 0 ≤ r)
    (hs : 0 ≤ s) (h : ∀ x y, ‖Φ (MonoidAlgebra.single x 1) (MonoidAlgebra.single y 1)‖ ≤ ε)
    {u w : MonoidAlgebra F H} (hu : CoeffNormBounded u r) (hw : CoeffNormBounded w s) : ‖Φ u w‖ ≤ r * s * ε := by
  rw [expand u, map_sum, LinearMap.sum_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
  refine mul_le_mul (hu x) ?_ (norm_nonneg _) hr
  exact lin_bd (Φ (MonoidAlgebra.single x 1)) hε hs (h x) hw

theorem wt_mono {u : MonoidAlgebra F H} {r s : ℝ} (hu : CoeffNormBounded u r) (h : r ≤ s) : CoeffNormBounded u s := fun x => (hu x).trans h

theorem wt_single (x : H) (c : F) : CoeffNormBounded (MonoidAlgebra.single x c) ‖c‖ := by
  intro y; rw [MonoidAlgebra.coeff_single_apply]; split_ifs <;> simp

theorem wt_zero {r : ℝ} (hr : 0 ≤ r) : CoeffNormBounded (0 : MonoidAlgebra F H) r := by
  intro y; simpa using hr

theorem wt_add {u w : MonoidAlgebra F H} {r : ℝ} (hu : CoeffNormBounded u r) (hw : CoeffNormBounded w r) : CoeffNormBounded (u + w) r := by
  intro y; rw [MonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hu y) (hw y))

theorem wt_sum {κ : Type} (s : Finset κ) (u : κ → MonoidAlgebra F H) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ s, CoeffNormBounded (u i) r) : CoeffNormBounded (∑ i ∈ s, u i) r := by
  intro y; rw [MonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr fun i hi => h i hi y

theorem wt_smul {u : MonoidAlgebra F H} {r : ℝ} (c : F) (hu : CoeffNormBounded u r) : CoeffNormBounded (c • u) (‖c‖ * r) := by
  intro y; rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hu y) (norm_nonneg _)

theorem wt_mul {u w : MonoidAlgebra F H} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : CoeffNormBounded u r) (hw : CoeffNormBounded w s) :
    CoeffNormBounded (u * w) (r * s) := by
  rw [expand u, expand w, Finset.sum_mul_sum]
  refine wt_sum _ _ (by positivity) fun x _ => wt_sum _ _ (by positivity) fun y _ => ?_
  rw [smul_mul_smul_comm, MonoidAlgebra.single_mul_single, mul_one]
  refine wt_mono (wt_smul _ (wt_single _ _)) ?_
  rw [norm_mul, norm_one, mul_one]
  exact mul_le_mul (hu x) (hw y) (norm_nonneg _) hr

theorem wt_one : CoeffNormBounded (1 : MonoidAlgebra F H) 1 := by
  rw [MonoidAlgebra.one_def]; simpa using wt_single (1 : H) (1 : F)

theorem ev_bd (a : H → F) (ha : ∀ h, ‖a h‖ ≤ 1) {u : MonoidAlgebra F H} {r : ℝ} (hr : 0 ≤ r) (hu : CoeffNormBounded u r) :
    ‖evA a u‖ ≤ r := by
  have := lin_bd (evA a) zero_le_one hr (fun x => by rw [evalFunctional_single, one_mul]; exact ha x) hu
  simpa using this
end

section
open ReproducingFormulaEvaluation
variable {F : Type} [NormedField F] [IsUltrametricDist F] {H : Type} [Group H] {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev groupBasisElement (x : H) : MonoidAlgebra F H := MonoidAlgebra.single x 1

def gramCoordinates (a : H → F) (f : ι → MonoidAlgebra F H) (Bi : Matrix ι ι F) : MonoidAlgebra F H →ₗ[F] (ι → F) where
  toFun u L := ∑ K, evA a (u * f K) * Bi K L
  map_add' u w := by funext L; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c u := by funext L; simp [Finset.mul_sum, mul_assoc]

theorem gramCoordinates_apply (a : H → F) (f : ι → MonoidAlgebra F H) (Bi : Matrix ι ι F) (u : MonoidAlgebra F H) (L : ι) :
    gramCoordinates a f Bi u L = ∑ K, evA a (u * f K) * Bi K L := rfl

def familyLinearCombination₂ (f : ι → MonoidAlgebra F H) : (ι → F) →ₗ[F] MonoidAlgebra F H := Fintype.linearCombination F f

theorem familyLinearCombination_apply (f : ι → MonoidAlgebra F H) (X : ι → F) : familyLinearCombination₂ f X = ∑ I, X I • f I :=
  Fintype.linearCombination_apply _ _ _

structure IntegralGramInverseHypotheses (a : H → F) (f : ι → MonoidAlgebra F H) (Bi : Matrix ι ι F) (W δ : ℝ) : Prop where
  ha : ∀ h, ‖a h‖ ≤ 1
  hW : 1 ≤ W
  hδ : 0 ≤ δ
  hf : ∀ I, CoeffNormBounded (f I) W
  hBi : ∀ K L, ‖Bi K L‖ ≤ 1
  hinv : (Matrix.of fun I J => evA a (f I * f J)) * Bi = 1
  hcyc : ∀ x y, ‖a (x * y) - a (y * x)‖ ≤ δ
  hrep : ∀ x y, ‖evA a (familyLinearCombination₂ f (gramCoordinates a f Bi (groupBasisElement x)) * groupBasisElement y) - a (x * y)‖ ≤ δ

variable {a : H → F} {f : ι → MonoidAlgebra F H} {Bi : Matrix ι ι F} {W δ : ℝ}

theorem psi_phi (hC : IntegralGramInverseHypotheses a f Bi W δ) (X : ι → F) : gramCoordinates a f Bi (familyLinearCombination₂ f X) = X := by
  funext L
  have h : ∀ I, ∑ K, evA a (f I * f K) * Bi K L = if I = L then 1 else 0 := fun I => by
    have := congrFun (congrFun hC.hinv I) L
    rw [Matrix.mul_apply, Matrix.one_apply] at this; simpa using this
  rw [gramCoordinates_apply, familyLinearCombination_apply]
  have e : ∀ K, evA a ((∑ I, X I • f I) * f K) * Bi K L = ∑ I, X I * (evA a (f I * f K) * Bi K L) := fun K => by
    rw [Finset.sum_mul, map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun I _ => ?_
    rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc]
  rw [Finset.sum_congr rfl fun K _ => e K, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, h]; simp

theorem psi_f (hC : IntegralGramInverseHypotheses a f Bi W δ) (I : ι) : gramCoordinates a f Bi (f I) = Pi.single I 1 := by
  have : f I = familyLinearCombination₂ f (Pi.single I 1) := by
    rw [familyLinearCombination_apply, Finset.sum_eq_single I (fun J _ hJ => by simp [hJ]) (by simp)]; simp
  rw [this, psi_phi hC]

theorem groupBasisElement_mul (x y : H) : (groupBasisElement x : MonoidAlgebra F H) * groupBasisElement y = groupBasisElement (x * y) := by
  rw [MonoidAlgebra.single_mul_single, mul_one]

def cyclicDefectForm (a : H → F) : MonoidAlgebra F H →ₗ[F] MonoidAlgebra F H →ₗ[F] F :=
  LinearMap.mk₂ F (fun u w => evA a (u * w) - evA a (w * u))
    (fun _ _ _ => by simp [add_mul, mul_add]; ring) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp [add_mul, mul_add]; ring) (fun _ _ _ => by simp; ring)

theorem cyc_gen (hC : IntegralGramInverseHypotheses a f Bi W δ) {u w : MonoidAlgebra F H} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hu : CoeffNormBounded u r) (hw : CoeffNormBounded w s) : ‖evA a (u * w) - evA a (w * u)‖ ≤ r * s * δ := by
  have := bil_bd (cyclicDefectForm a) hC.hδ hr hs (fun x y => by
    simp only [cyclicDefectForm, LinearMap.mk₂_apply, groupBasisElement_mul, evalFunctional_single, one_mul]; exact hC.hcyc x y) hu hw
  simpa [cyclicDefectForm] using this

def reproducingDefectForm (a : H → F) (f : ι → MonoidAlgebra F H) (Bi : Matrix ι ι F) :
    MonoidAlgebra F H →ₗ[F] MonoidAlgebra F H →ₗ[F] F :=
  LinearMap.mk₂ F (fun u w => evA a (familyLinearCombination₂ f (gramCoordinates a f Bi u) * w) - evA a (u * w))
    (fun _ _ _ => by simp [add_mul]; ring) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp [mul_add]; ring) (fun _ _ _ => by simp; ring)

theorem rep_gen (hC : IntegralGramInverseHypotheses a f Bi W δ) {u w : MonoidAlgebra F H} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hu : CoeffNormBounded u r) (hw : CoeffNormBounded w s) : ‖evA a (familyLinearCombination₂ f (gramCoordinates a f Bi u) * w) - evA a (u * w)‖ ≤ r * s * δ := by
  have := bil_bd (reproducingDefectForm a f Bi) hC.hδ hr hs (fun x y => by
    simp only [reproducingDefectForm, LinearMap.mk₂_apply, groupBasisElement_mul, evalFunctional_single, one_mul]
    exact hC.hrep x y) hu hw
  simpa [reproducingDefectForm] using this

theorem ev_mul_bd (hC : IntegralGramInverseHypotheses a f Bi W δ) {u w : MonoidAlgebra F H} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hu : CoeffNormBounded u r) (hw : CoeffNormBounded w s) : ‖evA a (u * w)‖ ≤ r * s :=
  ev_bd a hC.ha (by positivity) (wt_mul hr hs hu hw)

theorem psi_bd (hC : IntegralGramInverseHypotheses a f Bi W δ) {u : MonoidAlgebra F H} {r : ℝ} (hr : 0 ≤ r) (hu : CoeffNormBounded u r) (L : ι) :
    ‖gramCoordinates a f Bi u L‖ ≤ r * W := by
  have hW0 : 0 ≤ W := zero_le_one.trans hC.hW
  rw [gramCoordinates_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun K _ => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_right (by positivity) (hC.hBi K L) |>.trans' (mul_le_mul_of_nonneg_right
    (ev_mul_bd hC hr hW0 hu (hC.hf K)) (norm_nonneg _)) |>.trans (by simp)

theorem psi_close (hC : IntegralGramInverseHypotheses a f Bi W δ) {u u' : MonoidAlgebra F H} {e : ℝ} (he : 0 ≤ e)
    (h : ∀ K, ‖evA a (u * f K) - evA a (u' * f K)‖ ≤ e) (L : ι) :
    ‖gramCoordinates a f Bi u L - gramCoordinates a f Bi u' L‖ ≤ e := by
  rw [gramCoordinates_apply, gramCoordinates_apply, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg he fun K _ => ?_
  rw [← sub_mul, norm_mul]
  exact (mul_le_mul (h K) (hC.hBi K L) (norm_nonneg _) he).trans (by simp)

theorem phi_wt (hC : IntegralGramInverseHypotheses a f Bi W δ) {X : ι → F} {β : ℝ} (hβ : 0 ≤ β) (hX : ∀ I, ‖X I‖ ≤ β) :
    CoeffNormBounded (familyLinearCombination₂ f X) (β * W) := by
  rw [familyLinearCombination_apply]
  refine wt_sum _ _ (by have := hC.hW; positivity) fun I _ => ?_
  exact wt_mono (wt_smul _ (hC.hf I)) (mul_le_mul_of_nonneg_right (hX I) (by linarith [hC.hW]))
end

section
open ReproducingFormulaEvaluation ReproducingFormulaEvaluation
variable {F : Type} [NormedField F] [IsUltrametricDist F] {H : Type} [Group H] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {a : H → F} {f : ι → MonoidAlgebra F H} {Bi : Matrix ι ι F} {W δ : ℝ}

theorem ctr {x y z : F} {e : ℝ} (h1 : ‖x - y‖ ≤ e) (h2 : ‖y - z‖ ≤ e) : ‖x - z‖ ≤ e := by
  have : x - z = (x - y) + (y - z) := by ring
  rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)

theorem exp_left (X : ι → F) (w : MonoidAlgebra F H) (L : ι) :
    ∑ I, X I * gramCoordinates a f Bi (f I * w) L = gramCoordinates a f Bi (familyLinearCombination₂ f X * w) L := by
  rw [familyLinearCombination_apply, Finset.sum_mul, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [smul_mul_assoc, map_smul, Pi.smul_apply, smul_eq_mul]

theorem exp_right (Y : ι → F) (w : MonoidAlgebra F H) (L : ι) :
    ∑ J, Y J * gramCoordinates a f Bi (w * f J) L = gramCoordinates a f Bi (w * familyLinearCombination₂ f Y) L := by
  rw [familyLinearCombination_apply, Finset.mul_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [mul_smul_comm, map_smul, Pi.smul_apply, smul_eq_mul]

theorem wW (hC : IntegralGramInverseHypotheses a f Bi W δ) : 0 ≤ W := zero_le_one.trans hC.hW

theorem le5 (hC : IntegralGramInverseHypotheses a f Bi W δ) {k : ℕ} (hk : k ≤ 5) : W ^ k * δ ≤ W ^ 5 * δ :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC.hW hk) hC.hδ

theorem s_rep (hC : IntegralGramInverseHypotheses a f Bi W δ) {u w : MonoidAlgebra F H} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hu : CoeffNormBounded u r) (hw : CoeffNormBounded w s) (L : ι) :
    ‖gramCoordinates a f Bi (familyLinearCombination₂ f (gramCoordinates a f Bi u) * w) L - gramCoordinates a f Bi (u * w) L‖ ≤ r * (s * W) * δ := by
  have hW := wW hC
  refine psi_close hC (by have := hC.hδ; positivity) (fun K => ?_) L
  rw [mul_assoc, mul_assoc]
  exact rep_gen hC hr (by positivity) hu (wt_mul hs hW hw (hC.hf K))

theorem s_swap (hC : IntegralGramInverseHypotheses a f Bi W δ) (x : H) {v : MonoidAlgebra F H} {r β : ℝ} (hr : 0 ≤ r) (hβ : 0 ≤ β)
    (hv : CoeffNormBounded v r) (hψ : ∀ J, ‖gramCoordinates a f Bi v J‖ ≤ β) (L : ι) :
    ‖gramCoordinates a f Bi (groupBasisElement x * familyLinearCombination₂ f (gramCoordinates a f Bi v)) L - gramCoordinates a f Bi (groupBasisElement x * v) L‖ ≤ max (β * W * W * δ) (r * W * δ) := by
  have hW := wW hC
  have hδ := hC.hδ
  have hx : CoeffNormBounded (groupBasisElement x : MonoidAlgebra F H) 1 := by simpa using wt_single (F := F) x 1
  refine psi_close hC (by positivity) (fun K => ?_) L
  have hφ := phi_wt hC hβ hψ
  have e1 := cyc_gen hC zero_le_one (by positivity) hx (wt_mul (by positivity) hW hφ (hC.hf K))
  have e2 := rep_gen hC hr (by positivity) hv (wt_mul hW zero_le_one (hC.hf K) hx)
  have e3 := cyc_gen hC zero_le_one (by positivity) hx (wt_mul hr hW hv (hC.hf K))
  have m1 : 1 * (β * W * W) * δ ≤ max (β * W * W * δ) (r * W * δ) := by
    rw [one_mul]; exact le_max_left _ _
  have m2 : r * (W * 1) * δ ≤ max (β * W * W * δ) (r * W * δ) := by
    rw [mul_one]; exact le_max_right _ _
  have m3 : 1 * (r * W) * δ ≤ max (β * W * W * δ) (r * W * δ) := by
    rw [one_mul]; exact le_max_right _ _
  simp only [mul_assoc] at e1 e2 e3 m1 m2 m3 ⊢
  exact ctr (ctr (e1.trans m1) (e2.trans m2)) (by rw [norm_sub_rev]; exact e3.trans m3)
end

section
open ReproducingFormulaEvaluation ReproducingFormulaEvaluation ReproducingFormulaEvaluation
variable {F : Type} [NormedField F] [IsUltrametricDist F] {H : Type} [Group H] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {a : H → F} {f : ι → MonoidAlgebra F H} {Bi : Matrix ι ι F} {W δ : ℝ}

theorem wt_groupBasisElement (x : H) : CoeffNormBounded (groupBasisElement x : MonoidAlgebra F H) 1 := by simpa using wt_single (F := F) x 1

theorem norm_le_pow_five_mul (hC : IntegralGramInverseHypotheses a f Bi W δ) {x : F} {e : ℝ} (k : ℕ) (h : ‖x‖ ≤ e) (he : e = W ^ k * δ) (hk : k ≤ 5) :
    ‖x‖ ≤ W ^ 5 * δ := h.trans (he ▸ le5 hC hk)

theorem s_one (hC : IntegralGramInverseHypotheses a f Bi W δ) (x : H) (J L : ι) :
    ‖gramCoordinates a f Bi (familyLinearCombination₂ f (gramCoordinates a f Bi (groupBasisElement x)) * f J) L - gramCoordinates a f Bi (groupBasisElement x * f J) L‖ ≤ W ^ 5 * δ :=
  norm_le_pow_five_mul hC 2 (s_rep hC zero_le_one (wW hC) (wt_groupBasisElement x) (hC.hf J) L) (by ring) (by norm_num)

theorem s_diff (hC : IntegralGramInverseHypotheses a f Bi W δ) (u : MonoidAlgebra F H) (w : MonoidAlgebra F H) {r s : ℝ} (hr : 0 ≤ r)
    (hs : 0 ≤ s) (hu : CoeffNormBounded u r) (hw : CoeffNormBounded w s) {V V' : ι → F} {e : ℝ} (he : 0 ≤ e) (hV : ∀ J, ‖V J - V' J‖ ≤ e) (L : ι) :
    ‖gramCoordinates a f Bi (u * familyLinearCombination₂ f V * w) L - gramCoordinates a f Bi (u * familyLinearCombination₂ f V' * w) L‖ ≤ r * (e * W) * s * W := by
  have hW := wW hC
  rw [← Pi.sub_apply, ← map_sub, ← sub_mul, ← mul_sub, ← map_sub]
  exact psi_bd hC (by positivity) (wt_mul (by positivity) hs (wt_mul hr (by positivity) hu
    (phi_wt hC he fun J => by rw [Pi.sub_apply]; exact hV J)) hw) L

theorem t_mul (hC : IntegralGramInverseHypotheses a f Bi W δ) (hV : ∀ y J J', ‖gramCoordinates a f Bi (familyLinearCombination₂ f (gramCoordinates a f Bi (groupBasisElement y)) * f J) J'‖ ≤ 1)
    (x y : H) (J L : ι) :
    ‖gramCoordinates a f Bi (familyLinearCombination₂ f (gramCoordinates a f Bi (groupBasisElement (x * y))) * f J) L -
      gramCoordinates a f Bi (familyLinearCombination₂ f (gramCoordinates a f Bi (groupBasisElement x)) * familyLinearCombination₂ f (gramCoordinates a f Bi (familyLinearCombination₂ f (gramCoordinates a f Bi (groupBasisElement y)) * f J))) L‖
      ≤ W ^ 5 * δ := by
  have hW := wW hC
  have hδ := hC.hδ
  set V := gramCoordinates a f Bi (familyLinearCombination₂ f (gramCoordinates a f Bi (groupBasisElement y)) * f J)
  set V' := gramCoordinates a f Bi (groupBasisElement y * f J)
  have a1 := s_one hC (x * y) J L
  have a2 := norm_le_pow_five_mul hC 2 (s_rep hC zero_le_one (by positivity) (wt_groupBasisElement x) (phi_wt hC zero_le_one (hV y J)) L)
    (by ring) (by norm_num)
  have a3 := norm_le_pow_five_mul hC 4 (s_diff hC (groupBasisElement x) 1 zero_le_one zero_le_one (wt_groupBasisElement x) wt_one (by positivity)
    (fun J' => (s_rep hC zero_le_one hW (wt_groupBasisElement y) (hC.hf J) J')) L) (by ring) (by norm_num)
  rw [mul_one, mul_one] at a3
  have hv : CoeffNormBounded (groupBasisElement y * f J : MonoidAlgebra F H) (1 * W) := wt_mul zero_le_one hW (wt_groupBasisElement y) (hC.hf J)
  have a4 := s_swap hC x (by positivity) (by positivity) hv (psi_bd hC (by positivity) hv) L
  have a4' : ‖gramCoordinates a f Bi (groupBasisElement x * familyLinearCombination₂ f V') L - gramCoordinates a f Bi (groupBasisElement (x * y) * f J) L‖ ≤ W ^ 5 * δ := by
    rw [← groupBasisElement_mul, mul_assoc]
    refine a4.trans (max_le ?_ ?_)
    · exact (le_of_eq (by ring)).trans (le5 hC (k := 4) (by norm_num))
    · exact (le_of_eq (by ring)).trans (le5 hC (k := 2) (by norm_num))
  rw [norm_sub_rev] at a2 a3 a4'
  exact ctr a1 (ctr a4' (ctr a3 a2))

theorem t_one (hC : IntegralGramInverseHypotheses a f Bi W δ) (J L : ι) :
    ‖gramCoordinates a f Bi (familyLinearCombination₂ f (gramCoordinates a f Bi (groupBasisElement 1)) * f J) L - (Pi.single J 1 : ι → F) L‖ ≤ W ^ 5 * δ := by
  have := s_one hC (1 : H) J L
  rwa [show (groupBasisElement 1 : MonoidAlgebra F H) = 1 from MonoidAlgebra.one_def.symm, one_mul, psi_f hC] at this

theorem norm_psiM_phiM_sub_le (hC : IntegralGramInverseHypotheses a f Bi W δ) (f₀ : MonoidAlgebra F H) (hf₀ : CoeffNormBounded f₀ W)
    (hV : ∀ y J J', ‖gramCoordinates a f Bi (familyLinearCombination₂ f (gramCoordinates a f Bi (groupBasisElement y)) * f J) J'‖ ≤ 1)
    (hQ : ∀ J L, ‖gramCoordinates a f Bi (f J * f₀) L‖ ≤ 1) (x : H) (J L : ι) :
    ‖gramCoordinates a f Bi (familyLinearCombination₂ f (gramCoordinates a f Bi (familyLinearCombination₂ f (gramCoordinates a f Bi (groupBasisElement x)) * f J)) * f₀) L -
      gramCoordinates a f Bi (familyLinearCombination₂ f (gramCoordinates a f Bi (groupBasisElement x)) * familyLinearCombination₂ f (gramCoordinates a f Bi (f J * f₀))) L‖ ≤ W ^ 5 * δ := by
  have hW := wW hC
  have hδ := hC.hδ
  have b1 := norm_le_pow_five_mul hC 5 (s_diff hC 1 f₀ zero_le_one hW wt_one hf₀ (by positivity)
    (fun J' => (s_rep hC zero_le_one hW (wt_groupBasisElement x) (hC.hf J) J')) L) (by ring) (by norm_num)
  rw [one_mul, one_mul] at b1
  have hu : CoeffNormBounded (groupBasisElement x * f J : MonoidAlgebra F H) (1 * W) := wt_mul zero_le_one hW (wt_groupBasisElement x) (hC.hf J)
  have b2 := norm_le_pow_five_mul hC 3 (s_rep hC (by positivity) hW hu hf₀ L) (by ring) (by norm_num)
  have b3 := norm_le_pow_five_mul hC 2 (s_rep hC zero_le_one (by positivity) (wt_groupBasisElement x) (phi_wt hC zero_le_one (hQ J)) L)
    (by ring) (by norm_num)
  have hv : CoeffNormBounded (f J * f₀ : MonoidAlgebra F H) (W * W) := wt_mul hW hW (hC.hf J) hf₀
  have b4 := s_swap hC x (by positivity) zero_le_one hv (hQ J) L
  have b4' : ‖gramCoordinates a f Bi (groupBasisElement x * familyLinearCombination₂ f (gramCoordinates a f Bi (f J * f₀))) L - gramCoordinates a f Bi (groupBasisElement x * f J * f₀) L‖
      ≤ W ^ 5 * δ := by
    rw [mul_assoc (groupBasisElement x)]
    refine b4.trans (max_le ?_ ?_)
    · exact (le_of_eq (by ring)).trans (le5 hC (k := 2) (by norm_num))
    · exact (le_of_eq (by ring)).trans (le5 hC (k := 3) (by norm_num))
  rw [norm_sub_rev] at b3 b4'
  exact ctr b1 (ctr b2 (ctr b4' b3))

theorem t_val (hC : IntegralGramInverseHypotheses a f Bi W δ) (x : H) :
    ‖∑ I, gramCoordinates a f Bi (groupBasisElement x) I * evA a (f I) - a x‖ ≤ W ^ 5 * δ := by
  have e : ∑ I, gramCoordinates a f Bi (groupBasisElement x) I * evA a (f I) = evA a (familyLinearCombination₂ f (gramCoordinates a f Bi (groupBasisElement x)) * 1) := by
    rw [mul_one, familyLinearCombination_apply, map_sum]; simp [smul_eq_mul]
  have := rep_gen hC zero_le_one zero_le_one (wt_groupBasisElement x) wt_one
  rw [mul_one (groupBasisElement x), evalFunctional_single, one_mul, ← e] at this
  exact norm_le_pow_five_mul hC 0 this (by ring) (by norm_num)

theorem t_sep (hC : IntegralGramInverseHypotheses a f Bi W δ) (g g' : H) {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ z, ‖a (g * z) - a (g' * z)‖ ≤ ε)
    (L : ι) : ‖gramCoordinates a f Bi (groupBasisElement g) L - gramCoordinates a f Bi (groupBasisElement g') L‖ ≤ W * ε := by
  have hW := wW hC
  refine psi_close hC (by positivity) (fun K => ?_) L
  have := lin_bd ((evA a).comp (LinearMap.mulLeft F (groupBasisElement g : MonoidAlgebra F H)) -
    (evA a).comp (LinearMap.mulLeft F (groupBasisElement g' : MonoidAlgebra F H))) hε hW
    (fun z => by simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, groupBasisElement_mul,
      evalFunctional_single, one_mul]; exact h z) (hC.hf K)
  simpa using this
end

end ReproducingFormulaEvaluation
end WeightedShifting
end
end

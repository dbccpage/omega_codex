import Gln.Motives.AbelianVarieties.BaseExistence.Approximation
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.PrimeParts
import Gln.GaussianModel.Foundations.CodesAndCurves.PurePlaces
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Main

noncomputable section
namespace AbelianMotives.BaseExistence₄
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.Motives.Fields NumberField MeasureTheory Filter Topology
open GaussianFoundations.Integers (Cover Realisation placesOver)
open Maass RankTwoForms.Planes
open GaussianFoundations.Large (Same)
open GaussianVarieties.Pascal (num HasValue)
variable {τ : Scale} {L : Lin} [World L] {K : Type} [Field K] [NumberField K] (W : AllFields τ L) (e : K →+* Qbar)

namespace InfiniteParts

theorem size_of_const {k : ℕ} {c C : ℝ} {y : τ → K} (int : ∀ i, IsIntegral ℤ (2 ^ (k * τ.N i) * y i))
    (le : ∀ᶠ i in τ.𝒰, ∀ w : InfinitePlace K, w (y i) ≤ C * Real.exp (c * τ.N i)) : W.Size (poles W k + c • W.infty) fun i => e (y i) := by
  refine size_of_bound W e int fun s l => ?_
  have t : Tendsto (fun i => Real.exp ((s - c) * τ.N i)) τ.𝒰 atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop.comp τ.tendsto_N).const_mul_atTop (sub_pos.2 l))
  filter_upwards [le, t.eventually_ge_atTop C] with i a b w
  refine (a w).trans ((mul_le_mul_of_nonneg_right b (Real.exp_nonneg _)).trans_eq ?_)
  rw [← Real.exp_add]; congr 1; ring

theorem isIntegral_two_pow (n : ℕ) : IsIntegral ℤ ((2 : K) ^ n) := by
  have : IsIntegral ℤ (2 : K) := by simpa using (isIntegral_intCast 2 : IsIntegral ℤ ((2 : ℤ) : K))
  exact this.pow n

theorem place_add_le (w : InfinitePlace K) (x y : K) : w (x + y) ≤ w x + w y := w.1.add_le x y
theorem place_sub_le (w : InfinitePlace K) (x y : K) : w (x - y) ≤ w x + w y := w.1.sub_le_add x y
theorem place_neg (w : InfinitePlace K) (x : K) : w (-x) = w x := w.1.map_neg x
theorem place_sum_le {α : Type} (w : InfinitePlace K) (s : Finset α) (x : α → K) : w (∑ a ∈ s, x a) ≤ ∑ a ∈ s, w (x a) := w.1.sum_le s x

variable {k T k' T' : ℕ} {ε η : InfinitePlace K → τ → K}

theorem le_two (h : Approx k T ε) : ∀ᶠ i in τ.𝒰, ∀ w w' : InfinitePlace K, w' (ε w i) ≤ 2 := by
  classical
  filter_upwards [h.close] with i a w w'
  have b := a w w'
  have c : Real.exp (-T * τ.N i) ≤ 1 := Real.exp_le_one_iff.2 (by rw [neg_mul]; exact neg_nonpos.2 (by positivity))
  split_ifs at b
  · have := place_add_le w' (ε w i - 1) 1
    rw [sub_add_cancel, map_one] at this; linarith
  · rw [sub_zero] at b; linarith

theorem size_self (h : Approx k T ε) (w) : W.Size (poles W k) fun i => e (ε w i) := by
  have := size_of_const W e (c := 0) (C := 2) (h.integral w) ((le_two h).mono fun i a w' => by simpa using a w w')
  rwa [zero_smul, add_zero] at this

theorem size_mul (h : Approx k T ε) {w w'} (ne : w ≠ w') : W.Size (poles W (k + k) - (T : ℝ) • W.infty) fun i => e (ε w i) * e (ε w' i) := by
  have := size_of_const W e (k := k + k) (c := -T) (C := 2) (y := fun i => ε w i * ε w' i)
    (fun i => by have := (h.integral w i).mul (h.integral w' i); convert this using 1; ring) ?_
  · simpa only [map_mul, neg_smul, ← sub_eq_add_neg] using this
  filter_upwards [h.close, le_two h] with i a b u
  rw [map_mul]
  by_cases q : w = u
  · have c := a w' u
    rw [if_neg (fun r => ne (q.trans r.symm)), sub_zero] at c
    exact mul_le_mul (b w u) c (apply_nonneg _ _) zero_le_two
  · have c := a w u
    rw [if_neg q, sub_zero] at c
    rw [mul_comm]
    exact mul_le_mul (b w' u) c (apply_nonneg _ _) zero_le_two

theorem size_sub (p : 0 < T) (h : Approx k T ε) (g : Approx k' 1 η) (w) : W.Size (poles W (k + k') - W.infty) fun i => e (ε w i) - e (η w i) := by
  have := size_of_const W e (k := k + k') (c := -1) (C := 2) (y := fun i => ε w i - η w i)
    (fun i => by
      have := ((isIntegral_two_pow (k' * τ.N i)).mul (h.integral w i)).sub ((isIntegral_two_pow (k * τ.N i)).mul (g.integral w i))
      convert this using 1; ring) ?_
  · simpa only [map_sub, neg_smul, one_smul, ← sub_eq_add_neg] using this
  filter_upwards [h.close, g.close] with i a b u
  have c := (place_sub_le u _ _).trans (add_le_add (a w u) (b w u))
  rw [sub_sub_sub_cancel_right, Nat.cast_one] at c
  have d : Real.exp (-T * τ.N i) ≤ Real.exp (-1 * τ.N i) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg (by exact_mod_cast p)) (Nat.cast_nonneg _))
  linarith

theorem size_sum (g : Approx k 1 η) : W.Size (poles W k - W.infty) fun i => 1 - ∑ w, e (η w i) := by
  classical
  have := size_of_const W e (k := k) (c := -1) (C := Fintype.card (InfinitePlace K)) (y := fun i => 1 - ∑ w, η w i)
    (fun i => by
      rw [mul_sub, mul_one, Finset.mul_sum]
      exact (isIntegral_two_pow _).sub (IsIntegral.sum _ fun w _ => g.integral w i)) ?_
  · simpa only [map_sub, map_one, map_sum, neg_smul, one_smul, ← sub_eq_add_neg] using this
  filter_upwards [g.close] with i a u
  have c := (place_sum_le u Finset.univ _).trans (Finset.sum_le_sum fun w _ => a w u)
  rw [← place_neg, neg_sub]
  simpa using c

theorem mor_num {D : L.Div} {x} (h : W.Size D x) : (num W x).Mor 0 fun _ => D := Frame.mor_act _ (GaussianVarieties.Pascal.entries_smul h)

theorem poles_nonneg (k) : 0 ≤ poles W k := smul_div_nonneg (by positivity) (W.splitting.div_nonneg _)

theorem infty_inf_poles (k) : W.infty ⊓ poles W k = 0 := AllFields.infty_inf_of_le_prime (poles_nonneg W k) le_rfl

theorem poles_inf (k) {c : ℝ} {U : L.Div} (n : 0 ≤ U) (l : U ≤ W.infty) (p : 0 ≤ c) : poles W k ⊓ c • U = 0 := by
  refine le_antisymm (fun z => ?_) (le_inf (poles_nonneg W k) (smul_div_nonneg p n))
  change min ((poles W k).1 z) (c * U.1 z) ≤ 0
  by_cases q : (poles W k).1 z = 0
  · exact (min_le_left ..).trans q.le
  · have : U.1 z ≤ 0 := (l z).trans (AllFields.eq_zero_of_inf (infty_inf_poles W k) q).le
    exact (min_le_right ..).trans (mul_nonpos_of_nonneg_of_nonpos p this)

theorem ae_image_ideal {D : L.Div} (p : 0 ≤ D) : ∀ᵐ v : L.Place, rk (image v (Sheaf.ideal D)) = if 0 < order D v then 0 else 1 := by
  filter_upwards [ae_tail_zero (Sheaf.ideal D), law_ideal p] with v zero law
  by_cases h : 0 < order D v <;> simp [Places.tail, law, h, share] at zero ⊢ <;> [simpa using zero.symm; linarith]

structure Good (v : L.Place) : Prop where
  away (k : ℕ) : image v (Sheaf.ideal (poles W k)) = ⊤
  zero : image v (Sheaf.ideal W.infty) = ⊥

theorem ae_order_zero : ∀ᵐ v : L.Place, order (0 : L.Div) v = 0 := by simpa using order_smul (L := L) le_rfl le_rfl

theorem eq_top_of_rk {Ω : Lin} [Ranked Ω] {X : Ω.Sub Unit} (h : 1 ≤ rk X) : X = ⊤ := eq_of_le_of_rk_le le_top (by simpa using h)

theorem ae_good : ∀ᵐ v : L.Place, 0 < order W.infty v → Good W v := by
  filter_upwards [ae_image_ideal W.infty_nonneg, ae_all_iff.2 fun k => ae_image_ideal (poles_nonneg W k), ae_order_zero,
    ae_all_iff.2 fun k => order_inf W.infty_nonneg (poles_nonneg W k)] with v a b c d p
  refine ⟨fun k => eq_top_of_rk ?_, rk_eq_zero.1 (by rw [a, if_pos p])⟩
  have := d k
  rw [infty_inf_poles, c] at this
  rw [b, if_neg fun q => (lt_min p q).ne this]

def Onto {Ω : Lin} [Ranked Ω] (x : Spec L Ω) (u : L.Map Unit Unit) : Prop := (x u.graph).map .snd = ⊤

theorem zero_of_onto {Ω : Lin} [Ranked Ω] {x : Spec L Ω} {a b : L.Map Unit Unit} {f g} (p : HasValue x a f) (q : HasValue x b g)
    (z : HasValue x (a * b) 0) (t : Onto x b) : (x a.graph).map .snd = ⊥ := by
  have c := p.comp q
  refine bot_unique fun y m => ?_
  obtain ⟨s, m⟩ := Lin.Sub.mem_map_snd.1 m
  obtain ⟨r, n⟩ := Lin.Sub.mem_map_snd.1 (t.ge (Lin.Sub.mem_top (x := s)))
  have := DFunLike.congr_fun (z.unique c) r
  rw [Lin.Map.comp_apply, q.rel.1 n, p.rel.1 m] at this
  exact Lin.Sub.mem_bot.2 this.symm

theorem bot_ne_top' {Ω : Lin} [Ranked Ω] : (⊥ : Ω.Sub Unit) ≠ ⊤ := fun h => by simpa using congrArg rk h

variable {W} {v : L.Place}

theorem Good.value (o : Good W v) {x} (h : W.Size (poles W k) x) : ∃ f, HasValue (val v) (num W x) f :=
  GaussianVarieties.Pascal.exists_value (mor_num W h) (poles_nonneg W k) (o.away k)

theorem Good.value_zero (o : Good W v) {x} (h : W.Size (poles W k - W.infty) x) : HasValue (val v) (num W x) 0 :=
  GaussianVarieties.Pascal.hasValue_zero (mor_num W h) (poles_nonneg W k) W.infty_nonneg (o.away k) o.zero

theorem Good.unique (o : Good W v) (g : Approx k 1 η) {w w'} (a : Onto (val v) (num W fun i => e (η w i)))
    (b : Onto (val v) (num W fun i => e (η w' i))) : w = w' := by
  by_contra ne
  obtain ⟨f, p⟩ := o.value (size_self W e g w)
  obtain ⟨f', q⟩ := o.value (size_self W e g w')
  have s := size_mul W e g ne
  rw [Nat.cast_one, one_smul] at s
  have z := o.value_zero s
  rw [GaussianVarieties.Pascal.num_mul (size_self W e g w).adm (size_self W e g w').adm] at z
  exact bot_ne_top' ((zero_of_onto p q z b).symm.trans a)

theorem value_sum {α : Type} {x : α → τ → Qbar} (a : ∀ w, Adm (x w)) (z : ∀ w, HasValue (val v) (num W (x w)) 0) {y} (b : Adm y)
    (n : HasValue (val v) (num W y) 0) (s : Finset α) :
    Adm (fun i => y i + ∑ w ∈ s, x w i) ∧ HasValue (val v) (num W fun i => y i + ∑ w ∈ s, x w i) 0 := by
  induction s using Finset.cons_induction with
  | empty => simpa only [Finset.sum_empty, add_zero] using And.intro b n
  | cons w s _ ih =>
    simp only [Finset.sum_cons, add_left_comm (y _)]
    refine ⟨(a w).add ih.1, ?_⟩
    rw [GaussianVarieties.Pascal.num_add (a w) ih.1]
    simpa only [add_zero] using (z w).add ih.2

theorem Good.exists (o : Good W v) (g : Approx k 1 η) : ∃ w, Onto (val v) (num W fun i => e (η w i)) := by
  by_contra n
  have z (w) : HasValue (val v) (num W fun i => e (η w i)) 0 := GaussianVarieties.Pascal.hasValue_zero_iff.2
    ((GaussianVarieties.Pascal.eq_bot_or_top (Class.map _ (on_val v (Frame.on_scalar _ (size_self W e g w).adm)))).resolve_right fun t => n ⟨w, t⟩)
  have := (value_sum (fun w => (size_self W e g w).adm) z (size_sum W e g).adm (o.value_zero (size_sum W e g)) .univ).2
  simp only [sub_add_cancel, GaussianVarieties.Pascal.num_one] at this
  have u : HasValue (val v) (1 : L.Map Unit Unit) 1 := .one
  have t : Onto (val v) (1 : L.Map Unit Unit) := top_unique fun y _ => Lin.Sub.mem_map_snd.2 ⟨y, u.rel.2 (by simp)⟩
  exact bot_ne_top' ((GaussianVarieties.Pascal.hasValue_zero_iff.1 this).symm.trans t)

theorem Good.transfer (o : Good W v) (p : 0 < T) (h : Approx k T ε) (g : Approx k' 1 η) {w} (a : Onto (val v) (num W fun i => e (η w i))) :
    Onto (val v) (num W fun i => e (ε w i)) := by
  obtain ⟨f, q⟩ := o.value (size_self W e g w)
  have s := size_sub W e p h g w
  have := (o.value_zero s).add q
  rw [← GaussianVarieties.Pascal.num_add s.adm (size_self W e g w).adm, zero_add] at this
  simp only [sub_add_cancel] at this
  have t : val v (num W fun i => e (ε w i)).graph = val v (num W fun i => e (η w i)).graph := Eq.trans this (Eq.symm q)
  rw [Onto, t]; exact a

variable (W) in
open Classical in
def withInfty : PrimeDivisors L Nat.Primes where
  div p := if p = ⟨2, Nat.prime_two⟩ then W.infty else W.splitting.div p
  div_nonneg p := by split_ifs; exacts [W.infty_nonneg, W.splitting.div_nonneg p]
  divisorDegree_div p := by split_ifs; exacts [W.degree_infty, W.splitting.divisorDegree_div p]
  div_inf {p q} n := by
    split_ifs with a b b
    exacts [(n (a.trans b.symm)).elim, W.infty_inf_div q, (inf_comm ..).trans (W.infty_inf_div p), W.splitting.div_inf n]

theorem exists_onto [GaloisCurveConstruction.Saturated L] {u : L.Map Unit Unit} (b : Bdl u.graph) :
    ∃ U : L.Div, 0 ≤ U ∧ order U =ᵐ[volume] {v | Onto (val v) u}.indicator (order W.infty) := by
  have m := (GaloisCurveConstruction.parts_tail (withInfty W) ⟨2, Nat.prime_two⟩ ((Sheaf.sheaf u.graph).map .snd) (measurableSet_Iic (a := 0))).2
  have d : (withInfty W).div ⟨2, Nat.prime_two⟩ = W.infty := if_pos rfl
  have s : share ((Sheaf.sheaf u.graph).map .snd) ⁻¹' Set.Iic 0 = {v : L.Place | Onto (val v) u} := by
    ext v
    rw [Set.mem_preimage, Set.mem_Iic, share_map v _ b, sub_nonpos]
    exact ⟨fun h => eq_top_of_rk (by simpa using h), fun h : _ = ⊤ => by rw [h]; simp⟩
  rw [d, s] at m
  exact GaloisCurveConstruction.Saturated.out m

theorem exists_disjoint {α : Type} [Fintype α] {I : L.Div} (i : 0 ≤ I) {E : α → Set L.Place} {U : α → L.Div} (n : ∀ a, 0 ≤ U a)
    (o : ∀ a, order (U a) =ᵐ[volume] (E a).indicator (order I)) (u : ∀ᵐ v, 0 < order I v → ∃! a, v ∈ E a) :
    ∃ V : α → L.Div, (∀ a, 0 ≤ V a) ∧ (∀ a, V a ≤ I) ∧ (∀ a b, a ≠ b → V a ⊓ V b = 0) ∧ Same I (∑ a, V a) ∧
      ∀ a, ∀ᵐ v, 0 < order (V a) v → 0 < order I v ∧ v ∈ E a := by
  classical
  let A (a) := U a ⊓ I
  have A0 (a) : 0 ≤ A a := le_inf (n a) i
  let S (a) := ∑ b ∈ Finset.univ.erase a, A b
  have S0 (a) : 0 ≤ S a := Finset.sum_nonneg fun b _ => A0 b
  have AS {a b} (ne : a ≠ b) : A a ≤ S b := Finset.single_le_sum (f := A) (fun b _ => A0 b) (by simpa using ne)
  let V (a) := A a - A a ⊓ S a
  have V0 (a) : 0 ≤ V a := sub_nonneg.2 inf_le_left
  have oA : ∀ᵐ v, ∀ a, order (A a) v = (E a).indicator (order I) v := ae_all_iff.2 fun a => by
    filter_upwards [order_inf (n a) i, o a] with v p q
    rw [p, q, min_eq_left (Set.indicator_le_self' (fun v _ => order_nonneg I v) v)]
  have oV : ∀ᵐ v, ∀ a, order (V a) v = (E a).indicator (order I) v := ae_all_iff.2 fun a => by
    filter_upwards [oA, u, order_add (V0 a) (le_inf (A0 a) (S0 a)), order_inf (A0 a) (S0 a), Probe.ae_order_sum (Finset.univ.erase a) A0] with v p q r s t
    rw [sub_add_cancel, s] at r
    have z : min (order (A a) v) (order (S a) v) = 0 := by
      refine le_antisymm ?_ (le_min (order_nonneg ..) (order_nonneg ..))
      by_cases m : v ∈ E a
      · refine (min_le_right ..).trans (t.trans (Finset.sum_eq_zero fun b l => (p b).trans ?_)).le
        by_cases m' : v ∈ E b
        · rw [Set.indicator_of_mem m']
          by_contra c
          exact (Finset.mem_erase.1 l).1 ((q ((order_nonneg I v).lt_of_ne' c)).unique m' m)
        · exact Set.indicator_of_notMem m' _
      · exact (min_le_left ..).trans ((p a).trans (Set.indicator_of_notMem m _)).le
    rw [z, add_zero] at r
    exact r.symm.trans (p a)
  refine ⟨V, V0, fun a => (sub_le_self _ (le_inf (A0 a) (S0 a))).trans inf_le_right, fun a b ne => ?_, ?_, fun a => oV.mono fun v p q => ?_⟩
  · refine le_antisymm (fun z => ?_) (le_inf (V0 a) (V0 b))
    have x : (A a).1 z ≤ (S b).1 z := AS ne z
    have y : (A b).1 z ≤ (S a).1 z := AS ne.symm z
    change min ((A a).1 z - min ((A a).1 z) ((S a).1 z)) ((A b).1 z - min ((A b).1 z) ((S b).1 z)) ≤ 0
    obtain l | l := le_total ((A a).1 z) ((A b).1 z)
    · exact (min_le_left ..).trans (by rw [min_eq_left (l.trans y), sub_self])
    · exact (min_le_right ..).trans (by rw [min_eq_left (l.trans x), sub_self])
  · refine (same_iff i (Finset.sum_nonneg fun a _ => V0 a)).2 ?_
    filter_upwards [oV, u, Probe.ae_order_sum Finset.univ V0] with v p q r
    rw [r, Finset.sum_congr rfl fun a _ => p a]
    obtain z | z := (order_nonneg I v).eq_or_lt
    · simp [Set.indicator, ← z]
    · obtain ⟨a, m, t⟩ := q z
      rw [Finset.sum_eq_single a (fun b _ l => Set.indicator_of_notMem (fun m => l (t b m)) _) (by simp), Set.indicator_of_mem m]
  · rw [p a] at q
    have m := Set.mem_of_indicator_ne_zero q.ne'
    exact ⟨by rwa [Set.indicator_of_mem m] at q, m⟩

theorem lenAt_eq_zero {a b : L.Map Unit Unit} {D D' U : L.Div} (p : a.Mor 0 fun _ => D) (q : b.Mor 0 fun _ => D) (z : (a * b).Mor 0 fun _ => D' - U)
    (d : D ⊓ U = 0) (d' : D' ⊓ U = 0) (t : ∀ᵐ v, 0 < order U v → Onto (val v) b) : lenAt U .snd a.graph = 0 := by
  obtain ⟨n, u⟩ := le_inf_iff.1 d.ge
  obtain ⟨n', -⟩ := le_inf_iff.1 d'.ge
  rw [← mul_rk_map_red u]
  obtain c | c := (divisor_degree_nonneg u).eq_or_lt
  · rw [← c, zero_mul]
  have r : HasValue (red U) a _ := (redMap_eq (reduces_redMap (p.reduces d (fun _ => neg_nonpos.2 n) fun _ => le_rfl))).1
  have s : HasValue (red U) b _ := (redMap_eq (reduces_redMap (q.reduces d (fun _ => neg_nonpos.2 n) fun _ => le_rfl))).1
  have y : HasValue (red U) (a * b) 0 := (redMap_eq (g := 0) (z.reduces_zero d' (fun _ => neg_nonpos.2 n') (fun _ => le_rfl) ⟨u, c⟩)).1
  have l := integral_rk_le_lenAt .snd u b.graph
  have x : (fun v => order U v * rk ((val v b.graph).map .snd)) =ᵐ[volume] order U := t.mono fun v t => by
    obtain h | h := (order_nonneg U v).eq_or_lt
    · simp [← h]
    · have : _ = ⊤ := t h
      simp [this]
  rw [integral_congr_ae x, integral_order u, ← mul_rk_map_red u] at l
  rw [zero_of_onto r s y (eq_top_of_rk ((le_mul_iff_one_le_right c).1 l)), rk_bot, mul_zero]

theorem mor_sum {α : Type} {u : L.Map Unit Unit} {D : L.Div} {V : α → L.Div} {c : ℝ} (h : u.Mor 0 fun _ => D) (d : ∀ a b, a ≠ b → V a ⊓ V b = 0)
    (s : Finset α) (m : ∀ a ∈ s, u.Mor 0 fun _ => D - c • V a) : u.Mor 0 fun _ => D - c • ∑ a ∈ s, V a := by
  induction s using Finset.cons_induction with
  | empty => rwa [Finset.sum_empty, smul_zero, sub_zero]
  | cons a s n ih =>
    refine (mor_inf (m a (Finset.mem_cons_self ..)) (ih fun b l => m b (Finset.mem_cons_of_mem l))).mono (fun _ => le_rfl) fun _ z => ?_
    rw [Finset.sum_cons]
    change min (D.1 z - c * (V a).1 z) (D.1 z - c * (∑ a ∈ s, V a).1 z) ≤ D.1 z - c * ((V a).1 z + (∑ a ∈ s, V a).1 z)
    by_cases q : (V a).1 z = 0
    · rw [q, zero_add]; exact min_le_right ..
    · have : (∑ a ∈ s, V a).1 z = 0 := by
        simpa using Finset.sum_eq_zero (s := s) fun b l => AllFields.eq_zero_of_inf (d b a fun r => n (r ▸ l)) q
      rw [this, add_zero]; exact min_le_left ..

end InfiniteParts
open InfiniteParts

theorem exists_parts [GaloisCurveConstruction.Saturated L] : ∃ V, Parts W e V := by
  classical
  obtain ⟨k', η, g⟩ := exists_approx (τ := τ) (K := K) 1
  choose U n o using fun w => exists_onto (W := W) (mor_num W (size_self W e g w)).bundle_graph₃
  obtain ⟨V, V0, le, inf, same, on⟩ := exists_disjoint W.infty_nonneg n o
    ((ae_good W).mono fun v h p => existsUnique_of_exists_of_unique ((h p).exists e g) fun _ _ => (h p).unique e g)
  refine ⟨V, V0, le, inf _ _, same, fun {k T ε} p h w => ?_⟩
  have m (w) := mor_num W (size_self W e h w)
  refine mor_sum (m w) inf _ fun w' l => ?_
  have T0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have z := mor_num W (size_mul W e h (Finset.mem_erase.1 l).1.symm)
  rw [GaussianVarieties.Pascal.num_mul (size_self W e h w).adm (size_self W e h w').adm] at z
  refine mor_sub (m w) (poles_nonneg W k) (smul_div_nonneg T0 (V0 w')) (poles_inf W k (V0 w') (le w') T0) (lenAt_eq_zero (m w) (m w')
    (z.mono (fun _ => le_rfl) fun _ => sub_le_sub_left (fun y => mul_le_mul_of_nonneg_left (le w' y) T0) _)
    (poles_inf W k (V0 w') (le w') T0) (poles_inf W _ (V0 w') (le w') T0) ?_)
  filter_upwards [ae_good W, on w', order_smul (V0 w') T0] with v a b c d
  rw [c] at d
  have := b ((mul_pos_iff_of_pos_left (Nat.cast_pos.2 p)).1 d)
  exact (a this.1).transfer e p h g this.2

end AbelianMotives.BaseExistence₄

import Gln.GaussianModel.RankTwo.BaseField.RayClass.Codes
import Gln.GaussianModel.MaassForms.TwoLegs.Square.ArtinThetaCodes

noncomputable section
namespace RayClassTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Filter Topology MeasureTheory
open GaussianFoundations.Ideles (Place pnorm DegOne primeClass Onto flow toFlow)
open Maass.Legs hiding Splits
variable {L : Lin} [World L] {F : Type} [Field F] [NumberField F] {Θ : Integers.Theta L} {Y Z : Flow} {div : Place F → L.Div} {n : ℕ}

structure LieCode (div : Place F → L.Div) (q : Onto F Y) (A : Y → L.Sub Unit) : Prop where
  lie : Y.Lie
  ker (c) : q.map c = 1 → c ∈ Ideles.U F 1
  code : Square.IsThetaCode div fun c => A (q.map c)
  uniformContinuous : UniformContinuous A
  faithful : Faithful A

theorem IdeleCode.isThetaCode (C : IdeleCode div n) : Square.IsThetaCode div C.A := by
  refine ⟨fun ε e => ⟨_, C.isTheta.uniform ε e, fun c _ h => h c⟩, fun ε e => C.isTheta.ht_le.imp fun _ h c => ⟨_, C.isTheta.bdl c, by simpa using e.le, h c⟩,
    fun ε e => ?_⟩
  obtain ⟨K, k⟩ := C.isTheta.congruent
  obtain ⟨h, p, l⟩ := exists_pos_mul_lt e K
  refine ⟨h * Module.finrank ℚ F, mul_pos p (mod_cast Module.finrank_pos), (k h p).mono fun 𝔭 k c j => le_trans (le_of_eq ?_) ((k c j).trans l.le)⟩
  rw [C.div_eq, smul_smul]; congr 2; ring

theorem IdeleCode.lieCode (C : IdeleCode div n) {q : Onto F Y} {A} (lie : Y.Lie) (u : UniformContinuous A) (f : Faithful A) (e : ∀ z, A (q.map z) = C.A z) :
    LieCode div q A :=
  ⟨lie, fun c h => Ideles.U_le (one_dvd n) (C.faithful c fun z => by simp [← e, h]), by simpa only [e] using C.isThetaCode, u, f⟩

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}

theorem likely_of_small {Q : PrimePlace L → Prop}
    (h : ∀ δ > 0, ∃ S : _ → Set L.Place, (∀ᶠ p in cofinite, placesOver D p (S p) ≤ .ofReal δ) ∧ ∀ᶠ x in likely D, x.2 ∉ S x.1 → Q x) : ∀ᶠ x in likely D, Q x := by
  refine likely_iff.2 (ENNReal.tendsto_nhds_zero.2 fun ε e => ?_)
  obtain ⟨δ, -, d, l⟩ := ENNReal.lt_iff_exists_real_btwn.1 (ENNReal.half_pos e.ne')
  obtain ⟨S, small, k⟩ := h δ (by simpa using d)
  filter_upwards [small, (likely_iff.1 k).eventually_le_const (ENNReal.half_pos e.ne')] with p a b
  exact (measure_mono fun v n => by by_cases m : v ∈ S p <;> simp_all).trans ((measure_union_le ..).trans ((add_le_add (a.trans l.le) b).trans_eq ε.add_halves))

namespace LieCode
variable {q : Onto F Y} {A : Y → L.Sub Unit} (C : LieCode div q A) (f : Factors Θ.primes div)
include C f

theorem exists_isCode : ∃ θ : Classes Θ.primes Y, (∀ 𝔭, Square.selecting Θ.primes div 𝔭 ⊆ θ.given) ∧ θ.IsCode A := by
  obtain ⟨θ, cls, code⟩ := Square.exists_classes f
  refine ⟨{ θ with
    cls x := q.map ((toFlow F).symm (θ.cls x))
    measurable := ((map_continuous q.map).comp (map_continuous (toFlow F).symm)).measurable.comp θ.measurable
    pos_cls x := by simpa using θ.pos_cls x }, fun 𝔭 x h => (cls 𝔭 x h).1, C.uniformContinuous, fun ε e => ?_, fun ε e => ?_⟩
  · simpa [q.surjective.forall, Flow.exp] using C.code.cheap ε e
  refine ((code _ C.code).crosses ε e).imp fun h k => ⟨k.1, q.surjective.forall.2 fun c => ?_⟩
  simpa [Flow.exp] using k.2 (toFlow F c)

variable [HasCopies L] (N : Cover Θ Z) (m : ∀ y, N.field (A y))

@[simps] def family : Square.Family div Unit N := ⟨fun _ c => A (q.map c), fun _ => C.code, fun _ _ => m _, f⟩

theorem isOpen : IsOpen (group N m : Set Z) := (C.exists_isCode f).elim fun _ h => (group_spec N m h.2).1

include m

theorem surjective (w) : ∃ u, Y.pos w = Z.pos u ∧ ∀ y, N.act u (A y) = A (y * w) := by
  obtain ⟨c, rfl⟩ := q.surjective w
  exact ((C.family f N m).surjective c).imp fun u h => ⟨by simpa using h.1.symm, q.surjective.forall.2 fun d => by simpa using h.2 () d⟩

theorem frobenius : ∀ᶠ x in likely Θ.primes, ∀ 𝔭, Selects Θ.primes div x.1 x.2 𝔭 → ∀ u ∈ N.act.periods x.2, Z.pos u = Real.log (pnorm 𝔭) →
    ∀ y, N.act u (A y) = A (y * q.map (primeClass 𝔭)) := by
  have := q.isMulCommutative
  have c := C.uniformContinuous.continuous
  choose z pz hz using C.surjective f N m
  have near y {ε} (e : 0 < ε) : ∀ᶠ x in likely Θ.primes, ∀ u ∈ N.act.periods x.2, ∀ c, Z.pos u = Ideles.pos c →
      dist (N.act u (A y)) (A (y * q.map c)) < dist (val x.2 (A (y * q.map c))) (val x.2 (A y)) + ε := by
    obtain ⟨d, rfl⟩ := q.surjective y; simpa using (C.family f N m).dist_period () d e
  have mem : ∀ᶠ x in likely Θ.primes, ∀ 𝔭, Selects Θ.primes div x.1 x.2 𝔭 → ∀ u ∈ N.act.periods x.2, Z.pos u = Real.log (pnorm 𝔭) → u ∈ group N m := by
    obtain ⟨I, ε, e, test⟩ := Square.exists_finset_forall_le_imp_mem Z.isCompact_ker (C.isOpen f N m) (fun d g => dist (N.act g (A (q.map d))) (A (q.map d)))
      (fun y => (N.act.continuous (m _)).dist continuous_const) fun g z k => ⟨1, by simpa [eq_comm] using z, by simpa [q.surjective.forall] using k⟩
    filter_upwards [I.eventually_all.2 fun d _ => (near (q.map d) (half_pos e)).and (C.code.likely f d (half_pos e))] with x k 𝔭 s u per p
    refine ((group N m).mul_mem_cancel_right (inv_mem ⟨_, pz (q.map (primeClass 𝔭)), hz _⟩)).1 (test _ (by simp [p, ← pz]) fun d i => ?_)
    rw [← (N.act (z (q.map (primeClass 𝔭)))).dist_eq (N.act.mem _ (m _)) (m _), N.act.apply_apply _ _ (m _), inv_mul_cancel_right, hz]
    linarith [(k d i).1 u per (primeClass 𝔭) (by simp [p]), map_mul q.map .. ▸ (k d i).2 𝔭 s]
  obtain ⟨O, o, lie⟩ := C.lie
  obtain ⟨ρ, pρ, ball⟩ := Metric.mem_nhds_iff.1 o
  obtain ⟨_, ε, e, test⟩ := Square.exists_finset_forall_le_imp_mem Y.isCompact_ker (Metric.isOpen_ball (x := 1) (ε := ρ / 2)) (fun (_ : Unit) w => dist (A w) (A 1))
    (fun _ => c.dist continuous_const) fun w p k => by
      simpa [C.faithful w p fun y => by rw [mul_comm', ← hz, dist_le_zero.1 (k ()), hz, one_mul]] using pρ
  refine likely_of_small fun δ d => ?_
  have : 0 < Module.finrank ℚ F := Module.finrank_pos
  obtain ⟨t, pt, cong⟩ := C.code.congruent (δ / Module.finrank ℚ F / 4 * (ε / 2)) (by positivity)
  let B p 𝔭 (j : ℕ) := {v | Selects Θ.primes div p v 𝔭 ∧ ε / 2 ≤ dist (val v (A (q.map (1 * primeClass 𝔭 ^ j)))) (val v (A (q.map 1)))}
  refine ⟨fun p => ⋃ 𝔭 ∈ primesAbove F p, {v | ∃ d, ∀ j, v ∈ B p 𝔭 j ∨ v ∈ B p 𝔭 (d + j)}, ?_, ?_⟩
  · filter_upwards [Square.eventually_union f, eventually_primesAbove.2 cong] with p un cong
    exact un _ _ fun 𝔭 a => (Square.measure_difference_le fun j => (f.markov_val _ _ (mul_pos pt (Real.exp_pos _)) (half_pos e) p 𝔭).trans
      (ENNReal.ofReal_le_ofReal ((div_le_iff₀ (half_pos e)).2 (cong 𝔭 a 1 j)))).trans (by rw [ENNReal.ofReal_div_of_pos four_pos]; simp [ENNReal.mul_div_le])
  filter_upwards [mem, near 1 (half_pos e)] with x mem near good 𝔭 s u per p
  obtain ⟨w, pw, act⟩ := mem 𝔭 s u per p
  obtain ⟨w, rfl⟩ := mul_right_surjective (q.map (primeClass 𝔭)) w
  have pow (j : ℕ) : N.act (u ^ j) (A 1) = A ((w * q.map (primeClass 𝔭)) ^ j) := by
    induction j with
    | zero => simpa using N.act.one_apply (m 1)
    | succ j h => rw [pow_succ, N.act.mul_apply _ _ (m 1), h, act, pow_succ]
  have small j (h : x.2 ∉ B x.1 𝔭 j) : dist (w ^ j) 1 < ρ / 2 := test (w ^ j) (by simp [p] at pw; simp [pw]) fun _ _ => by
    have := near _ ((Square.periodGroup N _).pow_mem per j) (primeClass 𝔭 ^ j) (by simp [p])
    rw [← (N.act (z (q.map (primeClass 𝔭) ^ j))).dist_eq (m _) (m _)]
    simp only [B, Set.mem_ofPred_eq, s, true_and, not_le, hz, pow, one_mul, map_one, map_pow, Commute.mul_pow (mul_comm' w _)] at this h ⊢
    linarith
  have all (d : ℕ) : dist (w ^ d) 1 < ρ := by
    obtain ⟨j, a, b⟩ : ∃ j, x.2 ∉ B x.1 𝔭 j ∧ x.2 ∉ B x.1 𝔭 (d + j) := by
      by_contra! h; exact good (Set.mem_biUnion s.mem ⟨d, fun j => or_iff_not_imp_left.2 (h j)⟩)
    rw [← dist_mul_right _ _ (w ^ j), ← pow_add, one_mul]
    exact (dist_triangle_right _ _ 1).trans_lt (by linarith [small _ a, small _ b])
  obtain rfl : w = 1 := Subgroup.zpowers_eq_bot.1 <| lie _ <| by
    rintro _ ⟨k, rfl⟩
    refine ball ?_
    obtain ⟨d, rfl | rfl⟩ := k.eq_nat_or_neg
    · simpa using all d
    · simpa using (dist_inv_inv ..).trans_lt (all d)
  simpa using act

end LieCode
end RayClassTheory

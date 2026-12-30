import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FirstMoment.SquareTest

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Near

open FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves Fibres MvPolynomial
open Grand.Limit (Divisors)

variable {P : Type} [Divisors P] {d e k m : ℕ} [NeZero d] {T : Sheaves P} {χ : T.Ob → ℝ} {H : (convex P).Convex}

def Stops (k : ℕ) (χ : T.Ob → ℝ) : Prop := T.Additive (fun _ => True) χ ∧ ∀ θ, IsHomogeneous θ k → T.op θ χ = 0

theorem stops (real : IsTrue d T) {a} (t : T.IsTest (fun _ => True) a χ) : Stops (d + 1) χ := ⟨t.1, fun θ h => funext fun M => by
  classical
  refine thick_top.mem_null.1 (θ.as_sum ▸ Ideal.sum_mem _ fun s i => ?_) t trivial
  rw [monomial_eq, show (s.prod fun n e => X n ^ e) = (s.toMultiset.toList.map (X (R := ℝ))).prod by
    rw [Multiset.prod_map_toList, Finset.prod_multiset_map_count]; simp [Finsupp.prod]]
  refine Ideal.mul_mem_left _ _ ?_
  by_cases! all : ∀ u ∈ s.toMultiset.toList, u ∈ T.Div
  · exact prod_null real all (by simpa [Finsupp.weight_apply] using! h (mem_support_iff.1 i))
  obtain ⟨u, i, out⟩ := all
  exact Ideal.mem_of_dvd _ (List.dvd_prod (List.mem_map_of_mem i)) (thick_top.mem_null.2 fun _ _ _ _ _ => by simp [op_X, Sheaves.log, Sheaves.shift, out])⟩

namespace Stops

omit [Divisors P] in
theorem op {θ} (h : Stops (k + e) χ) (g : IsHomogeneous θ e) : Stops k (T.op θ χ) := ⟨thick_top.additive_op h.1 _, fun _ a => (op_mul ..).symm.trans (h.2 _ (a.mul g))⟩

omit [Divisors P] in
theorem act (h : Stops k χ) (x) : Stops k (T.act x χ) := ⟨thick_top.additive_act h.1 _, fun θ a =>
  (congr($((Commute.all _ x).map T.act) χ) : _ = T.act x (T.op θ χ)).trans (by rw [h.2 θ a, map_zero])⟩

omit [Divisors P] in
theorem twist_eq {u} (add : T.Additive (fun _ => True) χ) (m : u ∈ T.Div) (z : T.op (X (-u)) χ = 0) : T.act (1 - T.shift u) χ = 0 := funext fun M => by
  simpa only [T.twist_zero] using! todd_cancel (M := M) (c := 0) (thick_top.additive_act add (1 - T.shift u)) (neg_mem m) (fun g _ => by
    rw [op_X, Sheaves.log, neg_neg, mul_comm, map_mul] at z; exact congrFun z _) 0 (zero_mem _)

omit [Divisors P] in
theorem affine (h : Stops 2 χ) {u v} (a : u ∈ T.Div) (b : v ∈ T.Div) (M) : χ (T.twist u M) - χ (T.twist v (T.twist u M)) = χ M - χ (T.twist v M) := by
  have := congrFun (twist_eq (h.act (1 - T.shift v)).1 a ((congr($((Commute.all _ (1 - T.shift v)).map T.act) χ) : _ = T.act _ (T.op (X (-u)) χ)).trans
    (have k := h.op (k := 1) (isHomogeneous_X ℝ (-u)); twist_eq k.1 b (k.2 _ (isHomogeneous_X ..))))) M
  simp [act_shift a, act_shift b] at this; linarith

variable (real : IsTrue d T) (div : T.Div = Deg H)
include real div

theorem lift {ζ : Exact.Class P} (h : Stops (k + (m + 1)) χ) (valid : ζ.IsValid m) (D) : Stops k (after H (hilbertTest H d ζ D) χ) :=
  ⟨((agrees_hilbertTest d ζ D).isLimit div real.const_eq h.1).1, fun θ a => (after_op div ..).symm.trans (funext fun M => hilbertTest_eq div real.const_eq <| by
    simp only [← op_mul, fun j => h.2 _ (mul_comm θ _ ▸ a.mul (valid.homogeneous D j))]; exact tendsto_const_nhds)⟩

theorem lifts (V) {l : List (Exact.Class P × (P → ℝ))} (valid : ∀ x ∈ l, x.1.IsValid m) (h : Stops (k + l.length * (m + 1)) χ) :
    ∃ t, Stops k t ∧ ∀ M, Fibres.lifts V d H l (hilbertOf H χ M) = hilbertOf H t M := by
  induction l generalizing k with
  | nil => exact ⟨χ, by simpa using h, fun _ => rfl⟩
  | cons x l i =>
    obtain ⟨t, s, e⟩ := i (k := k + (m + 1)) (List.forall_mem_cons.1 valid).2 (by convert h using 1; simp; ring)
    exact ⟨_, s.lift real div (valid x (.head _)) _, fun M => by rw [lifts_cons, e, lifted_eq div]⟩

end Stops

theorem test_twist {n} [Grand.HasField n] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Grand.Fld n))] [NeZero n] {X : Summit.Model P d} (big : X.IsBig H) (K : FactorListData P n) {s}
    {ζ ζ' : Exact.Class P} (a : ζ.IsValid m) (b : ζ'.IsValid m) (valid : ∀ x ∈ K.factors, (x.ζ s).IsValid m) (dim : d = K.spare.length + 2 + (K.factors.length + 2) * (m + 1)) (D U U' R g) :
    letI f g := K.test d s D H (lifted (hilbertTest H d ζ U) (lifted (hilbertTest H d ζ' U') (cut (Near.volume X H) g R)))
    f g = f 0 := by
  obtain ⟨T, χ, O, real, div, top, e⟩ : ∃ (T : Sheaves P) (χ : _) (O : T.Ob), IsTrue d T ∧ T.Div = Deg H ∧ Stops (d + 1) χ ∧ hilbertOf H χ O = Near.volume X H :=
    let ⟨Y, O, e⟩ := exists_volume X.self big; ⟨_, _, O, isTrue_theory H Y, div_theory H Y, stops (isTrue_theory H Y) (Cox.isTest_chi _ _ _), e⟩
  rw [show d + 1 = 2 + ((K.spare.map (Real.exp s • ·)).length + 1) + (K.classes s).length * (m + 1) + (m + 1) + (m + 1) by simp [dim, FactorListData.classes]; ring] at top
  obtain ⟨t, k, eq⟩ := ((top.lift real div b U').lift real div a U).lifts real div (K.V s) (List.forall_mem_map.2 valid)
  have pts (l : List (P → ℝ)) : (points l).IsHomogeneous l.length := l.rec (isHomogeneous_one ..) fun υ l i => by
    rw [List.length_cons, add_comm]; exact (isHomogeneous_X ℝ (υ ⊔ 0)).mul i
  obtain ⟨f, low, eq⟩ : ∃ f, Stops 2 f ∧ ∀ M, K.test d s D H (lifted (hilbertTest H d ζ U) (lifted (hilbertTest H d ζ' U') (hilbertOf H χ M))) = Real.exp (-s) ^ K.lines.length * f M :=
    ⟨_, k.op ((pts _).mul (isHomogeneous_X ..)), fun M => by
      rw [lifted_eq div, lifted_eq div]
      exact congrArg (_ * ·) (congr(derive H $(real.const_eq.symm) _ $(eq M) 0).trans ((congrFun (derive_eq div _ t M) 0).trans (congrArg _ (T.twist_zero _))))⟩
  have split (g : Deg H) : cut (Near.volume X H) g R = hilbertOf H χ (T.twist g O) - hilbertOf H χ (T.twist ↑(-R) (T.twist g O)) := by
    rw [coe_cut, ← e]; ext u; simp only [Pi.sub_apply, hilbertOf, ← fun a b : Deg H => T.twist_add (div.ge a.2) (div.ge b.2), ← Submodule.coe_add]; congr 4; abel
  simp only [split, map_sub, eq, ← mul_sub, fun g : Deg H => low.affine (div.ge g.2) (div.ge (-R).2)]

end FormsAsCovers.Summit.Near

import Gln.GaussianModel.QuaternionForms.Zeros.Limit.IncreasingLimit

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace Variety
open Zeros

variable {B R ι J : Type} [NRing B] [NRing R] [Fintype ι] {Z : Variety B R ι} {y : Pt B} {l u l' u' h : Pt R → ℝ≥0∞} {a b : R}

variable (R) in
theorem _root_.QuaternionForms.Zeros.exists_transcendental₂ [k : HasConst R] : ∃ γ : R, IsUnit γ ∧ ∀ (g : 𝔖) {a b : R} (x : Pt R), Commute a b → a ⫫ g • γ →
    b ⫫ g • γ → x.len (a + b * g • γ) ≤ x.len a ∧ x.len (a + b * g • γ) ≤ x.len b := by
  obtain ⟨k, _, c, s⟩ := k.out
  obtain ⟨γ, gen⟩ := s.exists_generic countable_empty
  refine ⟨c γ, gen.isUnit.map c, fun g a b x m p q => ?_⟩
  have o : (fun i : Bool => x.hom (if i then a else b)) ⫫ g • c γ := pi_apart.2 fun _ => by apart
  obtain ⟨τ, t, one, base, var⟩ := ScalarPolynomialRing.exists_act x.hom.toAct _ (by simp) (by simp [m.map x.hom, m.symm.map x.hom])
    (fun _ i _ h => (x.hom.apart (h.symm.apply i).symm).comm) NHom.toAct_apart o
  have : τ.Unital := ⟨by simpa using one⟩
  have row (z : Pt (ScalarPolynomialRing Bool R)) := (((gen.smul g).map ScalarPolynomialRing.C).of_hull (B := {.X true, .X false})
    (by simp [insert_subset_iff, scalar_mem_swapHull])).isRow_point z.hom
  simp only [NHom.comp_apply, map_smul c] at row
  have e := τ.len_apply (a := .X true + .X false * ScalarPolynomialRing.C (g • c γ)) (add_apart ScalarPolynomialRing.X_apart (mul_apart ScalarPolynomialRing.X_apart (by apart)))
  rw [map_add, map_mul, base.apply_hom (by apart) (by apart), var, var, NHom.coe_toAct, ← map_mul, ← map_add, Pt.len_hom] at e
  have f i := τ.len_apply (ScalarPolynomialRing.X_apart (i := i))
  simp only [var, Pt.len_hom] at f
  exact ⟨e.trans_le ((lintegral_mono fun z => by simpa only [Pt.len_hom] using (row z).left.len_le).trans (f true).ge),
    e.trans_le ((lintegral_mono fun z => by simpa only [Pt.len_hom] using (row z).right.len_le).trans (f false).ge)⟩

variable (Z y l u b) in
structure Between : Prop where
  below : ∃ a, Z.Divides y a b ∧ ∀ x ∈ Z.space y, l x ≤ x.len a
  above : ∃ a, Z.Divides y b a ∧ ∀ x ∈ Z.space y, x.len a ≤ u x
  le_v : ∀ x ∈ Z.space y, (l x : EReal) ≤ v (x b)
  len_le : ∀ x ∈ Z.space y, x.len b ≤ u x

namespace Between

theorem mono (h : Z.Between y l u b) (p : ∀ x, l' x ≤ l x) (q : ∀ x, u x ≤ u' x) : Z.Between y l' u' b :=
  ⟨h.below.imp fun _ k => ⟨k.1, fun x m => (p x).trans (k.2 x m)⟩, h.above.imp fun _ k => ⟨k.1, fun x m => (k.2 x m).trans (q x)⟩,
    fun x m => (EReal.coe_ennreal_le_coe_ennreal_iff.2 (p x)).trans (h.le_v x m), fun x m => (h.len_le x m).trans (q x)⟩

theorem smul (h : Z.Between y l u b) (g : 𝔖) : Z.Between y l u (g • b) :=
  ⟨h.below.imp fun _ k => ⟨by simpa using k.1.smul 1 g, k.2⟩, h.above.imp fun _ k => ⟨by simpa using k.1.smul g 1, k.2⟩,
    by simpa using h.le_v, by simpa using h.len_le⟩

theorem fresh (h : Z.Between y l u b) (f n) : Z.Between y l u (fresh f n b) := h.smul _

theorem unit (h : IsUnit b) : Z.Between y 0 0 b :=
  ⟨⟨1, .of_isUnit isUnit_one, by simp⟩, ⟨1, .of_isUnit h, by simp⟩, by simp, fun x _ => ((x.len_hom b).symm.trans (𝒪.len_eq_zero.2 (h.map _))).le⟩

theorem mul (h : Z.Between y l u a) (k : Z.Between y l' u' b) (p : a ⫫ b) : Z.Between y (fun x => l x + l' x) (fun x => u x + u' x) (a * b) := by
  obtain ⟨⟨c, d₁, e₁⟩, ⟨d, d₂, e₂⟩, h₁, h₂⟩ := h
  obtain ⟨⟨c', d₃, e₃⟩, ⟨d', d₄, e₄⟩, k₁, k₂⟩ := k
  obtain ⟨g, q⟩ := exists_apart_copy c' c
  obtain ⟨g', q'⟩ := exists_apart_copy d' d
  exact ⟨⟨_, d₁.mul (by simpa using d₃.smul g 1) q.symm p, fun x m => by simpa using add_le_add (e₁ x m) (e₃ x m)⟩,
    ⟨_, d₂.mul (by simpa using d₄.smul 1 g') p q'.symm, fun x m => by simpa using add_le_add (e₂ x m) (e₄ x m)⟩,
    fun x m => by simpa using (add_le_add (h₁ x m) (k₁ x m)).trans (v_add_v_le ..), fun x m => by simpa using add_le_add (h₂ x m) (k₂ x m)⟩

theorem isPow (h : Z.Between y l u a) {N : ℕ} (p : IsPow a N b) : Z.Between y (fun x => N * l x) (fun x => N * u x) b := by
  induction p with
  | zero => exact (unit isUnit_one).mono (by simp) (by simp)
  | succ g _ q k => simpa [add_mul] using k.mul (h.smul g) q

end Between

theorem exists_between_alg [k : y.IsAnchored] {s s' : ℝ≥0} (p : s < s') :
    ∃ ϖ : B, (∃ ε > (0 : ℝ), ε ≤ v (y ϖ)) ∧ Z.Between y (fun _ => s) (fun _ => s') (Z.alg ϖ) := by
  obtain ⟨r, p, q⟩ := exists_between p
  obtain ⟨r', q, o⟩ := exists_between q
  obtain ⟨a, wa⟩ := k.out s r s.2 p
  obtain ⟨b, wb⟩ := k.out r r' r.2 q
  obtain ⟨c, wc⟩ := k.out r' s' r'.2 o
  have up {a s s'} (w : ∀ z ∈ ({y} : Set (Pt B)), Within s s' (z a)) {x} (m : x ∈ Z.space y) := (Pt.within_comap _ x).1 (w _ m.1)
  exact ⟨b, ⟨r, s.2.trans_lt p, (wb y rfl).le⟩,
    ⟨_, .alg (wa y rfl) (wb y rfl).le, fun x m => by simpa using le_len (up wa m).le⟩,
    ⟨_, .alg (wb y rfl) (wc y rfl).le, fun x m => by simpa using (up wc m).len_le⟩,
    fun x m => le_v_of_le (r := s) (up wb m).le p.le, fun x m => by simpa using ((up wb m).mono le_rfl (NNReal.coe_le_coe.2 o.le)).len_le⟩

theorem IsDivisor.between {b} (d : Z.IsDivisor y b) (k) : Z.Between y (·.len (b (2 * k))) (·.len (b (2 * (k + 1)))) (b (2 * k + 1)) :=
  ⟨⟨_, d.divides _, fun _ _ => le_rfl⟩, ⟨_, d.divides _, fun _ _ => le_rfl⟩,
    fun x m => EReal.ge_of_forall_gt_iff_ge.1 fun r p => (d.precedes _ x m).le_v (by simp) (by simpa using EReal.toENNReal_le_toENNReal p.le),
    fun x m => (d.precedes _ x m).len_le⟩

theorem IsDivisor.rises {b} (d : Z.IsDivisor y b) : Rises (Z.space y) (fun k x => x.len (b (2 * k))) fun x => ⨆ k, x.len (b k) := fun x m =>
  have o := monotone_nat_of_le_succ (f := fun k => x.len (b k)) fun k => (d.precedes k x m).len_le
  ⟨fun _ _ _ => o (by omega), le_antisymm (iSup_comp_le (fun k => x.len (b k)) _) (iSup_mono fun _ => o (by omega))⟩

theorem Coord.exists_ladder (c : Z.Coord y h) : ∃ l, Rises (Z.space y) l h ∧ ∀ k, LowerSemicontinuous (l k) ∧
    ∀ᶠ N : ℕ in atTop, ∃ b, Z.Between y (fun x => N * l k x) (fun x => N * l (k + 1) x) b := by
  induction c with
  | divisor d => exact ⟨_, d.rises, fun k => ⟨Pt.lowerSemicontinuous_len _, .of_forall fun N => ⟨_, (d.between k).isPow (isPow_tensorPower default N _)⟩⟩⟩
  | congr _ e a => exact a.imp fun _ k => ⟨k.1.congr e, k.2⟩
  | add _ _ a b =>
    obtain ⟨l, r, a⟩ := a
    obtain ⟨l', r', b⟩ := b
    refine ⟨_, r.add r', fun k => ⟨(a k).1.add (b k).1, ?_⟩⟩
    filter_upwards [(a k).2, (b k).2] with N ⟨c, p⟩ ⟨d, q⟩
    exact ⟨_, by simpa only [mul_add] using (p.fresh default 0).mul (q.fresh default 1) (by apart)⟩
  | const_mul _ c a =>
    obtain rfl | p := eq_zero_or_pos c
    · exact ⟨fun _ _ => 0, by simpa using Rises.const, fun _ => ⟨lowerSemicontinuous_const,
        .of_forall fun _ => ⟨1, (Between.unit isUnit_one).mono (by simp) (by simp)⟩⟩⟩
    obtain ⟨l, r, a⟩ := a
    obtain ⟨s, m, i, t⟩ := exists_seq_strictMono_tendsto' p
    refine ⟨_, r.mul m.monotone t p.ne', fun k => ⟨(ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp_lowerSemicontinuous (a k).1
      fun _ _ l => mul_le_mul_right l _, ?_⟩⟩
    have grow {c : ℝ} (p : 0 < c) := tendsto_natCast_atTop_atTop.atTop_mul_const p
    filter_upwards [(tendsto_nat_ceil_atTop.comp (grow (c := s k) (i k).1)).eventually (a k).2,
      (grow (sub_pos.2 (NNReal.coe_lt_coe.2 (m k.lt_succ_self)))).eventually_ge_atTop 1] with N ⟨b, q⟩ o
    refine ⟨b, q.mono (fun x => ?_) fun x => ?_⟩ <;> rw [← mul_assoc] <;> gcongr <;>
      simp only [comp_apply, ← ENNReal.coe_natCast, ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] <;> push_cast
    · exact Nat.le_ceil _
    · linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ N * s k by positivity)]

theorem exists_monomials [Fintype J] [DecidableEq J] (j₀ : J) {i m} {ϖ : B} {b : J → R} {L U : J → Pt R → ℝ≥0∞} (p : Z.Param i m a)
    (first : Z.Between y l u a) (pos : ∃ ε > (0 : ℝ), ε ≤ v (y ϖ)) (const : Z.Between y l' u' (Z.alg ϖ)) (rest : ∀ j, Z.Between y (L j) (U j) (b j)) :
    ∃ β : J → R, Z.Monic {y} i m (∑ j, β j) ∧ (∀ j k, Commute (β j) (β k)) ∧ (∀ (x : Pt R) j, x.len (∑ j, β j) ≤ x.len (β j)) ∧
      Z.Between y l u (β j₀) ∧ ∀ j ≠ j₀, Z.Between y (fun x => l' x + L j x) (fun x => u' x + U j x) (β j) := by
  have := Z.hasConst
  obtain ⟨γ, unit, gen⟩ := exists_transcendental₂ R
  obtain ⟨n, inj⟩ := Countable.exists_injective_nat J
  have f : Frame := default
  obtain ⟨t, e⟩ : ∃ t : J → R, ∀ j, t j = fresh f 1 (Z.alg ϖ) * fresh f (2 * n j + 2) (b j) * fresh f (2 * n j + 3) γ := ⟨_, fun _ => rfl⟩
  have sum := Finset.sum_update_of_mem (Finset.mem_univ j₀) t (fresh f 0 a)
  have c₁ j : Commute (fresh f 0 a) (t j) := Apart.comm (by rw [e]; apart)
  have c₂ j k : Commute (t j) (t k) := by
    obtain rfl | o := eq_or_ne j k
    · rfl
    have := inj.ne o
    simp only [e, mul_assoc]
    exact .mul_left (.mul_right (.refl _) (Apart.comm (by apart))) (Apart.comm (by apart))
  have bound (x : Pt R) (s : Finset J) : x.len (fresh f 0 a + ∑ j ∈ s, t j) ≤ x.len (fresh f 0 a) ∧
      ∀ k ∈ s, x.len (fresh f 0 a + ∑ j ∈ s, t j) ≤ x.len (t k) := by
    induction s using Finset.induction with
    | empty => simp
    | insert j s o ih =>
      obtain ⟨g, q⟩ := exists_fresh_eq f (2 * n j + 3) γ
      have w k (m : k ∈ s) := inj.ne (ne_of_mem_of_not_mem m o)
      have := gen g (a := fresh f 0 a + ∑ j ∈ s, t j) (b := fresh f 1 (Z.alg ϖ) * fresh f (2 * n j + 2) (b j)) x
        (.add_left (Apart.comm (by apart)) (.sum_left _ _ _ fun k m => by
          have := w k m
          rw [e, mul_assoc]; exact .mul_left (.mul_right (.refl _) (Apart.comm (by apart))) (Apart.comm (by apart))))
        (q ▸ add_apart (by apart) (sum_apart fun k m => by have := w k m; rw [e]; apart)) (q ▸ by apart)
      rw [← q, ← e] at this
      rw [Finset.sum_insert o, add_comm (t j), ← add_assoc]
      exact ⟨this.1.trans ih.1, (Finset.forall_mem_insert ..).2 ⟨this.2.trans (by rw [e, x.len_mul (_ * _)]; exact le_self_add),
        fun k m => this.1.trans (ih.2 k m)⟩⟩
  refine ⟨update t j₀ (fresh f 0 a), ?_, fun j k => ?_, fun x j => ?_, by simpa using first.fresh f 0, fun j o => ?_⟩
  · obtain ⟨g, q⟩ := exists_fresh_eq f 1 ϖ
    exact ⟨fresh f 0 a, fresh f 1 ϖ, ∑ j ∈ .univ \ {j₀}, fresh f (2 * n j + 2) (b j) * fresh f (2 * n j + 3) γ, p.smul _, by simpa [q] using pos,
      by simp only [sum, e, map_fresh, mul_assoc, Finset.mul_sum]⟩
  · simp only [update_apply]; split_ifs <;> simp [c₁, c₂, (c₁ _).symm]
  · rw [sum, update_apply]; split_ifs with o
    exacts [(bound x _).1, (bound x _).2 j (by simpa)]
  · simpa [o, e] using ((const.fresh f 1).mul ((rest j).fresh f (2 * n j + 2)) (by apart)).mul ((Between.unit unit).fresh f (2 * n j + 3)) (by apart)

end Variety
end QuaternionForms

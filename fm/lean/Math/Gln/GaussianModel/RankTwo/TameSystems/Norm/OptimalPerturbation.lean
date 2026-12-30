import Gln.GaussianModel.RankTwo.TameSystems.Norm.SecondMoment

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology Norms
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {X : ∀ n, Sys (Ω n)} {N A : ∀ n, (Ω n).Sub Unit} {i : Fin 2} {u v u' v' c Λ : ℝ} {s : Bool}

variable (𝓕) in
def sideTail (s : Bool) (X : ∀ n, Sys (Ω n)) (i : Fin 2) (u : ℝ) : ℝ := 𝓕.deg X i - ⨆ m : ℕ, 𝓕.skew X i (cond s u m) (cond s (m : ℝ) u)

@[simp] theorem sideTail_true : 𝓕.sideTail true = 𝓕.upper := rfl
@[simp] theorem sideTail_false : 𝓕.sideTail false = 𝓕.lower := rfl

theorem _root_.Maass.Norms.cond_le (s) (p : u ≤ u') (q : v ≤ v') : cond s u v ≤ cond s u' v' := by cases s <;> assumption
theorem _root_.Maass.Norms.cond_nonneg (s) (p : 0 ≤ u) (q : 0 ≤ v) : 0 ≤ cond s u v := by cases s <;> assumption

@[simp] theorem skew_eq_tilt (X i u) : 𝓕.skew X i u u = 𝓕.tilt X i u := by simp only [skew, tilt, Height.tilt, skewHt_self]

theorem Over.tendsto_skew (x : 𝓕.Over X) (i) (p : 0 ≤ u) (q : 0 ≤ v) :
    Tendsto (fun n => Norms.skew ((𝓕.term n).height i) (X n) (u * 𝓕.unit n) (v * 𝓕.unit n) / 𝓕.unit n) 𝓕.𝒰 (𝓝 (𝓕.skew X i u v)) :=
  𝓕.tendsto_lim (a := 0) (b := u + v) (Eventually.mono x fun n x =>
    ⟨div_nonneg (skew_nonneg _ _ (𝓕.mul_unit_nonneg_for_price p n) (𝓕.mul_unit_nonneg_for_price q n)) (𝓕.unit_pos n).le,
      (div_le_iff₀ (𝓕.unit_pos n)).2 ((skew_le _ x (𝓕.mul_unit_nonneg_for_price p n) (𝓕.mul_unit_nonneg_for_price q n)).trans_eq (add_mul ..).symm)⟩)

theorem Over.skew_mono (x : 𝓕.Over X) (i) (p : 0 ≤ u) (q : 0 ≤ v) (l : u ≤ u') (l' : v ≤ v') : 𝓕.skew X i u v ≤ 𝓕.skew X i u' v' :=
  le_of_tendsto_of_tendsto' (x.tendsto_skew i p q) (x.tendsto_skew i (p.trans l) (q.trans l')) fun n => by
    have := 𝓕.unit_pos n
    exact div_le_div_of_nonneg_right (Norms.skew_mono _ _ (by positivity) (by positivity) (by gcongr) (by gcongr)) this.le

theorem Rational.skew_le_deg (x : 𝓕.Rational X) (i) (p : 0 ≤ u) (q : 0 ≤ v) : 𝓕.skew X i u v ≤ 𝓕.deg X i := by
  obtain ⟨m, l⟩ := exists_nat_ge (u + v)
  exact (x.over.skew_mono i p q (u' := m) (v' := m) (by linarith) (by linarith)).trans (by simpa using x.tilt_le i m)

theorem Rational.tendsto_sideTail (x : 𝓕.Rational X) (s i) (p : 0 ≤ u) :
    Tendsto (fun m : ℕ => 𝓕.skew X i (cond s u m) (cond s (m : ℝ) u)) atTop (𝓝 (𝓕.deg X i - 𝓕.sideTail s X i u)) := by
  rw [sideTail, sub_sub_cancel]
  exact tendsto_atTop_ciSup (fun m _ l => x.over.skew_mono i (cond_nonneg s p m.cast_nonneg) (cond_nonneg s m.cast_nonneg p)
    (cond_le s le_rfl (Nat.cast_le.2 l)) (cond_le s (Nat.cast_le.2 l) le_rfl))
    ⟨_, Set.forall_mem_range.2 fun m => x.skew_le_deg i (cond_nonneg s p m.cast_nonneg) (cond_nonneg s m.cast_nonneg p)⟩

theorem Rational.tendsto_tilt_sub (x : 𝓕.Rational X) (s i) (p : 0 ≤ u) :
    Tendsto (fun m : ℕ => 𝓕.tilt X i m - 𝓕.skew X i (cond s u m) (cond s (m : ℝ) u)) atTop (𝓝 (𝓕.sideTail s X i u)) := by
  simpa using ((x.tendsto_deg i).comp tendsto_natCast_atTop_atTop).sub (x.tendsto_sideTail s i p)

variable (𝓕) in
def termTail (s : Bool) (X : ∀ n, Sys (Ω n)) (i : Fin 2) (u Λ : ℝ) (n : I) : ℝ := letI h := (𝓕.term n).height i
  (h.tilt (X n) (Λ * 𝓕.unit n) - Norms.skew h (X n) (cond s (u * 𝓕.unit n) (Λ * 𝓕.unit n)) (cond s (Λ * 𝓕.unit n) (u * 𝓕.unit n))) / 𝓕.unit n

theorem Over.tendsto_termTail (x : 𝓕.Over X) (s i) (p : 0 ≤ u) (q : 0 ≤ Λ) :
    Tendsto (𝓕.termTail s X i u Λ) 𝓕.𝒰 (𝓝 (𝓕.tilt X i Λ - 𝓕.skew X i (cond s u Λ) (cond s Λ u))) :=
  ((x.tendsto_tilt i q).sub (x.tendsto_skew i (cond_nonneg s p q) (cond_nonneg s q p))).congr fun n => by cases s <;> exact (sub_div ..).symm

section Term
variable {n : I} (o : (sys (N n) (A n)).Over (𝓕.const n) (𝓕.field n))
include o

theorem termTail_le {B} (b : IsSubbundlePair B (((𝓕.term n).height i).emb (N n))) (p : 0 ≤ u) (l : u ≤ Λ) (s) : letI e := ((𝓕.term n).height i).emb
    𝓕.termTail s (fun n => sys (N n) (A n)) i u Λ n ≤
      tailHt s B (e (N n)) (u * 𝓕.unit n) / exc (N n) (A n) / 𝓕.unit n + 2 * Λ * (dist B (e (N n) ⊓ e (A n)) / exc (N n) (A n)) := by
  obtain ⟨c, a, r⟩ := Sys.over_sys.1 o
  have z := 𝓕.unit_pos n
  have := tiltHt_le_tailHt (Height.neutral _ c) (inf_le_left (b := ((𝓕.term n).height i).emb (A n))) b (𝓕.mul_unit_nonneg_for_price p n) (mul_le_mul_of_nonneg_right l z.le) s
  rw [termTail, Height.tilt_sys _ ((𝓕.term n).le c) a, skew_sys _ ((𝓕.term n).le c) a, ← sub_div]
  grw [this]
  apply le_of_eq; field_simp

theorem exists_termTail (i) (q : 0 ≤ Λ) : letI h := (𝓕.term n).height i
    ∃ B, IsSubbundlePair B (h.emb (N n)) ∧ (∀ S, On S (N n) → On S (A n) → On S B) ∧ (SlopesGe 0 ⊥ B (-(Λ * 𝓕.unit n)) ∧ SlopesLe 0 B (h.emb (N n)) (Λ * 𝓕.unit n)) ∧
      Λ * (dist B (h.emb (N n) ⊓ h.emb (A n)) / exc (N n) (A n)) ≤ h.tilt (sys (N n) (A n)) (Λ * 𝓕.unit n) / 𝓕.unit n ∧
      ∀ s u, 0 ≤ u → u ≤ Λ → tailHt s B (h.emb (N n)) (u * 𝓕.unit n) / exc (N n) (A n) / 𝓕.unit n ≤ 𝓕.termTail s (fun n => sys (N n) (A n)) i u Λ n := by
  obtain ⟨c, a, r⟩ := Sys.over_sys.1 o
  have z := 𝓕.unit_pos n
  have f := (𝓕.term n).le c
  have q := 𝓕.mul_unit_nonneg_for_price q n
  obtain ⟨B, b, le, on, e⟩ := exists_tiltHt q (Height.neutral _ c) (inf_le_left (b := ((𝓕.term n).height i).emb (A n)))
  have k : IsSubbundlePair B _ := ⟨b, (Height.neutral _ c).1, le⟩
  refine ⟨B, k, fun S x y => on S (Height.on _ f x) ((On S).inf (Height.on _ f x) (Height.on _ a y)), ⟨slopesGe_of_tiltHt q e, slopesLe_of_tiltHt q e _⟩, ?_, fun s u p l => ?_⟩
  · grw [Height.tilt_sys _ f a, ← e, ← ht_nonneg b]
    apply le_of_eq; field_simp; ring
  · rw [termTail, Height.tilt_sys _ f a, skew_sys _ f a, ← sub_div]
    grw [tailHt_le_tiltHt k e (𝓕.mul_unit_nonneg_for_price p n) (mul_le_mul_of_nonneg_right l z.le) s]

end Term

theorem Rational.tilt_sub_skew_le (x : 𝓕.Rational X) (s i) (p : 0 ≤ u) (l : u ≤ Λ) :
    𝓕.tilt X i Λ - 𝓕.skew X i (cond s u Λ) (cond s Λ u) ≤ 𝓕.sideTail s X i u := by
  obtain ⟨N, A, rfl⟩ : ∃ N A : ∀ n, (Ω n).Sub Unit, (fun n => sys (N n) (A n)) = X := ⟨_, _, funext fun n => (X n).sys_source⟩
  have q := p.trans l
  have t := (x.tendsto_tilt_sub s i p).add ((((x.tendsto_deg i).div_atTop tendsto_id).comp tendsto_natCast_atTop_atTop).const_mul (2 * Λ))
  rw [mul_zero, add_zero] at t
  refine ge_of_tendsto t ((tendsto_natCast_atTop_atTop.eventually_gt_atTop Λ).mono fun m g => ?_)
  refine le_of_tendsto_of_tendsto (x.over.tendsto_termTail s i p q) ((x.over.tendsto_termTail s i p m.cast_nonneg).add
    (((x.over.tendsto_tilt i m.cast_nonneg).div_const _).const_mul _)) (Eventually.mono x.over fun n o => ?_)
  obtain ⟨B, b, -, -, d, h⟩ := exists_termTail o i m.cast_nonneg
  exact (termTail_le o b p l s).trans (add_le_add (h s u p (l.trans g.le)) (mul_le_mul_of_nonneg_left ((le_div_iff₀' (q.trans_lt g)).2 d) (by positivity)))

variable (𝓕 i N A) in
structure IsMove (B : ∀ n, ((𝓕.term n).height i).L.Sub Unit) : Prop where
  subq : ∀ᶠ n in 𝓕.𝒰, IsSubbundlePair (B n) (((𝓕.term n).height i).emb (N n))
  near : Tendsto (fun n => letI e := ((𝓕.term n).height i).emb; dist (B n) (e (N n) ⊓ e (A n)) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 0)

variable (𝓕 i N A) in
structure IsBest (B : ∀ n, ((𝓕.term n).height i).L.Sub Unit) : Prop extends 𝓕.IsMove N A i B where
  sites : ∀ᶠ n in 𝓕.𝒰, ∀ S, On S (N n) → On S (A n) → On S (B n)
  tails (s : Bool) {u : ℝ} : 0 ≤ u → Tendsto (fun n => tailHt s (B n) (((𝓕.term n).height i).emb (N n)) (u * 𝓕.unit n) / exc (N n) (A n) / 𝓕.unit n) 𝓕.𝒰
    (𝓝 (𝓕.sideTail s (fun n => sys (N n) (A n)) i u))
  squares (s : Bool) : ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, letI e := ((𝓕.term n).height i).emb
    Sq (cond s (B n) ⊥) (cond s (e (N n)) (B n)) ∧ ∀ q, Above (𝓕.sideTail s (fun n => sys (N n) (A n)) i) 0 q →
      sqs (cond s (B n) ⊥) (cond s (e (N n)) (B n)) / exc (N n) (A n) / 𝓕.unit n ^ 2 ≤ q + ε

variable {B : ∀ n, ((𝓕.term n).height i).L.Sub Unit}

theorem IsMove.eventually_lt (b : 𝓕.IsMove N A i B) (x : 𝓕.Rational fun n => sys (N n) (A n)) (p : 0 ≤ u)
    (l : c < 𝓕.sideTail s (fun n => sys (N n) (A n)) i u) :
    ∀ᶠ n in 𝓕.𝒰, c < tailHt s (B n) (((𝓕.term n).height i).emb (N n)) (u * 𝓕.unit n) / exc (N n) (A n) / 𝓕.unit n := by
  obtain ⟨m, l, g⟩ := (((x.tendsto_tilt_sub s i p).eventually_const_lt l).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop u)).exists
  filter_upwards [((x.over.tendsto_termTail s i p m.cast_nonneg).sub (b.near.const_mul (2 * m : ℝ))).eventually_const_lt (u := c) (by simpa using l),
    x.over, b.subq] with n l o b
  linarith [termTail_le o b p g s]

theorem IsMove.sideTail_le {f : I → ℝ} (b : 𝓕.IsMove N A i B) (x : 𝓕.Rational fun n => sys (N n) (A n)) (s) (p : 0 ≤ u) (t : Tendsto f 𝓕.𝒰 (𝓝 c))
    (h : ∀ᶠ n in 𝓕.𝒰, tailHt s (B n) (((𝓕.term n).height i).emb (N n)) (u * 𝓕.unit n) / exc (N n) (A n) / 𝓕.unit n ≤ f n) :
    𝓕.sideTail s (fun n => sys (N n) (A n)) i u ≤ c :=
  le_of_forall_lt_imp_le_of_dense fun _ l => ge_of_tendsto t (((b.eventually_lt x p l).and h).mono fun _ h => h.1.le.trans h.2)

theorem Rational.sideTail_nonneg (x : 𝓕.Rational X) (s i) (p : 0 ≤ u) : 0 ≤ 𝓕.sideTail s X i u := by simpa using x.tilt_sub_skew_le s i p le_rfl

theorem Rational.sideTail_le_sub (x : 𝓕.Rational X) (s i) (p : 0 ≤ u) : 𝓕.sideTail s X i u ≤ 𝓕.deg X i - 𝓕.tilt X i u :=
  le_sub_comm.1 <| ge_of_tendsto (x.tendsto_sideTail s i p) <| (tendsto_natCast_atTop_atTop.eventually_ge_atTop u).mono fun m l => by
    simpa using x.over.skew_mono i (cond_nonneg s p p) (cond_nonneg s p p) (cond_le s le_rfl l) (cond_le s l le_rfl)

theorem Rational.exists_isBest (x : 𝓕.Rational fun n => sys (N n) (A n)) (i) : ∃ B, 𝓕.IsBest N A i B := by
  choose! B subq sites slopes near tails using fun (m : ℕ) n (o : (sys (N n) (A n)).Over (𝓕.const n) (𝓕.field n)) => exists_termTail o i m.cast_nonneg
  set X := fun n => sys (N n) (A n)
  have tilt (m : ℕ) (p : 0 < m) := (x.over.tendsto_tilt i m.cast_nonneg).eventually_le_const (u := 𝓕.deg X i + 1 / m)
    (lt_add_of_le_of_pos (x.tilt_le i m) (by positivity))
  have sq (s) (m : ℕ) (p : 0 < m) : ∀ᶠ n in 𝓕.𝒰, letI e := ((𝓕.term n).height i).emb
      Sq (cond s (B m n) ⊥) (cond s (e (N n)) (B m n)) ∧ ∀ q, Above (𝓕.sideTail s X i) 0 q →
        sqs (cond s (B m n) ⊥) (cond s (e (N n)) (B m n)) / exc (N n) (A n) / 𝓕.unit n ^ 2 ≤ q + (2 * 𝓕.sideTail s X i 0 + 1) / m := by
    have d : 0 < (1 / m : ℝ) := by positivity
    let F (n u) := max (𝓕.termTail s X i (min u m) m n) (𝓕.sideTail s X i u)
    have t (u) (q : 0 ≤ u) : Tendsto (F · u) 𝓕.𝒰 (𝓝 (𝓕.sideTail s X i u)) := by
      convert (x.over.tendsto_termTail s i (le_min q m.cast_nonneg) m.cast_nonneg).max (tendsto_const_nhds (x := 𝓕.sideTail s X i u)) using 2
      obtain l | l := le_total u m
      exacts [by rw [min_eq_left l, max_eq_right (x.tilt_sub_skew_le s i q l)], by simp [l, x.sideTail_nonneg s i q]]
    filter_upwards [x.over, (((t 0 le_rfl).const_mul (2 * (1 / m : ℝ))).add (tendsto_riemannSum (n := m * m) d.le t)).eventually_le_const (lt_add_of_pos_right _ d)] with n o l
    obtain ⟨c, -, r⟩ := Sys.over_sys.1 o
    have z := 𝓕.unit_pos n
    obtain ⟨a, b⟩ := sqs_le_riemannSum (Height.neutral _ c) (subq m n o) (slopes m n o).1 (slopes m n o).2 z d.le (n := m * m) (le_of_eq (by push_cast; field_simp)) s
    have le (u) (q : 0 ≤ u) : tailHt s (B m n) (((𝓕.term n).height i).emb (N n)) (u * 𝓕.unit n) / 𝓕.unit n / exc (N n) (A n) ≤ F n u := by
      grw [div_right_comm, tailHt_anti (subq m n o) s (mul_le_mul_of_nonneg_right (min_le_left u m) z.le)]
      exact le_max_of_le_left (tails m n o s _ (le_min q m.cast_nonneg) (min_le_right ..))
    refine ⟨a, fun q h => ?_⟩
    grw [div_right_comm, b, add_div, ← riemannSum_div, riemannSum_mono le_rfl d.le le, mul_div_assoc, le 0 le_rfl, l, h _ d]
    exact le_of_eq (by ring)
  obtain ⟨k, pos, top, tilt, sq⟩ := (slow_pos.and (slow_tendsto.and ((slow_of_eventually ((eventually_gt_atTop 0).mono tilt)).and
    (eventually_all.2 fun s => slow_of_eventually ((eventually_gt_atTop 0).mono (sq s)))))).exists
  have top' := (tendsto_natCast_atTop_atTop (R := ℝ)).comp top
  have deg : Tendsto (fun n => 𝓕.deg X i + 1 / k n) 𝓕.𝒰 (𝓝 (𝓕.deg X i)) := by simpa using (top'.const_div_atTop 1).const_add (𝓕.deg X i)
  have move : 𝓕.IsMove N A i fun n => B (k n) n := ⟨Eventually.mono x.over fun n => subq _ n,
    squeeze_zero' (.of_forall fun _ => div_nonneg dist_nonneg (exc_nonneg ..))
      ((tilt.and x.over).mono fun n h => (le_div_iff₀' (Nat.cast_pos.2 (pos n))).2 ((near _ n h.2).trans h.1)) (deg.div_atTop top')⟩
  refine ⟨_, move, Eventually.mono x.over fun n => sites _ n, fun s u p => tendsto_order.2 ⟨fun _ => move.eventually_lt x p, fun c l => ?_⟩, fun s ε e => ?_⟩
  · obtain ⟨m, l⟩ := (((x.tendsto_sideTail s i p).const_sub (𝓕.deg X i)).eventually_lt_const (u := c) (by simpa using l)).exists
    filter_upwards [(deg.sub (x.over.tendsto_skew i (cond_nonneg s p m.cast_nonneg) (cond_nonneg s m.cast_nonneg p))).eventually_lt_const l, x.over, tilt,
      top'.eventually_ge_atTop u, top.eventually_ge_atTop m] with n l o t g g'
    have z := 𝓕.unit_pos n
    refine ((tails _ n o s u p g).trans ?_).trans_lt l
    rw [termTail, sub_div]
    refine sub_le_sub t (div_le_div_of_nonneg_right ?_ z.le)
    cases s <;> simp only [cond] <;> exact Norms.skew_mono _ _ (by positivity) (by positivity) (by gcongr) (by gcongr)
  · filter_upwards [sq s, (top'.const_div_atTop (2 * 𝓕.sideTail s X i 0 + 1)).eventually_le_const e] with n h l
    exact ⟨h.1, fun q a => (h.2 q a).trans (add_le_add le_rfl l)⟩

end
end Maass.Varieties

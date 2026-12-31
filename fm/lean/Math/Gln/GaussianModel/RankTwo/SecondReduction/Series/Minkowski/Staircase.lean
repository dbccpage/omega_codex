import Gln.GaussianModel.RankTwo.SecondReduction.Series.Minkowski.ExactExchange
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Minkowski.BoundedPoles
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Basic
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Main
import Gln.GaussianModel.Foundations.Sheaves.Main
import Gln.GaussianModel.Foundations.Places.Main
import Gln.GaussianModel.Foundations.Limit.IncompleteModels

noncomputable section
namespace RankTwoForms.Integers.Minkowski
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places Maass Lin.Sub

variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {V : L.Div} {A U N E B : L.Sub ι} {P Γ Y : L.Sub (ι ⊕ ι)} {x r ε : ℝ}

structure Pole (V : L.Div) (P : L.Sub (ι ⊕ ι)) (E : L.Sub ι) : Prop extends IsMor 0 (fun _ => V) P where
  source : P.map .fst = E
  le : P ≤ E.prod E
  zero : (red V P).map .fst = ⊥

class HasPoles (V : L.Div) : Prop where
  pos : PosDiv V
  out {s : ℝ} : 0 < s → ∃ P, Pole (ι := Unit) (s • V) P ⊤

theorem HasPoles.smul [h : HasPoles V] (p : 0 < x) : HasPoles (x • V) := ⟨h.pos.smul p, fun q => by rw [smul_smul]; exact h.out (mul_pos q p)⟩

theorem rk_mor {D D'} (m : IsMor D D' P) : rk P = rk (P.map .fst) := by
  rw [← rk_map_fst_add, bot_unique (a := P.comap .inr) fun _ k => mem_bot.2 (m.functional _ (mem_comap_inr.1 k)), rk_bot, add_zero]

theorem ht_mor (m : IsMor 0 (fun _ => V) P) (p : 0 ≤ V) : ht P ≤ ht (P.map .fst) + ddeg V * rk (P.map .fst) := by
  have := deg_mono (D := Sum.elim 0 fun _ => V) (D' := fun _ => V) (by simpa using fun _ => p) P
  rw [m.deg_eq, deg_zero, deg_const, rk_mor m] at this; linarith

theorem exists_pole (V : L.Div) [HasPoles V] (p : 0 < x) (n : Neutral E) : ∃ P, Pole (x • V) P E := by
  obtain ⟨P, h⟩ := HasPoles.out (V := V) p
  obtain ⟨S, s, o⟩ := exists_on E
  obtain ⟨g, -, i⟩ := exists_perm_off s (Class.top (ι := ι) _) P
  replace i := On.indep_compl o i
  have b := (subbundle_perm_iff g).2 h.bdl
  have d := (deg_perm g _ h.bdl).trans h.deg_eq
  have t : (perm g P).map .fst = ⊤ := by rw [← Hom.map_map, h.source, Lax.map_top]
  have f : (perm g P).comap .inr = ⊥ := by simpa [t, rk_mor h.toIsMor, h.source] using rk_map_fst_add (perm g P)
  have z : (red (x • V) (perm g P)).map .fst = ⊥ := by
    have v := (HasPoles.pos (V := V)).smul p
    rw [← rk_eq_zero, rk_map_red v, lenAt_perm, ← rk_map_red v, h.zero, rk_bot]
  have one : rk (perm g P) = 1 := by simp [rk_mor h.toIsMor, h.source]
  generalize perm g P = Γ at *
  let e : ι × (Unit ⊕ Unit) ≃ ι ⊕ ι := (Equiv.prodSumDistrib ..).trans (.sumCongr (.prodPUnit _) (.prodPUnit _))
  have mem {L : Lin} {E : L.Sub ι} {Γ u v} (m : ((E.tens Γ).reindex e).Rel u v) : (u ∈ E ∧ v ∈ E) ∧ ∀ i, Γ.Rel (fun _ => u i) fun _ => v i := by
    replace m := mem_tens.1 (mem_reindex.1 m)
    exact ⟨⟨m.1 (.inl ()), m.1 (.inr ())⟩, fun i => mem_iff_rel.1 (m.2 i)⟩
  have c := Bdl.reindex (e := e) (Bdl.tens n.1 b)
  have le : (E.tens Γ).reindex e ≤ E.prod E := rel_le_iff.2 fun _ _ m => rel_prod.2 (mem m).1
  have m : IsMor 0 (fun _ => x • V) ((E.tens Γ).reindex e) := by
    refine ⟨c, fun y m => funext fun i => congrFun (mem_bot.1 (f.le (mem_comap_inr.2 ((mem m).2 i)))) (), ?_⟩
    rw [deg_reindex _ _ (Bdl.tens n.1 b)]
    refine le_of_le_of_eq ?_ ((deg_tens 0 (Sum.elim 0 fun _ => x • V) n.1 b i).symm.trans (by congr; ext1 ⟨_, _ | _⟩ <;> simp [e]))
    simpa [d, h.source, n.2, ht_top] using ht_nonneg (Bdl.map (f := .fst) c)
  refine ⟨_, m, eq_of_le_of_rk_le (map_le_iff.2 (le.trans inf_le_left)) (by simp [← rk_mor m, rk_tens i, one]), le, bot_unique fun u k => ?_⟩
  rw [Lax.map_reindex, red_tens i] at k
  obtain ⟨v, k⟩ := mem_map_fst.1 k
  exact mem_bot.2 (funext fun i => congrFun (mem_bot.1 (z.le (mem_map_fst.2 ⟨_, (mem k).2 i⟩))) ())

theorem layer (p : 0 ≤ V) (q : IsSubbundlePair A U) (s : SlopesLe 0 A U (ddeg V - x)) (b : Bdl Y) (l : Y.map .fst ≤ U) :
    ht (Y ⊓ A.comap .fst) + x * (rk Y - rk (Y ⊓ A.comap .fst)) ≤ ht Y + ddeg V * rk ((red V Y).map .fst) := by
  have d := deg_fibre (Mat.Integral.fst (D := fun _ => -V) (E := fun _ => 0)) b q.1
  have e := slopesLe_zero.1 s _ (Bdl.sup (Bdl.map b) q.1) le_sup_right (sup_le l q.3)
  have z := lenAt_nonneg .fst (Y ⊓ A.comap .fst) p
  rw [mul_rk_map_red p]; simp only [Reduction.lenAt_fst p, deg, vol_const, _root_.map_neg] at *
  linear_combination d + e + z - x * rk_fibre .fst Y A

theorem rk_inf_red_le (p : PosDiv V) (h : ∀ v : L.Place, rk (val v B ⊓ val v A) ≤ ε) : rk (red V B ⊓ red V A) ≤ ε := by
  have e {K : Lin} [Ranked K] (φ : Spec L K) : rk ((φ (B.prod A)).map (.fst + .snd)) = rk B + rk A - rk (φ B ⊓ φ A) := by
    simp [← Lin.Sub.sup_eq_map, eq_sub_iff_add_eq, rk_sup_add_inf]
  have := (MeasureTheory.integral_mono ((integrable_order V).mul_const (rk B + rk A - ε)) (integrable_mul_rk _ (integrable_order V) _) fun v =>
    mul_le_mul_of_nonneg_left (by linarith [e (val v), h v]) (order_nonneg V v)).trans (integral_rk_le_lenAt (.fst + .snd) p.1 (B.prod A))
  rw [MeasureTheory.integral_mul_const, integral_order p.1, ← mul_rk_map_red p.1, e] at this
  linarith [le_of_mul_le_mul_left this p.2]

variable [HasGeneral L]

theorem exists_transversal (n : Neutral N) (A : L.Sub ι) (lo : 0 ≤ r) (hi : r ≤ rk N) (p : 0 < ε) :
    ∃ B ≤ N, Neutral B ∧ rk B = r ∧ ∀ v : L.Place, min r (exc (val v N) (val v A)) ≤ exc (val v B) (val v A) + ε := by
  obtain ⟨S, s, oN, oA⟩ := Site.exists_large ((eventually_on N).and (eventually_on A))
  obtain ⟨e, -, h⟩ := HasGeneral.exists_exchange (fun b => cond b N A) s s
  obtain ⟨Q, B, -, rfl, g⟩ := HasGeneral.exists_general e s n oN (h true) lo hi p
  exact ⟨B, g.le, g.neutral, rfl, fun v => g.min_le (.place v) (on_val v oA) (e.exact_of_turn_perm_eq (.place v) (h false))⟩

variable [HasCopies L] [HasPoles V]

theorem exists_staircase (lo : SlopesGe 0 ⊥ U (-x)) (n : ℕ) (q : IsSubbundlePair A U) (s : SlopesLe 0 A U (n * ddeg V - x)) (c : Neutral N) (r : rk N + rk A = Nat.card ι)
    {η : ℝ} (pos : 0 ≤ η) (lt : η < ε) (t : ∀ v : L.Place, rk (val v N ⊓ val v A) ≤ η) :
    ∃ Γ ≤ N.prod N, IsMor 0 (fun _ => (n : ℝ) • V) Γ ∧ Γ.map .fst = N ∧ ht Γ + ht U - ht A ≤ (x + ddeg V) * (rk U - rk A) ∧
      ∀ Y : L.Sub (ι ⊕ ι), Bdl Y → Y.map .fst ≤ U → (∀ k : ℝ, 0 < k → k ≤ n → (red (k • V) Y).map .fst ≤ (red (k • V) Γ).map .fst) →
        ht (Y ⊓ A.comap .fst) + x * (rk Y - rk (Y ⊓ A.comap .fst)) ≤ ht Y + n ^ 2 * ddeg V * ε := by
  have p := HasPoles.pos (V := V)
  induction n generalizing A N η with
  | zero =>
    have z := Neutral.prod c (Neutral.bot (ι := ι))
    refine ⟨N.prod ⊥, Lin.Sub.prod_mono le_rfl bot_le, by simpa [← Pi.zero_def] using isMor_of_neutral z (by simp), by simp, ?_, fun Y b l _ => ?_⟩
    · linarith [slopesGe_zero.1 lo A q.1 bot_le q.3, z.2, mul_le_mul_of_nonneg_left (rk_mono q.3) p.2.le]
    simpa using layer (x := x) le_rfl q (by simpa using s) b l
  | succ n ih =>
    have q₁ := subquotient_left_step q (n * ddeg V - x); have q₂ := subquotient_step_right q (n * ddeg V - x)
    have s₂ := slopesLe_step q (n * ddeg V - x); have tA := ht_step_le_left q (n * ddeg V - x)
    generalize step A U _ = A' at *; push_cast at s ⊢
    obtain ⟨B, lB, nB, rB, gen⟩ := exists_transversal c A' (sub_nonneg.2 (rk_le_card A')) (by linarith [rk_mono q₁.3]) (half_pos (sub_pos.2 lt))
    replace gen (v : L.Place) : rk (val v B ⊓ val v A') ≤ η + (ε - η) / 2 := by
      have a := excess_triangle₄ (val v N) (val v A') (val v A); have b := gen v
      rw [excess_of_ge₂ ((val v).mono q₁.3), excess_eq_rank_sub_rank_inf₂] at a; rw [excess_eq_rank_sub_rank_inf₂ (val v B)] at b; simp only [Spec.rk_eq] at a b
      obtain b | b := min_le_iff.1 b <;> linarith [t v]
    obtain ⟨Γ, lΓ, m, src, tΓ, old⟩ := ih q₂ s₂ nB (by linarith) (by linarith) (by linarith) gen
    obtain ⟨E, (nE : Neutral E), lE, dis, sum, rE⟩ := (GaussianFoundations.Integers.rich le_rfl).exists_compl_in (exchangeable_of_constants_le le_rfl B) c
    rw [inf_eq_left.2 lB] at sum; rw [excess_of_ge₂ lB] at rE
    obtain ⟨P, h⟩ := exists_pole V n.cast_add_one_pos nE
    have v := p.smul n.cast_add_one_pos
    have dis₂ : B.prod B ⊓ E.prod E = ⊥ := by rw [← Lin.Sub.prod_inf, dis]; simp
    have zero : Γ ⊓ P = ⊥ := bot_unique (dis₂ ▸ inf_le_inf lΓ h.le)
    have source : (Γ ⊔ P).map .fst = N := by rw [Lin.Sub.map_sup, src, h.source, sum]
    have le {a b : ℝ} (l : a ≤ b) : a • V ≤ b • V := fun z => mul_le_mul_of_nonneg_right l (p.1 z)
    refine ⟨Γ ⊔ P, sup_le (lΓ.trans (Lin.Sub.prod_mono lB lB)) (h.le.trans (Lin.Sub.prod_mono lE lE)), ⟨Bdl.sup m.bdl h.bdl, fun y k => ?_, ?_⟩, source, ?_, fun Y b l k => ?_⟩
    · have a := rk_sup_add_inf Γ P; rw [← rk_map_fst_add, source, zero, rk_bot, rk_mor m, rk_mor h.toIsMor, src, h.source] at a
      exact mem_bot.1 ((show (Γ ⊔ P).comap .inr = ⊥ from rk_eq_zero.1 (by linarith)).le (mem_comap_inr.2 k))
    · have a := deg_sup_add_inf (Sum.elim 0 fun _ => (n + 1 : ℝ) • V) m.bdl h.bdl
      grw [← deg_mono (D := Sum.elim 0 fun _ => (n : ℝ) • V) (by simp [le]) Γ] at a
      simpa [m.deg_eq, h.deg_eq, src, h.source, source, zero, nB.2, nE.2, c.2] using a
    · have a := ht_mor h.toIsMor v.1; rw [h.source, nE.2, show rk E = rk A' - rk A by linarith, _root_.map_smul, smul_eq_mul] at a
      linarith [ht_sup_le m.bdl h.bdl]
    replace k (a : ℝ) (z : 0 < a) (u : a ≤ n + 1) : (red (a • V) Y).map .fst ≤ (red (a • V) Γ).map .fst := by
      have d : red (a • V) Γ ⊓ red (a • V) P = ⊥ := bot_unique <| by
        grw [lΓ, h.le, ← red_inf (Neutral.prod nB nB) (Neutral.prod nE nE), dis₂, Lax.map_bot]
      have e : (red (a • V) P).map .fst = ⊥ := by
        have := lenAt_mono .fst P (le u)
        rw [← mul_rk_map_red v.1, h.zero, rk_bot, mul_zero, ← mul_rk_map_red (p.smul z).1] at this
        exact rk_eq_zero.1 ((nonpos_of_mul_nonpos_right this (p.smul z).2).antisymm (rk_nonneg _))
      grw [k a z u, Spec.map_sup_of_rk, Lin.Sub.map_sup, e, sup_bot_eq]
      have a := rk_sup_add_inf (red (a • V) Γ) (red (a • V) P); have b := rk_sup_add_inf Γ P
      simp only [d, zero, rk_bot, Spec.rk_eq] at a b; linarith
    have i := old Y b l fun a z u => k a z (by linarith)
    have j := layer (x := x) v.1 q₁ (fun X a b c => by simpa using s X a b (c.trans q₂.3)) (Bdl.inf b (Bdl.comap (f := .fst) q₁.2)) (map_le_iff.2 inf_le_right)
    rw [inf_assoc, inf_of_le_right (Lin.Sub.comap_mono (.fst : Mat (ι ⊕ ι) ι) q₁.3)] at j
    have small : rk ((red ((n + 1 : ℝ) • V) (Y ⊓ A'.comap .fst)).map .fst) ≤ ε :=
      (rk_inf_red_le v fun v => (gen v).trans (by linarith)).trans' <| rk_mono <| le_inf
        (by grw [inf_le_left, k _ n.cast_add_one_pos le_rfl, Lax.map_le, src]) (map_le_iff.2 (Lax.le_comap _ inf_le_right))
    replace small := mul_le_mul_of_nonneg_left small v.2.le
    rw [_root_.map_smul, smul_eq_mul] at small j
    linarith [mul_nonneg (mul_nonneg n.cast_nonneg p.2.le) (pos.trans lt.le)]

theorem exists_nearly_semistable (b : Bdl U) (lo : SlopesGe 0 ⊥ U (-ddeg V)) (n : ℕ) : ∃ Γ : L.Sub (ι ⊕ ι), IsMor 0 (fun _ => V) Γ ∧ Γ.map .fst = U ∧
    ht Γ ≤ (ddeg V + ddeg V / (n + 1)) * rk U ∧ SlopesNear 0 ⊥ Γ (-ddeg V) (ddeg V / (n + 1)) := by
  have p := inv_pos.2 (n.cast_add_one_pos (α := ℝ)); have := HasPoles.smul (V := V) p
  obtain ⟨Γ, -, m, s, t, h⟩ := exists_staircase (V := (n + 1 : ℝ)⁻¹ • V) lo (n + 1) ⟨Bdl.bot, b, bot_le⟩
    (by simpa [n.cast_add_one_ne_zero] using slopesLe_bot U) Neutral.top (by simp [rk_bot]) le_rfl (pow_pos p 2) (by simp [rk_bot])
  have c := Bdl.comap (f := (.fst : Mat (ι ⊕ ι) ι)) b
  refine ⟨Γ ⊓ U.comap .fst, by simpa [n.cast_add_one_ne_zero] using m.restrict (Bdl.inf m.bdl c) inf_le_left, by simp [map_inf_comap, s], ?_, fun Y y _ l => ?_⟩
  · simp [rk_bot, inv_mul_eq_div] at t; linarith [ht_inf_le m.bdl c, ht_comap_le (.fst : Mat (ι ⊕ ι) ι) b]
  have := h Y y (map_le_iff.2 (l.trans inf_le_right)) fun _ _ _ => by grw [l, inf_le_left]
  rw [show Y ⊓ ker .fst = ⊥ by simpa [rk_mor (m.restrict y (l.trans inf_le_left))] using rk_exact .fst Y] at this
  simp [rk_bot] at this ⊢; field_simp at this ⊢; linarith

end RankTwoForms.Integers.Minkowski

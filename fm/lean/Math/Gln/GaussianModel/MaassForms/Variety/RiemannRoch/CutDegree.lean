import Gln.GaussianModel.MaassForms.Variety.Cut.Degree
import Gln.GaussianModel.MaassForms.Variety.Cut.Basic
import Gln.GaussianModel.MaassForms.Variety.Degree.Family

namespace Maass.Varieties.Growth
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Finset Filter Topology
noncomputable section

section World
variable {L : Lin} [World L] {N A B C E : L.Sub Unit} {Λ : ℝ} {S : Set Site}

theorem ht_le (n : Neutral N) (c : Neutral C) (b : Bdl B) (e : Bdl E) (l : C ≤ N) (l' : B ≤ N) (i : Indep N E) (i' : Indep B E)
    (sb : SlopesLe 0 B N Λ) (se : SlopesLe 0 E ⊤ Λ) : ht (C ⊓ B) ≤ rk E * ht B + 2 * Λ * exc C (B ⊔ E) := by
  have g := Bdl.sup c.1 b
  have p := Bdl.sup b (Bdl.inf n.1 e)
  have q : IsSubbundlePair B N := ⟨b, n.1, l'⟩
  have x : Adds ⊥ E B N B (B ⊔ N ⊓ E) := by simpa [inf_comm] using adds_layer ⟨Bdl.bot, e, bot_le⟩ q (by sites)
  have y : Adds B N E ⊤ (B ⊔ N ⊓ E) N := by simpa using adds_pow_quot q e (by sites)
  replace x := Degree.degree_le x ⟨b, Bdl.inf g p, by simp⟩ inf_le_right 0 0
  replace y := Degree.degree_le y ⟨p, Bdl.sup g p, le_sup_right⟩ (by simp [l, l']) Λ Λ
  have := RankLattice.isModular (α := L.Sub Unit)
  have f : exc C (B ⊔ E) = rk (C ⊔ B ⊔ (B ⊔ N ⊓ E)) - rk (B ⊔ N ⊓ E) := by
    rw [← Hulls.excess_inf_right_of_le₂ l, inf_comm, sup_inf_assoc_of_le _ l', inf_comm, sup_assoc C, sup_left_idem, exc]
  have z : h0 B N 0 = ht B := by simpa [(slopesGe_neutral n B).h1_eq q, n.2] using h0_sub_h1 B N 0
  have z₁ : h0 ⊥ E 0 = 0 := by simp [(slopesLe_bot E).h0_eq ⟨Bdl.bot, e, bot_le⟩]
  have z₂ : h0 B N (-Λ) = 0 := by simp [sb.h0_eq q]
  have z₃ : h0 E ⊤ (-Λ) = 0 := by simp [se.h0_eq ⟨e, Bdl.top, le_top⟩]
  simp only [neg_zero, rk_bot, z, z₁, z₂, z₃] at x y
  rw [f]; linear_combination x + y + ht_sup_add_inf g p + ht_sup_add_inf c.1 b + c.2

variable (n : Neutral N) (c : Neutral C) (l : C ≤ N) (l' : A ≤ N) (on : On S N) (oa : On S A) (oe : On Sᶜ E) (p : 0 ≤ Λ)
include n c l l' on oa oe p

theorem tiltHt_step : tiltHt Λ (C ⊓ A) ≤ rk E * tiltHt Λ A + 2 * Λ * exc C (A ⊔ E) +
    6 * (tiltHt Λ A - tiltHt (Λ / 2) A + exc N A * (tiltHt Λ E - tiltHt (Λ / 2) E)) := by
  obtain ⟨B, b, le, o, e⟩ := exists_tiltHt p n l'
  obtain ⟨J, j, o', e'⟩ := exists_tiltHt' p E
  replace o := o S on oa
  replace o' := o' _ oe
  have h₁ := ht_le n c b j l le (by sites) (by sites) (slopesLe_of_tiltHt p e _) (slopesLe_of_tiltHt p e' _)
  have h₂ := Cut.exc_sup_le_of_indep (B := B) (E := E) (E' := J) l l' (by sites)
  grw [excess_le_dist₂ A, excess_le_dist₂ E, dist_comm A, dist_comm E] at h₂
  · have h₃ : ht B ≤ tiltHt Λ A := by linarith [mul_nonneg p (dist_nonneg (x := B) (y := A))]
    have h₄ := h₃.trans (tiltHt_le_dist p n A)
    rw [dist_comm, dist_of_le l', ← excess_of_ge₂ l'] at h₄
    grw [tiltHt_le p (Bdl.inf c.1 b), dist_inf_inf, dist_self]
    linarith [mul_le_mul_of_nonneg_left h₂ p, mul_le_mul_of_nonneg_left h₃ (rk_nonneg E), mul_le_mul_of_nonneg_left h₄ (dist_nonneg (x := J) (y := E)),
      mul_le_mul_of_nonneg_right (abs_le.1 (abs_rk_sub_le J E)).2 (ht_nonneg b), dist_of_tiltHt p b e,
      mul_le_mul_of_nonneg_left (dist_of_tiltHt p j e') (exc_nonneg N A)]
  all_goals simp

theorem tiltHt_cut (m : ℕ) : m * tiltHt (Λ / 2 ^ m) (C ⊓ A) ≤
    m * (rk E * tiltHt Λ A + 2 * Λ * exc C (A ⊔ E)) + 6 * (tiltHt Λ A + exc N A * tiltHt Λ E) := by
  induction m generalizing Λ with
  | zero => simpa using add_nonneg (tiltHt_nonneg p A) (mul_nonneg (exc_nonneg N A) (tiltHt_nonneg p E))
  | succ m h =>
    have q : 0 ≤ Λ / 2 := by positivity
    have h := h q
    rw [div_div, ← pow_succ'] at h
    push_cast
    linarith [tiltHt_step n c l l' on oa oe p, tiltHt_mono (by positivity) (div_le_self p (one_le_pow₀ (n := m + 1) one_le_two)) (C ⊓ A),
      mul_le_mul_of_nonneg_left (tiltHt_mono q (half_le_self p) A) (mul_nonneg m.cast_nonneg (rk_nonneg E)),
      mul_nonneg m.cast_nonneg (mul_nonneg p (exc_nonneg C (A ⊔ E)))]

end World

theorem tilt_cut {Ω : Lin} [Tensor Ω] [Complete Ω] {k F : SubField Ω} (h : Height k F) {V X C : Sys Ω} {η Λ : ℝ} {j : ℕ} (r : k.Rich)
    (cut : Sys.IsCut k V j η C X) (x : X.Over k F) (v : V.Over k F) (p : 0 ≤ Λ) (m : ℕ) : m * (C.rank * h.tilt C (Λ / 2 ^ m)) ≤
      X.rank * (m * ((1 - V.rank) ^ j * h.tilt X Λ + 2 * Λ * η) + 6 * (h.tilt X Λ + j * V.rank * h.tilt V Λ)) := by
  obtain ⟨J, C, N, A, b, c, rfl, rfl⟩ := cut
  have ⟨n, a, _⟩ := Sys.over_sys.1 x
  have fn := h.le n
  have fc := h.le c.const
  have blade (l : Fin j) : F (J l) ∧ tiltHt Λ (h.emb (J l)) ≤ V.rank * h.tilt V Λ := by
    obtain ⟨M, B, Z, m, z, -, rfl, e⟩ := Cut.exists_fill r v.source
    obtain ⟨g, -, e⟩ := sys_eq_iff.1 (e.trans (b.copy l).symm)
    have b := (Sys.over_sys.1 v).2.1
    have f : F (M ⊓ B ⊔ Z) := Class.sup _ (F.inf (h.le m) b) (h.le z)
    rw [← e, h.emb.map_perm g f, tiltHt_perm, Sys.rank_sys, h.excess_mul_tilt_eq_tiltHt m b p, h.emb.map_sup (F.inf (h.le m) b) (h.le z), h.emb.map_inf (h.le m) b]
    exact ⟨F.perm_mem g f, tiltHt_sup_neutral p (h.neutral z) _⟩
  have all (s : Finset (Fin j)) : F (s.inf J) ∧ tiltHt Λ (h.emb (s.inf J)) ≤ ∑ _ ∈ s, V.rank * h.tilt V Λ := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨Class.top _, by rw [inf_empty, h.emb.map_top, tiltHt_neutral p Neutral.top, sum_empty]⟩
    | cons l s _ q =>
      rw [inf_cons, sum_cons, h.emb.map_inf (blade l).1 q.1]
      exact ⟨F.inf (blade l).1 q.1, (tiltHt_inf_le p ..).trans (add_le_add (blade l).2 q.2)⟩
  have ⟨f, t⟩ := all univ
  obtain ⟨S, o, o'⟩ := Indep.exists_common (X := ![N, A]) (Y := J) (Fin.forall_fin_two.2 ⟨c.source, c.kernel⟩)
  have e := (c.quot n le_rfl fun l => (c.source l).inf_left (c.kernel l)).excess_le_of_isCut
  rw [← h.emb.exc_apply_apply fc (Class.sup _ (F.inf fn a) f), h.emb.map_sup (F.inf fn a) f, h.emb.map_inf fn a] at e
  have le := h.emb.mono fc fn c.le
  have := tiltHt_cut (h.neutral n) (h.neutral c.const) le inf_le_left (h.on fn (o 0)) (Class.inf _ (h.on fn (o 0)) (h.on a (o 1)))
    (h.on f (Class.finsetInf _ fun l _ => o' l)) p m
  rw [← inf_assoc, inf_eq_left.2 le, Hulls.excess_self_inf₃, h.emb.exc_apply_apply fn a, h.emb.rk_eq f, b.rk_inf, ← h.excess_mul_tilt_eq_tiltHt n a p,
    ← h.excess_mul_tilt_eq_tiltHt c.const a (by positivity)] at this
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Sys.rank_sys] at t this ⊢
  linarith [mul_le_mul_of_nonneg_left t (exc_nonneg N A), mul_le_mul_of_nonneg_left e (mul_nonneg m.cast_nonneg p)]

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X V C : ∀ n, Sys (Ω n)} {j : I → ℕ} {σ τ : ℝ}

theorem deg_cut (h : 𝓕.IsCut V j σ C X) (t : 𝓕.Timed V j τ) (s : 0 < σ) (x : 𝓕.Rational X) (v : 𝓕.Rational V) (i) :
    𝓕.deg C i ≤ Real.exp (-τ) * 𝓕.deg X i / σ := by
  refine deg_le_of_tilt fun Λ => (le_div_iff₀' s).2 ?_
  have key (m : ℕ) : m * (σ * 𝓕.tilt C i Λ) ≤ m * (Real.exp (-τ) * 𝓕.deg X i) + 6 * (𝓕.deg X i + τ * 𝓕.deg V i) := by
    have := t.nonneg
    grw [← x.tilt_le i (Λ * 2 ^ m), ← v.tilt_le i (Λ * 2 ^ m)]
    have l := (Λ * 2 ^ m).cast_nonneg (α := ℝ)
    have e (u : ℝ) : (Λ * 2 ^ m : ℕ) * u / 2 ^ m = Λ * u := by push_cast; field_simp
    generalize ((Λ * 2 ^ m : ℕ) : ℝ) = P at l e
    obtain ⟨η, -, zero, c⟩ := exists_slow_pos h.cut
    have tx := x.over.tendsto_tilt i l
    refine (le_of_tendsto_of_tendsto ((h.share.mul ((h.over_left s).tendsto_tilt i Λ.cast_nonneg)).const_mul _)
      ((((t.tendsto_pow.mul tx).add (zero.const_mul (2 * P))).const_mul (m : ℝ)).add ((tx.add (t.time.mul (v.over.tendsto_tilt i l))).const_mul 6)) ?_).trans (by simp)
    filter_upwards [c, x.over, v.over] with n c x v
    have u := 𝓕.unit_pos n
    have := x.pos
    convert div_le_div_of_nonneg_right (tilt_cut ((𝓕.term n).height i) (𝓕.term n).rich c x v (𝓕.mul_unit_nonneg_for_price l n) m) (mul_pos x.pos u).le using 1
    · rw [e]; field_simp
    · field_simp
  refine not_lt.1 fun n => ?_
  obtain ⟨m, lt⟩ := exists_nat_gt (6 * (𝓕.deg X i + τ * 𝓕.deg V i) / (σ * 𝓕.tilt C i Λ - Real.exp (-τ) * 𝓕.deg X i))
  linarith [(div_lt_iff₀ (sub_pos.2 n)).1 lt, key m]

end
end Maass.Varieties.Growth

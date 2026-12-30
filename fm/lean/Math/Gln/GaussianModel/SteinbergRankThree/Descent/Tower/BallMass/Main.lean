import Gln.GaussianModel.RankTwo.Multipliers.Balls.Centre
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Axioms
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.BallMass.HammingIdealPowers

namespace SteinbergRankThree.Descent.Tower
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology
open RankTwoForms (Fun Surf SubsystemClass subsystemClassMk Centre)
open RankTwoForms.Surf RankTwoForms.SubsystemClass RankTwoForms.SubsystemClass.Blocks

variable {K K' L : RankTwoForms.Ground} {X I : SubsystemClass (Fun K.k)} {β r : ℝ}

theorem Inside.within (h : Inside K β X I) (x : K.S.FixedSub X) (i : K.S.Ideal I) (l : β < 1) : Mass.Within K.S (1 - β) X I := by
  obtain ⟨S, Z, N, A, B, Z', N', A', R, ⟨rfl, rfl⟩, ⟨z, n, -, o⟩, ⟨b, le, r⟩, c, rel, h⟩ := h
  obtain ⟨kz, lz, kn, -, p⟩ := over_subsystemClassMk.1 x.1
  replace p := (mul_pos (sub_pos.2 l) p).trans_le r
  have y : K.S.FixedSub (subsystemClassMk Z N B) :=
    ⟨over_subsystemClassMk.2 ⟨kz, lz, kn, b.1, p⟩, by rw [whole_subsystemClassMk]; exact fixed_sys.2 ⟨kn, b.1, p, Class.inf _ (subsheaf_const kn) b⟩⟩
  exact ⟨Z, N, A, B, rfl, y, le, r, Mass.localShare_nonpos y i ⟨z, n, o⟩ c rel h⟩

namespace Mass

noncomputable def divisor (X : SubsystemClass (Fun K.k)) (r : ℝ) : K.S.SystemClass₂ := limUnder atTop fun n : ℕ => (n : ℝ)⁻¹ • K.S.div (term X r n)

theorem divisor_eq (x : K.S.FixedSub X) (p : 0 ≤ r) (l : r < X.share) : divisor X r = K.S.cls X.whole - limit K.S X r := (tendsto_div x p l).limUnder_eq

theorem divisor_map (f : K.Hom L) (x : K.S.FixedSub X) (p : 0 ≤ r) (l : r < X.share) : divisor (f.subsystemClassMap X) r = f.cl (divisor X r) :=
  Tendsto.limUnder_eq <| ((f.cl.continuous.tendsto _).comp (divisor_eq x p l ▸ tendsto_div x p l)).congr fun n => by
    rw [Function.comp, map_smul, f.change.cl_div (x.hamming ..), SitedFieldEmbedding.subsystemMap_hamming]

theorem dot_sub_eq {P} (x : K.S.Fixed P) (z : Centre K L) (z' : Centre K K') (p : 0 ≤ r) (l : r < (z.vanishing P).share) (α) :
    dot (z.cl α - divisor (z.vanishing P) r) (z.cl α - divisor (z.vanishing P) r) =
      dot (z'.cl α - divisor (z'.vanishing P) r) (z'.cl α - divisor (z'.vanishing P) r) := by
  obtain ⟨M, w, e⟩ := Centre.exists_least K
  have {L} (v : Centre K L) : ∃ f : M.Hom L, v.cl α - divisor (v.vanishing P) r = f.cl (w.cl α - divisor (w.vanishing P) r) := by
    obtain ⟨f, c, e⟩ := e _ v
    exact ⟨f, by rw [← e _ x.isOver, divisor_map f (w.fixed_vanishing x) p (z.share_vanishing w x.isOver ▸ l), map_sub, ← RankTwoForms.Ground.Hom.cl_comp, c]⟩
  obtain ⟨f, a⟩ := this z
  obtain ⟨g, b⟩ := this z'
  rw [a, b, f.change.dot_cl, g.change.dot_cl]

theorem dot_sub_le {e ξ V : K.S.SystemClass₂} {c δ : ℝ} (n : Nef ξ) (b : ∀ i, ξ.1 i ≤ c) (c0 : 0 < c) (z : 0 ≼ e) (l : e ≼ V) (d0 : 0 ≤ δ) (d1 : δ ≤ 1)
    (h : c * δ ≤ dot ξ e) : letI α : K.S.SystemClass₂ := (V.1 + 1, 0); dot (α - e) (α - e) + δ ^ 2 / 2 ≤ dot α α := by
  have z (i) : 0 ≤ e.1 i := z.1 i
  have l (i) : e.1 i ≤ V.1 i := l.1 i
  have s : ‖ξ.2‖ ≤ c := by linarith [n.norm_snd_le, b 0, b 1]
  have : δ ≤ e.1 0 + e.1 1 + 2 * ‖e.2‖ := le_of_mul_le_mul_left (h.trans <| by
    unfold dot
    linear_combination 2 * (neg_le_abs _).trans (abs_real_inner_le_norm ξ.2 e.2) + 2 * ‖e.2‖ * s +
      mul_le_mul_of_nonneg_right (b 0) (z 1) + mul_le_mul_of_nonneg_right (b 1) (z 0)) c0
  rw [RankTwoForms.Surf.dot_self, RankTwoForms.Surf.dot_self]
  simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Pi.add_apply, Pi.one_apply, zero_sub, norm_neg, norm_zero]
  nlinarith [sq_nonneg (‖e.2‖ - δ / 2), z 0, z 1, l 0, l 1]

end Mass

namespace Members
open Mass
variable (M : Members K)

noncomputable def prod (s : Multiset ℕ) : Sys (Fun K.k) := (s.map fun m => sys ⊤ (M.member m)).prod

theorem prod_cons (m s) : M.prod (m ::ₘ s) = sys ⊤ (M.member m) * M.prod s := by simp [prod]

theorem fixed_member (m) : K.S.Fixed (sys ⊤ (M.member m)) := fixed_sys.2
  ⟨Class.top _, (M.subsheaf m).1, (exc_nonneg ..).lt_of_ne' fun h => M.ne_top m (top_unique (excess_eq_zero₂.1 h)), by simpa using M.subsheaf m⟩

theorem fixed_prod (s) : K.S.Fixed (M.prod s) := by
  induction s using Multiset.induction with
  | empty => exact .one
  | cons m s h => rw [prod_cons]; exact (M.fixed_member m).mul h

theorem within_prod (z : Centre K L) {I} (i : L.S.Ideal I) (l : β < 1) {s : Multiset ℕ} (h : ∀ m ∈ s, Inside L β (z.vanishing (sys ⊤ (M.member m))) I) :
    Within L.S ((1 - β) ^ s.card) (z.vanishing (M.prod s)) I := by
  induction s using Multiset.induction with
  | empty =>
    refine pow_zero (1 - β) ▸ within_of_share i (z.fixed_vanishing .one) ?_
    rw [show M.prod 0 = sys ⊤ ⊥ from rfl, z.vanishing_sys (Class.top _) (Class.bot _), inf_bot_eq, z.const_value (Class.bot _)]; simp
  | cons m s ih =>
    rw [Multiset.forall_mem_cons] at h
    rw [prod_cons, z.vanishing_mul (M.fixed_member m).isOver (M.fixed_prod s).isOver, Multiset.card_cons, pow_succ']
    exact (h.1.within (z.fixed_vanishing (M.fixed_member m)) i l).add i (ih h.2) (pow_nonneg (sub_pos.2 l).le _)

variable {M}

theorem Holder.exists_dot_le (h : M.Holder) (s : Multiset ℕ) : ∃ (C : ℕ) (α : K.S.SystemClass₂), ∀ {L} (z : Centre K L) {r : ℝ}, 0 < r →
    4 * r < (z.vanishing (M.prod s)).share → letI ξ := z.cl α - divisor (z.vanishing (M.prod s)) r; dot ξ ξ + r ^ C ≤ dot α α := by
  obtain ⟨C, h⟩ := h s.toFinset
  obtain ⟨b, b0, h⟩ := (nhdsGT_basis 0).eventually_iff.1 h
  have small (c : ℝ) {b : ℝ} (p : 0 < b) : ∀ᶠ j in atTop, c * (1 / 2) ^ j < b :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul c).eventually_lt_const (by simpa)
  obtain ⟨j, j₁, j₂, j₃⟩ := ((small (1 / 2) b0).and ((small s.card one_half_pos).and (small (4 * (C + 1)) one_pos))).exists
  have P := M.fixed_prod s
  refine ⟨(j + 1) * (C + 1) * 2 + 1, ((K.S.cls (M.prod s)).1 + 1, 0), fun {L} z r p room => ?_⟩
  rw [dot_sub_eq P z K.centre p.le (by linarith)]
  rw [z.share_vanishing K.centre P.isOver] at room
  have x := K.centre.fixed_vanishing P
  have half : r ≤ 1 / 2 := by linarith [x.1.share_le_one]
  replace room : r < (K.centre.vanishing (M.prod s)).share := by linarith
  replace j₁ : r ^ (j + 1) < b := by grw [half, pow_succ']; exact j₁
  replace j₂ : s.card * r ^ j < 1 / 2 := by grw [half]; exact j₂
  replace j₃ : 4 * (C + 1) * r ^ j ≤ 1 := by grw [half]; exact j₃.le
  have β0 := pow_pos p (j + 1)
  have β1 : r ^ (j + 1) < 1 := pow_lt_one₀ p.le (by linarith) j.succ_ne_zero
  obtain ⟨I, i, norm, vol, inside⟩ := h ⟨β0, j₁⟩
  have w := (M.within_prod K.centre i β1 fun m l => inside m (Multiset.mem_toFinset.2 l)).le_divisor i x (pow_nonneg (sub_pos.2 β1).le _)
    (pow_le_one₀ (by linarith) (by linarith)) (by
      have := one_add_mul_sub_le_pow (a := 1 - r ^ (j + 1)) (by linarith) s.card
      linear_combination this + r * j₂) room
  have nef := (nef_cls (S := (K.upow (hyperfilter ℕ)).S) I.whole).add (nef_cls I.sub)
  have key := dot_sub_le (c := 2 * (C + 1)) (δ := (r ^ (j + 1)) ^ (C + 1)) (V := (K.upow _).S.cls (K.centre.vanishing (M.prod s)).whole)
    (e := divisor (K.centre.vanishing (M.prod s)) r) nef (fun a => by
      have u := (Real.le_norm_self _).trans ((norm_le_pi_norm _ a).trans ((norm_fst_le _).trans norm))
      have v := (i.div_eq ▸ RankTwoForms.Surf.div_nonneg i.1).1 a
      simp only [Prod.fst_add, Prod.fst_sub, Prod.fst_zero, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at v ⊢
      linarith) (by positivity)
    ((limit_le x p.le room).congr (by rw [divisor_eq x p.le room]; module)) ((nef_limit x p.le room).nonneg.congr (by rw [divisor_eq x p.le room]; module))
    (by positivity) (pow_le_one₀ β0.le β1.le) <| by
      rw [divisor_eq x p.le room]
      refine le_trans ?_ (w.dot nef)
      simp only [i.div_eq, dot_smul_right, dot_sub_right, dot_add_left, RankTwoForms.Surf.dot_comm (Surf.cls _ I.sub) (Surf.cls _ I.whole)]
      linear_combination r / 2 * vol + r / 2 * (r ^ (j + 1)) ^ C * j₃
  have e : K.centre.cl ((K.S.cls (M.prod s)).1 + 1, 0) = (((K.upow _).S.cls (K.centre.vanishing (M.prod s)).whole).1 + 1, 0) := by
    rw [Centre.whole_vanishing, RankTwoForms.Balls.cls_map _ P]; ext <;> simp
  rw [← e, K.centre.change.dot_cl] at key
  refine le_trans (add_le_add le_rfl ?_) key
  rw [pow_succ, pow_mul, pow_mul]
  linear_combination ((r ^ (j + 1)) ^ (C + 1)) ^ 2 * half

end Members
end SteinbergRankThree.Descent.Tower

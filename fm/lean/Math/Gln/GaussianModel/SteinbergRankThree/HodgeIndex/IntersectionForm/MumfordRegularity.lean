import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.IntersectionForm.PackingKernel
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.IntersectionForm.Relations

noncomputable section

namespace SteinbergRankThree.Hodge.Form
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Family Hulls

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω}

section
variable {s J e δ ε c : ℝ} {r : ℕ} {N A C : Ω.Sub Unit} {X W S Q : Sys Ω} {K : List V.points.Pt → Sys Ω}

theorem covers_sup (c : V.const C) (p : 0 < exc N A) (small : exc C A ≤ δ * exc N A) : Sys.Covers V.const δ (sys N A) (sys (N ⊔ C) A) := by
  intro M m Λ l
  obtain ⟨P, B, S, n, a, o, -, oP, oB, rfl⟩ := M.exists_apart₄ N A C C
  obtain ⟨k, -, z⟩ := Sys.over_sys.1 m
  have := unnormalisedHull_nonneg (k := V.const) (N := (N ⊔ C) ⊓ P) (A := A ⊔ B) l
  rw [Sys.hull_eq_div, Sys.hull_eq_div, Sys.rank_mul, Sys.rank_mul, sys_mul n a oP oB, sys_mul (Class.sup _ n o) a oP oB]
  simp only [Sys.rank_sys, Sys.raw_sys_eq_unnormalisedHull]
  grw [← excess_mono₃ (le_sup_left (a := N) (b := C)) (le_refl A), (On.indep_compl n oP).sup_inf (On.indep_compl o oP), unnormalisedHull_sup_le l,
    unnormalisedHull_le_mul (V.const.inf c k) l, excess_inf_sup_of_on_compl₂ o a oP oB, small]
  exact le_of_eq (by field)

theorem cut_isSub (h : Hodge.IsCut V.const δ 1 W X S) : S.IsSub V.const (X * sys W.source ⊥) := by
  obtain ⟨T, N, A, N', A', C, n, a, n', -, rfl, rfl, c, l, rfl, -⟩ := isCut_one.1 h
  obtain ⟨f, q, -⟩ := Sys.exists_perm N' A'
  rw [q, show sys (perm f N') ⊥ = sys N' ⊥ by simpa using sys_perm f N' ⊥, sys_mul n a n' (Class.bot _), sup_bot_eq]
  exact Sys.isSub_sys c l A

theorem CodimAtPointsGeCost.mul_const (h : CodimAtPointsGeCost V s J δ r c X) (q : IsConst V Q) : CodimAtPointsGeCost V s J δ r c (X * Q) :=
  fun Q' K q' => mul_assoc X Q Q' ▸ h _ K (q.mul q')

variable (V) in
def Within (s J e : ℝ) (X : Sys Ω) (K : List V.points.Pt → Sys Ω) : Prop :=
  ∃ N A Y U, Small V s J e N A Y ∧ IsNew V.const U ∧ (∀ E, U E ≤ meet N Y E) ∧ sys N A = X ∧ (fun E => sys (U E) A) = K

theorem Vanishes.within (h : Vanishes V s J e X K) : Within V s J e X K :=
  have ⟨N, A, Y, h, q⟩ := h
  ⟨N, A, Y, _, h, ⟨h.meet, Site.exists_large (h.eventually_lies.mono fun _ => Lies.meet)⟩, fun _ => le_rfl, q⟩

theorem Within.isSub (h : Within V s J e X K) (E) : (K E).IsSub V.const X := by
  obtain ⟨N, A, Y, U, -, u, l, rfl, rfl⟩ := h
  exact Sys.isSub_sys (u.mem E) ((l E).trans meet_le) A

theorem Within.step [Complete Ω] {e'} (v : Within V s J (e * X.rank) X K) (x : 0 < X.rank) (w : W.Over V.const V.field) (d : 0 ≤ δ)
    (cut : Hodge.IsCut V.const δ 1 W X S) (costs : CodimAtPointsGeCost V s J ε r c S) (small : e * X.rank * W.size ≤ ε * S.rank) (sum : e + δ ≤ e') :
    ∃ L, Within V s J (e' * (X * W).rank) (X * W) L ∧ ∀ᶠ E in lists V.points.generic r,
      (X * W).size - (L E).size + c * S.rank ≤ (X.size - (K E).size) * W.size ∧
        (X.rank ≤ 2 * (K E).rank → (X * W).rank ≤ 2 * (L E).rank ∧ Sys.Covers V.const (2 * δ) (K E * W) (L E)) := by
  obtain ⟨N, A, Y, U, h, ⟨u, T, t, oU⟩, le, rfl, rfl⟩ := v
  obtain ⟨R, cR, o, sub⟩ := Site.exists_large (h.eventually_lies.and (show ∀ᶠ S in Site.large, T ⊆ S from ⟨T, t, fun _ l _ => l⟩))
  replace oU (E) := On.mono (oU E) sub
  obtain ⟨M, B, C, oM, oB, rfl, k, l, rfl, share⟩ := exists_cut_off cut cR
  obtain ⟨m, b, p⟩ := Sys.over_sys.1 w
  have z := ((h.mul (.zero h.price m (Class.bot _)) cR o ⟨oM, Class.bot _, fun _ => oM⟩).restrict k).vanishes
  have y := (h.mul (.zero h.price m b) cR o ⟨oM, oB, fun _ => oM⟩).mono (add_zero s).ge le_rfl
  rw [sup_bot_eq] at z
  simp only [Sys.rank_mul, Sys.rank_sys, Sys.size_mul, Sys.size_sys] at small x share ⊢
  replace le (E) := le_meet_iff.1 (le E)
  refine ⟨_, ⟨_, _, _, fun E => U E ⊓ M ⊔ C, (y.sup (.old h.price y.source y.kernel k l)).mono le_rfl ?_,
    (IsNew.inf ⟨u, R, cR, oU⟩ (.const m)).sup (.const k), fun E => le_meet_iff.2 ⟨sup_le (inf_le_inf_right _ (le E).1) l,
      fun y i => by dsimp only; grw [(le E).2 y i]⟩, (sys_mul o.1 o.2 oM oB).symm, rfl⟩, ?_⟩
  · rw [Sys.rank_sys]; linear_combination share + exc N A * exc M B * sum
  filter_upwards [costs.le (z.mono (add_zero s).ge (by simpa))] with E z
  simp only [Sys.rank_sys, Sys.size_sys] at z ⊢
  have q := excess_inf_sup_of_on_compl₂ (oU E) o.2 oM oB
  refine ⟨?_, fun half => ⟨?_, ?_⟩⟩
  · have : U E ⊓ M ⊓ C ≤ meet C (fun y => Y y ⊓ M ⊓ C) E := le_meet_iff.2 ⟨inf_le_right, fun y i => by grw [(le E).2 y i]⟩
    linarith [rk_mono this, rk_sup_add_inf (U E ⊓ M) C, (On.indep_compl (oU E) oM).rk_inf]
  · grw [← le_sup_left (a := U E ⊓ M), q, half, mul_assoc]
  · rw [sys_mul (oU E) o.2 oM oB]
    exact covers_sup k (q ▸ mul_pos (by linarith) p) (by grw [share, q, half]; linarith)

end

variable [Complete Ω] {𝓕 : Family V} {P : Packing} {X W G S : ℕ → Sys Ω} {Z : ℕ → List V.points.Pt → Sys Ω} {t : ℚ}

theorem Packing.Thin.mumford (h : P.Thin 𝓕) (t0 : 0 < t) (x : 𝓕.Rational X) (z : P.IsIdeal 𝓕 t X Z) (w : 𝓕.Rational W)
    (size : ∀ᶠ n in 𝓕.𝒰, (W n).size = 2 * (W n).rank) (g : 𝓕.Rational G) (cut : 𝓕.IsCut 1 W G S 1) :
    ∀ᶠ p in bases 𝓕, ∀ (Q : ℕ → Sys Ω) K, (∀ᶠ n in 𝓕.𝒰, IsConst V (Q n)) → P.IsIdeal 𝓕 t (fun n => (p n).1 * (X * G * Q) n) K →
      P.Tight 𝓕 p (t ^ 2) (fun n => (p n).1 * (X * G * Q) n) K →
        ∀ j : ℕ, ∀ᶠ E in P.generic 𝓕, ∀ Λ ≥ 0, 𝓕.hull (X * G * W ^ j) Λ ≤ 𝓕.hull ((fun n => K n (E n)) * W ^ j) Λ + t ^ 2 := by
  have share := cut.share
  simp only [pow_one] at share
  have s : 𝓕.Rational S := HasShare.rational (X := G * fun n => sys (W n).source ⊥) ⟨(cut.cut 1 one_pos).mono fun _ => cut_isSub,
    (share.div_const 2).congr' (size.mono fun n e => by simp only [Pi.mul_apply, Sys.rank_mul, Sys.rank_sys, excess_bot₂, show rk _ = _ from e]; ring)⟩
      (g.mul (null_const (w.over.mono fun _ o => Sys.over_sys.2 ⟨o.1, Class.bot _, o.pos.trans_le (excess_mono₃ le_rfl bot_le)⟩)).rational) (by simp)
  have y (j : ℕ) := ((x.mul g).mul (w.pow j)).over
  filter_upwards [bases_isBase 𝓕, eventually_countable_forall.2 fun j => eventually_bases_dominate (y j),
    eventually_countable_forall.2 fun j => h.eventually_codimAtPointsGeCost t0 (x.mul ((w.pow j).mul s)) (z.mul_right ((w.pow j).mul s).over)] with p b late costs Q K q i tight j
  have all : ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, ∃ L, let Y := (p n).1 * (X * G * Q) n * W n ^ j
      Within V (P.order 𝓕 t n) (P.J n) (ε * Y.rank) Y L ∧ ∀ᶠ E in P.lists V n, Y.size - (L E).size ≤ (t ^ 2 + ε) * ((p n).2 * 𝓕.unit n ^ 2) * Y.rank ∧
        Y.rank ≤ 2 * (L E).rank ∧ Sys.Covers V.const ε (K n E * W n ^ j) (L E) := by
    induction j with
    | zero =>
      intro ε e
      filter_upwards [i.vanishes ε e, tight ε e, i.generates _ one_half_pos] with n v a b
      simp only [pow_zero, mul_one]
      exact ⟨_, v.within, (a.and b).mono fun E h => ⟨h.1, by linarith [h.2], (Sys.Covers.refl _ _).mono e.le⟩⟩
    | succ j ih =>
      intro ε e
      obtain ⟨δ, d, costs⟩ := costs j (t ^ 2 - ε / 4) (by linarith)
      obtain ⟨τ, τ0, τ1, τ2⟩ : ∃ τ > 0, τ ≤ δ / 4 ∧ τ ≤ ε / 4 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
      filter_upwards [ih τ τ0, costs, cut.cut τ τ0, q, size, i.over, w.over, g.over, (b.over.mul x.over).mul (w.over.pow j), b.pos,
        share.eventually_const_le one_half_lt_one, (share.const_mul (t ^ 2 - ε / 4)).eventually_const_le (u := t ^ 2 - ε / 2) (by linarith)]
        with n ⟨L, v, l⟩ costs cut q size o w g o' p0 half near
      have κ := mul_pos p0 (𝓕.sq_unit_pos n)
      generalize (p n).2 * 𝓕.unit n ^ 2 = c at *
      obtain ⟨M, m, a, b⟩ : ∃ M : Sys Ω, M.Over V.const V.field ∧ (p n).1 * (X * G * Q) n * W n ^ j = G n * M ∧
        (p n).1 * (X * (W ^ j * S)) n * Q n = S n * M := ⟨_, o'.mul q.over, by simp only [Pi.mul_apply, Pi.pow_apply]; constructor <;> ac_rfl⟩
      replace costs := b ▸ costs.mul_const q
      simp only [pow_succ (W n), ← mul_assoc _ (W n ^ j), a] at v l ⊢
      have := m.pos; have := g.pos; have := w.pos
      obtain ⟨L', v, l'⟩ := v.step (e' := ε) (g.mul m).pos w τ0.le (isCut_mul cut m.source) costs (by
        simp only [Sys.rank_mul, size]
        linear_combination (norm := (apply le_of_eq; field)) (G n).rank * (W n).rank * M.rank * (δ * half + 2 * τ1)) (by linarith)
      refine ⟨L', v, ?_⟩
      filter_upwards [l, l'] with E ⟨u, r, cov⟩ ⟨u', r'⟩
      refine ⟨?_, (r' r).1, ((cov.mul_right w).trans (r' r).2).mono (by linarith)⟩
      simp only [Sys.rank_mul, size] at u u' ⊢
      linear_combination (norm := (apply le_of_eq; field)) u' + 2 * (W n).rank * u + c * (G n).rank * (W n).rank * M.rank * (near + 2 * τ2)
  obtain ⟨e, -, small, all⟩ := exists_slow_pos all
  obtain ⟨L, all⟩ := all.choice
  have eq (n) : (p n).1 * (X * G * Q) n * W n ^ j = (p n).1 * (X * G * W ^ j * Q) n := by simp only [Pi.mul_apply, Pi.pow_apply]; ac_rfl
  simp only [eq] at all
  replace q {F} : ∀ᶠ n in 𝓕.𝒰, (Q n).Over V.const F := q.mono fun _ h => h.over
  have o : 𝓕.Over fun n => (p n).1 * (X * G * W ^ j * Q) n := b.over.mul ((y j).mul q)
  filter_upwards [i.hasShare, seqs_of_eventually (all.mono fun _ => And.right)] with E k l Λ Λ0
  obtain ⟨σ, s⟩ := exists_hasShare (all.mono fun n h => h.1.isSub (E n))
  have oL := s.over o (one_half_pos.trans_le (ge_of_tendsto s.share (by
    filter_upwards [l, o] with n l o using (le_div_iff₀ o.pos).2 (by linarith [l.2.1]))))
  have cov : 𝓕.Covers ((fun n => K n (E n)) * W ^ j) fun n => L n (E n) := fun ε e => by
    filter_upwards [l, small.eventually_le_const e] with n l using l.2.2.mono
  refine le_of_forall_pos_le_add fun ε ε0 => ?_
  have := ((late j).mul_const b (y j) q).hull_le_sub (c := t ^ 2 + ε) Λ0 s (by
    filter_upwards [l, small.eventually_le_const ε0, b.pos, o] with n l le z o
    have := o.pos
    grw [l.1, le])
  rw [(null_const q).hull_mul (y j) Λ0] at this
  linarith [cov.hull_le ((k.over i.over one_pos).mul (w.over.pow j)) oL Λ0, mul_le_of_le_one_left (hull_nonneg oL Λ0) s.le_one]

end SteinbergRankThree.Hodge.Form

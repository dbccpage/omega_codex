import Gln.GaussianModel.SteinbergForms.HodgeMetric.Purity.GeneratorsLengths

noncomputable section

namespace SteinbergForms.Pure

open GaussianFoundations RankTwoForms ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P ι : Type} [Finite ι]

structure Sandwich (C ε : ℝ) (I : K.Mod Unit) (N V : K.Mod ι) (Z : K.Sub ι) (T : K.Mod ι) : Prop where
  le : N ⊔ sub Z ≤ T
  lower : gens (I • N) (V ⊔ sub Z) ≤ ε
  upper : gens (twist C V) (I • T) ≤ ε

theorem cancel_depth {t e x y : ℝ} (p : 0 < t) (q : 0 < e) (h : t / e * x ≤ t * y) : x ≤ e * y := by field_simp at h; exact h

structure Setup (w : Weight P) (Q : K.Sub Unit) (A : P → K.Sub Unit) (μ : ℝ) (Λ : K.Mod Unit) (I : P → K.Mod Unit) (ι : Type) [Finite ι] (g C e t m : ℝ) where
  (U W : Set Site)
  (ν s : ℝ)
  (N V : K.Mod ι)
  Δ : K.Sub ι
  (good strong : Set P)
  pos : 0 < μ ∧ 0 < ν ∧ 0 < g ∧ 0 < e ∧ 0 < rk Q ∧ e ≤ 1 ∧ μ ≤ e * rk Q ∧ 0 ≤ s ∧ 0 < t
  sites : U.Countable ∧ W.Countable ∧ Disjoint U W ∧ On (U ∪ W)ᶜ Q ∧ Lies (U ∪ W)ᶜ Λ ∧ Lies W N ∧ Lies (U ∪ W) V
  within : Λ ≲ ball 0 ∧ N ≲ V ∧ V ≲ ball 0
  nonneg : 0 ≤ C
  span_eq : span Λ = Q
  kernel (y) : On (U ∪ W)ᶜ (A y) ∧ A y ≤ Q ∧ exc Q (A y) = μ
  support : ∃ X : Set Site, X.Countable ∧ ∀ y, On X (A y)
  ideal (y) : Lies U (I y) ∧ ball s ≤ I y ∧ I y ≤ ball (-s)
  balanced : Balanced w Q A μ Λ t e
  le : Δ ≤ span (Λ • V)
  corank : exc (span (Λ • V)) Δ ≤ (1 + e) * ν * rk Q
  prob : w.prob goodᶜ ≤ e
  most : strong ⊆ good ∧ w.prob strongᶜ ≤ m
  sandwich : ∀ y ∈ good, ∃ Z T, On W Z ∧ Lies W T ∧ Z ≤ span V ∧ (V ≲ T ∧ T ≲ ball 0 ⊔ sub Z) ∧ exc (span V) Z = ν ∧
    exc Δ (Z ⊓ Q.pow ι ⊔ span V ⊓ (A y).pow ι) ≤ e * ν * (e * μ) ∧ Sandwich C (e * ν) (I y) N V Z T ∧ (y ∈ strong → t * (g * ν) ≤ len N (twist t T))

namespace Setup

variable {w : Weight P} {Q J J' : K.Sub Unit} {A : P → K.Sub Unit} {μ g C e t m : ℝ} {Λ L B B' M : K.Mod Unit} {I : P → K.Mod Unit}
  (S : Setup w Q A μ Λ I ι g C e t m)

set_option hygiene false in
macro "unpack" : tactic => `(tactic| (
  obtain ⟨pμ, pν, pg, pe, pQ, e₁, thin, ps, pt⟩ := S.pos; obtain ⟨cU, cW, dUW, oQ, oΛ, oN, oV⟩ := S.sites
  obtain ⟨wΛ, wN, wV⟩ := S.within))

theorem bounds (y) : twist S.s Λ ≤ I y * Λ ∧ I y * Λ ≤ twist (-S.s) Λ ∧ span (I y) = ⊤ := by
  unpack
  obtain ⟨_, a, b⟩ := S.ideal y
  simp only [← ball_mul_eq]
  exact ⟨mul_le_mul_of_apart a le_rfl, mul_le_mul_of_apart b le_rfl, by simpa using span.mono a⟩

structure Stage (J : K.Sub Unit) (L : K.Mod Unit) : Prop where
  on : On (S.U ∪ S.W)ᶜ J
  lies : Lies S.Wᶜ L
  le : sub J ≤ L
  le' : L ≤ sub Q
  near : L ≲ twist (-S.s) Λ ⊔ sub J ∧ len L (twist (-S.s) Λ ⊔ sub J) ≤ t * (rk Q - rk J)
  mixed : ∃ X Z, (span S.V ⊓ J.pow ι ≤ Z ∧ exc S.Δ Z ≤ e * S.ν * (rk Q - rk J)) ∧ Z ≤ span (Λ • S.V) ∧
    rk Z = rk (span (Λ • S.V)) - S.ν * (rk Q - rk J) ∧
    (X ≲ Λ • S.V ⊔ sub Z ∧ len X (Λ • S.V ⊔ sub Z) ≤ t * (S.ν * (rk Q - rk J))) ∧
      ∀ B ≤ L, B ≲ ball 0 → Lies S.Wᶜ B → gens (B • S.N) X ≤ e * S.ν * (rk Q - rk J)

theorem start : S.Stage Q (sub Q) := by
  unpack
  exact ⟨oQ, by sites, le_rfl, le_rfl, ⟨by within, by simp [len_of_le]⟩, sub (span (Λ • S.V)), span (Λ • S.V), ⟨by simp [S.span_eq], by rw [exc, sup_of_le_right S.le]; simp⟩, le_rfl, by simp,
    ⟨le_sup_right.within, by simp [len_of_le]⟩, fun B l _ _ => by
      rw [gens_of_le (span_le_iff.1 ?_)]; · simp
      simp only [span_smul, S.span_eq]; grw [wN.span_le, span_le_iff.2 l]⟩

variable {S}

theorem Stage.cons (h : S.Stage J L) {y} (m : y ∈ S.good) (o : On (S.U ∪ S.W)ᶜ J') (a : A y ≤ J') (b : J' ≤ Q) (big : e * μ ≤ exc Q J')
    (onto : twist t Λ ≤ Λ ⊓ sub J ⊔ sub J') :
    S.Stage (J ⊓ J') (L ⊓ (I y * Λ ⊔ sub J')) ∧ rk (J ⊓ J') = rk J - exc Q J' ∧ Q ≤ J ⊔ J' := by
  unpack
  obtain ⟨oJ, oL, l, l', ⟨n, n'⟩, X, Y, ⟨lo, lo'⟩, hi, r, ⟨x, x'⟩, k⟩ := h
  obtain ⟨oI, -, top⟩ := S.ideal y
  obtain ⟨-, up, full⟩ := S.bounds y
  obtain ⟨Z, T, oZ, -, zV, -, ez, δ, sand, share⟩ := S.sandwich y m
  have all : Q ≤ J ⊔ J' := by simpa [S.span_eq] using span.mono (onto.trans (sup_le_sup_right inf_le_right _))
  have eq := rk_inf_eq_rk_sub_excess (sub_le_sub_iff_le.1 (l.trans l')) all
  set Y' := Z ⊓ Q.pow ι ⊔ span S.V ⊓ J'.pow ι
  have prod : (Λ ⊔ sub J') • (S.V ⊔ sub Z) = Λ • S.V ⊔ sub Y' := by
    rw [sup_smul_eq, smul_sup_eq]; simp [Y', S.span_eq, zV, sup_assoc]
  have wE : Λ • S.V ≲ ball 0 := (smul_within (I := Λ) (Y := S.V)).trans wV
  have fr : frk (Λ ⊔ sub J') = exc Q J' := by rw [fibreRank_sup_sub .., S.span_eq]
  have er : exc (span (Λ • S.V)) Y' = exc Q J' * S.ν := by rw [← fibreRank_sup_sub .., ← prod, fibreRank_smul .., fr, fibreRank_sup_sub .., ez]
  have onto' : twist t (Λ • S.V) ≤ Λ • S.V ⊓ sub Y ⊔ sub Y' := by
    grw [← twist_smul, smul_le_left (Y := S.V) onto, sup_smul_eq, sub_smul_eq]
    refine sup_le_sup (le_inf (smul_le_left inf_le_left) ((smul_le_left (Y := S.V) (inf_le_right (a := Λ) (b := sub J))).trans ?_)) (sub_le_sub_iff_le.2 le_sup_right)
    rw [sub_smul_eq]; exact sub_le_sub_iff_le.2 lo
  refine ⟨⟨by sites, by sites, by rw [Hom.map_inf]; exact inf_le_inf l le_sup_right, inf_le_left.trans l', ?_, X ⊓ (Λ • S.V ⊔ sub Y'), Y ⊓ Y',
    ⟨le_inf (lo.trans' (by gcongr; exact inf_le_left)) (le_sup_of_le_right (by gcongr; exact inf_le_right)),
      by grw [a, big] at δ; linarith [excess_inf_le₂ S.Δ Y Y', congr(e * S.ν * $eq)]⟩, inf_le_left.trans hi, ?_,
    (onto_step pt x onto').imp_right fun h => by rw [eq]; rw [er] at h; linarith, fun B l v o => ?_⟩, eq, all⟩
  · obtain ⟨p, q⟩ := onto_step (Z := J') pt n (by simpa [add_comm] using (twist (-S.s)).mono onto)
    have : L ⊓ (I y * Λ ⊔ sub J') ≤ L ⊓ (twist (-S.s) Λ ⊔ sub J') := by gcongr
    rw [span_twist, S.span_eq] at q
    exact ⟨this.trans_within p, (len_mono_left this _ p).trans (by rw [eq]; linarith)⟩
  · rw [rk_inf_eq_rk_sub_excess hi (by simpa only [span_twist, Hom.map_sup, span_sub] using span.mono (onto'.trans (sup_le_sup_right inf_le_right _))), er, r, eq]
    ring
  have wB : B • S.N ≲ ball 0 := (smul_within (I := B) (Y := S.N)).trans (wN.trans wV)
  have h₁ : B • S.N ≤ (Λ ⊔ sub J') • I y • S.N := by
    rw [← mul_smul]; exact smul_le_left (by rw [mul_comm, mul_sup_eq]; simpa [full] using (le_inf_iff.1 l).2)
  have h₂ := gens_mono h₁ prod.le <| (Within.smul (I := Λ ⊔ sub J') (Y' := S.V ⊔ sub Z) .rfl
    ((smul_within (I := I y) (Y := S.N)).trans (wN.trans_le le_sup_left))).trans_le le_sup_left
  have := exc_nonneg Q J'
  grw [gens_smul .., fr, sand.lower] at h₂
  grw [gens_inf_le .., k B (l.trans inf_le_left) v o, h₂, eq]; exact le_of_eq (by ring)

theorem add_le_len (a : sub J ≤ L) (b : sub J' ≤ M) (l : L ⊔ M ≤ sub (J ⊔ J')) :
    len L (B ⊔ twist t L) + len M (B ⊔ twist t M) ≤ len (L ⊓ M) (B ⊔ twist t (L ⊓ M)) := by
  have key {J J'} {L X : K.Mod Unit} (a : sub J ≤ L) (l : L ≤ sub (J ⊔ J')) (x : sub J' ⊓ L ≤ X) (y : X ≤ L) :
      len L (B ⊔ twist t L) = len X (B ⊔ twist t L) := by
    rw [← len_sup_of_le (Y := X) (W := sub J) (le_sup_of_le_right (by simpa using (twist t).mono a))]
    congr 1; refine le_antisymm ?_ (sup_le y a)
    grw [← x, sup_comm, ← sup_inf_assoc_of_le _ a]; simpa using l
  rw [sup_le_iff] at l
  rw [key (X := L ⊓ M) a l.1 (by grw [b, inf_comm]) inf_le_left, key (X := L ⊓ M ⊓ (B ⊔ twist t L)) b (sup_comm J J' ▸ l.2)
    (le_inf (by gcongr) (inf_le_left.trans (le_sup_of_le_right (by simpa using (twist t).mono a)))) (inf_le_left.trans inf_le_right), ← len_inf_eq ..]
  exact len_mono_right _ (by rw [Hom.map_inf]; exact sup_inf_le)

variable (S) [w.IsMean] {ε : ℝ}

theorem exists_stage (wB : B ≲ ball 0) (small : 12 * e ≤ ε) (ε₁ : ε ≤ 1) (no : ε * μ < w fun y => gens (twist t (I y * Λ)) (B ⊔ sub (A y))) :
    ∃ J L, S.Stage J L ∧ rk J ≤ 4 * e * rk Q ∧ t * ε / 2 * min (rk Q - rk J) (ε / 4 * rk Q) ≤ len L (B ⊔ twist t L) := by
  unpack
  by_contra! stop
  suffices ∀ n : ℕ, ∃ J L, S.Stage J L ∧ n * (e * μ) ≤ rk Q - rk J ∧ t * ε / 2 * min (rk Q - rk J) (ε / 4 * rk Q) ≤ len L (B ⊔ twist t L) by
    obtain ⟨n, h⟩ := exists_lt_nsmul (mul_pos pe pμ) (rk Q)
    obtain ⟨J, _, -, k, -⟩ := this n
    rw [nsmul_eq_mul] at h; linarith [rk_nonneg J]
  have pε : 0 < ε := by linarith
  intro n
  induction n with
  | zero => exact ⟨_, _, S.start, by simp, by grw [min_le_left]; simp⟩
  | succ n ih =>
    obtain ⟨J, L, h, r, gain⟩ := ih
    have big := lt_of_not_ge fun k => (stop J L h k).not_ge gain
    set j := fun y => len (Λ ⊓ sub J) (twist t Λ ⊔ sub (A y)) / t
    set x := fun y => gens (twist t (I y * Λ)) (B ⊔ sub (A y))
    have wI (y) : I y * Λ ≲ ball 0 := (S.bounds y).2.1.trans_within (by within)
    have bj (y) : j y ∈ Set.Icc 0 μ := ⟨div_nonneg (len_nonneg _ _) pt.le, by
      simp only [j]; grw [div_le_iff₀' pt, len_mono_left inf_le_left (twist t Λ ⊔ sub (A y)), len_sup_sub pt Λ, S.span_eq, (S.kernel y).2.2]⟩
    have bx (y) : x y ∈ Set.Icc 0 μ := ⟨gens_nonneg .., by
      have := wI y
      simp only [x]; grw [gens_anti _ (le_sup_right (a := B)), generators_le_excess₂ ..]; simp [(S.bounds y).2.2, S.span_eq, (S.kernel y).2.2]⟩
    have mean : μ * (rk J / rk Q - e) ≤ w j := by
      have := S.balanced (Λ ⊓ sub J) inf_le_left
      rw [← len_inf_of_le (inf_le_right (a := Λ)), show twist t Λ ⊓ sub J = twist t (Λ ⊓ sub J) by simp, len_twist_self _ pt.le, Hom.map_inf,
        S.span_eq, span_sub, inf_of_le_right (sub_le_sub_iff_le.1 (h.le.trans h.le'))] at this
      simp only [j, div_eq_inv_mul _ t, w.const_mul]; grw [← this]; field_simp; rfl
    obtain ⟨y, m, grow, more⟩ : ∃ y ∈ S.good, e * μ ≤ j y ∧ (rk Q - rk J < ε / 4 * rk Q → (1 + ε / 2) * μ ≤ j y + x y) := by
      by_contra! k
      by_cases early : rk Q - rk J < ε / 4 * rk Q
      · have := mean_le_of (f := fun y => j y + x y) (a := (1 + ε / 2) * μ) (b := μ + μ) S.prob (fun y m => le_of_not_gt fun l =>
          l.not_gt (k y m (by nlinarith [(bx y).2])).2) (by positivity) (fun y => ⟨add_nonneg (bj y).1 (bx y).1, add_le_add (bj y).2 (bx y).2⟩) (by positivity)
        have l : 1 - ε / 4 ≤ rk J / rk Q := (le_div_iff₀ pQ).2 (by linarith)
        rw [w.map_add] at this; nlinarith
      · have := mean_le_of (a := e * μ) S.prob (fun y m => le_of_not_ge fun l => early (k y m l).1) (by positivity) bj pμ.le
        nlinarith [(lt_div_iff₀ pQ).2 big]
    have := h.on
    obtain ⟨_, aQ, eμ⟩ := S.kernel y
    obtain ⟨J', o, a, b, onto, le⟩ := exists_quotient (N := Λ ⊓ sub J) (T := Λ) (Z := A y) pt (cU.union cW) (le_sup_of_le_left inf_le_left) (S.span_eq ▸ aQ)
    rw [S.span_eq] at b le
    replace le : j y ≤ _ := (div_le_iff₀' pt).2 le
    obtain ⟨new, eq, all⟩ := h.cons m o a b (grow.trans le) onto
    refine ⟨_, _, new, by push_cast; linarith, .trans ?_ <| add_le_len h.le le_sup_right <| (sup_le h.le' (sup_le
      (span_le_iff.1 (by simp [S.span_eq])) (sub_le_sub_iff_le.2 b))).trans (sub_le_sub_iff_le.2 all)⟩
    rcases le_or_gt (ε / 4 * rk Q) (rk Q - rk J) with late | early
    · grw [min_le_right, ← gain, min_eq_right late]; simp
    have := wI y
    have h₁ := gens_sup_sub (twist t (I y * Λ)) B (A y) J'
    have h₂ := le_len_sup_twist (I y * Λ) (B ⊔ sub J') pt.le
    have h₃ : exc J' (A y) = μ - exc Q J' := by rw [← eμ, excess_eq_sub a, excess_eq_sub b, excess_eq_sub aQ]; ring
    rw [Hom.map_sup, twist_sub, ← sup_assoc, len_sup_of_le le_sup_right, sup_right_comm B]
    grw [min_le_left, ← gain, min_eq_left early.le, eq, ← h₂,
      ← show ε / 2 * exc Q J' ≤ gens (twist t (I y * Λ)) (B ⊔ sub J') by nlinarith only [more early, exc_nonneg J' (A y), h₁, h₃, le, pε]]
    linarith

variable {S}

omit [w.IsMean] in
theorem Stage.gens_le (h : S.Stage J L) (r : rk J ≤ 4 * e * rk Q) (l : B ≤ L) (v : B ≲ ball 0) (o : Lies S.Wᶜ B) :
    gens (twist (t / e) B • S.N) (Λ • S.V ⊔ sub S.Δ) ≤ 8 * e * S.ν * rk Q := by
  unpack
  obtain ⟨X, Z, ⟨-, lo⟩, hi, rZ, ⟨x, x'⟩, k⟩ := h.mixed
  have wB : B • S.N ≲ ball 0 := (smul_within (I := B) (Y := S.N)).trans (wN.trans wV)
  have h₁ := (mul_gens_le_len (B • S.N ⊓ X) _ (div_pos pt pe).le (inf_le_right.trans_within x)).trans ((len_mono_left inf_le_right _ x).trans x')
  have h₂ : exc Z S.Δ ≤ 6 * e * S.ν * rk Q := by
    have := S.corank
    rw [excess_eq_sub S.le] at this
    rw [exc] at lo ⊢
    rw [sup_comm]; nlinarith only [this, lo, rZ, r, pν, mul_nonneg (mul_pos pe pν).le (rk_nonneg J)]
  replace h₁ := cancel_depth pt pe h₁
  have wE : Λ • S.V ≲ ball 0 := (smul_within (I := Λ) (Y := S.V)).trans wV
  grw [twist_smul, gens_sup_sub _ _ _ Z, gens_triangle _ (twist (t / e) (B • S.N ⊓ X)), gens_twist, gens_inf, k B l v o, h₁, h₂]
  nlinarith [mul_nonneg (mul_pos pe pν).le (rk_nonneg J)]

variable (S)

omit [w.IsMean] in
theorem exists_inside (h : gens (twist (-C) B • S.N) (Λ • S.V ⊔ sub S.Δ) ≤ 8 * e * S.ν * rk Q) (v : B ≲ Λ) (o : Lies S.Wᶜ B) (o' : Lies S.Wᶜ M)
    (l : twist (t / e) B ≤ M) : ∃ B' ≤ B, B ≲ B' ∧ len B B' ≤ t * ((2 + 12 / g) * rk Q) ∧ ∀ y ∈ S.strong, len B' (I y * Λ ⊔ sub (A y) ⊔ M) ≤ t * ((3 + 12 / g) * μ) := by
  unpack
  have wE : Λ • S.V ≲ ball 0 := (smul_within (I := Λ) (Y := S.V)).trans wV
  have wB : B • S.N ≲ ball 0 := (smul_within (I := B) (Y := S.N)).trans (wN.trans wV)
  let Has (n : ℕ) (B' : K.Mod Unit) := ∃ X, (∃ Δ, sub Δ ≤ X ∧ exc S.Δ Δ ≤ n * μ * (e * S.ν)) ∧
    B' • S.N ≤ X ∧ twist (t / e) (B • S.N) ≤ X ∧ gens (twist C (Λ • S.V)) X ≤ n * μ * (e * S.ν) ∧
    g * S.ν * (len B B' - t * (n * μ)) ≤ len (B • S.N) X
  have bound {n B'} (k : Has n B') (small : n * μ ≤ 2 * rk Q) : len B B' ≤ t * ((2 + 12 / g) * rk Q) := by
    obtain ⟨X, ⟨Δ, a, a'⟩, -, b, c, d⟩ := k
    rw [← gens_twist C] at h; simp only [twist_smul, twist_twist, add_neg_cancel, twist_zero, Hom.map_sup, twist_sub] at h
    have := (gens_mono (le_sup_left (a := B • S.N) (b := twist C (Λ • S.V))) (le_refl X)).trans (gens_sup_le ..)
    have := gens_anti (B • S.N) (sup_le_sup_left a (twist C (Λ • S.V)))
    have := gens_sup_sub (B • S.N) (twist C (Λ • S.V)) Δ S.Δ
    have : gens (B • S.N) X ≤ e * (12 * S.ν * rk Q) := by nlinarith [mul_pos pe pν]
    grw [len_le_mul_gens (by positivity) b, this, small] at d
    field_simp at d ⊢; linarith
  by_contra! no
  have (n : ℕ) (small : n * μ ≤ 2 * rk Q) : ∃ B' ≤ B, (B ≲ B' ∧ Lies S.Wᶜ B') ∧ t * (n * μ) * (3 + 12 / g) ≤ len B B' ∧ Has n B' := by
    induction n with
    | zero => exact ⟨B, le_rfl, ⟨.rfl, o⟩, by simp, ⊤, ⟨S.Δ, by simp⟩, by simp [gens_of_le]⟩
    | succ n ih =>
      replace small : n * μ ≤ 2 * rk Q := by push_cast at small; linarith
      obtain ⟨B', le, ⟨wB', _⟩, long, k⟩ := ih small
      obtain ⟨y, m, gain⟩ := no B' le wB' (bound k small)
      obtain ⟨X, ⟨Δ, a, a'⟩, b, c, d, f⟩ := k
      obtain ⟨Z, T, oZ, oT, -, ⟨vT, wT⟩, -, δ, sand, share⟩ := S.sandwich y (S.most.1 m)
      obtain ⟨oI, low, -⟩ := S.ideal y
      obtain ⟨low', -, full⟩ := S.bounds y
      obtain ⟨nT, zT⟩ := sup_le_iff.1 sand.le
      have := (S.kernel y).1
      have oM : Lies S.Wᶜ (I y * Λ ⊔ sub (A y) ⊔ M) := by sites
      obtain ⟨⟨m₁, m₂⟩, m₃⟩ := (sup_le_iff.1 (le_refl (I y * Λ ⊔ sub (A y) ⊔ M))).imp_left sup_le_iff.1
      generalize I y * Λ ⊔ sub (A y) ⊔ M = M' at *
      have wM : B ≲ M' := (within_twist _ _).trans_le (l.trans m₃)
      have c' : twist (t / e) (B • S.N) ≤ X ⊓ M' • T := le_inf c (by rw [← twist_smul]; exact smul_le_smul_of_apart (l.trans m₃) nT)
      have wX := (within_twist _ _).trans_le c'
      have eq : len B (B' ⊓ M') = len B B' + len B' M' := by rw [len_inf_eq _ _ _ (wB'.inf wM), inf_of_le_right le]
      refine ⟨B' ⊓ M', inf_le_left.trans le, ⟨wB'.inf wM, by sites⟩, by push_cast; linarith, X ⊓ M' • T,
        ⟨_, (Hom.map_inf sub Δ _).trans_le (inf_le_inf a ?_), (excess_inf_le₂ ..).trans ((add_le_add a' δ).trans (by
          grw [mul_le_of_le_one_left pμ.le e₁]; push_cast; linarith))⟩,
        le_inf ((smul_le_left inf_le_left).trans b) (smul_le_smul_of_apart inf_le_right nT), c', ?_, ?_⟩
      · grw [Hom.map_sup, vT.span_le]
        exact sup_le ((smul_le_smul_of_apart m₁ zT).trans_eq' (by simp [full, S.span_eq])) ((smul_le_left (Y := T) m₂).trans_eq' (by simp))
      · have : Λ • I y • T ≤ M' • T := by rw [← mul_smul, mul_comm]; exact smul_le_left m₁
        have k : sub (A y) • twist C S.V ≤ M' • T :=
          (smul_le_left (Y := T) m₂).trans' (by simp only [sub_smul_eq, span_twist]; grw [vT.span_le])
        have fr : frk (Λ ⊔ sub (A y)) = μ := by rw [fibreRank_sup_sub .., S.span_eq, (S.kernel y).2.2]
        have : (Λ ⊔ sub (A y)) • I y • T ≤ M' • T := by
          rw [sup_smul_eq]; exact sup_le this ((smul_le_left (Y := T) m₂).trans_eq' (by simp [full]))
        have := gens_anti ((Λ ⊔ sub (A y)) • twist C S.V) this
        grw [gens_smul .., fr, sand.upper, sup_smul_eq, ← gens_sup, sup_assoc, sup_of_le_right k, gens_sup, smul_twist] at this
        grw [gens_inf_le _ _ _ (by simpa), d, this]; push_cast; linarith
      obtain ⟨O, sO, cO, oO⟩ := Lies.exists_countable (S := S.Wᶜ) (X := B'.prod M') (by sites)
      have h₁ := le_len_smul (L := B') (J := M') pt cO nT zT wT (by sites) (le.trans_within wM)
      have h₂ := len_eq_of_le_left (twist_le B' pt.le) M' (le.trans_within wM)
      have w' : B' ≲ ball 0 := le.trans_within (v.trans wΛ)
      have h₃ : len B' (twist t B' ⊔ M') ≤ t * μ := by
        grw [len_mono_right _ (sup_le_sup_left m₂ _) ((within_twist t _).trans_le le_sup_left), len_sup_sub pt _ _ w', (le.trans_within v).span_le, S.span_eq,
          (S.kernel y).2.2]
      have h₄ := len_mono_left (le_inf (smul_le_left (Y := S.N) le) b) _ (inf_le_left.trans_within (wX.trans_le inf_le_right))
      replace h₁ := (mul_le_mul_of_nonneg_left (share m) (len_nonneg _ _)).trans h₁
      rw [mul_left_comm, mul_le_mul_iff_right₀ pt] at h₁
      rw [eq, len_inf_eq _ _ _ wX]; push_cast; nlinarith only [h₁, h₂, h₃, h₄, f, mul_pos pg pν]
  obtain ⟨a, b⟩ : rk Q ≤ ⌈rk Q / μ⌉₊ * μ ∧ ⌈rk Q / μ⌉₊ * μ ≤ 2 * rk Q := ⟨(div_le_iff₀ pμ).1 (Nat.le_ceil _), by
    grw [Nat.ceil_lt_add_one (by positivity), add_mul, div_mul_cancel₀ _ pμ.ne']; nlinarith⟩
  obtain ⟨B', -, -, long, k⟩ := this _ b
  grw [bound k b, ← a] at long; linarith [mul_pos pt pQ]

theorem exists_best {H : K.Mod Unit} (v : H ≲ Λ) (o : Lies S.Wᶜ H) {p : ℝ} (z : 0 ≤ p) : ∃ M ≤ H, H ≲ M ∧ Lies S.Wᶜ M ∧
    p * (w fun y => gens (twist t M) (I y * Λ ⊔ sub (A y))) ≤ rk Q ∧ ∀ B ≤ H, len B M ≤ p * w fun y => len B (I y * Λ ⊔ sub (A y) ⊔ M) := by
  unpack
  obtain ⟨X, cX, oA⟩ := S.support
  obtain ⟨T, cT, oT⟩ := exists_lies (Λ.prod H)
  obtain ⟨M, a, b, c, d, f⟩ := Pure.exists_best w (N := fun y => I y * Λ ⊔ sub (A y)) (S := (X ∪ T ∪ S.U) ∩ S.Wᶜ) pt (v.trans (within_twist S.s _))
    (fun y => (S.bounds y).1.trans le_sup_left) (v.trans wΛ) z (((cX.union cT).union cU).mono Set.inter_subset_left) (by sites) fun y => by
      have := (S.ideal y).1; have := (S.kernel y).1; have := oA y; sites
  exact ⟨M, a, b, Lies.mono c Set.inter_subset_right, d.trans (by grw [v.span_le, S.span_eq]), f⟩

include S in
theorem generates {η : ℝ} (p : 0 < η) (small : 12 * e ≤ ε) (ε₁ : ε ≤ 1) (tiny : e * (3 + 12 / g + (3 + 12 / g) / η) + m / η < ε ^ 2 / 16) :
    ∃ B, Generates w Q A μ (I · * Λ) B (C + 2 * (t / e) + 2 * t) ε (ε ^ 2 / 16) η := by
  unpack
  set H := twist (-(t / e)) (twist (-S.s) Λ) with eH
  have wH : H ≲ Λ := by simp [H]
  have oH : Lies S.Wᶜ H := by rw [eH]; sites
  obtain ⟨M, l, wM, oM, inside, best⟩ := S.exists_best wH oH (p := rk Q / (η * μ)) (by positivity)
  have vM := l.trans_within (wH.trans wΛ)
  refine ⟨twist t M, span_le_iff.1 (by simpa [S.span_eq] using (l.trans_within wH).span_le), by simpa, by field_simp at inside; linarith, fun B' near => ?_⟩
  refine (w.mono (fun _ => gens_anti _ (sup_le_sup_right (inf_le_right (a := twist t M)) _))).trans ?_
  rw [← gens_inf] at near
  have wB' : twist t M ⊓ B' ≲ ball 0 := inf_le_left.trans_within (by simpa)
  generalize twist t M ⊓ B' = B' at *
  by_contra! no
  set c := C + 2 * (t / e) + t with ec
  obtain ⟨J, L, h, r, fail⟩ := S.exists_stage (B := twist (-c) B') (by simpa) small ε₁ <| no.trans_eq <| congrArg w <| funext fun y => by
    rw [← gens_twist (-c)]; simp only [Hom.map_sup, twist_sub, twist_twist, show -c + (C + 2 * (t / e) + 2 * t) = t by linarith]
  have := h.lies
  have h₁ := h.gens_le r (B := L ⊓ H) inf_le_left (inf_le_right.trans_within (wH.trans wΛ)) (by sites)
  obtain ⟨Y, eY⟩ : ∃ Y, Y = twist (C + (t / e)) (L ⊓ H) := ⟨_, rfl⟩
  have wY : Y ≲ Λ := by simpa only [eY, twist_within_iff] using inf_le_right.trans_within wH
  have oY : Lies S.Wᶜ Y := by rw [eY]; sites
  have deep : twist (t / e) (Y ⊓ twist (-(t / e)) M) ≤ M := by simp
  obtain ⟨B, lB, wB, short, pts⟩ := S.exists_inside (h₁.trans' <| gens_mono (smul_le_left (by grw [inf_le_left, eY, twist_twist]; simp)) le_rfl <|
    ((smul_within (I := twist (t / e) (L ⊓ H)) (Y := S.N)).trans (wN.trans wV)).trans_le le_sup_right) (inf_le_left.trans_within wY) (by sites) oM deep
  have vB := (lB.trans inf_le_left).trans_within wY
  have h₂ := mean_le_of (b := (t / e) * μ) S.most.2 pts (by positivity) (fun y => ⟨len_nonneg _ _, by
    grw [len_le_mul_gens (by positivity) (le_sup_of_le_right (((twist _).mono lB).trans deep)), gens_anti B (le_sup_of_le_left le_sup_right),
      generators_le_excess₂ _ _ (vB.trans wΛ), vB.span_le, S.span_eq, (S.kernel y).2.2]⟩) (by positivity)
  have h₃ := best B (lB.trans (inf_le_left.trans (eY ▸ (twist_le _ (by have := S.nonneg; positivity)).trans inf_le_right)))
  have wYM : Y ≲ M := by simpa only [eY, twist_within_iff] using inf_le_right.trans_within wM
  have h₄ := le_len_sup_twist Y M (div_pos pt pe).le
  grw [len_sup_twist_eq_ker _ _ (by positivity) wYM, len_triangle _ B _ wB ((lB.trans inf_le_left).trans_within wYM), short, h₃, h₂] at h₄
  replace h₄ : gens (twist c (L ⊓ H)) (twist t M) ≤ (e * (2 + 12 / g + (3 + 12 / g) / η) + m / η) * rk Q := by
    rw [← le_div_iff₀' (div_pos pt pe), ← gens_twist t, eY, twist_twist, twist_twist] at h₄
    convert h₄ using 1
    · rw [show t + (t / e) + (C + (t / e)) = c by linarith]
    · field_simp; ring
  have wL : L ⊓ H ≲ ball 0 := inf_le_right.trans_within (wH.trans wΛ)
  have h₅ := gens_triangle (twist c (L ⊓ H)) (twist t M) B' ((twist_within_iff.2 wL).sup (twist_within_iff.2 vM) |>.trans_le le_sup_right)
  rw [← gens_twist (-c), twist_twist, neg_add_cancel, twist_zero] at h₅
  have h₆ : len L (L ⊓ H ⊔ (twist (-c) B' ⊔ twist t L)) ≤ t * (e * rk Q) := by
    have : L ⊓ (H ⊔ sub J) ⊔ twist t L ≤ L ⊓ H ⊔ (twist (-c) B' ⊔ twist t L) := by
      rw [← inf_sup_assoc_of_le _ h.le, sup_assoc, sup_of_le_right (a := sub J) (by simpa using (twist t).mono h.le)]; gcongr; exact le_sup_right
    have k := cancel_depth pt pe ((mul_gens_le_len _ _ (div_pos pt pe).le h.near.1).trans h.near.2)
    grw [sub_le_self _ (rk_nonneg J), ← gens_twist (-(t / e)), twist_twist, neg_add_cancel, twist_zero, Hom.map_sup, twist_sub] at k
    grw [len_mono_right _ this ((within_twist t _).trans_le le_sup_right), len_sup_twist_le _ _ pt.le, gens_inf, ← k]
  have h₇ := len_le_mul_gens (Y := L ⊓ H) (Z := twist (-c) B' ⊔ twist t L) pt.le (le_sup_of_le_right ((twist t).mono inf_le_left))
  grw [gens_anti _ (le_sup_left (b := twist t L))] at h₇
  rw [len_eq_of_le_left (inf_le_left (b := H)) _ ((within_twist t _).trans_le le_sup_right), min_eq_right (by nlinarith only [r, small, ε₁, pQ])] at fail
  grw [h₇, h₆, h₅, h₄, near] at fail
  nlinarith only [fail, tiny, mul_pos pt pQ]

end Setup

end SteinbergForms.Pure

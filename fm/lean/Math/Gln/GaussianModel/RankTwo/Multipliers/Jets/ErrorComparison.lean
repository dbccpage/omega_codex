import Gln.GaussianModel.RankTwo.Multipliers.Jets.GenericPoint
import Gln.GaussianModel.RankTwo.Multipliers.Jets.BaseChange
import Gln.GaussianModel.RankTwo.Multipliers.Balls.SmallBall.FieldIndependence
import Gln.GaussianModel.MaassForms.RichFields.CancellationPoints

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology SubsystemClass Hulls

variable {K L : Ground} {O : Origin K} {B : Ball} {u : ℕ → ℕ} {X P : ℕ → Sys (Fun K.k)} {N A N' A' C : ℕ → (Fun K.k).Sub Unit} {ε : ℝ}

namespace Jets

theorem rational_thick (x : (K.scaled u).Rational X) (t : Tendsto u (hyperfilter ℕ) atTop) {m : ℕ} (p : 0 < m) : (K.scaled (m • u)).Rational X := by
  have o : (K.scaled (m • u)).Over X := x.over
  refine (o.rational (a := fun i => ((K.scaled u).deg X i + 1) / m) fun i Λ => o.tilt_le Λ.cast_nonneg ?_).1
  filter_upwards [x.over.eventually_tilt_le (Λ * m).cast_nonneg ((x.tilt_le i _).trans_lt (lt_add_one _)), t.eventually_ge_atTop 1] with n h l
  have : (K.scaled (m • u)).unit n = m * (K.scaled u).unit n := by
    change 1 * max ((m * u n : ℕ) : ℝ) 1 = m * (1 * max (u n : ℝ) 1)
    rw [max_eq_left (mod_cast Nat.mul_pos p l), max_eq_left (mod_cast l), one_mul, one_mul, Nat.cast_mul]
  rwa [this, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ (mod_cast p.ne'), ← Nat.cast_mul]

theorem exists_cancel {Z : SubsystemClass (Fun K.k)} {W : Sys (Fun K.k)} {G} (z : Z.Over K.S.V.const K.S.V.field) (w : W.Over K.S.V.const K.S.V.field) (g : K.S.V.const G)
    (e : Z.whole = W * sys G ⊥) : ∃ Y : SubsystemClass (Fun K.k), Y.Over K.S.V.const K.S.V.field ∧ Y.whole = W ∧ Y.share = Z.share ∧
      ∀ ψ : K.S.AnySpot, ψ.spot.share Y = ψ.spot.share Z := by
  obtain ⟨S, cs, og⟩ := exists_on G
  obtain ⟨N, A, U, cu, d, n, a, rfl⟩ := W.exists_off cs
  rw [mul_comm, sys_mul_of_disjoint d og (Class.bot _) n a, bot_sup_eq] at e
  obtain ⟨C, rfl⟩ := exists_part e.symm
  obtain ⟨R, cr, oc⟩ := exists_on C
  have ⟨kc, l, _, _, p⟩ := over_subsystemClassMk.1 z
  have ⟨kn, fa, r⟩ := Sys.over_sys.1 w
  have rank : exc (G ⊓ N) A = rk G * exc N A := by rw [inf_comm, excess_inf_eq_mul_rk₂ n a (by sites), mul_comm]
  have g0 : 0 < rk G := (pos_iff_pos_of_mul_pos (rank ▸ p)).2 r
  have ⟨lg, ln⟩ := le_inf_iff.1 l
  obtain ⟨c, i, new⟩ := K.S.V.rich.exists_cancel (Class.bot _) g (bot_lt_iff_ne_bot.2 (mt rk_eq_zero.2 g0.ne')) cs (Class.bot _) og (cu.union cr)
  have key {Ω} [Tensor Ω] {E G C Y : Ω.Sub Unit} (c : Cancel S E G) (e : E = ⊥) (l : C ≤ G) (x : On c.newᶜ C) (y : On (S ∪ c.new)ᶜ Y) :
      exc (c.down C) Y = exc C Y / rk G := by subst e; simp [c.excess_down_left_eq_div x y, l]
  have o : (subsystemClassMk (c.down C) N A).Over K.S.V.const K.S.V.field :=
    over_subsystemClassMk.2 ⟨i.down (Class.bot _) kc, excess_eq_zero₂.1 (by rw [key c rfl lg (by sites) (by sites), excess_eq_zero₂.2 ln, zero_div]), kn, fa, r⟩
  refine ⟨_, o, whole_subsystemClassMk .., by rw [share_subsys, share_subsys, key c rfl lg (by sites) (by sites), rank, div_div], fun ψ => ?_⟩
  obtain ⟨φ, off, -, same⟩ := ψ.spot.exists_copy ((cu.union cr).union (cs.union c.countable))
  have f := Class.inf _ (K.S.V.le kn) fa
  have := φ.on f (by sites) (Class.inf _ n a)
  rw [← same _ o, ← same _ z, φ.share_subsys o (by sites [c.on_down oc]) (by sites) (by sites), φ.share_subsys z (by sites) (by sites) (by sites), inf_assoc,
    φ.map_inf_of_indep (K.S.V.le g) f (by sites) (by sites) (by sites), φ.const g (by sites), excess_inf_right_of_le₂ (φ.base.mono kc g lg),
    c.pmap_down φ.base i (Class.bot _) g kc, key _ φ.base.map_bot (φ.base.mono kc g lg), rank, div_div, φ.base.rk_eq g] <;> rw [Cancel.pmap_new]
  · exact On.mono (φ.base.toPPoint.on kc oc) (by sites)
  · exact On.mono this (by sites)

end Jets

theorem Origin.Small.error_le_of_ranks (h : O.Small B) (z : Centre K L) (t : Tendsto u (hyperfilter ℕ) atTop) {Z : ℕ → (Fun L.k).Sub Unit} {μ : ℕ → ℝ}
    (r : (K.scaled u).Rational fun n => sys (N' n) (A' n))
    (k : ∀ᶠ n in hyperfilter ℕ, 0 < μ n ∧ K.S.V.const (N n) ∧ N n ≤ N' n ∧ N n ⊓ A n ≤ A' n)
    (o : L.OverSub fun n => subsystemClassMk (Z n) (Fun.map z.emb (N n)) (Fun.map z.emb (A n)))
    (a : Tendsto (fun n => exc (N n) (A n) / μ n) (hyperfilter ℕ) (𝓝 1)) (b : Tendsto (fun n => exc (N n) (A' n) / μ n) (hyperfilter ℕ) (𝓝 1))
    (c : Tendsto (fun n => exc (N' n) (A' n) / μ n) (hyperfilter ℕ) (𝓝 1)) :
    O.error z B u (fun n => subsystemClassMk (Z n) (Fun.map z.emb (N n)) (Fun.map z.emb (A n))) ≤
      O.error z B u fun n => subsystemClassMk (Z n) (Fun.map z.emb (N' n)) (Fun.map z.emb (A' n)) := by
  have o₁ : K.OverSub fun n => subsystemClassMk (N n) (N' n) (A' n) := by filter_upwards [k, r.over] with n k r using over_subsystemClassMk.2 ⟨k.2.1, k.2.2.1, Sys.over_sys.1 r⟩
  have o₂ : L.OverSub fun n => subsystemClassMk (Fun.map z.emb (N n)) (Fun.map z.emb (N' n)) (Fun.map z.emb (A' n)) := o₁.mono fun n o =>
    have ⟨c, l, n, a, p⟩ := over_subsystemClassMk.1 o
    by simpa only [z.const_value c] using (Ground.Moving.of_const c n a l).isOver z p
  have o₃ : L.OverSub fun n => subsystemClassMk (Z n) (Fun.map z.emb (N' n)) (Fun.map z.emb (A' n)) := by
    filter_upwards [o, o₂] with n o o' using o'.of_le (over_subsystemClassMk.1 o).1 ((over_subsystemClassMk.1 o).2.1.trans (over_subsystemClassMk.1 o').2.1)
  have gen := tendsto_nhds_unique (h.tendsto_share z t o₁ (by simpa only [whole_subsystemClassMk] using r))
    ((b.div c one_ne_zero).congr' (k.mono fun n k => by simp only [Pi.div_apply, share_subsys, div_div_div_cancel_right₀ k.1.ne']))
  simp only [SitedFieldEmbedding.subsystemMap_subsys] at gen
  have := le_of_tendsto_of_tendsto ((a.mul (O.tendsto_error z B u o)).add (c.mul ((O.tendsto_error z B u o₂).sub (O.tendsto_error z B u o₃)))) a <| by
    filter_upwards [k, o, o₂, b.eventually_const_lt one_pos] with n ⟨p, _, _, l⟩ o o₂ b
    have ⟨kz, lz, kn, _⟩ := over_subsystemClassMk.1 o
    have o' := over_subsystemClassMk.2 ⟨kz, lz, kn, (over_subsystemClassMk.1 o₂).2.2.2.1, by rwa [Emb.excess_hom_eq, ← div_pos_iff_of_pos_right p]⟩
    have h₁ := (O.spot z B (u n)).share_move o o'
    have h₂ := ((O.spot z B (u n)).share_between o' o₂).2
    simp only [← Hom.map_inf, Emb.excess_hom_eq] at h₁ h₂
    have h₃ := excess_inf_eq_add₂ (N n) (A' n) (A n)
    rw [inf_comm, excess_inf_eq_add₂, excess_eq_zero₂.2 l] at h₃
    linear_combination (h₁ + h₂ - h₃) / μ n
  linarith only [gen, this]

namespace MovingFatPoint₂.Serves
variable {T : MovingFatPoint₂ O B u}

theorem tendsto_excess₂ (x : T.Serves X) (h : ∀ᶠ n in hyperfilter ℕ, letI S := (T.probe n).sitesᶜ
      sys (N n) (A n) = X n ∧ On S (N n) ∧ On S (A n) ∧ On S (C n) ∧ K.S.V.const (C n) ∧ C n ≤ N n ∧ exc (C n) (A n) = exc (N n) (A n)) :
    Tendsto (fun n => exc ((T.probe n).part ⊓ C n) ((T.probe n).value (N n) (A n)) / (T.mass n * exc (N n) (A n))) (hyperfilter ℕ) (𝓝 1) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => ?_
  filter_upwards [x.rational.over, x.eventually_excess_value e, h] with n o k ⟨s, a, b, c, d, l, r⟩
  have p := mul_pos (T.mass_pos n) (Sys.over_sys.1 (s ▸ o)).2.2
  rw [Metric.mem_closedBall, Real.dist_eq, div_sub_one p.ne', abs_div, abs_of_pos p, div_le_iff₀ p]
  simpa only [r] using k _ _ _ s a b c d l

theorem share_mul (x : T.Serves X) (p : (K.scaled u).Rational P) (v : O.variation B u P < ε) : ∀ᶠ n in hyperfilter ℕ, letI p := T.probe n; ∀ (S : Set Site) (N A M D C),
    sys N A = X n → sys M D = P n → Disjoint p.sites S → On S N → On S A → On (p.sites ∪ S)ᶜ M → On (p.sites ∪ S)ᶜ D → On p.sitesᶜ C → K.S.V.const C → C ≤ N ⊓ M →
      |(subsystemClassMk (p.part ⊓ C) (p.part ⊓ N ⊓ M) (p.value N A ⊔ D)).share - (subsystemClassMk C (N ⊓ M) (A ⊔ D)).share| ≤ 3 * ε := by
  obtain ⟨θ, lo, hi⟩ := exists_between v
  have e := (O.variation_nonneg B u p.over).trans_lt v
  obtain ⟨δ, d, small⟩ := Degree.exists_small (fun δ => 3 * θ + δ + 3 * ε * δ) (b := 3 * ε) (by simpa)
  filter_upwards [x.rational.over, p.over, x.corank d, x.excess_value_mul p lo, x.over_jets] with n o o' cor k j S N A M D C s s' d on oa om od oc c l
  have ⟨kn, _, r⟩ := Sys.over_sys.1 (s ▸ o)
  have r' := (Sys.over_sys.1 (s' ▸ o')).2.2
  replace j := j.pos
  rw [jets, ← s, Probe.jets_sys _ kn (On.compl on d) (On.compl oa d), Sys.rank_sys] at j
  have ⟨c₁, c₂⟩ := cor N A s (On.compl on d) (On.compl oa d)
  have ⟨k₁, k₂⟩ := abs_le.1 (k S N A M D C s s' d on oa om od oc c l)
  have rank := excess_inf_sup_of_on_compl₂ (N' := M) (A' := D) on oa (On.mono om (by simp)) (On.mono od (by simp))
  obtain ⟨σ, s0, s1, eq⟩ : ∃ σ, 0 ≤ σ ∧ σ ≤ 1 ∧ σ * (exc N A * exc M D) = exc C (A ⊔ D) :=
    ⟨_, div_nonneg (exc_nonneg ..) (mul_pos r r').le, (div_le_one (mul_pos r r')).2 (rank ▸ excess_mono₃ l le_rfl), div_mul_cancel₀ _ (mul_pos r r').ne'⟩
  rw [← eq] at k₁ k₂
  rw [share_subsys, share_subsys, rank, excess_inf_sup_of_on_compl₂ (by sites [(T.probe n).on_part]) (Probe.on_value _ on oa) om od, ← eq, mul_div_cancel_right₀ _ (mul_pos r r').ne',
    abs_sub_le_iff, sub_le_iff_le_add, sub_le_comm, div_le_iff₀ (mul_pos j r'), le_div_iff₀ (mul_pos j r')]
  have := T.mass_pos n
  constructor
  · linear_combination k₂ + (3 * ε + σ) * exc M D * c₁ + T.mass n * exc N A * exc M D * (small + δ * s1)
  · linear_combination k₁ + exc M D * (3 * ε * c₁ + σ * c₂) + T.mass n * exc N A * exc M D * (small + δ * s1)

theorem share_map (x : T.Serves X) (f : K.Hom L) (p : (K.scaled u).Rational P) (v : O.variation B u P < ε) :
    ∀ᶠ n in hyperfilter ℕ, letI p := T.probe n; letI σ := Fun.map f.emb; ∀ (S : Set Site) (N A M D C),
    sys N A = X n → sys M D = P n → Disjoint p.sites S → On S N → On S A → On (p.sites ∪ S)ᶜ M → On (p.sites ∪ S)ᶜ D → On p.sitesᶜ C → L.S.V.const C → C ≤ σ (N ⊓ M) →
      |(subsystemClassMk (σ p.part ⊓ C) (σ (p.part ⊓ N ⊓ M)) (σ (p.value N A ⊔ D))).share - (subsystemClassMk C (σ (N ⊓ M)) (σ (A ⊔ D))).share| ≤ 3 * ε := by
  filter_upwards [x.rational.over, ((T.serves_map f x.rational.over).2 x).share_mul (Nagata.rational_up f p)
    ((T.small.variation_map T.top f p.over).trans_lt v)] with n o k S N A M D C s s' d on oa om od oc c l
  have ⟨kn, fa, _⟩ := Sys.over_sys.1 (s ▸ o)
  simp only [Hom.map_inf, Hom.map_sup, ← Probe.value_map _ f kn fa] at l ⊢
  exact k S _ _ _ _ C ((SitedFieldEmbedding.sysMap_sys ..).symm.trans congr((Fun.map f.emb).sysMap $s)) ((SitedFieldEmbedding.sysMap_sys ..).symm.trans congr((Fun.map f.emb).sysMap $s')) d
    (SitedFieldEmbedding.on _ on) (SitedFieldEmbedding.on _ oa) (SitedFieldEmbedding.on _ om) (SitedFieldEmbedding.on _ od) oc c l

end MovingFatPoint₂.Serves
end RankTwoForms

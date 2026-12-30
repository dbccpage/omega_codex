import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.Colength.QuotientComparison
import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.Relations

noncomputable section
namespace RankTwoForms.Diagonals.Colength
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Lin.Sub Filter Topology SubsystemClass Hulls

variable {K : Ground} (O : Origin K) (B : Ball) (u : ℕ → ℕ) (Q : ℕ → Sys (Fun K.k)) {X G : ℕ → Sys (Fun K.k)} {c m v ε θ τ ρ Λ : ℝ}

def ideal (n : ℕ) : SubsystemClass (Fun K.k) := O.moving B (u n) + subsystemClassMk (Q n).kernel (Q n).source (Q n).kernel

variable {O B u Q}

theorem ideal_eq {n Y} (e : sys ⊤ Y = Q n) : ideal O B u Q n = O.moving B (u n) + subsystemClassMk Y ⊤ Y := by
  obtain ⟨g, a, b⟩ := Sys.exists_perm ⊤ Y
  rw [ideal, ← e, a, b, subsystemClassMk_perm]

theorem ideal_mul {n H N A Y P} {S : Set Site} (s : subsystemClassMk H N A = O.moving B (u n) * full P) (e : sys ⊤ Y = Q n) (h : On S H) (o : On S N) (a : On S A)
    (y : On Sᶜ Y) : subsystemClassMk (H ⊔ N ⊓ Y) N (A ⊔ Y) = ideal O B u Q n * full P := by
  have key (X Y : SubsystemClass (Fun K.k)) : (X + Y) * full P = X * full P + Y := by
    obtain ⟨C, N, A, S, s, -, c, n, a, rfl⟩ := X.exists_off Set.countable_empty
    obtain ⟨C', N', A', T, t, d, c', n', a', rfl⟩ := Y.exists_off s
    obtain ⟨M, D, U, -, e, _, _, rfl⟩ := P.exists_off (s.union t)
    rw [full_sys, subsystemClassMk_add c n a, subsystemClassMk_mul c n a, subsystemClassMk_mul (S := S ∪ T), subsystemClassMk_add (S := S ∪ U), Indep.sup_inf, inf_right_comm C, inf_right_comm N,
      inf_right_comm N N', sup_right_comm] <;> sites
  rw [ideal_eq e, key, ← s, subsystemClassMk_add h o a y (Class.top _) y, inf_top_eq, inf_top_eq]

theorem minimiser_multiplicity_le_excess (x : (K.scaled u).Over X) (l : 0 ≤ Λ) : ∀ᶠ E : (K.scaled u).Pad in (K.scaled u).late .univ, ∀ ⦃T κ a V⦄, (K.scaled u).IsPad T κ a →
    (K.scaled u).Over V → ∀ᶠ n in hyperfilter ℕ, ∀ N A R, sys N A = E.sys n * X n → IsMinimiser K.S.V.const (Λ * E.κ n) N A R →
      exc R A * (Λ * κ n - (V n * T n * sys R A).hull K.S.V.const (Λ * κ n)) ≤ κ n * exc N A := by
  filter_upwards [(tendsto_hullOver .univ x l).eventually_lt_const (lt_add_one _)] with E late T κ a V t v
  by_sequences
  intro N A R s r
  have o : ∀ᶠ n in hyperfilter ℕ, (sys (N n) (A n)).Over K.S.V.const K.S.V.field := (s.and (E.over.mul x)).mono fun _ h => h.1 ▸ h.2
  obtain ⟨σ, share⟩ := Balls.exists_tendsto (f := fun n => exc (R n) (A n) / exc (N n) (A n)) <| r.mono fun n r =>
    ⟨div_nonneg (exc_nonneg ..) (exc_nonneg ..), div_le_one_of_le₀ (excess_mono₃ r.le le_rfl) (exc_nonneg ..)⟩
  have k : E.IsMinimiserWithShare .univ X (fun n => sys (R n) (A n)) Λ σ := by
    refine ⟨(s.and r).mono fun n h => h.1 ▸ Sys.isSub_sys h.2.mem h.2.le _, ?_, share.congr' (s.mono fun n s => by simp only [← s, Sys.rank_sys])⟩
    filter_upwards [s, r] with n s r
    simp only [← s, Pad.unit_univ]
    rw [show (K.scaled u).const n = K.S.V.const from rfl, Petridis.rank_mul_hull r.source r.nonneg, r.eq, excess_of_ge₂ r.le, Sys.size_sys, Sys.size_sys, Sys.rank_sys]
  suffices ∀ᶠ n in hyperfilter ℕ, exc (R n) (A n) / exc (N n) (A n) * (Λ - (V n * T n * sys (R n) (A n)).hull K.S.V.const (Λ * κ n) / κ n) ≤ 1 by
    filter_upwards [this, o] with n h o
    have := t.unit_pos n; have := (Sys.over_sys.1 o).2.2
    generalize Sys.hull _ K.S.V.const _ = z at h ⊢
    field_simp at h; linarith
  obtain rfl | pos := (ge_of_tendsto' share fun _ => div_nonneg (exc_nonneg ..) (exc_nonneg ..)).eq_or_lt
  · filter_upwards [(share.mul_const Λ).eventually_le_const (by simp : 0 * Λ < 1)] with n h
    have := t.unit_pos n
    exact le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ (div_nonneg (Sys.hull_nonneg (by positivity)) this.le)) (div_nonneg (exc_nonneg ..) (exc_nonneg ..))) h
  have z : (K.scaled u).Over fun n => sys (R n) (A n) := by
    filter_upwards [o, r, share.eventually_ne pos.ne'] with n o r h
    exact Sys.over_sys.2 ⟨r.mem, (Sys.over_sys.1 o).2.1, (exc_nonneg ..).lt_of_ne' (div_ne_zero_iff.1 h).1⟩
  have le := (hullOver_le_mul z v l).trans ((hullOver_univ (z.mul v) l).trans_le (t.hull_le (z.mul v) l))
  refine ((share.mul ((tendsto_hullIn (t.box.even.over.mul (z.mul v)) t.unit_pos l).const_sub Λ)).eventually_le_const (u := 1) ?_).mono fun n h => ?_
  · linear_combination k.deficit_le x l + late + σ * le
  · rwa [mul_rotate, mul_assoc]

variable (j : IsIdeal (ideal O B u Q))
include j

theorem thins_gap (x : (K.scaled u).Over X) (l : 0 ≤ Λ) (e : 0 < ε) : ∀ᶠ p in thins O B u, ∀ᶠ n in hyperfilter ℕ, ∀ ⦃H N A Y E⦄ (S : Set Site),
    subsystemClassMk H N A = O.moving B (u n) * full (p.pad n * X n) → sys ⊤ Y = Q n → K.S.V.const E → exc E A ≤ ε * exc N A → On S H → On S N → On S A → On S E → On Sᶜ Y →
      K.S.V.field (A ⊔ Y) ∧ mixed (Λ * p.κ n) (H ⊔ E ⊔ N ⊓ Y) (A ⊔ Y) + (colength u (ideal O B u Q) X Λ - (2 + Λ) * ε) * (p.κ n * exc N A * exc ⊤ Y) ≤
        rawHull K.S.V.const (Λ * p.κ n) N (A ⊔ Y) := by
  filter_upwards [thins_rawHull (x.mul (.of_forall j.whole)) l e, j.thins x l e] with p lo hi
  filter_upwards [lo, hi, p.line.over.mul x] with n lo hi o H N A Y E S s y k share oH oN oA oE oY
  replace s := ideal_mul s y oH oN oA oY
  have w := congr(whole $s)
  rw [whole_subsystemClassMk, whole_mul, whole_full] at w
  have f := (Sys.over_sys.1 (w ▸ (j.whole n).mul o)).2.1
  replace lo := (abs_le.1 (lo _ _ (w.trans (by simp only [Pi.mul_apply]; ac_rfl)))).1
  replace hi := (abs_le.1 (hi _ _ _ s)).2
  have κ0 := p.κ_pos n
  have sup := mixed_sup k f (mul_nonneg l κ0.le) (H ⊔ N ⊓ Y)
  have rank {N : (Fun K.k).Sub Unit} (o : On S N) : exc N (A ⊔ Y) = exc N A * exc ⊤ Y := by simpa using excess_inf_sup_of_on_compl₂ o oA (Class.top _) oY
  simp only [rank oN, rank oE, sup_right_comm H _ E] at lo hi sup
  have z : 0 ≤ mixed (Λ * p.κ n) ((H ⊔ N ⊓ Y) ⊓ E) (A ⊔ Y) := unnormalisedHull_nonneg (by positivity)
  have := exc_nonneg ⊤ Y
  exact ⟨f, by rw [colength]; linear_combination lo + hi + sup + z + Λ * p.κ n * exc ⊤ Y * share⟩

variable (h : O.Small B) (t : Tendsto u (hyperfilter ℕ) atTop)
include h t

theorem colength_le (x : (K.scaled u).Line X) (q : ∀ n, ∃ Y, sys ⊤ Y = Q n ∧ 0 < exc ⊤ Y) (l : 0 ≤ Λ) : colength u (ideal O B u Q) X Λ ≤ O.weight B := by
  refine Degree.le_of_small (fun ε => O.weight B + (3 + Λ) * ε) fun ε e => ?_
  have := fatPointFilter_neBot h t
  refine (eventually_const (f := fatPointFilter O B u)).1 (of_thins ?_)
  filter_upwards [thins_gap j x.over l e, thins_corank h t x e] with p gap corank
  obtain ⟨n, gap, corank, o⟩ := (gap.and (corank.and (p.line.over.mul x.over))).exists
  obtain ⟨Y, y, y0⟩ := q n
  obtain ⟨U, c, oY, -⟩ := Sys.exists_sites Y Y
  obtain ⟨H, N, A, S, -, d, oH, oN, oA, s⟩ := (O.moving B (u n) * full (p.pad n * X n)).exists_off c
  obtain ⟨E, k, le, on, share, corank⟩ := corank H N A s
  replace on := on S oN oA
  have ⟨m, _, pos⟩ := O.moving_of_eq B _ o s
  have ⟨f, gap⟩ := gap S s y k share oH oN oA on (On.compl oY d.symm)
  have z := mul_nonneg l (p.κ_pos n).le
  grw [← mixed_const m.source f z, mixed_le_add z N (H ⊔ E ⊔ N ⊓ Y), excess_sup_inf_eq_mul_excess_top (sup_le m.le le) oN (Class.sup _ oH on) (On.compl oY d.symm), corank] at gap
  exact le_of_mul_le_mul_right (by linarith) (mul_pos (mul_pos (p.κ_pos n) pos) y0)

theorem le_mass (g : (K.scaled u).Line G) (vol : (K.scaled u).vol ((K.scaled u).cls G) = v) (v0 : 0 < v) (q : IsBoundedRankRational u Q) (rank : ∀ n, (Q n).rank = ρ) (r0 : 0 < ρ)
    (θ0 : 0 ≤ θ) (τ0 : 0 ≤ τ) (τ1 : τ ≤ 1) (l : (1 + θ / 2) * (K.scaled u).dot ((K.scaled u).cls G) ((K.scaled u).cls Q) < v * c)
    (lt : O.weight B * (m + c + τ) + τ < colength u (ideal O B u Q) G (τ * ((1 + θ) ^ 2 * v))) :
    ∀ᶠ T in fatPointFilter O B u, ∀ᶠ n in hyperfilter ℕ, letI p := T.probe n; ∀ Y, On p.sitesᶜ Y → sys ⊤ Y = Q n → m * (T.mass n * exc ⊤ Y) ≤ exc p.part (p.value ⊤ Y ⊔ Y) := by
  have w0 := h.weight_pos
  have Λ0 : 0 ≤ (1 + θ) ^ 2 * v := by positivity
  have rel := relations g vol q.1 r0 θ0 l
  generalize (1 + θ) ^ 2 * v = Λ at lt rel Λ0
  obtain ⟨F, rel, high, lt⟩ := (rel.and ((minimiser_multiplicity_le_excess (g.over.mul q.1.over) Λ0).and ((j.tendsto g.over (mul_nonneg τ0 Λ0)).eventually_const_lt lt))).exists
  have x := F.box.line.mul g
  obtain ⟨ε, e, lt⟩ := Degree.exists_small (fun ε => O.weight B * (m + c + τ) + τ + ε * (2 + τ * Λ + O.weight B * (4 / ρ + τ))) (by simpa using lt)
  refine of_thins ?_
  filter_upwards [thins_gap j x.over (mul_nonneg τ0 Λ0) e, thins_compare h t x e, tendsto_fat_fatPointFilter.eventually ((fatPointFilter_line x).and (fatPointFilter_serves x q))] with p gap compare s
  filter_upwards [gap, compare, rel, high p.isPad (O.line_power t B.members).over, exists_image s.1.toServes s.2 e, x.over, p.line.over]
    with n gap compare rel high image ox op Y oY y
  obtain ⟨S, sub, cS, oY⟩ := On.exists_countable_family fun _ : Unit => oY
  replace oY := oY ()
  obtain ⟨N, A, S', cS', d, oN, oA, s⟩ := ((F.sys * G) n).exists_off ((p.fat.probe n).countable.union cS)
  have ⟨kN, _, n0⟩ := Sys.over_sys.1 (s ▸ ox : (sys N A).Over K.S.V.const K.S.V.field)
  have z := mul_nonneg Λ0 (F.κ_pos n).le
  obtain ⟨R, r, oR⟩ : ∃ R, IsMinimiser K.S.V.const (Λ * F.κ n) N (A ⊔ Y) R ∧ On (S ∪ S') R :=
    ⟨_, isMinimiser kN z _, on_minimiser z (On.inr oN) (Class.sup _ (On.inr oA) (On.inl oY))⟩
  obtain ⟨Z, lZ, oZ, rZ, image⟩ := image S N A Y R cS (Set.subset_compl_iff_disjoint_left.1 sub) oY (On.compl oN d) (On.compl oA d)
    (by clear * - oR d sub; sites) s y r.mem r.le
  obtain ⟨U, sub', cU, oZ⟩ := On.exists_countable_family fun _ : Unit => oZ
  replace oZ := oZ ()
  obtain ⟨H, P, D, E, ⟨oH, oP, oD⟩, i, kE, lE, on, share, compare⟩ :=
    compare _ N A ((cS.union cS').union cU) (by clear * - d sub sub'; sites) (On.inl (On.inr oN)) (On.inl (On.inr oA)) s
  obtain ⟨⟨a₁, a₂, a₃, a₄⟩, ⟨b₁, b₂, b₃, b₄⟩, oY', i₁, i₂⟩ : (On Sᶜ (H ⊓ N) ∧ On Sᶜ (P ⊓ N) ∧ On Sᶜ (D ⊔ A) ∧ On Sᶜᶜ Y) ∧
      (On (S ∪ S' ∪ U)ᶜᶜ N ∧ On (S ∪ S' ∪ U)ᶜᶜ A ∧ On (S ∪ S' ∪ U)ᶜᶜ R ∧ On (S ∪ S' ∪ U)ᶜᶜ (A ⊔ Y)) ∧ On S'ᶜ Y ∧ Indep P (N ⊓ Y) ∧ Indep P R := by
    clear * - oH oP oD oN oA oY oR d; and_intros <;> sites
  replace on := on _ a₂ a₃
  have ⟨mv, w, p0⟩ := O.moving_of_eq B _ op i
  have ρY : exc ⊤ Y = ρ := by rw [← rank n, ← y, Sys.rank_sys]
  replace rel := rel S' s y (by simp [← ρY, exc]) r oN oA oY'
  replace high := high N (A ⊔ Y) R (by rw [Pi.mul_apply, ← mul_assoc, ← Pi.mul_apply, ← s, ← y, sys_mul oN oA (Class.top _) oY', inf_top_eq]) r
  rw [← excess_inf_sup_of_on_compl₂ oP oD b₁ b₂] at share
  have ⟨f, gap⟩ := gap Sᶜ (by rw [full_mul, ← mul_assoc, ← i, ← s, full_sys, subsystemClassMk_mul oH oP oD b₁ b₁ b₂]) y kE share a₁ a₂ a₃ on a₄
  have κ0 := p.κ_pos n
  have m0 := p.fat.mass_pos n
  have kR := Class.inf _ mv.source r.mem
  have key := rawHull_le_mixed (Class.inf _ mv.source kN) kR f (mul_nonneg Λ0 κ0.le) τ0 τ1 (H ⊓ N ⊔ E ⊔ P ⊓ N ⊓ Y)
  have c₁ := (excess_mono₃ le_rfl (by grw [lZ, i₁.inf_sup i₂, ← sup_assoc, ← inf_assoc]) :
    exc (P ⊓ N) (H ⊓ N ⊔ E ⊔ P ⊓ N ⊓ Y ⊔ P ⊓ R) ≤ exc (P ⊓ N) (H ⊓ N ⊔ E ⊔ P ⊓ Z)).trans (compare Z (lZ.trans (sup_le inf_le_left r.le)) (On.inr oZ))
  have c₂ := compare ⊥ bot_le (Class.bot _)
  simp only [inf_bot_eq, sup_bot_eq, rk_bot, excess_eq_zero₂.2 bot_le] at c₂
  have c₃ := excess_mono₃ (inf_le_inf_left P r.le) (le_refl (H ⊓ N ⊔ E ⊔ P ⊓ N ⊓ Y))
  rw [excess_sup_inf_eq_mul_excess_top (sup_le (inf_le_inf_right _ mv.le) lE) a₂ (Class.sup _ a₁ on) a₄, ρY] at c₃
  rw [sup_assoc D] at key gap
  rw [← Petridis.rank_mul_hull kR (by positivity), ← sys_mul oP oD b₃ b₄, excess_inf_sup_of_on_compl₂ oP oD b₃ b₄, Sys.rank_mul, Sys.rank_sys, Sys.rank_sys, w] at key
  rw [← inf_top_eq N, excess_inf_sup_of_on_compl₂ oN oA (Class.top _) oY', ρY] at high
  rw [excess_inf_sup_of_on_compl₂ oP oD b₁ b₂, ρY, mul_assoc τ] at gap
  replace rel : exc (N ⊓ Y) (A ⊔ R) ≤ c * (exc N A * ρ) := by
    rw [show 1 - rk Y = ρ by simp [← ρY, exc], mul_assoc v] at rel
    exact (le_add_of_nonneg_right (mul_nonneg (by positivity) (exc_nonneg ..))).trans (le_of_mul_le_mul_left rel v0)
  rw [ρY]
  by_contra! bad
  replace image : (1 - ε - c * ρ - m * ρ) * exc N A ≤ exc ((p.fat.probe n).part ⊓ Z) ((p.fat.probe n).value N A) / p.fat.mass n := by
    rw [le_div_iff₀ m0]; linear_combination image + p.fat.mass n * rel + exc N A * bad.le
  refine lt.not_ge (le_of_mul_le_mul_right ?_ (by positivity : 0 < p.κ n * exc P D * exc N A * ρ))
  linear_combination gap + key + c₁ + τ * (c₃ + ρ * c₂ + exc P D * high) + O.weight B * p.κ n * exc P D * (image + ε * rZ - ε * exc N A * div_mul_cancel₀ 4 r0.ne')

end RankTwoForms.Diagonals.Colength

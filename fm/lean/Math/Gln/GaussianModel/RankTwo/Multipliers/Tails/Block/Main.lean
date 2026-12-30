import Gln.GaussianModel.RankTwo.Multipliers.Tails.Block.SkewBallJets
import Gln.GaussianModel.RankTwo.Multipliers.Tails.Block.PositiveHeight
import Gln.GaussianModel.RankTwo.Multipliers.Jets.Taylor.KernelGenerators

namespace RankTwoForms.Tails
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Lin.Sub Filter Topology Gauss

variable {K : Ground} (O : Origin K) {δ ε : ℝ}

namespace Block

theorem degree_prod (s i) : (K.S.cls (O.prod s)).1 i = Member.degree s i := by
  induction s using Multiset.induction with
  | empty => simp [Origin.prod]
  | cons m s ih => simp [← Multiset.singleton_add, O.prod_add, Surf.cls_mul (O.fixed_prod _) (O.fixed_prod _), (O.fixed_single m).2, ih]

theorem exists_quarter_le_firm : ∃ T > 0, ∀ (σ : Member) a, σ.scale a = 1 → ∀ {L} (f : K.Hom L),
    1 / 4 ≤ firm T ((L.S.V.height a).emb ((O.map f).emb (O.G.act σ O.G.coord))) := by
  obtain ⟨T, t, h⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i => O.G.le_tilt_act O.G.formula_coord i (ε := 1 / 16) (by positivity))).exists
  refine ⟨2 * T, by positivity, fun σ a one L f => ?_⟩
  obtain ⟨c, e⟩ := exists_change (O.map f)
  have same {Λ} (l : 0 < Λ) (A : O.Ω.Sub Unit) : tiltHt Λ ((L.S.V.height a).emb ((O.map f).emb A)) = tiltHt Λ ((O.G.height a).emb A) := by
    simpa only [Norms.skewHt_self, e] using! c.skew (X := A) a trivial l l
  have lo := h a σ
  have hi := tiltHt_le_ht (Λ := 2 * T) (by positivity) (O.G.bdl_height_emb_of_formula (O.G.formula_act σ O.G.formula_coord) a)
  rw [O.G.height_act O.G.formula_coord] at hi
  rw [one, O.G.height_coord] at lo hi
  rw [mul_one] at lo
  rw [firm, mul_div_cancel_left₀ _ two_ne_zero, same t, same (by positivity)]
  linarith

theorem exists_coefficients (s : Multiset Member) (d : 0 < δ) : ∃ z : ℝ, ∀ (σ : Member) {L} (f : K.Hom L), ∃ F, Taylor.Seed ((O.map f).prod (s.map (· * σ))) F δ ∧ L.S.Fixed F ∧
    ∀ i, L.S.V.family.deg (fun _ => F) i ≤ σ.scale i * z := by
  obtain ⟨_, -, o, Y, D, C, i, e, rfl, ⟨C, c, rfl⟩, near⟩ := Taylor.exists_seed (own O) s d
  obtain ⟨-, fy, -⟩ := Sys.over_sys.1 (e ▸ prod_over (own O) s)
  obtain ⟨-, fd, -⟩ := Sys.over_sys.1 o
  replace i := O.G.toFun.invOn.toPPoint.indep fy fd i
  obtain ⟨Y, -, rfl⟩ := fy
  obtain ⟨D, -, rfl⟩ := fd
  replace i : Indep Y D := by simpa using i
  replace near : dist (C ⊔ D) (Y ⊔ D) < δ / 4 * (exc ⊤ D * exc ⊤ Y) := by
    rw [← e, Sys.rank_sys, Sys.rank_sys] at near
    rw [← O.G.toFun.dist_eq, ← O.G.toFun.excess_hom_eq, ← O.G.toFun.excess_hom_eq ⊤ Y]
    simpa only [O.G.toFun.map_sup, O.G.toFun.map_top] using near
  replace e : sys ⊤ Y = O.G.prod s := by
    obtain ⟨N, A, p⟩ := (O.G.prod s).exists_rep
    rw [Origin.prod, emb_eq_toFun, ← p, SitedFieldEmbedding.sysMap_sys] at e
    have inj {A B : O.Ω.Sub Unit} (h : O.G.toFun A = O.G.toFun B) : A = B := by simpa using congr(O.G.toFun.invOn $h)
    exact p ▸ sys_eq_iff.2 ((sys_eq_iff.1 e).imp fun g h => ⟨inj (by simpa using h.1), inj (by simpa using h.2)⟩)
  obtain ⟨D, formula, i, near⟩ : ∃ D, O.G.Formula D ∧ Indep Y D ∧ dist (C ⊔ D) (Y ⊔ D) < δ / 4 * (exc ⊤ D * exc ⊤ Y) := by
    obtain ⟨ε, p, h⟩ := Metric.isOpen_iff.1 (isOpen_lt (f := fun D => dist (C ⊔ D) (Y ⊔ D)) (g := fun D => δ / 4 * (exc ⊤ D * exc ⊤ Y))
      (by fun_prop) (by fun_prop)) D near
    obtain ⟨B, b, l⟩ := O.G.exists_formula D p
    obtain ⟨S, T, s, -, disj, y, t⟩ := i.exists_countable
    obtain ⟨g, fix, off⟩ := Maass.exists_perm_off s (On.compl t disj) B
    exact ⟨_, O.G.formula_perm g b, On.indep_compl y off, h (Metric.mem_ball'.2 (by rw [← fix]; simpa))⟩
  have pos : 0 < exc ⊤ D := pos_of_mul_pos_left (pos_of_mul_pos_right (dist_nonneg.trans_lt near) (by positivity)) (exc_nonneg ..)
  obtain ⟨z, le⟩ := Finite.exists_le fun i => ht ((O.G.height i).emb D) / exc ⊤ D
  refine ⟨z, fun σ L f => ?_⟩
  obtain ⟨x, eq⟩ := exists_change (O.map f)
  obtain ⟨τ, def_⟩ : ∃ τ : SitedFieldEmbedding O.Ω (Fun L.k), ∀ A : O.Ω.Sub Unit, x.toPartialFieldEmb (O.G.act σ A) = τ A := ⟨(O.map f).emb.comp (O.G.act σ), fun _ => eq _⟩
  have rank (A : O.Ω.Sub Unit) : exc ⊤ (τ A) = exc ⊤ A := by simp [exc]
  have field : L.S.V.field (τ D) := def_ D ▸ x.field trivial
  have bdl := O.G.bdl_height_emb_of_formula (O.G.formula_act σ formula)
  obtain ⟨fixed, deg⟩ := Change.rational_of_subsheaf (V := L.S.V) (Class.top _) field (rank D ▸ pos)
    (by rw [top_inf_eq]; exact ⟨field, fun i => def_ D ▸ (x.bdl i trivial).2 (bdl i)⟩)
  have prod : sys ⊤ (τ Y) = (O.map f).prod (s.map (· * σ)) := by rw [Origin.prod, ← Members.act_prod, ← e, ← def_, eq]; simp
  refine ⟨_, ⟨(Rational.over fixed).exists.choose_spec, τ Y, τ D, τ C, (τ.toPartialFieldEmb ⊤).toPPoint.indep trivial trivial i, prod, rfl, def_ C ▸ x.const (O.G.const_act σ c), ?_⟩,
    fixed, fun i => (deg i).trans ?_⟩
  · rwa [← prod, Sys.rank_sys, Sys.rank_sys, rank, rank, ← τ.map_sup, ← τ.map_sup, τ.dist_eq]
  · rw [rank, top_inf_eq, ← def_, (x.ht i trivial (bdl i)).trans (O.G.height_act formula i σ), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (le i) (σ.pos i).le

end Block

open Block in
theorem exists_block (e : 0 < ε) : ∃ M > 0, ∀ᶠ B : Ball in atTop, ∀ (L : Ground) (f : K.Hom L) (u : ℕ → ℕ), Tendsto u (hyperfilter ℕ) atTop → ∀ a,
    ∃ w t Z G H, (L.scaled u).Line Z ∧ IsBlock (L.scaled u) a ε M w t G H ∧ ∃ m : ℕ, ∀ T : MovingFatPoint₂ (O.map f) B u, T.Line Z → ∀ η > 0, ∀ᶠ n in hyperfilter ℕ,
      Rigid L.S.V.const (T.probe n).sites (T.probe n).part (T.probe n).value (T.mass n) η (Z n ^ m) (G n) (H n) := by
  obtain ⟨T, t, firm⟩ := exists_quarter_le_firm O
  obtain ⟨B, heavy⟩ := exists_weight_bound₂ (own O) (Y := O.G.toFun O.G.coord)
    ⟨⟨_, trivial, rfl⟩, fun i => (O.G.toSurf.bdl i trivial).2 (O.G.bdl_height_emb_of_formula O.G.formula_coord i)⟩ t
  obtain ⟨C, c, heavy, deg⟩ := ((eventually_ge_atTop 2).and (tendsto_natCast_atTop_atTop.eventually
    (heavy.and (eventually_all.2 fun i => eventually_gt_atTop (Member.degree B.members i))))).exists
  obtain ⟨θ, t0, ρ, r0, power⟩ := exists_power (C := C ^ 2) (by nlinarith) e
  have b0 := B.pos
  obtain ⟨δ, d0, gap⟩ := Degree.exists_small (fun δ => max (3 * δ - B.radius) (3 * C ^ 2 * δ - θ)) (b := 0) (by simp [b0, t0])
  obtain ⟨z, coeff⟩ := exists_coefficients O B.members d0
  obtain ⟨r, pos, skew⟩ := Degree.exists_small (fun r => max (r - 1) (max (C * (C * r) - θ) (r * z - ρ))) (b := 0) (by simp [r0, t0])
  simp only [max_lt_iff, sub_neg] at gap skew
  obtain ⟨M, m0, power⟩ := power z
  let σ (a : Fin 2) : Member := ⟨1, fun i => .real (if i = a then 1 else r)⟩
  have eσ (a i) : (σ a).scale i = if i = a then 1 else r := Leg.coe_real (by positivity)
  refine ⟨M, m0, (eventually_all.2 fun a => eventually_ge_atTop ⟨B.members.map (· * σ a), δ, d0⟩).mono fun B' small L f u top a => ?_⟩
  obtain ⟨_, J, h, tilt⟩ := heavy u top
  obtain ⟨τ, value, prod⟩ := exists_twist (O.map f) (σ a)
  obtain ⟨X, J', h, same⟩ := τ.exists_taylor J (prod_over (own O) _) (prod _) h
  obtain ⟨F, seed, fixed, wide⟩ := coeff (σ a) f
  obtain ⟨_, _, _, inner⟩ := J'.exists_sections seed b0.le
  obtain ⟨_, _, _, outer⟩ := J'.exists_sections seed (add_pos b0 d0).le
  obtain ⟨W, w⟩ : ∃ W : ℕ → _, ∀ᶠ n in hyperfilter ℕ, Splits L.S.V.const (J'.source n) (J'.rel n) (W n) := Filter.skolem.1 <| J'.isMinimiser.mono fun n m =>
    (L.S.V.rich.exists_compl_in (L.S.V.rich.swaps_iff_le_exchangeable.1 L.S.V.swaps (L.S.V.le m.mem)) m.source).imp fun _ ⟨k, _, i, s, _⟩ =>
      ⟨m.mem, k, i, by rwa [inf_eq_left.2 m.le] at s⟩
  have s := h.seed (a := a) (ρ := ρ) (z := z) w (by omega) fixed seed.1 outer d0 gap.1.le gap.2.le
    (by filter_upwards [tilt, same] with n t s; rw [s.1, s.2]; exact t (τ.height a) (value _ ▸ firm (σ a) a (by simp [eσ]) f : _ ≤ Gauss.firm T ((L.S.V.height a).emb (τ.emb _))))
    (fun i => by
      have := Member.degree_nonneg B.members i
      rw [degree_prod, Member.degree_mul]
      exact (mul_le_of_le_one_right this (by rw [eσ]; split_ifs; exacts [le_rfl, skew.1.le])).trans_lt (deg i))
    (fun i n => by grw [degree_prod, Member.degree_mul, wide, show (σ a).scale i = r by simp [eσ, n], deg]; exact ⟨skew.2.1.le, skew.2.2.le⟩) (by simpa [eσ] using wide a)
  obtain ⟨m, x, t, Q, H, block, quot⟩ := power _ _ _ _ _ _ _ s
  refine ⟨x, t, (F ^ u ·), _, _, Rational.fixed_line (t := 1) fixed top (tendsto_const_nhds.congr' ((top.eventually_gt_atTop 0).mono fun n p => by simp [p.ne'])), block,
    m, fun T line η e => ?_⟩
  filter_upwards [h.rigidAt (by positivity) w seed.1 inner d0 (small a).1 (small a).2 line (η := η / (m + 1)) (by positivity), quot, s.over] with n h q o
  have z := seed.1.pow (u n)
  have k := Sys.source_mem_sys (A := ⊥) |>.2 q.1
  replace h := h.mul (.const (Q n)) z .one o.source k
  rw [mul_one, add_zero] at h
  exact ((h.quot z.source q.2).pow z (Sys.source_mem_mul o.source k) m).mono (T.mass_pos n).le (by field_simp; simp)

end RankTwoForms.Tails

import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.BrunnMinkowski.SaturatedHull
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.SingleScale.Defs

noncomputable section

namespace SteinbergRankThree.Hodge.Minkowski
open GaussianFoundations GaussianFoundations.Galois Maass Hulls Filter Topology Set

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {𝓈 : Scale V} {X X' : Sys Ω} {N A N' A' : Ω.Sub Unit} {Y Z Z' : V.points.Pt → Ω.Sub Unit} {T T' : Set Site}
  {w s s' o ε γ σ : ℝ}

structure IsCut (𝓈 : Scale V) (w s ε : ℝ) (X : Sys Ω) (T : Set Site) (N A : Ω.Sub Unit) (Z : V.points.Pt → Ω.Sub Unit) : Prop where
  countable : T.Countable
  on_N : On T N
  on_A : On T A
  on_Z (y) : On T (Z y)
  source : V.const N
  kernel : V.field A
  pos : 0 < exc N A
  mem (y) : V.const (Z y)
  «over» : X.Over V.const V.field
  covered : ∃ G, 𝓈.Width G w ∧ Sys.Covers V.const 0 (G * X) (sys N A)
  vanishes : ∃ B, V.field B ∧ On T B ∧ A ≤ B ∧ exc ⊤ B ≤ exc N A ∧ (1 - ε) * exc N A ≤ exc N B ∧ V.points.defect s B Z ≤ ε * exc N A

namespace IsCut
variable (c : IsCut 𝓈 w s ε X T N A Z)
include c

theorem new : IsNew V.const Z := ⟨c.mem, T, c.countable, c.on_Z⟩

theorem meet_mem (E : Finset _) : V.const (N ⊓ E.inf Z) := V.const.inf c.source (V.const.finsetInf fun y _ => c.mem y)

theorem on_meet (E : Finset _) : On T (N ⊓ E.inf Z) := Class.inf _ c.on_N (Class.finsetInf _ fun y _ => c.on_Z y)

end IsCut

namespace IsCut
variable (c : IsCut 𝓈 (w / 2) s (ε / 2) X T N A Z) (d : Disjoint T T') (p : 0 < s)
include c d p

theorem combine (c' : IsCut 𝓈 (w / 2) s' (ε / 2) X' T' N' A' Z') (p' : 0 < s') (on : ∀ y, On (T ∪ T') (Y y)) (mem : ∀ y, V.const (Y y))
    (h : ∀ B B', V.field B → V.field B' → On T B → On T' B' →
      V.points.defect o (B ⊔ B') Y ≤ V.points.defect s B Z * exc ⊤ B' + V.points.defect s' B' Z' * exc ⊤ B) :
    IsCut 𝓈 w o ε (X * X') (T ∪ T') (N ⊓ N') (A ⊔ A') Y := by
  have rank {N A N' A' : Ω.Sub Unit} (n : On T N) (a : On T A) (n' : On T' N') (a' : On T' A') := excess_inf_sup_of_on_compl₂ n a (On.compl n' d) (On.compl a' d)
  have e := rank c.on_N c.on_A c'.on_N c'.on_A
  obtain ⟨G, g, cov⟩ := c.covered
  obtain ⟨G', g', cov'⟩ := c'.covered
  obtain ⟨B, b, oB, le, top, gain, small⟩ := c.vanishes
  obtain ⟨B', b', oB', le', top', gain', small'⟩ := c'.vanishes
  refine ⟨c.countable.union c'.countable, Class.inf _ (On.inl c.on_N) (On.inr c'.on_N), Class.sup _ (On.inl c.on_A) (On.inr c'.on_A), on,
    Class.inf _ c.source c'.source, Class.sup _ c.kernel c'.kernel, e ▸ mul_pos c.pos c'.pos, mem, c.over.mul c'.over,
    ⟨_, add_halves w ▸ 𝓈.width_mul g g', ?_⟩, _, Class.sup _ b b', Class.sup _ (On.inl oB) (On.inr oB'), sup_le_sup le le', ?_, ?_, ?_⟩
  · rw [← sys_mul_of_disjoint d c.on_N c.on_A c'.on_N c'.on_A, mul_mul_mul_comm]
    simpa using cov.mul cov' ((𝓈.width_over g').mul c'.over) (Sys.over_sys.2 ⟨c.source, c.kernel, c.pos⟩)
  · rw [e, ← inf_idem ⊤, rank (Class.top _) oB (Class.top _) oB']
    exact mul_le_mul top top' (exc_nonneg ..) c.pos.le
  · rw [e, rank c.on_N oB c'.on_N oB']
    linarith [mul_nonneg (sub_nonneg.2 (excess_mono₃ (le_refl N) le)) (sub_nonneg.2 (excess_mono₃ (le_refl N') le')),
      mul_le_mul_of_nonneg_left gain c'.pos.le, mul_le_mul_of_nonneg_left gain' c.pos.le]
  · rw [e]
    linarith [h B B' b b' oB oB', mul_le_mul_of_nonneg small top' (V.points.nonneg p b c.new) c'.pos.le,
      mul_le_mul_of_nonneg small' top (V.points.nonneg p' b' c'.new) c.pos.le]

theorem mul (c' : IsCut 𝓈 (w / 2) s' (ε / 2) X' T' N' A' Z') (p' : 0 < s') : IsCut 𝓈 w (s + s') ε (X * X') (T ∪ T') (N ⊓ N') (A ⊔ A') (Z ⊓ Z') :=
  c.combine d p c' p' (fun y => Class.inf _ (On.inl (c.on_Z y)) (On.inr (c'.on_Z y))) (c.new.inf c'.new).mem fun _ _ b b' o o' =>
    V.points.mul p p' b b' c.new c'.new o c.on_Z (On.compl o' d) fun y => On.compl (c'.on_Z y) d

theorem blend (c' : IsCut 𝓈 (w / 2) s (ε / 2) X' T' N' A' Z') :
    IsCut 𝓈 w s ε (X * X') (T ∪ T') (N ⊓ N') (A ⊔ A') (Z ⊔ Z') :=
  c.combine d p c' p (fun y => Class.sup _ (On.inl (c.on_Z y)) (On.inr (c'.on_Z y))) (c.new.sup c'.new).mem fun B B' b b' o o' =>
    (V.points.sup p (Class.sup _ b b') c.new c'.new).trans (add_le_add (V.points.multiple p b b' c.new o c.on_Z (On.compl o' d))
      (sup_comm B B' ▸ V.points.multiple p b' b c'.new o' c'.on_Z (On.compl o d.symm)))

end IsCut

variable [Complete Ω] (sharp : V.IsSharp) (tame : V.IsTame)
include sharp tame

theorem eventually_cut (U : ℝ) (z : 0 < w) (σ0 : 0 < σ) (lt : σ ^ 2 < γ) : ∀ᶠ v in 𝓝[>] 0, ∀ {𝓈 : Scale V} {X : Sys Ω} {u h s ε : ℝ} {m : ℕ} {S : Set Site},
    X.Over V.const V.field → u ∈ Icc 0 U → h * X.rank ≤ fill 𝓈 v X u → 0 < s → m * 𝓈.cost * s ^ 2 = 1 → 0 < ε → S.Countable →
      ∃ T N A Z, Disjoint S T ∧ IsCut 𝓈 w (σ * s) ε X T N A Z ∧ h * exc N A ≤ fill 𝓈 v (sys N A) u ∧
        ∀ E : Finset _, E.card ≤ m → (h - γ) * exc N A ≤ fill 𝓈 v (sys (N ⊓ E.inf Z) A) u := by
  obtain ⟨C, C1, room⟩ := exists_between ((one_lt_div (by positivity)).2 lt)
  have C0 := one_pos.trans C1
  obtain ⟨η, width, (n : 0 < η)⟩ := ((eventually_width V z).and self_mem_nhdsWithin).exists
  filter_upwards [eventually_guides sharp U (sub_pos.2 ((lt_div_iff₀ (by positivity)).1 room)) n] with v guides 𝓈 X u h s ε m S x hu full s0 mass e cS
  have β0 := 𝓈.scale_cost_pointCodim_pos
  have i := inv_pos.2 e
  have o0 := mul_pos σ0 s0
  obtain ⟨δ, d, cheap⟩ := 𝓈.exists_eventually_not_vanishingCodimGe sharp (lt_mul_of_one_lt_left β0 C1) i.le
  obtain ⟨_, narrow⟩ := tame X x δ d
  have := 𝓈.pads_neBot n
  obtain ⟨p, cheap, g, width⟩ := ((cheap o0 n narrow _ i.le).and ((guides 𝓈).and (width 𝓈))).exists
  have k := g.pos
  obtain ⟨Q, N, A, B, Z, q, q0, eq, b, new, cor, grow, fl⟩ := Letters.Family.family_of_not_vanishingCodimGe (g := ε) (ε := ε) cheap o0 (by positivity) (by positivity) le_rfl
    (le_of_eq (by field)) (le_of_eq (by field))
  rw [Letters.positiveOrderDefect_eq_defect o0] at fl
  have oq : (sys Q ⊥).Over V.const V.field := Sys.over_const q q0
  obtain ⟨kN, a, pos⟩ := Sys.over_sys.1 (eq ▸ (g.over.mul x).mul oq)
  obtain ⟨J, j, compl⟩ := V.polarised_const_rich.exists_isCompl (V.old (V.field.sup (V.le kN) a))
  have large := V.field.sup b (V.field.sup a (V.le j))
  obtain ⟨R, cR, oZ⟩ := new.sites
  obtain ⟨T, cT, sub, oN, oA, oB⟩ := Site.exists_large ((Site.eventually_subset cR).and <| (eventually_on N).and <| (eventually_on A).and <|
    eventually_on (B ⊔ (A ⊔ J)))
  obtain ⟨π, dj⟩ := Site.exists_disjoint cT cS
  have copy (N A : Ω.Sub Unit) : exc (perm π N) (perm π A) = exc N A := by simp
  have same : exc N (A ⊔ J) = exc N A := by
    rw [← excess_inf_right_of_le₂ (le_sup_left : N ≤ N ⊔ A), inf_comm, sup_inf_assoc_of_le _ le_sup_right, compl.symm.inf_eq_bot, sup_bot_eq]
  have eq' : sys N A = p.1 * (sys Q ⊥ * X) := by rw [eq]; ac_rfl
  have rank := congr(Sys.rank $eq')
  rw [Sys.rank_sys, Sys.rank_mul] at rank
  replace full : h * exc N A ≤ p.1.rank * fill 𝓈 v (sys Q ⊥ * X) u := by
    have := g.over.pos
    have := oq.pos
    grw [← fill_le_mul oq.source x.source hu.1, ← full, rank, Sys.rank_mul]; linarith
  refine ⟨_, perm π N, perm π A, fun y => perm π (Z y), dj, ⟨cT.image _, On.image oN π, On.image oA π, fun y => On.image (On.mono (oZ y) sub) π,
    V.const.perm_mem π kN, V.field.perm_mem π a, by simpa, (new.copy π).mem, x, ⟨_, width, fun M m Λ l => ?_⟩, _, V.field.perm_mem π large, On.image oB π,
    by simp only [Hom.map_sup]; order, ?_, ?_, ?_⟩, ?_, fun E card => ?_⟩
  · rw [sys_perm, eq, mul_right_comm, Sys.hull_mul_const V.polarised_const_rich ((g.over.mul x).top.mul m).source (Sys.over_const q q0) l]; simp
  · rw [← (perm π).map_top, copy, copy, ← same]
    exact (excess_mono₃ le_rfl le_sup_right).trans (by rw [exc, exc, top_sup_eq, ← sup_assoc, compl.sup_eq_top])
  · rw [copy, copy, sup_comm B]
    linarith [excess_sup_eq_add₅ N (A ⊔ J) B, excess_mono₃ (le_sup_left : N ≤ N ⊔ B) (le_refl (A ⊔ J)), excess_mono₃ (le_refl B) (le_sup_left : A ≤ A ⊔ J)]
  · grw [V.points.copy π o0 large new, Points.defect_le o0 large b new new le_rfl le_sup_left]; simpa
  · rw [sys_perm, eq']; simpa using full.trans (fill_le_mul g.over.source (oq.mul x).source hu.1 v)
  have le := g.le (oq.mul x).source (eq' ▸ sys_perm π N A ▸ Sys.isSub_sys (V.const.inf (V.const.perm_mem π kN)
    (V.const.finsetInf (s := E) fun y _ => (new.copy π).mem y)) inf_le_left (perm π A)) hu
  have cost := Letters.excess_finsetInf_le₁₂ (N := perm π N) (Z := fun y => perm π (Z y)) (by simpa using cor) E
  grw [card, excess_eq_rank_sub_rank_inf₂ (perm π N)] at cost
  rw [← eq', ← sys_perm π N A, Sys.size_sys, Sys.size_sys] at le
  rw [copy]
  refine le_of_mul_le_mul_left ?_ k
  linear_combination le + cost + p.2 * full + C * p.2 * σ ^ 2 * exc N A * mass - p.2 * (γ - C * σ ^ 2) * rank

end SteinbergRankThree.Hodge.Minkowski

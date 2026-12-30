import Gln.GaussianModel.MaassForms.Descent.SystemsAndFrames.RiemannInequality

namespace Maass.Descent.Compare
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Finset

variable {G : HaarGroup} {S : Scene G} {k F : SubField S.Ω} (rich : k.Rich) (le : k ≤ F) (const : k ≤ S.v.const)
  (sys : ∀ w > 0, ∀ ε > 0, ∀ s : Finset (Profile G), ∃ N A : S.Ω.Sub Unit, k N ∧ F A ∧ old k A ∧ IsComplete w ε N A ∧
    ∀ ψ ∈ s, ∃ K, k K ∧ IsKernel w ε N A (S.ord ψ) K)

include sys

theorem exists_rational {R : Set Site} {w : ℝ} (i : R.Infinite) (pw : 0 < w) {p : System S R w → Prop} (h : ∀ᶠ σ in systems S R w, p σ) :
    ∃ σ, p σ ∧ k σ.N ∧ F σ.A ∧ old k σ.A ∧ ∀ ψ, k (σ.K ψ) := by
  obtain ⟨ε, e, s, -, h⟩ := exists_of_eventually i pw h ∅
  obtain ⟨N, A, n, a, o, c, r⟩ := sys w pw ε e s
  choose! K m r using r
  obtain ⟨g, σ, q, eN, eA, eK, z⟩ := h N A K c r
  refine ⟨σ, q, eN ▸ k.perm_mem g n, eA ▸ F.perm_mem g a, eA ▸ (old k).perm_mem g o, fun ψ => ?_⟩
  by_cases l : ψ ∈ s
  exacts [eK ψ l ▸ k.perm_mem g (m ψ l), z ψ l ▸ k.bot]

include rich le const

theorem generate_unit {B : S.Ω.Sub Unit} (h : ∀ ε > 0, ∃ᶠ g in farAt G S.x, ∃ b, k b ∧ dist (S.v.val (g • S.x) B) b ≤ ε) : F B := by
  refine (F.closed Unit).closure_subset (Metric.mem_closure_iff.2 fun ε pε => ?_)
  obtain ⟨δ, p, small⟩ := exists_pos_mul_lt (lt_min pε one_pos) 100
  rw [lt_min_iff] at small
  have p₂ : 0 < δ ^ 2 := by positivity
  have δ₁ : δ ≤ 1 := by linarith
  have δ₂ : δ ^ 2 ≤ δ := by nlinarith
  obtain ⟨Y, (y : Bdl Y), near⟩ := (Degrees.dense (L := S.Ω)).exists_dist_lt B p₂
  obtain ⟨w, pw, hw⟩ : ∃ w > 0, ht Y ≤ δ ^ 2 * w := ((eventually_gt_atTop 0).and ((tendsto_id.const_mul_atTop p₂).eventually_ge_atTop _)).exists
  obtain ⟨n, m, ψ, g, pm, e, d, r, mass, -, v⟩ := exists_cells (h _ p₂) y y (M := (1 + δ) * w) (by positivity) p₂
  choose Z kZ dZ using r
  have nZ (j) := S.W.neutral_iff.2 (const (kZ j))
  replace dZ (j) : dist (Z j) (S.v.val (g j • S.x) Y) ≤ 2 * δ ^ 2 := by
    linarith [dist_triangle_left (Z j) (S.v.val (g j • S.x) Y) (S.v.val (g j • S.x) B), dZ j, (S.v.val (g j • S.x)).dist_le (S.W.field B) (S.W.field Y)]
  have rZ (j) : 1 - rk (Z j) ≤ 1 - rk Y + 2 * δ := by
    linarith [(abs_le.1 ((abs_rk_sub_le ..).trans (dZ j))).1, (S.v.val (g j • S.x)).rk_eq (S.W.field Y)]
  obtain ⟨T, cT, oY, oZ⟩ := Site.exists_large ((eventually_on Y).and (eventually_countable_forall.2 fun j => eventually_on (Z j)))
  obtain ⟨R, cR, iR, j⟩ : ∃ R : Set Site, R.Countable ∧ R.Infinite ∧ Disjoint R T := by
    obtain ⟨u, i, new⟩ := Site.exists_new ℕ cT
    exact ⟨_, Set.countable_range u, Set.infinite_range_of_injective i, Set.disjoint_left.2 (Set.forall_mem_range.2 new)⟩
  obtain ⟨σ, ⟨⟨nE, rE, vE⟩, h₁, h₂⟩, kN, fA, oA, kK⟩ := exists_rational sys iR pw
    ((cut_spec pw n nZ (fun i => On.compl (oZ i) j) rZ mass pm (lt_min p₂ (div_pos p pw))).and ((rule₁ S R w p).and (rule₂ S R pw (mul_pos p₂ pw))))
  have pa := σ.corankPos; have pN := σ.rk_pos
  have i {X : S.Ω.Sub Unit} (o : On T X) := On.indep σ.on_A o j
  have kD : k (σ.N ⊓ σ.cut n ψ Z) := k.inf kN (k.finsetInf fun j _ => k.sup (kK _) (kZ j))
  have oD : On (R ∪ T) (σ.N ⊓ σ.cut n ψ Z) :=
    (On _).inf (On.inl σ.on_N) ((On _).finsetInf fun j _ => (On _).sup (On.inl (σ.on_K _)) (On.inr (oZ j)))
  have nD := Neutral.inf σ.neutral nE
  have vD (j l) := (van_mono (S.isIdeal (ψ j)) nE.1 (inf_le_right (a := σ.N)) _).trans (vE j l)
  have rD : (rk Y - 7 * δ) * rk σ.N ≤ rk (σ.N ⊓ σ.cut n ψ Z) := by
    have : n * m * ((1 - rk Y + 2 * δ) / w + min (δ ^ 2) (δ / w)) ≤ 1 - rk Y + 7 * δ := by
      grw [min_le_right, e, ← add_div, mul_assoc, mul_div_cancel₀ _ pw.ne']
      linear_combination δ * rk_nonneg Y + 3 * δ₂
    rw [excess_eq_rank_sub_rank_inf₂] at rE
    linear_combination rE + rk σ.N * this
  have lD : σ.N ⊓ σ.cut n ψ Z ≤ σ.N := inf_le_left
  generalize σ.N ⊓ σ.cut n ψ Z = D at kD oD nD vD rD lD
  have xD : exc D (σ.A ⊔ Y) ≤ 10 * δ * (1 - rk σ.A) := by
    have z := zero_estimate (S.isIdeal (∑ j ∈ range n, ψ j)) nD (Bdl.sup σ.bdl y) w
    have a := van_cells d (n := n) (Y := D) (Y' := σ.A ⊔ Y) (c := m * (4 * δ ^ 2 * (1 - rk σ.A))) fun j l => by
      have J := S.isIdeal (ψ j)
      have x := van_le_excess_mul_integral J (nZ j).1 (S.W.neutral_iff.2 (S.v.const_val (S.rational.smul (g j)) (S.W.field Y))).1
      rw [S.integral_ord, mass] at x
      linear_combination van_trans J σ.bdl (nZ j).1 y (i (oZ j)) (i oY) D + vD j l + m * (1 - rk σ.A) * min_le_left (δ ^ 2) (δ / w) +
        (1 - rk σ.A) * (van_triangle J (Z j) (S.v.val (g j • S.x) Y) Y + x + v j + m * (excess_le_dist₂ ..).trans (dZ j))
    have c := h0_sup_le σ.bdl (isSubbundlePair_top y) (i oY) .top_right w 0
    rw [sup_top_eq, add_zero, neg_zero, h0_top y le_rfl] at c
    rw [← mul_assoc, e] at a
    simp only [S.integral_ord, Divisor.mass_sum, mass, sum_const, card_range, nsmul_eq_mul, e] at z
    refine le_of_mul_le_mul_left ?_ (mul_pos p pw)
    linear_combination z + a + c + h₂ + (1 - rk σ.A) * hw + 4 * δ ^ 2 * w * (1 - rk σ.A) * δ₁
  have sD : (rk Y - 8 * δ) * (1 - rk σ.A) ≤ exc D σ.A := by
    have := le_of_mul_le_mul_right (rD.trans (h₁ D (exc D σ.A / (1 - rk σ.A)) nD lD (div_mul_cancel₀ _ pa.ne').ge)) pN
    rw [← le_div_iff₀ pa]; linarith only [this]
  obtain ⟨c, kc, new⟩ := rich.exists_cancel oA k.top (lt_top_iff_ne_top.2 fun e => by simp [e] at pa) cR σ.on_A (On R).top cT
  refine ⟨c.down D, (kc.mono le).down fA (le kD), ?_⟩
  have o : On c.newᶜ D := On.compl oD (c.disjoint.symm.union_right new)
  have x := c.excess_down_left_eq_div o (On.compl oY (j.union_left new))
  have r := c.rk_down o
  simp only [pow_unit, inf_top_eq, rk_top, Nat.card_unique, Nat.cast_one, sup_comm Y] at x r
  linarith only [dist_triangle_right B (c.down D) Y, dist_eq_two_mul_excess (c.down D) Y, x, r, (div_le_iff₀ pa).2 xD, (le_div_iff₀ pa).2 sD, near, δ₂, small.1, p]

theorem generate {ι : Type} [Finite ι] {B : S.Ω.Sub ι} (h : ∀ ε > 0, ∃ᶠ g in farAt G S.x, ∃ b, k b ∧ dist (S.v.val (g • S.x) B) b ≤ ε) : F B := by
  cases isEmpty_or_nonempty ι
  · exact (show ⊥ = B from bot_le.antisymm fun x _ => mem_bot.2 (Subsingleton.elim ..)) ▸ F.bot
  obtain ⟨Φ, p, m, i⟩ : ∃ Φ : S.Ω.Sub (ι ⊕ Unit), IsPacking Φ ∧ k Φ ∧ Indep B Φ := by
    obtain ⟨Φ, p, m⟩ := rich.packings ι
    obtain ⟨g, i⟩ := exists_indep B Φ
    exact ⟨_, p.perm g, k.perm_mem g m, i⟩
  have f : F (pack Φ B) := generate_unit rich le const sys fun ε e => by
    have q : 0 < ε / 3 := by positivity
    refine ((h _ q).and_eventually (tendsto_comap.eventually (((S.v.tendsto_val_map (S.W.field (Φ ⊓ B.comap .fst)) .snd).eventually (ge_mem_nhds q)).and
      ((((S.v.tendsto_val_inf (S.W.field Φ) (S.W.field (B.comap .fst))).add
        (S.v.tendsto_val_comap (S.W.field B) (.fst : Mat (ι ⊕ Unit) ι)))).eventually (ge_mem_nhds (by simpa using q : _ < ε / 3)))))).mono ?_
    rintro g ⟨⟨b, r, d⟩, d₁, d₂⟩
    refine ⟨_, k.pack m r, ?_⟩
    rw [S.v.val_const _ (const m)] at d₂
    generalize S.v.val (g • S.x) = x at d d₁ d₂
    unfold pack
    grw [dist_triangle _ ((x (Φ ⊓ B.comap .fst)).map .snd), dist_map_le, dist_triangle _ (Φ ⊓ x (B.comap .fst)), dist_inf_inf, dist_self,
      dist_triangle (x (B.comap .fst)) ((x B).comap .fst), dist_comap_le]
    linarith
  have u := F.unpack (le m) f
  rw [p.packs.unpack_pack] at u
  exact (F.closed ι).closure_subset (Metric.mem_closure_iff.2 fun ε e => F.cancel i.base u (by simp [p.rk_base, e]))

end Maass.Descent.Compare

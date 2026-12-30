import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.WeakRank.AnyScalar
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.Graded.Main

noncomputable section
set_option maxHeartbeats 1600000
namespace FormsAsCovers.Summit.Robustness.Second
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True FormsAsCovers.Blur.Diagonal Set
open FormsAsCovers.Blur.ModuleRanks.Layer (LayerParameters turn turn_eq builds)
open scoped ENNReal NNReal

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] (c : Blur.ModuleRanks.Setup L n) {Λ : Type} [Ring Λ] {k : ℕ}

structure IsSeeded (M : Presentation c.R Λ k) (G : QuaternionForms.Gauge Λ) (b : ℚ) (m : ℝ≥0) (η : ℝ) (a K : ℚ) (θ : c.R) : Prop where
  size : G (⊤ : Submodule Λ M.W) ⊥ ≤ m
  deg (r : Fin k) : M.deg r ∈ Icc 0 b
  moved : Layer.AreMoved c.Q c.γ η M.deg M.q
  mem : θ ∈ (sections c.R).sec a
  scalar : IsScalar θ
  dvd : ∃ θ' ∈ (sections c.R).sec (K - a), c.Θ K = θ * θ'

structure IsBelow (M : Presentation c.R Λ k) (G : QuaternionForms.Gauge Λ) (β : Set c.𝔾) (𝓓 : Finset ℚ) (a b : ℚ) (N : ℕ) (r ε e : ℝ) (I B B' : Formal c.R k) : Prop where
  rank ⦃u ρ⦄ : 3 * b ≤ u → IsWeak M G 𝓓 u ρ → ∀ μ, (∀ g ∈ β, ρ ((I.along (c.act g)).twist (2 * b + a)) ≤ μ) → N * ρ B ≤ r * ((1 + ε) * μ + 𝓓.card * e)
  mixed : ∀ t ∈ 𝓓, N * B'.len M G t ≤ r * e

theorem graded : ∃ A ≥ (1 : ℕ), ∀ ε > (0 : ℝ), ∃ Λ₀ : ℚ, ∀ Λ₁ : ℚ, ∃ C > (0 : ℝ), ∀ β ∈ 𝓝 (1 : c.𝔾), ∀ᶠ κ in c.small, ∀ᶠ b : ℚ in atTop,
    ∀ 𝓓 : Finset ℚ, 𝓓.Nonempty → (∀ t ∈ 𝓓, t ∈ Icc (Λ₀ * b) (Λ₁ * b)) → ∀ (ν : ℝ) (m : ℝ≥0) (k : ℕ), ∀ τ ≥ Λ₁ * b, ∀ ε' > (0 : ℝ), ∃ η > 0,
    ∀ ⦃a v K : ℚ⦄, a ∈ Icc 0 v → K ∈ Icc (A * v) b → ∀ ⦃Λ : Type⦄ [Ring Λ] (G) (M : Presentation c.R Λ (k + 1)) ⦃θ⦄, IsSeeded c M G b m η a K θ →
    ∀ᶠ l in atTop, ∀ i, ∀ᶠ F in atTop, ∀ᶠ 𝓢 in c.square.graded.large, ∀ Φ, IsDirect c.Q c.mem false ν τ 𝓢 Φ →
      let E := finiteEquations (Layer.mult c.square (c.square.rels (κ.𝓒.coset l i))) F; let I := Formal.image M a θ
      Second.IsBelow c M G β 𝓓 a b (κ.𝓒.index l) (κ.ρ * ν / c.square.vol) ε (ε * I.len M G b + C * (I.cut K (c.Θ K)).len M G (3 * b) + ε') I
        (.blur (onX c) Φ M a θ (5 * b) E) (.blur (onX c) Φ M a θ (5 * b) (insert ((v, v), c.square.theta (v, v)) E)) := by
  obtain ⟨A, lA, divides⟩ := Grading.divides c
  refine ⟨A, lA, fun ε pε => ?_⟩
  obtain ⟨C, eC⟩ : ∃ C : ℕ, ((frank n * frank n : ℕ) + 2 : ℝ) = C := ⟨frank n * frank n + 2, by simp⟩
  have pure := isPure c.Q c.mem
  obtain ⟨Λ₀, counts⟩ := Cells.Action.exists_counts (𝔎 := c.𝔎) (H := c.H) pure (builds c.Q c.mem) C (div_pos pε four_pos)
  refine ⟨max (Λ₀ + 1) 5, fun Λ₁ => ⟨4 * (2 ^ (c.square.d + 1) * ((|(Λ₁ : ℝ)| + 5) * (C + 1)) ^ c.square.d), by positivity, fun β near => ?_⟩⟩
  obtain ⟨W, m, sub⟩ := (mem_nhds_subtype ..).1 (inter_mem near divides)
  obtain ⟨U, le, o, m : 1 ∈ U⟩ := mem_nhds_iff.1 m
  replace sub {g : c.𝔾} (m : g.1 ∈ U) := sub (a := g) (le m)
  filter_upwards [mem_inf_of_left (((counts Λ₁).and ((eventually_gt_nhds one_pos).and ((tendsto_inv₀ one_ne_zero).eventually_le_const (u := 1 + 1) (by simp)))).comap Setup.Cell.κ),
    mem_inf_of_right ((eventually_smallSets_subset.2 ((o.preimage continuous_subtype_val).mem_nhds (x := (1 : Label n)) m)).comap _)] with κ ⟨counts, pκ, up⟩ inside
  obtain ⟨act, incl, same⟩ : ∃ act : κ.𝓒.Action (c.Q.square c.mem) c.H, act.incl = c.incl ∧ ∀ g, act.act g = turn c.Q c.mem (c.ι g.1, c.ι g.2) :=
    ⟨c.Q.cellAction c.mem c.ι c.incl κ.dense κ.same, rfl, fun g => RingEquiv.ext fun f => (c.Q.translate_eq c.ι g f).trans (turn_eq _ f).symm⟩
  obtain ⟨C₀, -, small⟩ := κ.small
  have pρ := κ.ρ_pos; have pv := c.square.vol_pos
  obtain ⟨D, total⟩ := eventually_atTop.1 (act.eventually_total pure small κ.sharp pρ one_pos pκ up)
  have large := (tendsto_ratCast_atTop_iff (R := ℝ) |>.2 tendsto_id).eventually_ge_atTop
  filter_upwards [counts act κ.nonempty pρ small κ.sharp κ.thin, large D.1, large D.2] with b counts (l₁ : D.1 ≤ b) (l₂ : D.2 ≤ b) 𝓓 ne range ν m k τ lτ ε' pε'
  by_cases direct : ∃ 𝓢 Φ, IsDirect c.Q c.mem false ν τ 𝓢 Φ; swap
  · exact ⟨1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ => .of_forall fun _ _ => .of_forall fun _ => .of_forall fun _ _ h => (direct ⟨_, _, h⟩).elim⟩
  obtain ⟨_, _, direct⟩ := direct
  obtain ⟨_, model⟩ := Layer.exists_least direct
  have pν : 0 < ν := direct.comes.pos
  have pb := counts.pos; have pb' : (0 : ℝ) < b := by positivity
  have five : 5 * b ≤ Λ₁ * b := ne.elim fun t m => by grw [← (range t m).2, ← (range t m).1, ← le_max_right]
  have five' : (5 * b : ℝ) ≤ Λ₁ * b := by exact_mod_cast five
  obtain ⟨η, pη, main⟩ := LayerParameters.exists_outranked (k + 1) (β := U) (𝓓 := 𝓓) {
      act, ι := c.ι, same, C, C₀, ν, r₁ := _, r₂ := _, r₃ := κ.ρ * (2 ^ (c.square.d + 1) * ((|(Λ₁ : ℝ)| + 5) * (C + 1)) ^ c.square.d), b, u := b / (C + 1), top := Λ₁ * b, τ, 𝓔 := _
      hom := eC ▸ c.uniform', pure, small, counts, range := ⟨five, lτ⟩, pos₁ := by positivity, pos₃ := by positivity
      direct y := ⟨_, (model.exists_direct y (empty_subset _) countable_empty).imp fun _ => And.left⟩
      room := ⟨⟨by positivity, div_le_self pb.le (by simp)⟩, by push_cast; rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; linarith⟩
      indexMulColengthLe l := (total _ ⟨by rw [Layer.deg_apply]; push_cast; linarith, by rw [Layer.deg_apply]; push_cast; linarith⟩ l).trans <| ENNReal.ofReal_le_ofReal <| by
        simp only [mul_assoc, ← mul_pow, one_add_one_eq_two, Layer.deg_apply]; push_cast
        rw [mul_div_cancel₀ _ (by positivity)]; gcongr; exacts [by linarith, by nlinarith [le_abs_self (Λ₁ : ℝ)]] }
    ⟨fun g m => ⟨special_le (c.le m), absDet_special g (c.le m)⟩, c.settles, κ.shrinks,
      fun h x m => c.𝔾.topologicalClosure.mul_mem (subset_closure (show (κ.𝓒.label (act.incl h)).1 ∈ c.𝔾 from incl ▸ κ.same h ▸ (c.ι h).2)) (κ.near ⟨x, m, rfl⟩), o, image_subset_iff.2 inside⟩
    ne (fun t m => ⟨Icc_subset_Icc (by nlinarith [(range t m).1, le_max_left (Λ₀ + 1) 5]) (range t m).2, (range t m).2⟩) m (ε := κ.ρ * ν / c.square.vol * ε') (by positivity)
  refine ⟨η, pη, fun a v K ma mK Λ _ G M θ slow => ?_⟩
  obtain ⟨θ', mθ', eq⟩ := slow.dvd
  have p := ma.1.trans ma.2
  have mθ := c.square.graded.mul_mem (Setup.fst_mem (c.Θ_mem p)) (Setup.snd_mem (c.Θ_mem p))
  rw [Prod.mk_add_mk, add_zero, zero_add] at mθ
  have lv : v ≤ K := (le_mul_of_one_le_left p (Nat.one_le_cast.2 lA)).trans mK.1
  refine (main ⟨ma.1, ma.2.trans lv⟩ mK.2 slow.mem mθ' slow.scalar eq ((v, v), c.square.theta (v, v)) mθ p
    (((c.Θ_scalar v).map c.square.fst).mul ((c.Θ_scalar v).map c.square.snd)) (fun g m => ?_) G M slow.size slow.deg slow.moved).mono
      fun l h i => (h i).mono fun F h => h.mono fun 𝓢 h Φ direct => ?_
  · obtain ⟨u, mu, e⟩ := (sub m).2 v K p mK.1
    have key {R R₂ : Type} [OpField R] [OpField R₂] (y x : R →ₒ R₂) {θ} (h : IsScalar θ) (u s) : y θ * x θ * (y u * x s) = y (θ * u) * x (θ * s) := by
      rw [((h.map x).commute _).mul_mul_mul_comm, map_mul, map_mul]
    refine ⟨_, ?_, (key (R := c.R) c.square.fst c.square.snd (c.Θ_scalar v) u (c.Θ (K - v : ℚ))).trans (congrArg₂ _ (congrArg _ e) (congrArg _ ?_))⟩
    · simpa using! c.square.graded.mul_mem (Setup.fst_mem mu) (Setup.snd_mem (c.Θ_mem (sub_nonneg.2 lv)))
    · exact (AddChar.map_add_eq_mul ..).symm.trans (congrArg _ (by simp))
  obtain ⟨one, two⟩ := h Φ direct
  dsimp only at one two
  refine ⟨fun u ρ lu weak μ source => ?_, fun t m => (two t m).trans_eq (by ring)⟩
  have pμ : 0 ≤ μ := by
    refine (weak.nonneg ?_).trans (source 1 (mem_of_mem_nhds near))
    rw [Formal.image, Grading.along_plain]; simp only [Blur.ModuleRanks.Setup.act_one]
    exact Grading.fits_plain ma.1 slow.mem (by constructor <;> dsimp only <;> linarith [ma.1, ma.2, mK.2]) (Grading.rows_rel (slow.deg · |>.1) M.mem)
  refine (one lu weak μ pμ fun g m => source g (sub m).1).trans ?_
  have : 0 ≤ κ.ρ * ν / c.square.vol * ε * μ := by positivity
  linear_combination 3 / 4 * this

end FormsAsCovers.Summit.Robustness.Second

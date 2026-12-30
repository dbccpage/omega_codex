import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.Macaulay
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.Presentation

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Formula.System
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology Submodule
open scoped ENNReal NNReal
variable {R 𝔾 ℒ : Type} [Sections R] [Group 𝔾] [MulSemiringAction 𝔾 R] [Preorder ℒ] [Countable ℒ] {X : Set (ℝ × R)} {C : ℝ} {a T : ℚ} {u s : R}
  {Ω : ℒ → Type} [∀ l, Fintype (Ω l)] {I : ∀ l, Ω l → Set (ℝ × R)} {Y : Geometry R} {S : System I Y.toSpace} (h : Nice 𝔾 Y C)

variable (I) in
structure Factors (N : ThickModuleData Y.toSpace) (T : ℚ) (F : Submodule N.Λ N.M.V) (r : ℝ≥0∞) : Prop where
  le (l : ℒ) : N.M.top T ⊓ ⨅ c, N.cl (I l c) T ≤ F
  rank : ∀ ε > 0, ∀ᶠ l in atTop, N.G (N.M.part T ⊓ F) (⨅ c, N.cl (I l c) T) + r ≤ ∑ c, N.quo (I l c) T + ε

include h

theorem Spans.forms (spans : S.Spans u a) (pT : 0 < T) (ms : s ∈ sec R a) (cu : Commute s u) (cA : ∀ p ∈ S.A, Commute s p.2) (cI : ∀ l c, ∀ p ∈ I l c, Commute s p.2) :
    ∃ L ∈ sec R a, ∃ K, IsGens K ∧ (∀ p ∈ K, p.1 ≤ T + a ∧ u * p.2 ∈ secs Y.toSpace S.B (S.w + p.1)) ∧ ∀ᶠ N : ThickModuleData Y.toSpace in largeRingFilter _, (∀ g ∈ N.𝒢, 0 ≤ g) →
      ∀ W ≥ N.cl K (T + a), Factors I N T (W.comap (N.M.act T (T + a) L)) (N.G (N.im s T (T + a)) W) := by
  have pT : (0 : ℝ) < T := mod_cast pT
  choose L mL lift using fun l c => spans.lift h le_rfl (S.a_mem l c) ms
  obtain ⟨L₀, m₀, lift₀⟩ : ∃ L₀ ∈ sec R a, ∀ _ : ℒ, S.θ * s - u * L₀ ∈ secs Y.toSpace S.B (S.w + a) := (isEmpty_or_nonempty ℒ).elim (fun _ => ⟨0, by simp⟩) fun ⟨l⟩ =>
    (spans.lift h le_rfl (m := S.θ) (by simpa using add_mem (ideal_sections_mono (J := S.A) Set.subset_union_right (S.sum l)) (sum_mem (t := .univ) fun c _ => S.a_mem l c)) ms).imp
      fun _ k => ⟨k.1, fun _ => k.2⟩
  choose τ mτ rank late using fun n : ℕ => decompose h spans.mem (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨z, full⟩ := h.exists_inverse mτ rank
  choose b late using fun n => Filter.skolem.1 (late n)
  let F := (⋃ l, ⋃ c, (L l c * ·.2) '' I l c) ∪ (Set.range fun l => L₀ - ∑ c, L l c) ∪ .range fun p : ℕ × ℒ => s * τ p.1 - ∑ c, L p.2 c * b p.1 p.2 c
  let K := {p ∈ (rationalSubring : Set ℝ) ×ˢ F | p.2 ∈ sec R p.1 ∧ p.1 ≤ T + a ∧ u * p.2 ∈ secs Y.toSpace S.B (S.w + p.1)}
  have gens : IsGens K := ⟨(rats_countable.prod (((Set.countable_iUnion fun l => Set.countable_iUnion fun c => ((S.emb l).src c).count.image _).union
    (Set.countable_range _)).union (Set.countable_range _))).mono (Set.sep_subset ..), fun _ m => m.2.1, fun _ m => m.1.1⟩
  have k₁ (l c p) (m : p ∈ I l c) (le : p.1 ≤ T) : L l c * p.2 ∈ secs Y.toSpace K (a + p.1) := by
    have i := (S.emb l).src c
    refine gens.secs (p := (_, _)) ⟨⟨add_mem (cast_mem a) (i.rat p m), .inl (.inl (Set.mem_iUnion₂.2 ⟨l, c, p, m, rfl⟩))⟩, mul_mem_sec (mL l c) (i.mem p m), by dsimp; linarith, ?_⟩
    convert sub_mem (ideal_sections_mul (w' := S.w + (a + p.1)) (((S.emb l).takes c).secs (i.secs m) rfl) ms) (ideal_sections_mul (lift l c) (i.mem p m)) using 1
    simp [sub_mul, mul_assoc, (cI l c p m).eq]
  have k₂ (l) : ((a : ℝ), L₀ - ∑ c, L l c) ∈ K := by
    refine ⟨⟨cast_mem a, .inl (.inr ⟨l, rfl⟩)⟩, sub_mem m₀ (sum_mem fun c _ => mL l c), by simpa using pT.le, ?_⟩
    convert sub_mem (add_mem (ideal_sections_mul (S.sum l) ms rfl) (sum_mem (t := .univ) fun c _ => lift l c)) (lift₀ l) using 1
    simp [sub_mul, mul_sub, Finset.mul_sum, Finset.sum_mul]
  let K' (l) := (Set.range fun c => ((a : ℝ), L l c)) ∪ K
  have k₃ (t) : Tendsto (fun l => Y.G (Y.im s t) (Y.ideal (K' l) (a + t))) atTop (𝓝 0) := ENNReal.tendsto_nhds_zero.2 fun ε pos => by
    obtain ⟨n, small, narrow⟩ := (((full t).eventually_le_const pos).and (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const pT)).exists
    refine (late n).mono fun l ⟨mb, null⟩ => (G_cl.ge.trans ((Y.G.map_left ..).trans_le (Y.G.anti_right fun ξ x => ?_))).trans small
    have : (a + 1 / (n + 1 : ℝ), s * τ n - ∑ c, L l c * b n l c) ∈ K := by
      refine ⟨⟨⟨a + 1 / (n + 1), by simp⟩, .inr ⟨(n, l), rfl⟩⟩, sub_mem (mul_mem_sec ms (mτ n)) (sum_mem fun c _ => mul_mem_sec (mL l c) (mb c)), by dsimp; linarith, ?_⟩
      convert add_mem ((Takes.of_commute S.gens ms (cA · <| .inr ·)).secs (w' := S.w + (a + 1 / (n + 1))) null)
        (sum_mem (t := .univ) fun c _ => ideal_sections_mul (lift l c) (mb c)) using 1
      simp [sub_mul, mul_sub, Finset.mul_sum, ← mul_assoc, cu.eq, fun c => (cA _ (.inl ⟨⟨l, c⟩, rfl⟩)).eq]
    have := idealSections_smul (D := a + t) (add_mem (ideal_sections_mono (J := K' l) Set.subset_union_right (gens.secs this))
      (sum_mem (t := .univ) fun c _ => ideal_sections_mul (mem_ideal_sections (.inl ⟨c, rfl⟩) (mL l c)) (mb c) rfl)) (mem_back.1 x).1 (by ring)
    simpa [mul_smul, (mem_back.1 x).2] using this
  refine ⟨L₀, m₀, K, gens, fun _ m => m.2.2, ?_⟩
  filter_upwards [ThickModuleData.has m₀, eventually_countable_forall.2 fun l => eventually_all.2 fun c => (ThickModuleData.has (mL l c)).and
    (ThickModuleData.takes_at (a := T) (b := T + a) ((S.emb l).src c) gens (mL l c)),
    eventually_countable_forall.2 fun l => ThickModuleData.near (a := T) (b := T + a) ((IsGens.range (mL l) fun _ => cast_mem a).union gens) ms] with N has₀ each near pos W le
  have has (l c) : L l c ∈ N.𝓡.sec (T + a - T) := (each l c).1.mem
  let ψ (l) : (Ω l → N.M.V) →ₗ[N.Λ] N.M.V := ∑ c, N.M.act T (T + a) (L l c) ∘ₗ .proj c
  have kills (l) : (Submodule.pi .univ fun c => N.cl (I l c) T) ≤ W.comap (ψ l) := fun ξ m => by
    simp only [Submodule.mem_comap, ψ, LinearMap.sum_apply]
    refine sum_mem fun c _ => le ((each l c).2 (fun g k p i => ?_) (m c trivial))
    obtain low | high := le_or_gt p.1 T
    · exact Y.times_le.2 fun _ x => idealSections_smul (k₁ l c p i low) x (by push_cast; ring)
    simp [Space.im, Space.times, h.empty (t := T - g - p.1) (by linarith [Rat.cast_nonneg (K := ℝ) |>.2 (pos g k)])]
  have same (l) {ξ} (x : ξ ∈ N.M.top T) : N.M.act T (T + a) L₀ ξ - ψ l (fun _ => ξ) ∈ W := by
    simpa [ψ, N.thick.map_sub (has₀.mem (a := T) (b := T + a)) (sum_mem fun c _ => has l c), N.thick.map_sum _ (has l)] using le (ThickModuleData.im_le (a := T) (k₂ l) (by simp) ⟨ξ, x, rfl⟩)
  refine ⟨fun l ξ m => (sub_mem_iff_left W (kills l fun c _ => (Submodule.mem_iInf _).1 m.2 c)).1 (same l m.1), fun ε p => ?_⟩
  filter_upwards [(ENNReal.Tendsto.const_mul (a := N.m) (tendsto_finsetSum N.𝒢 fun g _ => k₃ (T - g)) (by simp)).eventually_le_const (u := ε) (by simpa)] with l small
  have sum := (N.G.map_add_comap (ψ l) (kills l) (.pi .univ fun _ => N.M.part T)).trans (N.G.pi ..)
  simp only [ThickModuleData.quo]; rw [← sum, add_comm (N.G (Submodule.map (ψ l) _) W), add_assoc]
  refine add_le_add ?_ ?_
  · refine (N.G.comap_le (.pi fun _ => .id) _ _).trans' (N.G.mono (fun ξ m => ?_) fun ξ m => ?_)
    exacts [⟨fun _ _ => m.1, (sub_mem_iff_right W m.2).1 (same l (N.thick.part_le m.1))⟩, (Submodule.mem_iInf _).2 (m · trivial)]
  rw [add_comm _ ε, ← N.G.sup_self (Submodule.map (ψ l) _), ← N.G.closure_left (_ ⊔ W)]
  refine (N.G.triangle ..).trans (add_le_add ((near l).trans (by simpa only [Rat.cast_add, add_comm (T : ℝ), add_sub_assoc] using small)) (N.G.mono_left ?_))
  refine N.G.le_closure_iff.2 (ThickModuleData.cl_le (le_sup_of_le_right (ThickModuleData.bot_le_cl.trans le)) fun t _ _ m e => N.G.eq_zero
    (m.elim ?_ fun m => le_sup_of_le_right ((ThickModuleData.im_le m e).trans le)))
  rintro ⟨c, ⟨⟩⟩
  obtain rfl : t = T := by simpa using e
  rw [← ThickModuleData.map_part (has l c)]
  rintro _ ⟨ξ, x, rfl⟩
  classical exact mem_sup_left ⟨Pi.single c ξ, le_comap_single_pi (fun _ => N.M.part t) x, by simp [ψ, Pi.single_apply, apply_ite]⟩

variable (Y) in
def HasForms (θ : ℚ) (c : ℝ≥0) : Prop := ∀ {ℒ : Type} [Preorder ℒ] [Countable ℒ] {Ω : ℒ → Type} [∀ l, Fintype (Ω l)] {I : ∀ l, Ω l → Set (ℝ × R)} {S : System I Y.toSpace}
  {u X} {a T : ℚ}, S.Presents u X a (T + a) a → 0 < T → 2 * a ≤ θ * T → ∃ L ∈ sec R (3 * a), ∀ᶠ N : ThickModuleData Y.toSpace in largeRingFilter _, ↑N.𝒢 ⊆ Set.Icc 0 a →
    ∃ r, Factors I N T ((N.cl X (T + 3 * a)).comap (N.M.act T (T + 3 * a) L)) r ∧ N.quo X (T + 3 * a) ≤ (1 + c) * r

theorem exists_hasForms {c : ℝ≥0} (pos : 0 < c) : ∃ θ > 0, HasForms Y θ c := by
  obtain ⟨n, big⟩ := exists_nat_ge ((2 + c) / c)
  obtain ⟨θ, pθ, gen⟩ := h.general n
  refine ⟨θ, pθ, fun {ℒ _ _ Ω _ I S u X a T} p pT narrow => ?_⟩
  have pa : 0 < a := mod_cast p.pos
  obtain ⟨s, ms, e, me, comm, onto, small⟩ := gen a pa _ ((((p.gens.count.union S.isGens.count).union
    (Set.countable_iUnion fun l => Set.countable_iUnion fun c => ((S.emb l).src c).count)).image Prod.snd).insert u)
  obtain ⟨L, mL, K, gens, ker, forms⟩ := p.forms h pT ms (comm _ (.inl rfl)) (fun p m => comm _ (.inr ⟨p, .inl (.inr m), rfl⟩))
    fun l c p m => comm _ (.inr ⟨p, .inr (Set.mem_iUnion₂.2 ⟨l, c, m⟩), rfl⟩)
  obtain ⟨s', ms', e', me', comm', onto', small'⟩ := gen (2 * a) (by positivity) _ (((p.gens.count.union gens.count).image Prod.snd).insert e)
  push_cast at ms' onto'
  have mss : s' * s ∈ sec R (3 * a) := sec_mul ms' ms
  have gJ := ((IsGens.empty.insert (const_mem me') (zero_mem _)).insert (const_mem me) (zero_mem _)).insert mss ⟨3 * a, by simp⟩
  refine ⟨s' * L, sec_mul ms' mL, ?_⟩
  filter_upwards [forms, small X p.gens (fun p m => .inr ⟨p, .inl (.inl m), rfl⟩) (T + 3 * a), small' X p.gens (fun p m => .inr ⟨p, .inl m, rfl⟩) (T + 3 * a),
    ThickModuleData.takes_at (a := T + a) (b := T + 3 * a) gens p.gens ms', ThickModuleData.has ms, ThickModuleData.has ms', ThickModuleData.has mL,
    ThickModuleData.inside (a := T + 3 * a) gJ (const_mem (one_mem _)) (add_zero _)] with N forms small small' takes hs hs' hL inside sub
  have low (g) (m : g ∈ N.𝒢) : (g : ℝ) ≤ a := mod_cast (sub m).2
  have := forms (fun g m => (sub m).1) _ <| takes fun g m q k => by
    rw [(comm' _ (.inr ⟨q, .inr k, rfl⟩)).eq]
    refine (Y.im_mul_le _ ms' _).trans ((p.ker_le h (gens.mem q k) (ker q k).2 (ker q k).1 ?_).trans_eq (congrArg _ (by push_cast; ring)))
    push_cast; linarith [low g m]
  rw [← comap_comp, ← Module.End.mul_eq_comp, ← N.thick.mul hs'.mem hL.mem, ← N.G.map_left, ThickModuleData.map_im hs'.mem hs.mem] at this
  refine ⟨_, this, ?_⟩
  have : N.quo X (T + 3 * a) ≤ N.G (N.im (s' * s) T (T + 3 * a)) (N.cl X (T + 3 * a)) + (N.quo X (T + 3 * a) / (n + 1) + N.quo X (T + 3 * a) / (n + 1)) := by
    refine (N.G.mono_left (inside fun g m => ?_)).trans ?_
    · have room : (2 * a : ℝ) ≤ θ * T := mod_cast narrow
      have pθ : (0 : ℝ) < θ := mod_cast pθ
      refine (Y.times_one _).trans_le ((onto' _ (by push_cast; nlinarith [low g m, p.pos])).trans (Y.G.closed_closure _ ((Y.G.closure_left ..).trans (Y.G.eq_zero ?_))))
      refine iSup_le fun ⟨q, k⟩ => Y.times_le.2 fun ξ x => ?_
      obtain rfl | rfl := k
      · refine add_sub_cancel (2 * a : ℝ) ((T + 3 * a : ℚ) - g) ▸ (Takes.of_gens ms' ?_).smul (onto _ (by push_cast; nlinarith [low g m, p.pos]) x)
        rintro _ (rfl | rfl)
        · exact (by ring : (3 * a : ℝ) = 2 * a + a) ▸ mem_ideal_sections (.inl rfl) mss
        · exact (comm' _ (.inl rfl)).eq ▸ ideal_sections_mul (mem_ideal_sections (.inr (.inl rfl)) (const_mem me)) ms' (add_comm ..)
      · exact idealSections_smul (mem_ideal_sections (.inr (.inr (.inl rfl))) (const_mem me')) x (add_sub_cancel ..)
    grw [ThickModuleData.excess_insert (a := T), ThickModuleData.excess_insert (add_zero _), ThickModuleData.excess_insert (add_zero _), small, small', N.G.eq_zero (ThickModuleData.cl_mono X.empty_subset), add_zero]
  generalize N.G (N.im (s' * s) T (T + 3 * a)) (N.cl X (T + 3 * a)) = x at this
  induction x with
  | top => simp
  | coe x =>
  lift N.quo X (T + 3 * a) to ℝ≥0 using ThickModuleData.quo_ne_top with y
  rw [← Nat.cast_succ, ← ENNReal.coe_natCast, ← ENNReal.coe_div (by simp)] at this
  replace this : (y : ℝ) ≤ x + (y / (n + 1) + y / (n + 1)) := mod_cast this
  replace big : (2 + c : ℝ) ≤ n * c := mod_cast (div_le_iff₀ pos).1 big
  suffices (y : ℝ) ≤ (1 + c) * x from mod_cast this
  field_simp at this
  exact le_of_mul_le_mul_left (by nlinarith [y.coe_nonneg, c.coe_nonneg]) n.cast_add_one_pos

end FormsAsCovers.Blur.ModuleRanks.Formula.System

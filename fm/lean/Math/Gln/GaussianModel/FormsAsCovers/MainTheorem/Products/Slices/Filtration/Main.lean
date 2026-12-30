import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Filtration.FiltrationLengths
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Filtration.TightRegularSteps
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.FibreChain

noncomputable section
namespace FormsAsCovers.Summit.Products.Lat.Flight
open Grand.Limit Stage Finset Filter Topology

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {𝒟 : Family W} {Δ : Deform F} {g o : Point}
  {T A B : W.Part} {w : Weight} {C M l κ μ m e τ ρ δ : ℝ} {R q n : ℕ} {f : ℚ≥0}
set_option linter.unusedSectionVars false

structure Poised (Δ : Deform F) (𝒟 : Family W) (w : Weight) (κ : ℝ) (g : Point) (q : ℕ) (A B : W.Part) (m e : ℝ) : Prop where
  sum : Taut Δ 𝒟 (w.both κ) g A B e
  rows : ∀ b ≤ 2 * q, letI o := grid q 0 b 0; Taut Δ 𝒟 w (g + o) (𝒟.span o A) (𝒟.span o B) e ∧ exc (g + o) (𝒟.span o B) (𝒟.span o A) ≤ m
  first : ∀ b ≤ q, letI o := grid q 0 b 0; 𝒟.Lasts .one (3 * (d + 1))⁻¹ (g + o) (𝒟.span o B) ⊤ e
  second : ∀ a ≤ q, letI o := grid q a 0 0; 𝒟.kernel (g + o) (Dir.two.by 1) (𝒟.span o B) ⊤ ≤ e

theorem poised [fits : Δ.Fits 𝒟] {S : Stairs 𝒟 (g + Dir.fast.by (R * f)) f R} (r : Δ.Ready 𝒟 g q M l κ A B m e) (h : Δ.Ranges 𝒟 q C l κ) (μp : μ ∈ Set.Ioc 0 (3 * (d + 1) : ℝ)⁻¹)
    (lasts : ∀ a ≤ q, 𝒟.Lasts .two μ (g + grid q a 0 0) (𝒟.span (grid q a 0 0) B) ⊤ (μ * e)) (s : 𝒟.Still g q A B T (4 * R * f) τ) (c : S.Climbs q A B ρ τ)
    (τp : 0 ≤ τ) (small : M * τ ≤ e) (tiny : τ ≤ μ * e) (size : 4 * τ ≤ m) : letI t := Dir.fast.by (R * f)
    Poised Δ 𝒟 (θ r.one_le l) κ (g + t + t) q (𝒟.span t S.A) (𝒟.span t S.Z ⊔ 𝒟.span (Dir.fast.by (R * f + R * f)) B) (2 * m) ((50 + 48 * C) * e) := by
  obtain ⟨Cp, lp, κp⟩ := h.nonneg
  obtain ⟨z, unit⟩ := exists_unit W (R * f + R * f)
  have fine := fits.fine
  have Mp := zero_le_one.trans r.one_le
  have sum : Taut Δ 𝒟 ((θ r.one_le l).both κ) g A B e := .of r.sum
  have ep := sum.nonneg
  have le := (le_mul_of_one_le_left τp r.one_le).trans small
  have x := mul_le_mul_of_nonneg h.first.2 small lp ep
  have y := mul_le_mul_of_nonneg h.second.2 le κp ep
  have p := mul_nonneg Cp ep
  have row : g + Dir.fast.by (R * f + R * f) = g + Dir.fast.by (R * f) + Dir.fast.by (R * f) := by rw [add_assoc, Slices.by_add]
  have go {I} := follows (I := I) s fine (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by norm_cast; omega) (by simp)) unit row
  have a := (go (by simp) sum.left (s.sits.mono sum.le le_rfl)).mono (τ' := 2 * τ) (by linarith only [τp])
  have t := (go (by simp) s.isDef (.of_le le_rfl)).mono (τ' := 2 * τ) (by linarith only [τp])
  have b := (go (by simp) sum.right s.sits).sup (S.right.span fine (e := Dir.fast.by (R * f)) rfl) (by
    rintro _ ⟨i, li, j, lj, rfl⟩
    rw [(same_spans fine S.right rfl (add_assoc ..).symm).exc (same_spans fine sum.right rfl (by rw [← add_assoc, row])), ← Slices.by_add, add_assoc (g + _), add_assoc (Dir.fast.by _)]
    exact c.inside R (by omega) i li j lj)
  have same := (((Same.of c.base).span (𝒟 := 𝒟) _).trans (same_spans fine sum.left (Slices.by_add ..) row)).symm
  have left := S.left.span fine (e := Dir.fast.by (R * f)) rfl
  have old := (𝒟.span_mono (Dir.fast.by (R * f + R * f)) sum.le).trans (le_sup_right (a := 𝒟.span (Dir.fast.by (R * f)) S.Z))
  have new := (𝒟.span_mono (Dir.fast.by (R * f)) S.le).trans (le_sup_left (b := 𝒟.span (Dir.fast.by (R * f + R * f)) B))
  have top i (m : i ∈ [Dir.one, .two]) {o : Point} (flat : o .slow = 0) :
      𝒟.Lasts i (3 * (d + 1))⁻¹ (g + Dir.fast.by (R * f) + Dir.fast.by (R * f) + o) (𝒟.span o (𝒟.span (Dir.fast.by (R * f + R * f)) T)) ⊤ 0 := by
    have z : (Dir.fast.by (R * f + R * f) + o) .slow = 0 := by simpa
    rw [← row, add_assoc]
    exact lasts_congr (s.top i m _ z) (s.isDef.span fine z) (.top (s.isDef.span fine z).has) le_top (same_spans fine s.isDef rfl rfl).symm (.of_le le_rfl)
  have firm {g I} (h : 𝒟.Lasts .one (3 * (d + 1))⁻¹ g I ⊤ 0) : 𝒟.NoLowSlopeAbove g I 0 := (firm_four_mul_of_lasts h).mono (mul_zero _).le
  have one j (lj : j ≤ 2 * q) : ∀ o ∈ ({0, Dir.one.by 1} : Set Point), grid q 0 j 0 + o ∈ mesh q := by
    rintro _ (rfl | rfl)
    exacts [⟨0, by omega, j, lj, (add_zero _).symm⟩, ⟨q, le_rfl, j, lj, by rw [← end_one h.pos, add_comm, grid_add]⟩]
  have range : (3 * (d + 1) : ℝ)⁻¹ ∈ Set.Icc 0 1 := ⟨by positivity, inv_le_one_of_one_le₀ (by norm_cast; omega)⟩
  refine ⟨?_, fun j lj => ⟨?_, ?_⟩, fun j lj => ?_, fun i li => ?_⟩
  · refine ((a.taut b t (zero_mem_mesh q) ⟨q, le_rfl, 0, by omega, end_one h.pos⟩ (.inr ⟨0, by omega, _, le_rfl, end_two h.pos⟩) (add_nonneg (mul_nonneg Mp lp) κp) old
      (by simpa only [add_zero, t.left.span_zero fine] using firm (s.top _ (by simp) 0 rfl))
      (by simpa only [add_zero, t.right.span_zero fine] using firm (top _ (by simp) (o := 0) rfl)) sum).congr left b.right new same (.refl _)).mono ?_
    simp only [Weight.both, θ]; linarith only [x, y, small, le]
  · have flat := grid_flat q 0 j
    refine (((a.span flat (one j lj)).taut (b.span flat (one j lj)) (t.span flat (one j lj)) (.inl rfl) (.inr rfl) (.inl rfl) (mul_nonneg Mp lp) (𝒟.span_mono _ old)
      (firm (s.top _ (by simp) _ flat)) (firm (top _ (by simp) flat)) (ready_row r lj)).congr (left.span fine flat) (b.right.span fine flat) (𝒟.span_mono _ new) (same.span _) (.refl _)).mono ?_
    simp only [θ]; linarith only [x, small, p, ep]
  · have m : grid q 0 j 0 ∈ mesh q := ⟨0, by omega, j, lj, rfl⟩
    have k := ready_size r lj
    rw [excess_eq_sub_of_le (I := 𝒟.bot) (J := 𝒟.span _ _) le_sup_right (𝒟.span_mono _ sum.le)] at k
    rw [← (Same.refl _).exc (same.span _), excess_eq_sub_of_le (I := 𝒟.bot) (J := 𝒟.span _ _) le_sup_right (𝒟.span_mono _ old)]
    linarith only [k, b.upper m, a.lower m a.sits a.le, size]
  · have flat := grid_flat q 0 j
    exact lasts_mono ((b.span flat (one j (by omega))).lasts (t.span flat (one j (by omega))) (.inl rfl) (.inr rfl) range (r.right.first j lj) (top _ (by simp) flat)) le_rfl
      (by linarith only [div_le_self ep r.one_le, le, p, ep])
  · have flat := grid_flat q i 0
    have two : ∀ o ∈ ({0, Dir.two.by 1} : Set Point), grid q i 0 0 + o ∈ mesh q := by
      rintro _ (rfl | rfl)
      exacts [⟨i, li, 0, by omega, (add_zero _).symm⟩, ⟨i, li, _, le_rfl, by rw [← end_two h.pos, grid_add]⟩]
    have k := ((b.span flat two).lasts (t.span flat two) (.inl rfl) (.inr rfl) ⟨μp.1.le, μp.2.trans range.2⟩ (lasts i li) (lasts_mono (top _ (by simp) flat) μp.2 le_rfl)).kernel_le
      fine nofun (b.span flat two).right (.top (b.span flat two).right.has) le_top μp.1.le
    exact (le_of_mul_le_mul_left (c := 9 * e) (by linarith only [k, tiny]) μp.1).trans (by linarith only [p, ep])

section
variable {L : Leg ι} (S : Stairs 𝒟 g L.f R) (z : W.Scalar (Dir.fast.by L.f))

theorem same_step (fine : 𝒟.IsFine) (l : n ≤ R) (o) : Same (g + (Dir.fast.by (R * L.f) + o)) (𝒟.span o (S.step z 0 n)) (S.step z o n) := by
  simpa only [add_zero, zero_add, add_assoc, Leg.up] using Same.of (Steps.gap_step z S fine (o := 0) rfl l o)

theorem exists_flight (fine : 𝒟.IsFine) (b : 𝒟.Def (g + Dir.fast.by (R * L.f)) B) (le : 𝒟.span (Dir.fast.by (R * L.f)) S.Z ≤ B) : ∃ Y : ℕ → W.Part, Monotone Y ∧
    (∀ n, 𝒟.Def (g + Dir.fast.by (R * L.f)) (Y n)) ∧ 𝒟.span (Dir.fast.by (R * L.f)) S.A = Y 0 ∧ B = Y (R + 1 + 1) ∧ Y (R + 1 + 2) = ⊤ ∧ ∀ n ≤ R, S.step z 0 n = Y (n + 1) := by
  refine ⟨(Nat.casesOn · (𝒟.span (Dir.fast.by (R * L.f)) S.A) fun n => if n ≤ R then S.step z 0 n else if n = R + 1 then B else ⊤), monotone_nat_of_le_succ ?_, ?_, rfl,
    by simp, by simp [show ¬R + 2 ≤ R by omega], fun n l => by simp [l]⟩ <;> rintro (_ | n) <;> dsimp only [Nat.casesOn, Nat.rec_zero, Nat.rec_add_one]
  · rw [ite_eq_left R.zero_le, Stairs.step, add_zero (Dir.fast.by (R * L.f))]; exact le_sup_right
  · split_ifs <;> first | omega | exact le_top | skip
    · exact Steps.step_le z S fine (by omega) 0
    · rwa [show n = R by omega, Steps.step_last, add_zero]
  · exact S.left.span fine rfl
  · split_ifs with l
    exacts [by simpa only [add_zero, Leg.up] using Steps.step_def z S fine (o := 0) rfl l, b, .top b.has]

theorem low_step [fits : Δ.Fits 𝒟] {w' : Weight} (flat : o .slow = 0) (l : n ≤ R) (h : IsLow Δ 𝒟 w (g + (L.up n + o)) (𝒟.span (L.up n + o) S.A) (𝒟.span (L.up n + o) S.Z) τ)
    (le : w'.m ≤ w.m ∧ w'.s ≤ w.s ∧ w.l ≤ w'.l) : IsLow Δ 𝒟 w' (g + L.up R + o) (𝒟.span o (𝒟.span (L.up R) S.A)) (𝒟.span o (S.step z 0 n)) τ := by
  have fine := fits.fine
  have a n := S.left.span fine (Steps.up_slow L flat n)
  have b := S.right.span fine (Steps.up_slow L flat n)
  let u := Δ.map (g' := g + (L.up R + o)) (fine.scalar (Steps.raised z (R - n))) b.has rfl (by rw [add_assoc, Steps.up_rest L l])
  have k := (((low_iff (Δ := Δ) (I := ⟨_, a n⟩) (J := ⟨_, b⟩)).2 h).weight le.1 le.2.1 le.2.2).map u (A' := ⟨_, a R⟩)
    (Slices.le_iff.2 (sup_le (map_spans _ (Steps.up_rest L l o) _) le_sup_right))
  have c := (Steps.step_def z S fine (o := 0) rfl l).span fine flat
  have s := (same_spans (o := L.up R) (t := o) fine S.left rfl rfl).2
  have t := same_step S z fine l o
  rw [Steps.step_eq z S o] at t
  rw [add_zero] at c
  rw [add_assoc] at c ⊢
  exact (low_iff.1 k).congr (a R) (u.map _).2 c s (t.2.mono (sup_le_sup_left le_sup_right _) le_sup_left) (t.1.trans ((Sits.of_le le_sup_left).sup s))

end

theorem Shared.tail {p : ℕ → ℝ → Prop} (h : Shared (R + 1 + 1) e p) (z : ∀ x, p 0 x → 0 ≤ x) : ∃ x, p (R + 1) x ∧ Shared R (e - x) fun n => p (n + 1) := by
  obtain ⟨u, a, b⟩ := h
  rw [sum_range_succ, sum_range_succ'] at a
  exact ⟨_, b _ (by omega), fun n => u (n + 1), by linarith [z _ (b 0 (by omega))], fun n l => b _ (by omega)⟩

end Flight
open Grand.Limit Stage Finset Filter Topology Flight

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {q : ℕ} {δ : ℝ}

theorem eventually_ranges {K : Rounding F.first} {K' : Rounding F.second} {U : Setup F} (reg : ∀ E, (K.both K' E).IsReg F.second U.C (U.D F.r₂))
    (embeds : ∀ t ≤ 1, ∃ k, ∀ E, (K.both K' E).Embeds .one (4 * (d + 1))⁻¹ t k) (pos : 0 < q) : ∀ᶠ C in atTop, ∀ E (Δ : Deform F) l κ, Δ.toSetup = U →
    1 + Δ.C₁ * Δ.ε ≤ 3 * (d + 1) * l ∧ l ≤ C → 1 ≤ C * κ ∧ κ ≤ C → Δ.Ranges (K.both K' E) q C l κ := by
  choose! k h using embeds
  filter_upwards [eventually_ge_atTop |U.C 1|, (Set.finite_Iic q).eventually_all.2 fun a _ => eventually_ge_atTop (k (a / q) : ℝ)]
  rintro C bound all E Δ l κ rfl
  exact Deform.Ranges.mk pos (reg E) bound fun a l => ⟨_, all a l, h _ (div_le_one_of_le₀ (Nat.cast_le.2 l) (by simp)) E⟩

variable (F) in
theorem eventually_stairs (C : ℝ) (pos : 0 < δ) : ∀ᶠ γ in 𝓝[>] 0, ∀ {W : Stage F} {𝒟 : Family W} {Δ : Deform F} [Δ.Fits 𝒟] {g q M l κ μ A B T m τ} {R : ℕ} {f}
    {S : Stairs 𝒟 (g + Dir.fast.by (R * f)) f R} (r : Δ.Ready 𝒟 g q M l κ A B m (γ * m)), Δ.Ranges 𝒟 q C l κ → 0 < m → 0 < f → 2 ≤ R → μ ∈ Set.Ioc 0 (3 * (d + 1) : ℝ)⁻¹ →
    (M + R + μ⁻¹) * τ ≤ γ * m → (∀ a ≤ q, 𝒟.Lasts .two μ (g + grid q a 0 0) (𝒟.span (grid q a 0 0) B) ⊤ (μ * (γ * m))) → 𝒟.Still g q A B T (4 * R * f) τ →
    S.Climbs q A B (δ * m) τ → (∀ n ≤ R, ∀ b ≤ 2 * q, letI t := Dir.fast.by (n * f) + grid q 0 b 0
      IsLow Δ 𝒟 ((θ r.one_le l).both (κ + γ)) (g + Dir.fast.by (R * f) + t) (𝒟.span t S.A) (𝒟.span t S.Z) τ) →
    ∀ z : W.Scalar (Dir.fast.by f), z.IsFixed → S.IsRegular z q (2 * m) (δ * (2 * m)) (3 * τ) ∧ S.IsTight Δ l z q (δ * (2 * m)) := by
  obtain ⟨u, chain, up, hu⟩ := ((eventually_chain F C (half_pos pos)).and (Ioc_mem_nhdsGT (show 0 < δ / 3 by positivity))).exists
  obtain ⟨v, vp, hv⟩ := exists_pos_mul_lt up (50 + 48 * C)
  filter_upwards [Ioc_mem_nhdsGT up, Ioc_mem_nhdsGT vp, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with γ ⟨γp, γu⟩ ⟨_, γv⟩ ⟨_, quarter⟩
    W 𝒟 Δ fits g q M l κ μ A B T m τ R f S r h mp fp big μp small lasts still c low z unit
  obtain ⟨L, rfl⟩ : ∃ L : Leg ι, L.f = f := ⟨⟨f, fp, 0⟩, rfl⟩
  have fine := fits.fine
  have Cp := h.nonneg.1
  have scale {a b : ℝ} (h : a ≤ b) := mul_le_mul_of_nonneg_right h mp.le
  have τp := (excess_nonneg₃ ..).trans (c.inside 0 (by omega) q le_rfl _ le_rfl)
  have x₁ := le_mul_of_one_le_left τp r.one_le
  have x₂ := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ R from mod_cast big) τp
  have x₃ := mul_nonneg (inv_pos.2 μp.1).le τp
  have tiny : R * τ + τ ≤ γ * m := by linarith only [small, x₁, x₃]
  have size : 4 * τ ≤ m := by linarith only [tiny, x₂, τp, scale quarter]
  have error : (50 + 48 * C) * (γ * m) ≤ u * (2 * m) := by linarith only [scale ((mul_le_mul_of_nonneg_left γv (by positivity)).trans hv.le), mul_pos up mp]
  have p := poised r h μp lasts still c τp (by linarith only [small, x₂, x₃, τp]) ((inv_mul_le_iff₀ μp.1).1 (by linarith only [small, x₁, x₂, τp])) size
  obtain ⟨Y, mono, y, left, right, top, step⟩ := exists_flight S z fine p.sum.right le_sup_left
  rw [left, right] at p
  have first := p.first 0 (by omega)
  have second := p.second 0 (by omega)
  simp only [grid_nil, add_zero, (y _).span_zero fine] at first second
  obtain ⟨rows, kernel⟩ := chain r.one_le h (by positivity) (p.sum.mono error) mono y top (fun b le => ⟨(𝒟.span_mono _).comp mono, fun n => (y n).span fine (grid_flat ..),
    (p.rows b le).2, (p.rows b le).1.mono error, τ, by push_cast; linarith only [tiny, x₂, τp, scale γu], by
      rintro (_ | n) ln
      · exact fun N _ l => by rwa [sup_of_le_right l, sub_self]
      · rw [← left, ← step n (by omega)]
        exact low_step S z (grid_flat ..) (by omega) (low n (by omega) b le) ⟨le_rfl, le_rfl, by simpa⟩⟩) (lasts_mono first (by gcongr; norm_num) error) (second.trans error)
  clear chain
  have same {n} (l : n ≤ R) o := step n l ▸ same_step S z fine l o
  have steps b (le : b ≤ q) : letI o := grid q 0 b 0; letI t := g + Dir.fast.by (R * L.f) + (Dir.fast.by (R * L.f) + o)
      ∃ x, Taut Δ 𝒟 (θ r.one_le l) t (𝒟.span o (Y (R + 1))) (𝒟.span o (Y (R + 1 + 1))) x ∧
        Shared R (δ * m - x) fun n => Taut Δ 𝒟 (θ r.one_le l) t (S.step z o n) (S.step z o (n + 1)) := by
    obtain ⟨x, a, k⟩ := (rows b (by omega)).tail fun _ t => t.nonneg
    rw [add_assoc (g + _)] at a k
    exact ⟨x, a, k.imp (by linarith only) fun n l _ t => t.congr (Steps.step_def z S fine (grid_flat ..) l.le) (Steps.step_def z S fine (grid_flat ..) l)
      (Steps.step_le z S fine l _) (same l.le _) (same l _)⟩
  have into {n i j} := into_le (n := n) (i := i) (j := j) c still fine r.left.isDef r.right.isDef big unit
  have δp := mul_pos pos mp
  refine ⟨⟨fun a la b lb => ?_, fun n l a la b lb => (into l la lb).2, fun a la b lb => ?_, fun b le => ?_, fun a le => ?_⟩, fun b le => ?_⟩
  · linarith only [(into (n := R) (j := b) (by omega) la (by omega)).1, r.size a la b (by omega), size, τp]
  · have k := (into (n := 0) (j := b) (by omega) la (by omega)).2
    simp only [Nat.cast_zero, zero_mul, Pi.single_zero, zero_add, Nat.cast_one, one_mul] at k
    rw [excess_eq_sub_of_le le_sup_right (sup_le (map_spans z (add_comm ..) _) (𝒟.span_mono _ S.le)), excess_sup_self₂]
    replace k := (excess_le_excess_map_add_excess_inf_comap z ..).trans (add_le_add le_rfl k)
    rw [add_assoc (g + _), add_comm (grid q a b 0)] at k
    linarith only [k, c.first a la b lb, tiny, x₂, scale γu, scale hu, δp]
  · obtain ⟨x, t, k⟩ := steps b le
    simp only [← Nat.lt_succ_iff (n := R)]
    refine (Shared.snoc (p := fun n => 𝒟.Lasts .one (3 * (d + 1))⁻¹ (g + Dir.fast.by (R * L.f) + (Dir.fast.by (R * L.f) + grid q 0 b 0)) (S.chain z (grid q 0 b 0) n)
      (S.chain z (grid q 0 b 0) (n + 1))) (e' := x + (50 + 48 * C) * (γ * m)) (k.imp le_rfl fun n l _ t => ?_) ?_).imp
      (e' := δ * (2 * m)) (by linarith only [error, scale hu, δp]) fun _ _ _ => id
    · simpa only [Stairs.chain, ite_eq_left l.le, ite_eq_left (Nat.succ_le_of_lt l)] using t.lasts h.first.1 le_rfl
    · simp only [Stairs.chain, le_rfl, ite_true, ite_eq_right R.not_succ_le_self]
      exact lasts_congr (lasts_trans (t.lasts h.first.1 le_rfl) (add_assoc (g + _) _ _ ▸ p.first b le) t.right t.le) t.left (.top t.left.has) le_top (same le_rfl _) (.of_le le_rfl)
  · have k := kernel a le
    have last := p.second a le
    rw [add_assoc (g + _)] at k last
    rw [sum_range_succ, sum_range_succ'] at k
    generalize grid q a 0 0 = o at k last
    rw [sum_range_succ]
    refine (add_le_add (sum_le_sum fun n m => kernel_mono (I' := 𝒟.span o (Y (n + 1))) (J' := 𝒟.span o (Y (n + 1 + 1))) ?_ ?_ _)
      ((kernel_mono (I' := 𝒟.span o (Y (R + 1))) ?_ (.of_le le_top) _).trans (kernel_trans (𝒟.span_mono o (mono (Nat.le_add_right _ 1))) ..))).trans ?_
    · rw [Stairs.chain, ite_eq_left (mem_range_le m)]; exact (same (mem_range_le m) o).symm
    · rw [Stairs.chain, ite_eq_left (Nat.succ_le_of_lt (mem_range.1 m))]; exact (same (mem_range.1 m) o).2
    · rw [Stairs.chain, ite_eq_left le_rfl]; exact (same le_rfl o).symm
    linarith only [k, last, error, scale hu, δp, 𝒟.kernel_nonneg (g + Dir.fast.by (R * L.f) + (Dir.fast.by (R * L.f) + o)) (Dir.two.by 1) (𝒟.span o (Y 0)) (𝒟.span o (Y (0 + 1)))]
  · obtain ⟨x, t, k⟩ := steps b le
    exact k.imp (by linarith only [t.nonneg, δp]) fun _ _ _ t => t.isTight

end FormsAsCovers.Summit.Products.Lat

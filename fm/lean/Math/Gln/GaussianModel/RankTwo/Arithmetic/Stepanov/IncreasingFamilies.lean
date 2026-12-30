import Gln.GaussianModel.Foundations.Ultralimits.Diagonal
import Gln.GaussianModel.RankTwo.Arithmetic.Stepanov.ZerosAndPoles
import Gln.GaussianModel.RankTwo.Arithmetic.Stepanov.SpanningPolynomials
import Gln.GaussianModel.RankTwo.Arithmetic.Stepanov.FlagValues

noncomputable section
namespace RankTwoForms.Arithmetic.Stepanov
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Graphs Maass Square Lin.Sub Filter Topology MeasureTheory Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings] {P : SubField L} {α β : Type} {ε D : ℝ} {σ : Posn}

variable {Q} in
structure LayerParameters₂.Works (s : LayerParameters₂ Q) (ε c θ H : ℝ) (σ : Posn) : Prop where
  probe : s.ℓ = H⁻¹
  small : slack s.ℓ ≤ ε
  wide : H * s.μ ≤ s.F.width
  low {S U} (f : s.Frame S) : Bdl U → On S U → ht U ≤ H → ht (f.stack U) + s.F.width + s.ℓ⁻¹ + s.ℓ⁻¹ ≤ H ^ 3 ∧ ht (f.value U σ) ≤ θ * exp σ.1
  count {θ' U Y Z} : θ ≤ θ' → Bdl U → Bdl Z → On s.F.sitesᶜ Y → On s.F.sitesᶜ Z → ht U ≤ 2 * H → ht Z ≤ c * θ * exp σ.1 →
    s.mean σ U Z ≤ ∫ x, excessAtDepth Y Z x.2 (θ' * Q.unit x) ∂weights Q σ.1 + s.F.jets (s.probe σ) U Y + ε

theorem exists_works (e : 0 < ε) : ∃ c > 0, ∀ᶠ θ in atTop, ∀ H ≥ θ, ∀ σ : Posn, H ^ 7 ≤ exp σ.1 → ∀ S : Set Site, S.Countable →
    ∃ s : LayerParameters₂ Q, Disjoint S s.F.sites ∧ s.Works ε c θ H σ := by
  obtain ⟨δ₁, p₁, count⟩ := LayerParameters₂.stepanov Q e
  obtain ⟨σ₀, count⟩ := Posn.eventually_atTop.1 count
  obtain ⟨δ₂, p₂, probe⟩ := LayerParameters₂.exists_height_testElement_le Q one_pos
  obtain ⟨C, c, band⟩ := LayerParameters₂.exists_height_band_le_mul_width Q
  obtain ⟨δ, p, l₀, l₁, l₂⟩ := ((eventually_le_nhds one_half_pos).and ((eventually_le_nhds p₁).and (eventually_le_nhds p₂))).exists_gt
  obtain ⟨n, many⟩ := exists_nat_ge (1 / δ)
  have n₀ : (0 : ℝ) < n := (one_div_pos.2 p).trans_le many
  refine ⟨δ / (9 * n), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (9 * n : ℝ), eventually_ge_atTop (9 * n / δ), eventually_ge_atTop (8 / δ), eventually_ge_atTop (2 + 8 * C),
    eventually_ge_atTop (exp σ₀), eventually_forall_ge_atTop.2 (tendsto_inv_atTop_zero.eventually (eventually_slack p e))] with θ h₁ h₂ h₃ h₄ h₅ tiny H big σ leg S k
  rw [div_le_iff₀' p] at many h₂ h₃
  have ten : 10 ≤ H := by linarith
  have h₆ : 8 ≤ δ * H := by nlinarith
  have sq : 10 * H ≤ H ^ 2 := by nlinarith
  obtain ⟨F, w, d⟩ := Q.exists_factor_eq k (n := ⌈H ^ 2⌉₊) (by positivity)
  have w₁ : H ^ 2 ≤ F.width := w ▸ Nat.le_ceil _
  have w₂ : F.width ≤ 2 * H ^ 2 := by linarith [Nat.ceil_lt_add_one (sq_nonneg H)]
  obtain ⟨s, rfl, rfl, ℓ, τ⟩ : ∃ s : LayerParameters₂ Q, s.F = F ∧ s.n = n ∧ s.ℓ = H⁻¹ ∧ s.τ = θ / (9 * n) :=
    ⟨⟨F, n, H⁻¹, θ / (9 * n), mod_cast n₀, by positivity, (tiny H big).1.trans l₀, by rwa [one_le_div (by positivity)], by field_simp; linarith⟩, rfl, rfl, rfl, rfl⟩
  have depth : s.n * s.τ = θ / 9 := by rw [τ]; field_simp
  have fine : s.Fine δ := ⟨ℓ ▸ (tiny H big).1, by rw [τ]; field_simp; linarith, many⟩
  have μ := depth ▸ s.μ_le; have m := s.share_pos
  have share : H ^ 3 / 2 ≤ s.share * exp σ.1 := by
    have := s.F.width_pos
    grw [LayerParameters₂.share, ℓ, ← leg, w₂]; field_simp; rfl
  refine ⟨s, d, ℓ, ℓ ▸ (tiny H big).2, by nlinarith, fun {S U} f u o h => ?_, fun {θ' U Y Z} deep u b y z h k => ?_⟩
  · have low : ht (f.stack U) ≤ H ^ 3 / 2 := by grw [f.ht_stack_le u o (band s), w₂]; nlinarith [mul_le_mul_of_nonneg_right (h₄.trans big) (sq_nonneg H)]
    refine ⟨by rw [ℓ, inv_inv]; nlinarith, ?_⟩
    grw [f.ht_value_le u o, low, share, probe s (fine.mono l₂), μ]; field_simp; linarith
  · refine count σ (exp_le_exp.1 (by linarith [le_self_pow₀ (show 1 ≤ H by linarith) (show 7 ≠ 0 by simp)])) s (fine.mono l₁) θ' ?_ U Y Z u b y z ?_ ?_
    · have : exp 2 ≤ 9 := by rw [← one_add_one_eq_two, exp_add]; nlinarith only [exp_one_lt_three, exp_pos 1]
      rw [depth]; nlinarith
    · grw [mul_assoc, ← share, ← l₁]; nlinarith [mul_le_mul_of_nonneg_right h₆ (sq_nonneg H)]
    · have := s.τ_pos
      grw [k, ← l₁, τ]; exact le_of_eq (by ring)

structure Data (α : Type) where
  s : LayerParameters₂ Q
  S : Set Site
  f : s.Frame S
  U : α → L.Sub Unit
  bdl (a) : Bdl (U a)
  «on» (a) : On S (U a)

variable {Q}

def Data.V (d : Data Q α) (a : α) : Posn → L.Sub Unit := d.f.value (d.U a)

structure Data.Good (d : Data Q α) (P : SubField L) (ε : ℝ) (σ : Posn) (D : ℝ) (S T : Set Site) (Y : α → L.Sub Unit) (Z : β → L.Sub Unit) (a : α) : Prop where
  mem : P (d.U a)
  «on» : On (T ∪ Sᶜ) (d.V a σ)
  size : ht (d.f.stack (d.U a)) + d.s.F.width + d.s.ℓ⁻¹ + d.s.ℓ⁻¹ ≤ exp (ε * σ.1)
  low : ht (d.V a σ) ≤ ε * (D * exp σ.1)
  large {g} : (∀ᶠ t in Posn.atTop, rk (d.V a t) ≤ g) → rk (Y a) ≤ g + ε
  small (g : Equiv.Perm Site) (a') : (∀ x ∉ S, g x = x) → rk (perm g (d.V a σ) ⊔ d.V a' σ) ≤ rk (perm g (Y a) ⊔ Y a') + ε
  count (b) {h} : ε ≤ h → exc (d.V a σ) (Z b) ≤ ∫ x, excessAtDepth (Y a) (Z b) x.2 (h * D * Q.unit x) ∂weights Q σ.1 + ε

theorem Data.Good.mono {d : Data Q α} {S T Y a δ} {Z : β → L.Sub Unit} (g : d.Good P ε σ D S T Y Z a) (l : ε ≤ δ) (s : 0 ≤ σ.1) (p : 0 ≤ D) :
    d.Good P δ σ D S T Y Z a :=
  ⟨g.mem, g.on, by grw [g.size, l], by grw [g.low, l], fun h => by grw [g.large h, l], fun _ _ h => by grw [g.small _ _ h, l],
    fun b _ h => by grw [g.count b (l.trans h), l]⟩

variable [HasCopies L] [Q.Functions] [Q.Interpolation] [Q.Rationals] (Λ : Legs) (k : Θ.field ≤ P)
include k

theorem exists_good [Finite α] [Finite β] {Y : α → ℕ → L.Sub Unit} {Z : β → ℕ → L.Sub Unit} {T : α → Set Site} {S : Set Site} (t : Tendsto (fun n => (Λ.σ n).1) Λ.𝒰 atTop)
    (cS : S.Countable) (sub : ∀ a, T a ⊆ S) (o : ∀ a n, On (T a) (Y a n)) (far : ∀ b, Λ.IsFar (Z b))
    (rat : ∀ a, ∃ A, Q.Rational P Λ.𝒰 (fun n => (Λ.σ n).1) A ∧ (ulim Λ.𝒰 fun n => A n (posn (Λ.σ n))) = ulim Λ.𝒰 (Y a)) (e : 0 < ε) :
    ∀ᶠ n in Λ.𝒰, ∃ d : Data Q α, ∀ a, d.Good P ε (posn (Λ.σ n)) (Λ.D n) S (T a) (Y · n) (Z · n) a := by
  obtain ⟨η, p, η₁, η₂⟩ := ((eventually_le_nhds (show (0 : ℝ) < 1 / 7 by simp)).and (eventually_le_nhds (show 0 < ε / 7 by positivity))).exists_gt
  obtain ⟨c, c₀, works⟩ := exists_works Q p
  choose A rat eq using rat
  filter_upwards [Λ.tendsto.eventually ((tendsto_id.const_mul_atTop p).eventually works), Λ.tendsto.eventually_ge_atTop η, Λ.moderate _ (half_pos p),
    t.eventually_ge_atTop 0, t.eventually ((tendsto_weights Q).eventually_le_const (lt_add_of_pos_right 1 p)), eventually_all.2 fun b => (far b).low _ (mul_pos c₀ p),
    eventually_all.2 fun a => exists_spans (σ := fun n => posn (Λ.σ n)) k (rat a) ((ultralimit_eq_iff ..).1 (eq a)) (cS.mono (sub a)) (o a) p] with n works deep moderate pos total low spans
  rw [show (Λ.σ n).1 = (posn (Λ.σ n)).1 from rfl] at moderate pos total low
  generalize posn (Λ.σ n) = σ at moderate pos total low spans
  replace deep := And.intro deep (p.trans_le deep); obtain ⟨deep, D₀⟩ := deep
  choose S₀ k₀ spans using spans
  obtain ⟨S₁, k₁, oZ⟩ := Site.exists_large (eventually_all.2 fun b => eventually_on (Z b n))
  obtain ⟨s, d, w⟩ := works (exp (η * σ.1)) ((mul_le_mul (deep.trans moderate) moderate D₀.le (exp_pos _).le).trans (by rw [← exp_add, ← add_mul, add_halves]))
    σ (by rw [← exp_nat_mul]; gcongr; push_cast; nlinarith) _ (((Set.countable_iUnion k₀).union cS).union k₁)
  choose U oU spans using fun a => spans a s.F S cS (d.mono_left (by grw [← Set.subset_union_left, ← Set.subset_iUnion _ a]))
    ((le_mul_of_one_le_right (exp_pos _).le (s.thick.trans s.τ_le_μ)).trans w.wide)
  obtain ⟨S₂, k₂, o₂⟩ := Site.exists_large (eventually_all.2 fun a => eventually_on (U a))
  obtain ⟨f⟩ := s.nonempty_frame (cS.union (k₁.union (k₂.union s.F.countable))) (by sites)
  obtain ⟨⟨-, dS⟩, d₁⟩ := (Set.disjoint_union_left.1 d).imp_left Set.disjoint_union_left.1
  clear d
  have on a : On (S ∪ (S₁ ∪ (S₂ ∪ s.F.sites))) (U a) := by sites [o₂ a]
  have y a : On S (Y a n) := by sites [o a n, sub a]
  have follows a : s.F.jets (s.probe σ) (U a) (Y a n) ≤ η := by rw [LayerParameters₂.probe, w.probe]; exact (spans a).follows
  refine ⟨⟨s, _, f, U, fun a => (spans a).bdl, on⟩, fun a => .mono (ε := 7 * η) ?_ (by linarith) pos D₀.le⟩
  have u := spans a; have heights := w.low f u.bdl (on a) u.low
  refine ⟨u.mem, f.on_value (by sites) (by sites) (oU a), heights.1.trans ?_, heights.2.trans ?_, fun {g} h => ?_, fun g a' h => ?_, fun b h l => ?_⟩
  · rw [← exp_nat_mul, mul_assoc]; gcongr; norm_num
  · simp only [id]; linarith [show 0 ≤ η * Λ.D n * exp σ.1 by positivity]
  · simp only [Data.V, f.rk_value (on a)] at h
    linarith [s.jets_le_of_mean h, w.small, u.fills (s.profile_layerStrip 0 s.n) (by simpa using s.τ_pos.trans_le s.τ_le_μ) (by simpa using w.wide)]
  · have fixes x (m : x ∈ s.F.sites) := h x (Set.disjoint_right.1 dS m)
    have b := Invariant.bdl_perm g u.bdl; have q := s.profile_testElement σ
    have := w.count (Y := perm g (Y a n) ⊔ Y a' n) le_rfl (Bdl.sup b (spans a').bdl) Bdl.bot (by sites [on_perm_of_subset h le_rfl (y a), y a']) (On _).bot
      (by grw [ht_sup_le b (spans a').bdl, Invariant.ht_perm g u.bdl, u.low, (spans a').low, two_mul]) (by simp; positivity)
    grw [← f.rk_value ((On _).sup (on_perm_of_subset h Set.subset_union_left (on a)) (on a')), s.F.jets_sup_le q, s.F.jets_mono q (le_refl (U a')) le_sup_right,
      s.F.jets_mono q (le_refl (perm g (U a))) le_sup_left, s.F.jets_perm fixes, follows, follows,
      integral_mono (LayerParameters₂.integrable_excAt ..) (integrable_const _) fun _ => excessAt_le_excess .., integral_const, excess_bot₂, smul_eq_mul] at this
    refine (rk_mono (sup_le ?_ (f.value_mono le_sup_right))).trans (this.trans ?_)
    · exact (f.perm_value (T := Sᶜ) (by sites) (by sites) h).trans_le (f.value_mono le_sup_left)
    · nlinarith only [total, p, rk_le_one (perm g (Y a n) ⊔ Y a' n), rk_nonneg (perm g (Y a n) ⊔ Y a' n)]
  · have z : On s.F.sitesᶜ (Z b n) := by sites [oZ b]
    have := w.count (θ' := h * Λ.D n) (Y := Y a n) (by simp only [id]; gcongr; linarith) u.bdl ((far b).bdl n) (by sites [y a]) z
      (by linarith [u.low, exp_pos (η * σ.1)]) (by simp only [id]; linarith [low b])
    exact (f.excess_value_eq_mean (on a) (by sites [oZ b]) z).trans_le (by linarith [follows a])

variable (Q) in
theorem exists_stacks : Λ.Stacks Q P := by
  intro α β _ _ Y Z T S cS sub o rat far ε e
  have t : Tendsto (fun n => (Λ.σ n).1) Λ.𝒰 atTop := tendsto_exp_comp_atTop.1 (tendsto_atTop_mono' _ ((Λ.moderate 1 one_pos).mono fun _ h => by simpa using h) Λ.tendsto)
  have := Unbounded.of_tendsto t
  have ex {ε} := exists_good (ε := ε) Λ k t cS sub o far rat
  have : Nonempty (Data Q α) := (ex e).exists.elim fun _ h => h.nonempty
  obtain ⟨d, h⟩ := exists_diagonal_pos (l := Λ.𝒰) (p := fun ε n (d : Data Q α) => 0 ≤ (Λ.σ n).1 ∧ 0 ≤ Λ.D n ∧ ∀ a, d.Good P ε (posn (Λ.σ n)) (Λ.D n) S (T a) (Y · n) (Z · n) a)
    (fun ε e => by filter_upwards [ex e, t.eventually_ge_atTop 0, Λ.tendsto.eventually_ge_atTop 0] with n ⟨d, g⟩ x y using ⟨d, x, y, g⟩)
    fun _ l ⟨x, y, g⟩ => ⟨x, y, fun a => (g a).mono l x y⟩
  have good a {ε} (e : 0 < ε) := (h ε e).mono fun _ h => h.2.2 a
  have r a : Q.Rational P Λ.𝒰 (fun n => (Λ.σ n).1) fun n => (d n).V a := by
    have := (Rationals.out k t).values (U := fun n => (d n).f.stack ((d n).U a)) (fun n => (d n).f.c) fun ε e => (good a e).mono fun n g =>
      ⟨(d n).f.neutral_c, (d n).f.stack_mem k g.mem, (d n).f.isBundle_stack ((d n).bdl a), (d n).f.off_stack ((d n).on a),
        ⟨(d n).s.ℓ_pos, by linarith [(d n).s.ℓ_le]⟩, (d n).s.ℓ_pos, (d n).s.ell_mul_self_le_mu.trans (d n).s.μ_le_width, g.size⟩
    simp only [pow_unit] at this; exact this
  obtain ⟨V, hV⟩ : ∃ V : α → ℕ → L.Sub Unit, ∀ a n, (d n).V a (posn (Λ.σ n)) = V a n := ⟨_, fun _ _ => rfl⟩
  have large a : rk (ulim Λ.𝒰 (Y a)) ≤ rk (ulim Λ.𝒰 (V a)) := le_of_forall_pos_le_add fun ε e => by
    refine le_of_tendsto_of_tendsto (tendsto_rk_ultralimit ..) ((tendsto_rk_ultralimit ..).add_const ε) ?_
    filter_upwards [good a (half_pos e), eventually_rk k (r a) (half_pos e)] with n g x
    linarith [hV a n ▸ g.large ((Posn.eventually_ge_atTop _).mono fun t l => x t l (posn (Λ.σ n)) le_rfl)]
  have small a (g : Equiv.Perm Site) a' (x : ∀ s ∉ S, g s = s) :
      rk (perm g (ulim Λ.𝒰 (V a)) ⊔ ulim Λ.𝒰 (V a')) ≤ rk (perm g (ulim Λ.𝒰 (Y a)) ⊔ ulim Λ.𝒰 (Y a')) := le_of_forall_pos_le_add fun ε e => by
    simp only [← ultralimit_perm, ← ultralimit_sup]
    exact le_of_tendsto_of_tendsto (tendsto_rk_ultralimit ..) ((tendsto_rk_ultralimit ..).add_const ε) ((good a e).mono fun n h => by simpa only [hV] using h.small g a' x)
  have rank a : rk (ulim Λ.𝒰 (V a)) = rk (ulim Λ.𝒰 (Y a)) := le_antisymm (by simpa only [perm_one, sup_idem] using small a 1 a (by simp)) (large a)
  refine ⟨fun a => ulim Λ.𝒰 (V a), fun a => ⟨⟨_, r a, by simp only [hV]⟩, ⟨V a, ⟨fun n => hV a n ▸ (d n).f.bdl_value_of_bdl ((d n).bdl a),
    fun ε e => (good a e).mono fun n g => hV a n ▸ g.low⟩, rfl⟩, on_ultralimit ((good a e).mono fun n g => hV a n ▸ g.on), by simp [rank, e.le], fun g a' x l => ?_, fun b h p => ?_⟩⟩
  · grw [exc, small a g a' x, sup_eq_right.2 l, rank]; simp [e.le]
  have lim := ((((tendsto_weights Q).comp t).mul (tendsto_rk_ultralimit Λ.𝒰 (Y a))).sub (tendsto_rk_ultralimit Λ.𝒰 (V a))).add (tendsto_rk_ultralimit Λ.𝒰 fun n => V a n ⊓ Z b n)
  filter_upwards [good a (lt_min p (half_pos e)), lim.eventually_le_const (u := rk (ulim Λ.𝒰 (V a) ⊓ ulim Λ.𝒰 (Z b)) + ε / 2) (by simpa [rank])] with n g x
  have eq v c : Remote.meetAt v c (Y a n) (Z b n) = rk (Y a n) - excessAtDepth (Y a n) (Z b n) v c := by unfold Remote.meetAt Remote.rkAt excessAtDepth; ring
  have := g.count b (min_le_left ..)
  simp only [eq, ← mul_assoc, hV, excess_eq_rank_sub_rank_inf₂, Function.comp, show (posn (Λ.σ n)).1 = (Λ.σ n).1 from rfl] at this x ⊢
  rw [integral_sub (integrable_const _) (LayerParameters₂.integrable_excAt ..), integral_const, smul_eq_mul]
  linarith [min_le_right h (ε / 2)]

end RankTwoForms.Arithmetic.Stepanov

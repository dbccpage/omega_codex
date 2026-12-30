import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.AllCovers.DensityMean
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.BandProperties
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.CoverTower.ThetaDivisor

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open RamanujanBound Grand Grand.GradedComplexes Filter Topology MeasureTheory FormsAsCovers.Period Finset
open Grand.Limit (Divisors units)
open FormsAsCovers.Summit.Cover (IsTight mild)

variable {Y : GaussianFoundations.Flow} {𝒯 : AddSubmonoid (Y → ℝ)} {ψ χ : Y → ℝ} {ε δ η : ℝ} {P' : Type} {n : ℕ} [HasField n] [NeZero n] {c' : P' → Chain n}

theorem exists_supplied (k : IsDenseProfileMonoid 𝒯) (h : Profile χ) (pos : 0 < η) : ∃ φ ∈ 𝒯, φ ≤ χ ∧ ∫ y, χ y ≤ (∫ y, φ y) + η := by
  obtain ⟨s, s0, small⟩ := exists_pos_mul_lt pos (volume.real (tsupport χ))
  have high : tsupport (fun y => max (χ y - s) 0) ⊆ {y | s ≤ χ y} := closure_minimal (fun y m => by simp at m; exact m.le) (isClosed_le continuous_const h.2)
  obtain ⟨φ, m, lo, hi⟩ := k.between (φ := fun y => max (χ y - s) 0) ⟨fun _ => le_max_right .., (h.2.sub continuous_const).max continuous_const,
    h.3.mono fun y m => (s0.trans_le (high (subset_tsupport _ m))).ne'⟩ h fun y m => max_lt (sub_lt_self _ s0) (s0.trans_le (high m))
  have int {φ : Y → ℝ} (h : Profile φ) : Integrable φ := h.2.integrable_of_hasCompactSupport h.3
  refine ⟨φ, m, hi, sub_le_iff_le_add'.1 (le_trans ?_ small.le)⟩
  refine (integral_sub (int h) (int (k.profile m))).ge.trans ((integral_mono ((int h).sub (int (k.profile m)))
    ((integrableOn_const (C := s) (IsCompact.measure_lt_top h.3).ne).integrable_indicator (isClosed_tsupport χ).measurableSet) fun y => ?_).trans_eq
      (integral_indicator_const s (isClosed_tsupport χ).measurableSet))
  exact Set.le_indicator_apply (fun _ => sub_le_comm.1 (le_of_max_le_left (lo y))) fun o => sub_nonpos.2 ((image_eq_zero_of_notMem_tsupport o).trans_le ((k.profile m).1 y))

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} [NeZero r] {𝔸 : Axes 𝒜 r} {R : Type} [Ring R]
  [BigLength R] [Module ℝ G] [Algebra ℚ R] {O : Over 𝒜} {z z' : G} {M : GrMod O.deg (GenericFibreTheory.Rational.Spaces R)} {W : Set G} {P A' k ι' : Type} {K : FormsAsCovers.Tests.Cox 𝔸 P} [Divisors P']
  [Ring A'] {d m : ℕ} {F : FormsAsCovers.Tests.Filtration (convex P') d A'} (α : Acts F (fast c') (Finer.slow c') O K z z') {A : Language.Rich (O.axes 𝔸)} {𝓡 : Set (Axes.Form O.deg)} [Field k]
  [NumberField k] {𝓑 : Boxes k Y ι'} {l l' : ℝ} {𝓕 : Finset (Query 𝒜 W)} {σ τ : Query 𝒜 W → ℝ}

variable (χ M l l' 𝓕 σ τ) in
def Acts.IsTile (order : P' → (Y → ℝ) →ₗ[ℝ] ℝ) : Prop := ∀ δ > 0, ∃ η > 0, ∀ ε > 0, ∃ u ∈ units P', ∃ a b, IsTight c' order χ ε u a b ∧ ∀ E (θ : ℚ × ℚ),
  degrees E = (θ.1 / l, θ.2 / l') → |θ.2 / l' - ∫ y, χ y| < η → (∀ p, u p + (a * (c' p).z + b * (c' p).mirror.z) ≤ zeros E p) → HasRanks z z' M (α.form E) 𝓕 σ τ δ

variable {α} (C : Cover R α A 𝓡 𝓑 𝒯)

structure Cover.IsFull : Prop where
  scalar {u : P' → ℝ} : u ∈ units P' → ∃ x : (Subring.center A')ˣ, x.1.1 ∈ F.sec (-u) ∧ x⁻¹.1.1 ∈ F.sec u
  mild {e : eqns F (fast c') (Finer.slow c')} {θ : Y → ℝ} : θ ∈ mild Y → (∀ p, fast c' p = 0 → zeros e p ≤ C.order p θ) → e ∈ milds C.Ω
  mono {φ ψ : Y → ℝ} : Profile φ → Profile ψ → φ ≤ ψ → ∀ p, C.order p φ ≤ C.order p ψ

theorem Cover.IsFull.of_lies [IsPrincipalIdealRing (NumberField.RingOfIntegers (Grand.Fld n))]
    (scalar : ∀ {u}, u ∈ units P' → ∃ x : (Subring.center A')ˣ, x.1.1 ∈ F.sec (-u) ∧ x⁻¹.1.1 ∈ F.sec u) {order} (same : C.order = order)
    (soft : ∀ {e θ}, θ ∈ Summit.Cover.mild Y → (∀ p, fast c' p = 0 → zeros e p ≤ order p θ) → e ∈ milds C.Ω) (lies : Summit.Cover.Lies c' order) : C.IsFull := by
  subst same; exact ⟨scalar, soft, fun a b l _ => by apply lies.mono; exacts [a.mild, b.mild, l]⟩

namespace Cover.IsFull
variable [IsPrincipalIdealRing (NumberField.RingOfIntegers (Grand.Fld n))] {C} (h : C.IsFull) (l0 : 0 < l) (l1 : 0 < l') (m0 : 0 < m) (wide : Profile ψ)
include h l0 l1 m0 wide

set_option maxHeartbeats 800000 in
theorem exists_eqn (tile : α.IsTile χ M l l' 𝓕 σ τ C.order) (prof : Profile χ) (heavy : 0 < ∫ y, χ y) (le : χ ≤ (m : ℝ) • ψ) (δ0 : 0 < δ) (ε0 : 0 < ε) : ∃ φ E,
    ((m : ℝ) • φ ≤ χ ∧ ∫ y, χ y ≤ m * (∫ y, φ y) + ε) ∧ (φ ∈ 𝒯 ∧ φ ≤ ψ) ∧ C.IsUnder ψ δ E ∧ C.IsOver φ δ E ∧ HasRanks z z' M (α.form E ^ m) 𝓕 σ τ δ := by
  have m1 : (1 : ℝ) ≤ m := mod_cast m0
  have smul {χ : Y → ℝ} (h : Profile χ) {t : ℝ} (p : 0 ≤ t) : Profile (t • χ) := ⟨fun y => mul_nonneg p (h.1 y), h.2.const_smul t, h.3.mul_left (f := fun _ => t)⟩
  obtain ⟨φ, mem, low, gap, close⟩ : ∃ φ ∈ 𝒯, (m : ℝ) • φ ≤ χ ∧ m * ∫ y, φ y < ∫ y, χ y ∧ ∫ y, χ y ≤ m * (∫ y, φ y) + min ε (δ / 2) := by
    obtain ⟨t, lo, hi⟩ := exists_between (max_lt one_pos (sub_lt_self 1 (show 0 < min ε (δ / 2) / 2 / ∫ y, χ y by positivity)))
    rw [max_lt_iff, sub_lt_comm, lt_div_iff₀ heavy] at lo
    obtain ⟨φ, mem, a, b⟩ := exists_supplied C.supply (smul prof (div_nonneg lo.1.le m.cast_nonneg)) (show 0 < min ε (δ / 2) / 2 / m by positivity)
    have c := integral_mono_of_nonneg (.of_forall (C.supply.profile mem).1) ((prof.2.integrable_of_hasCompactSupport (μ := volume) prof.3).const_mul (t / m)) (.of_forall a)
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul] at b c
    rw [div_mul_eq_mul_div] at b c; rw [← sub_le_iff_le_add, ← sub_div, div_le_iff₀' (by positivity)] at b
    exact ⟨φ, mem, fun y => (mul_le_mul_of_nonneg_left (a y) m.cast_nonneg).trans (le_of_eq_of_le (by simp; field_simp) (mul_le_of_le_one_left (prof.1 y) hi.le)),
      ((le_div_iff₀' (by positivity)).1 c).trans_lt (mul_lt_of_lt_one_left heavy hi), by linarith⟩
  obtain ⟨η, η0, tile⟩ := tile δ δ0
  obtain ⟨γ, γ0, g₁, g₂, g₃, g₄, g₅⟩ : ∃ γ > 0, γ < (∫ y, χ y) - m * ∫ y, φ y ∧ γ < (∫ y, χ y) / 2 ∧ γ < δ / 4 ∧ γ < η / 2 ∧ γ < 1 / 2 := by
    simp only [← lt_min_iff]; exact exists_between (lt_min (sub_pos.2 gap) (by positivity))
  obtain ⟨u, unit, a, b, ⟨a0, -, eff, near, e, b', small, cls, θ, soft, bounds⟩, ranks⟩ := tile γ γ0
  rw [abs_le] at near
  have b0 : 0 < b := by linarith
  have f0 : (0 : ℝ) < fdeg n := mod_cast Module.finrank_pos
  obtain ⟨D, eD⟩ : ∃ D : P' → ℝ, ∀ p, u p + (a * (c' p).z + b * (c' p).mirror.z) = D p := ⟨_, fun _ => rfl⟩
  have main : InClass c' D (a * fdeg n, b) := ⟨⟨⟨by positivity, b0.le⟩, fun p => eD p ▸ eff p⟩, Set.mem_of_eq_of_mem (funext fun p => by
    change D p - (a * fdeg n * ((c' p).z / fdeg n) + b * (c' p).mirror.z) = _; rw [← eD]; field_simp; ring) unit⟩
  simp only [eD] at bounds ranks
  obtain ⟨⟨a', err⟩, y, lo, hi⟩ := And.intro (inClass_of cls) (exists_rat_btwn (mul_lt_mul_of_pos_right (lt_add_of_pos_right b γ0) l1))
  rw [← lt_div_iff₀ l1] at lo; rw [← div_lt_iff₀ l1] at hi
  obtain ⟨t, t0, et⟩ : ∃ t ≥ 0, y / l' = (1 + t) * b := ⟨y / l' / b - 1, sub_nonneg.2 ((one_le_div b0).2 lo.le), by rw [add_sub_cancel, div_mul_cancel₀ _ b0.ne']⟩
  obtain ⟨x, large⟩ := exists_rat_gt ((1 + t) * (a * fdeg n) * l)
  obtain ⟨s, s0, es⟩ := exists_nonneg_add_of_le ((le_div_iff₀ l0).2 large.le)
  have eqn {U V g g'} (u : InClass c' U g) (v : InClass c' V g') {s t : ℝ} (s0 : 0 ≤ s) (t0 : 0 ≤ t) :
      ∃ E : eqns F (fast c') (Finer.slow c'), degrees E = (m : ℝ)⁻¹ • (s • g + t • g') ∧ ∀ p, zeros E p = (m : ℝ)⁻¹ * (s * U p + t * V p) := by
    have unit : (m : ℝ)⁻¹ • (s • U + t • V) - plane (fast c') (Finer.slow c') ((m : ℝ)⁻¹ • (s • g + t • g')) ∈ units P' := Set.mem_of_eq_of_mem (by simp only [map_smul, map_add]; module)
      (Submodule.smul_mem _ (m : ℝ)⁻¹ (add_mem (Submodule.smul_mem _ s u.2) (Submodule.smul_mem _ t v.2)))
    obtain ⟨x, a, b⟩ := h.scalar unit
    exact ⟨⟨(_, _, .ofMul x), ⟨smul_nonneg (by positivity) (add_nonneg (smul_nonneg s0 u.1.1) (smul_nonneg t0 v.1.1)),
      smul_nonneg (by positivity) (add_nonneg (smul_nonneg s0 u.1.2) (smul_nonneg t0 v.1.2))⟩, unit, by rwa [neg_sub] at a, b⟩, rfl, fun _ => rfl⟩
  have leg : InClass c' (fast c') (1, 0) := ⟨⟨by simp [Prod.le_def], fun _ => div_nonneg (Chain.z_nonneg _) f0.le⟩, Set.mem_of_eq_of_mem
    (show _ - ((1 : ℝ) • fast c' + (0 : ℝ) • Finer.slow c') = _ by simp) (zero_mem (units P'))⟩
  obtain ⟨⟨E, deg, val⟩, E', deg', val'⟩ := And.intro (eqn main leg (add_nonneg zero_le_one t0) s0) (eqn main err t0 zero_le_one)
  have two : (degrees E).2 = (1 + t) * b / m := by simp [deg, div_eq_inv_mul]
  replace bounds (p) (z : fast c' p = 0) := bounds p ((div_eq_zero_iff.1 z).resolve_right f0.ne')
  have mass := (integral_mono_of_nonneg (.of_forall prof.1) ((wide.2.integrable_of_hasCompactSupport (μ := volume) wide.3).const_mul m) (.of_forall le)).trans_eq (integral_const_mul ..)
  have m2 : (0 : ℝ) < m := by positivity
  have sum := add_mem prof.mild soft
  refine ⟨φ, E, ⟨low, close.trans (by simp)⟩, ⟨mem, le_of_smul_le_smul_left (low.trans le) m2⟩, ⟨h.mild (Submodule.smul_mem _ (m : ℝ)⁻¹ (Submodule.smul_mem _ (1 + t) sum)) fun p z => ?_, E',
    h.mild (Submodule.smul_mem _ (m : ℝ)⁻¹ (add_mem (Submodule.smul_mem _ t sum) soft)) fun p z => ?_, ?_, ?_, fun p z => ?_⟩, ⟨⟨?_, ?_⟩, fun p z => ?_⟩, ?_⟩
  · simp only [val, z, mul_zero, add_zero, map_smul, map_add, smul_eq_mul]; grw [(bounds p z).2.2, (bounds p z).1]
  · simp only [val', one_mul, map_smul, map_add, smul_eq_mul]; grw [(bounds p z).2.2, (bounds p z).1]
  · rw [two, div_le_iff₀ m2]; linarith
  · rw [deg']; exact (inv_mul_le_iff₀ m2).2 (le_trans (by dsimp; linarith) (le_mul_of_one_le_left δ0.le m1))
  · have := (h.mono prof (smul wide m2.le) le p).trans_eq (map_smul ..)
    rw [val, val', z, ← sub_le_iff_le_add, ← mul_sub, inv_mul_le_iff₀ m2]; exact le_trans (by linarith [bounds p z]) this
  · rw [two, sub_nonneg, le_div_iff₀' m2]; linarith
  · rw [two, sub_lt_iff_lt_add, div_lt_iff₀ m2]; linarith [min_le_right ε (δ / 2), le_mul_of_one_le_left δ0.le m1]
  · rw [val, z, le_inv_mul_iff₀ m2]
    exact ((map_smul ..).ge.trans (h.mono (smul (C.supply.profile mem) m2.le) prof low p)).trans (by linarith [bounds p z, mul_nonneg t0 (show 0 ≤ D p from main.1.2 p)])
  rw [← AddChar.map_nsmul_eq_pow]
  refine ranks _ (x, y) (by rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, deg, smul_inv_smul₀ m2.ne']; simp [et, es]) (abs_lt.2 (by constructor <;> linarith)) fun p => ?_
  rw [map_nsmul, Pi.smul_apply, val, nsmul_eq_mul, mul_inv_cancel_left₀ m2.ne']
  linarith [mul_nonneg t0 (show 0 ≤ D p from main.1.2 p), mul_nonneg s0 (show 0 ≤ fast c' p from leg.1.2 p)]

theorem tiles {R₀ : Type} [Ring R₀] [BigLength R₀] {V₀ : GrMod 𝒜 (ModuleCat.{0} R₀)} {μ : (Y → ℝ) → ℝ} {ρ γ : ℝ} (all : ∀ ε > 0, ∃ w > 0,
    ∃ (ι : Type) (_ : Fintype ι) (χ : ι → Y → ℝ) (σ τ : ι → Query 𝒜 W → ℝ), Nonempty ι ∧ Fintype.card ι * (w * m) ≤ ρ ∧ (∀ q ∈ 𝓕, |w * ∑ j, σ j q - q.gauge V₀| ≤ γ) ∧
      (∀ g, Continuous g → (∀ y ∈ ψ.support, |g y| ≤ 1) → |w * ∑ j, (∫ y, χ j y * g y) - μ g| ≤ ε) ∧
      ∀ j, α.IsTile (χ j) M l l' 𝓕 (σ j) (τ j) C.order ∧ Profile (χ j) ∧ 0 < ∫ y, χ j y ∧ χ j ≤ (m : ℝ) • ψ) : C.TilesTo M W ρ ψ m V₀ μ 𝓕 γ := fun ε pos => by
  obtain ⟨w, w0, ι, _, χ, σ, τ, _, few, ranks, means, tile⟩ := all _ (half_pos pos)
  obtain ⟨n, card⟩ := Nat.exists_eq_add_one.2 (Fintype.card_pos (α := ι))
  obtain ⟨i, sum⟩ : ∃ i : ℕ → ι, ∀ f : ι → ℝ, ∑ j ∈ range (n + 1), f (i j) = ∑ j, f j :=
    ⟨fun j => (Fintype.equivFinOfCardEq card).symm (.ofNat _ j), fun f => by simpa [sum_range] using Equiv.sum_comp _ f⟩
  refine ⟨n, w * m, (σ <| i ·), (τ <| i ·), by positivity, by simpa [card] using few, fun q mem => ?_, fun δ δ0 => ?_⟩
  · rw [sum (σ · q), mul_div_cancel_right₀ _ (by positivity)]; linarith [ranks q mem]
  choose φ E close rest using fun j => h.exists_eqn l0 l1 m0 wide (tile j).1 (tile j).2.1 (tile j).2.2.1 (tile j).2.2.2 δ0 (show 0 < ε / 2 / w / Fintype.card ι by positivity)
  refine ⟨(φ <| i ·), (E <| i ·), fun g cont le => ?_, fun _ _ => rest _⟩
  have int {f : Y → ℝ} (h : Profile f) {g} (c : Continuous g) : Integrable fun y => f y * g y := (h.2.mul c).integrable_of_hasCompactSupport h.3.mul_right
  have each (j) : |m * (∫ y, φ j y * g y) - ∫ y, χ j y * g y| ≤ ε / 2 / w / Fintype.card ι := by
    have a := C.supply.profile (rest j).1.1; have b := (tile j).2.1
    rw [abs_sub_comm, ← integral_const_mul, ← integral_sub (int b cont) ((int a cont).const_mul _)]
    refine (norm_integral_le_of_norm_le (G := ℝ) ((int b continuous_one).sub ((int a continuous_one).const_mul m)) (.of_forall fun y => ?_)).trans ?_
    · have low : 0 ≤ χ j y - m * φ j y := sub_nonneg.2 ((close j).1 y)
      simp only [Pi.sub_apply, Pi.one_apply, mul_one, ← mul_assoc, ← sub_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg low]
      obtain e | e := low.eq_or_lt
      exacts [by simp [← e], mul_le_of_le_one_right low (le y fun z => by linarith [show χ j y ≤ 0 by simpa [z] using (tile j).2.2.2 y, mul_nonneg m.cast_nonneg (a.1 y)])]
    rw [integral_sub' (int b continuous_one) ((int a continuous_one).const_mul m), integral_const_mul]; simpa [add_comm] using (close j).2
  grw [sum fun j => ∫ y, φ j y * g y, abs_sub_le _ (w * ∑ j, ∫ y, χ j y * g y), means g cont le, mul_assoc, ← mul_sub, mul_sum, ← sum_sub_distrib, abs_mul, abs_of_pos w0,
    abs_sum_le_sum_abs, sum_le_sum fun j _ => each j, sum_const, card_univ, nsmul_eq_mul]
  exact le_of_eq (by field_simp; ring)

end Cover.IsFull

end FormsAsCovers.Summit.Fibres.Finer

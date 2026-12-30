import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.RationalJetSystems
import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.JetBundle
import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.Entropy
import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.Balls.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.Main

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Real

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E α : Profile G} {X Y : Sys Ω} {ε δ w d : ℝ} {t : Finset Φ}

omit [IsRich Ω] in
theorem _root_.SteinbergRankThree.Surface.thin_nhdsSet (S : Surface Ω G P) : ∀ᶠ α : Profile G in thin G, S.nhd ∈ 𝓝ˢ (tsupport α) :=
  (thin_support (interior_mem_nhds.2 S.nhd_mem)).mono fun _ => subset_interior_iff_mem_nhdsSet.1

omit [Complete Ω] [IsRich Ω] in
theorem _root_.SteinbergRankThree.Frames.IsCell.scale {S : Frames Ω G P} (e : S.IsCell E) (p : 0 < w) : S.IsCell (w • E) :=
  ⟨(Divisor.tsupport_smul_subset ..).trans e.small, Divisor.peak_pos.1 (by simpa [p.le] using mul_pos p (Divisor.peak_pos.2 e.ne_zero))⟩

variable (v) in
def Grows (C : ℝ) (X : Sys Ω) : Prop := ∀ {ψ : Profile G}, S.nhd ∈ 𝓝ˢ (tsupport ψ) → ψ ≠ 0 →
  ∃ c, ∀ᶠ m : ℕ in atTop, v.jetEnt ψ (X ^ m) ≤ c + C * log m

variable (v) in
theorem exists_grows (b : HasBalls G) : ∃ C ≥ 0, ∃ᶠ E in thin G, ∀ {X X' Y Y' : Sys Ω} (k : ℕ), X.Over v.const v.field →
    Y.Over v.const v.field → v.IsJetSys E X X' → v.IsJetSys E Y Y' → v.Grows C (X' ^ k * Y') := by
  obtain ⟨C, b⟩ := b
  refine ⟨3 * C, by positivity, b.mp ?_⟩
  filter_upwards [S.thin_isCell, S.thin_nhdsSet] with E e u b X X' Y Y' k x y i j ψ s n
  have x' := i.over e x
  have y' := j.over e y
  obtain ⟨c, h⟩ := v.thin_jetEnt_pow_le s n ((x'.pow k).mul y')
  have t : Tendsto (fun m : ℕ => ((m : ℝ) ^ 3)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp ((tendsto_pow_atTop three_ne_zero).comp tendsto_natCast_atTop_atTop)
  use c
  filter_upwards [t.eventually (b _ (h.and S.thin_isCell) _ u), eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((k + 1) * 2 / E.area)] with m ⟨α, ⟨h, a⟩, E', g, l, s', r, big⟩ m0 large
  have e' : S.IsCell E' := ⟨s', fun z => e.ne_zero (le_antisymm (z ▸ l) E.nonneg)⟩
  have p := e.pos
  have q : E'.area / E.area - 1 ≤ ((m : ℝ) ^ 3)⁻¹ / E.area := by rw [div_sub_one p.ne']; gcongr; linarith
  refine (h m ?_).trans ?_
  · have h₁ := i.jetVar_le x e e' a g l
    have h₂ := j.jetVar_le y e e' a g l
    have h₃ := v.jetVar_mul_le a (x'.pow k) y'
    have h₄ := (v.jetVar_pow_le a x' k).trans (mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left q two_pos.le)) k.cast_nonneg)
    calc _ ≤ (m : ℝ) ^ 2 * ((k + 1) * (2 * (((m : ℝ) ^ 3)⁻¹ / E.area))) := by gcongr; linarith
      _ = (k + 1) * 2 / E.area / m := by field_simp
      _ ≤ 1 := div_le_one_of_le₀ large m.cast_nonneg
  · have := log_le_log (by positivity) big
    simp only [log_pow, log_inv] at this; push_cast at this; linarith

namespace Symmetries
variable (R : v.Symmetries Φ)

def HasScaled (t : Finset Φ) (ε w : ℝ) (α : Profile G) (X : Sys Ω) : Prop := ∀ φ ∈ t, ∀ s,
  v.Has ε (exp s * ((R.scaling φ).scale * w)) (exp s • (R.scaling φ).app α) (R.conj (R.Fr s * φ) X)

variable {R} in
theorem HasScaled.trans (h : R.HasScaled t ε w α X) (i : ∀ φ, Into v.const δ (R.conj φ X) (R.conj φ Y)) (y : Y.Over R.const R.field) :
    R.HasScaled t (ε + δ) w α Y := fun φ m s => (h φ m s).trans (i _) (R.over_conj _ y)

def turn (φ : Φ) (α : Profile G) : Profile G := (R.scaling φ).scale⁻¹ • (R.scaling φ).app α

theorem tendsto_turn (φ) : Tendsto (R.turn φ) (thin G) (thin G) :=
  Tendsto.comp (Level.thin_bot (G := G) ▸ Level.tendsto_smul ⊥ (inv_pos.2 (R.scale_pos φ))) (R.scaling φ).tendsto_app_thin

theorem smul_turn (s φ) (α : Profile G) : (exp s * (R.scaling φ).scale) • R.turn φ α = exp s • (R.scaling φ).app α := by
  have p := R.scale_pos φ
  have q := exp_pos s
  ext u; simp [turn, p.le, q.le, (mul_pos q p).le]; field_simp

variable [v.Pointed]

def DegScaled (t : Finset Φ) (X : Sys Ω) (d : ℝ) : Prop :=
  ∀ φ ∈ t, ∀ s, v.DegLe (R.conj (R.Fr s * φ) X) (exp s * ((R.scaling φ).scale * d))

variable {R}

theorem DegScaled.mono (h : R.DegScaled t X d) (l : d ≤ w) : R.DegScaled t X w :=
  fun φ m s => (h φ m s).mono (by have := R.scale_pos φ; gcongr)

theorem DegScaled.mul (h : R.DegScaled t X d) (k : R.DegScaled t Y w) (x : X.Over R.const R.field) (y : Y.Over R.const R.field) :
    R.DegScaled t (X * Y) (d + w) := fun φ m s => by rw [R.conj_mul _ x y]; convert (h φ m s).mul (k φ m s) using 1; ring

theorem DegScaled.pow (h : R.DegScaled t X d) (x : X.Over R.const R.field) (n : ℕ) : R.DegScaled t (X ^ n) (n * d) :=
  fun φ m s => by rw [R.conj_pow _ x]; convert (h φ m s).pow n using 1; ring

theorem HasFractions.exists_single (h : R.HasFractions) (t φ) (e : S.IsCell ((R.scaling φ).app α)) (f : S.bound * α.peak ≤ w) (p : 0 < ε) :
    ∃ X d, Sys.Over X R.const R.field ∧ R.HasScaled {φ} ε w α X ∧ R.DegScaled t X d := by
  obtain ⟨B, b, H⟩ := h (w := (R.scaling φ).scale * w) e.ne_zero e.small
    (by rw [Scaling.peak_app, mul_left_comm]; exact mul_le_mul_of_nonneg_left f (R.scale_pos φ).le) ε p
  have r χ : exc ⊤ (R.act χ B) = exc ⊤ B := by simpa using (R.act χ).toPartialRankEmbedding.exc_apply_apply R.field.top b.mem
  have q : 0 < exc ⊤ B := r _ ▸ (Sys.over_sys.1 (H 0).over).2.2
  have o : (sys ⊤ B).Over R.const R.field := Sys.over_sys.2 ⟨R.const.top, b.mem, q⟩
  have c s χ : R.conj (R.Fr s * χ) (R.conj φ⁻¹ (sys ⊤ B)) = sys ⊤ (R.act (φ⁻¹ * χ * R.Fr s) B) := by
    rw [← R.mul_conj _ _ o, R.conj_sys _ R.const.top b.mem, R.Fr_comm, mul_assoc]; simp
  obtain ⟨K, -, k⟩ := v.exists_degLe_of_deficit
  obtain ⟨d, D⟩ := ((eventually_all_finset t).2 fun χ _ => show ∀ᶠ d in atTop, ∀ s,
      v.DegLe (R.conj (R.Fr s * χ) (R.conj φ⁻¹ (sys ⊤ B))) (exp s * ((R.scaling χ).scale * d)) by
    obtain ⟨C, l⟩ := b.deficit (φ⁻¹ * χ)
    filter_upwards [(tendsto_id.const_mul_atTop (R.scale_pos χ)).eventually_ge_atTop (K * C / exc ⊤ B)] with d le s
    rw [c]
    refine (k (R.field_le (R.act.mem _ b.mem)) (fun e => by simp [← r (φ⁻¹ * χ * R.Fr s), e] at q) fun T m o => l s T m ?_).mono ?_
    · simpa only [R.act.inv_apply_apply _ b.mem] using (R.act (φ⁻¹ * χ * R.Fr s)⁻¹).on (R.act.mem _ b.mem) o
    · rw [r]; exact le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left le (exp_pos s).le)).exists
  exact ⟨_, d, R.conj_over φ⁻¹ o, by simpa [HasScaled, c] using H, D⟩

theorem HasFractions.exists_scaled (h : R.HasFractions) (e : ∀ φ ∈ t, S.IsCell ((R.scaling φ).app α)) (f : S.bound * α.peak ≤ w) (p : 0 < ε) :
    ∃ X, ∃ d > 0, Sys.Over X R.const R.field ∧ R.HasScaled t ε w α X ∧ R.DegScaled t X d := by
  classical
  suffices ∀ t', ∃ X d, Sys.Over X R.const R.field ∧ R.HasScaled t ε w α X ∧ R.DegScaled t' X d from
    let ⟨X, d, o, a, b⟩ := this t; ⟨X, max d 1, by positivity, o, a, b.mono (le_max_left ..)⟩
  intro t'
  induction t using Finset.induction with
  | empty => exact ⟨1, 0, by simp, by simp [HasScaled], fun _ _ _ => by simpa using Var.DegLe.one⟩
  | insert φ t _ ih =>
    rw [Finset.forall_mem_insert] at e
    obtain ⟨X, d, x, a, b⟩ := h.exists_single t' φ e.1 f p
    obtain ⟨Y, d', y, a', b'⟩ := ih e.2
    refine ⟨_, _, x.mul y, ?_, b.mul b' x y⟩
    simp only [HasScaled, Finset.forall_mem_insert, R.conj_mul _ x y]
    exact ⟨fun s => (a φ (by simp) s).mul_right (R.over_conj _ y), fun χ m s => (a' χ m s).mul_left (R.over_conj _ x)⟩

variable [v.Twists]

variable (R t) in
theorem thin_degScaled : ∀ᶠ E in thin G, ∀ {X Y d}, R.IsJetSys E X Y → R.DegScaled t X d → R.DegScaled t Y (d + 1) := by
  obtain ⟨C, c, V, u, h⟩ := v.exists_jetsAdd
  filter_upwards [R.thin_all (t := t) fun _ _ => S.thin_isCell.and (thin_support u),
    tendsto_peak_thin.eventually_le_const (inv_pos.2 c)] with E e l X Y d j x φ m s
  have k := (e φ m).1.scale (exp_pos s)
  have j := j.conj (φ := R.Fr s * φ) (by rwa [R.app_Fr_mul])
  rw [R.app_Fr_mul] at j
  refine (j.degLe (h _ k.ne_zero ((Divisor.tsupport_smul_subset ..).trans (e φ m).2)) (x φ m s)).mono ?_
  have l : C * E.peak ≤ 1 := by rwa [← le_div_iff₀' c, one_div]
  rw [Divisor.peak_smul, max_eq_left (exp_pos s).le, Scaling.peak_app]
  nlinarith [mul_pos (exp_pos s) (R.scale_pos φ)]

theorem exists_powers (h : R.ThickPointsRational) (f : R.HasFractions) (k : v.Corrects) (b : HasBalls G) (t : Finset Φ) :
    ∃ C ≥ 0, ∃ ρ > 0, ∀ ε > 0, ∀ᶠ β in thin G, ∃ Q, ∃ w ≥ 1, Sys.Over Q R.const R.field ∧ v.Grows C Q ∧ R.DegScaled t Q (ρ * w) ∧
      ∀ n : ℕ, 0 < n → R.HasScaled t ε (n * w) β (Q ^ n) := by
  obtain ⟨C, C0, grows⟩ := v.exists_grows b
  obtain ⟨ε₀, p₀, c, c0, k⟩ := k.power
  have cells := R.thin_all (t := t) fun _ _ => S.thin_isCell
  have fits : ∀ᶠ α : Profile G in thin G, S.bound * α.peak ≤ 1 :=
    (tendsto_peak_thin.const_mul S.bound).eventually_le_const (by simp)
  obtain ⟨γ, k, e, l⟩ := (((eventually_all_finset t).2 fun φ _ => (R.tendsto_turn φ).eventually k).and (cells.and fits)).exists
  obtain ⟨X, d, d0, x, hasX, degX⟩ := f.exists_scaled e l (half_pos p₀)
  refine ⟨C, C0, (d + 2) / c, by positivity, fun ε p => ?_⟩
  obtain ⟨w, k, w1⟩ := (((eventually_all_finset t).2 fun φ m => k φ m _ (half_pos p)).and (eventually_ge_atTop 1)).exists
  filter_upwards [(eventually_all_finset t).2 fun φ m => (R.tendsto_turn φ).eventually (k φ m), cells, fits] with β k e l
  obtain ⟨Y, d', -, y, hasY, degY⟩ := f.exists_scaled e (l.trans w1) (half_pos (half_pos p))
  obtain ⟨E, grows, deg, ⟨X', i, iX⟩, Y', j, iY⟩ := (grows.and_eventually ((R.thin_degScaled t).and
    ((h.thin_isJetSys x (half_pos p₀)).and (h.thin_isJetSys y (half_pos (half_pos p)))))).exists
  obtain ⟨m, large⟩ := exists_nat_ge (max (max w (d' + 1)) (1 / c))
  rw [max_le_iff, max_le_iff, div_le_iff₀' c0] at large
  have q := (i.over.pow m).mul j.over
  refine ⟨_, c * m, large.2, q, grows m (R.over x) (R.over y) i.self j.self,
    (((deg i degX).pow i.over m).mul (deg j degY) (i.over.pow m) j.over).mono ?_, fun n n0 φ mem s => ?_⟩
  · rw [← mul_assoc, div_mul_cancel₀ _ c0.ne']; linarith [large.1.2]
  have a := hasX.trans iX i.over φ mem s
  have b := hasY.trans iY j.over φ mem s
  rw [add_halves, ← R.smul_turn, ← mul_assoc] at a b
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 n0
  have := (k φ mem (m * (n + 1)) (mul_pos (exp_pos s) (R.scale_pos φ)) (by simpa using a) b
    (large.1.1.trans (Nat.cast_le.2 (Nat.le_mul_of_pos_right _ n0)))).mul_right ((R.over_conj (R.Fr s * φ) j.over).pow n)
  rw [R.conj_pow _ q, R.conj_mul _ (i.over.pow m) j.over, R.conj_pow _ i.over, ← R.smul_turn]
  convert this using 1
  · ring
  · push_cast; ring
  · rw [mul_pow, ← pow_mul, pow_succ' _ n, mul_assoc]

end Symmetries
end SteinbergRankThree.Surface.Var

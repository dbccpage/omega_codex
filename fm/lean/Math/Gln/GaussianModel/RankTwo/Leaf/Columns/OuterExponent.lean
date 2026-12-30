import Gln.GaussianModel.RankTwo.Leaf.Columns.CellMeans

noncomputable section
namespace RankTwoForms.Leaf.Column.Setting
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology Finset Congruence Rows MeasureTheory
open Lattices hiding move Lat

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} {T : Setting K 𝓛} {A A' : G × Pt → K.Sub Unit}
  {M N : K.Mod Unit} {x B D δ H : ℝ} {t : ℚ} {U : Set Lattices.Lat}

theorem Outer.radius (l : T.Outer t δ) : t - T.S.critical + (1 : ℕ) ∈ Set.Icc (1 - δ) (1 - δ + δ ^ 2) := by
  have a := T.κ_pos; have b := l.κ_le
  unfold κ at a b; push_cast; constructor <;> linarith [l.eq]

theorem Outer.sq_le (l : T.Outer t δ) : δ ^ 2 ≤ δ / 2 := by nlinarith [l.pos, l.le]

theorem Outer.level (l : T.Outer t δ) : T.Level t 1 :=
  ⟨by linarith [l.eq, l.pos], by linarith [l.radius.1, l.le], .inr ⟨rfl, by have := l.radius.2; push_cast at this; linarith [l.pos, l.sq_le]⟩⟩

theorem Outer.inv (l : T.Outer t δ) : (t - T.S.critical + (1 : ℕ))⁻¹ ∈ Set.Icc 1 (1 + 2 * δ) :=
  ⟨(one_le_inv₀ l.level.pos).2 (by linarith [l.radius.2, l.pos, l.sq_le]),
    (inv_le_iff_one_le_mul₀ l.level.pos).2 (by nlinarith [l.radius.1, l.pos, l.sq_le])⟩

theorem Outer.above_lap (l : T.Outer t δ) {μ f β} (m : T.Mixed U μ) (a : Tame f) (a' : Tame β) (p : 0 ≤ H) (b : ∀ g, |f g| ≤ β g)
    (e : ∀ φ, Bdd φ → (mean T.𝒰 fun g => β g * φ g) = H * mean T.𝒰 φ) :
    |(t - T.S.critical + (1 : ℕ)) * T.above U (T.Δ t 1 f) - (T.above U f - volume.real U * mean T.𝒰 f)| ≤ H * μ := by
  have r := l.level.pos
  have i := T.tame_ind m.measurable
  have k := (mean_lap_sub (𝒰 := T.𝒰) (p := T.V.p) r i 1 (volume.real U)).trans (mul_le_mul_of_nonneg_left m.le (by positivity))
  rw [above_eq, Δ, mean_mul_lap r a i]
  have j := i.lap r T.V.p 1
  generalize t - T.S.critical + (1 : ℕ) = R at *
  calc _ = R * |mean T.𝒰 fun g => f g * (lap T.V.p 1 R (T.ind U) g - R⁻¹ * (T.ind U g - volume.real U))| := by
        rw [← abs_of_pos r, ← abs_mul, abs_of_pos r, above_eq]
        simp only [← Weight.const_mul, ← Weight.map_sub]
        congr 2 with g; field_simp
    _ ≤ R * mean T.𝒰 fun g => β g * |lap T.V.p 1 R (T.ind U) g - R⁻¹ * (T.ind U g - volume.real U)| :=
        mul_le_mul_of_nonneg_left ((Weight.abs_le _).trans (Weight.mono _ fun g => by grw [abs_mul, b])) r.le
    _ ≤ _ := by rw [e _ (by fun_prop)]; grw [k]; exact le_of_eq (by field_simp)

variable (T) in
structure Extremal (A : G × Pt → K.Sub Unit) (M N : K.Mod Unit) (U : Set Lattices.Lat) (x B D H δ : ℝ) : Prop where
  system : T.System A x (D * volume.real U + δ ^ 2)
  lattice : M ≋ ball 0
  le : N ≤ M
  ge : twist H M ≤ N
  pos : 0 < H
  eq : H * (1 - volume.real U) = D
  mixed : T.Mixed U (δ ^ 2 / H)
  bounds : 0 ≤ D ∧ D ≤ B ∧ 1 ≤ B * volume.real U ∧ 1 ≤ B * (1 - volume.real U)
  inside : T.above U (tubeLen (T.S.point T.ρ) A M N) ≤ δ ^ 2 * x
  outside : (D - δ ^ 2) * x ≤ T.above Uᶜ (tubeLen (T.S.point T.ρ) A M N)

theorem pair_bounds {u q b I J : ℝ} (p : 0 ≤ q) (u₀ : 0 ≤ u) (u₁ : u ≤ 1) (c : 1 ≤ B * u) (c' : 1 ≤ B * (1 - u))
    (h : u * J - (1 - u) * I ≤ -b + 3 * B * q) (j : -b - 2 * q ≤ J) (i : I ≤ b + 2 * q) : b - 5 * B ^ 2 * q ≤ I ∧ J ≤ 5 * B ^ 2 * q - b := by
  have : 1 ≤ B := by linarith
  have k {v y : ℝ} (c : 1 ≤ B * v) (h : v * y ≤ 5 * B * q) : y ≤ 5 * B ^ 2 * q := by
    obtain l | l := le_total y 0
    exacts [l.trans (by positivity), by nlinarith]
  exact ⟨by linarith [k (y := b - I) c' (by nlinarith)], by linarith [k (y := J + b) c (by nlinarith)]⟩

theorem Extremal.rises (e : T.Extremal A M N U x B D H δ) (l : T.Outer t δ) :
    (T.above U fun g => |tubeLen (T.S.point t) A M N g - D * δ * rankAt A g|) ≤ 50 * B ^ 2 * (δ ^ 2 * x) ∧
    D * volume.real U * δ * x - 5 * B ^ 2 * (δ ^ 2 * x) ≤ T.above U (tubeLen (T.S.point t) A M N) ∧
    T.above Uᶜ (tubeLen (T.S.point t) A M N) - D * x ≤ 5 * B ^ 2 * (δ ^ 2 * x) - D * volume.real U * δ * x := by
  obtain ⟨h, w, le, ge, H₀, eq, mixed, ⟨D₀, DB, c, c'⟩, inside, outside⟩ := e
  have m := mixed.measurable
  have v : M ≲ N := ⟨H, ge⟩
  have w' : N ≋ ball 0 := by within
  have ex t : tubeExp (T.S.point t) A N M = tubeLen (T.S.point t) A M N := funext (exp_of_le le)
  have ex' t : tubeExp (T.S.point t) A M N = fun g => -tubeLen (T.S.point t) A M N g := by ext; rw [exp_swap, ex]
  have ta := h.tame_len t M N
  have ta₀ := h.tame_len T.ρ M N
  have tr := h.tame_rise t N M
  have tk := h.tame_rank
  have ti := T.tame_ind m
  have tl : Tame (T.Δ t 1 _) := ta.lap l.level.pos _ _
  have a₀ t g := (tubeLen_mem (T.S.point t) A g v).1
  have a₁ g : tubeLen (T.S.point t) A M N g ≤ H * rankAt A g := (len_mono_at le_rfl ge g).trans_eq (h.len_twist t w H₀.le g)
  have f₁ := h.green_zero (U := U) l.level ![M, N, M] ![M, N, N] w (by simp [Fin.forall_fin_succ, w.1, w.2, w'.1, w'.2, ValuedField.Comm])
    (fun g => max (-T.Δ t 1 (tubeLen (T.S.point t) A M N) g) (avg T.V.p (T.rise t A N M) g)) (fun _ => 0) (by fun_prop) (.const 0)
    fun g => by simp [Fin.exists_fin_succ, ex]; grind
  have f₂ := h.green_two l.level m w' w' w
  have f₃ := (abs_le.1 (l.above_lap mixed ta (by fun_prop) (mul_pos h.pos H₀).le (fun g => (abs_of_nonneg (a₀ t g)).trans_le (a₁ g))
    fun φ b => by simp only [mul_assoc, Weight.const_mul, h.mean_mul φ b]; ring)).2
  have f₄ := h.green_two l.level m w w' w
  have f₅ := mean_lap_sub (𝒰 := T.𝒰) (p := T.V.p) l.level.pos ta 1 (D * x)
  have f₆ := h.avg_rise l.level.outside w' w
  have mass := T.mass_above m
  have mass' := (T.mass_above m.compl).trans (probReal_compl_eq_one_sub m)
  have μ := (le_div_iff₀' H₀).1 mixed.le
  simp only [exp_self, ex, ex', Weight.const, Weight.map_neg, l.eq, mul_zero, add_zero] at f₁ f₂ f₄ f₆
  rw [mul_assoc, mul_div_cancel₀ _ H₀.ne', ← T.above_add_compl U] at f₃
  obtain ⟨⟨R₀, R₁⟩, R₂, R₃⟩ := And.intro l.radius l.inv
  obtain ⟨u₀, u₁⟩ : 0 ≤ volume.real U ∧ volume.real U ≤ 1 := by simp
  have x₀ := h.pos; have δ₀ := l.pos; have δ₁ := l.le; have δ₂ := l.sq_le
  have z := a₀ T.ρ; specialize a₀ t
  rw [← Δ] at f₅
  generalize tubeLen (T.S.point t) A M N = a at *
  generalize tubeLen (T.S.point T.ρ) A M N = a' at *
  generalize T.Δ t 1 a = d at *
  generalize t - T.S.critical + (1 : ℕ) = R at *
  generalize volume.real U = u at *
  have B₁ : 1 ≤ B := by linarith
  have q₀ : 0 ≤ δ ^ 2 * x := by positivity
  have Du : D * u ≤ B := (mul_le_of_le_one_right D₀ u₁).trans DB
  have q₁ := mul_le_mul_of_nonneg_right δ₁ q₀
  have q₂ := mul_le_mul_of_nonneg_right B₁ q₀
  have q₃ := mul_le_mul_of_nonneg_right Du q₀
  have q₄ := mul_le_mul_of_nonneg_left q₂ (zero_le_one.trans B₁)
  have f₇ : -T.above U d ≤ x * (D * u + δ ^ 2) := by rw [← Weight.map_neg]; exact le_trans (Weight.mono _ fun _ => le_max_left ..) f₁
  have f₈ : R * -T.above U d ≤ (1 - δ + δ ^ 2) * (x * (D * u + δ ^ 2)) := (mul_le_mul_of_nonneg_left f₇ (by linarith)).trans (by gcongr)
  have i : T.above U a ≤ D * u * δ * x + 2 * (δ ^ 2 * x) := by linarith
  have key := pair_bounds (J := T.above Uᶜ a - D * x) q₀ u₀ u₁ c c' (by linarith [mul_le_mul_of_nonneg_right δ₂ q₀, mul_nonneg δ₀.le q₀]) (by linarith) i
  refine ⟨?_, key⟩
  have rk U := (T.above_abs_le U (rankAt A · - x)).trans_eq h.mean_rank
  have n₁ := (mean_abs_avg_le (T.V.p ^ 2) fun g => a g - H * x * (1 - T.ind U g)).trans ((T.above_add_compl U _).ge.trans (add_le_add
    (Weight.restrict_mono _ (g := a) fun g (k : _ ∈ U) => by simp [ind, k, abs_of_nonneg (a₀ g)])
    (Weight.restrict_mono _ (g := fun g => H * x - a g + 2 * H * |rankAt A g - x|) fun g (k : _ ∉ U) => by
      simp only [ind, Set.indicator_of_notMem k]
      exact abs_le.2 ⟨by linarith [mul_nonneg H₀.le (abs_nonneg (rankAt A g - x))],
        by linarith [a₁ g, mul_le_mul_of_nonneg_left (le_abs_self (rankAt A g - x)) H₀.le]⟩)))
  have n₂ := (mean T.𝒰).mono (f := fun g => |avg (T.V.p ^ 2) a g - D * x|)
    (g := fun g => |avg (T.V.p ^ 2) (fun g => a g - H * x * (1 - T.ind U g)) g| + |H * x| * |avg (T.V.p ^ 2) (T.ind U) g - u|) fun g => by
      grw [← abs_mul, ← abs_sub]; exact le_of_eq (by simp only [avg_sub, avg_mul, avg_const, ← eq]; ring_nf)
  have n₃ := (T.above_abs_le U _).trans (f₅.trans (mul_le_mul_of_nonneg_right (show _ ≤ 2 by linarith) (Weight.nonneg _ fun _ => abs_nonneg _)))
  have n₄ := (T.above U).mono (f := fun g => |a g - D * δ * rankAt A g|) (g := fun g => 2 * δ * (max (-d g) (avg T.V.p (T.rise t A N M) g) +
      2 * a g + |d g - R⁻¹ * (a g - D * x)|) + 2 * avg T.V.p a' g - a g - D * δ * x + |D * δ| * |rankAt A g - x|) fun g => by
    have k₁ := (eq_div_iff δ₀.ne').1 (f₆ g)
    have k₂ : 0 ≤ avg T.V.p a' g := by simpa using avg_mono z T.V.p g
    have k₃ : D * x ≤ max (-d g) (avg T.V.p (T.rise t A N M) g) + 2 * a g + |d g - R⁻¹ * (a g - D * x)| := by
      grw [← le_max_left, ← le_abs_self]
      linarith [mul_le_mul_of_nonneg_right R₂ (mul_nonneg D₀ x₀.le), mul_le_mul_of_nonneg_right (show R⁻¹ ≤ 2 by linarith) (a₀ g)]
    have k₄ : avg T.V.p (T.rise t A N M) g ≤ max (-d g) (avg T.V.p (T.rise t A N M) g) + 2 * a g + |d g - R⁻¹ * (a g - D * x)| := by
      grw [← le_max_right, ← abs_nonneg]; linarith [a₀ g]
    rw [← abs_mul, abs_le]
    exact ⟨by linarith [mul_le_mul_of_nonneg_left k₃ δ₀.le, le_abs_self (D * δ * (rankAt A g - x))],
      by linarith [mul_le_mul_of_nonneg_left k₄ δ₀.le, neg_le_abs (D * δ * (rankAt A g - x))]⟩
  simp only [Weight.map_add, Weight.map_sub, Weight.const_mul, Weight.const, mass, mass', T.above_avg m a', abs_of_pos (mul_pos H₀ x₀)] at n₁ n₂ n₄
  have n₅ : (T.above U fun g => max (-d g) (avg T.V.p (T.rise t A N M) g)) + 2 * T.above U a + (T.above U fun g => |d g - R⁻¹ * (a g - D * x)|) ≤
      x * (D * u) + 6 * (D * u * δ * x) + 15 * (δ ^ 2 * x) := by
    subst eq; linarith [mul_le_mul_of_nonneg_left (rk Uᶜ) H₀.le, mul_le_mul_of_nonneg_left μ x₀.le]
  linarith [mul_le_mul_of_nonneg_left n₅ δ₀.le, mul_le_mul_of_nonneg_left (rk U) (abs_nonneg (D * δ)), key.1]

end RankTwoForms.Leaf.Column.Setting

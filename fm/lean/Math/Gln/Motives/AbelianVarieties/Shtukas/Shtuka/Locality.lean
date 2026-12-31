import Gln.Motives.AbelianVarieties.Shtukas.Scaling.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Average.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Chart.Product
import Gln.Motives.AbelianVarieties.Shtukas.Basic.AlmostAll
import Gln.Motives.AbelianVarieties.Shtukas.Galois.AlgebraicPrimes
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Shtuka.Loc
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology Scaling Real

section One
variable {W : HeightedPlaceSystem} {Ω : Type} [Finite Ω] [Nonempty Ω] {K : Level} {w : Weight} {C C' : AlgebraicPrime → W.Flag Ω}

theorem sees_smul {α : Type*} {f : AlgebraicPrime → α} (h : K.Sees f) (σ : GalQ) : AlgebraicPrime.LocConst fun v => f (σ⁻¹ • v) :=
  ⟨K.H.toOpenSubgroup, fun g hg v => by
    simpa [mul_smul] using h _ (K.H.isNormal'.conj_mem g hg σ⁻¹) (σ⁻¹ • v)⟩

theorem sees_comp {α β : Type*} {f : AlgebraicPrime → α} (h : K.Sees f) (k : α → β) : K.Sees fun v => k (f v) :=
  fun g hg v => congrArg k (h g hg v)

def moved (h : K.Sees w.d) (σ : GalQ) : Weight where
  d v := w.d (σ⁻¹ • v)
  nonneg _ := w.nonneg _
  simple := ⟨sees_smul h σ, w.simple.supp.imp fun _ k _ hv => k _ hv⟩
  total := (integral_smul_eq_self w.d).trans w.total

omit [Finite Ω] [Nonempty Ω] in
theorem horizontal_eq_avg (h : K.Sees w.d) (s : ℝ) (σ : GalQ) :
    horizontal W w C s σ = W.avg (moved h σ) s fun v => C (σ⁻¹ • v) := rfl

omit [Finite Ω] [Nonempty Ω] in
theorem isLocallyConstant_horizontal (h : K.Sees w.d) (k : K.Sees C) (s : ℝ) : IsLocallyConstant (horizontal W w C s) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun σ => ?_
  have o : IsOpen {τ : GalQ | τ⁻¹ * σ ∈ K.H} := K.H.toOpenSubgroup.isOpen.preimage (by fun_prop)
  filter_upwards [o.mem_nhds (show σ⁻¹ * σ ∈ K.H by rw [inv_mul_cancel]; exact one_mem _)] with τ hτ
  have a (v : AlgebraicPrime) : w.d (τ⁻¹ • v) = w.d (σ⁻¹ • v) := by simpa [mul_smul] using h _ hτ (σ⁻¹ • v)
  have b (v : AlgebraicPrime) : C (τ⁻¹ • v) = C (σ⁻¹ • v) := by simpa [mul_smul] using k _ hτ (σ⁻¹ • v)
  simp only [horizontal, a, b]

omit [Finite Ω] [Nonempty Ω] in
theorem d1_le_dist {S : System} (y z : S.Flag Ω) : dist₁ y z ≤ dist y z := by
  simpa only [System.rate_eq, sqrt_one, one_mul] using d1_le y z

omit [Finite Ω] [Nonempty Ω] in
theorem sq_le_d1 {S : System} {y z : S.Flag Ω} (a : y ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0)) (b : z ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0)) : dist y z ^ 2 ≤ dist₁ y z := by
  simpa using dist_sq_cap a b

omit [Finite Ω] [Nonempty Ω] in
theorem dist_le_one {S : System} {y z : S.Flag Ω} (a : y ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0)) (b : z ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0)) : dist y z ≤ 1 := by
  nlinarith [sq_le_d1 a b, d1_le_dist y z]

theorem cap_red {y : W.Flag Ω} (h : y ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0)) (ω Δ) : ((W.red ω Δ).flag y) ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0) := by
  rw [← FiniteCoverTheory.Flags.InCap.clip_eq_self_of_mem_Icc h, System.Hom.flag_truncate]; exact clip_mem_Icc_const _ (by norm_num)

theorem cap_move {y : W.Flag Ω} (h : y ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0)) (γ : Ω ≃ Ω) : W.move γ y ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0) := by
  rw [← FiniteCoverTheory.Flags.InCap.clip_eq_self_of_mem_Icc h, W.move_truncate]; exact clip_mem_Icc_const _ (by norm_num)

variable (W) in
def localDisplacement (ω : W.Place) (Δ : ℝ) (γ : Ω ≃ Ω) (y : W.Flag Ω) : ℝ :=
  dist ((W.red ω Δ).flag (W.move γ y)) ((W.red ω Δ).flag y)

theorem localDisplacement_le (ω Δ) (γ : Ω ≃ Ω) (y z : W.Flag Ω) : localDisplacement W ω Δ γ y ≤ localDisplacement W ω Δ γ z + 2 * dist y z := by
  have a := (W.red ω Δ).dist_flag_le (W.move γ y) (W.move γ z)
  have b := (W.red ω Δ).dist_flag_le z y
  rw [W.dist_move] at a
  rw [dist_comm z] at b
  have := dist_triangle4 ((W.red ω Δ).flag (W.move γ y)) ((W.red ω Δ).flag (W.move γ z)) ((W.red ω Δ).flag z)
    ((W.red ω Δ).flag y)
  unfold localDisplacement; linarith

theorem disp_clip_le_disp (ω Δ) (γ : Ω ≃ Ω) (y : W.Flag Ω) (a b : ℝ) : localDisplacement W ω Δ γ (clip y a b) ≤ localDisplacement W ω Δ γ y := by
  simp only [localDisplacement, W.move_truncate, System.Hom.flag_truncate]
  exact dist_truncation_le ..

theorem disp_shift_smul (ω Δ) (γ : Ω ≃ Ω) (y : W.Flag Ω) {t : ℝ} (ht : 0 ≤ t) (c : ℝ) :
    localDisplacement W ω Δ γ (GaussianFoundations.Flag.shift ((t : ℝ) • y) c) = t * localDisplacement W ω Δ γ y := by
  simp [localDisplacement, W.move_shift, W.move_dil, System.Hom.flag_shift, System.Hom.flag_dil, dist_dil ht]

theorem localDisplacement_move (ω Δ) {γ τ : Ω ≃ Ω} (h : ∀ x, γ (τ x) = τ (γ x)) (y : W.Flag Ω) :
    localDisplacement W ω Δ γ (W.move τ y) = localDisplacement W ω Δ γ y := by
  have : W.move γ (W.move τ y) = W.move τ (W.move γ y) := by
    rw [W.move_move, W.move_move]; congr 1; exact Equiv.ext h
  rw [localDisplacement, this, System.Hom.flag_move (e := τ), System.Hom.flag_move (e := τ), System.dist_move, localDisplacement]

theorem le_double {f : ℝ → GalQ → ℝ} (c : ∀ σ, Continuous (f · σ)) (c' : ∀ t, Continuous (f t))
    (h0 : ∀ t σ, 0 ≤ f t σ) (h1 : ∀ t σ, f t σ ≤ 1) {G : Set GalQ} (mG : MeasurableSet G) {u l P a : ℝ} (hl : 0 ≤ l)
    (le : l ≤ P) (h : ∀ t ∈ Set.Icc u (u + l), ∀ σ ∈ G, a ≤ f t σ) :
    l * (haar.real G * a) ≤ ∫ t in u..u + P, ∫ σ, f t σ ∂haar := by
  have bd (t) : ∀ᵐ σ ∂haar, ‖f t σ‖ ≤ 1 := .of_forall fun σ => by rw [norm_of_nonneg (h0 t σ)]; exact h1 t σ
  have k : Continuous fun t => ∫ σ, f t σ ∂haar :=
    continuous_of_dominated (fun t => (c' t).aestronglyMeasurable) bd (integrable_const _) (.of_forall c)
  have int (t) : Integrable (f t) haar := .of_bound (c' t).aestronglyMeasurable 1 (bd t)
  calc _ = ∫ _ in u..u + l, haar.real G * a := by rw [intervalIntegral.integral_const]; simp
    _ ≤ ∫ t in u..u + l, ∫ σ, f t σ ∂haar := by
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (k.intervalIntegrable _ _)
        fun t ht => le_trans ?_ (setIntegral_le_integral (s := G) (int t) (.of_forall (h0 t)))
      simpa using setIntegral_mono_on (integrable_const a).integrableOn (int t).integrableOn mG (h t ht)
    _ ≤ _ := intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      (.of_forall fun t => integral_nonneg (h0 t)) (k.intervalIntegrable _ _)

variable [HeightAverageLaws]

theorem dist_horizontal_le (h : K.Sees w.d) (k : K.Sees C) (k' : K.Sees C') {s B : ℝ} (hs : 0 < s)
    (le : ∀ v, dist (C v) (C' v) ≤ B) (σ : GalQ) : dist (horizontal W w C s σ) (horizontal W w C' s σ) ≤ B :=
  W.dist_avg_le (w := moved h σ) hs (sees_smul k σ).marks (sees_smul k' σ).marks fun _ _ => le _

theorem horizontal_shift_smul (h : K.Sees w.d) (k : K.Sees C) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (c : ℝ) (σ : GalQ) :
    horizontal W w (fun v => GaussianFoundations.Flag.shift ((t : ℝ) • C v) c) s σ = GaussianFoundations.Flag.shift ((t : ℝ) • horizontal W w C (t * s) σ) c := by
  rw [horizontal_eq_avg h, horizontal_eq_avg h, W.avg_shift (c := fun _ => c) hs (sees_smul (sees_comp k (@HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul t)) σ).marks (.const c),
    W.avg_dil _ hs ht]
  simp

theorem continuous_horizontal_exp (h : K.Sees w.d) (k : K.Sees C) (cap : ∀ v, (C v ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0))) (σ : GalQ) :
    Continuous fun u => horizontal W w C (exp u) σ := by
  have z : (0 : W.Flag Ω) ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0) := 
    ⟨FiniteCoverTheory.Flags.anchor_nonpos (by norm_num), FiniteCoverTheory.Flags.anchor_nonneg le_rfl⟩
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun u u' => ?_).continuous
  refine (W.dist_avg_scale (w := moved h σ) (exp_pos u) (exp_pos u') (sees_smul k σ).marks
    fun v _ => (FiniteCoverTheory.Flags.norm_eq_dist _).trans_le (dist_le_one (cap _) z)).trans ?_
  rw [← exp_sub, log_exp, Real.dist_eq, abs_sub_comm]; simp

theorem estimate {κ p : ℕ} {M H s Δ δ l : ℝ} (laws : Laws W κ) (m : Marks W K p M H w C) (hΔ : 0 < Δ)
    (hH : H ≤ Δ / M ^ κ) (hs : Δ ≤ s / M ^ κ) (hδ : M⁻¹ ≤ δ) {G : Set GalQ} (mG : MeasurableSet G) (l0 : 0 ≤ l)
    (l1 : l ≤ 1) : Mostly W p M H fun ω => ∀ (γ : Ω ≃ Ω) (η a : ℝ), 0 ≤ a → (∀ v, localDisplacement W ω Δ γ (C v) ≤ η) →
      (∀ t ∈ Set.Icc (log s) (log s + l * log p), ∀ σ ∈ G, a ≤ localDisplacement W ω Δ γ (horizontal W w C (exp t) σ)) →
      l * (haar.real G * a ^ 2) ≤ κ * (δ + η / δ ^ 2) := by
  obtain ⟨E, mE, sm, e, h⟩ := laws.locality m hΔ hH hs hδ
  refine ⟨E, mE, sm, e, fun ω hω hp γ η a ha up lo => ?_⟩
  have P : 0 < log p := log_pos (by exact_mod_cast m.good.1.one_lt)
  have cap (t σ) : horizontal W w C (exp t) σ ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0) :=
    W.inCap_avg (w := moved m.sees_d σ) (exp_pos t) (sees_smul m.sees σ).marks fun _ _ => m.cap _
  have cr : Continuous ((W.red ω Δ).flag : W.Flag Ω → _) :=
    (LipschitzWith.mk_one fun y z => (W.red ω Δ).dist_flag_le y z).continuous
  have cm : Continuous (W.move γ) := (LipschitzWith.mk_one fun y z => by rw [W.dist_move]).continuous
  have cd : Continuous fun y : (W.R ω Δ).Flag Ω × (W.R ω Δ).Flag Ω => dist₁ y.1 y.2 := by
    refine (LipschitzWith.of_le_add_mul 2 fun y z => ?_).continuous
    have a := d1_le_dist y.1 z.1
    have b : dist₁ z.2 y.2 ≤ dist y.2 z.2 :=
      (d1_le_dist z.2 y.2).trans_eq (dist_comm z.2 y.2)
    rw [Prod.dist_eq]; push_cast
    linarith [d1_triangle y.1 z.1 y.2, d1_triangle z.1 z.2 y.2, le_max_left (dist y.1 z.1) (dist y.2 z.2),
      le_max_right (dist y.1 z.1) (dist y.2 z.2)]
  have c : Continuous fun y => distOneAt W ω Δ y (W.move γ y) := cd.comp (cr.prodMk (cr.comp cm))
  have k := (le_double (f := fun t σ => distOneAt W ω Δ (horizontal W w C (exp t) σ) (W.move γ (horizontal W w C (exp t) σ)))
    (fun σ => c.comp (continuous_horizontal_exp m.sees_d m.sees m.cap σ)) (fun t => c.comp (isLocallyConstant_horizontal m.sees_d m.sees _).continuous)
    (fun _ _ => d1_nonneg _ _)
    (fun t σ => (d1_le_dist _ _).trans (dist_le_one (cap_red (cap t σ) ω Δ) (cap_red (cap_move (cap t σ) γ) ω Δ)))
    mG (mul_nonneg l0 P.le) (mul_le_of_le_one_left P.le l1) fun t ht σ hσ =>
      (pow_le_pow_left₀ ha ((lo t ht σ hσ).trans (dist_comm _ _).le) 2).trans
        (sq_le_d1 (cap_red (cap t σ) ω Δ) (cap_red (cap_move (cap t σ) γ) ω Δ))).trans (h ω hω hp γ)
  have i : ∫ v, w.d v * distOneAt W ω Δ (C v) (W.move γ (C v)) ≤ η := by
    refine (integral_mono_of_nonneg (.of_forall fun v => mul_nonneg (w.nonneg v) (d1_nonneg _ _))
      (w.simple.integrable.mul_const η) (.of_forall fun v => mul_le_mul_of_nonneg_left
        ((d1_le_dist _ _).trans ((dist_comm _ _).trans_le (up v))) (w.nonneg v))).trans ?_
    rw [integral_mul_const, w.total, one_mul]
  refine le_of_mul_le_mul_left ((le_of_eq (by ring)).trans (k.trans ?_)) P
  rw [← mul_assoc]; gcongr

end One

variable {I : Index}

theorem exists_uniform {α : Type*} [Nonempty α] {P : ℕ → I → α → Prop} (mono : ∀ k k' i x, k ≤ k' → P k i x → P k' i x)
    (h : ∀ x : I → α, ∃ k, ∀ᶠ i in I.𝒰, P k i (x i)) : ∃ k, ∀ᶠ i in I.𝒰, ∀ x, P k i x := by
  by_contra no
  obtain ⟨x, hx⟩ := I.saturated (α := fun _ => α) (P := fun k i x => ¬ P k i x) fun n => by
    obtain ⟨x, hx⟩ := I.skolem (α := fun _ => α) (P := fun i x => ¬ P n i x)
      ((Ultrafilter.eventually_not.2 fun a => no ⟨n, a⟩).mono fun _ => not_forall.1)
    exact ⟨x, fun k le => hx.mono fun i a b => a (mono _ _ _ _ le b)⟩
  obtain ⟨k, hk⟩ := h x
  obtain ⟨i, a, b⟩ := (hk.and (hx k)).exists
  exact b a

variable {W : HeightedPlaceSystem} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]

variable (W) in
structure Data (p : I → ℕ) (s : I → ℝ) (C : ∀ i, AlgebraicPrime → W.Flag (Ω i)) (Z : ∀ i, W.Flag (Ω i)) (G : I → Set GalQ)
    (τ : ∀ i, GalQ → Ω i ≃ Ω i) where
  K : I → Level
  w : I → Weight
  M : I → ℝ
  size : I.HasSize M 0
  marks : ∀ᶠ i in I.𝒰, ∀ {Ω : Type} {D : AlgebraicPrime → W.Flag Ω} {M' H : ℝ}, M i ≤ M' → (K i).Sees D →
    (∀ v, (D v ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0))) → (∀ v, W.height (D v) ≤ .ofReal H) → Marks W (K i) (p i) M' H (w i) D
  moderate : I.Moderate fun i => p i
  pos (i) : 0 < s i
  measurable (i) : MeasurableSet (G i)
  share : ∃ g > 0, ∀ᶠ i in I.𝒰, g ≤ haar.real (G i)
  sees (i) : (K i).Sees (C i)
  tame (v : I → AlgebraicPrime) : I.Tame fun i => C i (v i)
  low (m : I → ℝ) : I.HasSize m 0 → ∀ ε > 0, ∀ᶠ i in I.𝒰, ∃ z : AlgebraicPrime → W.Flag (Ω i), (K i).Sees z ∧
    ∀ v, W.height (z v) ≤ .ofReal (s i / m i) ∧ dist (C i v) (z v) ≤ ε * √(I.U i)
  close : ∀ ε > 0, ∃ δ > 0, ∀ᶠ i in I.𝒰, ∀ u, |u - log (s i)| ≤ δ * I.U i → ∀ σ ∈ G i,
    dist (W.move (τ i σ) (horizontal W (w i) (C i) (exp u) σ)) (Z i) ≤ ε * √(I.U i)

namespace Data
variable [HeightAverageLaws] [W.HasScaling] {p : I → ℕ} {s : I → ℝ} {C : ∀ i, AlgebraicPrime → W.Flag (Ω i)} {Z : ∀ i, W.Flag (Ω i)}
  {G : I → Set GalQ} {τ : ∀ i, GalQ → Ω i ≃ Ω i} (D : Data W p s C Z G τ)
include D

omit [HeightAverageLaws] [W.HasScaling] [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] in
theorem exists_dist_clip_le {ε : ℝ} (hε : 0 < ε) : ∃ b ≥ (1 : ℝ), ∀ᶠ i in I.𝒰, ∀ v,
    dist (C i v) (clip (C i v) (-(b * √(I.U i))) (b * √(I.U i))) ≤ 2 * (ε * √(I.U i)) := by
  have : Nonempty AlgebraicPrime := ⟨.base 0⟩
  have wide {i} {z : W.Flag (Ω i)} {b b' : ℝ} (le : b ≤ b') (h : z ∈ Set.Icc (GaussianFoundations.Flag.const (-(b * √(I.U i)))) (GaussianFoundations.Flag.const (b * √(I.U i)))) :
      z ∈ Set.Icc (GaussianFoundations.Flag.const (-(b' * √(I.U i)))) (GaussianFoundations.Flag.const (b' * √(I.U i))) := FiniteCoverTheory.Flags.InCap.mono h (by gcongr) (by gcongr)
  obtain ⟨k, hk⟩ := exists_uniform (I := I) (P := fun k i v => ∃ z, (z ∈ Set.Icc (GaussianFoundations.Flag.const (-(k * √(I.U i)))) (GaussianFoundations.Flag.const (k * √(I.U i)))) ∧
      dist (C i v) z ≤ ε * √(I.U i)) (fun k k' i v le ⟨z, a, b⟩ => ⟨z, wide (by exact_mod_cast le) a, b⟩) fun v => by
    obtain ⟨b, hb, h⟩ := D.tame v ε hε
    exact ⟨⌈b⌉₊, h.mono fun i h => ⟨_, wide (Nat.le_ceil b) (clip_mem_Icc_const _ (neg_le_self (by positivity))), h⟩⟩
  refine ⟨k + 1, by simp, hk.mono fun i h v => ?_⟩
  obtain ⟨z, a, b⟩ := h v
  have c := dist_truncation_le (C i v) z (-((k + 1) * √(I.U i))) ((k + 1) * √(I.U i))
  rw [FiniteCoverTheory.Flags.InCap.clip_eq_self_of_mem_Icc (wide (by linarith) a)] at c
  exact (dist_triangle_right _ _ z).trans (by linarith)

theorem step {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ Δ : I → ℝ, I.HasSize (fun i => Δ i / s i) 0 →
    ∀ᶠ ω in I.nearly fun i => W.above (p i), ∀ᶠ i in I.𝒰, ∀ γ : Ω i ≃ Ω i,
      (∀ σ ∈ G i, ∀ x, γ (τ i σ x) = τ i σ (γ x)) → (∀ v, localDisplacement W (ω i) (Δ i) γ (C i v) ≤ η * √(I.U i)) →
      localDisplacement W (ω i) (Δ i) γ (Z i) ≤ 9 * (ε * √(I.U i)) := by
  obtain ⟨κ, laws⟩ := HeightedPlaceSystem.HasScaling.laws (W := W)
  have κ0 := laws.pos
  obtain ⟨b, b1, hb⟩ := D.exists_dist_clip_le hε
  obtain ⟨d, d0, close⟩ := D.close ε hε
  obtain ⟨a, a0, ha⟩ := D.moderate.exists_log_le
  obtain ⟨g, g0, hg⟩ := D.share
  obtain ⟨l, l0, l1, hl⟩ : ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ l * a ≤ d / 2 :=
    ⟨min 1 (d / 2 / a), by positivity, min_le_left _ _, (le_div_iff₀ a0).1 (min_le_right _ _)⟩
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ l * (g * (ε / (2 * b)) ^ 2) = 3 * κ * δ :=
    ⟨l * (g * (ε / (2 * b)) ^ 2) / (3 * κ), by positivity, by field_simp⟩
  refine ⟨δ ^ 3, by positivity, fun Δ hΔ => ?_⟩
  obtain ⟨M, hM, M1, MU⟩ : ∃ M : I → ℝ, I.HasSize M 0 ∧ (∀ i, D.M i ≤ M i) ∧ ∀ i, I.U i ≤ M i :=
    ⟨_, D.size.max I.hasSize_U, fun _ => le_max_left _ _, fun _ => le_max_right _ _⟩
  have M0 (i) : 0 < M i := (I.U_pos i).trans_le (MU i)
  refine (Index.nearly_eventually_iff_le (p := fun i ω => ∀ γ : Ω i ≃ Ω i,
    (∀ σ ∈ G i, ∀ x, γ (τ i σ x) = τ i σ (γ x)) → (∀ v, localDisplacement W ω (Δ i) γ (C i v) ≤ δ ^ 3 * √(I.U i)) →
      localDisplacement W ω (Δ i) γ (Z i) ≤ 9 * (ε * √(I.U i)))).2 fun e e0 => ?_
  filter_upwards [hb, close, ha, hg, D.marks, hΔ.pos, I.eventually_ge e⁻¹, I.eventually_ge δ⁻¹,
    D.low _ ((hM.pow₀ κ).div₀ hΔ) (min (δ ^ 3 / 2) ε) (by positivity),
    (hΔ.mul₀ (hM.pow₀ κ)).tendsto.abs.eventually_le_const (show |(0 : ℝ)| < d / 2 by simpa)]
    with i hb close ha hg marks Δ0 Ue Uδ ⟨z, sz, hz⟩ near
  have s0 := D.pos i
  have M0 := M0 i
  have r1 := I.one_le_sqrt i
  replace Δ0 : 0 < Δ i := (div_pos_iff_of_pos_right s0).1 Δ0
  set B := b * √(I.U i) with hB
  have B1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le b1 r1
  have t0 : 0 < (2 * B)⁻¹ := by positivity
  have sc := sees_comp sz (clip · (-B) B)
  have m := marks (H := Δ i / M i ^ κ) (M1 i) (sees_comp sc fun y => GaussianFoundations.Flag.shift (((2 * B)⁻¹ : ℝ) • y : GaussianFoundations.Flag _) (-(1 / 2)))
    (fun v => FiniteCoverTheory.Flags.InCap.mono (FiniteCoverTheory.Flags.InCap.shift (FiniteCoverTheory.Flags.InCap.dil (clip_mem_Icc_const (z v) (by linarith : -B ≤ B)) t0.le) _)
      (le_of_eq (by field_simp; ring)) (le_of_eq (by field_simp; ring))) fun v => by
    rw [W.height_shift, W.height_dil]
    refine (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ (by linarith)))).trans
      ((W.height_clip_le₂ _ _ _).trans ((hz v).1.trans_eq ?_))
    congr 1; field_simp
  obtain ⟨E, mE, sm, -, h⟩ := estimate (s := 2 * B * (Δ i * M i ^ κ)) laws m Δ0 le_rfl
    (by rw [le_div_iff₀ (by positivity)]; exact le_mul_of_one_le_left (by positivity) (by linarith))
    (inv_le_of_inv_le₀ δ0 (Uδ.trans (MU i))) (D.measurable i) l0.le l1
  refine le_trans (measure_mono_ae ?_) (sm.trans (ENNReal.ofReal_le_ofReal (inv_le_of_inv_le₀ e0 (Ue.trans (MU i)))))
  have ae : ∀ᵐ ω ∂W.above (p i), W.char ω = p i :=
    ae_restrict_mem (W.law.measurable.fst (measurableSet_singleton (p i)))
  filter_upwards [ae] with ω hp bad
  by_contra hω
  refine bad fun γ comm up => not_lt.1 fun big => ?_
  have z1 (v) : dist (C i v) (z v) ≤ δ ^ 3 / 2 * √(I.U i) := (hz v).2.trans (by gcongr; exact min_le_left _ _)
  have z2 (v) : dist (C i v) (z v) ≤ ε * √(I.U i) := (hz v).2.trans (by gcongr; exact min_le_right _ _)
  have k := h ω hω hp γ (δ ^ 3) (ε / (2 * b)) (by positivity) (fun v => ?_) fun t ht σ hσ => ?_
  · have : l * (g * (ε / (2 * b)) ^ 2) ≤ l * (haar.real (G i) * (ε / (2 * b)) ^ 2) := by gcongr
    rw [show δ ^ 3 / δ ^ 2 = δ by field_simp] at k
    have : 0 < κ * δ := by positivity
    linarith
  · rw [disp_shift_smul _ _ _ _ t0.le, inv_mul_le_iff₀ (by positivity)]
    have x := localDisplacement_le ω (Δ i) γ (z v) (C i v)
    rw [dist_comm] at x
    have : δ ^ 3 * √(I.U i) ≤ δ ^ 3 * B := by gcongr; exact le_mul_of_one_le_left (by positivity) b1
    linarith [disp_clip_le_disp ω (Δ i) γ (z v) (-B) B, up v, z1 v]
  · rw [horizontal_shift_smul m.sees_d sc (exp_pos t) t0, disp_shift_smul _ _ _ _ t0.le, le_inv_mul_iff₀ (by positivity),
      show (2 * B)⁻¹ * exp t = exp (t - log (2 * B)) by rw [exp_sub, exp_log (by positivity), inv_mul_eq_div],
      ← localDisplacement_move ω (Δ i) (comm σ hσ), show 2 * B * (ε / (2 * b)) = ε * √(I.U i) by rw [hB]; field_simp]
    have c := close (t - log (2 * B)) (by
      rw [abs_div, abs_of_pos (I.U_pos i), div_le_iff₀ (I.U_pos i), div_mul_eq_mul_div,
        log_div (by positivity) s0.ne', abs_le] at near
      rw [Set.mem_Icc, log_mul (x := 2 * B) (by positivity) (by positivity)] at ht
      have := mul_le_mul_of_nonneg_left ha l0.le
      have := mul_le_mul_of_nonneg_right hl (I.U_nonneg i)
      rw [abs_le]; constructor <;> nlinarith [mul_pos d0 (I.U_pos i)]) σ hσ
    have c' := dist_horizontal_le (B := 3 * (ε * √(I.U i))) m.sees_d (D.sees i) sc (exp_pos (t - log (2 * B))) (fun v => by
      linarith [dist_triangle (C i v) (clip (C i v) (-B) B) (clip (z v) (-B) B), hb v, z2 v,
        dist_truncation_le (C i v) (z v) (-B) B]) σ
    rw [← W.dist_move (e := τ i σ)] at c'
    have x := (dist_triangle_left _ _ _).trans (add_le_add c c')
    linarith [(localDisplacement_le ω (Δ i) γ _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left x zero_le_two))]

theorem locality {Δ : I → ℝ} (hΔ : I.HasSize (Δ / s) 0) : ∀ᶠ ω in I.nearly fun i => W.above (p i), ∀ γ : ∀ i, Ω i ≃ Ω i,
    (∀ i, ∀ σ ∈ G i, ∀ x, γ i (τ i σ x) = τ i σ (γ i x)) →
    (∀ v : I → AlgebraicPrime, (W.fibre I ω Δ).Same (fun i => W.move (γ i) (C i (v i))) fun i => C i (v i)) →
    (W.fibre I ω Δ).Same (fun i => W.move (γ i) (Z i)) Z := by
  have : Nonempty AlgebraicPrime := ⟨.base 0⟩
  choose η η0 h using fun k : ℕ => D.step (ε := 1 / (k + 1)) (by positivity)
  filter_upwards [eventually_countable_forall.2 fun k : ℕ => eventually_countable_forall.2 fun j : ℕ =>
    h k (fun i => 1 / (j + 1) * Δ i) ((hΔ.const_mul (c := 1 / (j + 1)) (by positivity)).congr
      (.of_forall fun i => (mul_div_assoc _ _ _).symm))] with ω h γ comm same ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε / 9 by positivity)
  have Δ0 : ∀ᶠ i in I.𝒰, 0 < Δ i := hΔ.pos.mono fun i => (div_pos_iff_of_pos_right (D.pos i)).1
  obtain ⟨j, hj⟩ := exists_uniform (I := I)
    (P := fun j i v => 0 < Δ i → localDisplacement W (ω i) (1 / (j + 1) * Δ i) (γ i) (C i v) ≤ η k * √(I.U i))
    (fun j j' i v le a b => (W.monotone_dist _ _ _ (by gcongr)).trans (a b)) fun v => by
    have t : Tendsto (fun j : ℕ => 1 / (j + 1 : ℝ)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun j => Set.mem_Ioi.2 (by positivity)⟩
    obtain ⟨j, hj⟩ := (t.eventually (same v _ (η0 k))).exists
    exact ⟨j, hj.mono fun i a _ => a⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (j + 1) by positivity)] with c hc
  filter_upwards [h k j, hj, Δ0] with i a b Δ0
  refine (W.monotone_dist _ _ _ (mul_le_mul_of_nonneg_right hc.2.le Δ0.le)).trans
    ((a (γ i) (comm i) fun v => b v Δ0).trans ?_)
  nlinarith [I.sqrt_pos i]

end Data
end ShtukaTheory.Shtuka.Loc

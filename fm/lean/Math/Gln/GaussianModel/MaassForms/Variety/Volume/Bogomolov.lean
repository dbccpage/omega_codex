import Gln.GaussianModel.MaassForms.Variety.Volume.Descent
import Gln.GaussianModel.MaassForms.Variety.Volume.BrokenLines

namespace Maass.Varieties.Volume
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  [DecidableEq ι] {X Y : ∀ n, Sys (Ω n)} {s : Finset ι} {ξ ξ' : 𝓕.Cl} {b q δ η θ ρ : ℝ} {i : ι} {l t : List ι} {α : Type} {J : Finset α} {c L : α → ℝ}

theorem eventually_mul_lt (a : ℝ) (p : 0 < b) : ∀ᶠ ζ in 𝓝[>] (0 : ℝ), a * ζ < b :=
  (((continuous_const_mul a).tendsto' 0 0 (mul_zero a)).eventually_lt_const p).filter_mono nhdsWithin_le_nhds

theorem sum_le_of_layers {G : 𝓕.Cl → ℝ} (p : ∀ j ∈ J, 0 ≤ c j ∧ 0 ≤ L j)
    (concave : ∀ ξ, Nef ξ → ∃ M, ∀ (ζ σ : ℝ) α β, 0 < ζ → 0 ≤ σ → σ ≤ 1 → Nef α → Nef β → Below s (σ • α + (1 - σ) • β) (ξ + ζ • 𝓕.rulings) →
      σ * G α + (1 - σ) * G β ≤ G ξ + M * ζ)
    (layer : ∀ u, 0 ≤ u → ∃ C, 0 ≤ C ∧ ∀ Y, 𝓕.Rational Y → ∑ j ∈ J, c j * min u (L j) ≤ G (𝓕.cls Y) + C * (u - 𝓕.hullOver s Y u))
    (x : 𝓕.Rational X) : ∑ j ∈ J, c j * 𝓕.hullOver s X (L j) ≤ G (𝓕.cls X) := by
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨μ, μ0, small⟩ := exists_pos_mul_lt e (∑ j ∈ J, c j)
  suffices h : ∀ (N : ℕ) u, 0 ≤ u → (∀ j ∈ J, L j ≤ u + N * μ) → ∃ C, 0 ≤ C ∧ ∀ Y, 𝓕.Rational Y →
      ∑ j ∈ J, c j * 𝓕.hullOver s Y (L j) ≤ G (𝓕.cls Y) + ε + C * (u - 𝓕.hullOver s Y u) by
    obtain ⟨N, n⟩ := (J.eventually_all.2 fun j _ => (tendsto_natCast_atTop_atTop.atTop_mul_const μ0).eventually_ge_atTop (L j)).exists
    obtain ⟨C, -, h⟩ := h N 0 le_rfl (by simpa)
    simpa [hullOver_zero x.over] using h X x
  intro N
  induction N with (intro u u0 le; obtain ⟨C, c0, h⟩ := layer u u0; refine ⟨C, c0, fun Y y => ?_⟩)
  | zero =>
    have : ∑ j ∈ J, c j * 𝓕.hullOver s Y (L j) ≤ ∑ j ∈ J, c j * min u (L j) := Finset.sum_le_sum fun j m =>
      mul_le_mul_of_nonneg_left ((price_hullOver_le_of_nonneg y.over (p j m).2).trans (by simpa using le j m)) (p j m).1
    linarith [h Y y]
  | succ N next =>
    obtain ⟨D, d0, next⟩ := next (u + μ) (by positivity) fun j m => (le j m).trans_eq (by push_cast; ring)
    obtain ⟨M, concave⟩ := concave _ (.cls Y)
    refine le_of_forall_pos_le_add fun ε' e' => ?_
    obtain ⟨ζ, z, tiny⟩ := exists_pos_mul_lt e' (∑ j ∈ J, c j + D + M)
    obtain ⟨K, Q, σ, k, q, s0, s1, below, full, r⟩ := exists_split s y (Λ := u + μ) (by positivity) z
    have s2 := sub_nonneg.2 s1
    have : ∑ j ∈ J, c j * 𝓕.hullOver s Y (L j) ≤ σ * ∑ j ∈ J, c j * 𝓕.hullOver s K (L j) + (1 - σ) * ∑ j ∈ J, c j * min u (L j) +
        ((1 - σ) * μ + ζ) * ∑ j ∈ J, c j := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j m => ?_
      suffices h : 𝓕.hullOver s Y (L j) ≤ σ * 𝓕.hullOver s K (L j) + (1 - σ) * (min u (L j) + μ) + ζ by linarith [mul_le_mul_of_nonneg_left h (p j m).1]
      obtain o | o := le_total u (L j)
      · rw [min_eq_left o]; linarith [(r _ (p j m).2).2]
      rw [min_eq_right o]
      linarith [price_hullOver_le_of_nonneg (s := s) y.over (p j m).2, mul_nonneg s2 μ0.le,
        mul_le_mul_of_nonneg_left (hullOver_le_add (s := s) (Λ' := u + μ) k.over (p j m).2 (by linarith)) s0]
    linarith [concave ζ σ _ _ z s0 s1 (.cls K) (.cls Q) below, mul_le_mul_of_nonneg_left (next K k) s0, mul_le_mul_of_nonneg_left (h Q q) s2,
      mul_le_mul_of_nonneg_left small.le s2, mul_le_mul_of_nonneg_left full d0, mul_le_mul_of_nonneg_left (r u u0).1 c0]

variable (𝓕) in
def Markov (l : List ι) : Prop := ∀ ⦃Y⦄ ⦃η u : ℝ⦄, 𝓕.Rational Y → 0 < η → 0 < u →
  u ≤ w l (𝓕.cls Y + η • 𝓕.rulings) + (l.length + 1) * (u - 𝓕.hullOver l.toFinset Y u)

theorem Markov.exists_step (h : Markov 𝓕 t) (n : (i :: t).Nodup) (q0 : 0 < q) (q1 : q < 1) (b0 : 0 < b) (b1 : b < 1) (e : 0 < η) :
    ∃ γ > 0, ∀ {Y u ζ}, 𝓕.Rational Y → 0 < u → ζ ≤ γ * u → u - 𝓕.hullOver (i :: t).toFinset Y u < ζ → ∃ (X : _) (δ : ℝ), 𝓕.Rational X ∧ 0 ≤ δ ∧
      b * u - 𝓕.hullOver (i :: t).toFinset X (b * u) ≤ 2 * ζ ∧ u - 𝓕.hullOver (i :: t).toFinset X u ≤ γ * u + 2 * ζ ∧
      Below (i :: t).toFinset (𝓕.cls X + δ • 𝓕.ruling i) (𝓕.cls Y + ζ • 𝓕.rulings) ∧ q ^ 2 * γ * u ≤ δ * w t (𝓕.cls Y + η • 𝓕.rulings) := by
  have q2 := sub_pos.2 q1
  have b2 := sub_pos.2 b1
  obtain ⟨σ, s0, s1⟩ := exists_pos_mul_lt q2 (t.length + 1)
  obtain ⟨γ, g0, g1⟩ := exists_pos_mul_lt (show 0 < (1 - q) * σ * (1 - b) by positivity) 2
  refine ⟨γ, g0, fun {Y u ζ} y u0 z deficit => ?_⟩
  obtain ⟨Λ, l0, m⟩ : ∃ Λ, 0 < Λ ∧ Λ * q = w t (𝓕.cls Y + η • 𝓕.rulings) := ⟨_, div_pos (w_pos n.of_cons (.cls Y) e) q0, div_mul_cancel₀ _ q0.ne'⟩
  obtain ⟨δ, d0, d⟩ : ∃ δ, 0 < δ ∧ δ * Λ = γ * u := ⟨_, by positivity, div_mul_cancel₀ _ l0.ne'⟩
  have p : 0 < σ * ((1 - b) * u) := by positivity
  have small : δ * Λ + ζ ≤ (1 - q) * (σ * ((1 - b) * u)) := by linarith [mul_lt_mul_of_pos_right g1 u0]
  have low : 𝓕.hullOver t.toFinset Y Λ < (1 - σ) * Λ :=
    lt_of_mul_lt_mul_left (a := (t.length + 1 : ℝ)) (by linarith [h y e l0, mul_lt_mul_of_pos_right s1 l0]) (by positivity)
  obtain ⟨X, a, x, u₁, u₂, le⟩ := Varieties.exists_step (i := i) (Δ := (1 - b) * u) (by simp) y deficit le_rfl l0 s0
    (by rwa [erase_head n, hullOver_zero y.over, zero_add, sub_zero]) d0 (by nlinarith) (by nlinarith)
  have r : q ≤ 1 - (δ * Λ + ζ) / (σ * ((1 - b) * u)) := le_sub_comm.1 ((div_le_iff₀ p).2 small)
  rw [show u - (1 - b) * u = b * u by ring] at u₁
  refine ⟨X, _, x, mul_nonneg (q0.le.trans r) d0.le, u₁, d ▸ u₂, ⟨a, le⟩, ?_⟩
  rw [← m, mul_assoc, ← d]
  linarith [mul_le_mul_of_nonneg_right r (show 0 ≤ δ * (Λ * q) by positivity)]

theorem mul_w_le (n : (i :: t).Nodup) (x : Nef ξ) (y : Nef ξ') (d : 0 ≤ δ) (b : Below (i :: t).toFinset (ξ' + δ • 𝓕.ruling i) ξ) :
    δ * w t ξ ≤ (t.length + 1) * root (i :: t) ξ ^ t.length * (root (i :: t) ξ - root (i :: t) ξ') := by
  have e := List.cons_ne_nil i t
  have lim : Tendsto (fun a : ℝ => δ * ((1 - a) ^ t.length * w t ξ)) (𝓝[>] 0) (𝓝 (δ * w t ξ)) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto lim ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with a ⟨a0, a1⟩
  have a2 := (sub_pos.2 a1).le
  have z := (x.smul a2).add (y.smul a0.le)
  have step := w_step n x z (mul_nonneg a0.le d) ((b.smul a0.le).congr (by module))
  have low := w_mono n.of_cons z (.of_le (le_add_of_nonneg_right (y.smul a0.le).nonneg))
  have p := add_nonneg (mul_nonneg a2 (root_nonneg (i :: t) ξ)) (mul_nonneg a0.le (root_nonneg (i :: t) ξ'))
  have c := (tangent t.length (root_nonneg (i :: t) ξ) p).trans (pow_le_pow_left₀ p (root_concave n e x y a2 a0.le) _)
  rw [w_smul n.of_cons x a2] at low
  rw [← root_pow e, ← root_pow e, List.length_cons] at step
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left low (mul_nonneg a0.le d)]) a0

theorem root_shift (n : l.Nodup) (e : l ≠ []) (x : Nef ξ) (p : 0 < η) (d : 0 ≤ δ) :
    root l (ξ + η • 𝓕.rulings + δ • 𝓕.rulings) ≤ root l (ξ + η • 𝓕.rulings) + root l (ξ + η • 𝓕.rulings) * (η⁻¹ * δ) := by
  convert root_ample_le (δ := η⁻¹ * δ) n e x p.le (by positivity) using 1
  · congr 1; match_scalars <;> field_simp
  · ring

variable (𝓕) in
def Holds (l : List ι) (η θ ρ b : ℝ) : Prop := ∀ ⦃α : Type⦄ ⦃J : Finset α⦄ ⦃c L X⦄, Under l.length J c L → ∑ j ∈ J, c j * L j ≤ ρ → 𝓕.Rational X →
  ∑ j ∈ J, c j * 𝓕.hullOver l.toFinset X (L j) ≤ θ * root l (𝓕.cls X + η • 𝓕.rulings) + b

theorem Markov.layer (h : Markov 𝓕 t) (n : (i :: t).Nodup) (e : 0 < η) (t1 : 1 < θ) : ∃ κ > 0, ∀ {b r}, Holds 𝓕 (i :: t) η θ ρ b → 0 < r → r ≤ ρ →
    ∃ ζ > 0, ∀ Y, 𝓕.Rational Y → r ^ (t.length + 1) - 𝓕.hullOver (i :: t).toFinset Y (r ^ (t.length + 1)) < ζ →
      θ * root (i :: t) (𝓕.cls Y + η • 𝓕.rulings) ≤ r → (1 + κ) * r ≤ θ * root (i :: t) (𝓕.cls Y + η • 𝓕.rulings) + b := by
  have t0 : 0 < θ := by linarith
  obtain ⟨q, gap, q0, q1⟩ : ∃ q : ℝ, 0 < θ * q ^ 2 - (q ^ t.length)⁻¹ ∧ q ∈ Set.Ioo 0 1 :=
    (((ContinuousAt.tendsto (x := (1 : ℝ)) (f := fun q : ℝ => θ * q ^ 2 - (q ^ t.length)⁻¹) (by fun_prop (disch := simp))).eventually_const_lt
      (by simpa)).filter_mono nhdsWithin_le_nhds |>.and (Ioo_mem_nhdsLT one_pos)).exists
  obtain ⟨γ, _, step⟩ := h.exists_step n q0 q1 (pow_pos q0 (t.length + 1)) (pow_lt_one₀ q0.le q1 (by simp)) e
  obtain ⟨γ, g0, rfl⟩ : ∃ g, 0 < g ∧ g * (t.length + 1) = γ := ⟨_, by positivity, div_mul_cancel₀ _ (by positivity)⟩
  obtain ⟨κ, k0, k⟩ := exists_pos_mul_lt (mul_pos g0 gap) 2
  refine ⟨κ, k0, fun {b r} holds r0 le => ?_⟩
  obtain ⟨c, d, c0, d0, under, -, top, slope, -⟩ := exists_chord t.length (mul_pos q0 r0).le (mul_lt_of_lt_one_left r0 q1)
  obtain ⟨ζ, (z : 0 < ζ), z₁, z₂, z₃⟩ := (eventually_mem_nhdsWithin.and <| (eventually_mul_lt 1 (show 0 < γ * (t.length + 1) * r ^ (t.length + 1) by positivity)).and <|
    (eventually_mul_lt η⁻¹ (sub_pos.2 t1)).and (eventually_mul_lt (2 * (c + d) + r * η⁻¹) (mul_pos k0 r0))).exists
  refine ⟨ζ, z, fun Y y deficit low => ?_⟩
  obtain ⟨X, δ, x, δ0, u₁, u₂, below, gain⟩ := step y (by positivity) (by linarith) deficit
  have ny := nef_ample (nef_ample (.cls (𝓕 := 𝓕) Y) e.le) z.le
  have shift := root_shift n (by simp) (.cls (𝓕 := 𝓕) Y) e z.le
  have loss := (gain.trans (mul_le_mul_of_nonneg_left (w_mono n.of_cons ny (.of_le (le_add_of_nonneg_right (𝓕.nef_rulings.smul z.le).nonneg))) δ0)).trans
    (mul_w_le n ny (nef_ample (.cls X) e.le) δ0 (below.congr (by module)))
  have holds := holds under (by simpa [top]) x
  have p := root_nonneg (i :: t) (𝓕.cls Y + η • 𝓕.rulings)
  have p' := root_nonneg (i :: t) (𝓕.cls Y + η • 𝓕.rulings + ζ • 𝓕.rulings)
  generalize root (i :: t) (𝓕.cls Y + η • 𝓕.rulings) = R at *
  generalize root (i :: t) (𝓕.cls Y + η • 𝓕.rulings + ζ • 𝓕.rulings) = R' at *
  generalize root (i :: t) (𝓕.cls X + η • 𝓕.rulings) = S at *
  have lt : R' ≤ r := by linarith [mul_le_mul_of_nonneg_left z₂.le p]
  have volume : q ^ 2 * γ * r ≤ R' - S := by
    have : 0 < R' - S := pos_of_mul_pos_right (loss.trans_lt' (by positivity)) (by positivity)
    have : (t.length + 1) * R' ^ t.length * (R' - S) ≤ (t.length + 1) * r ^ t.length * (R' - S) := by gcongr
    exact le_of_mul_le_mul_left (a := (t.length + 1) * r ^ t.length) (by linear_combination loss + this) (by positivity)
  have functions : d * (t.length + 1) * r ^ t.length ≤ (q ^ t.length)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]; linear_combination slope
  rw [← mul_pow] at u₁
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at holds
  linear_combination holds - top + c * u₁ + d * u₂ + γ * r * functions + θ * volume + θ * shift + η⁻¹ * ζ * low + z₃ + r * k

theorem Markov.sum_le (h : Markov 𝓕 t) (n : (i :: t).Nodup) (e : 0 < η) (u : Under (t.length + 1) J c L) (x : 𝓕.Rational X) :
    ∑ j ∈ J, c j * 𝓕.hullOver (i :: t).toFinset X (L j) ≤ root (i :: t) (𝓕.cls X + η • 𝓕.rulings) := by
  refine (le_iff_forall_one_lt_le_mul₀ (root_nonneg ..)).2 fun θ t1 => ?_
  have t0 : 0 < θ := by linarith
  have pos (ξ : 𝓕.Cl) := mul_nonneg t0.le (root_nonneg (i :: t) ξ)
  obtain ⟨ρ, r0, le⟩ := exists_ge_ge 0 (∑ j ∈ J, c j * L j)
  obtain ⟨κ, k0, layer⟩ := h.layer (ρ := ρ) n e t1
  suffices h : ∀ m : ℕ, Holds 𝓕 (i :: t) η θ ρ (ρ / (1 + κ) ^ m) by
    simpa [mul_comm θ] using ge_of_tendsto' (((tendsto_pow_atTop_atTop_of_one_lt (lt_add_of_pos_right 1 k0)).const_div_atTop ρ).const_add _) fun m => h m u le x
  intro m
  induction m with intro α J c L X under le x
  | zero =>
    have := Finset.sum_le_sum fun j m => mul_le_mul_of_nonneg_left (price_hullOver_le_of_nonneg (s := (i :: t).toFinset) x.over (under.1 j m).2) (under.1 j m).1
    exact le_add_of_nonneg_of_le (pos _) (by simpa using this.trans le)
  | succ m holds =>
    have b0 : 0 ≤ ρ / (1 + κ) ^ (m + 1) := by positivity
    refine sum_le_of_layers (G := fun ξ => θ * root (i :: t) (ξ + η • 𝓕.rulings) + ρ / (1 + κ) ^ (m + 1)) under.1
      (fun ξ y => ⟨θ * root (i :: t) (ξ + η • 𝓕.rulings) * η⁻¹, fun ζ σ α β z s0 s1 a b below => ?_⟩) (fun u u0 => ?_) x
    · have := ((root_concave n (by simp) (nef_ample a e.le) (nef_ample b e.le) s0 (sub_nonneg.2 s1)).trans
        (root_mono n (nef_ample (nef_ample y e.le) z.le) (below.congr (by module)))).trans (root_shift n (by simp) y e z.le)
      linear_combination θ * this
    obtain z | p := (under.sum_nonneg u0).eq_or_lt
    · exact ⟨0, le_rfl, fun Y _ => by simpa [← z] using add_nonneg (pos _) b0⟩
    obtain ⟨ζ, z, layer⟩ := layer holds p (le.trans' (Finset.sum_le_sum fun j m => mul_le_mul_of_nonneg_left (min_le_right ..) (under.1 j m).1))
    have ru := under.pow_le u0
    generalize ∑ j ∈ J, c j * min u (L j) = r at *
    refine ⟨r / ζ, by positivity, fun Y y => ?_⟩
    obtain o | o := le_or_gt ζ (u - 𝓕.hullOver (i :: t).toFinset Y u)
    · exact le_add_of_nonneg_of_le (add_nonneg (pos _) b0) ((div_mul_cancel₀ r z.ne').ge.trans (by gcongr))
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (sub_nonneg.2 (price_hullOver_le_of_nonneg y.over u0)))
    obtain o' | o' := le_total r (θ * root (i :: t) (𝓕.cls Y + η • 𝓕.rulings))
    · linarith
    have := layer Y y (by linarith [hullOver_le_add (s := (i :: t).toFinset) y.over (by positivity) ru]) o'
    rw [show ρ / (1 + κ) ^ m = (1 + κ) * (ρ / (1 + κ) ^ (m + 1)) by field_simp; ring] at this
    exact le_of_mul_le_mul_left (a := 1 + κ) (by linarith [mul_nonneg k0.le (pos (𝓕.cls Y + η • 𝓕.rulings))]) (by positivity)

theorem markov (n : l.Nodup) : Markov 𝓕 l := by
  induction l with intro Y η u y e u0
  | nil => simp [hullOver_empty y u0.le]; linarith [min_le_left 1 u]
  | cons i t h =>
    obtain ⟨r, r0, rfl⟩ := exists_root t.length u0
    have a := (h n.of_cons).sum_le n e (under_single _ r0) y
    rw [Finset.sum_singleton, inv_mul_le_iff₀ (by positivity)] at a
    rw [← root_pow (by simp), List.length_cons, Nat.cast_succ]
    linear_combination tangent t.length r0.le (root_nonneg (i :: t) (𝓕.cls Y + η • 𝓕.rulings)) + (t.length + 1) * a +
      price_hullOver_le_of_nonneg (s := (i :: t).toFinset) y.over u0.le

theorem sum_le_root (n : l.Nodup) (ne : l ≠ []) (e : 0 < η) (u : Under l.length J c L) (x : 𝓕.Rational X) :
    ∑ j ∈ J, c j * 𝓕.hullOver l.toFinset X (L j) ≤ root l (𝓕.cls X + η • 𝓕.rulings) := by
  obtain ⟨i, t, rfl⟩ := List.exists_cons_of_ne_nil ne
  exact (markov n.of_cons).sum_le n e u x

end
end Maass.Varieties.Volume

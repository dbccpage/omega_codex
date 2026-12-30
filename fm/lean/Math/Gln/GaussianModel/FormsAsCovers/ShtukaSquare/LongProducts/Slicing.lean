import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.ClassOrder

noncomputable section

namespace FormsAsCovers.Blur.Long.Ruled
open Filter Topology

variable {S : Type} [CommMonoid S] {D₀ : ℕ} {𝓕 : Ruled S D₀} {ξ η : 𝓕.TameFormalSums} {c g g' δ Λ θ θ' : ℝ} {s i l t m : ℕ}

def Gains (f : 𝓕.TameFormalSums → ℝ) (s i : ℕ) : ℕ → 𝓕.TameFormalSums → ℝ → Prop
  | 0, _, g => g ≤ 0
  | m + 1, ξ, g => ∃ (η : _) (δ : ℝ), Nef η ∧ 0 ≤ δ ∧ Below s (η + δ • 𝓕.ruling i) ξ ∧ Gains f s i m η (g - δ * f η)

theorem Gains.mono {f} (h : Gains f s i m ξ g) (b : Below s ξ η) : Gains f s i m η g := by
  cases m with
  | zero => exact h
  | succ m => obtain ⟨_, _, n, d, l, h⟩ := h; exact ⟨_, _, n, d, l.trans b, h⟩

theorem Gains.of_le {f} (h : Gains f s i m ξ g) (le : g' ≤ g) : Gains f s i m ξ g' := by
  induction m generalizing ξ g g' with
  | zero => exact le.trans h
  | succ m e => obtain ⟨_, _, n, d, l, h⟩ := h; exact ⟨_, _, n, d, l, e h (by linarith)⟩

def w : ℕ → 𝓕.TameFormalSums → ℝ
  | 0 => fun _ => 𝓕.vol
  | t + 1 => fun ξ => sSup {g | ∃ m, Gains (w t) (t + 1) t m ξ g}

@[simp] theorem w_nil : w 0 ξ = 𝓕.vol := rfl

theorem w_nonneg (l) (ξ : 𝓕.TameFormalSums) : 0 ≤ w l ξ := by
  cases l
  exacts [𝓕.vol_pos.le, Real.sSup_nonneg' ⟨0, ⟨0, le_refl (0 : ℝ)⟩, le_rfl⟩]

theorem w_le (h : ∀ m g, Gains (w t) (t + 1) t m ξ g → g ≤ c) : w (t + 1) ξ ≤ c :=
  csSup_le ⟨0, 0, le_refl (0 : ℝ)⟩ fun g ⟨m, k⟩ => h m g k

variable (𝓕) in
structure Bounds (f : ℕ → 𝓕.TameFormalSums → ℝ) : Prop where
  nil {ξ : 𝓕.TameFormalSums} : Nef ξ → 𝓕.vol ≤ f 0 ξ
  nonneg {t : ℕ} {ξ : 𝓕.TameFormalSums} : Nef ξ → 0 ≤ f t ξ
  step {t : ℕ} {ξ η : 𝓕.TameFormalSums} {δ : ℝ} : t < D₀ → Nef ξ → Nef η → 0 ≤ δ → Below (t + 1) (η + δ • 𝓕.ruling t) ξ → f (t + 1) η + δ * f t η ≤ f (t + 1) ξ

theorem w_le_of_bounds {f} (b : 𝓕.Bounds f) (u : t ≤ D₀) (h : Nef ξ) : w t ξ ≤ f t ξ := by
  induction t generalizing ξ with
  | zero => exact b.nil h
  | succ t e =>
    refine w_le fun m => ?_
    induction m generalizing ξ with
    | zero => exact fun g k => le_trans k (b.nonneg h)
    | succ m k => rintro g ⟨η, δ, n, d, le, r⟩; nlinarith [b.step u h n d le, k n _ r, e (by omega) n]

theorem Gains.full (h : Gains (w t) (t + 1) t m ξ g) (n : t < D₀) (x : Nef ξ) (e : ∀ η : 𝓕.TameFormalSums, Nef η → w t η ≤ 𝓕.long t (line η) (w t η)) (p : 0 ≤ g) :
    g ≤ 𝓕.long (t + 1) (line ξ) g := by
  induction m generalizing ξ g with
  | zero => exact le_trans h (HullFunction.nonneg _ _ p)
  | succ m k =>
    obtain ⟨η, δ, y, d, b, h⟩ := h
    obtain ⟨c, q, o, k⟩ : ∃ c, 0 ≤ c ∧ g - δ * w t η ≤ c ∧ c ≤ 𝓕.long (t + 1) (line η) c := by
      obtain o | o := le_total 0 (g - δ * w t η)
      exacts [⟨_, o, le_rfl, k h y o⟩, ⟨0, le_rfl, o, by simp⟩]
    have r := (𝓕.nef_ruling t).smul d
    have := (HullFunction.HullLe₂.trans (h := 𝓕.long (t + 1)) (le_line_add y r).level (b.le (y.add r) x)).le (Λ := c + δ * w t η) (by linarith)
    rw [line_cls (.F t)] at this
    linarith [(newton n (line η) q (w_nonneg t η) d).trans this, mul_le_mul_of_nonneg_left (e η y) d, (𝓕.long (t + 1)).le_add (line ξ) p (sub_le_iff_le_add.1 o)]

theorem full_w (n : l ≤ D₀) (x : Nef ξ) : w l ξ ≤ 𝓕.long l (line ξ) (w l ξ) := by
  induction l generalizing ξ with
  | zero => exact le_long_zero _ 𝓕.vol_pos.le le_rfl
  | succ t e =>
    refine le_of_forall_lt_imp_le_of_dense fun g lt => ?_
    obtain p | p := le_total g 0
    · exact p.trans (HullFunction.nonneg _ _ (w_nonneg ..))
    obtain ⟨_, ⟨m, h⟩, o⟩ := exists_lt_of_lt_csSup (by exact ⟨0, 0, le_refl (0 : ℝ)⟩) lt
    exact ((h.of_le o.le).full n x (fun _ => e (by omega)) p).trans (HullFunction.mono _ _ p lt.le)

theorem Gains.smul {f : 𝓕.TameFormalSums → ℝ} (h : Gains f s i m ξ g) (p : 0 < c) (e : ∀ η, f (c • η) = c ^ t * f η) : Gains f s i m (c • ξ) (c ^ (t + 1) * g) := by
  induction m generalizing ξ g with
  | zero => exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h
  | succ m k =>
    obtain ⟨η, δ, y, d, b, h⟩ := h
    exact ⟨_, c * δ, y.smul p.le, by positivity, (b.smul p.le).congr (by module), (k h).of_le (by rw [e]; exact le_of_eq (by ring))⟩

theorem w_smul_pos (p : 0 < c) (ξ : 𝓕.TameFormalSums) : w l (c • ξ) = c ^ l * w l ξ := by
  induction l generalizing ξ c with
  | zero => simp
  | succ t e =>
    refine .trans (congrArg sSup (Set.ext fun g => ?_)) (Real.sSup_smul_of_nonneg (pow_nonneg p.le _) _)
    refine ⟨fun ⟨m, h⟩ => ⟨_, ⟨m, inv_smul_smul₀ p.ne' ξ ▸ h.smul (inv_pos.2 p) (e (inv_pos.2 p))⟩, by simp [p.ne']⟩, ?_⟩
    rintro ⟨g, ⟨m, h⟩, rfl⟩
    exact ⟨m, h.smul p (e p)⟩

theorem Gains.le_w (h : Gains (w t) (t + 1) t m ξ g) (n : t + 1 ≤ D₀) (y : Nef ξ) : g ≤ w (t + 1) ξ := by
  obtain ⟨c, p, a⟩ := (small_line ξ tendsto_id _ one_half_pos).exists_gt
  have := 𝓕.vol_pos
  refine le_csSup ⟨2 * (𝓕.vol * 2 ^ D₀) / c ^ (t + 1), ?_⟩ ⟨m, h⟩
  rintro g ⟨m, h⟩
  obtain q | q := le_total g 0
  · exact q.trans (by positivity)
  have l : 0 ≤ c ^ (t + 1) * g := by positivity
  have lo := ((h.smul p (w_smul_pos p)).full n (y.smul p.le) (fun _ => full_w (by omega)) l).trans (a.level.le l)
  have hi := HullFunction.level_le (d := D₀) (e := t + 1) (𝓕.concave_ray · 1) (ray 𝓕.W (1 / 2)) l one_pos
  have dvd : ∏ i ∈ .Ico (t + 1) D₀, ray (𝓕.F i) 1 ∣ ray 𝓕.W 1 := pi_dvd fun m => by
    simpa [← 𝓕.prod, ← Finset.prod_pow] using Finset.prod_dvd_prod_of_subset _ _ _ fun _ => by simp
  simp only [Nat.cast_one, one_pow, pow_one, mul_one, div_one] at hi
  have top := (((HullFunction.HullLe₂.of_dvd dvd).mul_left _).trans (ray_lt (R := 𝓕) (c := 2) 𝓕.W one_half_pos.le zero_le_one (by norm_num))).le l
  rw [fine_cube two_pos l] at top
  rw [le_div_iff₀' (by positivity)]
  linarith [top.trans (min_le_left ..)]

theorem w_mono (n : l ≤ D₀) (y : Nef η) (b : Below l ξ η) : w l ξ ≤ w l η := by
  cases l
  exacts [le_rfl, w_le fun _ _ h => (h.mono b).le_w n y]

theorem w_step (n : t + 1 ≤ D₀) (x : Nef ξ) (y : Nef η) (d : 0 ≤ δ) (b : Below (t + 1) (η + δ • 𝓕.ruling t) ξ) :
    w (t + 1) η + δ * w t η ≤ w (t + 1) ξ :=
  le_sub_iff_add_le.1 <| w_le fun m _ h => le_sub_iff_add_le.2 <| Gains.le_w (m := m + 1) ⟨η, δ, y, d, b, by rwa [add_sub_cancel_right]⟩ n x

theorem w_smul (_ : l ≤ D₀) (_ : Nef ξ) (p : 0 ≤ c) : w l (c • ξ) = c ^ l * w l ξ := by
  obtain rfl | p := p.eq_or_lt
  · obtain _ | t := l
    · simp
    have := w_smul_pos (l := t + 1) two_pos (0 : 𝓕.TameFormalSums)
    have lt : (1 : ℝ) < 2 ^ (t + 1) := one_lt_pow₀ one_lt_two (by simp)
    simp only [smul_zero, zero_smul, zero_pow t.succ_ne_zero] at this ⊢
    nlinarith
  · exact w_smul_pos p ξ

theorem w_pos (n : l ≤ D₀) (x : Nef ξ) (p : 0 < c) : 0 < w l (ξ + c • 𝓕.rulings) := by
  induction l generalizing c with
  | zero => exact 𝓕.vol_pos
  | succ t e =>
    have q := half_pos p
    exact (add_pos_of_nonneg_of_pos (w_nonneg ..) (mul_pos q (e (Nat.le_of_succ_le n) q))).trans_le
      (w_step n (nef_ample x p.le) (nef_ample x q.le) q.le (((Below.of_covers (R := 𝓕) .W (.of_dvd (𝓕.dvd t))).smul q.le).congr (by module)))

def root (l : ℕ) (ξ : 𝓕.TameFormalSums) : ℝ := w l ξ ^ (l : ℝ)⁻¹

theorem root_nonneg (l) (ξ : 𝓕.TameFormalSums) : 0 ≤ root l ξ := Real.rpow_nonneg (w_nonneg ..) _

theorem root_pow (e : l ≠ 0) (ξ : 𝓕.TameFormalSums) : root l ξ ^ l = w l ξ := Real.rpow_inv_natCast_pow (w_nonneg ..) (by simpa)

theorem root_mono (n : l ≤ D₀) (y : Nef η) (b : Below l ξ η) : root l ξ ≤ root l η :=
  Real.rpow_le_rpow (w_nonneg ..) (w_mono n y b) (by positivity)

theorem root_smul (n : l ≤ D₀) (e : l ≠ 0) (x : Nef ξ) (p : 0 ≤ c) : root l (c • ξ) = c * root l ξ := by
  rw [root, w_smul n x p, Real.mul_rpow (by positivity) (w_nonneg ..), Real.pow_rpow_inv_natCast p (by simpa), root]

variable (𝓕) in
def Quasiconcave (l : ℕ) : Prop := ∀ ⦃ξ η : 𝓕.TameFormalSums⦄ ⦃θ θ' g : ℝ⦄, Nef ξ → Nef η → 0 ≤ θ → 0 ≤ θ' → θ + θ' = 1 →
  g ≤ w l ξ → g ≤ w l η → g ≤ w l (θ • ξ + θ' • η)

theorem Quasiconcave.root_add (q : Quasiconcave 𝓕 l) (n : l ≤ D₀) (e : l ≠ 0) (x : Nef ξ) (y : Nef η) : root l ξ + root l η ≤ root l (ξ + η) := by
  obtain a | a := (root_nonneg l ξ).eq_or_lt
  · simpa [← a] using root_mono n (x.add y) (.of_le (le_add_of_nonneg_left x.nonneg))
  obtain b | b := (root_nonneg l η).eq_or_lt
  · simpa [← b] using root_mono n (x.add y) (.of_le (le_add_of_nonneg_right y.nonneg))
  have one {ξ : 𝓕.TameFormalSums} (x : Nef ξ) (a : 0 < root l ξ) : 1 ≤ w l ((root l ξ)⁻¹ • ξ) := by
    rw [w_smul n x (by positivity), ← root_pow e, ← mul_pow, inv_mul_cancel₀ a.ne', one_pow]
  have := q (θ := (root l ξ + root l η)⁻¹ * root l ξ) (θ' := (root l ξ + root l η)⁻¹ * root l η) (x.smul (by positivity)) (y.smul (by positivity))
    (by positivity) (by positivity) (by field_simp) (one x a) (one y b)
  rw [mul_smul, mul_smul, smul_inv_smul₀ a.ne', smul_inv_smul₀ b.ne', ← smul_add] at this
  have : 1 ≤ root l _ := Real.one_le_rpow this (by positivity)
  rwa [root_smul n e (x.add y) (by positivity), one_le_inv_mul₀ (by positivity)] at this

theorem Quasiconcave.gain {δ' p : ℝ} (q : Quasiconcave 𝓕 l) (n : l ≤ D₀) (x : Nef ξ) (y : Nef η) (a : 0 ≤ θ) (b : 0 ≤ θ') (one : θ + θ' = 1)
    (d : 0 ≤ δ) (d' : 0 ≤ δ') (h : p ≤ δ * w l ξ) (h' : p ≤ δ' * w l η) : p ≤ (θ * δ + θ' * δ') * w l (θ • ξ + θ' • η) := by
  obtain rfl | e := eq_or_ne l 0
  · simp only [w_nil] at *
    nlinarith [mul_le_mul_of_nonneg_left h a, mul_le_mul_of_nonneg_left h' b, congrArg (· * p) one]
  obtain p0 | p0 := le_or_gt p 0
  · exact p0.trans (mul_nonneg (by positivity) (w_nonneg ..))
  have k {ξ : 𝓕.TameFormalSums} {δ : ℝ} (h : p ≤ δ * w l ξ) : 0 < root l ξ ∧ p * (root l ξ ^ l)⁻¹ ≤ δ := by
    have : 0 < w l ξ := (w_nonneg ..).lt_of_ne fun z => by rw [← z] at h; linarith
    exact ⟨Real.rpow_pos_of_pos this _, by rwa [root_pow e, mul_inv_le_iff₀ this]⟩
  have c := (convexOn_zpow (-l)).2 (k h).1 (k h').1 a b one
  have pos : 0 < θ * root l ξ + θ' * root l η := convex_Ioi (0 : ℝ) (k h).1 (k h').1 a b one
  have r := q.root_add n e (x.smul a) (y.smul b)
  rw [root_smul n e x a, root_smul n e y b] at r
  simp only [smul_eq_mul, zpow_neg, zpow_natCast] at c
  rw [← root_pow e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos.le r _) (by positivity))
  rw [← mul_inv_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left c p0.le, mul_le_mul_of_nonneg_left (k h).2 a, mul_le_mul_of_nonneg_left (k h').2 b]

theorem Quasiconcave.gains {m' : ℕ} (q : Quasiconcave 𝓕 t) (n : t + 1 ≤ D₀) (x : Nef ξ) (y : Nef η) (a : 0 ≤ θ) (b : 0 ≤ θ') (one : θ + θ' = 1)
    (h : Gains (w t) (t + 1) t m ξ g) (h' : Gains (w t) (t + 1) t m' η g) : g ≤ w (t + 1) (θ • ξ + θ' • η) := by
  induction e : m + m' using Nat.strong_induction_on generalizing m m' ξ η θ θ' g with | _ N k => ?_
  obtain _ | m := m
  · exact le_trans h (w_nonneg ..)
  obtain _ | m' := m'
  · exact le_trans h' (w_nonneg ..)
  obtain ⟨α, δ, u, d, l, h⟩ := h
  obtain ⟨β, δ', v, d', l', h'⟩ := h'
  wlog o : δ' * w t β ≤ δ * w t α generalizing m m' ξ η θ θ' α β δ δ'
  · rw [add_comm (θ • ξ)]
    exact this y x b a (by linarith) m' m (by omega) β δ' v d' l' h' α δ u d l h (not_le.1 o).le
  obtain ⟨c, ⟨c0, c1⟩, ce⟩ : δ' * w t β ∈ (· * w t α) '' .Icc 0 δ :=
    intermediate_value_Icc d (by fun_prop) ⟨by simpa using mul_nonneg d' (w_nonneg t β), o⟩
  have r := Nef.smul (sub_nonneg.2 c1) (𝓕.nef_ruling t)
  have h : Gains (w t) (t + 1) t (m + 1) _ (g - δ' * w t β) := ⟨α, δ - c, u, sub_nonneg.2 c1, .rfl, by convert h using 1; linarith⟩
  have k := k (m + 1 + m') (by omega) (u.add r) v a b one h h' rfl
  have p := q.gain (Nat.le_of_succ_le n) (u.add r) v a b one c0 d'
    (ce.ge.trans (mul_le_mul_of_nonneg_left (w_mono (Nat.le_of_succ_le n) (u.add r) (.of_le (le_add_of_nonneg_right r.nonneg))) c0)) le_rfl
  have := w_step (δ := θ * c + θ' * δ') n ((x.smul a).add (y.smul b)) (((u.add r).smul a).add (v.smul b)) (by positivity)
    (((l.smul a).add (l'.smul b)).congr (by module))
  linarith

theorem quasiconcave (n : l ≤ D₀) : Quasiconcave 𝓕 l := by
  induction l with
  | zero => exact fun _ _ _ _ _ _ _ _ _ _ h _ => h
  | succ t e =>
    refine fun ξ η θ θ' g x y a b one h h' => le_of_forall_lt_imp_le_of_dense fun c lt => ?_
    have k {ξ : 𝓕.TameFormalSums} (h : g ≤ w (t + 1) ξ) : ∃ m, Gains (w t) (t + 1) t m ξ c := by
      obtain ⟨_, ⟨m, h⟩, lt⟩ := exists_lt_of_lt_csSup (by exact ⟨0, 0, le_refl (0 : ℝ)⟩) (lt.trans_le h)
      exact ⟨m, h.of_le lt.le⟩
    exact (e (Nat.le_of_succ_le n)).gains n x y a b one (k h).choose_spec (k h').choose_spec

theorem root_add (n : l ≤ D₀) (e : l ≠ 0) (x : Nef ξ) (y : Nef η) : root l ξ + root l η ≤ root l (ξ + η) := (quasiconcave n).root_add n e x y

theorem root_concave (n : l ≤ D₀) (e : l ≠ 0) (x : Nef ξ) (y : Nef η) (a : 0 ≤ θ) (b : 0 ≤ θ') :
    θ * root l ξ + θ' * root l η ≤ root l (θ • ξ + θ' • η) := by
  simpa only [root_smul n e x a, root_smul n e y b] using root_add n e (x.smul a) (y.smul b)

theorem root_ample_le (n : l ≤ D₀) (e : l ≠ 0) (x : Nef ξ) (p : 0 ≤ c) (d : 0 ≤ δ) :
    root l (ξ + ((1 + δ) * c) • 𝓕.rulings) ≤ (1 + δ) * root l (ξ + c • 𝓕.rulings) := by
  rw [← root_smul n e (nef_ample x p) (by positivity)]
  exact root_mono n ((nef_ample x p).smul (by positivity)) ((Below.of_le (x.smul d).nonneg).congr (by module))

end FormsAsCovers.Blur.Long.Ruled

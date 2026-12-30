import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Ultraproduct.Representatives.WidthAndMultiplicity

namespace SteinbergRankThree.Descent.Base.Terms
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Filter Topology Power

variable {G : HaarGroup} {B F : Base G} {𝓕 : Family F.V} {σ : Terms B F 𝓕} {X Z : ℕ → Sys F.Ω} {X' Z' : Sys B.Ω}
  {a b c d t u v w m η η' κ L Λ : ℝ}

theorem near_zero {f g : ℝ → ℝ} (lt : f 0 < g 0) (a : Continuous f := by fun_prop) (b : Continuous g := by fun_prop) : ∀ᶠ ε in 𝓝 0, f ε < g ε :=
  (a.tendsto 0).eventually_lt (b.tendsto 0) lt

theorem Rep.petridis (z : σ.Rep Z Z') (x : σ.Rep X X') (k : 0 < κ) (t0 : 0 < t) (L0 : 0 < L) (v0 : 0 < v) (m0 : 0 < m) (n0 : 0 < η) (w0 : 0 ≤ w)
    (l : w ≤ Λ) (lo : a < Z'.hull B.V.const (κ * v) / κ) (hi : (Z' * X').hull B.V.const (κ * L) / κ < u) (pos : u / t ≤ a) (gap : t * w ≤ b)
    (h : ∀ᶠ n in 𝓕.𝒰, ∃ᶠ q in F.V.pads (η * (𝓕.unit n * m)), b ≤ level F.V (X n) (𝓕.unit n * m) (t * Λ) q ∧
      level F.V (Z n) (𝓕.unit n * m) Λ q - level F.V (Z n) (𝓕.unit n * m) w q ≤ d) :
        (a - u / t) * (b - t * w) ≤ v * (t * (d + Λ * (u / L))) := by
  refine eventually_const (f := (𝓕.𝒰 : Filter ℕ)).1 ?_
  filter_upwards [h, z.terms, x.terms, ((z.tendsto (mul_pos k v0).le).div_const κ).eventually_const_le lo,
    (((z.mul x).tendsto (mul_pos k L0).le).div_const κ).eventually_le_const hi] with n h z x lo hi
  have s := mul_pos (𝓕.unit_pos n) m0
  obtain ⟨q, ⟨h, h'⟩, o, p⟩ := (h.and_eventually (F.V.pad_over (mul_pos n0 s))).exists
  have e (X : Sys F.Ω) : X.map (PartialFieldEmb.refl F.V.field).toPPoint = X := X.sys_source
  have := Fixed.hull_map_le (k' := F.V.const) (.refl F.V.field) F.V.le (fun _ => id) F.V.polarised_const_rich F.V.polarised_const_rich z x o.top t0 L0 k (mul_pos p (pow_pos s 2)) v0 w0 l
  rw [e, e] at this
  have l0 := w0.trans l
  have first : a - u / t ≤ (Z n).hull F.V.const (κ * v) / κ - (Z n * X n).hull F.V.const (κ * L) / κ / t := by gcongr; exact hi
  refine (mul_le_mul first (sub_le_sub_right h _) (sub_nonneg.2 gap) ((sub_nonneg.2 pos).trans first)).trans ((this (sub_nonneg.2 (gap.trans h))).trans ?_)
  gcongr v * (t * (?_ + Λ * (?_ / L))); exacts [h', hi]

variable (σ) in
theorem level_le (x : X'.Over B.V.const B.V.field) (m0 : 0 < m) (n0 : 0 < η) (n1 : 0 < η') (w0 : 0 ≤ w) (l : w < Λ) (v0 : 0 < v) (l' : Λ < c)
    (lt : v * d < (c - Λ) * (Λ - w)) : ∀ᶠ p in B.V.pads (η * m), ∀ Z, σ.Rep Z (p.1 * X') → (∀ᶠ n in 𝓕.𝒰, ∃ᶠ q in F.V.pads (η' * (𝓕.unit n * m)),
      level F.V (Z n) (𝓕.unit n * m) Λ q - level F.V (Z n) (𝓕.unit n * m) w q ≤ d) → level B.V X' m v p ≤ c := by
  obtain ⟨δ, d0, h₁, h₂, h₃⟩ := ((near_zero (f := fun δ => v * (d + Λ * ((1 + δ) * δ))) (g := fun δ => (c - (1 + δ) * Λ) * ((1 - δ) * Λ - w))
    (by simpa)).and ((near_zero (f := fun δ => (1 + δ) * Λ) (g := fun _ => c) (by simpa)).and
      (near_zero (f := fun _ => w) (g := fun δ => (1 - δ) * Λ) (by simpa)))).exists_gt
  obtain ⟨W, W0, wide⟩ := exists_wide x m0 n0 d0
  have := B.V.pads_neBot (mul_pos W0 m0)
  obtain ⟨y, wide, Y, r, -, full⟩ := (wide.and (σ.pads (ε := δ * W ^ 2) m0 n1 (lt_add_one W) (by positivity))).exists
  filter_upwards [wide, B.V.pad_over (mul_pos n0 m0)] with p wide ⟨_, k⟩ Z z h
  by_contra! lo
  have l0 := w0.trans_lt l
  rw [level, ← mul_assoc p.1] at wide
  have t0 : 0 < W ^ 2 / Λ := by positivity
  have := z.petridis (b := W ^ 2 - δ * W ^ 2) (d := d) r (by positivity) t0 (by positivity) v0 m0 n1 w0 l.le lo wide (by field_simp; linarith)
    (by field_simp; linarith) (h.mono fun n h => ((full n).and_frequently h).mono fun q h =>
      ⟨by rw [div_mul_cancel₀ _ l0.ne']; exact h.1 _ (sq_nonneg W) (by gcongr; linarith), h.2⟩)
  refine h₁.not_ge (le_of_mul_le_mul_left ((this.trans_eq' ?_).trans_eq ?_) t0) <;> field_simp

namespace Rep
variable (h : σ.Rep X X') (x : 𝓕.Rational X) (x' : B.V.Finite X')
include h x x'

theorem vol_le : 𝓕.vol X ≤ B.V.cls X' ⬝ B.V.cls X' := by
  have vol := Variety.hasVolume x'
  have z := B.V.cls_dot_nonneg X' X'
  generalize B.V.cls X' ⬝ B.V.cls X' = v' at *
  have low := vol_eq_low x
  generalize 𝓕.vol X = v at *
  by_contra! lt
  obtain ⟨u, lo, hi⟩ := exists_between lt
  obtain ⟨b, ub, bv⟩ := exists_between hi
  have u0 := z.trans_lt lo
  have v0 := z.trans_lt lt
  obtain ⟨θ, t0, gap⟩ := (near_zero (f := fun θ => (1 + θ) ^ 3 * u) (g := fun _ => b) (by simpa)).exists_gt
  obtain ⟨L, L0, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.const_div_atTop (v * u)).eventually_lt_const
    (u := θ / (1 + θ) * (b - (1 + θ) ^ 3 * u)) (mul_pos (by positivity) (sub_pos.2 gap)))).exists
  obtain ⟨η, vol, n0 : 0 < η⟩ := ((vol L L0.le _ (half_pos (sub_pos.2 lo))).and self_mem_nhdsWithin).exists
  have n1 := mul_pos t0 n0
  obtain ⟨m, p, vol, low⟩ := ((eventually_gt_atTop 0).and (vol.and (eventually_le_hullAt_pow (c := (b + v) / 2) x.over n1 v0.le
    (by rw [← low, min_self]; linarith)))).exists
  have m0 : (0 : ℝ) < m := by positivity
  obtain ⟨t, et⟩ : ∃ t, t = (1 + θ) * u / η ^ 2 := ⟨_, rfl⟩
  have t1 : 0 < t := by rw [et]; positivity
  have tw : t * (θ * η + η) ^ 2 = (1 + θ) ^ 3 * u := by rw [et]; field_simp; ring
  have tu : η ^ 2 - u / t = η ^ 2 * (θ / (1 + θ)) := by rw [et]; field_simp; ring
  obtain ⟨ε, e, h₁, h₂⟩ := ((near_zero (f := fun ε => η ^ 2 * (t * (2 * ε + v / t * (u / L))))
    (g := fun ε => (η ^ 2 - ε - u / t) * (b - t * (θ * η + η) ^ 2)) (by
      rw [sub_zero, tu, tw, mul_assoc]; gcongr _ * ?_; exact big.trans_eq' (by dsimp; field_simp; ring))).and
        (near_zero (f := fun _ => u / t) (g := fun ε => η ^ 2 - ε) (by rw [sub_zero, ← sub_pos, tu]; positivity))).exists_gt
  obtain ⟨δ, d, h₃⟩ := (near_zero (f := fun δ => (θ * η + (η + δ)) ^ 2 + 0 * (v / t)) (g := fun _ => (θ * η + η) ^ 2 + ε) (by simpa)).exists_gt
  have w := mul_pos n0 m0
  have := B.V.pads_neBot w
  obtain ⟨q, vol, ⟨-, k⟩, full, P, r, width, wide⟩ := (vol.and ((B.V.pad_over w).and ((B.V.full (δ := ε / 2 * m ^ 2) w (by positivity)).and
    (σ.pads m0 n1 (lt_add_of_pos_right η d) e)))).exists
  refine h₁.not_ge (r.petridis (κ := q.2 * m ^ 2) (h.pow m) (by positivity) t1 L0 (by positivity) m0 n1 (sq_nonneg _) (by rw [le_div_iff₀ t1]; linarith)
    ?_ (by linarith [(abs_le.1 vol).2, min_le_left v' L]) h₂.le (by linarith) ?_)
  · rw [lt_div_iff₀ (by positivity), show q.2 * m ^ 2 * η ^ 2 = q.2 * (η * m) ^ 2 by ring]
    linarith [show 0 < q.2 * m ^ 2 * ε by positivity]
  filter_upwards [(tendsto_padHull_pow x.over n1 v0.le p).eventually_const_lt (u := b) (by linarith), x.over] with n low o
  have s := mul_pos (𝓕.unit_pos n) m0
  refine (frequently_level (o.pow m) s n1 v0.le low).mp ?_
  filter_upwards [wide n, level_lt (.of_width (width n) le_rfl) s n1 (by positivity) h₃] with q lo hi low
  exact ⟨by rw [mul_div_cancel₀ _ t1.ne']; exact low.le, by linarith [lo _ (sq_nonneg _) le_rfl]⟩

theorem vol_eq : 𝓕.vol X = B.V.cls X' ⬝ B.V.cls X' := by
  refine (h.vol_le x x').antisymm ?_
  have vol := Variety.hasVolume x'
  generalize B.V.cls X' ⬝ B.V.cls X' = v' at *
  have low := vol_eq_low x
  have z := Family.vol_nonneg x
  generalize 𝓕.vol X = v at *
  by_contra! lt
  obtain ⟨Λ, lo, hi⟩ := exists_between lt
  obtain ⟨c, lc, cv⟩ := exists_between hi
  have v0 := z.trans_lt lt
  have l := z.trans lo.le
  obtain ⟨d, d0, gap⟩ := exists_pos_mul_lt (mul_pos (sub_pos.2 lc) (sub_pos.2 lo)) v'
  obtain ⟨ρ, high, r : 0 < ρ⟩ := ((eventually_hullAt_pow_le (c := v + d / 4) x l (by linarith)).and self_mem_nhdsWithin).exists
  obtain ⟨δ, absorb, n1 : 0 < δ⟩ := ((absorb F.V (ε := d / 3) (by positivity) r l).and self_mem_nhdsWithin).exists
  obtain ⟨η, vol, n0, small⟩ := ((vol v' v0.le _ (half_pos (sub_pos.2 cv))).and (Ioo_mem_nhdsGT n1)).exists
  obtain ⟨m, p, vol, high, low⟩ := ((eventually_gt_atTop 0).and (vol.and (high.and (eventually_le_hullAt_pow (c := v - d / 4) x.over n1 z
    (by rw [← low, min_self]; linarith))))).exists
  have m0 : (0 : ℝ) < m := by positivity
  have := B.V.pads_neBot (mul_pos n0 m0)
  obtain ⟨q, vol, key, P, k, width, -⟩ := (vol.and ((σ.level_le (h.over.pow m) m0 n0 n1 z lo v0 lc gap).and (σ.pads m0 n1 small one_pos))).exists
  refine (key _ (k.mul (h.pow m)) ?_).not_gt (by rw [level]; linarith [(abs_le.1 vol).1, min_self v'])
  filter_upwards [(tendsto_padHull_pow x.over n1 z p).eventually_const_lt (u := v - d / 3) (by linarith), x.over, k.terms,
    (tendsto_padHull_pow x.over r l p).eventually_lt_const (u := v + d / 3) (by linarith), (𝓕.large.atTop_mul_const m0).eventually absorb]
    with n low o o' high absorb
  have s := mul_pos (𝓕.unit_pos n) m0
  have := F.V.pads_neBot (mul_pos r s)
  obtain ⟨_, high, absorb⟩ := ((eventually_level (o.pow m) s r l high).and (absorb _ (.of_width (width n) n1.le))).exists
  refine (frequently_level (o.pow m) s n1 z low).mp ?_
  filter_upwards [absorb, F.V.pad_over (mul_pos n1 s)] with q absorb a low
  rw [mul_comm P, Pi.mul_apply, Pi.pow_apply]
  linarith [absorb _ _ (o.pow m) ((Sys.Covers.refl _ _).mono n1.le), level_le_of_covers (Sys.covers_mul F.V.polarised_const_rich (o.pow m) o') s z a]

end Rep
end SteinbergRankThree.Descent.Base.Terms

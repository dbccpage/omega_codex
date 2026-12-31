import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.RiemannTheorem.TermClasses

noncomputable section

namespace SteinbergRankThree.Hodge.Riemann
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Family Variety

attribute [local irreducible] Family.vol Family.hull Family.inter

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {𝓕 : Family V} {W G N Y : ℕ → Sys Ω} {X P : Sys Ω} {u m : ℕ → ℕ} {M : ℕ} {ε : ℝ}

variable (V) in
def radius (X : Sys Ω) : ℝ := √(V.cls X ⬝ V.cls X)

theorem inter_pencil (h : 𝓕.IsPencil W N) (y : 𝓕.Rational Y) : 𝓕.inter W Y = 𝓕.inter N Y := by
  have a := h.vol_mul y 1
  have b := h.vol_mul .one 1
  simp only [pow_one, one_mul, vol_mul y h.rational, vol_mul y h.right] at a b
  linarith [inter_comm y h.rational, inter_comm y h.right]

theorem exists_knife (x : V.Finite X) (big : 0 < V.cls X ⬝ V.cls X) : ∃ (𝓕 : Family V) (u : ℕ → ℕ) (W G : _), (∀ n, 𝓕.unit n = u n) ∧
    (∀ M > 0, ∀ᶠ n in 𝓕.𝒰, M ∣ u n) ∧ 𝓕.IsPencil W (fun n => X ^ u n) ∧ Knife 𝓕 W G := by
  obtain ⟨𝓕, e⟩ : ∃ 𝓕 : Family V, ∀ n, 𝓕.unit n = n.factorial :=
    ⟨.ofUnit V (·.factorial) (fun n => by positivity) (tendsto_natCast_atTop_atTop.comp factorial_tendsto_atTop), fun _ => rfl⟩
  obtain ⟨p, v⟩ := pure_pow x (hasVolume x) (tendsto_unit e)
  obtain ⟨k, serre, pos⟩ := ((frequently_serre p.rational (by simpa [v])).and_eventually slow_pos).exists
  have e' (n) : (𝓕.scale k).unit n = (n.factorial * k n : ℕ) := by rw [unit_scale _ pos, e, Nat.cast_mul]
  simp only [← pow_mul] at serre
  obtain ⟨W, w⟩ := exists_isPencil (𝓕 := 𝓕.scale k) (N := fun n => X ^ (n.factorial * k n))
    (fun j => by simpa only [Pi.pow_def, pow_right_comm X j] using (pure_pow (x.pow j) (hasVolume (x.pow j)) (tendsto_unit e')).1)
    (by rw [(pure_pow x (hasVolume x) (tendsto_unit e')).2]; simpa)
  obtain ⟨G, S, g, c⟩ := serre W w
  exact ⟨_, _, W, G, e', fun M p => 𝓕.le_atTop ((eventually_ge_atTop M).mono fun n l => (Nat.dvd_factorial p l).mul_right _), w, w.rational, g, w.size, S,
    exists_cuts c w.size⟩

theorem tendsto_inv (e : ∀ n, 𝓕.unit n = u n) (d : ∀ᶠ n in 𝓕.𝒰, u n = M * m n) : Tendsto (fun n => m n / 𝓕.unit n) 𝓕.𝒰 (𝓝 (M : ℝ)⁻¹) :=
  tendsto_const_nhds.congr' (d.mono fun n d => by
    have p := (𝓕.unit_pos n).ne'
    simp only [e, d, Nat.cast_mul] at p ⊢
    rw [div_mul_cancel_right₀ (right_ne_zero_of_mul p)])

theorem line_bundle (x : V.Finite X) (p : V.Finite P) (e : ∀ n, 𝓕.unit n = u n) (d : ∀ᶠ n in 𝓕.𝒰, u n = M * m n) (w : 𝓕.IsPencil W fun n => X ^ u n) :
    𝓕.Pure (fun n => P ^ m n) ∧ 𝓕.BoundedBy ((fun n => P ^ m n) * W) (𝓕.vol ((fun n => P ^ m n) * W)) ∧
      √(𝓕.vol fun n => P ^ m n) = radius V P / M ∧ 𝓕.inter W (fun n => P ^ m n) = V.cls X ⬝ V.cls P / M := by
  have z : (M : ℝ) ≠ 0 := fun z => have ⟨n, d⟩ := d.exists; by simpa [e, d, z] using 𝓕.unit_pos n
  have f := p.mul (x.pow M)
  obtain ⟨a, va⟩ := pure_pow p (hasVolume p) (tendsto_inv e d)
  obtain ⟨b, vb⟩ := pure_pow f (hasVolume f) (tendsto_inv e d)
  have r := a.rational.mul w.right
  have same : ∀ᶠ n in 𝓕.𝒰, ((fun n => P ^ m n) * fun n => X ^ u n) n = (P * X ^ M) ^ m n := d.mono fun n d => by simp [d, mul_pow, pow_mul]
  have v := ((covers_of_eq same).vol_le r b.rational.over).antisymm' ((covers_of_eq (same.mono fun _ => Eq.symm)).vol_le b.rational r.over)
  refine ⟨a, ?_, by rw [va, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), inv_mul_eq_div, radius], ?_⟩
  · have s : 𝓕.HasShare W (fun n => X ^ u n) 1 :=
      ⟨w.sub, tendsto_const_nhds.congr' ((w.rank.and w.right.over).mono fun n h => by simp only [h.1, div_self h.2.pos.ne'])⟩
    have := w.vol_mul a.rational 1
    rw [pow_one, pow_one] at this
    rw [this, v]
    refine (s.mul_left a.rational.over).boundedBy r.over one_pos (vol_nonneg b.rational) fun Λ l => ?_
    simp [hull_congr same, b.hull_eq l, b.hull_eq (vol_nonneg b.rational)]
  rw [vol_mul a.rational w.right, va, vb, (pure_pow x (hasVolume x) (tendsto_unit e)).2, cls_mul p (x.pow M), cls_pow x] at v
  rw [inter_pencil w a.rational, inter_comm w.right a.rational, eq_div_iff z]
  simp only [dot_add, add_dot, dot_smul, smul_dot, dot_comm (V.cls P) (V.cls X)] at v
  field_simp at v
  exact mul_left_cancel₀ z (by linarith)

theorem eventually_step (x : V.Finite X) (big : 0 < V.cls X ⬝ V.cls X) (B : ℝ) (e0 : 0 < ε) : ∀ᶠ ρ : ℝ in atTop, ∀ M : ℕ, 0 < M → ∀ P : Fin 2 → Sys Ω,
    (∀ a, V.Finite (P a) ∧ ρ ≤ radius V (P a) / M ∧ V.cls X ⬝ V.cls (P a) / M ≤ B * ρ) → ∃ m : ℕ, 0 < m ∧ ∃ (S : Fin 2 → Sys Ω) (R : _),
      (∀ a, V.Finite (S a) ∧ (radius V (P a) / M - V.cls X ⬝ V.cls (P a) / radius V (P a) - ε) * (M * m) ≤ radius V (S a)) ∧
        V.IsRoof R (S 0 * P 1 ^ m) (S 1 * P 0 ^ m) ∧
          V.cls X ⬝ V.cls R ≤ (V.cls X ⬝ V.cls (P 0) / M + V.cls X ⬝ V.cls (P 1) / M - V.cls X ⬝ V.cls X + ε) * (M * m) := by
  obtain ⟨𝓕, u, W, G, e, dvd, w, k⟩ := exists_knife x big
  have r := w.right
  have vw : 𝓕.inter (fun n => X ^ u n) W = V.cls X ⬝ V.cls X := by
    rw [inter_comm r k.left, inter_pencil w r, inter_self r, (pure_pow x (hasVolume x) (tendsto_unit e)).2]; ring
  obtain ⟨δ, small, d0, le⟩ := ((((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero (2 * B + 1))).eventually_lt_const e0).filter_mono
    nhdsWithin_le_nhds |>.and (Ioc_mem_nhdsGT e0)).exists
  replace small : (2 * B + 1) * δ < ε := small
  filter_upwards [k.eventually_cuts (by rwa [← inter_self k.left, inter_pencil w k.left, vw]) B d0, eventually_gt_atTop δ,
    eventually_ge_atTop (𝓕.inter (fun n => X ^ u n) G + ε)] with ρ cut wide wider M pos P fits
  have r0 := d0.trans wide
  obtain ⟨m, d⟩ := Eventually.choice (dvd M pos)
  choose pure bound vol deg using fun a => line_bundle x (fits a).1 e d w
  choose O S L σ thin cuts share rad using fun a => cut _ (pure a) (bound a) ((vol a).symm ▸ (fits a).2.1) ((deg a).symm ▸ (fits a).2.2)
  have y (a) := (thin a).hasClass.mul (hasClass_pow (fits a).1 (tendsto_inv e d))
  have lt (a) : 1 - δ / ρ < σ a := sub_lt_comm.1 ((lt_div_iff₀ r0).2 (share a))
  have degree (a) : 𝓕.inter (fun n => X ^ u n) (O a * fun n => P a ^ m n) = V.cls X ⬝ V.cls (P a) / M := by
    rw [inter_mul r (thin a).null.rational (pure a).rational, (thin a).null.inter_eq r, ← inter_pencil w (pure a).rational, deg, zero_add]
  have roof := (cuts 0).eventually_exists_isRoof (c := V.cls X ⬝ V.cls (P 0) / M + V.cls X ⬝ V.cls (P 1) / M - V.cls X ⬝ V.cls X + ε) (cuts 1) k (y 0) (y 1) x big e
    (sub_pos.2 ((div_lt_one r0).2 wide)) (lt 0) (lt 1) (by
      simp only [zero_add, dot_add, dot_smul, inv_mul_eq_div, vw]
      have t := div_pos d0 r0
      rw [← div_mul_cancel₀ δ r0.ne'] at small
      generalize δ / ρ = τ at t small
      nlinarith only [t, small, (fits 0).2.2, (fits 1).2.2, wider, big])
    (by simp [inter_mul r (y 0).rational (y 1).rational, degree, inv_mul_eq_div])
  obtain ⟨n, ⟨R, roof, top⟩, d, o, low⟩ := (roof.and (d.and ((eventually_all.2 fun a => (thin a).hasClass.finite).and
    (eventually_all.2 fun a => ((cuts a).tame k (y a) ((sub_pos.2 ((div_lt_one r0).2 wide)).trans (lt a))).le_sqrt (rad a))))).exists
  have unit : 𝓕.unit n = M * m n := by rw [e, d, Nat.cast_mul]
  have incl (a) (Z : Sys Ω) := (mul_comm _ (O a n) ▸ Variety.incl_mul (P a ^ m n) (o a)).mul_left Z
  refine ⟨m n, by simpa [unit, pos] using 𝓕.unit_pos n, (S · n), R, fun a => ⟨(low a).1, le_trans ?_ (low a).2⟩, roof.mono (incl 1 _) (incl 0 _), unit ▸ top⟩
  rw [unit, vol, deg, div_div_div_cancel_right₀ (by positivity)]
  gcongr

end SteinbergRankThree.Hodge.Riemann

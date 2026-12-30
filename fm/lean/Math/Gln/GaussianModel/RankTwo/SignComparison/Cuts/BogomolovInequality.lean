import Gln.GaussianModel.RankTwo.Descent.Pairing.ExtremalProduct

namespace RankTwoForms.Same.Cuts
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Filter Topology
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {C L R Z : ∀ n, Sys (Ω n)} {ξ : 𝓕.Cl} {a c e s t l₀ E Λ μ : ℝ}

theorem hull_le_dot (z : 𝓕.Rational Z) (d : 1 ≤ 𝓕.dot 𝓕.rulings ξ) (zero : 𝓕.vol ξ + l₀ * 𝓕.dot 𝓕.rulings ξ = 0) (nef : ∀ ρ, 0 ≤ ρ → 0 ≤ 𝓕.dot (ξ + l₀ • 𝓕.rulings) ρ)
    (slope : ∀ Y w t, 0 < w → 𝓕.LiesIn Y Z w t → w * 𝓕.dot 𝓕.rulings (𝓕.cls Y - ξ) ≤ E + c * t) (E0 : 0 ≤ E) (c0 : 0 ≤ c) (Λ0 : 0 ≤ Λ) :
    𝓕.hull Z Λ ≤ 𝓕.dot (ξ + l₀ • 𝓕.rulings) (𝓕.cls Z) + Λ * E := by
  have d0 := one_pos.trans_le d
  obtain ⟨l, mono, eq, l0, top⟩ : ∃ l : ℝ → ℝ, Monotone l ∧ (∀ u, 𝓕.vol ξ + l u * 𝓕.dot 𝓕.rulings ξ + 0 * |l u| = u) ∧ l 0 = l₀ ∧ l Λ - l 0 ≤ Λ :=
    ⟨fun u => l₀ + u / 𝓕.dot 𝓕.rulings ξ, fun _ _ h => by dsimp only; gcongr, fun u => by linear_combination zero + div_mul_cancel₀ u d0.ne', by simp, by simpa using div_le_self Λ0 d⟩
  subst l0
  let α (u : ℝ) := ξ + l u • 𝓕.rulings
  have pos {u ρ} (u0 : 0 ≤ u) (h : 0 ≤ ρ) : 0 ≤ 𝓕.dot (α u) ρ := by
    have := mul_le_mul_of_nonneg_right (mono u0) (show 0 ≤ 𝓕.dot 𝓕.rulings ρ by simpa using (𝓕.nef_rulings).dot_mono h)
    have n := nef ρ h
    simp [α] at n ⊢; linarith
  suffices h : ∀ μ ≥ 0, ∀ (j : ℕ) u, 0 ≤ u → u + j * μ = Λ → ∃ C ≥ 0, ∀ Y w t, 0 < w → 0 ≤ t → 𝓕.Rational Y → 𝓕.LiesIn Y Z w t →
      w * (𝓕.hullOver .univ Y Λ - 𝓕.vol ξ - μ - 𝓕.dot (α u) (𝓕.cls Y - ξ) - C * (u - 𝓕.hullOver .univ Y u)) ≤ (l Λ - l u) * (E + c * t) by
    rw [← hullOver_univ z.over Λ0]
    refine ge_of_tendsto (x := atTop) (by simpa only [add_zero] using (tendsto_const_div_atTop_nhds_zero_nat Λ).const_add (𝓕.dot (α 0) (𝓕.cls Z) + Λ * E)) ?_
    filter_upwards [eventually_gt_atTop 0] with j j0
    obtain ⟨C, -, h⟩ := h (Λ / j) (by positivity) j 0 le_rfl (by field_simp; simp)
    have := h Z 1 0 one_pos le_rfl z (.refl z.over)
    have e : 𝓕.dot (α 0) ξ = 2 * 𝓕.vol ξ + l 0 * 𝓕.dot 𝓕.rulings ξ := by simp [α, vol_eq_dot]; ring
    simp only [hullOver_zero z.over, map_sub] at this
    linear_combination this + E * top - e - zero
  intro μ μ0 j
  induction j with (intro u u0 e; obtain ⟨C, c0, h⟩ := layer_le u0 (eq u) fun Y => pos u0 (Nef.cls Y).nonneg; refine ⟨C, c0, fun Y w t w0 t0 y i => ?_⟩)
  | zero =>
    obtain rfl : u = Λ := by simpa using e
    refine (mul_nonpos_of_nonneg_of_nonpos w0.le ?_).trans (by simp)
    linarith [h Y y, price_hullOver_le_of_nonneg (s := .univ) y.over u0]
  | succ j next =>
    have u1 : 0 ≤ u + μ := by positivity
    obtain ⟨D, d0, next⟩ := next (u + μ) u1 (by push_cast at e; linarith)
    refine le_of_forall_pos_le_add fun ε e' => ?_
    obtain ⟨ζ, z0, tiny⟩ := exists_pos_mul_lt e' (2 * c * (l Λ - l u) + w * (D + 𝓕.dot (α u) 𝓕.rulings))
    obtain ⟨T, small, near⟩ := ((eventually_cls_le_smul_rulings z0).and ((tendsto_hullOver .univ y.over u1).eventually_lt_const (lt_add_of_pos_right _ z0))).exists
    obtain ⟨K, σ, k⟩ := T.exists_minimises .univ y.over u1
    obtain ⟨Q, ⟨σ0, σ1⟩, rk, rq, -, -, cl, hulls⟩ := (T.rational.mul y).exists_quot k.isSub k.share
    have inside := LiesIn.trans (t' := 2 * ζ) ⟨T.sys, T.rational, ((𝓕.nef_rulings).dot_mono small).trans (by simp [mul_comm]), k.isSub, k.share⟩ i y.over
    have top : w * σ * (𝓕.hullOver .univ K Λ - 𝓕.vol ξ - μ - 𝓕.dot (α u) (𝓕.cls K - ξ) - D * (u + μ - 𝓕.hullOver .univ K (u + μ))) ≤ (l Λ - l u) * (E + c * (t + 2 * ζ)) := by
      obtain rfl | o := σ0.eq_or_lt
      · have := sub_nonneg.2 (mono (show u ≤ Λ from e ▸ le_add_of_nonneg_right (by positivity)))
        rw [mul_zero, zero_mul]; positivity
      have a := next K _ _ (mul_pos w0 o) (by positivity) (rk o) inside
      simp only [α, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at a ⊢
      linear_combination a + mul_le_mul_of_nonneg_left (slope K _ _ (mul_pos w0 o) inside) (sub_nonneg.2 (mono (show u ≤ u + μ by linarith)))
    have bottom : (1 - σ) * u ≤ (1 - σ) * (𝓕.vol ξ + 𝓕.dot (α u) (𝓕.cls Q - ξ) + C * (u - 𝓕.hullOver .univ Q u)) := by
      obtain rfl | o := σ1.eq_or_lt
      exacts [by simp, mul_le_mul_of_nonneg_left (by linarith [h Q (rq o)]) (sub_nonneg.2 σ1)]
    rw [cls_mul T.rational y] at cl
    have sum := pos u0 (sub_nonneg.2 (cl.trans (add_le_add_left small _)))
    have b := (k.deficit_le y.over u1).trans (sub_le_iff_le_add'.2 near.le)
    have c := (hulls .univ u u0).1.trans (sub_le_sub_left (mul_comm Y _ ▸ hullOver_le_mul y.over T.over u0) _)
    simp only [map_sub, map_add, map_smul, smul_eq_mul] at sum top bottom ⊢
    linear_combination top + w * (bottom + sum + k.deficit_add_le y.over u1 Λ0 + D * b + C * c) + tiny.le

theorem slopesAbove (r : 𝓕.Over R) (flat : μ ≤ 𝓕.hull R μ) (l : a ^ 2 ≤ μ) (μ0 : 0 < μ) : 𝓕.SlopesAbove R (2 * a) 0 := fun M Q σ s m q k => by
  have := (k.deficit_le (m.mul r) q.over μ0.le).trans (sub_le_sub_left (mul_comm R _ ▸ hullOver_le_mul r m μ0.le) _)
  rw [hullOver_univ r μ0.le, hullOver_univ q.over μ0.le] at this
  have bog := hull_pow_le q μ0.le
  simp only [Fintype.card_fin, volume_eq_vol (.cls Q), vol_eq_dot, Nat.add_one_sub_one, pow_one] at bog
  rw [(price_hull_le_parameter₂ q.over μ0.le).antisymm (le_of_mul_le_mul_left (by linarith) s), sq] at bog
  simpa using (abs_le_of_sq_le_sq' (a := 2 * a) (by linarith [le_of_mul_le_mul_right bog μ0, two_mul_dot_self_le (𝓕.cls Q)]) (Nef.cls Q).total_nonneg).2

theorem share_mul_le (r : 𝓕.Rational R) (l : 𝓕.Rational L) (flat : μ ≤ 𝓕.hull R μ) (near : 1 - e ≤ μ) (e0 : 0 ≤ e) (e1 : e ≤ 1 / 2) (dR : 𝓕.dot 𝓕.rulings (𝓕.cls R) ≤ 2)
    (dL : 𝓕.dot 𝓕.rulings (𝓕.cls L) = 2 * a) (small : a ≤ 1 / 10) (nef : ∀ ρ, 0 ≤ ρ → 𝓕.dot (𝓕.cls L) ρ ≤ 2 * a * 𝓕.dot 𝓕.rulings ρ)
    (eq : t * (2 - 2 * a) = 1 - 𝓕.vol (𝓕.cls L)) (big : 1 / 2 ≤ t) (sub : ∀ᶠ n in 𝓕.𝒰, ((C * L) n).IsSub (𝓕.const n) (R n))
    (share : Tendsto (fun n => ((C * L) n).rank / (R n).rank) 𝓕.𝒰 (𝓝 s)) (h : 0 < s → 𝓕.Over C ∧ c ≤ 𝓕.hull C μ) :
    s * c ≤ 𝓕.dot (t • 𝓕.rulings - 𝓕.cls L) (𝓕.cls R - 𝓕.cls L) + 2 * e * μ := by
  have μ0 : 0 < μ := by linarith
  have above := slopesAbove (a := 1 - e) r.over flat (by nlinarith) μ0
  have total {ρ} (h : 0 ≤ ρ) : 0 ≤ 𝓕.dot 𝓕.rulings ρ := by simpa using (𝓕.nef_rulings).dot_mono h
  have pos (ρ) (h : 0 ≤ ρ) : 0 ≤ 𝓕.dot (t • 𝓕.rulings - 𝓕.cls L) ρ := by have := total h; simp; nlinarith [nef ρ h]
  obtain ⟨Q, ⟨s0, s1⟩, y, q, quot, rest, cl, -⟩ := r.exists_quot sub share
  have other : 0 ≤ (1 - s) * 𝓕.dot (t • 𝓕.rulings - 𝓕.cls L) (𝓕.cls Q - 𝓕.cls L) := by
    obtain rfl | lt := s1.eq_or_lt
    · simp
    have p := sub_pos.2 lt
    have := above 1 Q _ (half_pos p) .one (q lt) (by
      filter_upwards [quot, rest.eventually_const_le (half_lt_self p), r.over] with n a b o using by simpa using ⟨a, (le_div_iff₀ o.pos).1 b⟩)
    refine mul_nonneg p.le ?_
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, dL, zero_div] at this ⊢
    nlinarith [nef _ (Nef.cls Q).nonneg, (Nef.cls (𝓕 := 𝓕) L).dot_nonneg (.cls L)]
  replace cl := pos _ (sub_nonneg.2 cl)
  obtain rfl | p := s0.eq_or_lt
  · simp only [zero_smul, sub_zero, one_smul, zero_add, map_sub (𝓕.dot _)] at cl other ⊢; nlinarith
  have ⟨o, le⟩ := h p
  have z := (y p).of_mul o l.over
  have same : 𝓕.rulings - 𝓕.cls L + (t - 1) • 𝓕.rulings = t • 𝓕.rulings - 𝓕.cls L := by module
  have := hull_le_dot (ξ := 𝓕.rulings - 𝓕.cls L) (l₀ := t - 1) (E := 2 * e / s) (c := s⁻¹) z (by simp [dL]; linarith)
    (by rw [vol_eq_dot] at eq ⊢; simp [dot_comm _ 𝓕.rulings, dL]; linarith) (by rwa [same]) (fun Y w u w0 i => by
      have j := (i.mul_right l.over).trans (t := 0) (w := s) (Z := R) ⟨1, by simp, by simp, by simpa using sub, by simpa only [Pi.one_apply, one_mul] using share⟩ (y p).over
      have key := above.liesIn r le_rfl j
      obtain ⟨T, t, -, sub, share⟩ := i
      obtain ⟨-, ⟨-, w1⟩, y, -⟩ := (t.mul z).exists_quot sub share
      rw [cls_mul (y w0) l, map_add, dL] at key
      simp only [map_sub, dL, dot_rulings_self]
      field_simp
      linarith [mul_nonneg (mul_pos p w0).le e0]) (by positivity) (by positivity) μ0.le
  rw [same] at this
  simp only [cls_mul z l, map_sub (𝓕.dot _), map_add, map_smul, smul_eq_mul] at cl other ⊢
  linear_combination s * (le + this) + cl + other + μ * mul_div_cancel₀ (2 * e) p.ne'

end RankTwoForms.Same.Cuts

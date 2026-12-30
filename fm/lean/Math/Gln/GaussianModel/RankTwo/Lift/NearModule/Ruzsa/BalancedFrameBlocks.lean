import Gln.GaussianModel.RankTwo.Lift.NearModule.Ruzsa.RatioMeans
import Gln.GaussianModel.RankTwo.Lift.NearModule.Ruzsa.RuzsaInequality

namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Heights Heights.Space Set
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {v : Weight P} [v.IsMean] {θ μ ρ σ τ e : ℝ} {R R' : K.Sub Unit} {N C F : Space K P}
  (n : N.Valid) (f : F.Valid) (c : C.Valid) (nf : Disjoint N.sites F.sites) (nc : Disjoint N.sites C.sites) (fc : Disjoint F.sites C.sites)
  (a : N.toSample₂.BalancedAt v θ e μ) (b : (F * C).toSample₂.BalancedAt v θ e (ρ * σ * μ)) (r : (N * F).IsRel v R e (ρ * μ)) (r' : (N * C).IsRel v R' e (σ * μ))
  (small : 131 * e ≤ τ ^ 3) (t1 : τ ≤ 1) (p : 0 < θ) (m0 : 0 < μ) (r0 : 0 < ρ) (s0 : 0 < σ) (t0 : 0 < τ) (e0 : 0 < e)
include n f c nf nc fc a b r r' small t1 p m0 r0 s0 t0 e0

theorem exists_even_part : ∃ X, Full N X ∧ HasRatio F.sites F.lat ((1 + τ) * ρ * F.rank) X ((N * F).zero θ R) ∧
    θ * (1 - τ + 2 * e) ≤ N.share v (fun _ => θ) X := by
  have := n.rank_pos; have := f.rank_pos; have := c.rank_pos; have := f.lies; have := c.lies
  have j := Full.zero r θ; have z := Full.zero r' θ
  have sj := r.share_zero fun _ => le_refl θ; have sz := r'.share_zero fun _ => le_refl θ
  have lj := r.len_zero θ; have lz := r'.len_zero θ
  generalize (N * F).zero θ R = J at *; generalize (N * C).zero θ R' = Z at *
  rw [Space.lat_mul n f nf, mul_rank] at lj; rw [Space.lat_mul n c nc, mul_rank] at lz
  have bal {X} (x : Full N X) : μ * N.rank * (θ - N.share v (fun _ => θ) X - θ * e) ≤ len N.lat X := by
    simpa using n.le_len a (fun _ => ⟨p.le, le_rfl⟩) x.le x.within
  obtain ⟨u, u0, eu⟩ : ∃ u > 0, u * (θ * ρ * σ * μ * N.rank * F.rank * C.rank) = 1 := ⟨_, by positivity, inv_mul_cancel₀ (by positivity)⟩
  have cube := pow_le_one₀ (n := 3) t0.le t1
  obtain ⟨⟨X, x⟩, ⟨l, le, h⟩, k⟩ := exists_large_ratio (α := {X // Full N X}) (e := 4 * e) (f := fun X => u * σ * C.rank * len (X.1 * F.lat) J)
    (g := fun X => u * ρ * F.rank * len (X.1 * C.lat) Z) (h := fun X => u * len (X.1 * (F * C).lat) (Z * F.lat ⊔ J * C.lat))
    (k := fun X => u * ρ * F.rank * σ * C.rank * len N.lat X.1) (Ratio := fun l X => HasRatio F.sites F.lat (l * ρ * F.rank) X.1 J) ⟨_, .lat n⟩
    (by positivity) (by linarith) t0.le t1 (fun _ => mul_nonneg (by positivity) (len_nonneg ..)) (by simp)
    (by linear_combination u * σ * C.rank * lj + (1 + e) * eu + 3 * e0) (by linear_combination u * ρ * F.rank * lz + (1 + e) * eu + 3 * e0)
    (fun ⟨X, x⟩ => by
      linear_combination u * x.le_triple f c nf nc fc j z (fun _ => ⟨p.le, le_rfl⟩) b + u * ρ * F.rank * σ * C.rank * (bal x + μ * N.rank * (sj + sz)) - (1 - 4 * e) * eu)
    (fun ⟨X, x⟩ l _ h => by linear_combination u * x.petridis f c nf nc fc j z h) fun ⟨X, x⟩ l _ => by
      have := x.lies
      have pen : IsPencil F.sites F.lat X J := { countable := f.countable, within := (mul_comm F.lat X).le.trans_within ((x.times f nf).within_full j) }
      obtain ⟨Y, m⟩ := pen.exists_isHallMin (l * ρ * F.rank)
      have y : Full N Y := ⟨⟨n, m.le.trans x.le, m.lies x.lies (union_comm .. ▸ j.lies)⟩, x.within.trans m.within⟩
      have := y.lies
      have add := len_add m.le x.le y.within
      have g := len_eq_of_le_left (mul_le_mul_of_apart m.le (le_refl C.lat)) Z ((x.times c nc).within_full z)
      refine ⟨⟨Y, y⟩, m.hasRatio, by linear_combination u * ρ * F.rank * σ * C.rank * (add + len_nonneg X Y),
        by linear_combination u * ρ * F.rank * (len_nonneg (X * C.lat) (Y * C.lat ⊔ Z) - g), ?_, fun l' _ h => ?_⟩
      · have k := m.eq.trans_le (pen.hallLen_le_len _)
        simp only [← mul_eq_smul, mul_comm F.lat] at k
        linear_combination u * σ * C.rank * k - l * u * ρ * F.rank * σ * C.rank * add
      have : Lies (F.sites ∪ C.sites) (F * C).lat := (f.mul c fc).lies
      have : Lies (N.sites ∪ C.sites) Z := z.lies
      have k := x.petridis f c nf nc fc j ((y.times c nc).sup z.toPart) h
      rw [sup_mul_eq, mul_assoc Y, mul_comm C.lat, ← Space.lat_mul f c fc, sup_assoc] at k
      linear_combination u * k - l' * u * ρ * F.rank * g + u * len_eq_of_le_left (mul_le_mul_of_apart m.le (le_refl (F * C).lat)) _
        ((x.times (f.mul c fc) (disjoint_union_right.2 ⟨nf, nc⟩)).within_full (j.triple f c nf nc fc z))
  refine ⟨X, x, HasRatio.mono h (by gcongr), le_of_mul_le_mul_left (a := τ ^ 2) ?_ (by positivity)⟩
  linear_combination θ * k + θ * τ ^ 2 * u * ρ * F.rank * σ * C.rank * bal x - τ ^ 2 * (θ - N.share v (fun _ => θ) X - θ * e) * eu + θ * small +
    3 * e * θ * pow_le_one₀ (n := 2) t0.le t1

theorem balanced_mul : (N * C).toSample₂.BalancedAt v θ (2 * τ) (σ * μ) := by
  obtain ⟨X, x, h, s⟩ := exists_even_part n f c nf nc fc a b r r' small t1 p m0 r0 s0 t0 e0
  refine r'.valid.balancedAt_of_le_len fun Z l o w => ?_
  have := n.rank_pos; have := c.rank_pos
  have z : Full (N * C) Z := ⟨⟨r'.valid, l, o⟩, θ, w⟩
  have k := x.le_len f c nf nc fc (.zero r θ) z (fun _ => ⟨p.le, le_rfl⟩) b h
  refine le_of_mul_le_mul_left (a := (1 + τ) * ρ) ?_ (by positivity)
  rw [mul_rank]
  linear_combination k + (1 + τ) * ρ * len_mono_left (x.times c nc).le Z z.within + ρ * σ * μ * N.rank * C.rank *
    (s + r.share_zero (fun _ => le_refl θ) + τ * r'.valid.share_nonneg v (fun _ => θ) Z l.within + 2 * θ * τ * t0)

end RankTwoForms.Lift.Near

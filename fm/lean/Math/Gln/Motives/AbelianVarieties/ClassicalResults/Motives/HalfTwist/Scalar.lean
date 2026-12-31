import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open Matrix NumberField

namespace Scalar
variable {N : ℕ}

theorem rat_mul (x y : SquareMatrix₁₄ N ℚ) : rat ℝ (x * y) = rat ℝ x * rat ℝ y := Matrix.map_mul (f := Rat.castHom ℝ)

theorem centraliser {F : Type} [Field F] [NumberField F] (z : F →ₐ[ℚ] SquareMatrix₁₄ N ℚ) :
    (∀ e, (∀ a, Commute e (z a)) → e ≠ 0 → ∃ (k : ℕ) (p q : Fin k → SquareMatrix₁₄ N ℚ), (∀ i a, Commute (q i) (z a)) ∧ ∑ i, p i * e * q i = 1) ∧
    ∀ c, (∀ d, (∀ a, Commute d (z a)) → Commute c d) → c ∈ Set.range z := by
  let : Module F (Fin N → ℚ) := Module.compHom _
    ((Matrix.toLinAlgEquiv' : SquareMatrix₁₄ N ℚ ≃ₐ[ℚ] Module.End ℚ (Fin N → ℚ)).toAlgHom.comp z).toRingHom
  have hs (a : F) (v : Fin N → ℚ) : a • v = z a *ᵥ v := rfl
  have : IsScalarTower ℚ F (Fin N → ℚ) := ⟨fun q a v => by rw [hs, hs, map_smul, smul_mulVec]⟩
  have : Module.Finite F (Fin N → ℚ) := Module.Finite.of_restrictScalars_finite ℚ F _
  have mext (x y : SquareMatrix₁₄ N ℚ) (h : ∀ v, x *ᵥ v = y *ᵥ v) : x = y := Matrix.toLin'.injective (LinearMap.ext h)
  have mat (f : Module.End F (Fin N → ℚ)) : ∃ d : SquareMatrix₁₄ N ℚ, ∀ v, d *ᵥ v = f v :=
    ⟨LinearMap.toMatrix' (f.restrictScalars ℚ), fun v => by rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl⟩
  choose mat hmat using mat
  have hcomm (f a) : Commute (mat f) (z a) := mext _ _ fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hmat, hmat, ← hs, ← hs, map_smul]
  have lin (e : SquareMatrix₁₄ N ℚ) (he : ∀ a, Commute e (z a)) (a : F) (v) : e *ᵥ (a • v) = a • e *ᵥ v := by
    rw [hs, hs, mulVec_mulVec, mulVec_mulVec, (he a).eq]
  refine ⟨fun e he h0 => ?_, fun c hc => ?_⟩
  · obtain ⟨u, hu⟩ : ∃ u, e *ᵥ u ≠ 0 := by
      by_contra! h
      exact h0 (mext _ _ fun v => by rw [h, zero_mulVec])
    obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one F hu
    let b := Module.finBasis F (Fin N → ℚ)
    refine ⟨_, fun i => mat (l.smulRight (b i)), fun i => mat ((b.coord i).smulRight u), fun i => hcomm _, mext _ _ fun v => ?_⟩
    rw [one_mulVec, sum_mulVec]
    refine .trans (Finset.sum_congr rfl fun i _ => ?_) (b.sum_repr v)
    rw [← mulVec_mulVec, ← mulVec_mulVec, hmat, hmat, LinearMap.smulRight_apply, LinearMap.smulRight_apply, lin e he, map_smul, hl,
      smul_eq_mul, mul_one, b.coord_apply]
  · have he (a) : Commute c (z a) := hc _ fun b => (Commute.all a b).map z
    let f : Module.End F (Fin N → ℚ) := ⟨⟨c.mulVec, mulVec_add c⟩, lin c he⟩
    obtain ⟨a, _, ha⟩ := (Module.End.mem_center_iff (f := f)).1 (Semigroup.mem_center_iff.2 fun g => LinearMap.ext fun v => by
      change g (c *ᵥ v) = c *ᵥ g v
      rw [← hmat, ← hmat, mulVec_mulVec, mulVec_mulVec, (hc _ (hcomm g)).eq])
    exact ⟨a, mext _ _ fun v => (LinearMap.congr_fun ha v).symm⟩

variable {ψ j : SquareMatrix₁₄ N ℝ}

theorem pol_conj (h : Pol ψ j) {g g' : SquareMatrix₁₄ N ℝ} (hg : g * g' = 1) (hψ : gᵀ * ψ = ψ * g') : Pol ψ (g' * j * g) := by
  have hg' : g' * g = 1 := mul_eq_one_comm.1 hg
  have hψ' : g'ᵀ * ψ * g' = ψ := by rw [mul_assoc, ← hψ, ← mul_assoc, ← transpose_mul, hg, transpose_one, one_mul]
  refine ⟨?_, h.alt, ?_, fun a ha => ?_⟩
  · calc _ = g' * (j * (g * g') * j) * g := by simp only [mul_assoc]
      _ = _ := by rw [hg, mul_one, h.sq, mul_neg, mul_one, neg_mul, hg']
  · calc _ = gᵀ * (jᵀ * (g'ᵀ * ψ * g') * j) * g := by simp only [mul_assoc, transpose_mul]
      _ = _ := by rw [hψ', h.inv, hψ, mul_assoc, hg', mul_one]
  · have := h.pos (g *ᵥ a) fun e => ha (by rw [← one_mulVec a, ← hg', ← mulVec_mulVec, e, mulVec_zero])
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec _ ψ g', ← hψ, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
    exact this

theorem cayley {ι : Type} (W : ι → SquareMatrix₁₄ N ℝ) (h : Pol ψ j) (hj : ∀ a, Commute j (W a)) {C Z : SquareMatrix₁₄ N ℝ}
    (hC : ∀ j₁, Pol ψ j₁ → (∀ a, Commute j₁ (W a)) → Commute (j₁ * j) C) (hZ : ∀ a, Commute Z (W a)) (hZj : j * Z = -(Z * j))
    (hZψ : Zᵀ * ψ = -(ψ * Z)) : Commute Z C := by
  have key (s : ℝ) (hs : s ∈ Set.Ioi (0 : ℝ) \ spectrum ℝ Z) : s ^ 2 • (Z * C - C * Z) + (Z * C * Z * Z - Z * Z * C * Z) = 0 := by
    have hu := spectrum.notMem_iff.1 hs.2
    rw [Algebra.algebraMap_eq_smul_one] at hu
    obtain ⟨u', h1, h2⟩ := isUnit_iff_exists.1 hu
    have exp : (s • 1 + Z) * (s • 1 + Z) * C * ((s • 1 - Z) * (s • 1 - Z)) - (s • 1 - Z) * (s • 1 - Z) * C * ((s • 1 + Z) * (s • 1 + Z)) =
        (4 * s) • (s ^ 2 • (Z * C - C * Z) + (Z * C * Z * Z - Z * Z * C * Z)) := by
      simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc]
      module
    have ju : j * (s • 1 - Z) = (s • 1 + Z) * j := by simp [mul_sub, add_mul, hZj]
    have uv : (s • 1 - Z) * (s • 1 + Z) = (s • 1 + Z) * (s • 1 - Z) := by
      simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      module
    have uψ : (s • 1 - Z)ᵀ * ψ = ψ * (s • 1 + Z) := by simp [sub_mul, mul_add, hZψ]
    have vψ : (s • 1 + Z)ᵀ * ψ = ψ * (s • 1 - Z) := by simp [add_mul, hZψ, sub_eq_add_neg, mul_add]
    have uW (a) : Commute (s • 1 - Z) (W a) := ((Commute.one_left _).smul_left s).sub_left (hZ a)
    have vW (a) : Commute (s • 1 + Z) (W a) := ((Commute.one_left _).smul_left s).add_left (hZ a)
    generalize s • 1 - Z = u at *
    generalize s • 1 + Z = v at *
    have u'W (a) : Commute u' (W a) := Commute.units_inv_left (u := ⟨u, u', h1, h2⟩) (uW a)
    obtain ⟨v', hv'⟩ : ∃ v', v' = -(j * u' * j) := ⟨_, rfl⟩
    have v'W (a) : Commute v' (W a) := hv' ▸ (((hj a).mul_left (u'W a)).mul_left (hj a)).neg_left
    have jv : j * v' = u' * j := by rw [hv', mul_neg, ← mul_assoc, ← mul_assoc, h.sq]; simp
    have h3 : v * v' = 1 := by
      rw [hv', mul_neg, ← mul_assoc, ← mul_assoc, ← ju, mul_assoc j, h1, mul_one, h.sq, neg_neg]
    have h4 : v' * v = 1 := mul_eq_one_comm.1 h3
    have gu : v * u' * u = v := by rw [mul_assoc, h2, mul_one]
    have ug : u * (v * u') = v := by rw [← mul_assoc, uv, mul_assoc, h1, mul_one]
    have gg : u * v' * (v * u') = 1 := by rw [mul_assoc, ← mul_assoc v', h4, one_mul, h1]
    have gψ : (u * v')ᵀ * ψ = ψ * (v * u') := by
      rw [transpose_mul, mul_assoc, uψ]
      conv_lhs => rw [← ug, ← mul_assoc ψ, ← vψ, ← mul_assoc v'ᵀ, ← mul_assoc v'ᵀ, ← transpose_mul, h3, transpose_one, one_mul]
    have jg : j * (u * v') = v * u' * j := by rw [← mul_assoc, ju, mul_assoc, jv, mul_assoc]
    have hc := hC _ (pol_conj h gg gψ) fun a => (((vW a).mul_left (u'W a)).mul_left (hj a)).mul_left ((uW a).mul_left (v'W a))
    rw [mul_assoc _ j, jg] at hc
    generalize v * u' = g at *
    rw [mul_assoc, mul_assoc, h.sq, mul_neg, mul_one, mul_neg, Commute.neg_left_iff] at hc
    have e1 : u * u * (g * g) = v * v := by rw [mul_assoc, ← mul_assoc u g, ug, ← mul_assoc, uv, mul_assoc, ug]
    have e2 : g * g * (u * u) = v * v := by rw [mul_assoc, ← mul_assoc g u, gu, ← uv, ← mul_assoc, gu]
    have : v * v * C * (u * u) = u * u * C * (v * v) := by
      conv_lhs => rw [← e1, mul_assoc (u * u), hc.eq, ← mul_assoc (u * u), mul_assoc _ (g * g), e2]
    rw [this, sub_self] at exp
    exact (smul_eq_zero.1 exp.symm).resolve_left (mul_pos four_pos hs.1).ne'
  obtain ⟨s, hs, t, ht, hst⟩ := ((Set.Ioi_infinite (0 : ℝ)).sdiff (Matrix.finite_spectrum Z)).nontrivial
  have : (s ^ 2 - t ^ 2) • (Z * C - C * Z) = 0 := by
    rw [sub_smul, eq_neg_of_add_eq_zero_left (key s hs), eq_neg_of_add_eq_zero_left (key t ht), sub_self]
  refine sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left fun e => hst ?_)
  exact (pow_left_inj₀ (le_of_lt hs.1) (le_of_lt ht.1) two_ne_zero).1 (sub_eq_zero.1 e)

theorem pol_unit (h : Pol ψ j) : IsUnit ψ := by
  refine mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero ψ.mulVecLin).2 fun a ha => ?_)
  by_contra h0
  have := h.pos a h0
  rw [dotProduct_mulVec, ← mulVec_transpose, h.alt, neg_mulVec, show ψ *ᵥ a = 0 from ha] at this
  simp at this

theorem half_commute {x C : SquareMatrix₁₄ N ℝ} (h : Commute (x + x) C) : Commute x C := by
  have := h.smul_left (2⁻¹ : ℝ)
  rwa [show (2⁻¹ : ℝ) • (x + x) = x by module] at this
end Scalar
open Scalar

theorem stScalar : StScalar := by
  intro F _ _ _ N z ψ j c H hd hj
  obtain ⟨simple, centre⟩ := centraliser z
  have up {x y : SquareMatrix₁₄ N ℚ} (h : Commute x y) : Commute (rat ℝ x) (rat ℝ y) := by rw [Commute, SemiconjBy, ← rat_mul, ← rat_mul, h.eq]
  have zz (a b) : Commute (z a) (z b) := (Commute.all a b).map z
  have cz (a) : Commute c (z a) := hd _ (zz a) (H.comm a)
  have adj (a) : (rat ℝ (z a))ᵀ * rat ℝ ψ = rat ℝ ψ * rat ℝ (z (IsCMField.complexConj F a)) := by
    rw [← rat_mul, ← H.adj, rat_mul]; rfl
  obtain ⟨α, α0, hα⟩ : ∃ α : F, α ≠ 0 ∧ IsCMField.complexConj F α = -α := by
    obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 (IsCMField.complexConj_ne_one F)
    exact ⟨IsCMField.complexConj F a - a, sub_ne_zero.2 ha, by simp⟩
  have hu := pol_unit H.pol
  have jψ : jᵀ * rat ℝ ψ = -(rat ℝ ψ * j) := by
    conv_rhs => rw [← H.pol.inv, mul_assoc, H.pol.sq, mul_neg, mul_one, neg_neg]
  have cay := fun Z => cayley (fun a => rat ℝ (z a)) H.pol H.comm (C := rat ℝ c) (Z := Z) fun j₁ a b => hj j₁ ⟨a, b⟩
  have minus (x : SquareMatrix₁₄ N ℝ) (hx : ∀ a, Commute x (rat ℝ (z a))) (hxj : j * x = -(x * j)) : Commute x (rat ℝ c) := by
    obtain ⟨y, hy⟩ : ∃ y, xᵀ * rat ℝ ψ = rat ℝ ψ * y := by
      obtain ⟨ψ', h1⟩ := hu.exists_right_inv
      exact ⟨ψ' * (xᵀ * rat ℝ ψ), by rw [← mul_assoc, h1, one_mul]⟩
    have hy' : yᵀ * rat ℝ ψ = rat ℝ ψ * x := by
      have := congrArg transpose hy
      rw [transpose_mul, transpose_mul, transpose_transpose, H.pol.alt, neg_mul, mul_neg, neg_inj] at this
      exact this.symm
    have yz (a) : Commute y (rat ℝ (z a)) := by
      obtain ⟨b, rfl⟩ := (IsCMField.complexConj F).surjective a
      refine hu.mul_left_cancel ?_
      rw [← mul_assoc, ← hy, mul_assoc, ← adj, ← mul_assoc, ← mul_assoc, ← adj, mul_assoc _ _ y, ← hy, ← mul_assoc,
        ← transpose_mul, ← transpose_mul, (hx b).eq]
    have yj : j * y = -(y * j) := by
      refine hu.mul_left_cancel ?_
      have := congrArg (fun t => tᵀ * rat ℝ ψ) hxj
      simp only [transpose_mul, transpose_neg, neg_mul, mul_assoc, jψ, hy, mul_neg, neg_inj] at this
      rw [← mul_assoc, hy, ← mul_assoc, jψ, neg_mul] at this
      rw [mul_neg, ← mul_assoc, ← mul_assoc, this, neg_neg]
    have c1 : Commute (x - y) (rat ℝ c) := cay _ (fun a => (hx a).sub_left (yz a))
      (by rw [mul_sub, sub_mul, hxj, yj]; abel) (by rw [transpose_sub, sub_mul, mul_sub, hy, hy']; abel)
    have c2 : Commute (rat ℝ (z α) * (x + y)) (rat ℝ c) := by
      refine cay _ (fun a => (up (zz α a)).mul_left ((hx a).add_left (yz a))) ?_ ?_
      · rw [← mul_assoc, (H.comm α).eq, mul_assoc, mul_assoc, ← mul_neg, mul_add j, add_mul, hxj, yj, neg_add]
      · rw [transpose_mul, mul_assoc, adj, hα, map_neg, show rat ℝ (-z α) = -rat ℝ (z α) by ext i k; simp, ← mul_assoc,
          transpose_add, add_mul xᵀ, hy, hy', ← mul_add, mul_neg, mul_assoc, add_comm y, ((hx α).add_left (yz α)).eq]
    have c3 := (up (cz α⁻¹).symm).mul_left c2
    rw [← mul_assoc, ← rat_mul, ← map_mul, inv_mul_cancel₀ α0, map_one,
      show rat ℝ (1 : SquareMatrix₁₄ N ℚ) = 1 from Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mul] at c3
    refine half_commute ?_
    convert c1.add_left c3 using 1
    abel
  have jj (x : SquareMatrix₁₄ N ℝ) : j * (j * x) = -x := by rw [← mul_assoc, H.pol.sq, neg_mul, one_mul]
  have odd (y : SquareMatrix₁₄ N ℝ) : j * (y + j * y * j) = -((y + j * y * j) * j) := by
    simp only [mul_add, add_mul, mul_assoc, jj, H.pol.sq, mul_neg, mul_one]; abel
  have ideal (x : SquareMatrix₁₄ N ℝ) (hx : ∀ a, Commute x (rat ℝ (z a))) (hxj : j * x = -(x * j)) (y : SquareMatrix₁₄ N ℝ)
      (hy : ∀ a, Commute y (rat ℝ (z a))) : Commute (y * x) (rat ℝ c) := by
    have w (a) := ((H.comm a).mul_left (hy a)).mul_left (H.comm a)
    have c1 := (minus _ (fun a => (hy a).add_left (w a)) (odd y)).mul_left (minus x hx hxj)
    have c2 := minus ((y - j * y * j) * x) (fun a => ((hy a).sub_left (w a)).mul_left (hx a)) (by
      rw [mul_assoc _ x j, ← mul_neg, ← hxj]
      simp only [mul_sub, sub_mul, mul_assoc, jj, mul_neg]; abel)
    refine half_commute ?_
    convert c1.add_left c2 using 1
    simp only [add_mul, sub_mul]; abel
  refine centre c fun d hdz => ?_
  by_contra hne
  obtain ⟨k, p, q, hq, hpq⟩ := simple (c * d - d * c) (fun a => ((cz a).mul_left (hdz a)).sub_left ((hdz a).mul_left (cz a)))
    (sub_ne_zero.2 hne)
  refine hne (hd d hdz ?_)
  have hx (a) : Commute (rat ℝ d + j * rat ℝ d * j) (rat ℝ (z a)) :=
    (up (hdz a)).add_left (((H.comm a).mul_left (up (hdz a))).mul_left (H.comm a))
  have x0 : rat ℝ d + j * rat ℝ d * j = 0 := by
    have id := ideal _ hx (odd _)
    generalize rat ℝ d + j * rat ℝ d * j = x at id
    have e := congrArg (fun t => (Rat.castHom ℝ).mapMatrix t * x) hpq
    simp only [map_sum, map_mul, map_sub, map_one, one_mul, Finset.sum_mul] at e
    rw [← e]
    refine Finset.sum_eq_zero fun i _ => ?_
    change rat ℝ (p i) * (rat ℝ c * rat ℝ d - rat ℝ d * rat ℝ c) * rat ℝ (q i) * x = 0
    have a1 := (id _ fun a => up (hq i a)).eq
    have a2 := (id _ fun a => (up (hdz a)).mul_left (up (hq i a))).eq
    simp only [mul_assoc, sub_mul] at a1 a2 ⊢
    rw [← a2, a1, sub_self, mul_zero]
  have := congrArg (j * ·) x0
  simp only [mul_add, mul_assoc, jj, mul_zero] at this
  exact add_neg_eq_zero.1 this

end AbelianMotives.ClassicalResults₂.HalfTwist₂

import Gln.GaussianModel.SteinbergForms.Legs.Congruences.Product

noncomputable section

namespace SteinbergForms.Legs.Congr
open Abelian MvPowerSeries Topology
open Filter hiding Germ
open Heights (large large_iff)
open scoped NNReal

variable {V ι α : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [DecidableEq ι] {P : QPlace} {L : Germ ι ι Qbar} {D : ℕ} {w : ι → ℝ} {w₀ κ : ℝ}

def Flat (D : ℕ) (L : Germ ι ι Qbar) : Prop := ∀ i, L i - X i ∈ deep ι Qbar D

theorem Flat.conj (h : Flat D L) {A : Matrix ι ι Qbar} (u : IsUnit A.det) : Flat D ((Germ.ofMatrix A⁻¹).comp (L.comp (.ofMatrix A))) := fun i => by
  rw [show X i = (Germ.ofMatrix A⁻¹).comp (.ofMatrix A) i by simp only [Germ.ofMatrix_comp, A.nonsing_inv_mul u, Germ.ofMatrix_one]; rfl]
  simp only [Germ.ofMatrix_comp_apply, ← Finset.sum_sub_distrib, ← smul_sub]
  exact sum_mem fun j _ => Submodule.smul_of_tower_mem _ _ (by simpa using (Germ.ofMatrix A).pull_deep (h j))

omit [Fintype ι] in
theorem Flat.adapted (h : Flat D L) (z : 0 ≤ w₀) (a : ∀ i, w₀ ≤ w i) (b : ∀ i, w i ≤ D * w₀) : Adapted w L := fun i d l => by
  have n : d ≠ .single i 1 := fun e => by simp [e, Finsupp.weight_single] at l
  simpa [coeff_X, n] using mem_deep.1 (h i) d (Nat.cast_lt.1 (lt_of_mul_lt_mul_right ((degree_le_weight a d).trans_lt (l.trans_le (b i))) z))

theorem Flat.maps (h : Flat D L) (two : 2 ≤ D) (l : IsLog P.v L) (z : 0 ≤ κ) (a : ∀ i, 2 * w₀ ≤ w i) (b : ∀ i, w i ≤ D * w₀) (big : 1 ≤ κ * w₀ * P.p) :
    Maps P.v (disc (P.v P.p) κ w) (disc (P.v P.p) κ w) L := fun i => IsBoundedOnPolydisc.of_sub (g := X i) (h' := .X i) fun d => by
  obtain k | k := lt_or_ge d.degree D
  · simp only [mem_deep.1 (h i) d k, map_zero, zero_mul, zero_le]
  obtain ⟨j, n⟩ := Finsupp.ne_iff.1 fun e : d = 0 => by simp [e] at k; omega
  have I : P.v (coeff d (L i - X i)) * P.v (d j) ≤ 1 := by
    obtain ⟨d, rfl⟩ := le_iff_exists_add'.1 (Finsupp.single_le_iff (i := j) (x := 1) (f := d).2 (Nat.pos_of_ne_zero n))
    have := ((l.le (Tower.jacobian_eq_one (fun i => deep_anti two (h i)) ▸ IsIntegralGeneralLinear.one.le i) j).sub ((IsBoundedOnPolydisc.X i).pderiv j)).coeff_le d
    rw [← map_sub, coeff_pderiv] at this
    simpa using this
  obtain ⟨e, m, nd, E⟩ := Nat.exists_eq_pow_mul_and_not_dvd n _ P.prime.ne_one
  have le : (P.p * e : ℝ) ≤ d.degree := by
    exact_mod_cast ((Nat.mul_le_pow P.prime.ne_one e).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero n) ⟨m, E⟩)).trans (Finsupp.le_degree j d)
  rw [E, Nat.cast_mul, map_mul, P.v_natCast_eq.2 (P.prime.coprime_iff_not_dvd.2 nd).symm, mul_one, Nat.cast_pow, map_pow] at I
  refine le_trans ?_ (mul_le_of_le_one_left' I)
  rw [mul_assoc, rad_disc P.v_p_pos, disc, ← NNReal.rpow_natCast, ← NNReal.rpow_add P.v_p_pos.ne']
  have p : 0 ≤ κ * w₀ := (pos_of_mul_pos_left (one_pos.trans_le big) P.p.cast_nonneg).le
  exact mul_le_mul' le_rfl (rpow_le (by linear_combination (e : ℝ) * big + κ * w₀ * le + κ * b i + κ * w₀ * (Nat.cast_le (α := ℝ)).2 k + κ * degree_le_weight a d))

omit [DecidableEq ι] in
theorem exists_ratio (x : Problem V ι α) : ∃ w₀ > 0, ∃ D : ℕ, 2 ≤ D ∧ (∀ i, 2 * w₀ ≤ x.weight i) ∧ ∀ i, x.weight i ≤ D * w₀ := by
  obtain ⟨w, a, p⟩ := ((eventually_all.2 fun i => near_lt (f := (2 * ·)) (a := 0) (b := x.weight i) (by simpa using x.weight_pos i)).and self_mem_nhdsWithin).exists
  obtain ⟨D, t, b⟩ := ((eventually_ge_atTop 2).and (eventually_all.2 fun i => (tendsto_natCast_atTop_atTop.atTop_mul_const p).eventually_ge_atTop (x.weight i))).exists
  exact ⟨w, p, D, t, fun i => (a i).le, b⟩

theorem eventually_mem (z : Qbar) : ∀ᶠ P in large, z ∈ P.ring := large_iff.2 (QPlace.eventually_mem_ring z)

theorem eventually_flat (x : Problem V ι α) (two : 2 ≤ D) :
    ∀ᶠ P in large, ∀ X : Abelian.Model x.A x.Λ P, ∃ η : Germ ι ι P.ring, IsUnit (jacobian η) ∧ Flat D (X.log.comp (η.map P.ring.subtype)) := by
  obtain ⟨r, b, -⟩ := Torus.exists_basis_Θ x.ample.posDef x.ample.even
  obtain ⟨E, mE, o⟩ : ∃ E ∈ x.A.Θ x.Λ x.H, constantCoeff (E 0) = 1 :=
    let ⟨E, m, n⟩ := Torus.exists_Θ_unit x.ample.posDef x.ample.even {0}; ⟨_, Submodule.smul_mem _ _ m, inv_mul_cancel₀ (n 0 (by simp))⟩
  choose F mF z j using fun i => x.ample.Θ_exists_jet 0 fun j => coeff (.single j 1) (X i : MvPowerSeries ι Qbar)
  let y : Germ ι ι Qbar := ⟨fun i => F i 0 * (E 0)⁻¹, by simp [z]⟩
  have lin {R : Type} [CommRing R] {f : MvPowerSeries ι R} (z : constantCoeff f = 0) (g i) : coeff (.single i 1) (f * g) = constantCoeff g * coeff (.single i 1) f := by
    rw [← constantCoeff_pderiv, ← constantCoeff_pderiv]; simp [z]
  have jy : jacobian y = 1 := by rw [← Germ.jacobian_id]; ext i k; exact (lin (z i) _ _).trans (by simp [o, j, Germ.jacobian_apply, -Germ.jacobian_id])
  filter_upwards [large_iff.2 (Model.eventually_basis x.ample b), eventually_all.2 fun k => eventually_mem (b.repr ⟨E, mE⟩ k),
    eventually_all.2 fun i => eventually_all.2 fun k => eventually_mem (b.repr ⟨_, mF i⟩ k),
    eventually_all.2 fun k => eventually_all.2 fun i => eventually_mem (coeff (.single i 1) ((b k).1 0 * (E 0)⁻¹)),
    eventually_all.2 fun i => (Finsupp.finite_of_degree_le D).eventually_all.2 fun d _ => eventually_mem (coeff d (y i))] with P B rE rF rb ry X
  obtain ⟨f, R⟩ := B X
  have J (k) : ((f k).1 0).map P.ring.subtype = X.triv x.H 0 * X.log.pull ((b k).1 0) := R k 0 (by simp)
  have H (G) (h : ∀ k, b.repr G k ∈ P.ring) : ∃ g : MvPowerSeries ι P.ring, g.map P.ring.subtype = X.triv x.H 0 * X.log.pull (G.1 0) :=
    ⟨∑ k, C ⟨_, h k⟩ * (f k).1 0, by
      conv_rhs => rw [← b.sum_repr G]
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, map_sum, map_mul, J, Finset.mul_sum, smul_eq_C_mul, Germ.pull_C, map_C,
        mul_left_comm (X.triv _ _)]; rfl⟩
  obtain ⟨e, he⟩ := H _ rE
  choose g hg using fun i => H _ (rF i)
  obtain ⟨w, hw⟩ := (isUnit_iff_constantCoeff (φ := e).2 (by
    obtain ⟨u, k⟩ := X.triv_unit x.H 0
    exact ⟨u, Subtype.ext (by simpa [k, o] using congr(constantCoeff $he).symm)⟩)).exists_right_inv
  have div {g G} (h : g.map P.ring.subtype = X.triv x.H 0 * X.log.pull G) : (g * w : MvPowerSeries ι P.ring).map P.ring.subtype = X.log.pull (G * (E 0)⁻¹) := by
    have a := congr(map P.ring.subtype $hw)
    have b := congr(X.log.pull $(MvPowerSeries.mul_inv_cancel (E 0) (by simp [o])))
    simp only [map_mul, map_one, he, h] at a b ⊢
    linear_combination X.log.pull G * (X.log.pull (E 0)⁻¹ * a - X.triv x.H 0 * w.map P.ring.subtype * b)
  obtain ⟨τ, hτ⟩ : ∃ τ : Germ ι ι P.ring, τ.map P.ring.subtype = y.comp X.log :=
    ⟨⟨fun i => g i * w, fun i => Subtype.ext (congr(constantCoeff $(div (hg i))).trans ((y.comp X.log).const i))⟩, Germ.ext fun i => div (hg i)⟩
  have jτ (i k) : jacobian τ i k = coeff (.single k 1) (X.log i) := by simpa [jy, Germ.jacobian_apply X.log] using congr(jacobian $hτ i k)
  have u : IsUnit (jacobian τ) := by
    let D : X.Θ x.H →ₗ[P.ring] ι → P.ring := .pi fun i => coeff (.single i 1) ∘ₗ .mulRight _ w ∘ₗ .proj 0 ∘ₗ (X.Θ x.H).subtype
    have all : ⊤ ≤ (jacobian τ).vecMulLinear.range.comap D := f.span_eq ▸ Submodule.span_le.2 (Set.range_subset_iff.2 fun k =>
      ⟨fun i => ⟨_, rb k i⟩, funext fun i => Subtype.ext (Eq.trans (by
        rw [← constantCoeff_pderiv, pderiv_pull]
        simp only [map_sum, map_mul constantCoeff, Germ.constantCoeff_pull, constantCoeff_pderiv]
        simp [Matrix.vecMul, dotProduct, jτ]) congr(coeff (.single i 1) $(div (J k))).symm)⟩)
    choose s m z c using X.exists_coords x.ample 0
    choose A eA using fun i => all (x := ⟨_, m i⟩) trivial
    refine .of_mul_eq_one_right (constantCoeff e • .of A) ?_
    ext1 i k
    rw [smul_mul_assoc, Matrix.smul_apply, show (Matrix.of A * jacobian τ) i k = _ from (congrFun (eA i) k).trans (lin (z i) w k), smul_eq_mul, ← mul_assoc, ← map_mul, hw, c]; simp [Matrix.one_apply]
  obtain ⟨T, hT⟩ : ∃ T : Germ ι ι P.ring, ∀ i d, d.degree ≤ D → (coeff d (T i)).1 = coeff d (y i) := by
    choose! T e using fun i d h => (⟨⟨_, ry i d h⟩, rfl⟩ : ∃ z : P.ring, z = coeff d (y i))
    exact ⟨⟨T, fun i => Subtype.ext ((e i 0 (by simp)).trans (y.const i))⟩, e⟩
  have jT : jacobian T = 1 := by ext i k; exact ((hT i _ (by simp; omega)).trans congr($jy i k)).trans (by simp [Matrix.one_apply, apply_ite Subtype.val])
  refine ⟨τ.inv.comp T, by simpa [jT] using Germ.isUnit_inv u, Germ.sub_mem_of_comp (z := y) (y := .id) (jy ▸ isUnit_one) fun i => ?_⟩
  rw [← Germ.comp_assoc, ← hτ, ← Germ.map_comp, ← Germ.comp_assoc, Germ.comp_inv u, Germ.id_comp, Germ.comp_id]
  exact mem_deep.2 fun d h => sub_eq_zero.2 (hT i d h.le)

theorem isAut_map {η : Germ ι ι P.ring} (u : IsUnit (jacobian η)) : IsAut P.v (η.map P.ring.subtype) :=
  ⟨fun _ => le_map _, det_map P.ring.subtype η ▸ P.isUnit_iff.1 ((Matrix.isUnit_iff_isUnit_det _).1 u)⟩

theorem eventually_frame (x : Problem V ι α) : ∀ᶠ P in large, IsIntegralGeneralLinear P.v x.frame ∧ ∀ i j, x.frame i j ∈ P.ring := by
  filter_upwards [Heights.eventually_v_eq (isUnit_frame x).ne_zero, eventually_all.2 fun i => eventually_all.2 fun j => eventually_mem (x.frame i j)] with P a b
  exact ⟨⟨fun i j => P.v_le ⟨_, b i j⟩, a⟩, b⟩

end SteinbergForms.Legs.Congr

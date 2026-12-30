import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.HoweMoore.SecondMoment
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Places.Commuting
import Mathlib.LinearAlgebra.Vandermonde

namespace SteinbergForms

open NumberField Filter Topology Matrix MeasureTheory Howe
open GaussianFoundations.Ideles (Place realIdele inorm_realIdele eventually_norm_nat)
open IsLattice (Periodic prob)
open scoped MatrixGroups Pointwise

variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B]

theorem commute_central (z : FullAdeleRingˣ) (g : (Full B)ˣ) : Commute (central z) g := Units.ext (Algebra.commutes ..)

theorem Full.cocompact_central : ∃ C : Set (Full B)ˣ, IsCompact C ∧ ∀ g, ∃ z δ, Alg.unitOf FullAdeleRing δ * (g * central z) ∈ C := by
  refine cocompact_units.imp fun C h => ⟨h.1, fun g => ⟨Units.map (Away.proj ∅).toMonoidHom (realIdele F ((modulus g).log / n)), h.2 _ ?_⟩⟩
  have e z : Away.idele (Units.map (Away.proj (K := F) ∅).toMonoidHom z) = z := Units.ext (by simp [Away.val_idele, FullAdeleRing.idem])
  rw [map_mul, modulus_central_eq, e, inorm_realIdele, ← Real.exp_nat_mul, mul_neg, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 n_ne_zero), Real.exp_neg,
    Real.exp_log (modulus_pos g), mul_inv_cancel₀ (modulus_pos g).ne']

namespace Howe
variable {U : Set (Full B)ˣ}

def near (U : Set (Full B)ˣ) (g h : (Full B)ˣ) : Set (NormOneGroup B FullAdeleRing) := {x | ∃ δ, unitReducedNorm (g⁻¹ * Alg.unitOf FullAdeleRing δ * h) = 1 ∧ g⁻¹ * Alg.unitOf FullAdeleRing δ * (x.1 * h) ∈ U}

theorem isOpen_near (o : IsOpen U) (g h) : IsOpen (near U g h) := by
  rw [near, Set.ofPred_exists]
  exact isOpen_iUnion fun δ => isOpen_const.and (o.preimage (by fun_prop))

theorem periodic_near (g h) : Periodic (NormOneGroup.of FullAdeleRing) (· ∈ near U g h) := by
  have k γ x : x ∈ near U g h → NormOneGroup.of FullAdeleRing γ * x ∈ near U g h := fun ⟨δ, a, b⟩ =>
    ⟨δ * γ.1⁻¹, by simpa [show unitReducedNorm (Alg.unitOf FullAdeleRing γ.1) = 1 from G.unitReducedNorm_eq_one (NormOneGroup.of FullAdeleRing γ)] using a, by simpa [mul_assoc] using b⟩
  exact fun γ x => propext ⟨fun h => by simpa using k γ⁻¹ _ h, k γ x⟩

theorem exists_le_near (o : IsOpen U) (one : 1 ∈ U) : ∃ c > 0, ∀ g h, h * g⁻¹ ∈ Tilde B FullAdeleRing → c ≤ (prob (NormOneGroup.of FullAdeleRing)).real (near U g h) := by
  obtain ⟨C, c, red⟩ := Full.cocompact_central (B := B)
  obtain ⟨K, k, co⟩ := IsLattice.cocompact (d := NormOneGroup.of (B := B) FullAdeleRing)
  have (y : NormOneGroup B FullAdeleRing) : ∀ᶠ x in 𝓝 y, ∀ g ∈ C, g⁻¹ * (x * y⁻¹).1 * g ∈ U :=
    c.eventually_forall_of_forall_eventually fun g _ => ContinuousAt.eventually_mem (by fun_prop) (o.mem_nhds (by simpa))
  obtain ⟨T, -, sub⟩ := k.elim_nhds_subcover _ fun y _ => this y
  refine ⟨(T.card + 1)⁻¹, by positivity, fun g h mem => ?_⟩
  obtain ⟨δ', w, e⟩ := mem_Gt.1 mem
  obtain rfl := mul_eq_of_eq_mul_inv e
  obtain ⟨z, δ, mem⟩ := red g
  let η := Alg.unitOf FullAdeleRing (δ * δ'⁻¹)
  let a y := G.conj η⁻¹ (y⁻¹ * (G.conj (Alg.unitOf FullAdeleRing δ) w)⁻¹)
  have cover x : ∃ y ∈ T, x * a y ∈ near U g (Alg.unitOf FullAdeleRing δ' * w * g) := by
    obtain ⟨γ, p⟩ := co (G.conj η x)
    obtain ⟨y, t, p⟩ := Set.mem_iUnion₂.1 (sub p)
    refine ⟨y, t, δ⁻¹ * γ * δ * δ'⁻¹, by simp [show unitReducedNorm (Alg.unitOf FullAdeleRing γ.1) = 1 from G.unitReducedNorm_eq_one (NormOneGroup.of FullAdeleRing γ), mul_assoc], ?_⟩
    convert p _ mem using 1
    refine ((commute_central z _).inv_mul_cancel.symm).trans ?_
    simp only [a, η, Subgroup.coe_mul, G.val_conj, Subgroup.coe_inv, Γ.val_normOneGroup_of]
    simp [mul_assoc]
  have meas := (isOpen_near o g (Alg.unitOf FullAdeleRing δ' * w * g)).measurableSet
  have per := periodic_indicator (periodic_near (U := U) g (Alg.unitOf FullAdeleRing δ' * w * g))
  generalize near U g _ = Z at *
  have i y := ((bdd_indicator meas).comp (measurable_mul_const (a y))).integrable (μ := prob (NormOneGroup.of FullAdeleRing))
  have := integral_mono (integrable_const 1) (integrable_finsetSum T fun y _ => i y) fun x => by
    obtain ⟨y, t, p⟩ := cover x
    exact (Set.indicator_of_mem p 1).ge.trans
      (Finset.single_le_sum (f := fun y => Z.indicator (1 : NormOneGroup B FullAdeleRing → ℝ) (x * a y)) (fun _ _ => Set.indicator_apply_nonneg fun _ => zero_le_one) t)
  rw [integral_finsetSum T fun y _ => i y, Finset.sum_congr rfl fun y _ => per.integral_mul_right (a y)] at this
  rw [integral_indicator_one meas, integral_const, probReal_univ, one_smul, Finset.sum_const, nsmul_eq_mul] at this
  rw [inv_le_iff_one_le_mul₀ (Nat.cast_add_one_pos _)]
  linarith [measureReal_nonneg (μ := prob (NormOneGroup.of FullAdeleRing)) (s := Z)]

end Howe

theorem eventually_neighbour {U : Set (Full B)ˣ} (h : U ∈ 𝓝 1) : ∀ᶠ v : Place F in cofinite,
    ∀ (p : ℕ) [Fact p.Prime] (s : Split B FullAdeleRing ℚ_[p]), s.IsAt v → s.Integral → ∀ a : GL (Fin n) ℚ_[p], a.1 = diagonal (Pi.mulSingle 0 (p : ℚ_[p])) →
    ∀ g g', g * s.gl a * g'⁻¹ ∈ Tilde B FullAdeleRing → ∀ (A : Type) [Field A] (φ : ℤ_[p] →+* A) (e : Fin n → A), e ≠ 0 →
    ∃ k : SL(n, ℤ_[p]), ∑ j, φ (k⁻¹.1 0 j) * e j ≠ 0 ∧
      ∃ δ, g'⁻¹ * Alg.unitOf FullAdeleRing δ * (g * s.gl (k.map PadicInt.Coe.ringHom).toGL * s.gl a) ∈ U := by
  obtain ⟨V, o, one, mul⟩ : ∃ V, IsOpen V ∧ 1 ∈ V ∧ ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, ∀ d ∈ V, a * b * c * d ∈ U := by
    obtain ⟨V, h, k⟩ := exists_nhds_one_split4 h
    obtain ⟨W, s, o, h⟩ := mem_nhds_iff.1 h
    exact ⟨W, o, h, fun _ a _ b _ c _ d => k (s a) (s b) (s c) (s d)⟩
  obtain ⟨L, ne, sub⟩ := exists_level_subset (o.mem_nhds one)
  obtain ⟨c, pos, large⟩ := exists_le_near (U := V ∩ V⁻¹ ∩ (·.1 - 1) ⁻¹' Adelic.multiples B ∅ 1)
    ((o.inter o.inv).inter ((Addr.isOpen_multiples one_ne_zero).preimage (by fun_prop))) (by simpa)
  obtain ⟨N, main⟩ := exists_moments (NormOneGroup.of (B := B) FullAdeleRing) pos
  filter_upwards [eventually_norm_nat F ne, eventually_norm_sub_nat N] with v hL hN p _ s at_ int a ha g g' mem A _ φ e he
  have norm r : ‖s.val r‖ = ‖Away.fin v at_.notMem r‖ := at_ r
  replace hN (a) (u : a < N) (b) (w : b < N) (k : a ≠ b) : ‖(a - b : ℚ_[p])‖ = 1 := by simpa only [map_sub, map_natCast, hN a u b w k] using norm (a - b)
  let κ := s.gl.comp (Matrix.SpecialLinearGroup.toGL.comp ofInt)
  have small k : κ k ∈ V := sub (int.sl_mem_level (m := ofInt k) (fun i j => (k.1 i j).2) (by simpa only [map_natCast, hL] using norm L))
  let P := (DirectFactor.ofEquiv (.symm ⟨G.conj (g * s.gl a), G.continuous_conj continuous_const continuous_id,
    G.continuous_conj (h := fun _ => (g * s.gl a)⁻¹) continuous_const continuous_id⟩)).trans s.directFactor
  have incl (x : NormOneGroup B FullAdeleRing) k : (x * P.incl k).1 * (g * s.gl a) = x * (g * s.gl a) * s.gl k.toGL :=
    show x.1 * (g * s.gl a * s.gl k.toGL * (g * s.gl a)⁻¹) * _ = _ by simp [mul_assoc]
  obtain ⟨x, ⟨δ, det, ⟨-, inv⟩, bd⟩, t, good⟩ := main p P (near (V * Set.range κ) g' (g * s.gl a)) _ hN (isOpen_near o.mul_right ..).measurableSet
    (periodic_near _ _) (by
      rintro k x ⟨δ, d, u, h, _, ⟨k', rfl⟩, e⟩
      exact ⟨δ, d, u, h, _, ⟨k' * k, rfl⟩, by rw [incl]; simp only [map_mul, ← mul_assoc, e]; rfl⟩)
    ((large _ _ mem).trans (measureReal_mono fun x ⟨δ, d, h⟩ => ⟨δ, d, _, h.1.1, 1, ⟨1, map_one κ⟩, mul_one _⟩)) (large g g (by simp))
  obtain ⟨u, hu⟩ : ∃ u, u = g⁻¹ * Alg.unitOf FullAdeleRing δ * (x.1 * g) := ⟨_, rfl⟩
  replace det : unitReducedNorm u = 1 := by simpa [hu] using det
  rw [← hu] at inv bd
  obtain ⟨k, hk⟩ : ∃ k, (ofInt k).toGL = s.glAt u := by
    let k : Mat ℤ_[p] := 1 + of fun i j => ⟨_, (int.norm_mat_le bd i j).trans (by simp)⟩
    have : PadicInt.Coe.ringHom.mapMatrix k = s.mat u := by rw [map_add, map_one]; exact show 1 + s.mat (u.1 - 1) = _ by simp
    exact ⟨⟨k, Subtype.ext ((PadicInt.Coe.ringHom.map_det k).trans (by rw [this, s.det_mat, ← val_unitNrd, det]; simp))⟩, Units.ext this⟩
  obtain ⟨i, hi⟩ : ∃ i, ∑ j, φ ((k * (shear 0 fun j => (t i : ℤ_[p]) ^ j.1)⁻¹)⁻¹.1 0 j) * e j ≠ 0 := by
    by_contra! no
    refine he (eq_zero_of_mulVec_eq_zero (M := (k⁻¹.map φ).1) ((k⁻¹.map φ).2.trans_ne one_ne_zero)
      (eq_zero_of_forall_index_sum_pow_mul_eq_zero (f := fun i => (t i : A)) (fun i j e => t.injective (by_contra fun ne => ?_)) fun i => .trans ?_ (no i)))
    · exact ((PadicInt.isUnit_iff (z := t i - t j)).2 (hN _ (good i).1 _ (good j).1 ne) |>.map φ).ne_zero (by simpa [sub_eq_zero])
    · rw [_root_.mul_inv_rev, inv_inv]
      generalize k⁻¹ = k
      refine (dotProduct_mulVec ..).trans (Finset.sum_congr rfl fun j _ => ?_)
      simp [Matrix.mul_apply, shear_row, vecMul, dotProduct]
  obtain ⟨δ', -, w, hw, _, ⟨k', rfl⟩, eq⟩ := (good i).2
  refine ⟨_, hi, δ' * δ⁻¹, ?_⟩
  have swap : a * (moment p (t i)).toGL = (ofInt (shear 0 fun j => (t i : ℤ_[p]) ^ j.1)⁻¹).toGL * a := by
    rw [← shear_neg, ofInt_shear]
    refine Units.ext (show a.1 * (shear 0 _).1 = (shear 0 _).1 * a.1 from ?_)
    ext b c
    have : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
    simp only [ha, diagonal_mul, mul_diagonal, shear_apply, Pi.mulSingle_apply, Pi.neg_apply]
    push_cast
    grind
  have comm := s.commute_gl (h := u⁻¹ * κ k) (m := a * (moment p (t i)).toGL) (by simp [κ, hk])
  convert mul w hw _ (small k') _ inv _ (small k) using 1
  simp only [eq, incl]
  trans g'⁻¹ * Alg.unitOf FullAdeleRing δ' * x * g * (u⁻¹ * κ k * s.gl (a * (moment p (t i)).toGL))
  · rw [swap, hu]; simp [κ, mul_assoc]
  · rw [comm.eq]; simp [mul_assoc]

end SteinbergForms

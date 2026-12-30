import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.HeckeNeighbours

noncomputable section
namespace SteinbergForms.CM
open NumberField Filter Topology Matrix MeasureTheory Howe
open GaussianFoundations.Ideles (Place eventually_norm_nat)
open IsLattice (Periodic prob)
open scoped MatrixGroups Pointwise

variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B]

section
variable {p : ℕ} [Fact p.Prime] (s : Split B FullAdeleRing ℚ_[p])

def contra : GL (Fin n) ℚ_[p] →* GL (Fin n) ℚ_[p] :=
  .mk' (fun g => ⟨g⁻¹.1ᵀ, g.1ᵀ, by rw [← transpose_mul, g.mul_inv, transpose_one], by rw [← transpose_mul, g.inv_mul, transpose_one]⟩)
    fun _ _ => Units.ext (transpose_mul ..)

theorem contra_contra (g : GL (Fin n) ℚ_[p]) : contra (contra g) = g := rfl
theorem contra_toGL (k : SL(n, ℚ_[p])) : contra k.toGL = k⁻¹.transpose.toGL := Units.ext rfl
theorem contra_ofInt (k : SL(n, ℤ_[p])) : contra (ofInt k).toGL = (ofInt k⁻¹.transpose).toGL := by rw [contra_toGL, ← map_inv]; rfl

def dualSL : SL(n, ℚ_[p]) ≃ₜ* SL(n, ℚ_[p]) :=
  have i (k : SL(n, ℚ_[p])) : k⁻¹.transpose⁻¹.transpose = k := Matrix.SpecialLinearGroup.toGL_injective (by simp only [← contra_toGL, contra_contra])
  have c : Continuous fun k : SL(n, ℚ_[p]) => k⁻¹.transpose :=
    ((Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin n) (R := ℚ_[p])).continuous.comp (continuous_inv (G := SL(n, ℚ_[p])))).matrix_transpose.subtype_mk _
  ⟨⟨⟨(·⁻¹.transpose), (·⁻¹.transpose), i, i⟩, fun _ _ => Matrix.SpecialLinearGroup.toGL_injective (by simp only [← contra_toGL, map_mul])⟩, c, c⟩

def dualGL : GL (Fin n) ℚ_[p] →* (Full B)ˣ := s.gl.comp contra

theorem dualGL_toGL (k : SL(n, ℚ_[p])) : dualGL s k.toGL = s.gl k⁻¹.transpose.toGL := congrArg s.gl (contra_toGL k)
theorem dualGL_ofInt (k : SL(n, ℤ_[p])) : dualGL s (ofInt k).toGL = s.gl (ofInt k⁻¹.transpose).toGL := congrArg s.gl (contra_ofInt k)

end

theorem eventually_dual {U : Set (Full B)ˣ} (h : U ∈ 𝓝 1) : ∀ᶠ v : Place F in cofinite,
    ∀ (p : ℕ) [Fact p.Prime] (s : Split B FullAdeleRing ℚ_[p]), s.IsAt v → s.Integral → ∀ a : GL (Fin n) ℚ_[p], a.1 = diagonal (Pi.mulSingle 0 (p : ℚ_[p])) →
    ∀ g g', g * dualGL s a * g'⁻¹ ∈ Tilde B FullAdeleRing → ∀ (A : Type) [Field A] (φ : ℤ_[p] →+* A) (e : Fin n → A), e ≠ 0 →
    ∃ k : SL(n, ℤ_[p]), ∑ j, φ (k⁻¹.1 0 j) * e j ≠ 0 ∧ ∃ δ, g'⁻¹ * Alg.unitOf FullAdeleRing δ * (g * dualGL s (ofInt k).toGL * dualGL s a) ∈ U := by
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
  let κ := (dualGL s).comp (Matrix.SpecialLinearGroup.toGL.comp ofInt)
  have small k : dualGL s (ofInt k).toGL ∈ V := (dualGL_ofInt s k).symm ▸ sub (int.sl_mem_level (m := ofInt k⁻¹.transpose) (fun i j => (k⁻¹.1 j i).2) (by simpa only [map_natCast, hL] using norm L))
  let P := (DirectFactor.ofEquiv (.symm ⟨G.conj (g * dualGL s a), G.continuous_conj continuous_const continuous_id,
    G.continuous_conj (h := fun _ => (g * dualGL s a)⁻¹) continuous_const continuous_id⟩)).trans (s.directFactor.trans (.ofEquiv dualSL))
  have incl (x : NormOneGroup B FullAdeleRing) k : (x * P.incl k).1 * (g * dualGL s a) = x * (g * dualGL s a) * dualGL s k.toGL :=
    show x.1 * (g * dualGL s a * s.gl k⁻¹.transpose.toGL * (g * dualGL s a)⁻¹) * _ = _ by rw [← dualGL_toGL]; simp [mul_assoc]
  obtain ⟨x, ⟨δ, det, ⟨-, inv⟩, bd⟩, t, good⟩ := main p P (near (V * Set.range κ) g' (g * dualGL s a)) _ hN (isOpen_near o.mul_right ..).measurableSet
    (periodic_near _ _) (by
      rintro k x ⟨δ, d, u, h, _, ⟨k', rfl⟩, e⟩
      exact ⟨δ, d, u, h, _, ⟨k' * k, rfl⟩, by rw [incl]; simp only [map_mul, ← mul_assoc, e]; rfl⟩)
    ((large _ _ mem).trans (measureReal_mono fun x ⟨δ, d, h⟩ => ⟨δ, d, _, h.1.1, 1, ⟨1, map_one κ⟩, mul_one _⟩)) (large g g (by simp))
  obtain ⟨u, hu⟩ : ∃ u, u = g⁻¹ * Alg.unitOf FullAdeleRing δ * (x.1 * g) := ⟨_, rfl⟩
  replace det : unitReducedNorm u = 1 := by simpa [hu] using det
  rw [← hu] at inv bd
  obtain ⟨k, hk⟩ : ∃ k, contra (ofInt k).toGL = s.glAt u := by
    suffices ∃ k, (ofInt k).toGL = s.glAt u from this.elim fun k e => ⟨k⁻¹.transpose, by rw [← contra_ofInt, contra_contra, ← e]⟩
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
  have comm : Commute (u⁻¹ * κ k) (dualGL s (a * (moment p (t i)).toGL)) := s.commute_gl (by simp [κ, dualGL, hk])
  convert mul w hw (κ k') (small k') _ inv (κ k) (small k) using 1
  simp only [eq, incl]
  trans g'⁻¹ * Alg.unitOf FullAdeleRing δ' * x * g * (u⁻¹ * κ k * dualGL s (a * (moment p (t i)).toGL))
  · rw [swap, hu]; simp [κ, mul_assoc]
  · rw [comm.eq]; simp [mul_assoc]

end SteinbergForms.CM

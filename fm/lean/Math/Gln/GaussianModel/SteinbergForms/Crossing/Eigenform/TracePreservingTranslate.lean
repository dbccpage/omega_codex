import Gln.GaussianModel.SteinbergForms.Crossing.Eigenform.FiniteTestFunction

namespace SteinbergForms.Crossing
open GaussianFoundations Filter Topology

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

theorem tendsto_share (ne : p ≠ q) : Tendsto (fun k : ℕ => ((p ^ k / (p ^ k + q ^ k) : ℚ) : ℚ_[p])) atTop (𝓝 0) := by
  have one : ‖(q : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out Fact.out).2 ne)
  have t := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p / q : ℚ_[p])) (by rw [norm_div, one, div_one]; exact Padic.norm_p_lt_one)
  convert t.div (t.add_const 1) (by simp) using 2
  · have := NeZero.ne (q : ℚ_[p]); simp only [Pi.div_apply, div_pow]; push_cast; field_simp
  · simp

variable [Datum] {a : Ideles.Place F → ℂ} {φ : (Full D)ˣ → ℂ} (P : SplitPrime D p) (Q : SplitPrime D q)

theorem denseRange_pair (ne : p ≠ q) : DenseRange fun d => (P.mat d, Q.mat d) :=
  dense_closure.1 <| (P.denseRange_mat.prodMap Q.denseRange_mat).mono <| Set.range_subset_iff.2 fun ⟨x, y⟩ => by
    have : CharZero D := charZero_of_injective_algebraMap (algebraMap F D).injective
    refine mem_closure_of_tendsto (b := atTop) ?_ (.of_forall fun k : ℕ => Set.mem_range_self (x + (p ^ k / (p ^ k + q ^ k) : ℚ) • (y - x)))
    refine .prodMk_nhds ?_ ?_
    · simpa only [map_add, map_rat_smul, Rat.cast_smul_eq_qsmul, zero_smul, add_zero] using ((tendsto_share ne).smul_const (P.mat (y - x))).const_add (P.mat x)
    have e (k : ℕ) : (p ^ k / (p ^ k + q ^ k) : ℚ) = 1 - q ^ k / (q ^ k + p ^ k) := by have := NeZero.pos p; field_simp; ring
    simpa only [e, sub_smul, one_smul, ← add_sub_assoc, add_sub_cancel_left, map_sub, map_rat_smul, Rat.cast_smul_eq_qsmul, zero_smul, sub_zero]
      using ((tendsto_share ne.symm).smul_const (Q.mat (y - x))).const_sub (Q.mat y)

theorem IsForm.mul_right (f : IsForm a φ) (h) : IsForm a (φ <| · * h) := by
  refine ⟨f.continuous.comp (continuous_mul_const _), by simp [mul_assoc, f.left], ⟨by simp [mul_assoc, f.fixed.central], fun {v} g k m one => ?_⟩, f.unsigned.mul_right h, ?_,
    (f.trace.and (eventually_integral h)).mono fun _ k p _ P e i => (k.1 p P e i).mul_right (k.2 p P e i)⟩
  · let c := h.map (Addr.fin (B := D) v (Finset.notMem_empty _)).toMonoidHom
    refine .trans (congrArg φ ?_) (f.fixed.ramified (g * h) (k := c⁻¹ * k * c) m (by
      rw [Units.val_mul, Units.val_mul, map_mul, map_mul, one, mul_one, ← map_mul, c.inv_mul, map_one]))
    rw [mul_assoc, mul_assoc g, mul_right_inj, Units.ext_iff]
    simp only [Units.val_mul, Addr.val_unitAt, mul_add, add_mul, Addr.mul_single, Addr.single_mul, show Addr.fin v _ h.1 = c.1 from rfl, mul_sub, sub_mul, mul_one, one_mul,
      mul_assoc, Units.mul_inv_cancel_left]
  obtain ⟨N, pos, l⟩ := f.level
  obtain ⟨M, ne, m⟩ := exists_level_subset (eventually_all.2 fun i => (Continuous.tendsto' (f := fun k => Away.adele (Alg.coords (h⁻¹.1 * (Units.val k - 1) * h.1) i))
    (by fun_prop) 1 0 (by simp)).eventually_mem ((Ideles.isOpen_multiples pos).mem_nhds (zero_mem _)))
  have mem {k} (i : k ∈ Adelic.level D ∅ M) : (h⁻¹ * k * h).1 - 1 ∈ Adelic.lattice D ∅ N := by
    rw [show (h⁻¹ * k * h).1 - 1 = h⁻¹.1 * (k.1 - 1) * h.1 by simp [mul_sub, sub_mul]]
    exact ⟨Addr.mem_finite.2 (by rw [← smul_mul_assoc, ← mul_smul_comm, Addr.mem_finite.1 i.1.1]; simp), m i⟩
  exact ⟨M, ne, fun g k i => by simpa [mul_assoc] using l (g * h) _ ⟨mem i, by simpa [mul_assoc] using mem (inv_mem i)⟩⟩

theorem isOpen_integral : IsOpen (integralGL ℚ_[p] : Set (GL (Fin n) ℚ_[p])) := Submonoid.isOpen_units <| isOpen_iff_eventually.2 fun x m =>
  eventually_all.2 fun i => eventually_all.2 fun j => ((continuous_id.matrix_elem i j).tendsto x).eventually_mem (PadicInt.isOpenEmbedding_coe.isOpen_range.mem_nhds ⟨⟨_, m i j⟩, rfl⟩)
    |>.mono fun _ ⟨z, e⟩ => (congrArg norm e).ge.trans z.2

open scoped Matrix.Norms.Operator in
theorem isOpenMap_gl : IsOpenMap (Units.val : GL (Fin n) ℚ_[p] → _) :=
  have k (R : Type) [NormedRing R] [NormedAlgebra ℚ_[p] R] [FiniteDimensional ℚ_[p] R] := have := FiniteDimensional.complete ℚ_[p] R; Units.isOpenMap_val (R := R)
  k (Matrix (Fin n) (Fin n) ℚ_[p])

theorem IsForm.exists_translate (f : IsForm a φ) (wild : ∃ (h : _) (x : NormOneGroup D FullAdeleRing), φ (x * h) ≠ φ h) (ne : p ≠ q) (u v : (Full D)ˣ) :
    ∃ c, P.full.glAt (u * c) ∈ integralGL _ ∧ Q.full.glAt (v * c) ∈ integralGL _ ∧ ∃ x : NormOneGroup D FullAdeleRing, φ (x * c) ≠ φ c := by
  obtain ⟨h, x, wild⟩ := wild
  have o {p} [Fact p.Prime] (a b : GL (Fin n) ℚ_[p]) := isOpenMap_gl (p := p) _ (isOpen_integral.preimage (show Continuous (a * · * b) by fun_prop))
  have k {p} [Fact p.Prime] (a b : GL (Fin n) ℚ_[p]) : ((a * · * b) ⁻¹' integralGL ℚ_[p]).Nonempty := ⟨a⁻¹ * b⁻¹, by simp⟩
  obtain ⟨d, ⟨y, my, ey⟩, z, mz, ez⟩ := (denseRange_pair P Q ne).exists_mem_open ((o (P.full.glAt u) (P.full.glAt h)).prod (o (Q.full.glAt v) (Q.full.glAt h)))
    (((k _ _).image _).prod ((k _ _).image _))
  have nz : d ≠ 0 := fun e => y.ne_zero (ey.trans ((congrArg P.mat e).trans P.mat.map_zero))
  obtain ⟨d, rfl⟩ := nz.isUnit
  obtain rfl : y = P.unitMat d := Units.ext ey
  obtain rfl : z = Q.unitMat d := Units.ext ez
  refine ⟨Alg.unitOf FullAdeleRing d * h, ?_, ?_, G.conj (Alg.unitOf FullAdeleRing d) x, ?_⟩
  · rwa [← mul_assoc, map_mul, map_mul, P.glAt_of]
  · rwa [← mul_assoc, map_mul, map_mul, Q.glAt_of]
  · change φ (Alg.unitOf FullAdeleRing d * x.1 * (Alg.unitOf FullAdeleRing d)⁻¹ * _) ≠ _
    rwa [mul_assoc, inv_mul_cancel_left, mul_assoc, f.left, f.left]

end SteinbergForms.Crossing

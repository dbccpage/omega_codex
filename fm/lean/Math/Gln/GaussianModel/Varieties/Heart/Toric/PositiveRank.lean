import Gln.GaussianModel.Varieties.Heart.Sheaf.StabilityConditions

noncomputable section
namespace GaussianVarieties.Heart
open CategoryTheory Real RamanujanBound GaussianCohomology Jets GaussianFoundations.Laurent Finset Matrix Filter Topology
open scoped TensorProduct
variable {S : Blocks} {R : Type} [OpField R] [Algebra Qbar R] {r : ℕ} {s : Scale S.width} {θ : ℝ}

def atPoint (x : Fin (r + 1) → Qbar) : Toric R r →ₐ[Qbar] R :=
  Algebra.TensorProduct.lift (.id ..) ((Algebra.ofId ..).comp (MvPolynomial.aeval x)) fun _ _ => Algebra.commute_algebraMap_right ..

@[simp] theorem atPoint_tmul (x : Fin (r + 1) → Qbar) (c : R) (f) : atPoint x (c ⊗ₜ f) = f.eval x • c := (Algebra.commutes ..).symm.trans (Algebra.smul_def ..).symm

theorem Bundle.mrank_add (K : Bundle R r) {x} (h : x 0 ≠ 0) (p) : mrank ((K.cx.d p).map (atPoint x)) + mrank ((K.cx.d (p + 1)).map (atPoint x)) = Fintype.card (K.cx.V (p + 1)) := by
  obtain ⟨c, split⟩ := K.split
  obtain ⟨k, -, e⟩ := split (p + 1) 0
  have : ((K.cx.d (p + 1)).map (atPoint x)).vecMulLinear.range = ((K.cx.d p).map (atPoint x)).vecMulLinear.ker := le_antisymm
    (by rintro _ ⟨v, rfl⟩; simp [← Matrix.map_mul, K.cx.d_d]) fun v (z : v ᵥ* _ = 0) => by
      have := congr(v ᵥ* ($(e p (by omega))).map (atPoint x))
      rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, vecMul_add, ← vecMul_vecMul, z, zero_vecMul, zero_add, ← vecMul_vecMul] at this
      refine (Submodule.smul_mem_iff' _ (Units.mk0 _ (pow_ne_zero c h))).1 ⟨_, this.trans (funext fun _ => ?_)⟩
      simp [Jets.Scale.pow]
  have n := realModuleDim_inf_ker_add_map ((K.cx.d p).map (atPoint x)).vecMulLinear ⊤
  rw [top_inf_eq, Submodule.map_top, ← this, realModuleDim_congr Submodule.topEquiv, realModuleDim_pi, add_comm] at n
  simpa using! n

theorem Bundle.rank_pos (K : Bundle R r) (h : K.cx.d 1 ≠ 0) (p) (m : Matrix _ _ R) (e : m.map (· ⊗ₜ 1) = K.cx.d (p + 1)) :
    0 < ∑ q ∈ range p, (-1) ^ q * (Fintype.card (K.cx.V (q + 2)) : ℝ) + (-1) ^ p * mrank m := by
  obtain ⟨x, n, ne⟩ : ∃ x, x 0 ≠ 0 ∧ (K.cx.d 1).map (atPoint x) ≠ 0 := by
    contrapose! h
    refine Matrix.ext fun i j => (Submodule.baseChange_bot (A := R)).le (mem_baseChange.2 fun φ => (mul_eq_zero_iff_left (MvPolynomial.X_ne_zero 0)).1 (MvPolynomial.funext fun x => ?_))
    have eval (f : Toric R r) : (slice φ f).eval x = φ (atPoint x f) := f.inductionOn (by simp [slice, mul_comm]) (by simp +contextual)
    simpa [or_iff_not_imp_left, eval] using fun n => congr(φ ($(h x n) i j))
  have all (p) : ∑ q ∈ range p, (-1) ^ q * (Fintype.card (K.cx.V (q + 2)) : ℝ) + (-1) ^ p * mrank ((K.cx.d (p + 1)).map (atPoint x)) = mrank ((K.cx.d 1).map (atPoint x)) := by
    induction p with
    | zero => simp
    | succ p ih => rw [sum_range_succ, ← ih, ← K.mrank_add n (p + 1)]; ring
  rw [show m = (K.cx.d (p + 1)).map (atPoint x) by ext; simp [← e], all]
  exact not_le.1 fun z => ne (Matrix.ext_of_single_vecMul fun i => (le_of_exc_nonpos₂ (B := ⊥) (excess_bot_eq_realDim.trans_le z) ⟨_, rfl⟩).trans (vecMul_zero _).symm)

theorem Rig.ne_zero (G : Rig R s 0 0) (start : s.b₀ = 0) : G.K.cx.d 1 ≠ 0 := fun z => by
  obtain ⟨a, big, pos⟩ := ((eventually_ge_atTop (S.width + 5)).and <| ((Complex.continuous_re.tendsto _).comp
    (((tendsto_const_div_atTop_nhds_zero_nat ((s.point : ℂ) + S.width)).add_const 1).pow S.width)).eventually_const_lt (u := 0) (by simp)).exists
  let M : Reg S.width (-(S.width + 5)) (.id Qbar R) := .of (regular_line.twist a (by omega))
  have n := (G.same _).rank (𝟙 M)
  rw [Bundle.rank_value, Bundle.ker_eq (fun p => by have := G.le p; omega) M 0, show G.K.cx.d (0 + 1) = 0 from z, Probe.mat_zero, Submodule.map_zero, Submodule.map_bot,
    realDim_of_subsingleton, CategoryTheory.Functor.map_id, gauge_r] at n
  refine (sum_pos (fun ⟨i, _⟩ _ => ?_) univ_nonempty).ne' n
  rw [CategoryTheory.Functor.map_id, FormsAsCovers.Hall.Angles.RankFn.r_id, FormsAsCovers.Hall.Angles.RankFn.comap_dim, FormsAsCovers.Hall.Angles.dim_rankFn]
  refine lt_of_lt_of_eq ?_ (((s.lines R).rk_iso ((Up R _).mapIso (Graded.twistIso _ _ ≪≫ twistTwist (line R _) a i.1 a))).trans (rk_line start G.mid (by omega))).symm
  have a0 : 0 < a := by omega
  rw [show (s.point : ℂ) + (a + S.width - 1 : ℤ) + 1 = (a : ℝ) * ((s.point + S.width) / a + 1) by push_cast; field_simp [a0.ne']; ring,
    mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  simpa [a0] using pos

variable (R S) in
theorem exists_scale [IsHard (lin R)] (v : ℕ) : ∃ s : Scale S.width, s.v = v ∧ s.b₀ = 0 ∧ s.ε ≤ 0.0001 ∧ ∀ l, l + 3 ≤ v → ∀ θ ∈ ({-(π / 3), π / 3, 0} : Set ℝ), Nonempty (Rig R s θ l) := by
  have small : (10000 * √3)⁻¹ ≤ 0.0001 := by grw [← one_le_sqrt.2 (by simp : (1 : ℝ) ≤ 3)]; norm_num
  let s : Scale S.width := ⟨_, by positivity, small.trans (by norm_num), 0, v⟩
  refine ⟨s, rfl, rfl, small, fun l le θ h => ?_⟩
  have mid : |θ| ≤ π / 3 := by have := pi_pos; grind
  obtain ⟨K, p, q⟩ := exists_bundle R (s := s) (θ := θ) ⟨⟨64 * (S.width + 1) * (v + 1) * 10000, show _ / (10000 * √3)⁻¹ = _ by rw [div_inv_eq_mul]; push_cast; ring⟩, by
    obtain rfl | rfl | rfl := h; exacts [⟨1, -1, by simp [mul_div_cancel₀]⟩, ⟨1, 1, by simp [mul_div_cancel₀]⟩, ⟨2, 0, by simp⟩]⟩ rfl mid (le_of_add_le_right le)
    (Fin.val (n := l + 1)) fun i => i.is_le.trans (le_of_add_le_left le)
  exact ⟨K, mid, le_of_add_le_left le, p, q⟩

end GaussianVarieties.Heart

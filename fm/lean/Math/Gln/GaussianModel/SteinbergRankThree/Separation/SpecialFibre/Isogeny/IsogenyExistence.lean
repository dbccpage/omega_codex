import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Isogeny.Defs
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic.CellPackings

noncomputable section
namespace SteinbergRankThree.Separation.Isogeny
open GaussianFoundations GaussianFoundations.Motives Filter Topology

variable [Datum] {x : Special} {y y' : CMPoint} {a b g h γ γ' : Gt}

theorem fixed_iff : a • g • x.point = g • x.point ↔ ∃ f : x.F, a.1.1 = g.1.1 * addr (x.incl f) * g.1⁻¹.1 := by
  rw [← inv_smul_eq_iff, smul_smul, smul_smul, Special.smul_point_eq_iff]
  refine ⟨fun ⟨δ, m, e⟩ => (x.exists_incl m).imp fun f k => ?_, fun ⟨f, e⟩ => ⟨.mk0 (x.incl f) fun z => ?_, by simp, ?_⟩⟩
  · rw [k, ← val_unitAddr, ← val_toGt, e]; simp [mul_assoc]
  · exact a.1.ne_zero (by simp only [e, z, map_zero, mul_zero, zero_mul])
  · ext; simp [e, mul_assoc]

theorem eq_of_realMat (e : a • y = b • y) (r : realMat a.1.1 = realMat b.1.1) : a = b := by
  obtain ⟨g, x, rfl⟩ := y.exists_eq
  obtain ⟨δ, e, -⟩ := CMPoint.eq_iff.1 (by simpa only [smul_smul] using e)
  obtain rfl : δ = 1 := Units.ext <| (realMat.comp addr).injective <| ((b * g).1.isUnit.map realMat).mul_left_cancel <| by
    simpa [r] using congrArg (realMat ·.1.1) e.symm
  simpa using e

def scalar : Eˣ →* Gt := toGt.comp (Units.map (algebraMap E D).toMonoidHom)

theorem val_scalar (c) : (scalar c).1.1 = algebraMap Scal _ (algebraMap E _ c.1) := Alg.of_algebraMap c.1

@[simp] theorem scalar_smul (c) (y : CMPoint) : scalar c • y = y := by
  obtain ⟨g, x, rfl⟩ := y.exists_eq
  exact fixed_iff.2 ⟨algebraMap E _ c, by rw [x.incl.commutes, Alg.of_algebraMap, ← Algebra.commutes, Units.mul_inv_cancel_right, val_scalar]⟩

theorem modulus_scalar (c) : modulus (scalar c).1 = (‖embL c.1‖ ^ 3)⁻¹ := by simp [scalar, modulus_unitAddr, Matrix.algebraMap_eq_diagonal]

theorem integral_bound_of_mem_multiples (m : h.1.1 ∈ Addr.multiples 1) (d : 2⁻¹ ≤ modulus h.1) : IsLevelPreservingDegreeLeDouble h :=
  ⟨fun _ v => have ⟨f, l⟩ := AddSubgroup.mem_inf.1 v; AddSubgroup.mem_inf.2 ⟨mem_finite_mul f _, by simpa using Addr.mul_mem_multiples l m⟩, d⟩

theorem exists_nsmul {n : ℕ} (z : n ≠ 0) (h : Gt) : ∃ b : Gt, (∀ y : CMPoint, b • y = h • y) ∧ b.1.1 = n • h.1.1 ∧ modulus b.1 * ‖(n : ℚ_[ℓ])‖ ^ 3 = modulus h.1 :=
  ⟨scalar (.mk0 n (mod_cast z)) * h, by simp [mul_smul], by simp [val_scalar], by simp [modulus_scalar, mul_right_comm _ (modulus _), z]⟩

theorem exists_isLevelPreservingDegreeLeDouble (h : Gt) : ∃ N : ℕ, N ≠ 0 ∧ ∀ n ≠ 0, ∃ b : Gt, (∀ y : CMPoint, b • y = h • y) ∧ b.1.1 = n • N • h.1.1 ∧ IsLevelPreservingDegreeLeDouble b := by
  obtain ⟨N, z, m⟩ := exists_nsmul_mem_multiples one_ne_zero h.1.1
  obtain ⟨k, l⟩ := exists_pow_lt_of_lt_one (modulus_pos h.1) (Padic.norm_p_lt_one (p := ℓ))
  have z : ℓ ^ k * N ≠ 0 := mul_ne_zero (NeZero.ne _) z
  refine ⟨_, z, fun n z' => (exists_nsmul (mul_ne_zero z' z) h).imp fun b ⟨f, e, d⟩ => ⟨f, by rw [e, mul_smul], integral_bound_of_mem_multiples ?_ ?_⟩⟩
  · rw [e, ← mul_assoc, mul_smul]; exact nsmul_mem m _
  have u := IsUltrametricDist.norm_natCast_le_one ℚ_[ℓ]
  have : ‖((n * (ℓ ^ k * N) : ℕ) : ℚ_[ℓ])‖ ^ 3 ≤ ‖(ℓ : ℚ_[ℓ])‖ ^ k := (pow_le_of_le_one (norm_nonneg _) (u _) three_ne_zero).trans <| by
    rw [mul_left_comm, Nat.cast_mul, norm_mul, Nat.cast_pow, norm_pow]; exact mul_le_of_le_one_right (by positivity) (u _)
  nlinarith [modulus_pos b.1, modulus_pos h.1]

theorem realMat_eq_iff {u v : Addr} : realMat u = realMat v ↔ Addr.realUnit • u = Addr.realUnit • v := by
  rw [← sub_eq_zero, ← map_sub, realMat_eq_zero, Addr.mem_finite, smul_sub, sub_eq_zero]

theorem notMem_bot {f} (e : γ.1.1 = g.1.1 * addr (x.incl f) * g.1⁻¹.1) (n : ∀ c, γ.1.1 ≠ algebraMap Scal _ c) : x.incl f ∉ (⊥ : Subalgebra E D) := fun m =>
  have ⟨c, k⟩ := Algebra.mem_bot.1 m
  n _ (by rw [e, ← k, Alg.of_algebraMap, ← Algebra.commutes, Units.mul_inv_cancel_right])

theorem dirichlet (f : γ • y = y) (n : ∀ c, γ.1.1 ≠ algebraMap Scal _ c) {ξ : Addr} (c : Commute (realMat ξ) (realMat γ.1.1)) (z : ξ ∉ Addr.finite)
    {r : ℝ} (p : 0 < r) : ∃ n : ℕ, n ≠ 0 ∧ ∃ a : Gt, a • y = y ∧ IsLevelPreservingDegreeLeDouble a ∧ size (n • ξ - a.1.1) < r := by
  obtain ⟨g, x, rfl⟩ := y.exists_eq
  obtain ⟨θ, e⟩ := fixed_iff.1 f
  let φ := MulSemiringAction.toRingEquiv _ Addr (ConjAct.toConjAct g.1)
  have φ_eq (u) : φ u = g.1.1 * u * g.1⁻¹.1 := rfl
  obtain ⟨u, k⟩ := φ.surjective (re (realPart₂ ξ))
  have c : Commute u (addr (x.incl θ)) := φ.injective <| by
    rw [map_mul, map_mul, k, φ_eq, ← e, realAddress_realPart₂, smul_mul_assoc, mul_smul_comm, ← realMat_eq_iff, map_mul, map_mul, c.eq]
  obtain ⟨t, rfl⟩ := x.exists_away_eq (y := u) fun a => by
    induction (x.adjoin_eq_top (notMem_bot e n)).ge (Algebra.mem_top (x := a)) using Algebra.adjoin_induction with
    | mem _ h => exact h ▸ c
    | algebraMap _ => rw [x.incl.commutes, Alg.of_algebraMap]; exact (Algebra.commutes ..).symm
    | add _ _ _ _ a b => simpa only [map_add] using a.add_right b
    | mul _ _ _ _ a b => simpa only [map_mul] using a.mul_right b
  have V : ∀ᶠ v : Ideles.Adele x.F in 𝓝 0, φ (x.away (Away.proj _ v)) ∈ levelCell 1 (min r (size ξ)) ∧ ‖Ideles.ev x.prime v‖ < 1 := .and
    (Continuous.tendsto' (f := fun v => φ (x.away (Away.proj _ v))) (by simp only [φ_eq]; fun_prop) 0 0 (by simp) <|
      levelCell_mem_nhds one_ne_zero (lt_min p ((size_nonneg _).lt_of_ne' (mt size_eq_zero.1 z))))
    ((Continuous.tendsto' (f := fun v => ‖Ideles.ev x.prime v‖) (by fun_prop) 0 0 (by simp)).eventually_lt_const one_pos)
  obtain ⟨n, ⟨v, ⟨m, l⟩, q⟩, n0⟩ := (((mapClusterPt_zero_atTop_nsmul (QuotientAddGroup.mk t.adele : _ ⧸ NumberField.AdeleRing.principalSubgroup _ x.F)).frequently
    (QuotientAddGroup.isOpenMap_coe.image_mem_nhds V)).and_eventually (eventually_ge_atTop 1)).exists
  obtain ⟨a, q : algebraMap x.F _ a = -v + n • t.adele⟩ := QuotientAddGroup.eq.1 q
  obtain rfl : v = n • t.adele - algebraMap _ _ a := by rw [q]; abel
  simp only [map_sub, map_nsmul, Away.proj_adele, k, Away.proj_algebraMap, x.away_algebraMap, Away.ev_adele, smul_zero, zero_sub, norm_neg] at m l
  have s : size (n • ξ - φ (addr (x.incl a))) < min r (size ξ) := by simpa only [size_eq, map_sub, map_nsmul, realPart₂_realAddress] using m.2
  have a0 : a ≠ 0 := by
    rintro rfl
    simp only [map_zero, sub_zero, size_eq, map_nsmul, RCLike.norm_nsmul ℝ] at s
    exact (lt_min_iff.1 s).2.not_ge (le_smul_of_one_le_left (norm_nonneg _) n0)
  let b := g * toGt (Units.map x.incl (.mk0 a a0)) * g⁻¹
  have e : b.1.1 = φ (addr (x.incl a)) := by simp [b, φ_eq]
  refine ⟨n, by omega, b, fixed_iff.2 ⟨a, e.trans (φ_eq _)⟩, integral_bound_of_mem_multiples ?_ ?_, e ▸ (lt_min_iff.1 s).1⟩
  · simpa only [e, sub_sub_cancel] using sub_mem (nsmul_mem (re_mem_multiples (realPart₂ ξ) 1) n) m.1
  have : modulus b.1 * ‖Ideles.ev x.prime (algebraMap _ _ a)‖ = 1 := by
    have := x.modulus_idele (Ideles.diag (.mk0 a a0))
    rw [x.idele_diag, Ideles.inorm_diag] at this
    simp only [b, Subgroup.coe_mul, map_mul]
    rwa [mul_right_comm (modulus g.1), ← map_mul, ← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one, map_one, one_mul]
  nlinarith [modulus_pos b.1]

theorem exists_conj {δ δ' : D} {μ : Addrˣ} (e : realMat (addr δ * μ.1) = realMat (μ.1 * addr δ')) : ∃ c : Dˣ, δ * c = c * δ' := by
  by_contra n
  let f := LinearEquiv.ofInjectiveEndo (LinearMap.mulLeft E δ - .mulRight E δ') <| (injective_iff_map_eq_zero _).2 fun c h =>
    by_contra fun z => n ⟨.mk0 c z, sub_eq_zero.1 h⟩
  obtain ⟨F, c, k⟩ := Special.extend_algebra f.symm.toLinearMap
  have h (u) : F (addr δ * u - u * addr δ') = u := denseRange_addr.induction_on u (isClosed_eq (by fun_prop) continuous_id) fun d => by
    rw [← map_mul, ← map_mul, ← map_sub, k]; exact congrArg addr (f.symm_apply_apply d)
  refine (μ.isUnit.map realMat).ne_zero (realMat_eq_zero.2 (Addr.mem_finite.2 ?_))
  rw [← h (_ • _), mul_smul_comm, smul_mul_assoc, realMat_eq_iff.1 e]; simpa using h 0

variable {p : ℕ} [Fact p.Prime] {s : Split ℚ_[p]} {ι : Qbar →+* PadicAlgCl p}

theorem exists_isogeny (o : y.Ordinary ι s) (o' : y'.Ordinary ι s) (f : γ • y = y) (f' : γ' • y' = y') (n : ∀ c, γ.1.1 ≠ algebraMap Scal _ c) {μ : Addrˣ}
    (r : realMat (γ.1.1 * μ.1) = realMat (μ.1 * γ'.1.1)) (d : ((s.mat γ'.1.1 0 0 • 1 - s.mat γ.1.1).submatrix Fin.succ Fin.succ).det ≠ 0) :
    ∃ h : Gt, h • y' = y ∧ γ.1.1 * h.1.1 = h.1.1 * γ'.1.1 := by
  obtain ⟨g, x, rfl, o⟩ := o
  obtain ⟨g', x', rfl, o'⟩ := o'
  obtain ⟨a, e⟩ := fixed_iff.1 f
  obtain ⟨a', e'⟩ := fixed_iff.1 f'
  replace o := o a; replace o' := o' a'
  rw [← e] at o; rw [← e'] at o'
  obtain ⟨c, k⟩ := exists_conj (δ := x.incl a) (δ' := x'.incl a') (μ := g.1⁻¹ * μ * g'.1) <| by
    have := congrArg (realMat g.1⁻¹.1 * · * realMat g'.1.1) r
    simpa only [← map_mul, e, e', Units.val_mul, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one] using this
  let h := g * toGt c * g'⁻¹
  have q : γ.1.1 * h.1.1 = h.1.1 * γ'.1.1 := by simpa [h, e, e', mul_assoc] using congrArg (g.1.1 * addr · * g'.1⁻¹.1) k
  have v : s.mat γ'.1.1 0 0 = s.mat γ.1.1 0 0 := by
    have b {m : M3 ℚ_[p]} (h : Commute m (.single 0 0 1)) (t) : (t • 1 - m).det = (t - m 0 0) * ((t • 1 - m).submatrix Fin.succ Fin.succ).det := by
      rw [Matrix.det_succ_row_zero]; simp [Fin.sum_univ_three, Special.commute_single_iff.1 h]
    have k (t : ℚ_[p]) : (t • 1 - s.mat γ.1.1).det = (t • 1 - s.mat γ'.1.1).det := (s.glAt h.1).det_ne_zero |> mul_right_cancel₀ <| by
      rw [← Matrix.det_mul, mul_comm, ← Matrix.det_mul, s.val_glAt, sub_mul, mul_sub, ← map_mul, q]; simp
    simpa only [b o.1, b o'.1, sub_self, zero_mul, mul_eq_zero, d, or_false, sub_eq_zero] using k (s.mat γ'.1.1 0 0)
  have : c • x' = x := ((x.inert_incl (notMem_bot e n)).existsUnique_special (x.eval₂_poly a)).unique
    ⟨x'.conj c a', by rw [Special.incl_conj, ← k, Units.mul_inv_cancel_right], ι.injective (by rw [Special.emb_conj, o.2, o'.2, v])⟩ ⟨a, rfl, rfl⟩
  exact ⟨h, by simp only [h, mul_smul, inv_smul_smul, ← Special.point_smul, this], q⟩

end SteinbergRankThree.Separation.Isogeny

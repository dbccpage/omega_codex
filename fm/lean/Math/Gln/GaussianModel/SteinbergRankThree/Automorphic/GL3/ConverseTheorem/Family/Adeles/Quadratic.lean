import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Adeles.Real

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField IsDedekindDomain MeasureTheory Filter Topology
open RingAux

variable {k : Type} [Field k] [NumberField k]
  {x y : Adele k} {q q' : ℕ} {v w : Place k}
variable [IsImaginaryQuadratic k]

variable (k) in
theorem exists_omega : ∃ w : 𝓞 k, 0 < (emb k w).im ∧ ∀ a : 𝓞 k, ∃ m n : ℤ, a = m + n * w := by
  obtain ⟨w, hw⟩ : ∃ w : 𝓞 k, ∀ a : 𝓞 k, ∃ m n : ℤ, a = m + n * w := by
    let b := Module.finBasisOfFinrankEq ℤ (𝓞 k) ((RingOfIntegers.rank k).trans IsImaginaryQuadratic.degree)
    have e (a : 𝓞 k) : a = b.repr a 0 * b 0 + b.repr a 1 * b 1 := by
      simpa only [Fin.sum_univ_two, zsmul_eq_mul] using (b.sum_repr a).symm
    obtain ⟨s, t, h⟩ : ∃ s t : ℤ, 1 = b.repr 1 0 * s + b.repr 1 1 * t := by
      have : b 0 = b.repr 1 0 • (b 0 * b 0) + b.repr 1 1 • (b 0 * b 1) := by
        simp only [zsmul_eq_mul]; linear_combination b 0 * e 1
      have := congr(b.repr $this 0)
      rw [map_add, map_smul, map_smul, b.repr_self, Finsupp.single_eq_same] at this
      exact ⟨_, _, this⟩
    refine ⟨s * b 1 - t * b 0, fun a => ⟨s * b.repr a 0 + t * b.repr a 1, b.repr 1 0 * b.repr a 1 - b.repr 1 1 * b.repr a 0, ?_⟩⟩
    have h := congr((($h : ℤ) : 𝓞 k))
    push_cast at h ⊢
    linear_combination e a - (s * b.repr a 0 + t * b.repr a 1) * e 1 + (b.repr a 0 * b 0 + b.repr a 1 * b 1) * h
  rcases lt_trichotomy (emb k w).im 0 with h | h | h
  · exact ⟨-w, by simpa, fun a => let ⟨m, n, e⟩ := hw a; ⟨m, -n, by simpa⟩⟩
  · have := IsImaginaryQuadratic.complex (k := k)
    refine (IsTotallyComplex.complexEmbedding_not_isReal (emb k) (ComplexEmbedding.isReal_iff.2 ?_)).elim
    refine IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 k)) (RingHom.ext fun a => Complex.conj_eq_iff_im.2 ?_)
    obtain ⟨m, n, rfl⟩ := hw a
    simp [h]
  · exact ⟨w, h, hw⟩

variable (k) in
def intGen : 𝓞 k := (exists_omega k).choose

variable (k) in
theorem im_intGen_pos : 0 < (emb k (intGen k)).im := (exists_omega k).choose_spec.1

theorem exists_int_coords (a : 𝓞 k) : ∃ m n : ℤ, a = m + n * intGen k := (exists_omega k).choose_spec.2 a

theorem exists_rat_coords (a : k) : ∃ m n : ℚ, a = m + n * (intGen k : k) := by
  obtain ⟨q, hq, h⟩ := exists_isInt_natCast_mul (principal k a)
  obtain ⟨b, hb⟩ := (isInt_principal_iff (a := q * a)).1 (by simpa using h)
  obtain ⟨m, n, rfl⟩ := exists_int_coords b
  refine ⟨m / q, n / q, ?_⟩
  simp only [map_add, map_mul, map_intCast] at hb
  push_cast; field_simp; linear_combination -hb

theorem emb_im_eq_zero_iff {a : k} : (emb k a).im = 0 ↔ ∃ m : ℚ, a = m := by
  refine ⟨fun h => ?_, by rintro ⟨m, rfl⟩; simp⟩
  obtain ⟨m, n, rfl⟩ := exists_rat_coords a
  obtain rfl : n = 0 := by simpa [(im_intGen_pos k).ne'] using h
  exact ⟨m, by simp⟩

theorem principal_mem_realAdeles_iff {a : k} : principal k a ∈ realAdeles k ↔ ∃ m : ℚ, a = m :=
  ⟨fun h => emb_im_eq_zero_iff.1 (mem_realAdeles_iff.1 h).1, fun ⟨m, h⟩ => h ▸ ratCast_mem_realAdeles m⟩

theorem isMul_coords_iff (hq : q ≠ 0) (hx : x ∈ realAdeles k) (hy : y ∈ realAdeles k) :
    IsMul q (x + y * principal k (intGen k)) ↔ IsMul q x ∧ IsMul q y := by
  have hw := isInt_principal (intGen k)
  refine ⟨fun h => ?_, fun h => h.1.add (h.2.mul_right hw)⟩
  suffices IsMul q y from ⟨by simpa using h.sub (this.mul_right hw), this⟩
  obtain ⟨a, ha⟩ := (mem_realAdeles_iff.1 hx).2 q hq
  obtain ⟨b, hb⟩ := (mem_realAdeles_iff.1 hy).2 q hq
  obtain ⟨c, hc⟩ := (isMul_principal_iff hq (a := a + b * (intGen k : k))).1 (by
    convert (h.sub ha).sub (hb.mul_right hw) using 1; rw [map_add, map_mul]; ring)
  obtain ⟨m, n, rfl⟩ := exists_int_coords c
  obtain rfl : b = q * n := by
    have : (b : ℝ) = q * n := mul_right_cancel₀ (im_intGen_pos k).ne' (by simpa [mul_assoc] using congr((emb k $hc).im))
    exact_mod_cast this
  simpa using hb.add ((isMul_self q).mul_right (isInt_intCast n))

omit [IsImaginaryQuadratic k] in
theorem RingAux.exists_snd_eq {s : Set (Adele k)} (hs : IsCompact s) (h : ∀ q ≠ 0, ∃ y ∈ s, IsMul q (x - y)) : ∃ y ∈ s, y.2 = x.2 :=
  (hs.image continuous_snd).isClosed.closure_subset ((mem_closure_iff_nhds_basis (fin_nhds_basis x)).2 fun q hq =>
    let ⟨y, hy, h⟩ := h q hq; ⟨_, ⟨y, hy, rfl⟩, h⟩)

theorem RingAux.exists_real_coords (x : Adele k) : ∃ a ∈ realAdeles k, ∃ b ∈ realAdeles k, x = a + b * principal k (intGen k) := by
  wlog h : IsInt x generalizing x
  · obtain ⟨q, hq, h⟩ := exists_isInt_natCast_mul x
    obtain ⟨a, ha, b, hb, e⟩ := this _ h
    have r : principal k (q : k)⁻¹ ∈ realAdeles k := by simpa using ratCast_mem_realAdeles (k := k) (q : ℚ)⁻¹
    exact ⟨_, mul_mem r ha, _, mul_mem r hb, by
      linear_combination principal k (q : k)⁻¹ * e - x * natCast_mul_principal_inv (k := k) hq⟩
  have c := (isCompact_box (k := k) 0).inter_right isClosed_realAdeles
  obtain ⟨_, ⟨⟨a, b⟩, hab, rfl⟩, e⟩ := exists_snd_eq (x := x)
    ((c.prod c).image (f := fun y => y.1 + y.2 * principal k (intGen k)) (by fun_prop)) fun q hq => by
      obtain ⟨a, ha⟩ := h.exists_sub_isMul hq
      obtain ⟨m, n, rfl⟩ := exists_int_coords a
      have r (m : ℤ) : ((0 : ℂ), (m : Adele k).2) ∈ {x : Adele k | IsInt x ∧ ‖x.1‖ ≤ 0} ∩ realAdeles k :=
        ⟨⟨isInt_intCast m, by simp⟩, ofReal_mem_realAdeles 0 (intCast_mem _ m)⟩
      simp only [map_add, map_mul, map_intCast] at ha
      exact ⟨_, ⟨(_, _), ⟨r m, r n⟩, rfl⟩, ha⟩
  refine ⟨_, ofReal_mem_realAdeles (x.1.re - x.1.im / (emb k (intGen k)).im * (emb k (intGen k)).re) hab.1.2,
    _, ofReal_mem_realAdeles (x.1.im / (emb k (intGen k)).im) hab.2.2, Prod.ext (Complex.ext ?_ ?_) e.symm⟩
  · simp
  · simp [(im_intGen_pos k).ne']

variable (k) in
theorem exists_coords : ∃ e : Adele k ≃L[realAdeles k] realAdeles k × realAdeles k,
    ∀ y, e.symm y = y.1.1 + y.2.1 * principal k (intGen k) := by
  let L : realAdeles k × realAdeles k →ₗ[realAdeles k] Adele k :=
    { toFun y := y.1.1 + y.2.1 * principal k (intGen k)
      map_add' a b := by simp only [Prod.fst_add, Prod.snd_add, Subring.coe_add]; ring
      map_smul' c a := by change c.1 * a.1.1 + c.1 * a.2.1 * _ = c.1 * (_ + _); ring }
  have c : Continuous L := by change Continuous fun y : realAdeles k × realAdeles k => y.1.1 + y.2.1 * _; fun_prop
  have s : Function.Surjective L := fun x => let ⟨a, ha, b, hb, e⟩ := exists_real_coords x; ⟨(⟨a, ha⟩, ⟨b, hb⟩), e.symm⟩
  have i : Function.Injective L := (injective_iff_map_eq_zero L).2 fun ⟨⟨a, ha⟩, b, hb⟩ h => by
    change a + b * _ = 0 at h
    obtain rfl : b = 0 := by
      refine Prod.ext (Complex.ext ?_ (mem_realAdeles_iff.1 hb).1)
        (snd_eq_zero_of_isMul fun q hq => ((isMul_coords_iff hq ha hb).1 (h ▸ isMul_zero q)).2)
      simpa [(mem_realAdeles_iff.1 ha).1, (mem_realAdeles_iff.1 hb).1, (im_intGen_pos k).ne'] using congr(($h).1.im)
    obtain rfl : a = 0 := by simpa using h
    rfl
  let e := LinearEquiv.ofBijective L ⟨i, s⟩
  exact ⟨⟨e.symm, e.toEquiv.continuous_symm_iff.2 (L.toAddMonoidHom.isOpenMap_of_sigmaCompact s c), c⟩, fun _ => rfl⟩

variable (k) in
def coords : Adele k ≃L[realAdeles k] realAdeles k × realAdeles k := (exists_coords k).choose

theorem coords_symm_apply (y) : (coords k).symm y = y.1.1 + y.2.1 * principal k (intGen k) :=
  (exists_coords k).choose_spec y

theorem mem_realAdeles_iff_coords : x ∈ realAdeles k ↔ (coords k x).2 = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [(coords k).eq_symm_apply (x := (⟨x, h⟩, 0)) (y := x) |>.1 (by simp [coords_symm_apply])]
  · rw [← (coords k).symm_apply_apply x, coords_symm_apply, h]; simp

theorem inv_mem_realAdeles {t : (Adele k)ˣ} (h : t.1 ∈ realAdeles k) : t⁻¹.1 ∈ realAdeles k := by
  have := mem_realAdeles_iff_coords.1 (one_mem (realAdeles k))
  rw [← show (⟨t.1, h⟩ : realAdeles k) • t⁻¹.1 = 1 from t.mul_inv, map_smul] at this
  exact mem_realAdeles_iff_coords.2 (Subtype.ext (t.mul_right_eq_zero.1 (congrArg Subtype.val this)))

theorem RingAux.norm_emb_sq (a : k) : ‖emb k a‖ ^ 2 = |Algebra.norm ℚ a| := by
  have := IsImaginaryQuadratic.complex (k := k)
  have : Subsingleton (InfinitePlace k) := Fintype.card_le_one_iff_subsingleton.1 (by
    have := InfinitePlace.sum_mult_eq (K := k)
    simp [IsImaginaryQuadratic.degree, IsTotallyComplex.mult_eq] at this; omega)
  rw [← InfinitePlace.prod_eq_abs_norm, Fintype.prod_subsingleton _ (InfinitePlace.mk (emb k)), IsTotallyComplex.mult_eq]; rfl

theorem ideleNorm_principal {a : k} (h : a ≠ 0) : ideleNorm (principal k a) = 1 := by
  change ‖emb k a‖ ^ 2 * ‖algebraMap k (FiniteAdeleRing (𝓞 k) k) a‖ = 1
  rw [norm_emb_sq, NumberField.FiniteAdeleRing.coe_norm_eq_inv_abs_norm h]
  simp [h]

theorem finNorm_ratCast {a : ℚ} (h : a ≠ 0) : ‖(principal k a).2‖ = ((a : ℝ) ^ 2)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by simpa [ideleNorm] using ideleNorm_principal (a := (a : k)) (by simpa))

theorem ideleNorm_realUnit (z : ℝ) (d) : ideleNorm (realUnit k z d).1 = (Real.exp z / d.1) ^ 2 := by
  change ‖(Real.exp z : ℂ)‖ ^ 2 * ‖(principal k d.1).2‖ = _
  rw [finNorm_ratCast d.2.ne', Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring

theorem one_le_norm_emb {a : k} (h : IsInt (principal k a)) (ha : a ≠ 0) : 1 ≤ ‖emb k a‖ := by
  have := ideleNorm_principal ha
  exact (one_le_sq_iff₀ (norm_nonneg _)).1 (this.ge.trans (mul_le_of_le_one_right (sq_nonneg _) h.finNorm_le))

theorem card_integers_le (R : ℝ) (hR : 1 ≤ R) (s : Finset k) (h : ∀ a ∈ s, IsInt (principal k a) ∧ ‖emb k a‖ ≤ R) :
    s.card ≤ 100 * R ^ 2 := by
  let M := ⌈2 * R⌉₊
  have m (t : ℝ) (ht : |t| ≤ R) : ⌊2 * t⌋ ∈ Finset.Icc (-M : ℤ) M := by
    have := Nat.le_ceil (2 * R)
    rw [abs_le] at ht
    rw [Finset.mem_Icc, Int.le_floor, Int.floor_le_iff]; push_cast; constructor <;> linarith
  have := Finset.card_le_card_of_injOn (s := s) (t := Finset.Icc (-M : ℤ) M ×ˢ Finset.Icc (-M : ℤ) M)
    (fun a => (⌊2 * (emb k a).re⌋, ⌊2 * (emb k a).im⌋))
    (fun a ha => Finset.mem_product.2 ⟨m _ ((Complex.abs_re_le_norm _).trans (h a ha).2),
      m _ ((Complex.abs_im_le_norm _).trans (h a ha).2)⟩) fun a ha b hb e => by
      by_contra ne
      have h1 := abs_lt.1 (Int.abs_sub_lt_one_of_floor_eq_floor (congrArg Prod.fst e))
      have h2 := abs_lt.1 (Int.abs_sub_lt_one_of_floor_eq_floor (congrArg Prod.snd e))
      have := (one_le_norm_emb (by simpa using (h a ha).1.sub (h b hb).1) (sub_ne_zero.2 ne)).trans
        (Complex.norm_le_abs_re_add_abs_im _)
      rw [map_sub, Complex.sub_re, Complex.sub_im] at this
      grind
  rw [Finset.card_product, show (Finset.Icc (-M : ℤ) M).card = 2 * M + 1 by simp; omega] at this
  have hM : (M : ℝ) < 2 * R + 1 := Nat.ceil_lt_add_one (by linarith)
  calc (s.card : ℝ) ≤ (2 * M + 1) * (2 * M + 1) := mod_cast this
    _ ≤ (10 * R) * (10 * R) := by gcongr <;> linarith
    _ = _ := by ring

theorem finite_principal_preimage {s : Set (Adele k)} (h : IsCompact s) : (principal k ⁻¹' s).Finite := by
  obtain ⟨q, R, hq, h⟩ := exists_box_superset h
  refine Set.Finite.of_finite_image (f := ((q : k) * ·)) (Set.not_infinite.1 fun i => ?_) (mul_right_injective₀ (by simpa)).injOn
  obtain ⟨n, hn⟩ := exists_nat_gt (100 * max 1 (q * R) ^ 2)
  obtain ⟨t, ht, rfl⟩ := i.exists_subset_card_eq n
  refine hn.not_ge (card_integers_le _ (le_max_left _ _) t fun b hb => ?_)
  obtain ⟨a, ha, rfl⟩ := ht hb
  exact ⟨by simpa using (h _ ha).1, le_max_of_le_right (by simpa using mul_le_mul_of_nonneg_left (h _ ha).2 q.cast_nonneg)⟩

variable (k) in
theorem exists_covering_radius : ∃ R : ℝ, 0 < R ∧ ∀ q : ℕ, q ≠ 0 → ∀ x : Adele k, ∃ a : k,
    IsMul q (x - principal k a) ∧ ‖x.1 - emb k a‖ ≤ R * q := by
  refine ⟨1 + ‖emb k (intGen k)‖, by positivity, fun q hq x => ?_⟩
  have key (y) (hy : y ∈ realAdeles k) : ∃ a : k, IsInt (y - principal k a) ∧ ‖(y - principal k a).1‖ ≤ 1 := by
    obtain ⟨a, h, h0, h1⟩ := (existsUnique_rat hy).exists
    refine ⟨a, h, (Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
    simpa [(mem_realAdeles_iff.1 hy).1, abs_of_nonneg h0] using h1.le
  obtain ⟨y, hy, z, hz, e⟩ := exists_real_coords (principal k (q : k)⁻¹ * x)
  obtain ⟨a, ha, ha'⟩ := key y hy
  obtain ⟨b, hb, hb'⟩ := key z hz
  have : x - principal k (q * (a + b * intGen k)) = q * (y - principal k a + (z - principal k b) * principal k (intGen k)) := by
    simp only [map_mul, map_add, map_natCast]; linear_combination q * e - x * natCast_mul_principal_inv (k := k) hq
  refine ⟨_, this ▸ (isMul_self q).mul_right (ha.add (hb.mul (isInt_principal _))), ?_⟩
  rw [← principal_fst, ← Prod.fst_sub, this, Prod.fst_mul, norm_mul, Prod.fst_natCast, Complex.norm_natCast, mul_comm]
  gcongr
  exact norm_add_le_of_le ha' ((norm_mul _ _).trans_le (mul_le_of_le_one_left (norm_nonneg _) hb'))

end AutomorphicGLn.Family

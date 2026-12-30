import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.SeparatingCoordinate.Defs
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.SeparatingCoordinate.Means
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Separation.GenericPeriods

namespace SteinbergRankThree.Separation.SeparatingCoordinate
open Filter Topology GaussianFoundations Maass RankTwoForms Half Coordinates Coordinates.Separate

variable [Datum] {N : ℕ}

theorem exists_real_near (h : N ≠ 0) {m : M3 ℚ_[ℓ]} {O} (o : O ∈ 𝓝 m) :
    ∃ R, ∀ u, ∃ a : D, matL a ∈ O ∧ addr a + u ∈ Addr.multiples N ∧ Separation.size (addr a + u) ≤ R := by
  have v : ∀ᶠ x in 𝓝 0, ∀ c ∈ Metric.closedBall (0 : ℚ_[ℓ]) 1, m + c • x ∈ O :=
    (isCompact_closedBall ..).eventually_forall_of_forall_eventually fun c _ =>
      (Continuous.tendsto' (f := fun y : M3 ℚ_[ℓ] × ℚ_[ℓ] => m + y.2 • y.1) (by fun_prop) _ _ (by simp)) o
  obtain ⟨C, c, k⟩ := exists_compact_addr v
  obtain ⟨F, -, f⟩ := exists_cosets h c
  choose n n0 i using exists_nsmul_mem_multiples h
  obtain ⟨q, q0, d⟩ : ∃ q ≠ 0, ∀ x ∈ F, n x ∣ q := ⟨_, Finset.prod_ne_zero_iff.2 fun x _ => n0 x, fun _ => Finset.dvd_prod_of_mem n⟩
  obtain ⟨R, r⟩ := c.bddAbove_image (f := fun x => Separation.size (q • x)) (continuous_size.comp (continuous_nsmul q)).continuousOn
  refine ⟨R, fun u => ?_⟩
  obtain ⟨u, rfl⟩ := exists_nsmul_eq q0 u
  obtain ⟨a, x, y⟩ := k u (-(q : ℚ_[ℓ])⁻¹ • m)
  obtain ⟨b, j, l⟩ := f _ x
  refine ⟨q • a, ?_⟩
  rw [map_nsmul, map_nsmul, ← nsmul_add]
  refine ⟨?_, ?_, r ⟨_, x, rfl⟩⟩
  · rw [← Nat.cast_smul_eq_nsmul ℚ_[ℓ]]; simpa [q0] using y q (by simpa using IsUltrametricDist.norm_natCast_le_one _ q)
  · obtain ⟨e, rfl⟩ := d b j
    rw [← sub_add_cancel (addr a + u) b, nsmul_add, mul_nsmul b]
    exact add_mem (nsmul_mem l _) (nsmul_mem (i b) _)

variable {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {p : Pattern K} {f : Addr × Addr → ℝ} {h : Addr}

def Period (p : Pattern K) (h : Addr) : Prop := Agree (fun y : AffineLeaf => (p.pull 1 h).value y.1 y.2) fun y => p.value y.1 y.2

theorem isClosed_period (p : Pattern K) : IsClosed {h | Period p h} := isClosed_iff_frequently.2 fun h k => agree_iff.2 fun ε e => by
  obtain ⟨u, a, b⟩ := (k.and_eventually (Metric.equicontinuousAt_iff_right.1
    (p.equicontinuous_value (continuous_const (y := 1)) continuous_id continuous_zero continuous_zero h) _ (half_pos e))).exists
  simp only [Pi.zero_apply, Pattern.scale_zero, id] at b
  exact (agree_iff.1 a _ (half_pos e)).mono fun y l => (dist_triangle ..).trans_lt ((add_lt_add (b y) l).trans_eq (add_halves ε))

theorem exists_not_period (b : p.Basic) (n : N ≠ 0) {v : RealAddress} (z : v ≠ 0) : ∃ d : Dˣ, addr d ∈ Addr.multiples N ∧ ¬Period p (addr d * re v) := by
  by_contra! k
  have c : Set.EqOn (fun x => Period p (x * re v)) (fun _ => True) (Addr.multiples N) := fun x m => eq_true <| by
    refine ((isClosed_period p).preimage (continuous_mul_const (re v))).closure_subset_iff.2 ?_
      (denseRange_addr.subset_closure_image_preimage_of_isOpen (Addr.isOpen_multiples n) m)
    rintro _ ⟨d, m, rfl⟩
    obtain rfl | e := eq_or_ne d 0
    exacts [by simp [Period, Agree], k (.mk0 d e) m]
  refine z (re_injective ((b.eq_zero fun d => ?_).trans re.map_zero.symm))
  rw [← realAddress_add_addrFinitePart (addr d), add_mul, finite_mul_re (addrFinitePart_mem _), add_zero]
  exact of_eq_true (c (re_mem_multiples _ _))

variable (t : ∀ u, Tendsto (fun z => dist ((p.pull 1 u.1).value z 0) ((p.pull 1 u.2).value z 0)) (generic Hs) (𝓝 (f u)))
include t

theorem exists_far (n : ¬Period p h) : ∃ r > 0, ∃ m, ∃ O ∈ 𝓝 m, ∀ a, matL a ∈ O → r ≤ f (-addr a, h - addr a) := by
  obtain ⟨r, r0, g⟩ := exists_pos (p.pull 1 h).isSlow p.isSlow n
  obtain ⟨𝕜, ⟨z, has⟩, onto⟩ := exists_cubic
  obtain ⟨⟨z, ζ⟩, -, has, s, s0, far⟩ := mem_generic.1 (g.eventually_const_lt (half_lt_self r0)) 𝕜 (z, 0)
    (by rintro (i | i); exacts [has i, zero_mem _]) 1 one_pos
  obtain ⟨m, rfl⟩ := onto z (has <| .inl ·) ζ (has <| .inr ·)
  have c : ∀ᶠ x in 𝓝 m, site z.vec x ∈ disc (site z.vec m) s := eventually_all.2 fun j =>
    (((z.form.continuous_of_finiteDimensional.comp (continuous_apply j.1)).sub (continuous_const (y := z.form (m j.1)))).nnnorm.tendsto' m 0
      (by simp)).eventually_le_const s0
  refine ⟨r / 2, half_pos r0, m, _, c, fun a i => ge_of_tendsto_of_frequently (t _) ?_⟩
  obtain ⟨δ, d, k⟩ := exists_mapsTo_disc (φ := fun y : Hs => (y, site y.vec (matL a))) (𝕜 := ⊥)
    (isFn_id.prodMk (isFn_pi fun j => Hs.isFn_form isFn_id (matL a j))) z s0
  refine (frequently_mem_disc z d).mono fun y j => ?_
  have far : r / 2 < _ := far (Jet.disc_le (by rintro (e | e); exacts [Jet.mem_disc (z := z) e, i e]) le_rfl (k y j))
  rw [dist_comm, ← p.value_rename _ _ a, ← p.value_rename _ (-addr a) a]
  simpa using far.le

theorem sees (per : p.IsPeriodic) (n : ¬Period p h) : Sees f h := by
  obtain ⟨N, z, per⟩ := per
  obtain ⟨r, r0, m, O, o, far⟩ := exists_far t n
  obtain ⟨R, k⟩ := exists_real_near z o
  refine ⟨r, r0, R, fun u => ?_⟩
  obtain ⟨a, i, j, l⟩ := k u
  have e (x) : p.pull 1 (u + x + re (-realPart₂ (addr a + u))) = p.pull 1 (x - addr a) := by
    conv_rhs => rw [← per _ (addrFinitePart_mem_lattice.2 j), Pattern.pull_pull, mul_one, Units.val_one, mul_one, addrFinitePart_apply]
    rw [map_neg]; congr 1; abel
  refine ⟨-realPart₂ (addr a + u), by rwa [norm_neg], (far a i).trans (tendsto_nhds_unique (t _) ((t _).congr fun y => ?_)).le⟩
  rw [e h, ← zero_sub (addr a), ← e 0, add_zero]

end SteinbergRankThree.Separation.SeparatingCoordinate

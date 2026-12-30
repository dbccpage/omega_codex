import Gln.GaussianModel.LanglandsGroup.Group.FrobeniusExistence

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter Topology Set

variable {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {z : Z}

theorem Group.exists_conj_ker {z u : Z} (h : IsConj z u) : ∃ g : Z.ker, g.1 * z * g.1⁻¹ = u := by
  obtain ⟨g, rfl⟩ := isConj_iff.1 h
  refine ⟨⟨_, Z.pos_phase g⟩, ?_⟩
  simp only [Flow.phase_apply, mul_assoc]; rw [Z.real_comm]; group

theorem euler_congr {p₀} {Fr Fr' : ℕ → Z} (h : Zeros.EulerProducts p₀ Fr) (c : ∀ p : ℕ, p.Prime → p₀ ≤ p → IsConj (Fr p) (Fr' p)) :
    Zeros.EulerProducts p₀ Fr' where
  hasLFunctions₂ n π := (h.hasLFunctions₂ n π).imp fun F h => ⟨fun s l => (h.hasProd s l).congr_fun fun p => by
    obtain ⟨g, e⟩ := Group.exists_conj_ker (c p p.2.1 p.2.2)
    have key (a b : Z.ker) (t : ℂ) (e : a = g * b * g⁻¹) : (1 - t • π a).det⁻¹ = (1 - t • π b).det⁻¹ := by
      rw [e, map_mul, ← smul_mul_assoc, Matrix.det_one_sub_mul_comm, mul_smul_comm, ← map_mul, inv_mul_cancel_left]
    refine key _ _ _ (Subtype.ext (show Z.phase (Fr' p) = g.1 * Z.phase (Fr p) * g.1⁻¹ from ?_))
    simp [← e, show Z.phase g = g by simp [Flow.phase_apply, Z.mem_ker.1 g.2]], h.2, h.3, h.4⟩
  chebotarev f k s comm := (h.chebotarev f k s comm).congr' <| by
    have far (u : Z) : ∀ᶠ x in atTop, f (u * Z.real (-x)) = 0 := by
      obtain ⟨b, h⟩ := (s.image Z.continuous_pos).bddBelow
      refine (eventually_gt_atTop (Z.pos u - b)).mono fun x l => image_eq_zero_of_notMem_tsupport fun m => ?_
      have := h ⟨_, m, rfl⟩
      rw [Z.pos_mul, Z.pos_real] at this; linarith
    filter_upwards [(finite_Iio p₀).eventually_all.2 fun p _ => (far (Fr p)).and (far (Fr' p))] with x h
    refine tsum_congr fun p => congrArg _ ?_
    obtain l | l := lt_or_ge p.1 p₀
    · rw [(h p l).1, (h p l).2]
    obtain ⟨g, e⟩ := isConj_iff.1 (c p p.2 l)
    rw [← e, mul_assoc, ← Z.real_comm _ g⁻¹, mul_assoc g, comm g]; simp [mul_assoc]

theorem eventually_isConj (N : Cover Θ Z) (lie : Z.Lie) : ∀ᶠ p in cofinite, ∀ z z', IsFrobenius N p z → IsFrobenius N p z' → IsConj z z' :=
  (eventually_conj N (.id Z) lie).mono fun _ h z z' a b => isConj_iff.2 ((h z z' a b).imp fun _ => Eq.symm)

theorem eventually_euler (lie : Z.Lie) {Fr : ℕ → Z} (h : ∀ᶠ p : Nat.Primes in cofinite, IsFrobenius N p (Fr p)) :
    ∀ᶠ p₀ in atTop, Zeros.EulerProducts p₀ Fr := by
  obtain ⟨D, _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  have zeros := (Motives.GaloisCurveConstruction.arithmetic R).zeros
  obtain ⟨n, θ, pos, k, -⟩ := R.exists_frobenius lie zeros
  filter_upwards [eventually_forall_ge_atTop.2 ((eventually_ge_atTop n).and (eventually_prime (h.and (eventually_isConj N lie))))] with p₀ h
  refine euler_congr (zeros.euler (θ := θ) fun p prime l => ?_) fun p prime l => ?_ <;> obtain ⟨v, e, -⟩ := k p prime (h p l).1
  · exact ⟨pos p, _, e ▸ v.stab_eq⟩
  obtain ⟨f, c⟩ := (h p l).2 prime
  have l := Flow.hasLength_zpowers v.pos
  rw [← v.stab_eq, e, pos] at l
  exact c _ _ (isFrobenius_of_stab R l (v.stab_eq ▸ e ▸ Subgroup.mem_zpowers _) (pos p)) f

theorem dense_frobenius (N : Cover Θ Z) {s : Set Nat.Primes} (m : s ∈ cofinite) {U : Set Z} (n : U ∈ 𝓝 z) :
    ∀ᶠ t in atTop, ∃ p ∈ s, ∃ u, IsFrobenius N p u ∧ u * Z.real (-t) ∈ U := by
  obtain ⟨A, a, B, b, sub⟩ := mem_nhds_prod_iff.1 (continuous_mul.tendsto' (z, 1) z (mul_one z) n)
  obtain ⟨Y, q, lie, k⟩ := exists_lie_hom b
  obtain ⟨M, r⟩ := exists_restricts_hom N q
  obtain ⟨δ, pos, ball⟩ := Metric.mem_nhds_iff.1 (q.isOpenMap.image_mem_nhds a)
  have := M.dense_periods lie (Q := fun y => ∃ p ∈ s, IsConj (q (frob N p)) y) (most_le_likely <| by
    filter_upwards [likely_isFrobenius M, likely_of_ae (D := Θ.primes) (Q := fun x => x.1 ∈ s ∧ ∀ y, IsFrobenius M x.1 y → IsConj (q (frob N x.1)) y)
      (((eventually_isConj M lie).and m).mono fun p h => .of_forall fun _ => ⟨h.2, fun y => h.1 _ y ((isFrobenius_frob N p).restrict r)⟩)] with x h k u m e
    exact ⟨_, k.1, k.2 u (h.2 u m e)⟩) (q z) pos
  refine this.mono fun t ⟨u, w, ⟨p, m, c⟩, c', d⟩ => ?_
  obtain ⟨g, rfl⟩ := q.surjective.exists.1 (isConj_iff.1 c)
  obtain ⟨g', rfl⟩ := q.surjective.exists.1 (isConj_iff.1 c')
  refine ⟨p, m, _, ((isFrobenius_frob N p).conj g).conj g'⁻¹, ?_⟩
  obtain ⟨y, a, e⟩ := @ball (q (g'⁻¹ * (g * frob N p * g⁻¹) * g'⁻¹⁻¹ * Z.real (-t))) <| by
    rw [Metric.mem_ball, ← dist_mul_left (q g'), ← dist_mul_right _ _ (q g')⁻¹, mul_assoc _ g'⁻¹⁻¹, ← Z.real_comm _ g'⁻¹⁻¹]
    simpa only [map_mul, map_inv, inv_inv, q.map_real, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using d
  generalize g'⁻¹ * (g * frob N p * g⁻¹) * g'⁻¹⁻¹ * Z.real (-t) = x at e
  simpa using @sub (y, y⁻¹ * x) ⟨a, k _ (by simp [e])⟩

theorem mem_of_frobenius (N : Cover Θ Z) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (γ : Z →ₜ* G)
    {C : Set G} (c : IsClosed C) (h : ∀ᶠ p in cofinite, ∀ u, IsFrobenius N p u → γ u ∈ C) (z) : γ z ∈ C := by
  by_contra n
  obtain ⟨A, a, B, b, sub⟩ := mem_nhds_prod_iff.1 (continuous_mul.tendsto' (γ z, 1) _ (mul_one _) (c.isOpen_compl.mem_nhds n))
  obtain ⟨n, back, p, h, u, f, near⟩ := (((mapClusterPt_one_atTop_pow (γ (Z.real 1))).frequently b).and_eventually
    (tendsto_natCast_atTop_atTop.eventually (dense_frobenius N h (γ.continuous.tendsto z a)))).exists
  refine @sub (_, _) ⟨near, back⟩ ?_
  simpa [← map_pow, ← Z.real_nat_mul, Z.real_neg] using h u f

end LanglandsGroupTheory

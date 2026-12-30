import Gln.Reciprocity.FontaineMazur.Automorphy.Basic.Oscillation

noncomputable section

open NumberField Matrix Filter Topology

namespace FontaineMazurTheory.Automorphy

variable {K : Type} [Field K] [NumberField K] {n N m : ℕ} {g h u : G K n} {v : Place K}

@[fun_prop] theorem continuous_at (v : Place K) : Continuous (at_ v) :=
  (RestrictedProduct.continuous_eval v).comp continuous_snd

theorem norm_natCast_lt_one_iff : ‖(N : v.adicCompletion K)‖ < 1 ↔ Divides v N := by
  rw [Divides, ← FinitePlace.norm_lt_one_iff_mem K v]; simp

theorem norm_natCast_eq_one (hv : ¬Divides v N) : ‖(N : v.adicCompletion K)‖ = 1 :=
  (IsUltrametricDist.norm_natCast_le_one ..).eq_of_not_lt (mt norm_natCast_lt_one_iff.1 hv)

theorem tendsto_norm_natCast (v : Place K) : Tendsto (fun N : ℕ => ‖(N : v.adicCompletion K)‖) divisible (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun _ => ha.trans_le (norm_nonneg _), fun ε hε => ?_⟩
  obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one hε (norm_natCast_lt_one_iff.2 (Ideal.absNorm_mem v.asIdeal))
  filter_upwards [eventually_dvd (pow_pos (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot)) e)]
  rintro _ ⟨k, rfl⟩
  rw [Nat.cast_mul, norm_mul, Nat.cast_pow, norm_pow]
  exact (mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one ..)).trans_lt he

theorem isUnit_natCast (hN : 0 < N) : IsUnit (N : Adele K) :=
  map_natCast (LocalHarmonicAnalysis.FlathNumberField.φK K) N ▸ (Ne.isUnit (mod_cast hN.ne')).map _

theorem norm_natCast_pos (v : Place K) (hN : 0 < N) : 0 < ‖(N : v.adicCompletion K)‖ :=
  norm_pos_iff.2 (map_natCast (at_ v) N ▸ ((isUnit_natCast hN).map (at_ v)).ne_zero)

theorem eventually_norm_at_le (x : Adele K) : ∀ᶠ v in cofinite, ‖at_ v x‖ ≤ 1 :=
  x.2.2.mono fun _ h => Valued.toNormedField.norm_le_one_iff.2 h

theorem eventually_integral_nsmul (x : Adele K) : ∀ᶠ N : ℕ in divisible, ∀ v, ‖at_ v (N • x)‖ ≤ 1 := by
  filter_upwards [(eventually_cofinite.1 (eventually_norm_at_le x)).eventually_all.2 fun v _ =>
    ((tendsto_norm_natCast v).mul_const ‖at_ v x‖).eventually_le_const (u := 1) (by simp)] with N hN v
  rw [map_nsmul, nsmul_eq_mul, norm_mul]
  exact (em _).elim (mul_le_one₀ (IsUltrametricDist.norm_natCast_le_one ..) (norm_nonneg _)) (hN v)

theorem eventually_sizeLE (x : Matrix (Fin n) (Fin n) (Adele K)) : ∀ᶠ N in divisible, SizeLE N x := by
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => eventually_integral_nsmul (x i j),
    eventually_ge (archNorm x)] with N h h' using ⟨fun v i j => h i j v, h'⟩

theorem eventually_mem_ball (g : G K n) : ∀ᶠ N in divisible, g ∈ ball K n N :=
  (eventually_sizeLE _).and (eventually_sizeLE _)

theorem isOpen_multiples (hN : 0 < N) : IsOpen {x : Adele K | ∀ v, ‖at_ v x‖ ≤ ‖(N : v.adicCompletion K)‖} := by
  obtain ⟨y, hy⟩ := (isUnit_natCast (K := K) hN).exists_right_inv
  convert (AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄ (K := K)).preimage (f := fun x : Adele K => (y * x).2) (by fun_prop) using 1
  ext x
  refine forall_congr' fun v => Iff.trans ?_ (mul_le_iff_le_one_right (b := ‖at_ v (y * x)‖) (norm_natCast_pos v hN))
  rw [← norm_mul, ← map_natCast (at_ v), ← map_mul, ← mul_assoc, hy, one_mul]

theorem eventually_hasLevel (hN : 0 < N) : ∀ᶠ g : G K n in 𝓝 1, HasLevel N g := by
  have h : ∀ᶠ g : G K n in 𝓝 1, ∀ i j v, ‖at_ v ((g.val - 1) i j)‖ ≤ ‖(N : v.adicCompletion K)‖ :=
    eventually_all.2 fun i => eventually_all.2 fun j => ((isOpen_multiples hN).preimage
      ((Units.continuous_val.sub continuous_const).matrix_elem i j)).mem_nhds (by simp)
  filter_upwards [h, (continuous_inv.tendsto' 1 1 inv_one).eventually h] with g h h'
  exact ⟨fun v i j => h i j v, .of_sub_one fun v => (finNorm_le_iff (norm_nonneg _)).2 fun i j => h' i j v⟩

theorem isClopen_hasLevel (hN : 0 < N) : IsClopen {g : G K n | HasLevel N g} :=
  have := (levelGroup K n N).isOpen_of_mem_nhds (eventually_hasLevel hN)
  ⟨Subgroup.isClosed_of_isOpen _ this, this⟩

theorem near_mem_nhds (hN : 0 < N) : near K n N ∈ 𝓝 1 :=
  (eventually_hasLevel hN).and (((continuous_displacement.tendsto 1).const_mul (N : ℝ)).eventually_le_const (by simp))

theorem eventually_inv_mul_mem_near (hN : 0 < N) (g : G K n) : ∀ᶠ y in 𝓝 g, g⁻¹ * y ∈ near K n N :=
  (continuous_const_mul g⁻¹).tendsto' g 1 (by simp) (near_mem_nhds hN)

theorem isClosed_near (hN : 0 < N) : IsClosed (near K n N) :=
  (isClopen_hasLevel hN).1.inter (isClosed_le (continuous_displacement.const_mul _) continuous_const)

theorem isCompact_sizeLE (hN : 0 < N) : IsCompact {x : Matrix (Fin n) (Fin n) (Adele K) | SizeLE N x} := by
  obtain ⟨y, hy⟩ := (isUnit_natCast (K := K) hN).exists_left_inv
  have h := (((isCompact_closedBall (0 : LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K) N).prod ((AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄ (K := K)).image
    (continuous_const_mul y.2))).matrix (m := Fin n) (n := Fin n))
  refine h.of_isClosed_subset ?_ fun x hx i j => ⟨mem_closedBall_zero_iff.2 ((le_archNorm x i j).trans hx.2),
    (N • x i j).2, fun v => hx.1 v i j, by
      change (y * N • x i j).2 = _
      rw [nsmul_eq_mul, ← mul_assoc, hy, one_mul]⟩
  simp only [show ∀ x : Matrix (Fin n) (Fin n) (Adele K), SizeLE N x ↔ _ ∧ _ from fun _ => ⟨fun h => ⟨h.1, h.2⟩,
    fun h => ⟨h.1, h.2⟩⟩, Set.setOf_and, IsIntegral, Set.setOf_forall]
  exact (isClosed_iInter fun v => isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_le ((continuous_at v).comp ((continuous_nsmul N).matrix_elem i j)).norm continuous_const).inter
    (isClosed_le continuous_archNorm continuous_const)

theorem isCompact_ball (hN : 0 < N) : IsCompact (ball K n N) :=
  Units.isClosedEmbedding_embedProduct.isCompact_preimage ((isCompact_sizeLE (K := K) (n := n) hN).prod
    (MulOpposite.opHomeomorph.symm.isCompact_preimage.2 (isCompact_sizeLE (K := K) (n := n) hN)))

theorem isCompact_near (hN : 2 ≤ N) : IsCompact (near K n N) :=
  (isCompact_ball two_pos).of_isClosed_subset (isClosed_near (by omega)) (near_subset_ball hN le_rfl)

private theorem eventually_subset {C : Set (G K n)} (hC : IsCompact C) {S : ℕ → Set (G K n)}
    (mono : ∀ N M, N ∣ M → 0 < M → S N ⊆ S M) (h : ∀ g ∈ C, ∃ N > 0, S N ∈ 𝓝 g) : ∀ᶠ N in divisible, C ⊆ S N :=
  hC.induction_on (p := fun C => ∀ᶠ N in divisible, C ⊆ S N) (by simp) (fun _ _ h k => k.mono fun _ => h.trans)
    (fun _ _ h k => (h.and k).mono fun _ => Set.union_subset_iff.2) fun g hg =>
    let ⟨N, pos, mem⟩ := h g hg
    ⟨S N, nhdsWithin_le_nhds mem, eventually_divisible.2 ⟨N, pos, fun M p d => mono N M d p⟩⟩

theorem eventually_subset_ball {C : Set (G K n)} (hC : IsCompact C) : ∀ᶠ N in divisible, C ⊆ ball K n N := by
  refine eventually_subset hC (fun _ _ => ball_mono) fun g _ => ?_
  obtain ⟨N, hg, pos⟩ := ((eventually_mem_ball g).and (eventually_ge_nat 1)).exists
  exact ⟨N * 2, by omega, (eventually_inv_mul_mem_near two_pos g).mono fun y hy =>
    mul_inv_cancel_left g y ▸ mul_mem_ball hg (near_subset_ball le_rfl le_rfl hy)⟩

theorem eventually_near_subset {U : Set (G K n)} (hU : U ∈ 𝓝 1) : ∀ᶠ N in divisible, near K n N ⊆ U := by
  have one (g : G K n) (h : ∀ᶠ N in divisible, g ∈ near K n N) : g = 1 := by
    refine Units.ext (sub_eq_zero.1 (Matrix.ext fun i j => Prod.ext (norm_le_zero_iff.1 ((le_archNorm ..).trans ?_))
      (AutomorphicRepresentationsGL.ext_ev fun v => norm_le_zero_iff.1 (ge_of_tendsto (tendsto_norm_natCast v) (h.mono fun N h => h.1.le v i j)))))
    by_contra! pos
    obtain ⟨N, hN, le⟩ := (h.and (eventually_ge (2 / displacement g))).exists
    linarith [hN.2, (div_le_iff₀ (c := displacement g) pos).1 le]
  have := eventually_subset ((isCompact_ball (K := K) (n := n) two_pos).diff (isOpen_interior (s := U)))
    (S := fun N => (near K n N)ᶜ) (fun _ _ d p => Set.compl_subset_compl.2 (near_anti d p)) fun g hg => by
      obtain ⟨N, hN, pos⟩ := ((not_eventually.1 fun h => hg.2 ((one g h).symm ▸ mem_interior_iff_mem_nhds.2 hU)).and_eventually
        (eventually_ge_nat 1)).exists
      exact ⟨N, pos, (isClosed_near pos).compl_mem_nhds hN⟩
  filter_upwards [this, eventually_ge_nat 2] with N h two g hg
  exact interior_subset (by_contra fun k => h ⟨near_subset_ball two le_rfl hg, k⟩ hg)

protected theorem HasOscillation.continuous {M : ℝ} {F : G K n → ℂ} (hF : HasOscillation N m M F) (hm : 0 < m) (hN : 0 < N) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun g => tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm'
    ((eventually_inv_mul_mem_near hN g).mono fun y hy => ?_)
    (Continuous.tendsto' (f := fun y => N * displacement (g⁻¹ * y) * M) (by fun_prop) g 0 (by simp)))
  simpa using hF.norm_sub_le hm hy g

end FontaineMazurTheory.Automorphy

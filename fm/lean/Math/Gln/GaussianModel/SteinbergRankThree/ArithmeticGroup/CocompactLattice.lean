import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Modulus

namespace SteinbergRankThree

open NumberField Filter Topology MeasureTheory Function
open scoped MatrixGroups Pointwise

variable [Datum]

private theorem cG : Continuous fun g : G => g.1.1 := Units.continuous_val.comp continuous_subtype_val
private theorem cS : Continuous fun s : SL(3, ℚ_[ℓ]) => s.1 := continuous_subtype_val

theorem Γ.finite {C : Set G} {C' : Set SL(3, ℚ_[ℓ])} (h : IsCompact C) (h' : IsCompact C') : {γ : Γ | toG γ ∈ C ∧ toSL γ ∈ C'}.Finite :=
  ((finite_addr (h.image cG) (h'.image cS)).preimage (Units.val_injective.comp Subtype.val_injective).injOn).subset
    fun _ m => ⟨⟨_, m.1, rfl⟩, _, m.2, rfl⟩

instance Addr.noncompactSpace : NoncompactSpace Addr := ⟨fun h =>
  Set.infinite_of_injective_forall_mem (Nat.cast_injective (R := D))
    (fun n => by exact ⟨trivial, n, mem_closedBall_zero_iff.2 (IsUltrametricDist.norm_natCast_le_one _ n), by simp⟩)
    (finite_addr h ((isCompact_closedBall 0 1).image (continuous_algebraMap ℚ_[ℓ] _)))⟩

theorem Addr.minkowski : ∃ (C : Set Addr) (C' : Set (M3 ℚ_[ℓ])), IsCompact C ∧ IsCompact C' ∧
    ∀ f : Addr →+ Addr, Continuous f → (∀ s, volume (f '' s) = volume s) → ∃ δ : Dˣ, addr δ ∈ f '' C ∧ matL δ ∈ C' := by
  obtain ⟨C, c, n⟩ := exists_compact_mem_nhds (0 : Addr)
  obtain ⟨C', c', k⟩ := exists_compact_matL n
  obtain ⟨S, -, s, l⟩ := isOpen_univ.exists_lt_isCompact (μ := (volume : Measure Addr)) (r := volume C) (by simpa using c.measure_lt_top)
  refine ⟨S + -S, -C' + C', s.add s.neg, c'.neg.add c', fun f t v => ?_⟩
  by_contra! no
  let P (a : matL ⁻¹' C') := C ∩ (-addr a + ·) ⁻¹' (f '' S)
  have d : Pairwise (Disjoint on P) := fun a b ne => Set.disjoint_left.2 fun u ⟨_, x, p, e⟩ ⟨_, y, q, e'⟩ =>
    no (.mk0 (-a + b) fun e => ne (Subtype.ext (neg_add_eq_zero.1 e)))
      ⟨x + -y, Set.add_mem_add p (Set.neg_mem_neg.2 q), by simp only [map_add, map_neg, e, e', Units.val_mk0]; abel⟩
      (by rw [Units.val_mk0, map_add, map_neg]; exact Set.add_mem_add (Set.neg_mem_neg.2 a.2) b.2)
  refine l.not_ge ?_
  calc volume S ≤ volume (⋃ a : matL ⁻¹' C', (addr a + ·) ⁻¹' P a) := (v S).ge.trans <| measure_mono fun u m => by
        obtain ⟨a, p, q⟩ := k u 0
        exact Set.mem_iUnion.2 ⟨⟨a, by simpa using q⟩, p, by rwa [Set.mem_preimage, neg_add_cancel_left]⟩
    _ ≤ ∑' a, volume (P a) := (measure_iUnion_le _).trans_eq (tsum_congr fun _ => measure_preimage_add ..)
    _ = volume (⋃ a, P a) := (measure_iUnion d fun _ => c.measurableSet.inter (measurable_const_add _ (s.image t).measurableSet)).symm
    _ ≤ _ := measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_left)

private theorem bounded {A : Type} [Ring A] [TopologicalSpace A] [T1Space A] [ContinuousMul A] (φ : Dˣ →* Aˣ) {X : Set A} (c : IsCompact X)
    {F : Set Dˣ} (f : F.Finite) : ∃ C, IsCompact C ∧ ∀ a b x, (φ a * x).1 ∈ X → (x⁻¹ * φ b).1 ∈ X → a * b ∈ F → φ a * x ∈ C :=
  ⟨_, isCompact_units_inv c (c.mul (f.image fun a => (φ a)⁻¹.1).isCompact), fun a b x p q m => ⟨p, _, q, _, ⟨_, m, rfl⟩, by simp [mul_assoc]⟩⟩

private theorem fujisaki : ∃ (C : Set Addrˣ) (C' : Set (GL (Fin 3) ℚ_[ℓ])), IsCompact C ∧ IsCompact C' ∧
    ∀ h, modulus h = 1 → ∃ δ, unitAddr δ * h ∈ C ∧ unitMat δ ∈ C' := by
  obtain ⟨X, X', x, x', k⟩ := Addr.minkowski
  have f := (finite_addr (x.mul x) (x'.mul x')).preimage Units.val_injective.injOn
  obtain ⟨C, c, p⟩ := bounded unitAddr x f
  obtain ⟨C', c', p'⟩ := bounded unitMat x' f
  refine ⟨C, C', c, c', fun h e => ?_⟩
  obtain ⟨a, ⟨u, m, (i : u * h⁻¹.1 = _)⟩, m'⟩ := k (.mulRight h⁻¹.1) (continuous_mul_const _) fun s => (Addr.volume_mul_right h⁻¹ s).trans (by simp [e])
  obtain ⟨b, ⟨v, n, (j : h.1 * v = _)⟩, n'⟩ := k (.mulLeft h.1) (continuous_const_mul _) fun s => (Addr.volume_mul_left h s).trans (by simp [e])
  have : addr (a * b).1 ∈ X * X ∧ matL (a * b).1 ∈ X' * X' := ⟨⟨u, m, v, n, by simp [← i, ← j, mul_assoc]⟩, _, m', _, n', (map_mul ..).symm⟩
  exact ⟨a, p a b h (by simpa [← i]) (by simpa [← j]) this, by simpa using p' a b 1 (by simpa) (by simpa) this⟩

theorem cocompact_units : ∃ (C : Set Addrˣ) (C' : Set (GL (Fin 3) ℚ_[ℓ])), IsCompact C ∧ IsCompact C' ∧
    ∀ h s, modulus h * ‖s.1.det‖ = 1 → ∃ δ, unitAddr δ * h ∈ C ∧ unitMat δ * s ∈ C' := by
  obtain ⟨C, C', c, c', k⟩ := fujisaki
  have : LocallyCompactSpace (M3 ℚ_[ℓ]) := inferInstanceAs (LocallyCompactSpace (Fin 3 → Fin 3 → ℚ_[ℓ]))
  obtain ⟨V, v, n⟩ := exists_compact_mem_nhds (1 : M3 ℚ_[ℓ])
  have i : ∀ᶠ m in 𝓝 (1 : M3 ℚ_[ℓ]), m⁻¹ ∈ V :=
    continuousAt_matrix_inv 1 (by simpa using continuousAt_inv₀ (one_ne_zero (α := ℚ_[ℓ]))) (by rwa [inv_one])
  have d : ∀ᶠ m in 𝓝 (1 : M3 ℚ_[ℓ]), m.det ∈ Metric.sphere 0 1 :=
    continuous_id.matrix_det.continuousAt ((IsUltrametricDist.isOpen_sphere _ one_ne_zero).mem_nhds (by simp))
  refine ⟨C, _, c, c'.mul (isCompact_units_inv v v), fun h s e => ?_⟩
  obtain ⟨a, p, q, r⟩ := denseRange_matL.mem_nhds ((continuous_mul_const s.1).tendsto' _ 1 s.inv_mul (d.and (i.and n)))
  rw [mem_sphere_zero_iff_norm] at p
  lift a to Dˣ using Ne.isUnit (by rintro rfl; simp at p)
  rw [Matrix.det_mul, norm_mul] at p
  obtain ⟨δ, m, m'⟩ := k (unitAddr a * h) (by rw [map_mul, modulus_unitAddr, inv_eq_of_mul_eq_one_right p, mul_comm, e])
  refine ⟨δ * a, ?_⟩
  simp only [map_mul, mul_assoc]
  exact ⟨m, Set.mul_mem_mul m' ⟨r, by rwa [Matrix.coe_units_inv]⟩⟩

theorem Γ.cocompact : ∃ (C : Set G) (C' : Set SL(3, ℚ_[ℓ])), IsCompact C ∧ IsCompact C' ∧ ∀ g s, ∃ γ, toG γ * g ∈ C ∧ toSL γ * s ∈ C' := by
  obtain ⟨C, C', c, c', k⟩ := cocompact_units
  let r (a : E) := (invFun (fun δ : Dˣ => SteinbergRankThree.divisionReducedNorm δ) a)⁻¹
  have f := (finite_scal (c.image (continuous_reducedNorm₂.comp Units.continuous_val)) (c'.image Units.continuous_val.matrix_det)).image r
  refine ⟨_, _, isClosed_G.isClosedEmbedding_subtypeVal.isCompact_preimage ((f.image unitAddr).isCompact.mul c),
    Matrix.SpecialLinearGroup.isClosedEmbedding_toGL.isCompact_preimage ((f.image unitMat).isCompact.mul c'), fun g s => ?_⟩
  obtain ⟨δ, p, q⟩ := k g s (by simp)
  have m : r (SteinbergRankThree.divisionReducedNorm δ) * δ ∈ Γ := by
    rw [Γ, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
    exact Units.ext (invFun_eq (f := fun δ : Dˣ => SteinbergRankThree.divisionReducedNorm δ) ⟨δ, rfl⟩)
  have x : r (SteinbergRankThree.divisionReducedNorm δ) ∈ r '' {a | algebraMap E Scal a ∈ (SteinbergRankThree.reducedNorm₂ ∘ Units.val) '' C ∧ embL a ∈ (·.1.det) '' C'} :=
    ⟨_, ⟨⟨_, p, by simp⟩, _, q, by simp⟩, rfl⟩
  refine ⟨⟨_, m⟩, ⟨_, Set.mem_image_of_mem _ x, _, p, ?_⟩, _, Set.mem_image_of_mem _ x, _, q, Units.ext ?_⟩
  all_goals simp [mul_assoc]

theorem Γ.exists_nhds_free {C : Set SL(3, ℚ_[ℓ])} (h : IsCompact C) :
    ∃ V ∈ 𝓝 (1 : G), ∀ γ g s, g⁻¹ * toG γ * g ∈ V → s⁻¹ * toSL γ * s ∈ C → γ = 1 := by
  have k (n : ℕ) : ∀ᶠ x in 𝓝 (1 : G), ∀ γ g s, g * toG γ * g⁻¹ = x → s * toSL γ * s⁻¹ ∈ C → divisionReducedTrace (γ.1.1 ^ n) = 3 := by
    filter_upwards [((continuous_reducedTrace.comp (cG.comp (continuous_pow n))).tendsto' 1 _ (by simp [map_ofNat])).eventually
      (Scal.eventually_eq (h.image (cS.comp (continuous_pow n)).matrix_trace) 3)]
    rintro _ k γ g s rfl m
    refine k _ ?_ ⟨_, m, ?_⟩ <;> simp only [comp_apply, conj_pow, ← map_pow]
    · rw [Subgroup.coe_mul, Units.val_mul, reducedTrace_comm, ← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel_left, ← reducedTrace_of]; rfl
    · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left, ← trace_matL]; rfl
  refine ⟨_, (k 1).and (k 2), fun γ g s p m => ?_⟩
  have a := p.1 γ g⁻¹ s⁻¹ (by rw [inv_inv]) (by rwa [inv_inv])
  have b := p.2 γ g⁻¹ s⁻¹ (by rw [inv_inv]) (by rwa [inv_inv])
  rw [pow_one] at a
  have c := division_reduced_cayley_hamilton γ.1.1
  rw [a, show reducedSecondCoeffBase γ.1.1 = 3 by rw [reducedSecondCoeffBase, reducedMiddleCoeff, ← map_pow (Alg.of E), reducedTrace_of, reducedTrace_of, a, b]; norm_num, Γ.divisionReducedNorm_eq_one] at c
  simp only [Algebra.smul_def, map_ofNat, map_one] at c
  refine Subtype.ext (Units.ext (sub_eq_zero.1 (eq_zero_of_pow_eq_zero (n := 3) (Eq.trans ?_ (sub_eq_zero.2 c)))))
  rw [Subgroup.coe_one, Units.val_one]; noncomm_ring

end SteinbergRankThree

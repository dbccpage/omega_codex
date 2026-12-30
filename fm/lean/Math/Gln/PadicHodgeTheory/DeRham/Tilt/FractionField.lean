import Gln.PadicHodgeTheory.DeRham.Tilt.Endomorphisms

noncomputable section

namespace DeRhamLocal.FixedAux

open Polynomial Filter Topology

theorem mem_range_of_fixed {K F : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [PerfectField K] [NormedField F] [CompleteSpace F] [IsAlgClosed F] [NormedAlgebra K F]
    (dense : ∀ y : F, ∀ η > 0, ∃ z, IsAlgebraic K z ∧ ‖y - z‖ < η) {x : F} (alg : IsAlgebraic K x)
    (h : ∀ e : F →+* F, (∀ y, ‖e y‖ = ‖y‖) → (∀ k, e (algebraMap K F k) = algebraMap K F k) → e x = x) :
    x ∈ Set.range (algebraMap K F) := by
  let L := algebraicClosure K F
  let : NormedAlgebra K L := { norm_smul_le := fun k y => norm_smul_le k (y : F) }
  have : IsGalois K L := {}
  let x' : L := ⟨x, mem_algebraicClosure_iff.2 alg⟩
  have : x' ∈ Set.range (algebraMap K L) := by
    refine (InfiniteGalois.mem_range_algebraMap_iff_fixed x').2 fun σ => Subtype.ext ?_
    have iso : ∀ y : L, ‖σ y‖ = ‖y‖ := fun y => by
      rw [NormedAlgebra.norm_eq_spectralNorm K, NormedAlgebra.norm_eq_spectralNorm K y,
        ← spectralNorm_eq_of_equiv]
    let i : L →+* F := algebraMap L F
    let f : L →+* F := i.comp (σ : L →+* L)
    have ue : IsUniformInducing i := isUniformEmbedding_subtype_val.isUniformInducing
    have dr : DenseRange i := Metric.denseRange_iff.2 fun y η pos => by
      obtain ⟨z, hz, lt⟩ := dense y η pos
      exact ⟨⟨z, mem_algebraicClosure_iff.2 hz⟩, by rwa [dist_eq_norm]⟩
    have hf : UniformContinuous f :=
      (AddMonoidHomClass.isometry_of_norm f fun y => iso y).uniformContinuous
    let e := IsDenseInducing.extendRingHom ue dr hf
    have he : ∀ y : L, e (i y) = f y := fun y => (ue.isDenseInducing dr).extend_eq hf.continuous y
    have cont : Continuous e := (uniformContinuous_uniformly_extend ue dr hf).continuous
    refine (he x').symm.trans (h e (fun y => ?_) fun k => ?_)
    · refine dr.induction_on y (isClosed_eq cont.norm continuous_norm) fun z => ?_
      rw [he]; exact iso z
    · refine (he (algebraMap K L k)).trans ?_
      exact congrArg i (σ.commutes k)
  obtain ⟨k, hk⟩ := this
  exact ⟨k, congrArg Subtype.val hk⟩

theorem tendsto_dist_succ {X : Type} [PseudoMetricSpace X] {u : ℕ → X} (hu : CauchySeq u) :
    Tendsto (fun n => dist (u (n + 1)) (u n)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ => (n + 1, n)) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact (tendsto_add_atTop_nat 1).prodMk tendsto_id
  have h1 := (cauchySeq_iff_tendsto_dist_atTop_0.1 hu).comp h0
  exact h1

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

theorem nrm_zero : nrm (0 : Flat p) = 0 := nrm_eq_zero.2 rfl

theorem nrm_pos {x : Flat p} (h : x ≠ 0) : 0 < nrm x :=
  (nrm_nonneg x).lt_of_ne' fun e => h (nrm_eq_zero.1 e)

variable (p) in
def val : Valuation (Flat p) NNReal where
  toFun x := ⟨nrm x, nrm_nonneg x⟩
  map_zero' := Subtype.ext nrm_zero
  map_one' := Subtype.ext (flat_isUnit_iff.1 isUnit_one)
  map_mul' x y := Subtype.ext (nrm_mul x y)
  map_add_le_max' x y := le_max_iff.2 (le_max_iff.1 (nrm_add_le x y))

variable (p) in
def Fr : Type := FractionRing (Flat p)

instance : Field (Fr p) := inferInstanceAs (Field (FractionRing (Flat p)))
instance : Algebra (Flat p) (Fr p) := inferInstanceAs (Algebra (Flat p) (FractionRing (Flat p)))
instance : IsFractionRing (Flat p) (Fr p) := inferInstanceAs (IsFractionRing (Flat p) (FractionRing (Flat p)))

local notation "ι" => algebraMap (Flat p) (Fr p)

variable (p) in
def valFr : Valuation (Fr p) NNReal :=
  (val p).extendToLocalization (S := nonZeroDivisors (Flat p))
    (fun _ hx e => nonZeroDivisors.ne_zero hx (nrm_eq_zero.1 (congrArg Subtype.val e))) (Fr p)

variable (p) in
def absFr : AbsoluteValue (Fr p) ℝ where
  toFun x := valFr p x
  map_mul' x y := by simp
  nonneg' x := (valFr p x).2
  eq_zero' x := by simp
  add_le' x y := by
    have := (valFr p).map_add x y
    rw [← NNReal.coe_le_coe, NNReal.coe_max] at this
    exact this.trans (max_le_add_of_nonneg (valFr p x).2 (valFr p y).2)

instance : NormedField (Fr p) := (absFr p).toNormedField

theorem norm_iota (x : Flat p) : ‖ι x‖ = nrm x := by
  have : valFr p (ι x) = val p x := Valuation.extendToLocalization_apply_map_apply _ _ _ _
  exact congrArg NNReal.toReal this

instance : IsUltrametricDist (Fr p) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    have := (valFr p).map_add x y
    rw [← NNReal.coe_le_coe, NNReal.coe_max] at this
    exact this

theorem iota_injective : Function.Injective ι := IsFractionRing.injective _ _

theorem exists_mul_of_norm_le {a b : Flat p} (hb : b ≠ 0) (h : ‖ι a / ι b‖ ≤ 1) :
    ∃ c, a = b * c ∧ ι c = ι a / ι b := by
  rw [norm_div, norm_iota, norm_iota, div_le_one (nrm_pos hb)] at h
  obtain ⟨c, rfl⟩ := flat_dvd_iff.2 h
  refine ⟨c, rfl, ?_⟩
  rw [map_mul, mul_div_cancel_left₀ _ ((map_ne_zero_iff _ iota_injective).2 hb)]

theorem exists_iota_eq {z : Fr p} (h : ‖z‖ ≤ 1) : ∃ c, ι c = z := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Flat p) z
  obtain ⟨c, -, hc⟩ := exists_mul_of_norm_le (nonZeroDivisors.ne_zero hb) h
  exact ⟨c, hc⟩

theorem eps_mem : epsF p ∈ cycTilt p := fun η pos =>
  ⟨epsF p, Subring.subset_closure ⟨0, by simpa using root_pow₂ 0 (epsF p)⟩, by
    rw [sub_self, nrm_zero]; exact pos.le⟩

theorem exists_small {η : ℝ} (pos : 0 < η) : ∃ s ∈ cycTilt p, s ≠ 0 ∧ nrm s < η := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have h := tiltNorm_root_eps_sub_one (p := p) 0
  have lt : nrm (rt 0 (epsF p) - 1) < 1 := by
    rw [h]; exact Real.rpow_lt_one q_pos.le q_lt_one (div_pos (by linarith) (by simpa using hp))
  have ne : rt 0 (epsF p) - 1 ≠ 0 := fun e => by
    rw [e, nrm_zero] at h; exact (Real.rpow_pos_of_pos q_pos _).ne h
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one pos lt
  exact ⟨_, pow_mem (sub_mem (root_mem_cycTilt eps_mem 0) (one_mem _)) n, pow_ne_zero n ne, by rwa [nrm_pow]⟩

theorem exists_scale {C : ℝ} (pos : 0 < C) :
    ∃ s ∈ cycTilt p, s ≠ 0 ∧ ∀ z : Fr p, ‖z‖ ≤ C → ‖ι s * z‖ ≤ 1 := by
  obtain ⟨s, hs, ne, lt⟩ := exists_small (p := p) (inv_pos.2 pos)
  refine ⟨s, hs, ne, fun z hz => ?_⟩
  rw [norm_mul, norm_iota]
  exact (mul_le_mul lt.le hz (norm_nonneg _) (inv_pos.2 pos).le).trans (inv_mul_cancel₀ pos.ne').le

instance : CompleteSpace (Fr p) := Metric.complete_of_cauchySeq_tendsto fun u hu => by
  obtain ⟨C, pos, hC⟩ := hu.isBounded_range.exists_pos_norm_le
  obtain ⟨s, -, ne, hs⟩ := exists_scale (p := p) pos
  have ne' : ι s ≠ 0 := (map_ne_zero_iff _ iota_injective).2 ne
  choose v hv using fun n => exists_iota_eq (hs (u n) (hC _ ⟨n, rfl⟩))
  have h1 : Tendsto (fun n => dist (u (n + 1)) (u n)) atTop (𝓝 0) := tendsto_dist_succ hu
  obtain ⟨x, hx⟩ := flat_complete (u := v) (by
    have := h1.const_mul ‖ι s‖
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    rw [← norm_iota, map_sub, hv, hv, ← mul_sub, norm_mul, dist_eq_norm])
  refine ⟨(ι s)⁻¹ * ι x, ?_⟩
  have h2 : Tendsto (fun n => ι s * u n) atTop (𝓝 (ι x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact hx.congr fun n => by rw [← norm_iota, map_sub, hv]
  exact (h2.const_mul (ι s)⁻¹).congr fun n => inv_mul_cancel_left₀ ne' _

instance : IsAlgClosed (Fr p) := IsAlgClosed.of_exists_root _ fun P mon irr => by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure (Fr p)) P
    (degree_pos_of_irreducible irr).ne'
  have alg : IsAlgebraic (Flat p) y :=
    (IsFractionRing.isAlgebraic_iff (Flat p) (Fr p) _).2 ⟨P, mon.ne_zero, hy⟩
  obtain ⟨s, ne, Q, monQ, hQ⟩ := alg.exists_integral_multiple
  rw [(flat_splits monQ).eq_prod_roots_of_monic monQ, eval₂_multiset_prod, Multiset.prod_eq_zero_iff,
    Multiset.map_map, Multiset.mem_map] at hQ
  obtain ⟨w, -, hw⟩ := hQ
  have ne' : ι s ≠ 0 := (map_ne_zero_iff _ iota_injective).2 ne
  have : y = algebraMap (Fr p) _ (ι w / ι s) := by
    rw [map_div₀, eq_div_iff ((_root_.map_ne_zero _).2 ne'), ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, mul_comm, ← Algebra.smul_def]
    simpa [sub_eq_zero] using hw
  rw [this, aeval_algebraMap_apply, map_eq_zero] at hy
  exact ⟨_, hy⟩

variable (p) in
def K0 : Subfield (Fr p) := Subfield.closure ((cycTilt p).map ι)

theorem mem_K0 {z : Fr p} : z ∈ K0 p ↔ ∃ a ∈ cycTilt p, ∃ b ∈ cycTilt p, ι a / ι b = z := by
  simp [K0, Subfield.mem_closure_iff, -Subring.coe_map]

theorem iota_mem_K0 {a : Flat p} : ι a ∈ K0 p ↔ a ∈ cycTilt p := by
  refine ⟨fun h => ?_, fun h => mem_K0.2 ⟨a, h, 1, one_mem _, by simp⟩⟩
  obtain ⟨b, hb, c, hc, e⟩ := mem_K0.1 h
  by_cases ne : c = 0
  · rw [ne, map_zero, div_zero, eq_comm, map_eq_zero_iff _ iota_injective] at e
    exact e ▸ zero_mem _
  rw [div_eq_iff ((map_ne_zero_iff _ iota_injective).2 ne), ← map_mul, iota_injective.eq_iff] at e
  exact mem_cycTilt_of_mul hc ne (by rwa [mul_comm, ← e])

theorem isClosed_K0 : IsClosed (K0 p : Set (Fr p)) := isClosed_of_closure_subset fun z hz => by
  obtain ⟨s, mem, ne, hs⟩ := exists_scale (p := p) (C := ‖z‖ + 1) (by positivity)
  have ne' : ι s ≠ 0 := (map_ne_zero_iff _ iota_injective).2 ne
  obtain ⟨c, hc⟩ := exists_iota_eq (hs z (by linarith))
  have : c ∈ cycTilt p := mem_cycTilt_of_near fun η pos => by
    obtain ⟨w, hw, lt⟩ := Metric.mem_closure_iff.1 hz (min η 1) (lt_min pos one_pos)
    rw [dist_eq_norm, lt_min_iff] at lt
    obtain ⟨d, hd⟩ := exists_iota_eq (hs w (by linarith [norm_le_insert z w]))
    refine ⟨d, iota_mem_K0.1 (hd ▸ mul_mem (iota_mem_K0.2 mem) hw), ?_⟩
    rw [← norm_iota, map_sub, hc, hd, ← mul_sub, norm_mul, norm_iota]
    exact (mul_le_of_le_one_left (norm_nonneg _) (nrm_le_one s)).trans lt.1.le
  exact mem_K0.2 ⟨c, this, s, mem, by rw [hc, mul_div_cancel_left₀ _ ne']⟩

instance : CharP (Fr p) p := charP_of_injective_algebraMap iota_injective p

instance : PerfectField (K0 p) := by
  have : PerfectRing (K0 p) p := PerfectRing.ofSurjective _ _ fun z => by
    obtain ⟨a, ha, b, hb, e⟩ := mem_K0.1 z.2
    refine ⟨⟨_, mem_K0.2 ⟨_, root_mem_cycTilt ha 1, _, root_mem_cycTilt hb 1, rfl⟩⟩, Subtype.ext ?_⟩
    have h1 : ∀ x : Flat p, rt 1 x ^ p = x := fun x => by simpa using root_pow₂ 1 x
    change (ι (rt 1 a) / ι (rt 1 b)) ^ p = z
    rw [div_pow, ← map_pow ι, ← map_pow ι, h1, h1, e]
  exact PerfectRing.toPerfectField _ p

theorem isAlgebraic_iota {x : Flat p} (int : IsIntegral (cycTilt p) x) : IsAlgebraic (K0 p) (ι x) := by
  let φ : cycTilt p →+* K0 p :=
    ((ι).comp (cycTilt p).subtype).codRestrict (K0 p) fun a => iota_mem_K0.2 a.2
  exact (int.map_of_comp_eq φ ι (RingHom.ext fun _ => rfl)).isAlgebraic

theorem mem_of_isIntegral {x : Flat p} (int : IsIntegral (cycTilt p) x)
    (h : ∀ g ∈ (chi p).ker, g • x = x) : x ∈ cycTilt p := by
  let : NontriviallyNormedField (K0 p) :=
    { non_trivial := by
        obtain ⟨s, mem, ne, lt⟩ := exists_small (p := p) one_pos
        refine ⟨⟨(ι s)⁻¹, inv_mem (iota_mem_K0.2 mem)⟩, ?_⟩
        change 1 < ‖(ι s)⁻¹‖
        rw [norm_inv, norm_iota]
        exact (one_lt_inv₀ (nrm_pos ne)).2 lt }
  let : NormedAlgebra (K0 p) (Fr p) := { norm_smul_le := fun k y => norm_mul_le (k : Fr p) y }
  have : CompleteSpace (K0 p) := isClosed_K0.completeSpace_coe
  have : IsUltrametricDist (K0 p) := ⟨fun x y z => IsUltrametricDist.dist_triangle_max (x : Fr p) y z⟩
  obtain ⟨k, hk⟩ := mem_range_of_fixed (K := K0 p) (F := Fr p) (fun y η pos => by
      obtain ⟨s, mem, ne, hs⟩ := exists_scale (p := p) (C := ‖y‖ + 1) (by positivity)
      have ne' : ι s ≠ 0 := (map_ne_zero_iff _ iota_injective).2 ne
      obtain ⟨c, hc⟩ := exists_iota_eq (hs y (by linarith))
      obtain ⟨d, hd, le⟩ := exists_isIntegral_near c (mul_pos (nrm_pos ne) (half_pos pos))
      refine ⟨(ι s)⁻¹ * ι d, (isAlgebraic_algebraMap
        (⟨(ι s)⁻¹, inv_mem (iota_mem_K0.2 mem)⟩ : K0 p)).mul (isAlgebraic_iota hd), ?_⟩
      rw [← norm_iota, map_sub, hc, ← mul_inv_cancel_left₀ ne' (ι d), ← mul_sub, norm_mul, norm_iota] at le
      exact (le_of_mul_le_mul_left le (nrm_pos ne)).trans_lt (half_lt_self pos))
    (isAlgebraic_iota int) (fun e iso fix => by
      choose f hf using fun a : Flat p => exists_iota_eq (z := e (ι a))
        (by rw [iso, norm_iota]; exact nrm_le_one a)
      let e' : Flat p →+* Flat p :=
        { toFun := f
          map_one' := iota_injective (by simp [hf])
          map_zero' := iota_injective (by simp [hf])
          map_mul' := fun a b => iota_injective (by simp [hf])
          map_add' := fun a b => iota_injective (by simp [hf]) }
      obtain ⟨g, hg, eq⟩ := exists_gal_of_hom (e := e')
        (iota_injective ((hf _).trans (fix ⟨_, iota_mem_K0.2 eps_mem⟩)))
      rw [← hf]
      exact congrArg ι ((eq x).symm.trans (h g hg)))
  exact iota_mem_K0.1 (hk ▸ k.2)

end DeRhamLocal.FixedAux

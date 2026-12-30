import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Adeles.Quadratic

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField IsDedekindDomain MeasureTheory Filter Topology
open RingAux

variable {k : Type} [Field k] [NumberField k]
  {x y : Adele k} {q q' : ℕ} {v w : Place k}

open Matrix
open scoped Pointwise NNReal

namespace Scaling

section
variable {ι R H : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [CommGroup H]

theorem eq_one_of_diagonal (two : IsUnit (2 : R)) (stable : ∀ r c b : R, r * c + b = 1 → ∃ y, IsUnit (c + y * b))
    (φ : GL ι R →* H) (hφ : ∀ g d, g.1 = diagonal d → φ g = 1) (g : GL ι R) : φ g = 1 := by
  let S : Submonoid (Matrix ι ι R) := φ.ker.toSubmonoid.map (Units.coeHom _)
  have inv (a) (ha : a ∈ S) : ∃ b ∈ S, b * a = 1 ∧ a * b = 1 := by
    obtain ⟨a, h, rfl⟩ := ha; exact ⟨_, ⟨a⁻¹, φ.ker.inv_mem h, rfl⟩, a.inv_mul, a.mul_inv⟩
  have diag (j : ι) (c : R) (h : IsUnit (1 + c)) : 1 + c • vecMulVec (Pi.single j 1) (Pi.single j 1) ∈ S := by
    have e : 1 + c • vecMulVec (Pi.single j 1) (Pi.single j 1) = diagonal (Pi.mulSingle j (1 + c)) := by
      ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, one_apply, diagonal_apply, Pi.single_apply, Pi.mulSingle_apply]
      split_ifs <;> simp_all
    have u : IsUnit (diagonal (Pi.mulSingle j (1 + c) : ι → R)) := (isUnit_iff_isUnit_det _).2 (by simpa)
    exact ⟨u.unit, hφ _ _ rfl, e.symm⟩
  have nil (N D : Matrix ι ι R) (hD : D ∈ S) (h : N * N = 0) (e : D * N = N + N ∧ N * D = N ∨ N * D = N + N ∧ D * N = N) : 1 + N ∈ S := by
    obtain ⟨u, hu⟩ := IsNilpotent.isUnit_one_add (r := N) ⟨2, by rwa [sq]⟩
    obtain ⟨D, -, rfl⟩ := hD
    refine ⟨u, ?_, hu⟩
    rw [Units.coeHom_apply] at e
    rcases e with e | e
    · have : D * u = u * u * D := Units.ext (by simp [hu, mul_add, add_mul, h, e, add_assoc])
      simpa [mul_comm (φ D)] using congr(φ $this)
    · have : u * D = D * (u * u) := Units.ext (by simp [hu, mul_add, add_mul, h, e, add_assoc])
      simpa [mul_comm (φ D)] using congr(φ $this)
  have row (j : ι) (b : ι → R) (h : b j = 0) : 1 + vecMulVec (Pi.single j 1) b ∈ S :=
    nil _ _ (diag j 1 (by rwa [one_add_one_eq_two])) (by simp [vecMulVec_mul_vecMulVec, h])
      (.inl (by simp [mul_add, add_mul, vecMulVec_mul_vecMulVec, h]))
  have col (j : ι) (b : ι → R) (h : b j = 0) : 1 + vecMulVec b (Pi.single j 1) ∈ S :=
    nil _ _ (diag j 1 (by rwa [one_add_one_eq_two])) (by simp [vecMulVec_mul_vecMulVec, h])
      (.inr (by simp [mul_add, add_mul, vecMulVec_mul_vecMulVec, h]))
  have app (a b c : ι → R) : (1 + vecMulVec a b) *ᵥ c = c + (b ⬝ᵥ c) • a := by
    simp [add_mulVec, vecMulVec_mulVec]
  suffices ∀ (s : Finset ι) (g g' : Matrix ι ι R), g' * g = 1 → (∀ i ∉ s, g *ᵥ Pi.single i 1 = Pi.single i 1) → g ∈ S by
    obtain ⟨a, h, e⟩ := this .univ g.1 _ g.inv_mul (by simp)
    exact Units.ext e ▸ h
  intro s
  induction s using Finset.induction with
  | empty => exact fun g _ _ h => (ext_of_mulVec_single fun i => by rw [h i (by simp), one_mulVec] : 1 = g) ▸ S.one_mem
  | insert j s _ ih =>
    intro g g' hg h
    obtain ⟨a, ha, h1, h2⟩ : ∃ a ∈ S, a *ᵥ (g *ᵥ Pi.single j 1) = Pi.single j 1 ∧ ∀ i ∉ insert j s, a *ᵥ Pi.single i 1 = Pi.single i 1 := by
      have dot (i) : g' j ⬝ᵥ (g *ᵥ Pi.single i 1) = (Pi.single i 1 : ι → R) j :=
        congrFun (show g' *ᵥ (g *ᵥ Pi.single i 1) = _ by rw [mulVec_mulVec, hg, one_mulVec]) j
      have zero (i) (hi : i ∉ insert j s) : i ≠ j ∧ g' j i = 0 := by
        have ne : i ≠ j := by rintro rfl; simp at hi
        have := dot i
        rw [h i hi] at this
        exact ⟨ne, by simpa [ne] using this⟩
      replace dot := dot j
      generalize g *ᵥ Pi.single j 1 = c at dot
      set r := g' j - Pi.single j (g' j j) with hr
      obtain ⟨y, u, hu⟩ := stable (g' j j) (c j) (r ⬝ᵥ c) (by simp [hr, dot])
      set c' := c + ((y • r) ⬝ᵥ c) • Pi.single j 1 with hc
      have cj : c' j = u := by simp [hc, hu]
      refine ⟨_, S.mul_mem (diag j (u⁻¹.1 - 1) (by simp)) (S.mul_mem (col j (Pi.single j 1 - u⁻¹.1 • c') (by simp [cj]))
        (row j (y • r) (by simp [hr]))), ?_, fun i hi => ?_⟩ <;> simp only [← mulVec_mulVec, ← smul_vecMulVec, app]
      · rw [← hc]; simp [cj, smul_sub, smul_smul, mul_sub, sub_smul]
      · simp [hr, zero i hi]
    obtain ⟨b, hb, ba, -⟩ := inv a ha
    rw [← one_mul g, ← ba, mul_assoc]
    refine S.mul_mem hb (ih _ (g' * b) (by rw [mul_assoc, ← mul_assoc b, ba, one_mul, hg]) fun i hi => ?_)
    rw [← mulVec_mulVec]
    rcases eq_or_ne i j with rfl | ne
    · exact h1
    · rw [h i (by simp [hi, ne]), h2 i (by simp [hi, ne])]

instance instContinuousConstSMulGeneralLinearGroupForallOfIsTopologicalRing [TopologicalSpace R] [IsTopologicalRing R] : ContinuousConstSMul (GL ι R) (ι → R) :=
  ⟨fun g => (continuous_const (y := g.1)).matrix_mulVec continuous_id⟩

end

theorem map_smul {H A : Type} [Group H] [AddCommGroup A] [DistribMulAction H A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [LocallyCompactSpace A] [ContinuousConstSMul H A] [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [μ.IsAddHaarMeasure]
    [μ.Regular] (g : H) : μ.map (g • ·) = ENNReal.ofReal (distribHaarChar A g : ℝ)⁻¹ • μ := by
  ext s hs
  rw [Measure.map_apply (continuous_const_smul g).measurable hs, Set.preimage_smul, ← distribHaarChar_mul, map_inv,
    ← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal]; rfl

theorem stable (r c b : Adele k) (h : r * c + b = 1) : ∃ y, IsUnit (c + y * b) := by
  classical
  let y : Adele k := mkAdele (if c.1 = 0 then 1 else 0) (fun v => if Valued.v (c.2 v) < Valued.v (b.2 v) then 1 else 0)
    (.of_forall fun v => by split_ifs <;> simp)
  have e (v) : Valued.v ((c + y * b).2 v) = max (Valued.v (c.2 v)) (Valued.v (b.2 v)) := by
    by_cases h : Valued.v (c.2 v) < Valued.v (b.2 v)
    · simpa [y, h] using Valued.v.map_add_of_distinct_val h.ne
    · simp [y, h, not_lt.1 h]
  have hv (v) : r.2 v * c.2 v + b.2 v = 1 := congr(($h).2 v)
  refine ⟨y, adele_isUnit_iff.2 ⟨?_, fun v h0 => ?_, ?_⟩⟩
  · have : r.1 * c.1 + b.1 = 1 := congr(($h).1)
    by_cases h : c.1 = 0 <;> simp [y, h] at this ⊢
    simp [this]
  · have := (e v).ge
    rw [h0, map_zero] at this
    obtain ⟨h1, h2⟩ : c.2 v = 0 ∧ b.2 v = 0 := by simpa using this
    simpa [h1, h2] using hv v
  · filter_upwards [eventually_val_le_one r, eventually_val_le_one (c + y * b)] with v h1 h2
    refine h2.antisymm ?_
    rw [e, ← Valued.v.map_one (R := v.adicCompletion k), ← hv]
    exact (Valued.v.map_add _ _).trans (max_le_max_right _ (by rw [map_mul]; exact mul_le_of_le_one_left' h1))

def ball (t : (Adele k)ˣ) : Set (FiniteAdeleRing (𝓞 k) k) := {x | ∀ v, Valued.v (x v) ≤ Valued.v (t.1.2 v)}

theorem volume_ball_one : volume (ball (1 : (Adele k)ˣ)) = 1 := by simpa [ball] using volume_finInt (k := k)

theorem smul_ball (t : (Adele k)ˣ) : Units.map (MonoidHom.snd _ _) t • ball 1 = ball t := by
  ext x
  rw [← smul_inv_smul (Units.map (MonoidHom.snd _ _) t) x, Set.smul_mem_smul_set_iff]
  refine forall_congr' fun v => ?_
  rw [← mul_le_mul_iff_of_pos_left (zero_lt_iff.2 (val_idele_ne_zero t v))]
  simp [Units.smul_def, -smul_inv_smul, -Units.mul_inv_cancel_left]

theorem volume_ball_unif (v : Place k) : ResidueFieldSize v * volume (ball (unif v)) = 1 := by
  have mem (x : Adele k) : x.2 ∈ ball (unif v) ↔ IsInt x ∧ Divides v 1 x := by
    refine ⟨fun h => ⟨fun w => (h w).trans ?_, (h v).trans (by simp)⟩, fun h w => ?_⟩ <;> rcases eq_or_ne w v with rfl | ne
    · rw [val_unif]; exact WithZero.exp_le_exp (b := 0).2 (by omega)
    · simp [ne]
    · rw [val_unif]; exact h.2
    · simpa [ne] using h.1 w
  have ms : MeasurableSet (ball (unif v)) := by
    convert ((isClopen_isInt.inter (isClopen_divides v 1)).1.preimage (f := Prod.mk (0 : ℂ)) (by fun_prop)).measurableSet using 1
    exact Set.ext fun x => mem (0, x)
  let s (b : 𝓞 k ⧸ v.asIdeal) := (· + -(principal k (b.out : 𝓞 k)).2) ⁻¹' ball (unif v)
  have hs (b) (x) : x ∈ s b ↔ _ := (sub_eq_add_neg ((0 : ℂ), x) _ ▸ mem ((0, x) - principal k (b.out : 𝓞 k)) :)
  simp only [← sub_eq_add_neg] at hs
  have dv (a b : 𝓞 k) : Divides v 1 (principal k (a - b : 𝓞 k)) ↔ Ideal.Quotient.mk v.asIdeal a = Ideal.Quotient.mk _ b := by
    rw [divides_principal_iff, pow_one, Ideal.Quotient.eq]
  have : {x : FiniteAdeleRing (𝓞 k) k | ∀ v, Valued.v (x v) ≤ 1} = ⋃ b, s b := by
    ext x
    simp only [Set.mem_iUnion, hs]
    refine ⟨fun (h : IsInt (0, x)) => ?_, fun ⟨b, h, _⟩ => (by simpa using h.add (isInt_principal b.out) : IsInt (0, x))⟩
    obtain ⟨a, ha⟩ := exists_local_sub_le (h v) 1
    exact ⟨Ideal.Quotient.mk _ a, h.sub (isInt_principal _), by
      simpa [Divides] using Valued.v.map_sub_le ha ((dv _ _).2 (Ideal.Quotient.mk_out (Ideal.Quotient.mk v.asIdeal a)))⟩
  rw [← volume_finInt (k := k), this, measure_iUnion (f := s) (fun a b ne => Set.disjoint_left.2 fun x ha hb => ne ?_)
    fun b => ms.preimage (continuous_id.add continuous_const).measurable]
  · have := Fintype.ofFinite (𝓞 k ⧸ v.asIdeal)
    simp only [s, measure_preimage_add_right]
    simp [Weights.Field.norm_eq_card_residueField]
  · rw [← Ideal.Quotient.mk_out a, ← Ideal.Quotient.mk_out b, ← dv]
    simpa [Divides] using Valued.v.map_sub_le ((hs _ _).1 hb).2 ((hs _ _).1 ha).2

theorem volume_ball (t : (Adele k)ˣ) : volume (ball t) = ENNReal.ofReal ‖t.1.2‖ := by
  let φ : (Adele k)ˣ →* ℝ := NNReal.toRealHom.toMonoidHom.comp
    ((distribHaarChar (FiniteAdeleRing (𝓞 k) k)).comp (Units.map (MonoidHom.snd _ _)))
  let N : (Adele k)ˣ →* ℝ := ⟨⟨fun t => ‖t.1.2‖, finNorm_one⟩, fun _ _ => finNorm_mul _ _⟩
  let o : (Adele k)ˣ →* Multiplicative (Place k →₀ ℤ) := .mk' (fun t => .ofAdd (ideleOrd t)) ideleOrd_mul
  have hφ (t) : volume (ball t) = ENNReal.ofReal (φ t) := by
    rw [← smul_ball, ← distribHaarChar_mul, volume_ball_one]; simp [φ]
  have hu (v) : φ (unif v) = N (unif v) := by
    have := congr(($(volume_ball_unif v)).toReal)
    rw [hφ, ENNReal.toReal_mul, ENNReal.toReal_ofReal (r := φ _) (NNReal.coe_nonneg _)] at this
    exact (eq_inv_of_mul_eq_one_right (by simpa using this)).trans (finNorm_unif v).symm
  let t' := ∏ v ∈ (ideleOrd t).support, unif v ^ ideleOrd t v
  have e : ideleOrd t' = ideleOrd t := by
    change (o t').toAdd = _
    simp only [t', map_prod, map_zpow, toAdd_prod, toAdd_zpow]
    change ∑ v ∈ _, _ • ideleOrd (unif v) = _
    simpa [ideleOrd_unif, Finsupp.sum] using (ideleOrd t).sum_single
  rw [show ball t = ball t' by simp only [ball, val_eq_ideleOrd, e], hφ, finNorm_eq_prod, ← e, ← finNorm_eq_prod]
  exact congrArg _ (show φ t' = N t' by simp only [t', map_prod, map_zpow, hu])

def box (t : (Adele k)ˣ) : Set (Adele k) := Metric.closedBall 0 ‖t.1.1‖ ×ˢ ball t

theorem smul_box (t : (Adele k)ˣ) : t.1 • box 1 = box t := by
  rw [box, box, ← smul_ball t, show Metric.closedBall (0 : ℂ) ‖t.1.1‖ = t.1.1 • Metric.closedBall 0 ‖(1 : (Adele k)ˣ).1.1‖ by
    simp [_root_.smul_closedBall]]
  exact (Set.prod_image_image_eq ..).symm

theorem volume_box (t : (Adele k)ˣ) : volume (box t) = ENNReal.ofReal (ideleNorm t.1) * NNReal.pi := by
  rw [box, Measure.volume_eq_prod, Measure.prod_prod, volume_ball, Complex.volume_closedBall, ideleNorm,
    ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), mul_right_comm]

def normHom : Adele k →* ℝ := ⟨⟨ideleNorm, ideleNorm_one⟩, ideleNorm_mul⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

instance : (volume : Measure (ι → Adele k)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
instance : (volume : Measure (ι → realAdeles k)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
instance : SigmaCompactSpace (ι → Adele k) := inferInstance
instance : SigmaCompactSpace (ι → realAdeles k) := inferInstance
instance : TopologicalSpace.PseudoMetrizableSpace (Adele k) := inferInstance
instance : TopologicalSpace.PseudoMetrizableSpace (realAdeles k) := inferInstance
instance : (volume : Measure (ι → Adele k)).Regular := .of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
instance : (volume : Measure (ι → realAdeles k)).Regular := .of_sigmaCompactSpace_of_isLocallyFiniteMeasure _

theorem char_eq (g : GL ι (Adele k)) : (distribHaarChar (ι → Adele k) g : ℝ) = ideleNorm g.1.det := by
  let φ : GL ι (Adele k) →* ℝ := NNReal.toRealHom.toMonoidHom.comp (distribHaarChar (ι → Adele k))
  let N : GL ι (Adele k) →* ℝ := normHom.comp (detMonoidHom.comp (Units.coeHom _))
  have iff (g) : (φ.toHomUnits / N.toHomUnits) g = 1 ↔ φ g = N g := div_eq_one.trans Units.ext_iff
  refine (iff g).1 (eq_one_of_diagonal (by simpa [map_ofNat] using (Ne.isUnit (two_ne_zero (α := k))).map (principal k))
    stable _ (fun g d e => (iff g).2 ?_) g)
  have (i : ι) : IsUnit (d i) := (isUnit_diagonal.1 (e ▸ g.isUnit)).apply i
  choose t ht using this
  have p : 0 ≤ N g := (ideleNorm_pos (GeneralLinearGroup.det g)).le
  refine Eq.trans (congrArg NNReal.toReal (distribHaarChar_eq_of_measure_smul_eq_mul (μ := volume) (r := (N g).toNNReal)
    (s := Set.univ.pi fun _ => box 1) (by simp [volume_pi_pi, volume_box, NNReal.pi_ne_zero]) (by simp [volume_pi_pi, volume_box]) ?_))
    (Real.coe_toNNReal _ p)
  have : g • Set.univ.pi (fun _ : ι => box (1 : (Adele k)ˣ)) = Set.univ.pi fun i => box (t i) := by
    simp only [← smul_box (t _), ← Set.image_smul, ← Set.piMap_image_univ_pi, ht]
    refine Set.image_congr fun x _ => funext fun i => ?_
    change (g.1 *ᵥ x) i = _
    rw [e, mulVec_diagonal]; rfl
  change _ = ENNReal.ofReal (normHom g.1.det) * _
  rw [this, e, det_diagonal, map_prod, ENNReal.ofReal_prod_of_nonneg fun i _ => ht i ▸ (ideleNorm_pos _).le]
  simp [volume_pi_pi, volume_box, Finset.prod_mul_distrib, ht, normHom]

theorem char_real_eq [IsImaginaryQuadratic k] (g : GL ι (realAdeles k)) :
    (distribHaarChar (ι → realAdeles k) g : ℝ) = √(ideleNorm g.1.det.1) := by
  let E : ((ι → realAdeles k) × (ι → realAdeles k)) ≃+ (ι → Adele k) :=
    { toFun x i := (coords k).symm (x.1 i, x.2 i)
      invFun x := (fun i => (coords k (x i)).1, fun i => (coords k (x i)).2)
      left_inv x := by simp
      right_inv x := by simp
      map_add' x y := funext fun i => (coords k).symm.map_add (x.1 i, x.2 i) (y.1 i, y.2 i) }
  let E' : _ ≃ₜ _ := ⟨E.toEquiv, by simp only [E]; fun_prop, by simp only [E]; fun_prop⟩
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure (ι → realAdeles k)) (volume : Measure (ι → realAdeles k))
  have := E.isAddHaarMeasure_map (Measure.prod volume volume) E'.continuous E'.symm.continuous
  obtain ⟨K⟩ : Nonempty (TopologicalSpace.PositiveCompacts (ι → realAdeles k)) := inferInstance
  let g' := GeneralLinearGroup.map (realAdeles k).subtype g
  have vol (s : Set (ι → realAdeles k)) : (Measure.prod volume volume).map E (E '' s ×ˢ s) = volume s ^ 2 := by
    rw [MeasurableEmbedding.map_apply (f := E) E'.measurableEmbedding, E.injective.preimage_image, Measure.prod_prod, sq]
  have h := distribHaarChar_mul ((Measure.prod volume volume).map E) g' (E '' (K : Set _) ×ˢ K)
  have : g' • (E '' (K : Set _) ×ˢ K) = E '' (g • (K : Set (ι → realAdeles k))) ×ˢ (g • (K : Set (ι → realAdeles k))) := by
    simp only [← Set.image_smul, Set.prod_image_image_eq, Set.image_image]
    refine Set.image_congr fun x _ => funext fun i => ?_
    change ∑ j, (g i j).1 * (coords k).symm _ = (coords k).symm (∑ j, g i j * x.1 j, ∑ j, g i j * x.2 j)
    simp [coords_symm_apply, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
  rw [this, vol, vol, ← distribHaarChar_mul, mul_pow, ENNReal.mul_left_inj
    (pow_ne_zero _ (Measure.measure_pos_of_nonempty_interior _ K.interior_nonempty).ne') (ENNReal.pow_ne_top K.isCompact.measure_ne_top)] at h
  have h : distribHaarChar (ι → Adele k) g' = distribHaarChar (ι → realAdeles k) g ^ 2 := mod_cast h
  rw [show g.1.det.1 = g'.1.det from (realAdeles k).subtype.map_det _, ← char_eq, h]; simp

theorem map_mul_of_vecMul {R : Type} [CommRing R] [MeasureSpace R] [MeasurableMul R] (t : R) {c : ENNReal}
    (h : volume.map (fun x : Unit → R => x ᵥ* diagonal fun _ => t) = c • volume) : volume.map (· * t) = c • volume := by
  have p := volume_preserving_funUnique Unit R
  simp only [show ∀ x : Unit → R, x ᵥ* diagonal (fun _ => t) = fun i => x i * t from fun x => funext (vecMul_diagonal _ _)] at h
  have := congr(Measure.map (MeasurableEquiv.funUnique Unit R) $h)
  rw [Measure.map_smul, p.map_eq, Measure.map_map p.measurable (by fun_prop)] at this
  · rw [← this, ← p.map_eq, Measure.map_map (measurable_mul_const t) p.measurable]; rfl
  all_goals exact p.aemeasurable

end Scaling

variable [IsImaginaryQuadratic k]

theorem map_vecMul_volume {ι : Type} [Fintype ι] [DecidableEq ι] (g : GL ι (Adele k)) :
    volume.map (fun x : ι → Adele k => Matrix.vecMul x g.1) = ENNReal.ofReal (ideleNorm g.1.det)⁻¹ • volume := by
  have := Scaling.map_smul (A := ι → Adele k) volume ((isUnit_transpose _).2 g.isUnit).unit
  rw [Scaling.char_eq, IsUnit.unit_spec, det_transpose] at this
  rw [← this]; exact congrArg (Measure.map · _) (funext fun x => (mulVec_transpose _ _).symm)

theorem map_mul_volume (t : (Adele k)ˣ) :
    volume.map (fun x : Adele k => x * t.1) = ENNReal.ofReal (ideleNorm t.1)⁻¹ • volume :=
  Scaling.map_mul_of_vecMul _ ((map_vecMul_volume (GeneralLinearGroup.scalar Unit t)).trans (by simp))

theorem map_vecMul_volume_real {ι : Type} [Fintype ι] [DecidableEq ι] (g : GL ι (realAdeles k)) :
    volume.map (fun x : ι → realAdeles k => Matrix.vecMul x g.1) = ENNReal.ofReal (√(ideleNorm g.1.det.1))⁻¹ • volume := by
  have := Scaling.map_smul (A := ι → realAdeles k) volume ((isUnit_transpose _).2 g.isUnit).unit
  rw [Scaling.char_real_eq, IsUnit.unit_spec, det_transpose] at this
  rw [← this]; exact congrArg (Measure.map · _) (funext fun x => (mulVec_transpose _ _).symm)

theorem map_mul_volume_real (t : (realAdeles k)ˣ) :
    volume.map (fun x : realAdeles k => x * t.1) = ENNReal.ofReal (√(ideleNorm t.1.1))⁻¹ • volume :=
  Scaling.map_mul_of_vecMul _ ((map_vecMul_volume_real (GeneralLinearGroup.scalar Unit t)).trans (by simp))

end AutomorphicGLn.Family

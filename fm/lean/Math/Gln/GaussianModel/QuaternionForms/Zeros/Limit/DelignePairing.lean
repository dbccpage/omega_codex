import Gln.GaussianModel.QuaternionForms.Zeros.Limit.Measure

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace Variety
open Zeros

variable {E B B' R R' ι ι' κ : Type} [VField E] [NRing B] [NRing B'] [NRing R] [NRing R'] [Fintype ι] [Fintype ι'] [Fintype κ]
  {Z : Variety B R ι} {y : Pt B} {K : Set (Pt B)} {i : ι} {n n' s s' : ι → ℝ≥0} {m m' c : ℝ≥0} {ψ ψ' : ι → Pt R → ℝ≥0∞} {u f g : Pt R → ℝ≥0∞}

theorem exists_lengths (Z : Variety B R ι) (k : Pt.Anchored K) (p : IsPot (Z.spaces K) u) (q : 0 < c) :
    ∃ b : ℕ → R, Rises (Z.spaces K) (fun j x => x.len (b j)) fun x => u x + c := by
  have := Z.hasConst
  obtain ⟨b, -, inc, sup⟩ := p.exists_seq (k.preimage Z.alg) (fun _ m => m.1) (ε := c) q
  exact ⟨b, fun x h => ⟨monotone_nat_of_le_succ fun k => le_self_add.trans ((inc k).choose_spec.2 x h), by simp [sup x h]⟩⟩

theorem rises_common (k : Pt.Anchored K) {a : ι → R} (h : ∀ i, Z.Monic K i (n i) (a i)) {b : ℕ → R}
    (r : Rises (Z.spaces K) (fun j x => x.len (b j)) fun x => u x + c) :
    Rises K (fun j y => ∫⁻ x, x.len (b j) ∂Z.common y a) fun y => ∫⁻ x, u x ∂Z.common y a + (c * ∏ i, n i : ℝ≥0) := fun y m => by
  have := k.isAnchored m
  have mem := (ae_mem_space_common fun i => (h i).at m).mono (space_subset m)
  refine ⟨fun _ _ l => lintegral_mono_ae (mem.mono fun x s => (r x s).1 l), ?_⟩
  rw [← r.lintegral mem (by fun_prop), lintegral_add_right _ measurable_const, lintegral_const, common_univ fun i => (h i).at m]; rfl

theorem isPot_lintegral_common (k : Pt.Anchored K) (c : IsClosed K) {a : ι → R} (h : ∀ i, Z.Monic K i (n i) (a i)) (p : IsPot (Z.spaces K) u) :
    IsPot K fun y => ∫⁻ x, u x ∂Z.common y a := .of_add fun ε q => by
  lift ε to ℝ≥0 using q.le
  have pos : 0 < ∏ i, n i := Finset.prod_pos fun i _ => let ⟨_, _, _, p, _⟩ := h i; p.pos
  obtain ⟨b, r⟩ := Z.exists_lengths k p (div_pos (a := ε) q pos)
  have r := rises_common k h r
  rw [div_mul_cancel₀ _ pos.ne'] at r
  exact (IsPot.iSup c (fun j => isPot_common k c h (b j)) fun y m => (r y m).1).congr fun y m => by simpa using (r y m).2

theorem Approx.isPot (k : Pt.Anchored K) (c : IsClosed K) (A : ∀ i, Z.Approx K i (n i) (ψ i)) (p : IsPot (Z.spaces K) u) (j) :
    IsPot K fun y => ∫⁻ x, u x ∂(∏ i, (A i).c j) • Z.common y fun i => (A i).a j :=
  ((isPot_lintegral_common k c (fun i => (A i).monic j) p).const_mul ENNReal.coe_ne_top).congr fun _ _ => (lintegral_smul_measure (∏ i, (A i).c j) u).symm

theorem isPot_zeros (k : Pt.Anchored K) (c : IsClosed K) (h : ∀ i, IsProper (Z.spaces K) (Z.depth i) (n i) (ψ i)) (p : IsPot (Z.spaces K) u) :
    IsPot K fun y => ∫⁻ x, u x ∂Z.zeros y ψ := by
  have A i := (exists_approx_depth k (h i)).choose
  refine (IsPot.iSup c (Approx.isPot k c A p) fun y m => ?_).congr fun y m => ?_ <;> have := k.isAnchored m
  · exact Approx.monotone (fun i => (A i).at m) (p.mono (space_subset m))
  · exact Approx.iSup_eq (fun i => (A i).at m) (fun i => (h i).mono (space_subset m)) (p.mono (space_subset m))

variable [anch : y.IsAnchored]

theorem zeros_scale (h : ∀ i, Z.Proper y i (n i) (ψ i)) (p : 0 < c) :
    Z.zeros (y.scale c) (fun i x => c * ψ i (x.scale c⁻¹)) = (Z.zeros y ψ).map (Pt.scale c) := by
  have A i := (exists_approx (h i)).some
  have o : (0 : ℝ) < c := p
  have := y.isAnchored_scale o
  let A' i : Z.Approx {y.scale c} i (n i) fun x => c * ψ i (x.scale c⁻¹) := by
    refine ⟨(A i).a, _, _, fun k => ?_, (A i).tendsto, fun x m => ?_⟩
    · obtain ⟨ξ, ϖ, d, q, ⟨ε, r, l⟩, e⟩ := (A i).monic k
      refine ⟨ξ, ϖ, d, q, ⟨c * ε, by positivity, forall_eq.2 ?_⟩, e⟩
      rw [Pt.v_scale o, EReal.coe_mul]; exact mul_le_mul_of_nonneg_left (l y rfl) (by simp)
    · simpa [Pt.len_scale (inv_pos.2 o), ENNReal.ofReal_inv_of_pos o, mul_left_comm (c : ℝ≥0∞) ((A i).c _), ENNReal.mul_inv_cancel_left, p.ne']
        using (A i).rises.const_mul c _ (Z.mapsTo_scale y p m)
  have k := Pt.continuous_scale (R := R) o
  refine ext_isPot inferInstance (regular_map k) fun u q => ?_
  rw [lintegral_map q.baire.borel k.measurable, ← Approx.iSup_eq A h (q.scale o (mapsTo_univ ..)),
    ← Approx.iSup_eq A' (fun i => (h i).scale p) (q.mono (subset_univ _))]
  refine iSup_congr fun j => ?_
  simp only [Approx.measure, A', lintegral_smul_measure, common_scale (fun i => (A i).monic j) o, lintegral_map q.baire.borel k.measurable]

theorem Hom.map_zeros [DecidableEq ι'] {P : Variety B' R' ι'} (π : Z.Hom P) {y' : Pt B'} (e : y'.comap π.base = y) {χ : ι' → Pt R' → ℝ≥0∞}
    {m : ι' → ℝ≥0} (h : ∀ i, Z.Proper y i (n i) (ψ i)) (k : ∀ l ∉ range π.line, P.Proper y' l (m l) (χ l))
    (r : ∀ i, ∀ x ∈ P.space y', χ (π.line i) x = ψ i (x.comap π.ring)) :
    (P.zeros y' χ).map (Pt.comap π.ring) = (∏ l ∈ (Finset.univ.map π.line)ᶜ, m l) • Z.zeros y ψ := by
  have A i := (exists_approx (h i)).some
  have := Pt.IsAnchored.of_comap e
  have this l : ∃ (w : ℝ≥0) (A' : P.Approx {y'} l w (χ l)), P.Proper y' l w (χ l) ∧ (l ∉ range π.line → w = m l) ∧
      ∀ i, π.line i = l → ∀ j, A'.a j = π.ring ((A i).a j) ∧ A'.c j = (A i).c j := by
    obtain ⟨i, rfl⟩ | o := em (l ∈ range π.line)
    · exact ⟨n i, ⟨_, _, _, fun j => π.monic e ((A i).monic j), (A i).tendsto, fun x s => r i x s ▸ (A i).rises _ (π.mapsTo e s)⟩,
        (π.proper e (h i)).congr fun x s => (r i x s).symm, by simp, by simp⟩
    · exact ⟨_, (exists_approx (k l o)).some, k l o, fun _ => rfl, fun i q => (o ⟨i, q⟩).elim⟩
  choose w A' h' mass same using this
  refine ext_isPot (regular_map (by fun_prop)) inferInstance fun u q => ?_
  rw [lintegral_map q.baire.borel (by fun_prop), lintegral_smul_measure]
  have t : Tendsto (fun j => ∏ l ∈ (Finset.univ.map π.line)ᶜ, (A' l).c j * (A' l).mass j) atTop (𝓝 (∏ l ∈ (Finset.univ.map π.line)ᶜ, m l)) :=
    tendsto_finsetProd _ fun l o => (A' l).tendsto.trans_eq (congrArg _ (mass l (by simpa using o)))
  refine tendsto_nhds_unique (Approx.tendsto_zeros A' h' (q.comap _ (mapsTo_univ ..))) <| (ENNReal.Tendsto.mul (ENNReal.tendsto_coe.2 t)
    (.inl (ENNReal.coe_ne_zero.2 (Finset.prod_pos fun l o => (k l (by simpa using o)).pos).ne'))
    (Approx.tendsto_zeros A h (q.mono (subset_univ _))) (.inr ENNReal.coe_ne_top)).congr fun j => ?_
  simp only [Approx.measure, lintegral_smul_measure]
  rw [← lintegral_map q.baire.borel (Pt.measurable_comap π.ring),
    π.map_common e (fun i => (A i).monic j) (fun l => (A' l).monic j) fun i => (same _ i rfl j).1, lintegral_smul_measure,
    ← Finset.prod_mul_prod_compl (Finset.univ.map π.line), Finset.prod_map, Finset.prod_mul_distrib]
  simp only [fun i => (same _ i rfl j).2, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul]; ring

theorem Hom.map_zeros_of_surjective {P : Variety B' R' ι'} (π : Z.Hom P) (s : Surjective π.line) {y' : Pt B'} (e : y'.comap π.base = y)
    {χ : ι' → Pt R' → ℝ≥0∞} (h : ∀ i, Z.Proper y i (n i) (ψ i)) (r : ∀ i, ∀ x ∈ P.space y', χ (π.line i) x = ψ i (x.comap π.ring)) :
    (P.zeros y' χ).map (Pt.comap π.ring) = Z.zeros y ψ := by
  classical simpa using π.map_zeros (m := 1) e h (fun l o => (o (s l)).elim) r

variable {W : Variety R R' κ} {P : Variety B R' ι'} {e : κ ⊕ ι ≃ ι'} {χ : ι' → Pt R' → ℝ≥0∞} {m : κ → ℝ≥0} {u : Pt R' → ℝ≥0∞}

theorem IsTower.exists_approx (t : Z.IsTower W P e) {j m f} (h : P.Proper y (e (.inl j)) m f) : ∃ A : P.Approx {y} (e (.inl j)) m f,
    ∀ k, (∃ ξ ϖ c, W.Param j (A.mass k) ξ ∧ 0 < v (y ϖ) ∧ A.a k = ξ + P.alg ϖ * c) ∧ W.Monic (Pt.comap Z.alg ⁻¹' {y}) j (A.mass k) (A.a k) := by
  have := P.hasConst
  obtain ⟨ξ, -, w, -, C, p, -, -, s⟩ := W.exists_spread j
  obtain ⟨δ, q, M, Q, D, ϖ, c, l, r, o⟩ := exists_rows (φ := P.alg) anch.out (fun _ m => m.1) C.2 s p.pos (t.param_inl p).len_eq h
  have pos k : (0 : ℝ) < M k * δ := by have := (o k).1; positivity
  have par k := p.isPow (o k).2.1 (o k).1
  refine ⟨⟨_, c, _, fun k => ⟨_, ϖ k, D k, t.param_inl (par k), ⟨_, pos k, (o k).2.2⟩, rfl⟩, l, r⟩, fun k =>
    ⟨⟨_, _, _, par k, (EReal.coe_pos.2 (pos k)).trans_le ((o k).2.2 y rfl), rfl⟩, _, Z.alg (ϖ k), D k, par k, ⟨_, pos k, fun z m => ?_⟩, by simp [t.alg]⟩⟩
  simpa using (o k).2.2 _ m

theorem IsTower.lintegral_common (t : Z.IsTower W P e) {a : ι → R} {a' : κ → R'} (h : ∀ i, Z.Monic {y} i (n i) (a i))
    (o : ∀ j, (∃ ξ ϖ c, W.Param j (m j) ξ ∧ 0 < v (y ϖ) ∧ a' j = ξ + P.alg ϖ * c) ∧ W.Monic (Pt.comap Z.alg ⁻¹' {y}) j (m j) (a' j))
    (k : ∀ l, P.Monic {y} l ((e.symm l).elim m n) ((e.symm l).elim a' fun i => W.alg (a i))) (p : IsPot univ u) :
    ∫⁻ x, u x ∂P.common y (fun l => (e.symm l).elim a' fun i => W.alg (a i)) = ∫⁻ z, ∫⁻ x, u x ∂W.common z a' ∂Z.common y a := by
  have fibre := anch.out.preimage Z.alg
  obtain ⟨b, q⟩ := P.exists_lengths anch.out (p.mono (subset_univ _)) one_pos
  have h₁ := (rises_common anch.out k q y rfl).2
  have mem := ae_mem_space_common h
  have h₂ := (rises_common (Z := W) (K := Z.space y) (fibre.mono fun _ m => m.1) (a := a') (n := m)
    (fun j => let ⟨ξ, ϖ, c, p, ⟨ε, q, l⟩, e⟩ := (o j).2; ⟨ξ, ϖ, c, p, ⟨ε, q, fun z m => l z m.1⟩, e⟩) (b := b) (u := u) (c := 1)
    (by rw [← t.space_eq]; exact q)).lintegral mem fun j =>
      (isPot_common fibre (isClosed_singleton.preimage (by fun_prop)) (fun j => (o j).2) (b j)).aemeasurable (mem.mono fun _ m => m.1)
  simp only [← t.lintegral_len_common h fun j => (o j).1] at h₂
  rw [h₁, lintegral_add_right _ measurable_const, lintegral_const, common_univ h, e.symm.prod_comp, Fintype.prod_sumElim] at h₂
  simp only [one_mul, ← ENNReal.coe_mul] at h₂
  exact ((ENNReal.add_left_inj ENNReal.coe_ne_top).1 h₂).symm

theorem IsTower.lintegral_isPot (t : Z.IsTower W P e) (h : ∀ i, Z.Proper y i (n i) (ψ i)) (k : ∀ j, P.Proper y (e (.inl j)) (m j) (χ (e (.inl j))))
    (r : ∀ i, ∀ x ∈ P.space y, χ (e (.inr i)) x = ψ i (x.comap W.alg)) (p : IsPot univ u) : ∃ G : Pt R → ℝ≥0∞, Baire G ∧
    (∀ z ∈ Z.space y, ∫⁻ x, u x ∂W.zeros z (fun j => χ (e (.inl j))) = G z) ∧ ∫⁻ x, u x ∂P.zeros y χ = ∫⁻ z, G z ∂Z.zeros y ψ := by
  have A i := (Variety.exists_approx (h i)).some
  choose C o using fun j => t.exists_approx (k j)
  have fibre := anch.out.preimage Z.alg
  have into : MapsTo (Pt.comap W.alg) (P.space y) (Z.space y) := fun x s => (t.space_eq y ▸ s).1
  have this l : ∃ (w : ℝ≥0) (D : P.Approx {y} l w (χ l)), P.Proper y l w (χ l) ∧ ∀ k, D.a k = (e.symm l).elim (C · |>.a k) (fun i => W.alg ((A i).a k)) ∧
      D.c k = (e.symm l).elim (C · |>.c k) (A · |>.c k) ∧ D.mass k = (e.symm l).elim (C · |>.mass k) (A · |>.mass k) := by
    obtain ⟨j | i, rfl⟩ := e.surjective l
    · exact ⟨_, C j, k j, by simp⟩
    refine ⟨n i, ⟨fun k => W.alg ((A i).a k), _, _, fun k => ?_, (A i).tendsto, fun x s => r i x s ▸ (A i).rises _ (into s)⟩,
      ((h i).comap _ into (t.depth_inr i)).congr fun x s => (r i x s).symm, by simp⟩
    obtain ⟨ξ, ϖ, c, q, l, s⟩ := (A i).monic k
    exact ⟨_, ϖ, W.alg c, t.param_inr q, l, by simp [s, t.alg]⟩
  choose w D h' same using this
  let G k (z : Pt R) := ∫⁻ x, u x ∂(∏ j, (C j).c k) • W.common z (C · |>.a k)
  have pot k : IsPot (Z.space y) (G k) :=
    (((isPot_lintegral_common fibre (isClosed_singleton.preimage (by fun_prop)) (fun j => (o j k).2) (p.mono (subset_univ _))).const_mul
      ENNReal.coe_ne_top).mono fun _ m => m.1).congr fun _ _ => (lintegral_smul_measure (∏ j, (C j).c k) u).symm
  have rises : Rises (Z.space y) G fun z => ∫⁻ x, u x ∂W.zeros z fun j => χ (e (.inl j)) := fun z s => by
    have := fibre.isAnchored s.1
    have sub : W.space z ⊆ P.space y := t.space_eq y ▸ space_subset s
    let C' j : W.Approx {z} j (m j) (χ (e (.inl j))) := ⟨_, _, _, fun k => (o j k).2.at s.1, (C j).tendsto, fun x s => (C j).rises x (sub s)⟩
    exact ⟨Approx.monotone C' (p.mono (subset_univ _)), Approx.iSup_eq C' (n := m) (fun j => by
      simpa only [funext (t.depth_inl j)] using (k j).mono sub) (p.mono (subset_univ _))⟩
  have step k : ∫⁻ x, u x ∂Approx.measure D k = ∫⁻ z, G k z ∂Approx.measure A k := by
    have := t.lintegral_common (fun i => (A i).monic k) (fun j => o j k) (fun l => (same l k).1 ▸ (same l k).2.2 ▸ (D l).monic k) p
    simp only [Approx.measure, G, lintegral_smul_measure, fun l => (same l k).1, fun l => (same l k).2.1, this, ENNReal.smul_def, smul_eq_mul,
      lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    rw [e.symm.prod_comp, Fintype.prod_sumElim, ENNReal.coe_mul, mul_assoc, mul_left_comm]
  choose H baire _ eq using fun k => (pot k).exists_baire
  have lim z (s : z ∈ Z.space y) := (rises z s).2.symm.trans (iSup_congr fun k => eq k s)
  refine ⟨_, .iSup baire, lim, ?_⟩
  rw [← lintegral_congr_ae (ae_mem_space.mono lim), rises.lintegral ae_mem_space fun k => (pot k).aemeasurable ae_mem_space,
    ← Approx.iSup_eq D h' (p.mono (subset_univ _))]
  simp only [step, ← Approx.iSup_eq A h (pot _)]
  exact le_antisymm (iSup_mono fun k => le_iSup_of_le k le_rfl) <| iSup₂_le fun k l => le_iSup_of_le (max k l) <|
    (Approx.monotone A (pot k) (le_max_right k l)).trans (lintegral_mono_ae ((Approx.ae_mem A _).mono fun z s => (rises z s).1 (le_max_left k l)))

theorem IsTower.fubini {W : Variety R R' κ} {P : Variety B R' ι'} {e : κ ⊕ ι ≃ ι'} (t : Z.IsTower W P e) {χ : ι' → Pt R' → ℝ≥0∞} {m : κ → ℝ≥0}
    (h : ∀ i, Z.Proper y i (n i) (ψ i)) (k : ∀ j, P.Proper y (e (.inl j)) (m j) (χ (e (.inl j))))
    (r : ∀ i, ∀ x ∈ P.space y, χ (e (.inr i)) x = ψ i (x.comap W.alg)) {u : Pt R' → ℝ≥0∞} (b : Baire u) :
    AEMeasurable (fun z => ∫⁻ x, u x ∂W.zeros z fun j => χ (e (.inl j))) (Z.zeros y ψ) ∧
      ∫⁻ x, u x ∂P.zeros y χ = ∫⁻ z, ∫⁻ x, u x ∂W.zeros z fun j => χ (e (.inl j)) ∂Z.zeros y ψ := by
  have ker : IsKernel fun z : Z.space y => W.zeros z fun j => χ (e (.inl j)) := by
    refine Pt.isKernel (fun _ => inferInstance) ⟨∏ j, m j, fun z => ?_⟩ fun p b => ?_
    · have := Pt.IsAnchored.of_comap (mem_space.1 z.2).1
      exact (zeros_univ fun j => by simpa only [funext (t.depth_inl j)] using (k j).mono (t.space_eq y ▸ space_subset z.2)).le
    obtain ⟨G, q, e, -⟩ := t.lintegral_isPot h k r b.isContinuousPotential₂.isPot
    simpa only [integral_basic b, e _ (Subtype.prop _)] using (q.comp_continuous continuous_subtype_val).ennreal_toReal
  have res := Measure.restrict_eq_self_of_ae_mem (ae_mem_space (Z := Z) (y := y) (ψ := ψ))
  have main {u : Pt R' → ℝ≥0∞} (b : Baire u) := (ker.lintegral_mix ((Z.zeros y ψ).comap (↑)) b).trans
    (lintegral_subtype_comap (Z.measurableSet_space y) fun z => ∫⁻ x, u x ∂W.zeros z fun j => χ (e (.inl j)))
  rw [res] at main
  refine ⟨res ▸ aemeasurable_restrict_of_measurable_subtype (Z.measurableSet_space y) (ker.baire_lintegral b).borel, .trans ?_ (main b)⟩
  congr 1
  refine ext_isPot inferInstance inferInstance fun u p => ?_
  obtain ⟨G, -, e, f⟩ := t.lintegral_isPot h k r p
  rw [main p.baire, f, lintegral_congr_ae (ae_mem_space.mono e)]

end Variety
end QuaternionForms

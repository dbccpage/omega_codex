import Gln.GaussianModel.QuaternionForms.Zeros.Lattice.LatticeAction
import Gln.GaussianModel.QuaternionForms.Rings.Tensor.Results

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Resultant Variety
open scoped ENNReal NNReal

variable {E B R ι : Type} [VField E] [NRing B] [NRing R] [Fintype ι] {Z Z' : Variety B R ι} {y : Pt B} {K : Set (Pt B)} {i : ι}
  {a a' : ι → R} {n : ι → ℝ≥0} {b : R} {μ ν : Measure (Pt R)} {γ : Type*} [MulAction 𝔖 γ] [Nominal γ] {z : γ}

namespace Resultant

abbrev actAt (Z : Variety B R ι) (φ : B →ᵣ 𝒪 E) : Act R (MvPowerSeries ι (𝒪 E)) := φ.series.toAct.comp Z.act

theorem length_eq (φ : B →ᵣ 𝒪 E) (s : Set R) : Z.length φ s = seriesQuotientLength (actAt Z φ '' s) := by
  rw [seriesQuotientLength, colen, sumOfImages₄, Submodule.span_eq_iSup_of_singleton_spans, iSup_image]; rfl

theorem length_smul {g : 𝔖} (e : g • Z.act = Z'.act) (φ : B →ᵣ 𝒪 E) :
    Z'.length φ (insert (g • b) (range fun i => g • a i)) = Z.length φ (insert b (range a)) := by
  rw [length_eq, length_eq, eq_comm, ← seriesQuotientLength_copy g]; simp [image_insert_eq, ← range_comp', ← e]

theorem common_congr (h : ∀ μ, Z.IsCommon y a μ ↔ Z'.IsCommon y a' μ) : Z.common y a = Z'.common y a' := by
  unfold common; rw [funext fun μ => propext (h μ)]

theorem isCommon_copy {g : 𝔖} (e : g • Z'.act = Z.act) (f : Z'.alg = Z.alg) (h : Z.IsCommon y a μ) : Z'.IsCommon y a μ :=
  ⟨h.1, f ▸ h.2, fun k b p q r s => by
    rw [← length_smul e]
    simpa [mul_smul] using h.len (g * k ·) (b := g • b) (by simpa [mul_smul]) (by simpa [mul_smul, ← e]) (by simpa [mul_smul]) (by simpa [← e])⟩

def copy (g : 𝔖) (Z : Variety B R ι) : Variety B R ι := { Z with
  act := g • Z.act
  unital := ⟨by simp [Act.smul_apply]⟩
  act_alg := fun p => by rw [Act.smul_apply, ← map_smul Z.alg, Z.act_alg (inv_apart_iff.2 p)]; simp
  act_incl := let ⟨k, z, p, e⟩ := Z.act_incl; ⟨(g * k ·), g • z, by simpa [mul_smul], fun i a q => by
    rw [Act.smul_apply, ← map_smul (Z.incl i), e _ _ (inv_apart_iff.2 q)]; simp [mul_smul, Act.smul_apply]⟩ }

theorem common_copy (g : 𝔖) : (copy g Z).common y a = Z.common y a :=
  common_congr fun _ => ⟨isCommon_copy (g := g) rfl rfl, isCommon_copy (inv_smul_smul g _) rfl⟩

theorem isCommon_smul (h : Z.IsCommon y a μ) (g : ι → 𝔖) : Z.IsCommon y (fun i => g i • a i) μ :=
  ⟨h.1, h.2, fun k b => by simpa only [mul_smul] using h.len (fun i => k i * g i) (b := b)⟩

theorem common_copies (g : ι → 𝔖) : Z.common y (fun i => g i • a i) = Z.common y a :=
  common_congr fun _ => ⟨fun h => by simpa using isCommon_smul h g⁻¹, (isCommon_smul · g)⟩

variable (Z) in
theorem measure_ext [A : y.IsAnchored] [μ.Regular] [ν.Regular] (p : ∀ᵐ x ∂μ, x.comap Z.alg = y) (q : ∀ᵐ x ∂ν, x.comap Z.alg = y)
    (h : ∀ b, ∫⁻ x, x.len b ∂μ = ∫⁻ x, x.len b ∂ν) : μ = ν :=
  have := Z.hasConst_base; have := Z.serves.hasConst
  Pt.measure_ext_len (A.out.preimage Z.alg) p q fun b _ _ => h b

theorem exists_fresh (a : ι → R) (b : R) (z : γ) : ∃ (g : ι → 𝔖) (k : 𝔖), (Pairwise fun i j => g i • a i ⫫ g j • a j) ∧ (∀ i, g i • a i ⫫ z) ∧
    (∀ i, k • b ⫫ g i • a i) ∧ k • b ⫫ z := by
  obtain ⟨g, p, q⟩ := exists_copies a z
  obtain ⟨k, r⟩ := exists_apart_copy b (fun i => g i • a i, z)
  exact ⟨g, k, p, q, fun i => ((apart_prod.1 r).1.symm.apply i).symm, (apart_prod.1 r).2⟩

theorem common_eq [y.IsAnchored] (h : Z.IsCommon y a μ) : Z.common y a = μ := by
  have k : Z.IsCommon y a (Z.common y a) := by rw [common, dite_eq_left ⟨μ, h⟩]; exact Exists.choose_spec _
  have := h.regular
  refine measure_ext Z k.comap h.comap fun b => ?_
  obtain ⟨g, j, p, q, r, s⟩ := exists_fresh a b Z.act
  simpa using (k.len g p q r s).trans (h.len g p q r s).symm

theorem monic_smul {n} (h : Z.Monic K i n b) (g : 𝔖) : Z.Monic K i n (g • b) :=
  let ⟨_, ϖ, c, p, l, e⟩ := h; ⟨_, g • ϖ, g • c, p.smul g, by simpa using l, by simp [e]⟩

theorem monic_iff {n} : Z.Monic {y} i n b ↔ ∃ ξ ϖ c, Z.Param i n ξ ∧ 0 < v (y ϖ) ∧ b = ξ + Z.alg ϖ * c :=
  exists₃_congr fun _ _ _ => and_congr_right' <| and_congr_left' ⟨fun ⟨_, p, l⟩ => (EReal.coe_pos.2 p).trans_le (l _ rfl), fun h =>
    let ⟨ε, p, l⟩ := EReal.exists_between_coe_real h; ⟨ε, EReal.coe_pos.1 p, by simpa using l.le⟩⟩

theorem exists_eqns (h : ∀ i, Z.Monic K i (n i) (a i)) (p : Pairwise fun i j => a i ⫫ a j) (q : ∀ i, a i ⫫ Z.act) (r : ∀ i, a i ⫫ z) :
    ∃ f ϖ M, (Eqns n f ϖ fun i => Z.act (a i)) ∧ (∀ i, ϖ i ⫫ z) ∧ ∀ i, ∀ y ∈ K, y.hom (ϖ i) ∈ levels _ M 1 := by
  obtain ⟨f, ϖ, s, k⟩ := exists_vars (Z := Z) (.refl ι) (S := fun ϖ => ∀ᶠ M in atTop, ∀ y ∈ K, y.hom ϖ ∈ levels _ M 1) (by simp [mem_levels])
    (fun i => let ⟨ξ, ϖ, c, p, ⟨ε, o, l⟩, e⟩ := h i; ⟨ξ, ϖ, c, p, (eventually_le (EReal.coe_pos.2 o)).mono fun _ k y m => k.trans (l y m), e⟩)
    p fun i => apart_prod.2 ⟨q i, r i⟩
  choose k l r d _ using k
  obtain ⟨M, l⟩ := (eventually_all.2 l).exists
  exact ⟨f, ϖ, M, ⟨k, s, fun i j => (commute_of_pairwise p i j).map _, d⟩, r, l⟩

theorem pos_of_level {c : 𝒪 E} {M} (h : c ∈ levels E M 1) : 0 < v (c : E) := (EReal.coe_pos.2 (by positivity)).trans_le h

theorem exists_lattice (h : ∀ i, Z.Monic {y} i (n i) (a i)) (p : Pairwise fun i j => a i ⫫ a j) (q : ∀ i, a i ⫫ Z.act) :
    ∃ (N θ : _) (σ : Act R (𝒪 y.Field)) (z : Frame), IsRep (fun i => actAt Z y.hom (a i)) (∏ i, n i) N θ ∧ (∀ b, b ⫫ z → σ b = θ (actAt Z y.hom b)) ∧
      Z.IsCommon y a ((N : ℝ≥0∞) • σ.measure) := by
  obtain ⟨f, ϖ, M, k, -, l⟩ := exists_eqns h p q q
  obtain ⟨N, θ, σ, z, r, e⟩ := Eqns.exists_rep (ρ := actAt Z y.hom) (k.map y.hom) fun i => pos_of_level (l i y rfl)
  refine ⟨N, θ, σ, z, r, e, .smul (by simp), Measure.ae_smul_measure ?_ _, fun g b p' q' s t => ?_⟩
  · filter_upwards [Measure.support_mem_ae_of_regular] with x m
    obtain ⟨w, k⟩ := r.const
    refine (Act.comap_of_support (z := (z, w, Z.act)) m fun c s => ?_).trans y.pt_hom
    simp only [apart_prod] at s
    simp [e _ (Z.alg.apart s.1), e 1, Z.act_alg s.2.2, k _ (y.hom.apart s.2.1)]
  · obtain ⟨j, f, c⟩ := exists_perm p p' q q'
    obtain ⟨b, rfl⟩ := MulAction.surjective j b
    rw [← f] at t; simp only [← c, smul_apart_smul, length_smul f, Pt.len_smul] at s t ⊢
    have u {γ : Type} [MulAction 𝔖 γ] {z : γ} (h : b ⫫ z) : (fun _ : ℕ => b) ⫫ z := h.of fun _ e => funext fun _ => e
    rw [length_eq, image_insert_eq, ← range_comp', r.seriesQuotientLength_eq e (u (by apart)) (u (pi_apart.2 fun i => (s i).symm).symm) (by simp), lintegral_smul_measure]; rfl

theorem IsRes.length [VComplete E] {ϖ : ι → B} {N M u} {z : Frame} (r : IsRes ϖ (insert (Z.act b) (range fun i => Z.act (a i))) N u z) (φ : B →ᵣ 𝒪 E)
    (m : ∀ i, φ (ϖ i) ∈ levels E M 1) : Z.length φ (insert b (range a)) = N * lenLim φ.pt (fun n => u (n * (M + 1))) ∧
      ∃ w : E, ∀ (s : ℝ) (n : ℕ), s ≤ n → φ.pt.lenTo s (u (n * (M + 1))) = lenTo s w := by
  obtain ⟨w, l, e⟩ := r (complete_levels M) φ.toRingHom m
  have k (s : ℝ) (n : ℕ) (h : s ≤ n) : φ.pt.lenTo s (u (n * (M + 1))) = lenTo s (w : E) := (lenTo_eq (mem_levels_mul.1 (l _)) h).symm
  refine ⟨?_, w, k⟩
  simp only [lenLim, k _ _ le_rfl, ← len_eq_iSup, ← Len_top_img, length_eq]
  simpa [image_insert_eq, ← range_comp', NHom.series_apply, colen, img] using e Len ∅

end Resultant

namespace Variety

theorem isCommon_common [y.IsAnchored] (h : ∀ i, Z.Monic {y} i (n i) (a i)) : Z.IsCommon y a (Z.common y a) := by
  obtain ⟨g, p, q⟩ := exists_copies a Z.act
  obtain ⟨N, -, σ, -, -, -, c⟩ := exists_lattice (fun i => monic_smul (h i) (g i)) p q
  rw [← common_eq c, common_copies] at c
  simpa using isCommon_smul c g⁻¹

theorem common_univ [y.IsAnchored] (h : ∀ i, Z.Monic {y} i (n i) (a i)) : Z.common y a univ = (∏ i, n i : ℝ≥0) := by
  obtain ⟨g, p, q⟩ := exists_copies a Z.act
  obtain ⟨N, θ, σ, z, r, e, c⟩ := exists_lattice (fun i => monic_smul (h i) (g i)) p q
  rw [← common_copies g, common_eq c, ← ENNReal.ofReal_coe_nnreal, ← r.rank]
  simp [Act.measure_univ, e 1]

theorem common_smul [y.IsAnchored] (_h : ∀ i, Z.Monic {y} i (n i) (a i)) (g : ι → 𝔖) : Z.common y (fun i => g i • a i) = Z.common y a := common_copies g

theorem lintegral_len_common [y.IsAnchored] [VComplete E] (h : ∀ i, Z.Monic {y} i (n i) (a i)) (p : Pairwise fun i j => a i ⫫ a j) (q : ∀ i, a i ⫫ Z.act)
    (r : ∀ i, b ⫫ a i) (s : b ⫫ Z.act) {φ : B →ᵣ 𝒪 E} (e : φ.pt = y) : ∫⁻ x, x.len b ∂Z.common y a = Z.length φ (insert b (range a)) := by
  have := Z.hasConst_base
  obtain ⟨f, ϖ, M, k, -, l⟩ := exists_eqns h p q q
  obtain ⟨N, u, z, t⟩ := k.exists_res fun i => (r i).comm.map Z.act
  have := (isCommon_common h).len 1 (b := b)
  simp only [Pi.one_apply, one_smul] at this
  rw [this p q r s, (t.length _ (l · y rfl)).1, (t.length φ fun i => by simpa [mem_levels] using l i _ e).1, e, y.pt_hom]

theorem common_symm [y.IsAnchored] [DecidableEq ι] (h : ∀ i, Z.Monic {y} i (n i) (a i)) {m} (k : Z.Monic {y} i m b) :
    ∫⁻ x, x.len b ∂Z.common y a = ∫⁻ x, x.len (a i) ∂Z.common y (update a i b) := by
  obtain ⟨g, j, p, q, r, s⟩ := Resultant.exists_fresh a b Z.act
  have r' (l) := (r l).symm
  have u := (isCommon_common h).len g p q r s
  have w := (isCommon_common (Z := Z) (y := y) (a := update a i b) (n := update n i m) (by grind)).len (update g i j) (b := g i • a i)
    (by grind [Pairwise]) (by grind) (by grind [Pairwise]) (q i)
  simp only [Pt.len_smul] at u w
  rw [u, w]; congr 1
  simp only [Subset.antisymm_iff, insert_subset_iff, range_subset_iff]
  refine ⟨⟨.inr ⟨i, by simp⟩, fun l => ?_⟩, .inr ⟨i, rfl⟩, fun l => ?_⟩ <;> obtain rfl | o := eq_or_ne l i
  exacts [.inl rfl, .inr ⟨l, by simp [o]⟩, by simp, .inr ⟨l, by simp [o]⟩]

theorem _root_.QuaternionForms.Resultant.exists_formula (h : ∀ i, Z.Monic K i (n i) (a i)) (b : R) : ∃ (N : ℕ) (u : ℕ → B), ∀ y ∈ K, y.IsAnchored →
    ∃ w : y.Field, ∫⁻ x, x.len b ∂Z.common y a = N * len w ∧ ∀ (s : ℝ) (n : ℕ), s ≤ n → y.lenTo s (u n) = lenTo s w := by
  have := Z.hasConst_base
  obtain ⟨g, j, p, q, r, s⟩ := Resultant.exists_fresh a b Z.act
  obtain ⟨f, ϖ, M, k, -, l⟩ := exists_eqns (fun i => monic_smul (h i) (g i)) p q q
  obtain ⟨N, u, z, t⟩ := k.exists_res fun i => (r i).comm.map Z.act
  refine ⟨N, fun n => u (n * (M + 1)), fun y m _ => ?_⟩
  obtain ⟨e, w, f⟩ := t.length _ (l · y m)
  have := (isCommon_common (y := y) fun i => let ⟨ξ, ϖ, c, p, ⟨ε, o, l⟩, e⟩ := h i; ⟨ξ, ϖ, c, p, ⟨ε, o, by simpa using l y m⟩, e⟩).len g p q r s
  rw [y.pt_hom] at e f
  exact ⟨w, by simpa only [Pt.len_smul, e, lenLim, f _ _ le_rfl, len_eq_iSup] using this, f⟩

theorem isPot_common (k : Pt.Anchored K) (c : IsClosed K) (h : ∀ i, Z.Monic K i (n i) (a i)) (b : R) :
    IsPot K fun y => ∫⁻ x, x.len b ∂Z.common y a := by
  obtain ⟨N, u, h⟩ := exists_formula h b
  choose w e f using fun y m => h y m ⟨k.mono (singleton_subset_iff.2 m)⟩
  refine ((IsPot.iSup c (fun n => (IsContinuousPotential.lenTo n (u n)).isPot) fun y m i j l => ?_).const_mul (ENNReal.natCast_ne_top N)).congr fun y m => ?_
  · simp only [f y m _ _ le_rfl]; gcongr
  · simp only [f y m _ _ le_rfl, e y m, len_eq_iSup]

theorem common_scale [A : y.IsAnchored] (h : ∀ i, Z.Monic {y} i (n i) (a i)) {r : ℝ} (p : 0 < r) :
    Z.common (y.scale r) a = (Z.common y a).map (Pt.scale r) := by
  have A' : (y.scale r).IsAnchored := ⟨fun s t o l => by simpa [Pt.within_scale p] using A.out (s / r) (t / r) (by positivity) (by gcongr)⟩
  have k (K) (l : K ⊆ {y, y.scale r}) (i) : Z.Monic K i (n i) (a i) := by
    obtain ⟨ξ, ϖ, c, q, ⟨ε, o, k⟩, e⟩ := h i
    refine ⟨ξ, ϖ, c, q, ⟨min ε (r * ε), by positivity, fun x m => ?_⟩, e⟩
    obtain rfl | rfl := l m
    · exact le_v_of_le (k _ rfl) (min_le_left ..)
    · exact le_v_of_le (by rw [Pt.v_scale p, EReal.coe_mul]; gcongr; exact k _ rfl) (min_le_right ..)
  have c := Pt.continuous_scale (R := R) p
  have := regular_map (μ := Z.common y a) c
  refine measure_ext Z (isCommon_common (k _ (by simp))).comap ((ae_map_iff c.aemeasurable (Pt.measurable_comap _ (.singleton _))).2 <|
    (isCommon_common h).comap.mono fun x e => by simp [Pt.comap_scale p, e]) fun b => ?_
  obtain ⟨N, u, h⟩ := exists_formula (k _ subset_rfl) b
  obtain ⟨w, e, f⟩ := h _ (by simp) A
  obtain ⟨w', e', f'⟩ := h _ (by simp) A'
  rw [lintegral_map (Pt.measurable_len b) c.measurable]
  simp only [Pt.len_scale p]
  rw [lintegral_const_mul _ (Pt.measurable_len b), e, e', mul_left_comm, ← (Rescale.scales _ p).len_map, len_eq_iSup, len_eq_iSup]
  congr! 4 with s
  obtain ⟨n, l⟩ := exists_nat_ge (max (s : ℝ) (s / r))
  rw [(Rescale.scales _ p).lenTo_map, ← f' _ n (le_of_max_le_left l), ← f _ n (le_of_max_le_right l), Pt.lenTo_scale p]

end Variety
end QuaternionForms

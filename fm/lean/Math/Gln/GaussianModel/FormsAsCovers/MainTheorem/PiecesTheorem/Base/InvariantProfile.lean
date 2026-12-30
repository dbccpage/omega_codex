import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.LocalEquations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.Defs
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Rules GaussianFoundations.Laurent Lin.Sub Filter Topology MeasureTheory Legs FormsAsCovers.Tuples
open Grand.Volume (Exact)
open GaussianFoundations.TestsBoundedBy (even odd spare)
open FormsAsCovers.Bound.Base (Has value integers has_value mem_localRing)
variable {Z : GaussianFoundations.Flow} {G : Type} [Group G] [TopologicalSpace G]

variable (Z G) in
structure Zone where
  ψ : Z → ℝ
  profile : IsProfile ψ
  continuous : Continuous ψ
  mass_eq : mass ψ = 1
  π : Bool → G →ₜ* Z
  flat (b g) : Z.pos (π b g) = 0
  invariant (g σ) : ψ (π true g * σ * (π false g)⁻¹) = ψ σ

namespace Zone
variable (z : Zone Z G)

def Space : Type := tsupport z.ψ
deriving MetricSpace, MeasurableSpace

instance : BorelSpace z.Space := Subtype.borelSpace _
instance : CompactSpace z.Space := isCompact_iff_compactSpace.1 z.profile.3

instance : MulAction G z.Space where
  smul g σ := ⟨_, map_mem_closure (f := fun σ => z.π true g * σ * (z.π false g)⁻¹) (by fun_prop) σ.2 fun σ n => (z.invariant g σ).trans_ne n⟩
  one_smul σ := Subtype.ext (show _ * _ * _ = _ by simp)
  mul_smul g h σ := Subtype.ext (show _ * _ * _ = _ * (_ * _ * _) * _ by simp [mul_assoc])

theorem val_smul (g : G) (σ : z.Space) : (g • σ).1 = z.π true g * σ.1 * (z.π false g)⁻¹ := rfl

instance : ContinuousSMul G z.Space :=
  ⟨Continuous.subtype_mk ((((z.π true).continuous.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).mul ((z.π false).continuous.comp continuous_fst).inv) _⟩

def μ : Measure z.Space := (volume.withDensity (.ofReal <| z.ψ ·)).comap (·.1)

theorem embedding : MeasurableEmbedding fun σ : z.Space => σ.1 := .subtype_coe (isClosed_tsupport _).measurableSet

theorem map_μ : z.μ.map (·.1) = volume.withDensity (.ofReal <| z.ψ ·) := by
  have m := (isClosed_tsupport z.ψ).measurableSet
  refine (map_comap_subtype_coe m _).trans ?_
  rw [restrict_withDensity m, ← withDensity_indicator m, (Set.indicator_eq_self (f := (ENNReal.ofReal <| z.ψ ·))).2 ((Function.support_comp_subset ENNReal.ofReal_zero _).trans (subset_tsupport _))]

theorem integral_μ (f : Z → ℝ) : integral z.μ (f ·.1) = ∫ σ, z.ψ σ * f σ := by
  rw [← z.embedding.integral_map, map_μ, integral_withDensity_eq_integral_toReal_smul z.continuous.measurable.ennreal_ofReal (by simp)]
  simp [ENNReal.toReal_ofReal (z.profile.1 _)]

instance : IsProbabilityMeasure z.μ := ⟨(ENNReal.toReal_eq_one_iff _).1 (.trans (by simpa using! z.integral_μ 1) z.mass_eq)⟩

theorem preserving (g : G) : MeasurePreserving (g • ·) z.μ z.μ := by
  have p := (measurePreserving_mul_right volume (z.π false g)⁻¹).comp (measurePreserving_mul_left volume (z.π true g))
  refine ⟨(continuous_const_smul g).measurable, z.embedding.map_injective ?_⟩
  rw [Measure.map_map z.embedding.measurable (continuous_const_smul g).measurable]
  refine (Measure.map_map p.1 z.embedding.measurable).symm.trans (Measure.ext fun s m => ?_)
  rw [map_μ, Measure.map_apply p.1 m, withDensity_apply _ m, withDensity_apply _ (p.1 m), ← p.setLIntegral_comp_preimage m z.continuous.measurable.ennreal_ofReal]
  simp only [Function.comp, z.invariant]
end Zone

variable {L Ω : Lin} [World L] [Sheaves L] [Places L] {c : GaussianFoundations.Curve L Z} {ι : Type} [Finite ι] {s t : ℝ}
  [RegularDivisors L] [MovingDivisors c] [Graphs c] [PurePlaces c] [GraphHeights c] [GraphBoxes c] [Tensor Ω] [Complete Ω] [Products Ω] (z : Zone Z G)

variable (c) in
structure Zone.OddSiteBox (m : ℕ) extends BandWithDisjointSites c where
  g : Laurent.Sym
  width : k = m + 1
  eq : ψ = (m + 1 : ℝ) • z.ψ
  even (a : Site) : g (j a) = TestsBoundedBy.even a
  odd : g '' toFrame.sites ⊆ .range TestsBoundedBy.odd

instance (m) : Nonempty (z.OddSiteBox c m) := by
  obtain ⟨f, k, -⟩ := exists_frame c m.succ_pos Set.countable_empty
  obtain ⟨b, rfl, e⟩ := exists_band_of_frame_of_isProfile f (z.profile.smul m.cast_add_one_pos.le) (z.continuous.const_smul _) (by simp [k, z.mass_eq])
  obtain ⟨g, h⟩ := exists_perm_on odd b.factor.countable
  exact ⟨⟨b, even.trans g.symm.toEmbedding, Set.range_subset_iff.2 fun s m => by simpa using h _ m⟩, g, k, e, by simp, Set.image_subset_iff.2 fun s m => ⟨s, (h s m).symm⟩⟩

namespace Doubled
variable (D : Doubled Ω c) [Exact D.k]

theorem val_perm (σ g) (X : Ω.Sub ι) : D.val σ (perm g X) = perm g (D.val σ X) :=
  D.natural (D.plane.isNear_res σ) (D.extends_val σ) (D.val σ) (perm g) (perm g) (fun _ _ Y => by simpa using (D.extends_val σ).slow (perm g Y))
    (fun _ _ C m => (D.extends_val σ).fast (by simpa using m)) X

theorem box_perm (b : BandWithDisjointSites c) {g h : Laurent.Sym} (e : ∀ s, h (b.j s) = b.j (g s)) (fix : ∀ s ∈ b.sites, h s = s) (X : Ω.Sub ι) :
    b.val D (perm g X) = perm h (b.val D X) := by
  have move {A : Lin} [Tensor A] {ι : Type} [Finite ι] (X : A.Sub ι) := TestsBoundedBy.perm_move (exists_on X).choose_spec.2 fun s _ => e s
  refine D.natural (b.isNear D) (b.extends_val D) _ _ _ (fun _ _ Y => ?_) (fun _ _ C m => ((b.extends_val D).fast (by simpa using m)).trans (move C).symm) X
  have : b.jet (perm g Y) = perm h (b.jet Y) := (funs c).incl.eq_iff.1 (by simp [← move, b.perm_jets (b.isOff Y) fix])
  simpa [this] using (b.extends_val D).slow (perm g Y)

theorem val_move {τ : SitedFieldEmbedding Ω Ω} {u : Bool → Z} (fix : D.k ≤ .equalizer τ (.id Ω))
    (leg : ∀ ⦃ι : Type⦄ [Finite ι] b (Y : (funs c).lin.Sub ι), τ (D.leg b Y) = D.leg b (translate c (u b) Y)) (σ) (X : Ω.Sub ι) :
    D.val ((u true)⁻¹ * σ * u false) (τ X) = τ (D.val σ X) :=
  D.natural (D.plane.isNear_res σ) (D.extends_val σ) (D.val ((u true)⁻¹ * σ * u false)) τ.toEmb τ.toEmb (fun _ _ Y => by rw [leg]; exact ((D.extends_val _).slow _).trans (by simp [leg, mul_assoc]))
    (fun _ _ C m => (D.extends_val _).fast (D.fast_le fix (fun _ _ => leg false) m)) X

variable {k : SubField Ω} (le : k ≤ D.k)

abbrev residues : Residues k z.Space :=
  ⟨(D.val ·.1), (D.val_perm ·.1), fun σ _ m => (D.extends_val σ.1).fast (SubField.sup_left (le m)), (D.continuous_val · |>.comp continuous_subtype_val), z.μ⟩

variable {D z le} in
theorem mem_ring {x} : x ∈ (D.residues z le).ring ↔ ∀ σ ∈ tsupport z.ψ, x ∈ integers (D.val σ) :=
  mem_localRing.trans ⟨fun h σ m => h.2 _ ⟨⟨σ, m⟩, rfl⟩, fun h => ⟨trivial, Set.forall_mem_range.2 fun σ => h σ.1 σ.2⟩⟩

theorem leg_mem (b) (x : Op (funs c).lin) : x.map (D.leg b).toHom ∈ (D.residues z le).ring := mem_ring.2 fun σ _ => by
  cases b
  · exact ⟨_, (D.extends_val σ).fast (Op.graph_map (D.leg false).toHom x ▸ D.plane.fast_mem _)⟩
  · exact ⟨x.map (D.plane.res σ).slow.toHom, by simpa only [Has, Op.graph_map] using (D.extends_val σ).slow x.graph⟩

variable {z} {m : ℕ} (b : z.OddSiteBox c m)

theorem integral (x : (D.residues z le).ring) (σ) (h : σ ∈ tsupport b.ψ) : x.1 ∈ integers (D.val σ) :=
  mem_ring.1 x.2 σ (tsupport_mul_subset_right (f := fun _ => (m + 1 : ℝ)) (by rwa [b.eq] at h))

def level (t : ℝ) : Z → ℝ := (Set.projIcc 0 1 zero_le_one (t / (m + 1))).1 • b.ψ

omit [RegularDivisors L] [MovingDivisors c] [Graphs c] [PurePlaces c] [GraphHeights c] [GraphBoxes c] in
theorem level_spec (t) : IsProfile (level b t) ∧ level b t ≤ b.ψ :=
  ⟨b.profile.smul (Set.projIcc ..).2.1, fun σ => mul_le_of_le_one_left (b.profile.1 σ) (Set.projIcc ..).2.2⟩

theorem level_eq (p : 0 ≤ t) (l : t ≤ m + 1) : level b t = (t / (m + 1)) • b.ψ := by rw [level, Set.projIcc_of_mem _ ⟨by positivity, div_le_one_of_le₀ l (by positivity)⟩]

theorem layer (x : (D.residues z le).ring) (p : 0 ≤ s) (l : s ≤ t) (h : t ≤ m + 1) : (t - s) / (m + 1) * MeasureTheory.integral z.μ (fun σ => ‖value (D.val σ.1) x.1‖) ≤
    exc (img (value (b.val D) x.1) (D.leg false (b.ideal (level b s)))) (D.leg false (b.ideal (level b t))) := by
  have pos := m.cast_add_one_pos (α := ℝ)
  have := b.mul_integral_le_excess_layer D x.1.graph .snd (div_nonneg p pos.le) (div_le_div_of_nonneg_right l pos.le) (div_le_one_of_le₀ h pos.le)
  rw [b.integral_eq D (D.integral le b x) .snd (g := (‖·‖)) fun _ => rfl, ← level_eq b p (l.trans h), ← level_eq b (p.trans l) h, has_value (b.integral D (D.integral le b x))] at this
  simp only [b.eq, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, b.width, Nat.cast_succ] at this
  rw [mul_left_comm, ← sub_div] at this; rw [z.integral_μ fun σ => ‖value (D.val σ) x.1‖]
  refine (le_of_mul_le_mul_left this pos).trans (excess_mono₃ (Lin.Sub.map_le_iff.2 fun w m => ?_) (pow_unit ..).ge)
  exact mem_img.2 ⟨_, Lin.Sub.mem_pow.1 m.2 (.inl ()), by simpa using mem_graph_iff.1 m.1⟩

def box : (D.residues z le).Box (m + 1) :=
  have int (x) := b.integral D (D.integral le b x)
  { ρ := (MulSemiringAction.toRingHom _ _ b.g).comp ((valueHom (b.val D)).comp (Subring.inclusion fun x h => int ⟨x, h⟩))
    smul g x y e := Op.graph_inj.1 <| by
      change (b.g • value _ y.1).graph = (spare g • b.g • value _ x.1).graph
      simp only [Op.graph_smul]
      rw [← has_value (int x), ← has_value (int y), e, Op.graph_smul, D.box_perm b.toBandWithDisjointSites (h := b.g⁻¹ * spare g * b.g) (fun s => b.g.injective (by simp [b.even]))
        (fun s m => let ⟨t, e⟩ := b.odd ⟨s, m, rfl⟩; b.g.injective (by simp [← e]))]
      simp [perm_mul]
    const {x} h := by
      obtain ⟨S, c, o⟩ := exists_on x.1.graph
      obtain ⟨g, e⟩ := exists_perm_on b.j c
      rw [QuaternionForms.move_eq (g := b.g * g) _ (Op.lies_iff.2 o) fun s m => by simp [e s m, b.even], mul_smul]
      exact congrArg (b.g • ·) (Has.value_eq (((b.extends_val D).fast (SubField.sup_left (le h))).trans ((TestsBoundedBy.move_eq o e).trans (Op.graph_smul ..).symm)))
    norm_le x := by
      have := rk_mono ((b.val D).map_le x.1.graph .snd)
      rw [Spec.rk_eq, has_value (int x)] at this; exact (rank_smul ..).trans_le this
    K t := perm b.g (D.leg false (b.ideal (level b t)))
    anti s t l := (perm _).mono (b.ideal_anti D (level_spec b s).1 (level_spec b t).1 (smul_le_smul_of_nonneg_right (Set.monotone_projIcc _ (by gcongr)) b.profile.1))
    lies _ := On.mono (on_image_perm.2 ((D.leg false).on (b.on_ideal _))) b.odd
    rk_K {t} l := by
      have := b.rk_ideal D (level_spec b t).1 (level_spec b t).2
      rw [level_eq b l.1 l.2] at this ⊢; rw [mass_smul, b.mass_eq] at this
      rw [(perm _).rk_eq]; exact mul_left_cancel₀ b.pos.ne' (by linarith)
    keeps x t := (b.keeps D (D.integral le b x) (level_spec b t).1 (level_spec b t).2).smul _
    layer x _ _ p l h := (D.layer le b x p l h).trans_eq (((perm b.g).excess_hom_eq ..).symm.trans (congrArg (exc · _) (img_smul b.g).symm)) }

@[simp] theorem box_apply (x) : (D.box le b).ρ x = b.g • value (b.val D) x.1 := rfl

theorem IsEqn.generates {x : (D.residues z le).ring} {n M ε} (h : D.IsEqn (t • z.ψ) M n x) (p : 0 ≤ t) (e : 0 ≤ ε) (l : M ≤ t + ε) : (D.box le b).Generates t ε n x where
  into {s} _ := by
    have mono := Set.monotone_projIcc (zero_le_one' ℝ) (show s / (m + 1) ≤ (s + t) / (m + 1) by gcongr; linarith)
    rwa [excess_eq_zero₂.2, mul_zero]
    refine (img_smul _).trans_le ((perm _).mono (h.into b.toBandWithDisjointSites (level_spec b _).1 (level_spec b _).1 (smul_le_smul_of_nonneg_right mono b.profile.1) (level_spec b _).2 ?_))
    rw [level, level, ← sub_smul, b.eq, smul_smul]
    refine smul_le_smul_of_nonneg_right ?_ z.profile.1
    grw [le_abs_self (_ - _), Set.abs_projIcc_sub_projIcc, ← sub_div, add_sub_cancel_left, abs_of_nonneg (by positivity), div_mul_cancel₀ _ (by positivity)]
  onto := by
    rw [box_apply, rank_smul]
    grw [← h.onto, l, b.width, add_div, div_le_self e (by simp)]; simp [sub_sub]

variable (z) in
def banded [IsTopologicalGroup G] (ρ : Action G Ω) (fix : ∀ g, D.k ≤ .equalizer (ρ g) (.id Ω))
    (leg : ∀ g ⦃ι : Type⦄ [Finite ι] b (Y : (funs c).lin.Sub ι), ρ g (D.leg b Y) = D.leg b (translate c (z.π b g) Y)) : Banded D.k z.Space G :=
  have le := le_refl D.k
  have leg (g) ⦃ι : Type⦄ [Finite ι] (b) (Y : (funs c).lin.Sub ι) := map_inv (z.π b) g ▸ leg g⁻¹ b Y
  have has (g : G) (σ : z.Space) (x : (D.residues z le).ring) : Has (D.val (g • σ).1) (OpHom.ofFEmb (ρ g⁻¹) x) (OpHom.ofFEmb (ρ g⁻¹) (value (D.val σ.1) x)) := by
    rw [Has, graph_ofFEmb, graph_ofFEmb, ← has_value (mem_ring.1 x.2 _ σ.2), ← D.val_move (fix g⁻¹) (leg g), inv_inv]; rfl
  have eqn (g) {θ} (p : IsProfile θ) (k : Continuous θ) {C} (x : IsClosed C) (d) {ε} (e : 0 < ε) :=
    D.eventually_eqn p k x d e (by simp [GaussianFoundations.Flow.exp, z.flat]) (ρ g⁻¹) (fix g⁻¹) (leg g)
  { toResidues := D.residues z le
    box _ := D.box le Classical.ofNonempty
    act g := .ofFEmb (ρ g⁻¹)
    act_one _ := Op.graph_inj.1 (by simp)
    act_mul _ _ _ := Op.graph_inj.1 (by simp [ρ.mul_apply])
    continuous_act x := Metric.continuous_iff'.2 fun g ε pos => (Metric.continuous_iff'.1 ((ρ.continuous x.graph).comp' continuous_inv) g ε pos).mono fun u h => by
      rw [← graph_ofFEmb, ← graph_ofFEmb, Op.dist_graph] at h; rw [dist_eq_norm]; linarith
    act_const g _ h := Op.graph_inj.1 ((graph_ofFEmb ..).trans (fix g⁻¹ (le h)))
    act_mem g x := mem_ring.2 fun σ m => ⟨_, by have := has g (g⁻¹ • show z.Space from ⟨σ, m⟩) x; rwa [smul_inv_smul] at this⟩
    res_act g σ x := (congrArg norm (has g σ x).value_eq).trans (OpHom.rank_map ..)
    invariant := z.preserving
    equation g _ t ε p e := by
      obtain ⟨F, wide, -⟩ := c.square.exists_factor Set.countable_empty (mass (t • z.ψ) + 2 * (ε / 2))
      obtain ⟨β, ⟨n, unit⟩, h⟩ := ((c.square.frequently_thin F.width_pos).and_eventually
        (eqn g (z.profile.smul p.le) (z.continuous.const_smul t) isClosed_empty (Set.disjoint_empty _) (half_pos e))).exists
      obtain ⟨x, row, -, M, l, a, b⟩ := h F n wide unit
      replace l : M ≤ t + ε := by rw [mass_smul, z.mass_eq] at l; linarith
      refine ⟨n, ⟨x, mem_ring.2 fun σ _ => a.mem σ⟩, row, fun _ _ => ⟨a.generates D le _ p.le e.le l, IsEqn.generates D le _ ?_ p.le e.le l⟩⟩
      convert b using 1 <;> [skip; rfl]
      ext σ; simpa [GaussianFoundations.Flow.pullback, GaussianFoundations.Flow.shift, GaussianFoundations.Flow.exp, z.flat, p.ne'] using (z.invariant g⁻¹ σ).symm
    apart m C C' ε x y d e := by
      generalize (Classical.ofNonempty : z.OddSiteBox c m) = b
      have closed {C : Set z.Space} (x : IsClosed C) := x.isCompact.image (f := fun σ : z.Space => σ.1) continuous_subtype_val
      obtain ⟨δ, pos, far⟩ := ((Set.disjoint_image_iff z.embedding.injective).2 d).exists_cthickenings (closed x) (closed y).isClosed
      obtain ⟨f, zero, one, l⟩ := exists_continuous_zero_one_of_isClosed Metric.isClosed_cthickening Metric.isClosed_cthickening far
      have co := b.continuous.mul f.continuous
      have p : IsProfile (b.ψ * ⇑f) := ⟨fun σ => mul_nonneg (b.profile.1 σ) (l σ).1, co.integrable_of_hasCompactSupport b.profile.3.mul_right, b.profile.3.mul_right⟩
      have sub : b.ψ * ⇑f ≤ b.ψ := fun σ => mul_le_of_le_one_right (b.profile.1 σ) (l σ).2
      have off {θ : Z → ℝ} {C} (h : ∀ σ ∈ Metric.cthickening δ C, θ σ = 0) : Disjoint (tsupport θ) C :=
        Set.disjoint_right.2 fun σ m => notMem_tsupport_iff_eventuallyEq.2 (mem_of_superset (Metric.closedBall_mem_nhds σ pos) fun u k => h u (Metric.closedBall_subset_cthickening m _ k))
      obtain ⟨F, wide, -⟩ := c.square.exists_factor Set.countable_empty ((mass (b.ψ * ⇑f) + 2 * ε) ⊔ (mass (b.ψ - b.ψ * ⇑f) + 2 * ε))
      obtain ⟨β, ⟨n, unit⟩, h, h'⟩ := ((c.square.frequently_thin F.width_pos).and_eventually ((eqn 1 p co (closed x).isClosed (off fun σ m => by simp [zero m]) e).and
        (eqn 1 (b.profile.sub p sub) (b.continuous.sub co) (closed y).isClosed (off fun σ m => by simp [one m]) e))).exists
      obtain ⟨⟨u, row, big, _, -, a, -⟩, v, row', big', _, -, a', -⟩ := And.intro (h F n (le_sup_left.trans wide) unit) (h' F n (le_sup_right.trans wide) unit)
      refine ⟨n, ⟨u, mem_ring.2 fun σ _ => a.mem σ⟩, ⟨v, mem_ring.2 fun σ _ => a'.mem σ⟩, perm b.g (D.leg false (b.ideal (b.ψ * ⇑f))), row, row', (big _ ⟨·, ·, rfl⟩),
        (big' _ ⟨·, ·, rfl⟩), fun w => (b.keeps D (D.integral le b w) p sub).smul _, ?_, ?_⟩
      · rw [box_apply, ← img_top, ← (perm b.g).map_top, img_smul, excess_eq_zero₂.2 ((perm _).mono (by
          simpa using a.into b.toBandWithDisjointSites IsOpenProfile.zero.profile p p.1 sub (by simp))), mul_zero]; exact e.le
      · rw [box_apply, img_smul, bot_unique (a := img ..) (by simpa using a'.into b.toBandWithDisjointSites p b.profile sub le_rfl le_rfl)]; simpa using e.le }

end Doubled
end FormsAsCovers.Summit.Prime

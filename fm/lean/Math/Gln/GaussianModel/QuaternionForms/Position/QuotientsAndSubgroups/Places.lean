import Gln.GaussianModel.QuaternionForms.Position.QuotientsAndSubgroups.Uniqueness
import Gln.GaussianModel.QuaternionForms.Disc.GreenMeasure.Theorems

noncomputable section
namespace QuaternionForms
open Set Function Filter Topology MeasureTheory Quaternion Supplement
open scoped ENNReal

variable {F F' E E' D D' R R' ι κ : Type} [VField F] [VComplete F] [VField F'] [VComplete F'] [VField E] [VField E'] [NRing R] [NRing R']
  [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D']
  {S : Scaling F D} {S' : Scaling F' D'} {c : Const F →ᵣ 𝒪 E} {σ τ : D}

namespace PreDisc.Places
variable {Δ : PreDisc S} {Δ' : PreDisc S'} {Z Z' : Shape D} {x : ι → Point c} {a b : ι → ℍ} {P : Profile D} {i j : ι}

theorem comp (h : Δ.Places Z x a) (f : κ → ι) : Δ.Places Z (x ∘ f) (a ∘ f) := ⟨fun _ => h.ne_zero _, fun _ => h.depth _, fun _ _ => h.green ..⟩

theorem of_density (h : Δ.Places Z x a) (n : ∀ i, ‖b i‖ = ‖a i‖) (d : ∀ i j, Z'.density (b i) (b j) = Z.density (a i) (a j)) : Δ.Places Z' x b :=
  ⟨fun i => norm_ne_zero_iff.1 (by simp [n, h.ne_zero]), fun i => by rw [n, h.depth],
    fun i j => by rw [unequal_congr (n i) (n j), h.green, Shape.measure, Shape.measure, d]⟩

theorem of_green (h : Δ.Places Z x a) {c' : Const F →ᵣ 𝒪 E'} {y : ι → Point c'} (d : ∀ i, (y i).depth = (x i).depth)
    (g : ∀ i j, Δ.green (y i) (y j) = Δ.green (x i) (x j)) : Δ.Places Z y a := ⟨h.ne_zero, fun i => d i ▸ h.depth i, fun i j => g i j ▸ h.green i j⟩

theorem rotate (h : Δ.Places Z x a) (g : S3) : Δ.Places Z x fun i => g.1 * a i :=
  h.of_density (by simp) fun _ _ => funext fun _ => by simp [Shape.density, mul_assoc]

theorem mul_mem (h : Δ.Places Z x a) {g : ι → S3} (m : ∀ i, g i ∈ Z.H) : Δ.Places Z x fun i => a i * (g i).1 :=
  h.of_density (by simp) fun i j => funext fun σ => by
    have r : Rep Z σ (Z.u σ * (g j).1) := by simpa using (rep_u Z σ).mul (rep_one_iff.2 ⟨_, m j, rfl⟩)
    rw [r.density, newton_mul_mem_left (m i)]
    simp [Shape.density, mul_assoc, ne_zero_of_mem_unit_sphere]

theorem conj (h : Δ.Places Z x a) (g : S3) : Δ.Places (Z.conj g) x fun i => a i * g.1⁻¹ := h.of_density (by simp) fun _ _ => Z.density_conj ..

theorem depth_eq (h : Δ.Places Z x a) (i) : (x i).depth = (‖a i‖ₑ ^ 2)⁻¹ := (h.depth i).trans (ofReal_inv_sq (h.ne_zero i))
theorem depth_ne_zero (h : Δ.Places Z x a) (i) : (x i).depth ≠ 0 := by simp [h.depth_eq]
theorem depth_ne_top (h : Δ.Places Z x a) (i) : (x i).depth ≠ ⊤ := h.depth i ▸ ENNReal.ofReal_ne_top

theorem norm_eq (h : Δ.Places Z x a) (i) : ‖a i‖ = √(x i).depth.toReal⁻¹ := by
  rw [h.depth, ENNReal.toReal_ofReal (by positivity), inv_inv, Real.sqrt_sq (norm_nonneg _)]

theorem mem_unequal (h : Δ.Places Z x a) : σ ∈ unequal D (a i) (a j) ↔ (S.move σ (x j)).depth ≠ (x i).depth := by
  rw [S.depth_move, h.depth, h.depth, ← ENNReal.ofReal_mul (by simp), Ne, ENNReal.ofReal_eq_ofReal_iff (by simp) (by simp), ← div_eq_mul_inv, ← one_div,
    div_eq_div_iff (by simp [h.ne_zero]) (by simp [h.ne_zero]), one_mul]
  rfl

theorem green_apply (h : Δ.Places Z x a) {V : Set D} (m : MeasurableSet V) (s : V ⊆ unequal D (a i) (a j)) :
    Δ.green (x i) (x j) V = ∫⁻ σ in V, Z.density (a i) (a j) σ ∂haar D := by
  rw [← Measure.restrict_eq_self _ s, h.green, Measure.restrict_eq_self _ s, Shape.measure, withDensity_apply _ m]

theorem G_eq (h : Δ.Places Z x a) (s : support P ⊆ unequal D (a i) (a j)) : Δ.G P (x i) (x j) = ∫⁻ σ, Z.density (a i) (a j) σ ∂P.measure := by
  have t : (support fun σ => ENNReal.ofReal (P σ)) ⊆ _ := (support_comp_subset ENNReal.ofReal_zero P).trans s
  rw [G, ← setLIntegral_eq_of_support_subset t, h.green, setLIntegral_eq_of_support_subset t, Z.lintegral_measure]

theorem of_pt (h : Δ.Places Z x a) {c' : Const F →ᵣ 𝒪 E'} {y : ι → Point c'} (e : (ConfigurationRing.lift y).pt = (ConfigurationRing.lift x).pt) : Δ.Places Z y a := by
  refine h.of_green (fun i => (NHom.pt_eq_iff_depth _ _).1 ?_) fun i j => congrArg Δ.greenPt ?_
  · convert congrArg (Pt.comap (ConfigurationRing.var F i).hom) e <;> rw [Pt.comap_pt] <;> congr 1 <;> ext1 <;> simp
  · convert congrArg (Pt.comap ((ConfigurationRing.var F i).pair (ConfigurationRing.var F j))) e <;> rw [Pt.comap_pt] <;> congr 1 <;>
      exact ConfigurationRing.hom_ext (by simp) (by simp)

theorem push (h : Δ.Places Z x a) (π : ScaledHom D D') (s : Surjective π) {c' : Const F' →ᵣ 𝒪 E'} {y : ι → Point c'}
    (d : ∀ i, (y i).depth = (x i).depth) (g : ∀ i j, Δ'.green (y i) (y j) = (Δ.green (x i) (x j)).map π) : Δ'.Places (Z.push π s) y a :=
  ⟨h.ne_zero, fun i => d i ▸ h.depth i, fun i j => by
    simp only [g, Z.measure_push, Measure.restrict_map π.continuous.measurable (isOpen_unequal _ _).measurableSet, preimage_unequal, h.green]⟩

theorem density_eq (h : Δ.Places Z x a) (k : Δ.Places Z' x b) (i j) : Z.density (a i) (a j) = Z'.density (b i) (b j) :=
  have n i : ‖a i‖ = ‖b i‖ := by rw [h.norm_eq, k.norm_eq]
  Supplement.density_eq (h.ne_zero i) (n i) (n j) (by rw [← h.green, unequal_congr (n i) (n j), k.green])

theorem eq_mul (h : Δ.Places Z x a) (k : Δ.Places Z x b) (r : Z.Rigid) (i j) : b j = b i * (a i)⁻¹ * a j :=
  have n i : ‖a i‖ = ‖b i‖ := by rw [h.norm_eq, k.norm_eq]
  ratio_eq r (h.ne_zero i) (n i) (n j) (h.density_eq k i j)

theorem unique (h : Δ.Places Z x a) (k : Δ.Places Z x b) (r : Z.Rigid) : ∃ g : S3, ∀ i, b i = g.1 * a i := by
  obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
  · exact ⟨1, isEmptyElim⟩
  obtain ⟨g, e⟩ := exists_unit ((h.norm_eq i).trans (k.norm_eq i).symm)
  exact ⟨g, fun j => by rw [h.eq_mul k r i, e, mul_inv_cancel_right₀ (h.ne_zero i)]⟩

variable {Δ : Disc S}

theorem move (h : Δ.Places Z x a) (σ : ι → D) : Δ.Places Z (fun i => S.move (σ i) (x i)) fun i => a i * (Z.u (σ i))⁻¹ := by
  have n i : ‖a i * (Z.u (σ i))⁻¹‖ ^ 2 = ‖a i‖ ^ 2 / expo (σ i) := by rw [norm_mul, norm_inv, mul_pow, inv_pow, Z.norm_u_sq]; rfl
  refine ⟨by simp [h.ne_zero], fun i => by rw [S.depth_move, h.depth, ← ENNReal.ofReal_mul (by simp), n, inv_div]; rfl, fun i j => ?_⟩
  have m := (isOpen_unequal (D := D) (a i * (Z.u (σ i))⁻¹) (a j * (Z.u (σ j))⁻¹)).measurableSet
  have e : (· * (σ j)⁻¹) ⁻¹' ((σ i * ·) ⁻¹' unequal D (a i * (Z.u (σ i))⁻¹) (a j * (Z.u (σ j))⁻¹)) = unequal D (a i) (a j) := by
    ext τ
    simp only [unequal, n, mem_preimage, mem_ofPred_eq, exponent_mul₂, discExp_inv, Ne]
    have := discExp_ne_zero (σ i)
    have := discExp_ne_zero (σ j)
    field_simp
  rw [Δ.green_move_left (.inl (h.depth_ne_top i)), Δ.green_move_right (.inl (h.depth_ne_top i)), Z.measure_move_left, Z.measure_move_right]
  simp only [Measure.restrict_smul, Measure.restrict_map (measurable_const_mul _) m,
    Measure.restrict_map (measurable_mul_const _) (measurable_const_mul _ m), e, h.green]

theorem map (h : Δ.Places Z x a) (φ : 𝒪 E →ᵣ 𝒪 E') {t : ℝ} (p : 0 < t) (d : φ.depth = .ofReal t) :
    Δ.Places Z (fun i => (x i).map φ) fun i => (√t)⁻¹ • a i := by
  have n (q : ℍ) : ‖(√t)⁻¹ • q‖ ^ 2 = t⁻¹ * ‖q‖ ^ 2 := by simp [norm_smul, mul_pow, p.le]
  have z : (√t)⁻¹ ≠ 0 := by positivity
  refine ⟨fun i => smul_ne_zero z (h.ne_zero i), fun i => ((x i).hom.depth_comp φ (.inl (h.depth_ne_top i))).trans ?_, fun i j => ?_⟩
  · rw [n, mul_inv, inv_inv, ENNReal.ofReal_mul p.le, ← h.depth, d]
  have e : unequal D ((√t)⁻¹ • a i) ((√t)⁻¹ • a j) = unequal D (a i) (a j) := by simp [unequal, n, mul_left_comm _ t⁻¹, p.ne']
  have z' : (√t)⁻¹ • (1 : ℍ) ≠ 0 := smul_ne_zero z one_ne_zero
  rw [e, Δ.green_map φ (by simp [d, p]) (by simp [d]), ← smul_one_mul _ (a i), ← smul_one_mul _ (a j), Z.measure_mul_left _ _ z', ← ofReal_inv_sq z', n]
  simp [h.green, d]

end PreDisc.Places

abbrev PreDisc.PlacesAt (Δ : PreDisc S) (Z : Shape D) {c : Const F →ᵣ R} (x : ι → Point c) (p : Pt R) (a : ι → ℍ) : Prop :=
  Δ.Places Z (fun i => (x i).map p.hom) a

theorem Shape.continuousAt_lintegral (Z : Shape D) {P : Profile D} {z : ℍ × ℍ} (s : ∀ σ ∈ tsupport P, Z.density z.1 z.2 σ ≠ ⊤) :
    ContinuousAt (fun z : ℍ × ℍ => ∫⁻ σ, Z.density z.1 z.2 σ ∂P.measure) z := by
  obtain ⟨C, h⟩ := IsCompact.elim_directed_cover P.compact (fun n : ℕ => {σ | Z.density z.1 z.2 σ < n}) (fun _ => isOpen_lt (by fun_prop) continuous_const)
    (fun σ m => mem_iUnion.2 (ENNReal.exists_nat_gt (s σ m)))
    (Monotone.directed_le fun _ _ l _ k => lt_of_lt_of_le (α := ℝ≥0∞) k (Nat.cast_le.2 l))
  have o : IsOpen {w : (ℍ × ℍ) × D | Z.density w.1.1 w.1.2 w.2 < C} := isOpen_lt (by fun_prop) continuous_const
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => C) (.of_forall fun _ => by fun_prop) ?_ (by simp [ENNReal.mul_eq_top])
    (.of_forall fun σ => Continuous.tendsto (by fun_prop) z)
  filter_upwards [IsCompact.eventually_forall_of_forall_eventually P.compact (x₀ := z) (P := fun z σ => Z.density z.1 z.2 σ < C)
    fun σ m => o.mem_nhds (h m)] with w k
  exact P.ae_pos.mono fun σ p => (k σ (subset_tsupport _ p.ne')).le

namespace Disc
variable {Δ : Disc S} {Z : Shape D} {c : Const F →ᵣ R} {x : ι → Point c} {a : ι → ℍ} {α : Type*} {f : α → Pt R} {b : α → ι → ℍ} {p : Pt R}

theorem placesAt_pt {φ : R →ᵣ 𝒪 E} : Δ.PlacesAt Z x φ.pt a ↔ Δ.Places Z (fun i => (x i).map φ) a :=
  have g i j := (Δ.greenAt_eq (x i) (x j)).symm.trans (Δ.greenAt_pt _ _ φ)
  ⟨fun h => h.of_green (fun i => ((x i).depthAt_pt φ).symm) fun i j => (g i j).symm, fun h => h.of_green (fun i => (x i).depthAt_pt φ) g⟩

theorem placesAt_comap {φ : R →ᵣ R'} {p : Pt R'} : Δ.PlacesAt Z x (p.comap φ) a ↔ Δ.PlacesAt Z (fun i => (x i).map φ) p a := by
  rw [Pt.comap_eq, placesAt_pt]; rfl

theorem placesAt_lift {c : Const F →ᵣ 𝒪 E} {x : ι → Point c} : Δ.PlacesAt Z (ConfigurationRing.var F) (ConfigurationRing.lift x).pt a ↔ Δ.Places Z x a :=
  have e : (ConfigurationRing.lift fun i => (ConfigurationRing.var F i).map (ConfigurationRing.lift x)).pt = (ConfigurationRing.lift x).pt := by simp [← ConfigurationRing.comp_lift]
  placesAt_pt.trans ⟨(·.of_pt e.symm), (·.of_pt e)⟩

theorem placesAt_comap_lift : Δ.PlacesAt Z (ConfigurationRing.var F) (p.comap (ConfigurationRing.lift x)) a ↔ Δ.PlacesAt Z x p a := by
  rw [Pt.comap_eq, ConfigurationRing.comp_lift, placesAt_lift]

theorem placesAt_of_tendsto {l : Filter α} [l.NeBot] (tf : Tendsto f l (𝓝 p)) (tb : ∀ i, Tendsto (b · i) l (𝓝 (a i))) (n : ∀ i, a i ≠ 0)
    (h : ∀ᶠ k in l, Δ.PlacesAt Z x (f k) (b k)) : Δ.PlacesAt Z x p a := by
  have d i : (x i).depthAt p = .ofReal (‖a i‖ ^ 2)⁻¹ := tendsto_nhds_unique_of_eventuallyEq (((x i).continuous_depthAt.tendsto p).comp tf)
    (ENNReal.tendsto_ofReal (((tb i).norm.pow 2).inv₀ (by simp [n]))) (h.mono fun _ k => k.depth i)
  refine ⟨n, d, fun i j => Profile.restrict_eq_restrict (isOpen_unequal _ _) Z.measure_lt_top fun P s => ?_⟩
  have t := (tb i).prodMk_nhds (tb j)
  have g : ContinuousAt (Δ.GAt P (x i) (x j)) p := Δ.continuousAt_greenAt _ _ (by simp [d, n]) (by simp [d, n]) fun σ m e => by
    have k : (x i).depthAt p = (S.move σ (x j)).depthAt p := congrArg Point.depth e
    rw [S.depthAt_move, d, d, ← ENNReal.ofReal_mul (by simp), ENNReal.ofReal_eq_ofReal_iff (by simp) (by simp), ← div_eq_mul_inv, ← one_div,
      div_eq_div_iff (by simp [n]) (by simp [n]), one_mul] at k
    exact s (closure_mono (fun _ k => ne_of_gt k) m.1) k.symm
  have o : IsOpen {w : (ℍ × ℍ) × D | w.2 ∈ unequal D w.1.1 w.1.2} := isOpen_ne_fun (by fun_prop) (by fun_prop)
  rw [Z.lintegral_measure]
  refine (Δ.greenAt_eq_green_map _ _).symm.trans (tendsto_nhds_unique_of_eventuallyEq (g.tendsto.comp tf)
    ((Z.continuousAt_lintegral (z := (_, _)) fun _ m => Z.density_ne_top (s m)).tendsto.comp t) ?_)
  filter_upwards [h, t.eventually (IsCompact.eventually_forall_of_forall_eventually P.compact (P := fun (z : ℍ × ℍ) σ => σ ∈ unequal D z.1 z.2)
    fun σ m => o.mem_nhds (s m))] with k h m
  exact (Δ.greenAt_eq_green_map _ _).trans (h.G_eq ((subset_tsupport _).trans m))

theorem exists_tendsto_places {l : Ultrafilter α} (tf : Tendsto f l (𝓝 p)) (z : ∀ i, (x i).depthAt p ≠ 0) (t : ∀ i, (x i).depthAt p ≠ ⊤)
    (h : ∀ᶠ k in l, Δ.PlacesAt Z x (f k) (b k)) : ∃ a, Δ.PlacesAt Z x p a ∧ ∀ i, Tendsto (b · i) l (𝓝 (a i)) := by
  have (i : ι) : ∃ a ≠ 0, Tendsto (b · i) l (𝓝 a) := by
    choose g e using fun k => Spin.exists_polar (b k i)
    have d := ENNReal.toReal_pos (z i) (t i)
    refine ⟨_, smul_ne_zero (by positivity) (ne_zero_of_mem_unit_sphere _),
      ((((ENNReal.tendsto_toReal (t i)).comp (((x i).continuous_depthAt.tendsto p).comp tf)).inv₀ d.ne').sqrt.smul
        ((continuous_subtype_val.tendsto _).comp (show Tendsto g l _ from (l.map g).le_nhds_lim))).congr' (h.mono fun k h => ?_)⟩
    exact ((e k).trans (by rw [h.norm_eq]; rfl)).symm
  choose a n tb using this
  exact ⟨a, placesAt_of_tendsto tf tb n h, tb⟩

theorem isClosed_places (Δ : Disc S) (Z : Shape D) :
    IsClosed {z : Pt (ConfigurationRing F ι) × (ι → ℍˣ) | Δ.Places Z (fun i => (ConfigurationRing.var F i).map z.1.hom) fun i => (z.2 i).1} :=
  isClosed_iff_ultrafilter.2 fun z _ l m => placesAt_of_tendsto ((continuous_fst.tendsto z).mono_left l)
    (fun i => (Continuous.tendsto (f := fun z : Pt (ConfigurationRing F ι) × (ι → ℍˣ) => (z.2 i).1) (by fun_prop) z).mono_left l) (by simp) m

end Disc

namespace PreDisc.Obeys
variable {Δ : Disc S} {Z Z' : Shape D} {x : ι → Point c} {a b : ι → ℍ} {i j : ι}

theorem conj (h : Δ.Obeys Z) (g : S3) : Δ.Obeys (Z.conj g) := fun _ _ _ _ x z t => let ⟨_, p⟩ := h x z t; ⟨_, p.conj g⟩

theorem exists_eq (h : Δ.Obeys Z) (x : ι → Point c) (z : ∀ i, (x i).depth ≠ 0) (t : ∀ i, (x i).depth ≠ ⊤) {q : ℍ}
    (d : (x j).depth = .ofReal (‖q‖ ^ 2)⁻¹) : ∃ a, Δ.Places Z x a ∧ a j = q := by
  obtain ⟨a, p⟩ := h x z t
  obtain ⟨g, e⟩ := exists_unit (a := a j) (b := q) (by rw [p.norm_eq, d]; simp)
  exact ⟨_, p.rotate g, e.symm⟩

theorem places_id (h : Δ.Obeys Z) : Δ.Places Z (fun _ : Unit => .id F) fun _ => 1 := by
  obtain ⟨a, p, e⟩ := h.exists_eq (fun _ : Unit => .id F) (j := ()) (q := 1) (by simp [Point.depth]) (by simp [Point.depth]) (by simp [Point.depth])
  rwa [← e]

theorem crossing (h : Δ.Obeys Z) : Δ.crossing.restrict {σ | pos σ ≠ 0} = (Z.measure 1 1).restrict {σ | pos σ ≠ 0} := by
  rw [PreDisc.crossing, Measure.restrict_restrict_of_subset (by simp), ← unequal_self one_ne_zero]
  exact h.places_id.green () ()

theorem top (h : Δ.Obeys Z) (k : Δ.Obeys Z') (e : Z.H = ⊤) : Z'.H = ⊤ := by
  contrapose! e
  rwa [← density_self_eq_top one_ne_zero, h.places_id.density_eq k.places_id () (), density_self_eq_top one_ne_zero]

theorem eq_conj (h : Δ.Obeys Z) (k : Δ.Obeys Z') (e : Z.H = ⊥) : ∃ g, Z' = Z.conj g := Supplement.eq_conj e (h.places_id.density_eq k.places_id () ())

theorem image_eq_top (h : Δ.Obeys Z) {ℓ : ℝ} (k : Scaled.Cyclic D ℓ) (e : ∀ σ : D, 0 < pos σ → Δ.crossing {τ | pos τ = pos σ} = 1) :
    Z.image (inertia D) = ⊤ := by
  obtain ⟨θ, t⟩ := Scaled.exists_pos (D := D)
  refine eq_top_of_newton_pow (q := (Z.rot θ)⁻¹) (Real.exp_pos (-pos θ / 2)) (Real.exp_lt_one_iff.2 (by linarith)) ?_
  filter_upwards [eventually_gt_atTop 0] with n z
  have p : 0 < pos (θ ^ n) := by rw [pos_pow]; positivity
  have s : {τ : D | pos τ = pos (θ ^ n)} ⊆ {σ | pos σ ≠ 0} := fun _ m => m.trans_ne p.ne'
  obtain ⟨g, m, f⟩ := rep_one_iff.1 (mul_inv_cancel (θ ^ n) ▸ ((rep_u Z θ).pow n).mul (rep_u Z (θ ^ n)).inv)
  rw [← e _ p, ← Measure.restrict_eq_self _ s, h.crossing, Measure.restrict_eq_self _ s, Z.measure_coset _ _ k, one_mul,
    (eq_inv_mul_iff_mul_eq₀ (by simp)).2 f, newton_mul_mem_right (Z.H_le_image _ m), ← inv_pow, Z.u_inv, smul_pow]
  rfl

end PreDisc.Obeys
end QuaternionForms

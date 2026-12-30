import Gln.GaussianModel.SteinbergForms.Definite.TestFunctions.TwistInvariantGauge
import Gln.GaussianModel.SteinbergForms.Definite.Defs
import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.BumpFunctions.Centre

noncomputable section
namespace SteinbergForms.Definite.Tests
open Set Function Filter Topology MeasureTheory Minors
open scoped BoundedContinuousFunction NNReal
variable [Datum] {f e : LeafGroup → ℝ} {L X : Type} [Group L] [Group X] [TopologicalSpace X]

theorem FiniteOn.conv_left {d : L →* LeafGroup} (h : FiniteOn d f) (a : Integrable e) (b : Integrable f) : FiniteOn d (conv e f) := by
  obtain ⟨V, _, mem⟩ := h
  have i (φ : LeafGroup →ᵇ ℝ) (x) := (Bounded.shift ⟨φ.continuous, _, φ.norm_coe_le_norm⟩ x).integrable_mul a
  exact ⟨(V.comap Height.values).map (⟨⟨fun φ => slide e φ, fun φ ψ => funext fun x => .trans (by simp [slide, mul_add]) (integral_add (i φ x) (i ψ x))⟩,
      fun c φ => funext fun x => by simp [slide, mul_left_comm _ c, integral_const_mul]⟩ : (LeafGroup →ᵇ ℝ) →ₗ[ℝ] LeafGroup → ℝ),
    Module.Finite.iff_fg.2 (.map _ (Submodule.fg_of_fg_map_injective Height.values DFunLike.coe_injective
      (Module.Finite.iff_fg.1 (Submodule.finiteDimensional_of_le (V.map_comap_le _))))),
    fun φ h p => ⟨.ofNormedAddCommGroup _ (h.slide b).1 _ (h.slide b).2.choose_spec, mem φ h p, (slide_conv a b h).symm⟩⟩

theorem exists_sequence [Countable L] (d : L →* X) [l : IsLattice d] (π : X →* LeafGroup) (proper : IsProperMap π) (onto : Surjective π) {w : Gauge LeafGroup} {S} (b : IsBump S w.bump) :
    ∃ s, Approaches s S ∧ ∀ i, support (s i) ⊆ support w.weight ∧ (∀ α, IsSymmetry w α → ∀ᵐ g, s i (α g) = s i g) ∧ FiniteOn (π.comp d) (s i) := by
  have : Countable (π.comp d).range := (countable_range _).to_subtype
  have : IsLattice (π.comp d).range.subtype := ⟨Subtype.val_injective,
    fun c => Finite.of_preimage (f := (π.comp d).rangeRestrict) (l.finite (proper.isCompact_preimage c)) (π.comp d).rangeRestrict_surjective,
    let ⟨C, c, move⟩ := l.cocompact; ⟨_, c.image proper.continuous, onto.forall.2 fun x => let ⟨γ, m⟩ := move x; ⟨⟨_, γ, rfl⟩, _, m, map_mul ..⟩⟩⟩
  choose s int within near symm fin using fun i : ℕ => exists_finiteOn w (π.comp d).range.subtype b.integrable (ε := 1 / (i + 1)) (by positivity)
  exact ⟨s, ⟨int, _, b, squeeze_zero (fun _ => by positivity) near tendsto_one_div_add_atTop_nhds_zero_nat⟩, fun i => ⟨within i, symm i,
    (fin i).imp fun _ => .imp_right fun m φ b p => m φ b (by rintro ⟨_, γ, rfl⟩; exact p γ)⟩⟩

theorem exists_preserving : ∃ c : ℝ≥0, c ≠ 0 ∧ MeasurePreserving Full.toGc volume (c • volume) :=
  have o := Full.isOpenQuotientMap_toGc
  have := Measure.isHaarMeasure_map volume Full.toGc o.continuous o.surjective (isProperMap_iff_tendsto_cocompact.1 Canonical.Share.isProperMap_toGc).2
  ⟨_, (Measure.haarScalarFactor_pos_of_isHaarMeasure (volume.map Full.toGc) volume).ne', o.continuous.measurable, Measure.isMulLeftInvariant_eq_smul ..⟩

theorem finite_image (i : Integrable e) (h : FiniteOn (NormOneGroup.of (B := D) FullAdeleRing) (e ∘ Full.toGc)) : FiniteDimensional ℂ (image e) := by
  obtain ⟨⟨V, _, mem⟩, _, -, p⟩ := And.intro h exists_preserving
  replace i := p.integrable_comp_of_integrable i.smul_measure_nnreal
  let W := V.map (Complex.ofRealCLM.toLinearMap.compLeft (NormOneGroup D FullAdeleRing))
  have : FiniteDimensional ℂ (Submodule.span ℂ (W : Set (NormOneGroup D FullAdeleRing → ℂ))) := Module.Finite.iff_fg.2 (Submodule.FG.span (Module.Finite.iff_fg.1 inferInstance))
  refine Submodule.finiteDimensional_of_le (S₂ := .span ℂ W) (Submodule.span_le.2 ?_)
  rintro _ ⟨φ, c, per, rfl⟩
  have b (l : ℂ →L[ℝ] ℝ) : Bounded (l ∘ φ) := .of_periodic (d := NormOneGroup.of (B := D) FullAdeleRing) (l.continuous.comp c) fun γ x => congrArg l (per γ x)
  have k (l : ℂ →L[ℝ] ℝ) : _ ∈ Submodule.span ℂ (W : Set (NormOneGroup D FullAdeleRing → ℂ)) := Submodule.subset_span ⟨_, mem _ (b l) fun γ x => congrArg l (per γ x), rfl⟩
  refine mem_of_eq_of_mem (funext fun x => ?_) (add_mem (k Complex.reCLM) (Submodule.smul_mem _ Complex.I (k Complex.imCLM)))
  rw [← integral_re_add_im (Integrable.re_im_iff.1 ⟨by simpa using ((b Complex.reCLM).shift x).integrable_mul i, by simpa using ((b Complex.imCLM).shift x).integrable_mul i⟩)]
  simp [slide, mul_comm Complex.I]

structure Cylinder.Carries (Λ : Cylinder) (e : LeafGroup → ℝ) : Prop extends IsTame e where
  isFinite : Minors.IsFinite e
  finite : FiniteDimensional ℂ (image e)
  symm (u) : e u⁻¹ = e u
  twist {α : realFactor.R ≃ₜ* realFactor.R} (u) : KeepsCosets realFactor.U α → e (realFactor.extend α u) = e u
  support : support e ⊆ Λ.toSubgroup
  level : ∀ k ∈ Λ.over {1}, ∀ u, e (k * u) = e u

theorem Cylinder.Carries.congr {Λ : Cylinder} (h : Λ.Carries e) {u v} (m : u ∈ Λ.toSubgroup ↔ v ∈ Λ.toSubgroup) (p : realFactor.proj u = realFactor.proj v) : e u = e v := by
  by_cases l : v ∈ Λ.toSubgroup
  · simpa using h.level (u / v) ⟨div_mem (m.2 l) l, by simp [p]⟩ v
  · rw [support_subset_iff'.1 h.support v l, support_subset_iff'.1 h.support u (mt m.1 l)]

theorem Cylinder.exists_carries (Λ : Cylinder) {V} (v : V ∈ 𝓝 1) : ∃ e, Approaches e (Λ.over V) ∧ ∀ i, Λ.Carries (e i) := by
  have step {V} (v : V ∈ 𝓝 1) : ∃ W ∈ 𝓝 1, ∀ {s t}, Approaches s (Λ.over W) → Approaches t (Λ.over W) → Approaches (fun i => slide (s i) (t i)) (Λ.over V) :=
    (exists_nhds_split_inv v).imp fun W => .imp_right fun l _ _ a b => a.slide b fun g a x b => ⟨(Λ.mul_mem_cancel_right a.1).1 b.1, by simpa using l _ b.2 _ a.2⟩
  have mono {s V W} (h : Approaches s (Λ.over V)) (l : V ⊆ W) : Approaches s (Λ.over W) :=
    h.imp_right (.imp fun _ => .imp_left fun b => { b with support := b.support.trans fun _ => .imp_right (l ·) })
  obtain ⟨A, a, third⟩ := step v
  obtain ⟨B, b, second⟩ := step a
  obtain ⟨C, c, first⟩ := step b
  obtain ⟨w, within, ψ, compact, level, keeps⟩ := Λ.exists_gauge (inter_mem b c)
  obtain ⟨s, ⟨p, S⟩⟩ := exists_sequence deepToG G.toGc G.isProperMap_toGc G.toGc_surjective ψ
  obtain ⟨t, ⟨q, T⟩⟩ := exists_sequence (NormOneGroup.of (B := D) FullAdeleRing) Full.toGc Canonical.Share.isProperMap_toGc Full.isOpenQuotientMap_toGc.surjective ψ
  have near := second (mono p inter_subset_left) (first (t := fun _ => w.bump) (mono q inter_subset_right) (mono ⟨fun _ => ψ.integrable, _, ψ, by simp⟩ inter_subset_right))
  refine ⟨_, third near near, fun i => ?_⟩
  have supp := support_slide ((S i).1.trans within) (support_slide ((T i).1.trans within) (ψ.support.trans fun _ => And.left))
  have twist {α} (k : IsSymmetry w α) := slide_twist k.1 ((S i).2.1 α k) (slide_twist k.1 ((T i).2.1 α k) k.bump)
  have int := near.1 i
  beta_reduce at int
  generalize e : slide (s i) (slide (t i) w.bump) = a at supp twist int
  have x : Integrable (conv a (s i)) := integrable_slide (p.1 i).comp_inv int
  have y : Integrable (conv (conv a (s i)) (t i)) := integrable_slide (q.1 i).comp_inv x
  have eq : slide (conv (conv a (s i)) (t i)) w.bump = slide a a := by rw [slide_conv x (q.1 i) ψ.1, slide_conv int (p.1 i) (ψ.1.slide (q.1 i)), e]
  refine ⟨eq ▸ ⟨(ψ.1.slide y).1, exists_majorant y ψ.1 compact⟩, ?_, finite_image (integrable_slide int int) ?_, slide_self_inv,
    fun u k => slide_twist (keeps _ k).1 (.of_forall (twist (keeps _ k))) (twist (keeps _ k)) u, support_slide supp supp,
    fun k m u => by rw [← eq]; simp only [slide, mul_assoc, level k m]⟩
  · obtain ⟨V, _, mem⟩ := ((S i).2.2.conv_left int (p.1 i)).cover (c := 1) G.isOpenQuotientMap_toGc (by simpa using G.measurePreserving_toGc) x (q.1 i)
    convert isFinite_smear ψ.continuous compact (G.measurePreserving_toGc.integrable_comp_of_integrable y) V fun φ c p => mem φ (.of_periodic c p) p using 1
    exact eq ▸ funext fun u => integral_map G.continuous_toGc.aemeasurable ((ψ.1.shift u).integrable_mul y).1
  · obtain ⟨_, -, m⟩ := exists_preserving
    convert ((T i).2.2.conv_left x (q.1 i)).cover Full.isOpenQuotientMap_toGc m y ψ.integrable.comp_inv using 2
    ext u
    rw [← slide_self_inv, ← eq]
    generalize conv (conv a (s i)) (t i) = b
    exact (integral_mul_left_eq_self _ u).symm.trans (by simp [conv, slide, mul_comm])

end SteinbergForms.Definite.Tests

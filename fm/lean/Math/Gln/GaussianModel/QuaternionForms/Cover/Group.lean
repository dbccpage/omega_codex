import Gln.GaussianModel.QuaternionForms.Cover.SymmetryLifts

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology Covering
open scoped BoundedContinuousFunction

variable {F L M D D' D'' G : Type} [VField F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D'] [Group D''] [TopologicalSpace D''] [MeasurableSpace D''] [Scaled D'']
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {S : Scaling F D}

theorem Covering.isProperMap_pos : IsProperMap (pos : D → ℝ) := isProperMap_iff_isCompact_preimage.2 ⟨continuous_pos, fun _ k =>
  (Scaled.isCompact_pos _ _).of_isClosed_subset (k.isClosed.preimage continuous_pos) (preimage_mono k.isBounded.subset_Icc_sInf_sSup)⟩

theorem Covering.scaling_ext (S : Scaling F D) {σ τ : D} (h : ∀ a, S σ a = S τ a) : σ = τ :=
  mul_inv_eq_one.1 (S.faithful _ (by simp [S.mul_apply, h]))

section
variable [OpField L] {ρ : OpAction G L} {φ : F →ₒ L}

theorem isCover_of_small [SecondCountableTopology G] (o : ρ.Over φ) (f : ρ.Faithful) (e : ∀ σ, ∃ τ : L →ₒ L, ∀ a, τ (φ a) = φ (S σ a))
    (s : ∀ V ∈ 𝓝 (1 : G), ∀ᶠ g in 𝓝 1, ∀ σ (τ : L →ₒ L) h, (∀ a, τ (φ a) = φ (S σ a)) → (∀ a, ρ g (τ a) = τ (ρ h a)) → h ∈ V) : IsCover S φ := by
  have := f.t2Space
  let _ := TopologicalSpace.metrizableSpaceMetric G
  let T := {τ : L →ₒ L // ∃ σ, ∀ a, τ (φ a) = φ (S σ a)}
  have ex (τ : T) g : ∃ h, ∀ a, ρ g (τ.1 a) = τ.1 (ρ h a) :=
    let ⟨_, k⟩ := τ.2; (o.conjugate τ.1 ((ρ g).comp τ.1) (by ext; simp [k, o.fixes])).imp fun _ => DFunLike.congr_fun
  choose c k using ex
  have u {τ : T} {g h} (q : ∀ a, ρ g (τ.1 a) = τ.1 (ρ h a)) : c τ g = h := f.eq fun a => τ.1.injective ((k ..).symm.trans (q a))
  let _ : TopologicalSpace T := ⊥
  have : DiscreteTopology T := ⟨rfl⟩
  let j g : T →ᵇ G := .mkOfDiscrete (c · g) _ fun _ _ => Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
  have cont : Continuous j := Metric.continuous_iff'.2 fun g ε p => by
    have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : G)) (P := fun h x : G => dist (h * x) x < ε / 2) fun x _ =>
      (show Continuous fun p : G × G => dist (p.1 * p.2) p.2 by fun_prop).continuousAt.eventually_lt_const (by simpa using p)
    filter_upwards [((continuous_mul_const g⁻¹).tendsto' g 1 (by simp)).eventually (s _ this)] with h q
    refine ((BoundedContinuousFunction.dist_le (half_pos p).le).2 fun τ => ?_).trans_lt (half_lt_self p)
    have w : c τ h = c τ (h * g⁻¹) * c τ g := u fun a => by rw [ρ.mul_apply, ← k, ← k]; simp
    exact (w ▸ q _ τ.1 _ τ.2.choose_spec (k τ _) _ trivial : dist (c τ h) (c τ g) < _).le
  have emb := cont.isClosedEmbedding fun g h q =>
    (u fun _ => rfl).symm.trans ((DFunLike.congr_fun q ⟨.id L, 1, by simp [S.one_apply]⟩).trans (u fun _ => rfl))
  have le (τ : T) g h : dist (j (c τ g)) (j (c τ h)) ≤ dist (j g) (j h) := (BoundedContinuousFunction.dist_le dist_nonneg).2 fun τ' => by
    obtain ⟨⟨σ, p⟩, σ', q⟩ := And.intro τ.2 τ'.2
    let t : T := ⟨τ.1.comp τ'.1, σ' * σ, by simp [p, q, S.mul_apply]⟩
    have w g : j g t = j (c τ g) τ' := u fun a => (k τ ..).trans (congrArg _ (k τ' ..))
    rw [← w, ← w]; exact BoundedContinuousFunction.dist_coe_le_dist _
  have eq (τ : T) g h : dist (j (c τ g)) (j (c τ h)) = dist (j g) (j h) := (le τ g h).antisymm <| by
    obtain ⟨σ, p⟩ := τ.2
    obtain ⟨τ', q⟩ := e σ⁻¹
    obtain ⟨t, a, -⟩ := τ.1.exists_inverse (o.surjective_of_extends (τ' := τ') (by simp [p, q]))
    replace a x : τ.1 (t x) = x := DFunLike.congr_fun a x
    let t' : T := ⟨t, σ⁻¹, fun x => τ.1.injective (by simp [a, p])⟩
    have w g : c t' (c τ g) = g := u fun x => τ.1.injective (by rw [← k, a, a])
    simpa only [w] using le t' (c τ g) (c τ h)
  refine ⟨G, _, emb.isEmbedding.comapMetricSpace j, ‹_›, ‹_›, ρ, o, f, e, fun σ τ p => ⟨c ⟨τ, σ, p⟩, ?_, k ⟨τ, σ, p⟩⟩⟩
  exact @Isometry.of_dist_eq _ _ (_) (_) _ (eq _)

theorem IsCover.exists_compositum {I : Type} [Countable I] {L : I → Type} [∀ i, OpField (L i)] {φ : ∀ i, F →ₒ L i} (h : ∀ i, IsCover S (φ i)) :
    ∃ (M : Type) (_ : OpField M) (ψ : F →ₒ M) (j : ∀ i, L i →ₒ M), IsCover S ψ ∧ (∀ i, (j i).comp (φ i) = ψ) ∧
      ∀ K : Set M, IsOpSubfield K → range ψ ⊆ K → (∀ i, range (j i) ⊆ K) → K = univ := by
  choose G _ _ _ _ ρ o f e m using h
  have A := AlgClosure.galois F
  choose σ p using fun i => (o i).isGalois.exists_lift (AlgClosure.emb F)
  replace p i x : σ i (φ i x) = _ := DFunLike.congr_fun (p i) x
  choose r w using fun i => (o i).exists_restriction (f i) (σ i) (AlgClosure.action F) (by simp [p, A.fixes])
  let R : AbsGal F →* ∀ i, G i := .mk' (fun d i => r i d) fun _ _ => by ext; simp
  let π : AbsGal F →ₜ* R.range := ⟨R.rangeRestrict, (continuous_pi fun i => (r i).continuous).subtype_mk _⟩
  have s : Surjective π := R.rangeRestrict_surjective
  have := s.compactSpace π.continuous
  have ker d : π d = 1 ↔ ∀ i, r i d = 1 := Subtype.ext_iff.trans funext_iff
  obtain ⟨M, _, ψ, n, α, a, o', b, c⟩ := A.exists_quotient π s
  replace a x : n (ψ x) = _ := DFunLike.congr_fun a x
  choose j q using fun i => (σ i).exists_comp_eq n fun x => (c _).2 fun d z => by simp [(ker d).1 z, w]
  replace q i x : n (j i x) = σ i x := DFunLike.congr_fun (q i) x
  have base i x : j i (φ i x) = ψ x := n.injective (by rw [q, p, a])
  have eq : ∀ g i x, α g (j i x) = j i (ρ i (g.1 i) x) := s.forall.2 fun d i x => n.injective (by rw [b, q, q]; exact w ..)
  have gen (K : Set (AlgClosure F)) (k : IsOpSubfield K) (l : ∀ x, AlgClosure.emb F x ∈ K) (m : ∀ i x, σ i x ∈ K) x : n x ∈ K :=
    A.mem_of_fixing k l fun d z => (c _).1 (mem_range_self x) d ((ker d).2 fun i => f i _ fun y => (σ i).injective ((w ..).symm.trans (z _ (m ..))))
  have res i {N : Type} [OpField N] (k t : L i →ₒ N) d (h : ∀ x, t (φ i x) = k (φ i (S d x))) : ∃ τ : L i →ₒ L i, ∀ x, t x = k (τ x) := by
    obtain ⟨τ, z⟩ := e i d
    obtain ⟨g, y⟩ := (o i).conjugate (k.comp τ) t (by ext; simp [h, z])
    exact ⟨τ.comp (ρ i g), DFunLike.congr_fun y⟩
  have : SecondCountableTopology R.range := inferInstanceAs (SecondCountableTopology (R.range : Set (∀ i, G i)))
  have one g (z : ∀ i x, α g (j i x) = j i x) : g = 1 := Subtype.ext (funext fun i => f i _ fun x => (j i).injective ((eq ..).symm.trans (z ..)))
  refine ⟨M, _, ψ, j, isCover_of_small o' (fun g z => one g fun _ _ => z _) (fun d => ?_) fun V v => ?_, fun i => OpHom.ext (base i),
    fun K k l m => eq_univ_of_forall fun x => o'.mem_of_fixing k (range_subset_iff.1 l) fun g z => by simp [one g fun i x => z _ (m i ⟨x, rfl⟩)]⟩
  · obtain ⟨t, z⟩ := A.isGalois.exists_lift ((AlgClosure.emb F).comp (S d))
    replace z x : t (AlgClosure.emb F x) = AlgClosure.emb F (S d x) := DFunLike.congr_fun z x
    obtain ⟨τ, y⟩ := (t.comp n).exists_comp_eq n <| gen _ ((IsOpSubfield.range n).preimage t) (fun x => ⟨ψ _, by rw [z, a]⟩) fun i x =>
      let ⟨τ, y⟩ := res i (σ i) (t.comp (σ i)) d (by simp [p, z]); ⟨j i (τ x), (q ..).trans (y x).symm⟩
    exact ⟨τ, fun x => n.injective ((DFunLike.congr_fun y _).trans (by simp [a, z]))⟩
  · let T := {t : R.range × R.range // ∃ (d : D) (τ : M →ₒ M), (∀ x, τ (ψ x) = ψ (S d x)) ∧ ∀ x, α t.1 (τ x) = τ (α t.2 x)}
    have iso (t : T) i : dist (t.1.1.1 i) 1 = dist (t.1.2.1 i) 1 := by
      obtain ⟨⟨g, h⟩, d, t, y, z⟩ := t
      obtain ⟨τ, k⟩ := res i (j i) (t.comp (j i)) d (by simp [base, y])
      simp only [OpHom.comp_apply] at k
      obtain ⟨c, l, u⟩ := m i d τ fun x => (j i).injective (by simp [← k, base, y])
      rw [← l.dist_eq, f i (c 1) fun x => τ.injective (by simp [← u]),
        (f i).eq (d := c (g.1 i)) (e := h.1 i) fun x => τ.injective ((j i).injective (by rw [← u, ← eq, ← k, z, eq, k]))]
    have : Tendsto (fun t : T => t.1.2) (comap (·.1.1) (𝓝 1)) (𝓝 1) := tendsto_subtype_rng.2 <| tendsto_pi_nhds.2 fun i =>
      tendsto_iff_dist_tendsto_zero.2 ((tendsto_iff_dist_tendsto_zero.1 (tendsto_pi_nhds.1 (tendsto_subtype_rng.1 tendsto_comap) i)).congr (iso · i))
    exact (eventually_comap.1 (this.eventually v)).mono fun g k d τ h y z => k ⟨(g, h), d, τ, y, z⟩ rfl

theorem isCover_of_line [VComplete F] [SecondCountableTopology G] (b : Bijective (pos : D → ℝ)) (o : ρ.Over φ) (f : ρ.Faithful) : IsCover S φ := by
  have A := AlgClosure.galois F
  have := f.t2Space
  let _ := A.vField
  have h : Extensible (AlgClosure.action F) A.vHom S :=
    ⟨A, fun σ => (A.isGalois.exists_lift ((AlgClosure.emb F).comp (S σ))).imp fun _ => DFunLike.congr_fun⟩
  obtain ⟨s, -, p, c⟩ := GaussianFoundations.Galois.exists_section ((posHom D).comp (Lift.proj h)) (Covering.isProperMap_pos.comp Lift.isProperMap_base)
    (b.2.comp Lift.surjective_base)
  obtain ⟨j, e⟩ := o.isGalois.exists_lift (AlgClosure.emb F)
  replace e x : j (φ x) = AlgClosure.emb F x := DFunLike.congr_fun e x
  have flow σ : ∃ τ : L →ₒ L, (∀ a, τ (φ a) = φ (S σ a)) ∧ ∀ g a, ρ g (τ a) = τ (ρ g a) := by
    let t := s (posHom D σ)
    have k d x : AlgClosure.action F d (t.hom x) = t.hom (AlgClosure.action F d x) := congrArg (·.hom x) (c (posHom D σ) (.ofGal h d) : _ = _)
    obtain ⟨H, -, -, o'⟩ := A.exists_subgroup j fun x => ⟨_, e x⟩
    obtain ⟨τ, q⟩ := (t.hom.comp j).exists_comp_eq j fun x => o'.mem_range.2 fun d => (k d _).trans (congrArg t.hom (o'.fixes d x))
    replace q x : j (τ x) = t.hom (j x) := DFunLike.congr_fun q x
    refine ⟨τ, fun a => j.injective ?_, fun g a => j.injective ?_⟩
    · rw [q, e, e, ← show t.base = σ from b.1 (p _)]; exact t.map a
    obtain ⟨r, w⟩ := o.exists_restriction f j (AlgClosure.action F) (by simp [e, A.fixes])
    obtain ⟨d, rfl⟩ : g ∈ r.toMonoidHom.range := o.mem_of_fixes f (isCompact_range r.continuous).isClosed fun x z => by
      obtain ⟨y, m⟩ := A.mem_range.2 fun d => (w d x).trans (congrArg j (z _ ⟨d, rfl⟩))
      rw [← j.injective ((e y).trans m), o.fixes]
    change j (ρ (r d) _) = j (τ (ρ (r d) a))
    rw [← w, q, q, ← w, k]
  refine isCover_of_small o f (fun σ => (flow σ).imp fun _ => And.left) fun V v => ?_
  filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : G)) (P := fun g x : G => x⁻¹ * g * x ∈ V) fun x _ =>
    (show Continuous fun p : G × G => p.2⁻¹ * p.1 * p.2 by fun_prop).continuousAt (by simpa using v)] with g m σ τ k y z
  obtain ⟨t, u, w⟩ := flow σ
  obtain ⟨d, rfl⟩ := o.conjugate t τ (by ext; simp [y, u])
  have : g * d = d * k := f.eq fun a => t.injective (by simpa [w] using z a)
  simpa [mul_assoc, this] using m d trivial

end

variable [VField L] [VField M] {φ : F →ᵥ L}

theorem IsCover.exists_covers [VComplete F] (h : IsCover S φ.toOpHom) (k : ∀ c, c ∈ consts L ↔ ∃ a ∈ consts F, φ a = c) :
    ∃ (D' : Type) (_ : Group D') (_ : TopologicalSpace D') (_ : MeasurableSpace D') (_ : Scaled D') (S' : Scaling L D') (π : ScaledHom D' D), S'.Covers S φ π := by
  obtain ⟨G, _, _, _, _, ρ, o, f, e, m⟩ := h
  have h : Extensible ρ φ S := ⟨o, e⟩
  have := Lift.secondCountable (h := h) f
  borelize (Lift h)
  let _ : Scaled (Lift h) := {
    pos σ := pos σ.base
    pos_mul _ _ := pos_mul ..
    continuous_pos := continuous_pos.comp Lift.continuous_base
    isCompact_pos a b := Lift.isProperMap_base.isCompact_preimage (Scaled.isCompact_pos a b)
    exists_pos := Lift.surjective_base.exists.1 Scaled.exists_pos }
  let π : ScaledHom (Lift h) D := ⟨⟨Lift.proj h, Lift.continuous_base⟩, fun _ => rfl⟩
  let j : G ≃ₜ π.gal := Continuous.homeoOfEquivCompactToT2 (f := .ofBijective (fun g => ⟨.ofGal h g, rfl⟩)
    ⟨fun _ _ q => f.eq fun a => congrArg (·.1.hom a) q, fun σ => (σ.1.exists_ofGal σ.2).imp fun _ => Subtype.ext⟩) (Lift.continuous_ofGal.subtype_mk _)
  refine ⟨Lift h, _, _, _, _, ⟨Lift.hom, fun _ => rfl, Lift.mul_hom, fun σ c q => ?_, fun σ => σ.scales.v_map, fun a _ => (Lift.tendsto_iff.1 tendsto_id).2 a,
    fun σ q => Lift.ext (S.faithful _ fun a => φ.toOpHom.injective ((σ.map a).symm.trans (q _))) (OpHom.ext q)⟩, π, Lift.map, Lift.surjective_base, k _,
    fun a => j.comp_continuous_iff'.1 (ρ.continuous a), fun q => o.mem_range.2 fun g => q (.ofGal h g) rfl, fun {V} v => ?_⟩
  · obtain ⟨c, n, rfl⟩ := (k c).1 q
    rw [σ.map, S.const _ n]
  have one : j 1 = 1 := Subtype.ext (Lift.ext rfl ρ.one_eq)
  obtain ⟨ε, p, b⟩ := Metric.mem_nhds_iff.1 ((Lift.continuous_ofGal (h := h)).tendsto' 1 1 (congrArg Subtype.val one) v)
  rw [← one, ← j.map_nhds_eq, eventually_map]
  refine mem_of_superset (Metric.ball_mem_nhds 1 p) fun g n σ => ?_
  obtain ⟨c, i, w⟩ := m _ σ.hom σ.map
  have : Lift.ofGal h (c g) * σ = σ * j g := Lift.ext ((one_mul _).trans (mul_one _).symm) (OpHom.ext fun a => (w g a).symm)
  rw [← this, mul_inv_cancel_right]
  exact b (show dist (c g) 1 < ε by rwa [← f (c 1) fun a => σ.hom.injective (by simp [← w]), i.dist_eq])

namespace Scaling.Covers
variable {S' : Scaling L D'} {S'' : Scaling M D''} {π : ScaledHom D' D} (c : S'.Covers S φ π)

protected theorem refl (S : Scaling F D) : S.Covers S (.id F) (.id D) :=
  have e (g : (ScaledHom.id D).gal) : (g : D) = 1 := g.2
  ⟨fun _ _ => rfl, surjective_id, by simp, fun _ => by simp [e, continuous_const], fun _ => ⟨_, rfl⟩, fun v => by simp [e, mem_of_mem_nhds v]⟩

include c

theorem exists_comp {E : Type} [OpField E] {x y : L →ₒ E} {σ : D} (h : ∀ a, x (φ a) = y (φ (S σ a))) : ∃ τ, π τ = σ ∧ ∀ a, x a = y (S' τ a) := by
  obtain ⟨σ, rfl⟩ := c.surjective σ
  obtain ⟨g, e⟩ := c.galois.conjugate (y.comp (S' σ)) x (by ext; simp [h, c.apply_map])
  exact ⟨(g : D')⁻¹ * σ, by simp, by simp [e, action_apply, S'.mul_apply]⟩

theorem exists_eq {τ : L →ₒ L} {σ : D} (h : ∀ a, τ (φ a) = φ (S σ a)) : ∃ σ', π σ' = σ ∧ S' σ' = τ :=
  (c.exists_comp (y := .id L) h).imp fun _ e => ⟨e.1, (OpHom.ext e.2).symm⟩

theorem isCover : IsCover S φ.toOpHom := isCover_of_small c.galois c.faithful (c.surjective.forall.2 fun σ => ⟨_, c.apply_map σ⟩) fun V v => by
  obtain ⟨W, w, l⟩ := (mem_nhds_subtype _ _ _).1 v
  filter_upwards [c.small w] with g m _ _ h e k
  obtain ⟨σ, -, rfl⟩ := c.exists_eq e
  have : σ * (g : D')⁻¹ = (h : D')⁻¹ * σ := Covering.scaling_ext S' (by simpa [S'.mul_apply, action_apply] using k)
  exact l (show (h : D') ∈ W by rw [← inv_inv (h : D'), ← mul_inv_eq_of_eq_mul this]; simpa [mul_assoc] using m σ)

theorem surjective_iff : Surjective φ ↔ Injective π := by
  rw [injective_iff_map_eq_one]
  exact ⟨fun s σ e => S'.faithful σ (s.forall.2 (by simp [c.apply_map, e, S.one_apply])), fun i a => c.fixed fun g e => by rw [i g e, S'.one_apply]⟩

theorem exists_section (b : Bijective (pos : D → ℝ)) : ∃ s : ScaledHom D D', (∀ σ, π (s σ) = σ) ∧ ∀ σ τ, Commute (s σ) τ := by
  obtain ⟨s, k, p, q⟩ := GaussianFoundations.Galois.exists_section (posHom D') Covering.isProperMap_pos fun t =>
    ((b.2.comp c.surjective) t).imp fun σ e => (π.pos_map σ).symm.trans e
  exact ⟨⟨⟨s.comp (posHom D), k.comp continuous_pos⟩, fun _ => p _⟩, fun σ => b.1 ((π.pos_map _).trans (p _)), fun _ _ => q ..⟩

theorem exists_tower [VComplete F] {ψ : F →ᵥ M} {π' : ScaledHom D'' D} (d : S''.Covers S ψ π') (j : L →ₒ M) (e : ∀ a, j (φ a) = ψ a) :
    ∃ (i : L →ᵥ M) (r : ScaledHom D'' D'), i.toOpHom = j ∧ π.comp r = π' ∧ S''.Covers S' i r := by
  obtain ⟨i, rfl⟩ : ∃ i : L →ᵥ M, i.toOpHom = j := ⟨⟨j, c.galois.v_eq j (.id L) (by simp [e]) (by simp)⟩, rfl⟩
  replace e a : i (φ a) = ψ a := e a
  choose r p q using fun σ => c.exists_comp (x := (S'' σ).comp i.toOpHom) (y := i.toOpHom) (σ := π' σ) (by simp [e, d.apply_map])
  replace q σ a : S'' σ (i a) = i (S' (r σ) a) := q σ a
  have ext {σ τ} (h : ∀ a, i (S' σ a) = i (S' τ a)) : σ = τ := Covering.scaling_ext S' fun a => i.toOpHom.injective (h a)
  have cont : Continuous r := continuous_iff_ultrafilter.2 fun σ U l => by
    obtain ⟨τ, -, t⟩ := (isProperMap_iff_isCompact_preimage.2 ⟨π.continuous, fun _ => π.isCompact_preimage⟩).ultrafilter_le_nhds_of_tendsto
      (𝒰 := U.map r) (y := π' σ) (by simpa [comp_def, p] using (π'.continuous.tendsto σ).mono_left l)
    rwa [ext (σ := r σ) (τ := τ) fun a => TendstoM.unique (by simpa only [q, id] using (S''.continuous (i a) σ).comp (tendsto_id'.2 l))
      (((S'.continuous a τ).comp (m := U.1) (j := r) t).map i)]
  let R : ScaledHom D'' D' := ⟨⟨.mk' r fun _ _ => ext (by simp [← q, S'.mul_apply, S''.mul_apply]), cont⟩, fun σ => by
    change pos (r σ) = _; rw [← π.pos_map, p, π'.pos_map]⟩
  have sub (g : R.gal) : π' g = 1 := by rw [← p, show r g = 1 from g.2, map_one]
  have incl : Continuous fun g : R.gal => (⟨g, sub g⟩ : π'.gal) := continuous_subtype_val.subtype_mk _
  refine ⟨i, R, rfl, ScaledHom.ext p, q, fun τ => ?_, by simp [d.mem_consts, c.mem_consts, e], fun a => (d.continuous a).comp incl,
    fun h => d.galois.mem_of_fixing (.range i.toOpHom) (fun a => ⟨_, e a⟩) fun g k => h _ (ext fun a => ?_), fun v => (incl.tendsto 1).eventually (d.small v)⟩
  · obtain ⟨σ, s⟩ := d.surjective (π τ)
    let f : π'.gal →* π.gal := ((R : D'' →* D').comp π'.gal.subtype).codRestrict _ fun g => (p g).trans g.2
    obtain ⟨g, k⟩ : ⟨τ * (r σ)⁻¹, by simp [p, s]⟩ ∈ f.range :=
      c.galois.mem_of_fixes c.faithful (isCompact_range ((cont.comp continuous_subtype_val).subtype_mk _)).isClosed fun x z => by
        obtain ⟨y, m⟩ := d.fixed (a := i x) fun g k => (q g x).trans (congrArg i 
          (show S' (f ⟨g, k⟩) x = x by simpa [action_apply] using z (f ⟨g, k⟩)⁻¹ (inv_mem ⟨_, rfl⟩)))
        rw [← i.toOpHom.injective ((e y).trans m)]; exact c.galois.fixes ..
    exact ⟨g * σ, (map_mul ..).trans (eq_mul_inv_iff_mul_eq.1 (congrArg Subtype.val k))⟩
  · exact (q ..).symm.trans ((k _ ⟨a, rfl⟩).trans (by rw [S'.one_apply]))

end QuaternionForms.Scaling.Covers

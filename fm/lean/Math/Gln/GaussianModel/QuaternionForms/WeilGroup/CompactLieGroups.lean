import Gln.GaussianModel.QuaternionForms.WeilGroup.Defs
import Gln.GaussianModel.Foundations.CompactLieGroups.RankOne.Main
import Gln.GaussianModel.Foundations.CompactLieGroups.SimpleFactors

namespace QuaternionForms.Weil
open Subgroup Local Filter Topology Function GaussianFoundations.Lie
open scoped commutatorElement
variable {D G : Type} [Group D] [TopologicalSpace D] [Group G] [TopologicalSpace G]

theorem Balanced.map (h : Balanced D) {π : D →* G} (o : IsOpenQuotientMap π) : Balanced G := fun V n => by
  rw [← π.map_one, ← o.map_nhds_eq] at n ⊢
  simpa [o.surjective.forall] using h _ n

variable [IsTopologicalGroup D] [IsTopologicalGroup G]

theorem Balanced.tendsto (h : Balanced D) {X : Type} {l : Filter X} {a : X → D} {b} (t : Tendsto a l (𝓝 b)) {a' : X → D} (t' : Tendsto a' l (𝓝 b))
    (g : X → D) {c} (k : Tendsto (fun x => g x * a x * (g x)⁻¹) l (𝓝 c)) : Tendsto (fun x => g x * a' x * (g x)⁻¹) l (𝓝 c) := by
  have : Tendsto (fun x => g x * (a' x * (a x)⁻¹) * (g x)⁻¹) l (𝓝 1) := fun V n =>
    ((mul_inv_cancel b ▸ t'.mul t.inv).eventually (h V n)).mono fun x k => k _
  simpa [mul_assoc] using this.mul k

theorem Balanced.exists_lie [T2Space D] (h : Balanced D) {I : Subgroup D} (o : IsOpen (I : Set D)) (c : IsCompact (I : Set D)) {V} (n : V ∈ 𝓝 (1 : D)) :
    ∃ (N : Subgroup D) (_ : N.Normal), N ≤ I ∧ IsClosed (N : Set D) ∧ ↑N ⊆ V ∧ IsLie (D ⧸ N) := by
  have : CompactSpace I := isCompact_iff_compactSpace.1 c
  obtain ⟨L, _, _, _, -, -, π, ⟨U, u, small⟩, k, -, ker⟩ := GaussianFoundations.Galois.exists_lie I (continuous_subtype_val.tendsto (1 : I) n)
  let N := (π.ker.map I.subtype).normalCore
  refine ⟨N, inferInstance, (normalCore_le _).trans (map_subtype_le _),
    normalCore_isClosed _ ((isClosed_singleton.preimage k).isCompact.image continuous_subtype_val).isClosed, fun g m => ?_, ?_⟩
  · obtain ⟨g, z, rfl⟩ := normalCore_le _ m; exact ker g z
  have n := h _ (o.isOpenMap_subtype_val.image_mem_nhds (k.tendsto' 1 1 π.map_one u))
  refine ⟨_, QuotientGroup.isOpenMap_coe.image_mem_nhds n, fun S l => (eq_bot_iff_forall _).2 <| QuotientGroup.forall_mk.2 fun a m =>
    (QuotientGroup.eq_one_iff _).2 fun g => ?_⟩
  have key (b : D) (m : ((g⁻¹ * b * g : D) : D ⧸ N) ∈ S) : ∃ i : b ∈ I, π ⟨b, i⟩ ∈ U := by
    obtain ⟨d, x, e⟩ := l m
    obtain ⟨x, ux, ex⟩ := x g
    obtain ⟨y, uy : π y = 1, ey : y.1 = _⟩ := QuotientGroup.eq.1 e g
    obtain rfl : (x * y : I) = b := by rw [coe_mul, ex, ey]; group
    exact ⟨(x * y).2, (by rwa [map_mul, uy, mul_one] : π (x * y) ∈ U)⟩
  obtain ⟨i, -⟩ := key (g * a * g⁻¹) (by simpa [mul_assoc] using m)
  refine ⟨⟨_, i⟩, (Subgroup.map_eq_bot_iff (((S.comap (QuotientGroup.mk' N)).comap (MulAut.conj g).symm.toMonoidHom).subgroupOf I)).1
    (small _ ?_) (by simpa [mem_subgroupOf, mul_assoc] using m), rfl⟩
  rintro _ ⟨b, m, rfl⟩; exact (key b m).2

theorem Balanced.exists_inner [T2Space D] (h : Balanced D) (I : Subgroup D) [I.Normal] [CompactSpace I] [IsLie I] (θ : D) :
    ∃ k > 0, ∃ a ∈ I, ∀ x ∈ I, (a * θ ^ k) * x * (a * θ ^ k)⁻¹ = x := by
  let c (n : ℕ) (x : I) : D := θ ^ n * x * (θ ^ n)⁻¹
  let E := embedded I
  let _ : TopologicalSpace ℕ := .induced c inferInstance
  have ev := E.trace.eventually_inner E.ρ E.cont E.unit (fun n : ℕ => (MulAut.conjNormal (θ ^ n)).toMonoidHom) (o := 0)
    (continuous_induced_rng.2 <| continuous_iff_continuousAt.2 fun z => h.tendsto tendsto_const_nhds (continuous_snd.subtype_val.tendsto z) (θ ^ ·.1)
      (((continuous_apply z.2).comp (continuous_induced_dom (f := c))).fst'.tendsto z)) (by simp)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have : Tendsto (fun z : ℕ × ℕ => z.2 - z.1) (.curry U U) (𝓝 0) ∧ ∀ᶠ z : ℕ × ℕ in .curry U U, z.1 < z.2 := by
    have lt : ∀ᶠ z : ℕ × ℕ in .curry U U, z.1 < z.2 := eventually_curry_iff.2 (.of_forall fun n => Ultrafilter.of_le _ (eventually_gt_atTop n))
    refine ⟨(IsInducing.induced c).tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun x => ?_), lt⟩
    obtain ⟨y, -, t⟩ := isCompact_univ.ultrafilter_le_nhds (U.map fun n => MulAut.conjNormal (θ ^ n) x) (by simp)
    have t : Tendsto (c · x) U (𝓝 y) := tendsto_subtype_rng.1 t
    refine (h.tendsto ((t.comp tendsto_fst).mono_left curry_le_prod) ((t.comp tendsto_snd).mono_left curry_le_prod) (fun z => (θ ^ z.1)⁻¹)
      (tendsto_const_nhds.congr fun z => by simp [c, mul_assoc])).congr' (lt.mono fun z l => ?_)
    obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le l.le
    simp [c, e, pow_add, mul_assoc]
  obtain ⟨n, k⟩ := (eventually_curry_iff.1 ((this.1.eventually ev).and this.2)).exists
  obtain ⟨m, ⟨a, e⟩, l⟩ := k.exists
  refine ⟨m - n, Nat.sub_pos_of_lt l, a, a.2, fun x i => ?_⟩
  have : θ ^ (m - n) * x * (θ ^ (m - n))⁻¹ = a.1⁻¹ * x * a := congr(($(E.inj (e ⟨x, i⟩))).1)
  simpa [mul_assoc] using congr(a * $this * a.1⁻¹)

theorem exists_commute [CompactSpace D] [T2Space D] [T2Space G] [ConnectedSpace G] (u : D →* G) (c : Continuous u) (s : Surjective u) (x : G) :
    ∃ g, u g = x ∧ ∀ k, u k = 1 → Commute g k := by
  have (V) (n : V ∈ 𝓝 (1 : D)) : ∃ g, u g = x ∧ ∀ k, u k = 1 → ⁅g, k⁆ ∈ V := by
    obtain ⟨L, _, _, _, -, -, π, small, k, onto, ker⟩ := GaussianFoundations.Galois.exists_lie D n
    have : IsLie L := ⟨small⟩
    have := onto.compactSpace k
    let K := u.ker.map π
    have : K.Normal := .map inferInstance π onto
    have o : IsOpen ((K ⊔ centralizer K).comap π : Set D) :=
      (isOpen_sup_centralizer (K := K) ((isClosed_singleton.preimage c).isCompact.image k).isClosed).preimage
        (k.subtype_mk (by simp [normalizer_eq_top]))
    have o : IsOpen (((K ⊔ centralizer K).comap π).map u : Set G) :=
      (MonoidHom.isOpenQuotientMap_of_isQuotientMap (c.isClosedMap.isQuotientMap c s)).isOpenMap _ o
    obtain ⟨g, m, rfl⟩ := (IsClopen.eq_univ ⟨isClosed_of_isOpen _ o, o⟩ ⟨1, one_mem _⟩).ge (Set.mem_univ x)
    obtain ⟨_, ⟨a, z : u a = 1, rfl⟩, b, cen, e⟩ := mem_sup_of_normal_left.1 m
    refine ⟨a⁻¹ * g, by simp [z], fun k z => ker _ ?_⟩
    simpa [← e, commutatorElement_eq_one_iff_mul_comm] using (cen _ ⟨k, z, rfl⟩).symm
  choose! g e m using this
  have : IsCodirectedOrder (𝓝 (1 : D)).sets := ⟨fun a b => ⟨⟨_, inter_mem a.2 b.2⟩, Set.inter_subset_left, Set.inter_subset_right⟩⟩
  have : Nonempty (𝓝 (1 : D)).sets := ⟨_, univ_mem⟩
  obtain ⟨a, k, l⟩ := (isClosed_singleton.preimage c).isCompact.exists_mapClusterPt (f := (atBot : Filter (𝓝 (1 : D)).sets)) (u := (g ·))
    (tendsto_principal.2 (.of_forall fun V => e V V.2))
  refine ⟨a, k, fun k z => commutatorElement_eq_one_iff_commute.1 (eq_of_nhds_neBot (ClusterPt.mono
    (l.continuousAt_comp (f := (⁅·, k⁆)) (by simp only [commutatorElement_def]; fun_prop)) fun V n => ?_))⟩
  exact (eventually_le_atBot (⟨V, n⟩ : (𝓝 (1 : D)).sets)).mono fun W l => l (m W W.2 k z)

theorem exists_factor [T2Space D] {I : Subgroup D} [nor : I.Normal] (k : IsCompact (I : Set D)) (u : D →* S3) (c : Continuous u)
    (onto : ∀ x, ∃ g ∈ I, u g = x) : ∃ s : S3 →* D, Continuous s ∧ (∀ x, u (s x) = x) ∧ s.range ≤ I ∧ s.range.Normal := by
  have : CompactSpace I := isCompact_iff_compactSpace.1 k
  let C := I ⊓ centralizer (I ⊓ u.ker : Subgroup D)
  have n : C.Normal := inferInstance
  have : CompactSpace C := isCompact_iff_compactSpace.1 (k.inter_right (Set.isClosed_centralizer _))
  have cen : (u.comp C.subtype).ker ≤ center C := fun a m => mem_center_iff.2 fun g => Subtype.ext (g.2.2 a ⟨a.2.1, m⟩).symm
  obtain ⟨s, cs, e⟩ := S3.exists_section (u.comp C.subtype) (c.comp continuous_subtype_val) (fun x =>
    have ⟨g, e, h⟩ := exists_commute (u.comp I.subtype) (c.comp continuous_subtype_val) (fun x => by simpa using onto x) x
    ⟨⟨g, g.2, fun a m => congr(($((h ⟨a, m.1⟩ m.2).eq.symm)).1)⟩, e⟩) cen
  refine ⟨C.subtype.comp s, cs.subtype_val, e, fun _ ⟨x, e⟩ => e ▸ (s x).2.1, ?_⟩
  suffices s.range = commutator C by rw [MonoidHom.range_comp, this, map_subtype_commutator]; infer_instance
  refine le_antisymm (by rw [MonoidHom.range_eq_map, ← S3.perfect, _root_.commutator_def, map_commutator]; exact commutator_mono le_top le_top)
    (commutator_le.2 fun a _ b _ => ⟨⁅u a, u b⁆, ?_⟩)
  have (a b : C) : ⁅s (u a), b⁆ = ⁅a, b⁆ := by
    have := mem_center_iff.1 (cen (x := a⁻¹ * s (u a)) (by rw [MonoidHom.mem_ker, map_mul, e]; simp)) b
    simpa [commutatorElement_def, mul_assoc] using congr(a * $this.symm * (s (u a))⁻¹ * b⁻¹)
  rw [map_commutatorElement, this, ← commutatorElement_inv, this, commutatorElement_inv]

theorem circle_torsion {A : Subgroup Circle} (c : IsClosed (A : Set Circle)) (n : A ≠ ⊤) : ∃ k > 0, ∀ a ∈ A, a ^ k = 1 := by
  let B : AddSubgroup ℝ := A.toAddSubgroup.comap Circle.expHom
  obtain d | ⟨b, e⟩ := B.dense_or_cyclic
  · exact (n (eq_top_iff.2 fun z _ => Circle.exp_arg z ▸ (c.preimage Circle.exp.continuous).closure_subset (d _))).elim
  have mul {x : ℝ} (m : Circle.exp x ∈ A) : ∃ i : ℤ, i • b = x := AddSubgroup.mem_closure_singleton.1 (e.le m)
  obtain ⟨i, e⟩ := mul (x := 2 * Real.pi) (by simp)
  refine ⟨i.natAbs, Int.natAbs_pos.2 fun z => by simp [z, Real.pi_ne_zero] at e, fun a m => ?_⟩
  obtain ⟨j, f⟩ := mul ((Circle.exp_arg a).symm ▸ m)
  rw [pow_natAbs_eq_one, ← Circle.exp_arg a, ← f, ← Circle.exp_zsmul, smul_comm, e, Circle.exp_zsmul]; simp

variable (G) in
def Similar : Prop := ∀ A : Subgroup G, A.Normal → IsClosed (A : Set G) → A ≠ ⊤ → ∃ f : G →* G, Continuous f ∧ Surjective f ∧ A ≤ f.ker

variable (G) in
theorem exists_similar [CompactSpace G] [T2Space G] [IsLie G] [ConnectedSpace G] [Nontrivial G] :
    ∃ (S : Type) (_ : Group S) (_ : TopologicalSpace S) (f : G →* S),
      IsTopologicalGroup S ∧ T2Space S ∧ IsLie S ∧ Nontrivial S ∧ Continuous f ∧ Surjective f ∧ Similar S := by
  obtain e | e := eq_or_ne (center G) ⊤
  · let := Group.commGroupOfCenterEqTop e
    obtain ⟨a, n⟩ := exists_ne (1 : G)
    obtain ⟨χ, n⟩ := GaussianFoundations.HeckeCharacters₂.exists_char n
    refine ⟨Circle, _, _, χ.toMonoidHom, inferInstance, inferInstance, inferInstance, ⟨_, _, n⟩, χ.continuous,
      MonoidHom.range_eq_top.1 (not_not.1 fun t => n ?_), fun A _ c t => ?_⟩
    · obtain ⟨k, pos, e⟩ := circle_torsion (isCompact_range χ.continuous).isClosed t
      have : (Set.range fun g => (χ g : ℂ)).Finite := (Polynomial.nthRootsFinset k (1 : ℂ)).finite_toSet.subset <|
        Set.range_subset_iff.2 fun g => (Polynomial.mem_nthRootsFinset pos _).2 congr(($(e _ ⟨g, rfl⟩)).1)
      exact Circle.ext (this.countable.isTotallyDisconnected _ le_rfl (isPreconnected_range χ.continuous.subtype_val) ⟨a, rfl⟩ ⟨1, by simp⟩)
    · obtain ⟨k, pos, e⟩ := circle_torsion c t
      exact ⟨powMonoidHom k, continuous_pow k, fun z => ⟨.exp ((z : ℂ).arg / k), by
        rw [powMonoidHom_apply, ← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity), Circle.exp_arg]⟩, e⟩
  · obtain ⟨ι, _, S, ⟨f⟩⟩ := quotient_center_prod_simple G
    obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
    · exact (e (QuotientGroup.subgroup_eq_top_of_subsingleton _ f.injective.subsingleton)).elim
    obtain ⟨a, b, n⟩ := (S i).simple.noncomm
    exact ⟨(S i).G, _, _, (Pi.evalMonoidHom _ i).comp (f.toMonoidHom.comp (QuotientGroup.mk' _)), inferInstance, inferInstance, inferInstance, ⟨_, _, n⟩,
      (continuous_apply i).comp (f.continuous.comp QuotientGroup.continuous_mk), (surjective_eval i).comp (f.surjective.comp QuotientGroup.mk_surjective),
      fun A n c t => ⟨.id _, continuous_id, surjective_id, (((S i).simple.normal A n c).resolve_right t).trans_le bot_le⟩⟩

end QuaternionForms.Weil

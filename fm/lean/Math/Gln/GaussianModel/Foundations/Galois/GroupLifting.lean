import Gln.GaussianModel.Foundations.Galois.Closure
import Gln.GaussianModel.Foundations.Galois.CompactGroups.Main

noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology Set
variable {K L Ω : Lin} [Tensor K] [Complete K] [Tensor L] [Tensor Ω] [Complete Ω] {F N N' : SubField Ω}
  {G Γ : Type} [Group G] [TopologicalSpace G] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ]

theorem GalExt.exists_action {F : SubField L} (E : GalExt F ⊤ G) : ∃ ρ : Action G L, ρ.Faithful ∧ ρ.fixed = F ∧ ∀ g, ρ g = (E g).total :=
  ⟨⟨fun g => (E g).total, fun _ => E.one_apply trivial, fun g h _ => E.mul_apply g h trivial, fun _ => E.continuous trivial⟩,
    fun g h => E.faithful g fun ι _ X _ => h ι X, by ext; simp [E.fixed_iff], fun _ => rfl⟩

theorem IsGaloisExt.isGalois {F : SubField L} : IsGaloisExt F ⊤ → F.IsGalois :=
  fun ⟨G, _, _, _, _, _, ⟨E⟩⟩ => let ⟨ρ, f, e, _⟩ := E.exists_action; ⟨G, _, _, ‹_›, ‹_›, ‹_›, ρ, f, e⟩

variable [Complete L] [IsTopologicalGroup G] [CompactSpace G]

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem Action.Faithful.galExt {ρ : Action G L} (f : ρ.Faithful) : ∃ E : GalExt ρ.fixed ⊤ G, ∀ {ι : Type} [Finite ι] (g) (X : L.Sub ι), E g X = ρ g X :=
  ρ.exists_galExt f (.id L) (by ext; simp) (by ext; simp)

theorem IsClosure.exists_extension {i : SitedFieldEmbedding K L} (h : IsClosure i.range ⊤) (rich : i.range.Rich) (σ : SitedFieldEmbedding K K) :
    ∃ τ : SitedFieldEmbedding L L, ∀ {ι : Type} [Finite ι] (X : K.Sub ι), τ (i X) = i (σ X) :=
  let ⟨r, inv⟩ := i.exists_inverse
  let ⟨τ, _, e⟩ := h.embeds h.1 rich ((i.comp σ).compPartialFieldEmb r) fun _ _ _ ⟨_, _, e⟩ => ⟨_, trivial, e⟩
  ⟨τ.total, by simp [e, inv]⟩

theorem Action.exists_lift (ρ : Action G L) {i : SitedFieldEmbedding K L} (fix : ρ.fixed = i.range) (α : Action Γ K)
    (h : ∀ γ, ∃ τ : SitedFieldEmbedding L L, ∀ {ι : Type} [Finite ι] (X : K.Sub ι), τ (i X) = i (α γ X)) :
    ∃ (Z : Type) (_ : Group Z) (_ : TopologicalSpace Z) (_ : IsTopologicalGroup Z) (_ : T2Space Z) (p : Z →* Γ) (β : Action Z L),
      Continuous p ∧ IsOpenMap p ∧ Function.Surjective p ∧ IsCompact (p.ker : Set Z) ∧ (∀ g, ∃ z, p z = 1 ∧ β z = ρ g) ∧
      ∀ {ι : Type} [Finite ι] (z) (X : K.Sub ι), β z (i X) = i (α (p z) X) := by
  obtain ⟨A, _, _, _, _, a, faith, all, lim⟩ := exists_aut L
  have conj (τ : SitedFieldEmbedding L L) (e : ∀ (ι : Type) [Finite ι] (X : K.Sub ι), τ (i X) = i X) : ∃ g, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), τ X = ρ g X :=
    ρ.conjugate (SitedFieldEmbedding.id L).toPoint τ.toPoint fun ι _ _ x => let ⟨X, _, q⟩ := fix.le x; q ▸ e ι X
  choose τ e using h
  choose t ht using fun γ => all (τ γ) fun X => let ⟨g, q⟩ := conj ((τ γ).comp (τ γ⁻¹)) (by simp [e]); ⟨_, (q (ρ g⁻¹ X)).trans ρ.apply_inv_apply⟩
  choose k hk using fun g => all (ρ g) fun X => ⟨_, ρ.apply_inv_apply⟩
  let Z : Subgroup (Γ × A) := ⟨⟨⟨{z | ∀ (ι : Type) [Finite ι] (X : K.Sub ι), a z.2 (i X) = i (α z.1 X)},
    fun x y ι _ X => by simp [mul_apply, x ι, y ι]⟩, by simp⟩, fun {z} x ι _ X => (a z.2).eq_iff.1 (by rw [x]; simp)⟩
  have m g : (1, k g) ∈ Z := fun ι _ X => by simpa [hk] using ρ.fixed_apply.1 (fix.ge (i.range_self X)) g
  have m' γ : (γ, t γ) ∈ Z := fun ι _ X => by simp [ht, e]
  refine ⟨Z, _, _, inferInstance, inferInstance, (MonoidHom.fst ..).comp Z.subtype, a.comp ((MonoidHom.snd ..).comp Z.subtype) continuous_subtype_val.snd,
    continuous_subtype_val.fst, IsTopologicalGroup.isOpenMap_iff_nhds_one.2 fun U u => ?_, fun γ => ⟨⟨_, m' γ⟩, rfl⟩, ?_,
    fun g => ⟨⟨_, m g⟩, rfl, hk g⟩, fun z X => z.2 _ X⟩
  · obtain ⟨W, w, l⟩ := (mem_nhds_induced Subtype.val ..).1 (Filter.mem_map.1 u)
    obtain ⟨V, v, O, o, sub⟩ := mem_nhds_prod_iff.1 w
    replace o := lim (⨅ B : BundledSubspace L, .comap (a · B.val) (𝓝 B.val)) 1 (fun ι _ X => tendsto_iInf' ⟨X⟩ (by simpa using tendsto_comap)) o
    have : Nonempty (BundledSubspace L) := ⟨⟨(⊤ : L.Sub Unit)⟩⟩
    obtain ⟨B, o⟩ := (mem_iInf_of_directed (fun B C : BundledSubspace L => ⟨⟨B.val.prod C.val⟩,
      tendsto_iff_comap.1 (by simpa using tendsto_mapSub .fst (tendsto_comap (f := (a · (B.val.prod C.val))) (x := 𝓝 (B.val.prod C.val)))),
      tendsto_iff_comap.1 (by simpa using tendsto_mapSub .snd (tendsto_comap (f := (a · (B.val.prod C.val))) (x := 𝓝 (B.val.prod C.val))))⟩) _).1 o
    obtain ⟨ε, e0, ball⟩ := (Metric.nhds_basis_ball.comap _).mem_iff.1 o
    obtain ⟨δ, d0, κ, _, C, c, near⟩ := ρ.continuous_roots B.val e0
    obtain ⟨C, -, rfl⟩ := fix.le c
    filter_upwards [v, Metric.tendsto_nhds.1 ((α.continuous C).tendsto 1) δ d0] with γ v d
    obtain ⟨g, d⟩ := near (τ γ).toPoint (SitedFieldEmbedding.id L).toPoint (by simpa [e, dist_comm] using d.le)
    simpa using l (a := (⟨_, m g⟩ * ⟨_, m' γ⟩ : Z)) (sub ⟨by simpa, ball (by simpa [mul_apply, hk, ht, dist_comm] using d)⟩)
  · have c : Continuous k := continuous_iff_continuousAt.2 fun g => lim _ _ fun ι _ X => by
      simpa [Function.comp_def, hk] using (ρ.continuous X).tendsto g
    convert isCompact_range ((continuous_const.prodMk c).subtype_mk m)
    refine Subset.antisymm (fun z (q : z.1.1 = 1) => ?_) (range_subset_iff.2 fun _ => rfl)
    obtain ⟨g, r⟩ := conj (a z.1.2) fun ι _ X => by simp [z.2 ι, q]
    exact ⟨g, Subtype.ext (Prod.ext q.symm (faith.eq (by simp [hk, r])))⟩

theorem IsClosure.self (h : IsClosure F N) (rich : F.Rich) : IsClosure N N := by
  obtain ⟨Γ, _, _, _, _, _, ⟨E⟩⟩ := h.1
  have top : (⊤ : SubField N.lin).Rich := .of_image N.incl (by rw [← SitedFieldEmbedding.range, N.range_incl]; exact h.1.rich_of_intermediate rich E.le le_rfl)
  obtain ⟨L, _, _, k, big⟩ := isGalois_top.exists_closure top
  obtain ⟨G, _, _, _, _, _, ρ, -, fix⟩ := big.1.isGalois
  obtain ⟨Z, _, _, _, _, p, β, c, o, s, ker, has, e⟩ := ρ.exists_lift (i := k) fix E.action fun _ => big.exists_extension (top.image k) _
  have := GroupFacts.compact p c o s ker
  have q : β.fixed = E.action.fixed.image k := by
    refine le_antisymm ?_ ((SubField.gc _ _ _).2 ?_) <;> intro ι _ X; swap; · simp +contextual [e]
    intro x
    rw [β.fixed_apply] at x
    obtain ⟨X, -, rfl⟩ := fix.le (ρ.fixed_apply.2 fun g => let ⟨z, _, e⟩ := has g; e ▸ x z)
    simpa [e, s.forall] using x
  obtain ⟨r, inv⟩ := k.exists_inverse
  obtain ⟨τ, into, f⟩ := h.embeds (q ▸ β.isGalois.top) ((E.rich_action_fixed rich).image k) (N.incl.compPartialFieldEmb (r.restrict (k.image_le_range _)))
    (by rintro _ _ _ ⟨_, ⟨X, x, rfl⟩, rfl⟩; simpa [inv] using E.fixed_action.le x)
  have onto := h.1.le_range (k.compPartialFieldEmb N.toLin) τ le_top into fun _ _ X x =>
    (f ⟨N.toLin X, E.fixed_action.ge (by simpa [E.le x]), rfl⟩).trans (by simp [inv, E.le x])
  have : (⊤ : SubField N.lin).image k = ⊤ := top_unique fun _ _ _ x => let ⟨_, _, e⟩ := onto x; ⟨_, trivial, e⟩
  exact N.range_incl ▸ (IsClosure.of_image k (N := ⊤) (by rwa [this] at big ⊢) top).image N.incl

theorem IsClosure.of_le {K : SubField Ω} (h : IsClosure K N) (rich : K.Rich) (l : K ≤ F) (k : F ≤ N) : IsClosure F N :=
  ⟨h.1.of_le rich l k, fun W _ _ j _ g => le_sup_right.trans ((h.self rich).2 W j _ (g.enlarge ((h.1.rich_of_intermediate rich l k).image j) (by simpa)))⟩

theorem isClosure_iff {K : SubField Ω} (rich : K.Rich) (h : IsAlgebraicExt K F) : IsClosure F N ↔ IsClosure K N := by
  obtain ⟨l, W, _, _, j, M, g, k⟩ := h
  refine ⟨fun h => ?_, fun h => h.of_le rich l ((SubField.image_le_image j).1 (k.trans (h.2 W j M g)))⟩
  obtain ⟨W', _, _, j', C, c⟩ := exists_closure (rich.image j)
  have a := (h.image j).image j'
  have b := c.of_le (F := (F.image j).image j') ((rich.image j).image j') (by simpa) (((SubField.image_le_image j').2 k).trans (c.le (g.image j')))
  exact .of_image j (.of_image j' ((a.le b.1).antisymm (b.le a.1) ▸ c) (rich.image j)) rich

theorem Action.fixedBy_fixing [T2Space G] (ρ : Action G L) (f : ρ.Faithful) (rich : ρ.fixed.Rich) {F : SubField L} (l : ρ.fixed ≤ F) :
    ρ.fixedBy (ρ.fixing F) = F := by
  obtain ⟨E, e⟩ := f.galExt
  ext; simp only [fixedBy_apply]
  exact ⟨fun x => E.intermediate rich l le_top trivial fun g h => (e g _).trans (x g (ρ.mem_fixing.2 fun κ _ Y y => (e g Y).symm.trans (h κ Y y))),
    fun x _ m => ρ.mem_fixing.1 m x⟩

theorem Action.preserves [T2Space G] (ρ : Action G L) (f : ρ.Faithful) (rich : ρ.fixed.Rich) {F : SubField L} (l : ρ.fixed ≤ F) (σ : SitedFieldEmbedding L L)
    (c : ∀ {ι : Type} [Finite ι] (g) (X : L.Sub ι), σ (ρ g X) = ρ g (σ X)) : F ≤ F.preimage σ :=
  fun _ _ X x => (ρ.fixedBy_fixing f rich l).le (ρ.fixedBy_apply.2 fun g m => (c g X).symm.trans (congrArg _ (ρ.mem_fixing.1 m x)))

theorem Action.exists_flow [T2Space G] (ρ : Action G L) (f : ρ.Faithful) (rich : ρ.fixed.Rich) {i : SitedFieldEmbedding K L} (fix : ρ.fixed = i.range)
    (α : Action (Multiplicative ℝ) K) : ∃ β : Action (Multiplicative ℝ) L, (∀ {ι : Type} [Finite ι] (t) (X : K.Sub ι), β t (i X) = i (α t X)) ∧
      ∀ {ι : Type} [Finite ι] (t g) (X : L.Sub ι), β t (ρ g X) = ρ g (β t X) := by
  obtain ⟨M, _, _, k, big⟩ := ρ.isGalois.exists_closure rich
  obtain ⟨H, _, _, _, _, _, ⟨E'⟩⟩ := big.1
  obtain ⟨ρ', f', fix', q⟩ := E'.exists_action
  obtain ⟨E, r⟩ := f.galExt
  obtain ⟨π, -, onto, res⟩ := E.exists_onto E' (k.toPartialFieldEmb ⊤) (by simp) le_top
  replace res {ι : Type} [Finite ι] (h) (X : L.Sub ι) : k (ρ (π h) X) = ρ' h (k X) := by simpa [q, r] using (res h (X := X) trivial).symm
  have range : ρ.fixed.image k = (k.comp i).range := fix ▸ SubField.image_image i k
  obtain ⟨Z, _, _, _, _, p, β, c, o, s, ker, has, e⟩ := ρ'.exists_lift (fix'.trans range) α fun _ => (range ▸ big).exists_extension (range ▸ rich.image k) _
  obtain ⟨s, c, sec, central⟩ := GroupFacts.split p c o s ker
  have comm {ι : Type} [Finite ι] (t h) (X : M.Sub ι) : β (s t) (ρ' h X) = ρ' h (β (s t) X) := by
    obtain ⟨z, m, e⟩ := has h; rw [← e, ← mul_apply, ← central t z m, mul_apply]
  obtain ⟨γ, g⟩ := (β.comp s c).exists_induced k fun t _ _ X =>
    ρ'.preserves f' (fix' ▸ rich.image k) (fix'.le.trans (k.image_le_range _)) _ (comm t) (k.range_self X)
  exact ⟨γ, fun t X => k.eq_iff.1 (by rw [g]; simpa [sec] using e (s t) X), fun t => onto.forall.2 fun h X => k.eq_iff.1 (by simp only [g, res, comp_apply, comm])⟩

end GaussianFoundations.Galois

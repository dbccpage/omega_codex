import Gln.GaussianModel.Foundations.Galois.GroupLifting

namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology Set
variable {K L : Lin} [Tensor K] [Complete K] [Tensor L]

def SitedFieldEmbedding.IsLargest (i : SitedFieldEmbedding K L) : Prop :=
  i.range.IsGalois ∧ ∀ (M : Lin) [Tensor M] [Complete M] (j : SitedFieldEmbedding K M), j.range.IsGalois → ∃ τ : SitedFieldEmbedding M L, τ.comp j = i

variable [Complete L]

theorem IsClosure.isLargest {i : SitedFieldEmbedding K L} (h : IsClosure i.range ⊤) (rich : (⊤ : SubField K).Rich) : i.IsLargest :=
  ⟨h.1.isGalois, fun _ _ _ j g =>
    let ⟨r, inv⟩ := j.exists_inverse
    let ⟨τ, _, e⟩ := h.embeds g.top (rich.image j) (i.compPartialFieldEmb r) fun _ _ _ ⟨_, _, e⟩ => ⟨_, trivial, e⟩
    ⟨τ.total, SitedFieldEmbedding.ext (by simp [e, inv])⟩⟩

theorem theorem_B (rich : (⊤ : SubField K).Rich) : ∃ (L : Lin) (_ : Tensor L) (_ : Complete L) (i : SitedFieldEmbedding K L), i.IsLargest ∧
    ∀ (M : Lin) [Tensor M] [Complete M] (k : SitedFieldEmbedding L M), k.range.IsGalois → k.Surjective :=
  let ⟨L, _, _, i, h⟩ := isGalois_top.exists_closure rich
  ⟨L, _, ‹_›, i, h.isLargest rich, fun M _ _ k g _ _ X => k.range_apply.1 ((h.self (rich.image i)).2 M k ⊤ g.top (X := X) trivial)⟩

theorem theorem_B_unique {M : Lin} [Tensor M] [Complete M] {i : SitedFieldEmbedding K L} {j : SitedFieldEmbedding K M} (h : i.IsLargest) (k : j.IsLargest) :
    ∃ τ : SitedFieldEmbedding M L, τ.Surjective ∧ τ.comp j = i := by
  obtain ⟨τ, e⟩ := h.2 M j k.1; obtain ⟨σ, rfl⟩ := k.2 L i h.1
  obtain ⟨G, _, _, _, _, _, ρ, -, fix⟩ := h.1
  obtain ⟨g, q⟩ := ρ.conjugate (τ.comp σ).toPoint (SitedFieldEmbedding.id L).toPoint fun _ _ _ x => by
    obtain ⟨X, -, rfl⟩ := fix.le x; exact congrArg (· X) e.symm
  exact ⟨τ, fun X => ⟨_, (q X).symm⟩, e⟩

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (ρ : Action G L) (f : ρ.Faithful)
include f

theorem theorem_D_unique (β β' : Action (Multiplicative ℝ) L) (agree : ∀ t (ι : Type) [Finite ι] (X : L.Sub ι), ρ.fixed X → β' t X = β t X)
    (c : ∀ {ι : Type} [Finite ι] (t g) (X : L.Sub ι), β t (ρ g X) = ρ g (β t X))
    (c' : ∀ {ι : Type} [Finite ι] (t g) (X : L.Sub ι), β' t (ρ g X) = ρ g (β' t X)) :
    ∃ z : Multiplicative ℝ →* G, Continuous z ∧ z.range ≤ .center G ∧ ∀ {ι : Type} [Finite ι] (t) (X : L.Sub ι), β' t X = β t (ρ (z t) X) := by
  choose z e using fun t => ρ.conjugate (β t).toPoint (β' t).toPoint (agree t)
  simp only [SitedFieldEmbedding.toPoint_apply] at e
  obtain ⟨E, q⟩ := f.galExt
  refine ⟨.mk' z fun s t => f.eq fun ι _ X => (β (s * t)).eq_iff.1 ?_, E.continuous_of fun ι _ X _ => ?_, ?_, fun t => e t⟩
  · rw [← e, β'.mul_apply]; simp only [e, Action.mul_apply, c]
  · exact ((continuous_prod_of_continuous_lipschitzWith (fun p : L.Sub ι × _ => β p.2 p.1) 1 β.continuous fun g => (β g).isometry.lipschitzWith).comp
      ((β'.continuous X).prodMk continuous_inv)).congr (by simp [q, e])
  · rintro _ ⟨t, rfl⟩
    exact Subgroup.mem_center_iff.2 fun g => f.eq fun ι _ X => by simpa [e, ← c, Action.mul_apply] using c' t g X

variable [T2Space G]

theorem theorem_A_quotient {H : Subgroup G} (c : IsClosed (H : Set G)) [H.Normal] : Nonempty (GalExt ρ.fixed (ρ.fixedBy H) (G ⧸ H)) := by
  obtain ⟨E, e⟩ := f.galExt
  obtain ⟨F, E', m, -⟩ := E.quotient (QuotientGroup.mk' H) QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective H)
  obtain rfl : F = ρ.fixedBy H := by ext; simp [m, e]
  exact ⟨E'⟩

theorem theorem_A_normal {H : Subgroup G} (c : IsClosed (H : Set G)) : IsGaloisExt ρ.fixed (ρ.fixedBy H) ↔ H.Normal := by
  refine ⟨fun ⟨_, _, _, _, _, _, ⟨E⟩⟩ => ⟨fun n m g => (ρ.fixing_fixedBy f c).le fun ι _ X x => ?_⟩, fun _ => (theorem_A_quotient ρ f c).some.isGaloisExt⟩
  obtain ⟨a, e⟩ := E.conjugate ((SitedFieldEmbedding.id L).toPartialFieldEmb _) ((ρ g).toPartialFieldEmb _) fun _ _ _ x => ρ.fixed_apply.1 x g
  replace e : ρ g X = E a X := e x
  rw [ρ.mul_apply, ρ.mul_apply, ρ.fixedBy_apply.1 (e ▸ E.mem a x) n m, ρ.inv_apply_apply]

theorem generated_by_lie {F : SubField L} (h : ∀ N (H : Type) [Group H] [MetricSpace H] [IsTopologicalGroup H] [CompactSpace H],
    NoSmallSubgroups H → GalExt ρ.fixed N H → N ≤ F) : F = ⊤ := top_unique fun ι _ X _ => F.closed.of_dist fun ε e0 => by
  obtain ⟨H, _, _, _, -, -, π, lie, c, s, small⟩ := exists_lie G (Metric.tendsto_nhds.1 ((ρ.continuous X).tendsto 1) (ε / 3) (by positivity))
  have := s.compactSpace c
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1 (isClosed_singleton.preimage c).isCompact
  obtain ⟨Y, y, d⟩ := (ρ.restrict π.ker).near_fixed (X := X) (ε := ε / 3) fun g => le_of_lt (by simpa [dist_comm] using small g g.2)
  obtain ⟨E, e⟩ := f.galExt
  obtain ⟨N, E', m, -⟩ := E.quotient π c s
  exact ⟨Y, h N H lie E' (by simpa [m, e] using y), by linarith⟩

variable (rich : ρ.fixed.Rich)
include rich

theorem theorem_A : BijOn (fun H : Subgroup G => ρ.fixedBy H) {H | IsClosed (H : Set G)} {F | ρ.fixed ≤ F} :=
  InvOn.bijOn (f' := ρ.fixing) ⟨fun _ => ρ.fixing_fixedBy f, fun _ => ρ.fixedBy_fixing f rich⟩
    (fun _ _ _ _ _ x => ρ.fixedBy_apply.2 fun g _ => ρ.fixed_apply.1 x g) fun F _ => ρ.isClosed_fixing F

theorem theorem_D {i : SitedFieldEmbedding K L} (fix : ρ.fixed = i.range) (α : Action (Multiplicative ℝ) K) :
    ∃ β : Action (Multiplicative ℝ) L, (∀ {ι : Type} [Finite ι] (t) (X : K.Sub ι), β t (i X) = i (α t X)) ∧
      (∀ {ι : Type} [Finite ι] (t g) (X : L.Sub ι), β t (ρ g X) = ρ g (β t X)) ∧ ∀ t F, ρ.fixed ≤ F → F ≤ F.preimage (β t) :=
  (ρ.exists_flow f rich fix α).imp fun _ ⟨e, c⟩ => ⟨e, c, fun t _ l => ρ.preserves f rich l _ (c t)⟩

theorem krasner (lie : NoSmallSubgroups G) : ∃ δ > 0, ∃ (κ : Type) (_ : Finite κ) (C : L.Sub κ), ρ.fixed C ∧
    ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] (σ τ : SitedFieldEmbedding L Ω) (F : SubField Ω), dist (τ C) (σ C) ≤ δ → ρ.fixed ≤ F.preimage σ → τ.range ≤ F → σ.range ≤ F := by
  obtain ⟨ι, _, B, -, prim⟩ := f.exists_primitive lie
  obtain ⟨V, v, lie⟩ := lie
  rw [((ρ.continuous B).isClosedEmbedding fun g h (e : ρ g B = ρ h B) => mul_inv_eq_one.1 (prim _ (by simp [ρ.mul_apply, e]))).nhds_eq_comap] at v
  obtain ⟨ε, e0, ball⟩ := (Metric.nhds_basis_ball.comap _).mem_iff.1 v
  obtain ⟨δ, d0, κ, _, C, c, near⟩ := ρ.continuous_roots B (half_pos e0)
  refine ⟨δ, d0, κ, ‹_›, C, c, fun σ τ F d l k => ?_⟩
  obtain ⟨g, d⟩ := near σ.toPoint τ.toPoint d
  obtain ⟨H, _, _, _, _, _, ⟨E'⟩⟩ := (ρ.isGalois.hasRoots rich σ l).isGaloisExt ((rich.1.image σ).mono ((SubField.gc _ _ _).2 l))
  obtain ⟨E, q⟩ := f.galExt
  have m {ι : Type} [Finite ι] (X : L.Sub ι) : (F ⊔ σ.range) (σ X) := SubField.sup_right (σ.range_self X)
  obtain ⟨π, -, e⟩ := E.exists_restriction E' ((σ.comp (ρ g)).toPartialFieldEmb ⊤) (fun _ _ X x => by simpa [ρ.fixed_apply.1 x] using l x)
    fun _ _ _ ⟨_, _, e⟩ => e ▸ m _
  simp only [q, SitedFieldEmbedding.toPartialFieldEmb_apply, SitedFieldEmbedding.comp_apply, SitedFieldEmbedding.toPoint_apply] at e d
  obtain rfl := MonoidHom.range_eq_bot_iff.1 <| lie π.range <| range_subset_iff.2 fun h => ball <| by
    have t := k (τ.range_self B)
    have := (E' h).dist_eq (E'.le t) (m (ρ g B))
    rw [E'.fixes h t, e h trivial] at this
    simpa using (dist_triangle_left _ _ (τ B)).trans_lt (add_lt_add (this.trans_lt d) d)
  exact σ.range_le.2 fun _ _ X => E'.fixed_iff.2 ⟨m X, fun h => by simpa using e h (X := ρ g⁻¹ X) trivial⟩

end GaussianFoundations.Galois

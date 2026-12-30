import Gln.GaussianModel.Foundations.CompactLieGroups.Basic
import Gln.GaussianModel.Foundations.CompactLieGroups.RankOne.CentralExtension
import Gln.GaussianModel.Foundations.CompactLieGroups.RankOne.Subgroups
import Gln.GaussianModel.Foundations.CompactLieGroups.RankOne.DimensionThree

namespace GaussianFoundations.Lie
open Topology Function Subgroup
open Set hiding center centralizer mem_center_iff
variable {G H : Type} [Group G] [TopologicalSpace G] [T2Space G] [Group H] [TopologicalSpace H] [T2Space H]

theorem isQuaternionic_iff : IsQuaternionic G ↔ ∃ f : S3 →* G, Continuous f ∧ Surjective f := by
  refine ⟨?_, fun ⟨f, c, s⟩ => ?_⟩
  · rintro (h | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩)
    · exact ⟨1, continuous_const, surjective_to_subsingleton _⟩
    · exact ⟨e.symm.toMonoidHom.comp rot, e.symm.continuous.comp continuous_rot, e.symm.surjective.comp rot_surjective⟩
    · have e := S3.equivSU2.trans e.symm
      exact ⟨e, e.continuous, e.surjective⟩
  by_cases t : f.ker = ⊤
  · exact .inl (subsingleton_of_forall_eq 1 (s.forall.2 fun _ => t.ge trivial))
  have n (q) (h : f q = 1) := S3.normal f.ker t h
  by_cases h : f (-1) = 1
  · exact .inr <| .inl <| equiv_of_same_ker f c s rot continuous_rot rot_surjective fun q => by grind [rot_eq_one]
  · exact .inr <| .inr <| equiv_of_same_ker f c s S3.equivSU2.toMonoidHom S3.equivSU2.continuous S3.equivSU2.surjective fun q =>
      .trans (by grind) S3.equivSU2.toMulEquiv.map_eq_one_iff.symm

theorem IsQuaternionic.of_surjective (h : IsQuaternionic G) (p : G →* H) (c : Continuous p) (s : Surjective p) : IsQuaternionic H :=
  have ⟨f, k, t⟩ := isQuaternionic_iff.1 h
  isQuaternionic_iff.2 ⟨p.comp f, c.comp k, s.comp t⟩

theorem IsQuaternionic.bijective (h : IsQuaternionic G) (p : G →* SU2) (c : Continuous p) {g} (n : p g ≠ 1) : Bijective p := by
  obtain ⟨f, k, s⟩ := isQuaternionic_iff.1 h
  obtain ⟨q, rfl⟩ := s g
  have e := S3.equivSU2.symm
  have b : Bijective (p ∘ f) := (e.bijective.of_comp_iff' _).1 <|
    S3.bijective (e.toMonoidHom.comp (p.comp f)) (e.continuous.comp (c.comp k)) fun h => n (by simpa using congr($h q))
  exact ⟨b.1.of_comp_right s, b.2.of_comp⟩

theorem IsQuaternionic.injective (h : IsQuaternionic G) (p : G →* SU2) (c : Continuous p) (s : Surjective p) : Injective p :=
  have ⟨g, e⟩ := s (S3.equivSU2 S3.I)
  (h.bijective p c (g := g) (by simp [e, S3.ext_iff])).1

variable [IsTopologicalGroup G] [CompactSpace G]

theorem SU2.finite_or_surjective (p : G →* SU2) (c : Continuous p) (i : Injective p) (h : IsQuaternionic (connectedComponentOfOne G)) :
    Finite G ∨ Surjective p := by
  refine or_iff_not_imp_right.2 fun n => ?_
  have := IsLie.of_injective p c i
  have one (g : connectedComponentOfOne G) : p g = 1 := by_contra fun e =>
    n (.of_comp (h.bijective (p.comp (Subgroup.subtype _)) (c.comp continuous_subtype_val) e).2)
  have : DiscreteTopology G := discreteTopology_of_isOpen_singleton_one <| isOpen_of_Exp_mem (S := ⊥) fun X =>
    (map_eq_one_iff p i).1 (one ⟨_, (isPreconnected_range continuous_Exp).subset_connectedComponent ⟨0, Exp_zero⟩ ⟨X, rfl⟩⟩)
  exact finite_of_compact_of_discrete

theorem SU2.finite_or_eq_top {K : Subgroup SU2} (c : IsClosed (K : Set SU2)) (h : IsQuaternionic (connectedComponentOfOne K)) : Finite K ∨ K = ⊤ :=
  have : CompactSpace K := isCompact_iff_compactSpace.1 c.isCompact
  (finite_or_surjective K.subtype continuous_subtype_val Subtype.val_injective h).imp_right fun s => K.range_subtype ▸ MonoidHom.range_eq_top.2 s

theorem commutator_isQuaternionic (h : Subsingleton (G ⧸ center G) ∨ Nonempty (G ⧸ center G ≃ₜ* SpecialOrthogonalThree)) :
    IsClosed (commutator G : Set G) ∧ IsQuaternionic (commutator G) := by
  obtain h | ⟨⟨e⟩⟩ := h
  · rw [(commutator_eq_bot_iff_center_eq_top G).2 (QuotientGroup.subgroup_eq_top_of_subsingleton _ h)]
    exact ⟨isClosed_singleton, .inl inferInstance⟩
  obtain ⟨f, c, -, h⟩ := SpecialOrthogonalThree.exists_lift (e.toMonoidHom.comp (QuotientGroup.mk' _)) (e.continuous.comp QuotientGroup.continuous_mk)
    (e.surjective.comp QuotientGroup.mk_surjective) fun g h => (QuotientGroup.eq_one_iff g).1 (e.toMulEquiv.map_eq_one_iff.1 h)
  exact h ▸ ⟨(isCompact_range c).isClosed, isQuaternionic_iff.2 ⟨f.rangeRestrict, c.subtype_mk _, f.rangeRestrict_surjective⟩⟩

theorem commutator_eq_top_of_no_circle [ConnectedSpace G] (c : IsClosed (commutator G : Set G))
    (n : ∀ χ : G →* Circle, Continuous χ → ¬Surjective χ) : commutator G = ⊤ := eq_top_iff.2 fun g _ => by_contra fun h => by
  let : CommGroup (G ⧸ commutator G) := { mul_comm := mul_comm (G := Abelianization G) }
  obtain ⟨χ, h⟩ := HeckeCharacters₂.exists_char (a := (g : G ⧸ commutator G)) (mt (QuotientGroup.eq_one_iff g).1 h)
  have k := χ.continuous.comp QuotientGroup.continuous_mk
  exact n (χ.toMonoidHom.comp (QuotientGroup.mk' _)) k (char_surjective _ k h)

theorem isQuaternionic_of_no_circle [ConnectedSpace G] (h : Subsingleton (G ⧸ center G) ∨ Nonempty (G ⧸ center G ≃ₜ* SpecialOrthogonalThree))
    (n : ∀ χ : G →* Circle, Continuous χ → ¬Surjective χ) : IsQuaternionic G :=
  have ⟨c, q⟩ := commutator_isQuaternionic h
  q.of_surjective (Subgroup.subtype _) continuous_subtype_val fun g => ⟨⟨g, (commutator_eq_top_of_no_circle c n).ge trivial⟩, rfl⟩

variable [IsLie G]

theorem rank_one [ConnectedSpace G] (z : center G = ⊥) (h : ∀ X Y : Alg G, ⁅X, Y⁆ = 0 → X ≠ 0 → ∃ c : ℝ, Y = c • X) :
    Subsingleton G ∨ Nonempty (G ≃ₜ* SpecialOrthogonalThree) := by
  have one {g : G} (h : ∀ X, Commute (Exp X) g) : g = 1 := z.le <| mem_center_iff.2 fun a => mem_centralizer_singleton_iff.1 <|
    (eq_top_of_Exp_mem fun X => mem_centralizer_singleton_iff.2 (h X)).ge trivial
  by_cases! n : ∀ X Y : Alg G, ⁅X, Y⁆ = 0
  · exact .inl (subsingleton_of_forall_eq 1 fun _ => (eq_top_of_Exp_mem (S := ⊥) fun Y => one fun X => commute_Exp (n X Y)).ge trivial)
  obtain ⟨_, _, n⟩ := n
  have b := (stdOrthonormalBasis ℝ (Alg G)).reindex (finCongr (finrank_eq_three h n))
  let T := LinearMap.toMatrixOrthonormal b
  let M : G →* Matrix (Fin 3) (Fin 3) ℝ := T.toMulEquiv.toMonoidHom.comp (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp Ad)
  have e (g i j) : M g i j = inner ℝ (b i) (Ad g (b j)) := LinearMap.toMatrixOrthonormal_apply_apply ..
  have c : Continuous M := continuous_matrix fun i j => by simp only [e]; fun_prop
  have u (g) : M g * star (M g) = 1 := by
    rw [← M.map_one, ← mul_inv_cancel g, M.map_mul]; congr 1; ext i j
    rw [e, ← inner_Ad g, Ad_Ad_inv, real_inner_comm, ← e]; rfl
  have d (g) : (M g).det = 1 := isPreconnected_univ.eq_of_sq_eq c.matrix_det.continuousOn continuousOn_const
    (fun g _ => by simpa [sq, Matrix.star_eq_conjTranspose] using congr($(u g).det)) (fun _ => one_ne_zero) (mem_univ 1) (by simp) (mem_univ g)
  let f : G →* SpecialOrthogonalThree := M.codRestrict _ fun g => ⟨Matrix.mem_unitaryGroup_iff.2 (u g), d g⟩
  have c : Continuous f := c.subtype_mk _
  have i : Injective f := (injective_iff_map_eq_one f).2 fun g h => one fun X => by
    have : Ad g X = X := congr($(T.toMulEquiv.map_eq_one_iff.1 congr($h.1)) X)
    exact eq_mul_inv_iff_mul_eq.1 (by rw [← Exp_Ad, this])
  obtain s | h := SpecialOrthogonalThree.eq_top_or_commute (K := f.range) (isCompact_range c).isClosed (isPreconnected_range c)
  · exact .inr (equiv_of_same_ker (.id G) continuous_id surjective_id f c (f.range_eq_top.1 s) fun g => (map_eq_one_iff f i).symm)
  · exact .inl (subsingleton_of_forall_eq 1 fun g => one fun X => (h _ ⟨_, rfl⟩ _ ⟨_, rfl⟩).of_map i)

theorem isOpen_sup_centralizer {K : Subgroup G} (c : IsClosed (K : Set G)) :
    IsOpen ((K ⊔ centralizer K).subgroupOf (normalizer K) : Set (normalizer (K : Set G))) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 c.isCompact
  let E := embedded K
  refine isOpen_of_mem_nhds _ (g := 1) ?_
  filter_upwards [E.trace.eventually_inner E.ρ E.cont E.unit (fun z => (K.normalizerMonoidHom z).toMonoidHom)
    (.subtype_mk (f := fun p : normalizer (K : Set G) × K => p.1.1 * p.2.1 * p.1.1⁻¹) (by fun_prop) _) (o := 1) (by simp)] with z ⟨a, h⟩
  refine mem_subgroupOf.2 ((Subgroup.mul_mem_cancel_left _ (mem_sup_left a.2)).1 (mem_sup_right fun x m => ?_))
  have : z.1 * x * z.1⁻¹ = a.1⁻¹ * x * a := congr($(E.inj (h ⟨x, m⟩)).1)
  simpa [mul_assoc] using congr(a.1 * $this.symm * z.1)

theorem finiteIndex_sup_centralizer {K : Subgroup G} (c : IsClosed (K : Set G)) : ((K ⊔ centralizer K).subgroupOf (normalizer K)).FiniteIndex := by
  have e : (normalizer (K : Set G) : Set G) = ⋂ k ∈ K, (fun g => g * k * g⁻¹) ⁻¹' K ∩ (fun g => g⁻¹ * k * g) ⁻¹' K := Set.ext fun g =>
    ⟨fun h => mem_iInter₂.2 fun k m => ⟨(mem_normalizer_iff.1 h k).1 m, (mem_normalizer_iff''.1 h k).1 m⟩,
      fun h k => ⟨fun m => (mem_iInter₂.1 h k m).1, fun m => by simpa [mul_assoc] using (mem_iInter₂.1 h _ m).2⟩⟩
  have : IsClosed (normalizer (K : Set G) : Set G) := e ▸ isClosed_biInter fun k _ => (c.preimage (by fun_prop)).inter (c.preimage (by fun_prop))
  have : CompactSpace (normalizer (K : Set G)) := isCompact_iff_compactSpace.1 this.isCompact
  have := quotient_finite_of_isOpen _ (isOpen_sup_centralizer c)
  exact finiteIndex_of_finite_quotient

end GaussianFoundations.Lie

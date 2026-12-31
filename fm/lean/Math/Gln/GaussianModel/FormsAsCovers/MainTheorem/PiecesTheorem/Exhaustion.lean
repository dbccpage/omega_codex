import Gln.GaussianModel.Foundations.CompactLieGroups.SubgroupChains
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Smith.BalancedBoxes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.WholeProfile

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Labels Filter Topology Powers Closed MeasureTheory
open Grand (Arith thetaCode HasField Fld)
open Grand.Volume (Exact)
open FormsAsCovers.Close (flow Recurrence)
open GaussianFoundations.Ideles (DegOne)

theorem eventually_image {G K : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [Lie.IsLie K]
    (π : G →* K) (c : Continuous π) {S : ℕ → Subgroup G} (closed : ∀ i, IsClosed (S i : Set G)) (nested : ∀ i, ∀ᶠ j in atTop, S j ≤ S i) :
    ∀ᶠ j in atTop, ∀ g ∈ S j, ∃ h, π h = π g ∧ ∀ i, h ∈ S i := by
  have image i : IsClosed ((S i).map π : Set K) := ((closed i).isCompact.image c).isClosed
  obtain ⟨_, ⟨i, rfl⟩, least⟩ := Lie.wellFounded_closed.has_min (.range fun i => (S i).map π) (Set.range_nonempty _)
  filter_upwards [nested i] with j le g m
  have k i := (isClosed_eq c (continuous_const (y := π g))).inter (closed i)
  refine (IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ (fun a b => ((nested a).and (nested b)).exists.imp fun _ =>
    .imp (Set.inter_subset_inter_right _ ·) (Set.inter_subset_inter_right _ ·)) (fun a => ?_) (k · |>.isCompact) k).imp fun _ m =>
    ⟨(Set.mem_iInter.1 m 0).1, (Set.mem_iInter.1 m · |>.2)⟩
  obtain ⟨b, p, q⟩ := ((nested a).and (nested i)).exists
  obtain ⟨h, n, e⟩ := ((Subgroup.map_mono q).eq_of_not_lt fun l => least _ ⟨b, rfl⟩ ⟨image b, image i, l⟩).ge ⟨g, le m, rfl⟩
  exact ⟨h, e, p n⟩

section
variable {B : Ground} {J : Type} [Countable J] {𝒮 : Ultrafilter J} {A : B.Tame 𝒮} [A.IsNormal] {V : Tuple A} {C : ℝ} {c : B.Cell 𝒮}

theorem Ground.Cell.IsPower.twist (g : B.G) : c.IsPower → (c.twist fun _ => g).IsPower
  | ⟨K, k, 𝒱, π, c₀, e, h⟩ => ⟨K, k, 𝒱, π, c₀.twist fun _ => g, e, fun m => (h m).imp fun _ h a => h (B.conj (fun _ => g) a)⟩

theorem Tuple.Test.val_conj_le (t : V.Test C) (s : B.SplitsAt 𝒮) (pos : 0 ≤ C) {X} (x : V.IsSub X) {γ : J → B.G} (mem : ∀ j, γ j ∈ V.group) :
    t.val c (A.conj γ X) ≤ t.val (c.twist γ) X + 2 * C * V.irr X := by
  obtain ⟨_, x⟩ := x
  obtain ⟨_, a, e, k, -⟩ := x.exists_kernel Set.countable_empty (by simp)
  have := t.val_twist s pos (Ground.Tame.IsNormal.out (A := A)) s 𝒮.map_id c mem k (x' := up (A.conj γ) a) ⟨_, A.conj_ker .. ▸ k.isSubOn.conj mem⟩
  obtain ⟨b, rep⟩ := UltraPower.mk_surjective 𝒮 (A.ι a)
  simp only [← A.conj_ker, e, (Tuple.alike_conj mem _).irr, A.ι_conj, ← rep, Ground.move_mk, Pi.one_apply, B.act_one, id, sub_self, norm_zero] at this
  change t.val c _ ≤ t.val (c.twist γ) _ + _ + _ at this
  linarith

end

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n))] [Graph.IsGauss (Fld n)] {Z : GaussianFoundations.Flow}
  {W : Integers.Cover (thetaCode L) Z} {Λ : LanglandsGroupTheory.Labels W (Fld n)} {Fr : DegOne (Fld n) → flow Λ} {L' Ω : Lin} [World L'] [GaussianFoundations.Sheaves L'] [Places L'] [Tensor Ω] [Complete Ω]
  [Products Ω] {R : Realisation (absolute L) L'} {k : SubField Ω} [Exact k] {σ : SitedFieldEmbedding (CoverField.closure L).Sq Ω} (H : ContainsCurveConstants R k σ) (p : Weight Λ)

namespace Weight

instance (D) : CompactSpace (p.group H D) := isCompact_iff_compactSpace.1 (p.isClosed_group H).isCompact

theorem isAtomless (U) : (H.banded p.zone).IsAtomless U := fun ε pos => by
  obtain ⟨D, le⟩ := p.continuous_lifted.bounded_above_of_compact_support p.zone.profile.3
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt pos (2 * D)
  refine ⟨⟨fun σ => (Weil L).pos σ.1 / δ, ((Weil L).continuous_pos.comp continuous_subtype_val).div_const _⟩, fun g _ σ =>
    congrArg (· / δ) ((show ∀ u, (Weil L).pos (p.zone.π true g * u * (p.zone.π false g)⁻¹) = (Weil L).pos u by simp [p.zone.flat]) σ.1), fun x => ?_⟩
  have meas := (Metric.isClosed_closedBall (x := δ * x) (ε := δ)).measurableSet
  have m := (Weil L).continuous_pos.measurable meas
  have z := (norm_nonneg _).trans (le 1)
  refine ENNReal.toReal_le_of_le_ofReal pos.le ((measure_mono (t := (·.1) ⁻¹' ((Weil L).pos ⁻¹' Metric.closedBall (δ * x) δ)) fun σ (h : |_ / δ - x| ≤ 1) => by
    rwa [div_sub' d.ne', abs_div, abs_of_pos d, div_le_one d] at h).trans ((p.zone.embedding.map_apply p.zone.μ _).ge.trans ?_))
  grw [p.zone.map_μ, withDensity_apply _ m, lintegral_mono fun u => ENNReal.ofReal_le_ofReal (le_of_abs_le (le u) : p.zone.ψ u ≤ D), setLIntegral_const,
    (Weil L).volume_preimage_pos meas, Real.volume_closedBall, ← ENNReal.ofReal_mul z]
  gcongr; linarith

theorem exists_small (abs : LanglandsGroupTheory.IsAbsolute W) {U} (near : U ∈ 𝓝 (1 : p.symmetries)) : ∃ D : LieCover Λ, ↑(p.group H D) ⊆ U := by
  let f (g : p.symmetries) := ((toCover W).hom g.1.1, (toCover W).hom g.1.2)
  have inj (u : (Weil L).ker) (e : (toCover W).hom u = 1) : u = 1 := Subtype.ext <| (absolute L).faithful _ (by simpa using u.2) fun _ _ X m => by
    replace m : W.field X := IsClosure.le abs (absolute L).galExt.isGaloisExt m
    rw [act_toCover _ m, e, W.act.one_apply m]
  obtain ⟨V, v, sub⟩ := mem_prod_self_iff.1 <| nhds_prod_eq (x := (1 : Z)) (y := (1 : Z)) ▸ ((isOpen_interior (s := U)).isClosed_compl.isCompact.image (f := f)
    (by fun_prop)).isClosed.compl_mem_nhds (x := (1, 1)) fun ⟨g, n, e⟩ =>
    n ((Subtype.ext (Prod.ext (inj _ congr($e.1)) (inj _ congr($e.2))) : g = 1) ▸ mem_interior_iff_mem_nhds.2 near)
  obtain ⟨V', w, all⟩ := LieCover.exists_nhds Λ
  obtain ⟨Y, q, lie, small⟩ := Integers.exists_lie_hom (inter_mem v w)
  refine (all q lie (small · · |>.2)).imp fun D e g m => interior_subset (by_contra fun n => ?_)
  have each b : (toCover W).hom (cond b g.1.1 g.1.2).1 ∈ V := let ⟨z, k, one⟩ := (p.mem_group H).1 m b; k ▸ (small _ ((e z).1 one)).1
  exact sub (a := f g) ⟨each true, each false⟩ ⟨g, n, rfl⟩

theorem eventually_deep {F : ℕ → LieCover Λ} (nested : ∀ i, ∀ᶠ j in atTop, F i ≤ F j) (D : LieCover Λ) :
    ∀ᶠ j in atTop, ∀ g ∈ p.group H (F j), ∃ h, h⁻¹ * g ∈ p.group H D ∧ ∀ i, h ∈ p.group H (F i) := by
  obtain ⟨f, r, e, mem⟩ := D.exists_restricts
  have : Lie.IsLie D.Y.ker := ⟨Integers.lie_iff.1 D.lie⟩
  let π : (Weil L).ker →* D.Y.ker := ((f.1.comp (toCover W).hom.1).comp (Weil L).ker.subtype).codRestrict _ fun u =>
    have : D.Y.pos (f ((toCover W).hom u)) = 0 := by simpa [r.3, (toCover W).3] using u.2
    by simpa
  have c : Continuous π := (f.2.comp ((toCover W).hom.2.comp continuous_subtype_val)).subtype_mk _
  filter_upwards [eventually_image ((π.prodMap π).comp p.symmetries.subtype) ((c.prodMap c).comp continuous_subtype_val) (S := fun j => p.group H (F j)) (fun _ => p.isClosed_group H)
    fun i => (nested i).mono fun _ => p.group_anti H] with j h g m
  refine (h g m).imp fun h => .imp_left fun k => (p.mem_group H).2 ?_
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul] at k
  have key u (one : π u = 1) : D.Fixed u := have one : f ((toCover W).hom u) = 1 := congr($one.1); ⟨⟨_, (mem _).1 (one ▸ one_mem _)⟩, rfl, Subtype.ext ((e _).trans one)⟩
  exact Bool.rec (key _ congr($k.2)) (key _ congr($k.1))

variable [Wild k] {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared} {J : Type} [Countable J] {𝒮 : Ultrafilter J} {C : ℝ}
  {A : ((H.banded p.zone).ground count apart).Tame 𝒮} [A.IsNormal]

variable (Fr) in
def Solved (h : Recurrence (Fld n)) {V : Tuple A} (t : V.Test C) (δ : ℝ) (X : A.L.Sub Unit) : Prop := ∀ c c' : Ground.Cell _ 𝒮, c.IsPower → c'.IsPower →
  (∀ (D : LieCover Λ) g, h.Holds (D.q ∘ Fr) g → ∀ (u : ℝ → ℝ) m, letI f σ := u (GaussianFoundations.Flow.pos _ (D.q (p.graph σ))) * g (D.q (p.graph σ))
    integral ((H.banded p.zone).length (c'.slow m)) f = integral ((H.banded p.zone).length (c.slow m)) f) → t.val c' X ≤ t.val c X + C * V.irr X + δ

theorem exhaust (abs : LanglandsGroupTheory.IsAbsolute W) {h : Recurrence (Fld n)} {F : ℕ → LieCover Λ}
    (solutions : ∀ (D : LieCover Λ) f, h.Holds (D.q ∘ Fr) f → ∃ (j : ℕ) (g : _ → ℝ), f ∘ D.q = g ∘ (F j).q) (s : ((H.banded p.zone).ground count apart).SplitsAt 𝒮) (pos : 0 ≤ C)
    {V : ℕ → Tuple A} {E : ∀ j, Frame (V j)} {t : ∀ j, (V j).Test C} {δ} (group : ∀ j, IsClosed (V j).group.carrier ∧ ∀ i, (V j).group ≤ p.group H (F i))
    (solved : ∀ j D Y, (V j).IsSub ((E j).j Y) → A.Fixes (p.group H D ⊓ (V j).group) ((E j).j Y) → p.Solved Fr H h (t j) δ ((E j).j Y)) : Exhaust E t δ := fun U near => by
  obtain ⟨D, small⟩ := p.exists_small H abs near
  refine .of_forall fun j => ⟨p.group H D ⊓ (V j).group, inf_le_right, (p.isClosed_group H).inter (group j).1, fun _ m => small m.1, fun c pow Y sub fixed g m => ?_⟩
  have le := solved j D Y sub fixed c _ pow (pow.twist g) fun D f holds v l => by
    obtain ⟨i, f', e⟩ := solutions D f holds
    simp only [show ∀ z, (flow D.labels).pos (D.q z) = (flow (F i).labels).pos ((F i).q z) from fun z => (D.onto.3 z).trans ((F i).onto.3 z).symm,
      show ∀ z, f (D.q z) = f' ((F i).q z) from congrFun e]
    rw [Banded.integral_twist c tendsto_const_nhds]; simp only [p.graph_smul H ((p.group H (F i)).inv_mem ((group j).2 i m))]
  linarith [(t j).val_conj_le (c := c) s pos sub (γ := fun _ => g) fun _ => m]

end Weight
end FormsAsCovers.Summit.Prime

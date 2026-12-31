import Gln.GaussianModel.Foundations.Galois.SplittingField
import Gln.GaussianModel.Foundations.Galois.NormalBasis.Main

noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology Set MeasureTheory
variable {L Ω : Lin} [Tensor L] [Tensor Ω] {ι : Type} [Finite ι] {K N : SubField L} {F M : SubField Ω} {X : L.Sub ι}
  {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

def SubField.HasRoots (F M : SubField Ω) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄, M X → ∃ R, F.IsRoots R ∧ X ∈ R ∧ ∀ Y ∈ R, M Y

theorem GalExt.eq (E : GalExt K N G) {g h} (e : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), N X → E g X = E h X) : g = h :=
  E.faithful_action.eq fun ι _ X => N.incl.eq_iff.1 (by simp [e])

theorem GalExt.fixes (E : GalExt K N G) (g) (x : K X) : E g X = X := (E.fixed_iff.1 x).2 g

theorem GalExt.continuous_of [CompactSpace G] (E : GalExt K N G) {T : Type*} [TopologicalSpace T] {f : T → G}
    (h : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), N X → Continuous fun t => E (f t) X) : Continuous f :=
  ((continuous_pi fun p : {p : BundledSubspace L // N p.val} => E.continuous p.2).isClosedEmbedding fun _ _ e =>
    E.eq fun _ _ X x => congrFun e ⟨⟨X⟩, x⟩).continuous_iff.2 (continuous_pi fun p => h _ _ p.2)

variable [Complete Ω]

theorem isGaloisExt_iSup (pack : F.HasPackings) {I : Sort*} {M : I → SubField Ω} (h : ∀ i, F.HasRoots (M i)) : IsGaloisExt F (F ⊔ ⨆ i, M i) :=
  SubField.Splits.isGaloisExt ⟨le_sup_left, fun _ l k => sup_le l (iSup_le fun i _ _ _ x =>
    let ⟨_, r, m, all⟩ := h i x; k r (fun Y y => SubField.sup_right (SubField.mem_iSup i (all Y y))) _ m)⟩ pack

theorem SubField.HasRoots.isGaloisExt (h : F.HasRoots M) (pack : F.HasPackings) : IsGaloisExt F (F ⊔ M) := by
  simpa using isGaloisExt_iSup pack fun _ : Unit => h

variable [Complete L] [IsTopologicalGroup G] [CompactSpace G]

theorem Action.isRoots (ρ : Action G L) (rich : ρ.fixed.Rich) (X : L.Sub ι) : ρ.fixed.IsRoots (range (ρ · X)) := by
  obtain ⟨F, H, _, _, _, _, _, _, π, ρ', x, l, -, s, f, fix, e⟩ := ρ.exists_small X
  obtain ⟨X, rfl⟩ := F.exists_incl x
  obtain ⟨R, c, o⟩ := exists_on X
  borelize H
  replace l := l.trans F.range_incl.ge
  obtain ⟨u, n⟩ := ρ'.exists_normal f (fix ▸ rich.preimage l)
  obtain ⟨S, cS, o'⟩ := u.exists_on
  obtain ⟨g, d⟩ := Site.exists_disjoint cS c
  replace o := On.compl o d.symm
  have : u.law.IsMulRightInvariant := ⟨fun h => by simpa using congrArg Label.law (n.image_eq h⁻¹).symm⟩
  have : u.law.inv.IsOpenPosMeasure := isOpenPosMeasure_of_mulLeftInvariant_of_compact univ isCompact_univ (by simp)
  have full : u.law.IsOpenPosMeasure := u.law.inv_inv ▸ inferInstance
  have r : ρ'.fixed.IsRoots (range (ρ' · X)) := ⟨⟨u.image (perm g), full⟩, _, ρ'.continuous X, by simp,
    .of_hasIntegral (o'.copy g) (fun h => (ρ' h).on o) (Label.hasIntegral_of_continuous (ρ'.continuous X) (o'.copy g) fun h => (ρ' h).on o)
      ((n.copy g).fixed_integral (o'.copy g) o), rfl⟩
  have := r.image F.incl
  rw [fix, SubField.image_preimage l, ← range_comp, ← s.range_comp] at this
  simpa only [Function.comp_def, e] using this

theorem SubField.IsGalois.hasRoots (h : K.IsGalois) (rich : K.Rich) (σ : SitedFieldEmbedding L Ω) (l : K ≤ F.preimage σ) : F.HasRoots σ.range := by
  obtain ⟨G, _, _, _, _, _, ρ, -, rfl⟩ := h
  rintro ι _ _ ⟨X, -, rfl⟩
  exact ⟨_, ((ρ.isRoots rich X).image σ).mono ((gc σ _ _).2 l), ⟨X, ⟨1, by simp⟩, rfl⟩, by simp⟩

namespace IsGaloisExt
variable (h : IsGaloisExt K N) (rich : K.Rich)
include h rich

theorem hasRoots (σ : PartialFieldEmb N Ω) (l : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), K X → F (σ X)) : F.HasRoots σ.range := by
  convert (isGaloisExt_iff.1 h).2.hasRoots (F := F) (rich.preimage (h.le.trans N.range_incl.ge)) σ.toSitedFieldEmbedding fun ι _ X => l ι _
  ext; exact ⟨fun ⟨X, x, e⟩ => ⟨N.toLin X, by simpa [x] using e⟩, fun ⟨X, _, e⟩ => ⟨_, N.incl_mem X, e⟩⟩

theorem hasRoots_self {F : SubField L} (l : K ≤ F) : F.HasRoots N := by
  convert h.hasRoots rich ((SitedFieldEmbedding.id L).toPartialFieldEmb N) fun _ _ _ x => l x
  ext; simp [PartialFieldEmb.range_apply]

theorem enlarge {F : SubField L} (l : K ≤ F) : IsGaloisExt F (F ⊔ N) := (h.hasRoots_self rich l).isGaloisExt (rich.1.mono l)

theorem of_le {F : SubField L} (l : K ≤ F) (k : F ≤ N) : IsGaloisExt F N := sup_eq_right.2 k ▸ h.enlarge rich l

theorem sup {N' : SubField L} (k : IsGaloisExt K N') : IsGaloisExt K (N ⊔ N') := by
  simpa [iSup_bool_eq, ← sup_assoc, h.le] using isGaloisExt_iSup (M := fun b => cond b N N') rich.1
    (Bool.forall_bool.2 ⟨k.hasRoots_self rich le_rfl, h.hasRoots_self rich le_rfl⟩)

omit rich in
theorem swaps {k : SubField L} (l : k ≤ K) (s : k.Swaps K) : k.Swaps N := by
  obtain ⟨le, G, _, _, _, _, _, ρ, -, e⟩ := isGaloisExt_iff.1 h
  replace le := le.trans N.range_incl.ge
  have := (ρ.swaps (k := k.preimage N.incl) (e ▸ (SubField.gc _).monotone_u l)
    (.of_image N.incl (by rwa [e, SubField.image_preimage le, SubField.image_preimage (l.trans le)]))).image N.incl
  rwa [SubField.image_preimage (l.trans le), ← SitedFieldEmbedding.range, N.range_incl] at this

theorem rich_of_intermediate {F : SubField L} (l : K ≤ F) (k : F ≤ N) : F.Rich := ⟨rich.1.mono l, (h.swaps le_rfl rich.2).mono l k⟩

end IsGaloisExt

theorem isGaloisExt_iff_splits (rich : K.Rich) : IsGaloisExt K N ↔ K.Splits N :=
  ⟨fun h => ⟨h.le, fun _ _ k _ _ _ x => let ⟨_, r, m, all⟩ := h.hasRoots_self rich le_rfl x; k r all _ m⟩, (·.isGaloisExt rich.1)⟩

theorem Action.fixing_fixedBy (ρ : Action G L) (f : ρ.Faithful) {H : Subgroup G} (c : IsClosed (H : Set G)) : ρ.fixing (ρ.fixedBy H) = H := by
  refine le_antisymm (fun g m => ?_) fun g m _ _ _ x => ρ.fixedBy_apply.1 x g m
  have : CompactSpace H := isCompact_iff_compactSpace.1 c.isCompact
  obtain ⟨h, e⟩ := (ρ.restrict H).conjugate (SitedFieldEmbedding.id L).toPoint (ρ g).toPoint fun _ _ _ x => m ((ρ.fixed_restrict H).le x)
  exact f.eq (g := g) (k := h) (fun _ _ X => e X) ▸ h.2

namespace GalExt
variable (E : GalExt K N G)

theorem subgroup {H : Subgroup G} {g : G} (c : IsClosed (H : Set G))
    (h : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), N X → (∀ h ∈ H, E h X = X) → E g X = X) : g ∈ H :=
  (E.action.fixing_fixedBy E.faithful_action c).le fun ι _ X x => by
    simpa [← incl_action] using h ι _ (N.incl_mem X) (by simpa [← incl_action] using x)

theorem exists_restriction (E' : GalExt F M H) (σ : PartialFieldEmb N Ω) (l : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), K X → F (σ X)) (k : σ.range ≤ M) :
    ∃ f : H →* G, Continuous f ∧ ∀ {ι : Type} [Finite ι] (h) {X : L.Sub ι}, N X → E' h (σ X) = σ (E (f h) X) := by
  have m ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄ (x : N X) : M (σ X) := k ⟨X, x, rfl⟩
  choose f e using fun h => E.conjugate σ ((E' h).comp σ m) fun ι _ X x => E'.fixes h (l ι X x)
  simp only [PartialFieldEmb.comp_apply] at e
  refine ⟨.mk' f fun g h => E.eq fun ι _ X x => (σ.eq_iff (E.mem _ x) (E.mem _ x)).1 ?_, E.continuous_of fun ι _ X x => ?_, fun h _ x => e h x⟩
  · rw [← e _ x, E'.mul_apply _ _ (m x), e _ x, e _ (E.mem _ x), E.mul_apply _ _ x]
  · exact continuous_iff_continuousAt.2 fun h => (σ.tendsto_iff (.of_forall fun _ => E.mem _ x) (E.mem _ x)).1
      (((E'.continuous (m x)).congr fun h => e h x).tendsto h)

theorem exists_onto [CompactSpace H] [T2Space G] (E' : GalExt F M H) (σ : PartialFieldEmb N Ω)
    (l : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), N X → (K X ↔ F (σ X))) (k : σ.range ≤ M) :
    ∃ f : H →* G, Continuous f ∧ Function.Surjective f ∧ ∀ {ι : Type} [Finite ι] (h) {X : L.Sub ι}, N X → E' h (σ X) = σ (E (f h) X) :=
  (E.exists_restriction E' σ (fun ι _ X x => (l ι X (E.le x)).1 x) k).imp fun f ⟨c, e⟩ => ⟨c, fun g =>
    E.subgroup (H := f.range) (isCompact_range c).isClosed fun ι _ X x i =>
      E.fixes g ((l ι X x).2 (E'.fixed_iff.2 ⟨k ⟨X, x, rfl⟩, fun h => by rw [e h x, i _ ⟨h, rfl⟩]⟩)), e⟩

theorem quotient [T2Space H] (π : G →* H) (c : Continuous π) (s : Function.Surjective π) :
    ∃ (F : SubField L) (E' : GalExt K F H), (∀ {ι : Type} [Finite ι] {X : L.Sub ι}, F X ↔ N X ∧ ∀ g, π g = 1 → E g X = X) ∧
      ∀ {ι : Type} [Finite ι] (g) {X : L.Sub ι}, F X → E' (π g) X = E g X := by
  let F := E.action.fixedBy π.ker
  obtain ⟨ρ₁, e₁⟩ := E.action.exists_induced F.incl fun g _ _ X => F.range_incl.ge <| E.action.fixedBy_apply.2 fun n (h : π n = 1) => by
    simpa [Action.mul_apply] using congrArg (E.action g ·) (E.action.fixedBy_apply.1 (F.incl_mem X) (g * n * g⁻¹) (by simp [h]))
  obtain ⟨ρ, e⟩ := ρ₁.exists_descend π c s fun g m _ _ X _ => F.incl.eq_iff.1 ((e₁ g X).trans (E.action.fixedBy_apply.1 (F.incl_mem X) g m))
  have mem {ι : Type} [Finite ι] {X : L.Sub ι} : (N.incl.comp F.incl).range X ↔ N X ∧ ∀ g, π g = 1 → E g X = X := by
    refine ⟨fun ⟨Y, _, q⟩ => q ▸ by simpa [← incl_action, F] using F.incl_mem Y, fun ⟨x, h⟩ => ?_⟩
    obtain ⟨X, rfl⟩ := N.exists_incl x
    simpa using F.exists_incl (X := X) (by simpa [← incl_action, F] using h)
  obtain ⟨E', q⟩ := ρ.exists_galExt (F := K) (s.forall.2 fun g h =>
    (E.action.fixing_fixedBy E.faithful_action (H := π.ker) (isClosed_singleton.preimage c)).le fun ι _ X x => by
      obtain ⟨X, rfl⟩ := F.exists_incl x; rw [← e₁, ← e, h]) (N.incl.comp F.incl) (by
    have key {ι : Type} [Finite ι] (X : F.lin.Sub ι) : K (N.incl (F.incl X)) ↔ ρ.fixed X := by simp [E.fixed_iff, ← incl_action, ← e₁, s.forall, e]
    ext; exact ⟨fun ⟨X, x, q⟩ => q ▸ (key X).2 x, fun x => by
      obtain ⟨X, -, rfl⟩ := mem.2 ⟨E.le x, fun g _ => E.fixes g x⟩; exact ⟨X, (key X).1 x, rfl⟩⟩) rfl
  exact ⟨_, E', mem, by rintro ι _ g _ ⟨X, -, rfl⟩; rw [q]; simp [e, e₁]⟩

variable [T2Space G]

omit [Complete L] in
theorem isGaloisExt (E : GalExt K N G) : IsGaloisExt K N := ⟨G, _, _, ‹_›, ‹_›, ‹_›, ⟨E⟩⟩

theorem intermediate (rich : K.Rich) {F : SubField L} (l : K ≤ F) (k : F ≤ N) (x : N X)
    (h : ∀ g, (∀ (κ : Type) [Finite κ] (Y : L.Sub κ), F Y → E g Y = Y) → E g X = X) : F X := by
  obtain ⟨H, _, _, _, _, _, ⟨E'⟩⟩ := E.isGaloisExt.of_le rich l k
  refine E'.fixed_iff.2 ⟨x, fun a => ?_⟩
  obtain ⟨g, e⟩ := E.conjugate ((SitedFieldEmbedding.id L).toPartialFieldEmb N) (E' a) fun _ _ _ y => E'.fixes a (l y)
  exact (e x).trans (h g fun _ _ _ y => (e (k y)).symm.trans (E'.fixes a y))

end GalExt

theorem compositum {I : Type} {L : I → Lin} [∀ i, Tensor (L i)] [∀ i, Complete (L i)] {K N : ∀ i, SubField (L i)} {G : I → Type} [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] [∀ i, CompactSpace (G i)] [∀ i, T2Space (G i)] (E : ∀ i, GalExt (K i) (N i) (G i))
    (σ : ∀ i, PartialFieldEmb (N i) Ω) (F : SubField Ω) (rich : ∀ i, (K i).Rich) (l : ∀ i (ι : Type) [Finite ι] (X : (L i).Sub ι), K i X → F (σ i X)) :
    ∃ (H : Subgroup (∀ i, G i)) (E' : GalExt F (F ⊔ ⨆ i, (σ i).range) H), IsClosed (H : Set (∀ i, G i)) ∧
      ∀ {ι : Type} [Finite ι] (h : H) (i) {X : (L i).Sub ι}, N i X → E' h (σ i X) = σ i (E i (h.1 i) X) := by
  obtain ⟨A, _, _, _, _, _, ⟨E'⟩⟩ : IsGaloisExt F (F ⊔ ⨆ i, (σ i).range) := by
    obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty I
    · rw [iSup_of_empty, sup_bot_eq]
      exact GalExt.isGaloisExt (G := Unit) ⟨fun _ => (SitedFieldEmbedding.id Ω).toPartialFieldEmb F, by simp, by simp, by simp, fun _ => continuous_const, by simp, by simp⟩
    exact isGaloisExt_iSup ((((rich i).preimage ((E i).le.trans (N i).range_incl.ge)).1.image (σ i).toSitedFieldEmbedding).mono
      ((SubField.gc _ _ _).2 fun ι _ _ => l i ι _)) fun i => (E i).isGaloisExt.hasRoots (rich i) _ (l i)
  choose f c e using fun i => (E i).exists_restriction E' (σ i) (l i) (le_sup_of_le_right (le_iSup (fun i => (σ i).range) i))
  let φ : A →* ∀ i, G i := .mk' (fun a i => f i a) (by simp [Pi.mul_def])
  have inj : Function.Injective φ := (injective_iff_map_eq_one φ).2 fun a h => E'.faithful_action a fun ι _ X => by
    let M := F ⊔ ⨆ i, (σ i).range
    have key {ι : Type} [Finite ι] {Y : Ω.Sub ι} (m : M Y) (q : E' a Y = Y) : ((SubField.equalizer (E'.action a) (.id _)).image M.incl) Y :=
      ⟨M.toLin Y, M.incl.eq_iff.1 ((E'.incl_action ..).trans ((congrArg (E' a ·) (M.incl_toLin m)).trans (q.trans (M.incl_toLin m).symm))), M.incl_toLin m⟩
    exact (SubField.preimage_image M.incl).le (SubField.mono (F := M) (sup_le (fun _ _ _ y => key (E'.le y) (E'.fixes a y))
      (iSup_le fun i _ _ _ y => key (SubField.sup_right (SubField.mem_iSup i y)) (by
        obtain ⟨Y, y, rfl⟩ := y; rw [e i a y, show f i a = 1 from congrFun h i, (E i).one_apply y]))) (M.incl_mem X))
  let q := MonoidHom.ofInjective inj
  have cφ : Continuous φ := continuous_pi c
  refine ⟨φ.range, ⟨fun h => E' (q.symm h), fun _ => E'.mem _, by simpa using @E'.one_apply, fun _ _ _ x => by simp [E'.mul_apply _ _ x],
    fun x => (E'.continuous x).comp (Continuous.continuous_symm_of_equiv_compact_to_t2 (f := q.toEquiv) (cφ.subtype_mk _)),
    fun g h => by simpa using E'.faithful _ h, E'.fixed_iff.trans (and_congr .rfl q.symm.surjective.forall)⟩, (isCompact_range cφ).isClosed,
    fun h i X x => ?_⟩
  obtain ⟨a, rfl⟩ := q.surjective h
  dsimp only; rw [q.symm_apply_apply]; exact e i a x

end GaussianFoundations.Galois

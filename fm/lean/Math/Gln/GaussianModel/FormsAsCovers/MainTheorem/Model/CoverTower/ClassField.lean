import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.CoverTower.CompatibleEquations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.CoverTower
import Gln.GaussianModel.FormsAsCovers.Cover.ClassField.FiniteDimension

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open GaussianFoundations FormsAsCovers.Close FormsAsCovers.Close.Span FormsAsCovers.Close.Hermite Filter Topology NumberField
open Grand (HasField Fld Arith thetaCode)
open GaussianFoundations.Ideles (DegOne)
open FormsAsCovers.Powers (FiniteDim)
open FormsAsCovers.Cover.ClassField (Receives)

theorem finite_of_profinite {A Γ : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ] {Y : Flow}
    (lie : Y.Lie) (ρ : A →ₜ* Γ) (g : A →ₜ* Y) (thin : IsTotallyDisconnected (.range ρ)) (le : ∀ a, ρ a = 1 → g a = 1) : (Set.range g).Finite := by
  obtain ⟨V, v, few⟩ := lie
  have c : Continuous ρ.1.rangeRestrict := ρ.2.subtype_mk _
  have := ρ.1.rangeRestrict_surjective.compactSpace c
  have : TotallyDisconnectedSpace ρ.1.range := totallyDisconnectedSpace_subtype_iff.2 thin
  obtain ⟨O, sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (((isOpen_interior (s := V)).preimage (map_continuous g)).isClosed_compl.isCompact.image c).isClosed.isOpen_compl
    fun ⟨a, out, e⟩ => out (Set.mem_of_eq_of_mem (x := g a) (le a (congrArg Subtype.val e)) (mem_interior_iff_mem_nhds.2 v))
  have ker : O.toSubgroup.comap ρ.1.rangeRestrict ≤ g.1.ker :=
    (Subgroup.map_eq_bot_iff _).1 (few _ (Set.image_subset_iff.2 fun a m => interior_subset (s := V) (by_contra fun out => sub m ⟨a, out, rfl⟩)))
  have := g.1.ker.quotient_finite_of_isOpen (Subgroup.isOpen_mono ker (O.isOpen.preimage c))
  exact Set.finite_coe_iff.1 (.of_equiv _ (QuotientGroup.quotientKerEquivRange g.1).toEquiv)

theorem exists_profinite {Y : Flow} : FiniteDim Y → ∃ V ∈ 𝓝 (1 : Y), ∀ S ≤ Y.ker, ↑S ⊆ V → IsTotallyDisconnected (S : Set Y)
  | ⟨σ, dis⟩ => ⟨_, ((Powers.Cover.continuous_far (σ := σ)).tendsto' 1 0 (by simp)).eventually_lt_const one_half_pos, fun S le sub s m => dis s <| m.trans fun _ k =>
    ⟨le k, by_contra fun ne => Powers.Cover.far_induction (σ := σ) (p := (· ∉ S)) le_rfl (fun _ l m => l.not_gt (sub m)) (fun _ _ k m => k (by simpa only [sq] using mul_mem m m)) ne k⟩⟩

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [Graph.IsGauss (Fld n)] {Z : Flow}
  {W : Integers.Cover (thetaCode L) Z} {Λ : LanglandsGroupTheory.Labels W (Fld n)} {Fr : DegOne (Fld n) → flow Λ}

structure Exhausts (C : ℕ → LieCover Λ) (F : Galois.SubField L) : Prop where
  le : F ≤ ⨆ j, (C j).cover.field
  late (D : LieCover Λ) : D.cover.field ≤ F → ∀ᶠ j in atTop, D ≤ C j

variable (Λ) in
set_option maxHeartbeats 800000 in
theorem exists_exhausts (abs : LanglandsGroupTheory.IsAbsolute W) {Y₁ Y₂ : Flow} (N₁ : Integers.Cover (thetaCode L) Y₁) (N₂ : Integers.Cover (thetaCode L) Y₂) (dim₁ : FiniteDim Y₁) (dim₂ : FiniteDim Y₂) :
    ∃ C : ℕ → LieCover Λ, (∀ j, ((C j).q '' {w | (C 0).q w = 1}).Finite) ∧ (∀ j, (C j).IsStraight) ∧ (∀ i, ∀ᶠ j in atTop, C i ≤ C j) ∧ Exhausts C N₁.field ∧ Exhausts C N₂.field := by
  let ι : flow Λ →ₜ* Z := ⟨Period.Fast.incl Λ, continuous_subtype_val⟩
  obtain ⟨⟨p₁, r₁⟩, p₂, r₂⟩ := And.intro (Maass.Legs.exists_restricts W N₁ (abs.le N₁)) (Maass.Legs.exists_restricts W N₂ (abs.le N₂))
  obtain ⟨⟨U₁, u₁, thin₁⟩, ⟨U₂, u₂, thin₂⟩, V, v, covers⟩ := And.intro (exists_profinite dim₁) (And.intro (exists_profinite dim₂) (exists_nhds_real Λ))
  obtain ⟨Y, π, lie, small⟩ := Integers.exists_lie_hom (inter_mem v (inter_mem (p₁.2.tendsto' 1 1 (map_one p₁) u₁) (p₂.2.tendsto' 1 1 (map_one p₂) u₂)))
  replace thin₁ := thin₁ ((ker π).map p₁.1) (Subgroup.map_le_iff_le_comap.2 fun z m => (r₁.pos_eq z).trans (pos_of_ker m)) (Set.image_subset_iff.2 (small · · |>.2.1))
  replace thin₂ := thin₂ ((ker π).map p₂.1) (Subgroup.map_le_iff_le_comap.2 fun z m => (r₂.pos_eq z).trans (pos_of_ker m)) (Set.image_subset_iff.2 (small · · |>.2.2))
  let K := ker π ⊓ (p₁.1.ker ⊓ p₂.1.ker)
  have closed : IsClosed (K : Set Z) := (isClosed_eq π.1.2 continuous_const).inter ((isClosed_eq p₁.2 continuous_const).inter (isClosed_eq p₂.2 continuous_const))
  have : ∃ (Z' : Flow) (f : Z.Hom Z'), ∀ z, f z = 1 ↔ z ∈ K := ⟨_, Z.toQuotient K closed fun _ m => pos_of_ker m.1, fun _ => QuotientGroup.eq_one_iff _⟩
  obtain ⟨Z', f, null⟩ := this
  choose Y g lies near using fun j : ℕ => Integers.exists_lie_hom (Metric.ball_mem_nhds (1 : Z') (Nat.one_div_pos_of_nat (n := j)))
  have shrink {U} (h : U ∈ 𝓝 (1 : Z')) : ∀ᶠ j in atTop, ∀ z ∈ ker ((g j).comp f), f z ∈ U :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_ball_subset h)).mono fun j l z m => l (near j _ m)
  have below {Y : Flow} (ρ : Z →ₜ* Y) (lie : Y.Lie) (le : ∀ z ∈ K, ρ z = 1) : ∀ᶠ j in atTop, ker ((g j).comp f) ≤ ρ.1.ker := let ⟨V, v, few⟩ := lie
    (shrink (U := f '' (ρ ⁻¹' V)) (map_one f ▸ f.isOpenMap.image_mem_nhds ((map_continuous ρ).tendsto' 1 1 (map_one ρ) v))).mono fun j h => (Subgroup.map_eq_bot_iff _).1 <| few _ <|
      Set.image_subset_iff.2 fun z m => let ⟨u, a, b⟩ := h z m
        Set.mem_of_eq_of_mem (x := ρ z) (by simpa [inv_mul_eq_one, eq_comm (a := ρ z)] using le (u⁻¹ * z) ((null _).1 (by rw [map_mul, map_inv, inv_mul_eq_one]; exact b))) a
  obtain ⟨k, first⟩ := eventually_atTop.1 (below π.1 lie fun _ m => m.1)
  have each (j : ℕ) : ∃ C : LieCover Λ, C.IsStraight ∧ ∀ w, C.q w = 1 ↔ ι w ∈ ker ((g (j + k)).comp f) :=
    covers ((g (j + k)).comp f) (lies _) fun z m => (small z (first _ (Nat.le_add_left ..) m)).1
  choose C real eq using each
  have dead (j) (z) (m : z ∈ K) : z ∈ ker ((g j).comp f) := (congrArg (g _) ((null z).2 m)).trans (map_one _)
  have exhausts {Y} {N : Integers.Cover (thetaCode L) Y} {p} (r : Maass.Legs.Restricts W N p) (le : ∀ z ∈ K, p z = 1) : Exhausts C N.field := by
    have fix {z} (m : z ∈ K) {κ : Type} [Finite κ] {X : L.Sub κ} (x : N.field X) : W.act z X = X := by rw [← r.act_eq z x, le z m, N.act.one_apply x]
    refine ⟨fun _ _ X x => W.facts.intermediate (le_iSup_of_le 0 (C 0).cover.le) (iSup_le fun j => abs.le (C j).cover) (r.le x) fun z h => fix ((null z.1).1 (by_contra fun ne => ?_)) x,
      fun D inside => ?_⟩
    · obtain ⟨j, far⟩ := ((tendsto_add_atTop_nat k).eventually (shrink (isOpen_ne.mem_nhds (Ne.symm ne)))).exists
      obtain ⟨q, s, e, mem⟩ := (C j).exists_restricts
      have one : q z = 1 := (C j).cover.faithful _ ((s.pos_eq z).trans z.2) fun _ _ Y y => (s.act_eq z y).trans (h _ Y (le_iSup (C · |>.cover.field) j y))
      have i := (mem z).1 (one ▸ one_mem _)
      exact far z ((eq j ⟨z, i⟩).1 (Subtype.ext ((e ⟨z, i⟩).trans one))) rfl
    obtain ⟨q, s, e, -⟩ := D.exists_restricts
    exact ((tendsto_add_atTop_nat k).eventually (below q D.lie fun z m => D.cover.faithful _ ((s.pos_eq z).trans (pos_of_ker m.1)) fun _ _ Y y =>
      (s.act_eq z y).trans (fix m (inside y)))).mono fun j l w m => Subtype.ext ((e w).trans (l ((eq j w).1 m)))
  refine ⟨C, fun j => ?_, real, fun i => ((tendsto_add_atTop_nat k).eventually (below ((g (i + k)).comp f).1 (lies _) (dead _))).mono fun j l w m => (eq i w).2 (l ((eq j w).1 m)),
    exhausts r₁ fun _ m => m.2.1, exhausts r₂ fun _ m => m.2.2⟩
  have inside (w : (C 0).q.1.ker) : ι w ∈ ker π := first _ (Nat.le_add_left ..) ((eq 0 w).1 w.2)
  have : CompactSpace (C 0).q.1.ker := isCompact_iff_compactSpace.1 <|
    (flow Λ).isCompact_ker.of_isClosed_subset (isClosed_eq (C 0).q.2 continuous_const) fun w m => pos_of_ker (Z := Z) (inside ⟨w, m⟩)
  let i : (C 0).q.1.ker →ₜ* flow Λ := ⟨Subgroup.subtype _, continuous_subtype_val⟩
  refine (finite_of_profinite (lie_flow _ (C j).lie) ((p₁.prod p₂).comp (ι.comp i)) ((C j).q.comp i) (fun s sub con a x b y => Prod.ext ?_ ?_) fun w e =>
    (eq j w).2 (dead _ _ ⟨inside w, congrArg Prod.fst e, congrArg Prod.snd e⟩)).subset (Set.image_subset_iff.2 fun w m => ⟨⟨w, m⟩, rfl⟩)
  · exact thin₁ _ (Set.image_subset_iff.2 (sub.trans (Set.range_subset_iff.2 fun w => ⟨_, inside w, rfl⟩))) (con.image _ continuous_fst.continuousOn) ⟨a, x, rfl⟩ ⟨b, y, rfl⟩
  exact thin₂ _ (Set.image_subset_iff.2 (sub.trans (Set.range_subset_iff.2 fun w => ⟨_, inside w, rfl⟩))) (con.image _ continuous_snd.continuousOn) ⟨a, x, rfl⟩ ⟨b, y, rfl⟩

theorem exists_class_covers (abs : LanglandsGroupTheory.IsAbsolute W) (frob : AreFrobenius Λ Fr) (R : Recurrence (Fld n)) : ∃ C : ℕ → LieCover Λ, (∀ j, ((C j).q '' {w | (C 0).q w = 1}).Finite) ∧
    (∀ j, (C j).IsStraight) ∧ (∀ i, ∀ᶠ j in atTop, C i ≤ C j) ∧
      (∀ D : LieCover Λ, ∀ᶠ j in atTop, ∀ f, R.Holds (D.q ∘ Fr) f → ∃ g, R.Holds ((C j).q ∘ Fr) g ∧ f ∘ D.q = g ∘ (C j).q) ∧
      ∀ F : Powers.CoverField L, (∀ j, (C j).cover.field ≤ F.field) → Receives n F := by
  obtain ⟨A, finite, -, -, all⟩ := exists_covers frob R
  obtain ⟨_, N, dim, le⟩ := LieCover.exists_finiteDim A finite
  let G := FormsAsCovers.Cover.ClassField.classGroup L n
  obtain ⟨C, finite, real, nested, old, new⟩ := exists_exhausts Λ abs N G.N dim (FormsAsCovers.Cover.ClassField.noSmall_class G).finiteDim
  refine ⟨C, finite, real, nested, fun D => ?_, fun F inside => FormsAsCovers.Cover.ClassField.receives_iff.2 (G.eq.ge.trans (new.le.trans (iSup_le inside)))⟩
  obtain ⟨i, all⟩ := (all D).exists
  filter_upwards [old.late (A i) (le i)] with j l f holds
  obtain ⟨g, holds, same⟩ := all f holds
  obtain ⟨γ, e⟩ := (Function.factorsThrough_iff (f := (C j).q) (g ∘ (A i).q)).1 fun a b e => congrArg g (by simpa [inv_mul_eq_one] using l (a⁻¹ * b) (by simp [e]))
  exact ⟨γ, (holds_onto R (C j).surjective).1 (e ▸ (holds_onto R (A i).surjective).2 holds), same.trans e⟩

end FormsAsCovers.Summit.Fibres

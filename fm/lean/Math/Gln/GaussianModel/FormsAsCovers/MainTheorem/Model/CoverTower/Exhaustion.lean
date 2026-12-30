import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.CoverTower
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.CoverTower.CompatibleEquations

noncomputable section
namespace FormsAsCovers.Summit.LieCover
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Grand FormsAsCovers.Period FormsAsCovers.Close Filter Topology NumberField
open FormsAsCovers.Powers (FiniteDim CoverField)

variable {L : Lin} [World L] [Arith L] {Z Y : GaussianFoundations.Flow} {W : Integers.Cover (thetaCode L) Z} {M : Integers.Cover (thetaCode L) Y} {n : ℕ} [HasField n] {Λ : LanglandsGroupTheory.Labels W (Fld n)}
  {C C' : LieCover Λ} {D : ℕ → LieCover Λ} {z : Z}

theorem exists_finiteDim_ker {Y : ℕ → GaussianFoundations.Flow} (f : ∀ j, Z →ₜ* Y j) (lie : (Y 0).Lie) (pos : ∀ z, (Y 0).pos (f 0 z) = Z.pos z)
    (finite : ∀ j, IsTotallyDisconnected (f j '' {z | f 0 z = 1})) : ∃ (Z' : GaussianFoundations.Flow) (g : Z.Hom Z'), FiniteDim Z' ∧ ∀ z, g z = 1 ↔ ∀ j, f j z = 1 := by
  let ρ : Z.ker →* ∀ j, Y j := (MonoidHom.pi fun j => (f j).toMonoidHom).comp Z.ker.subtype
  have c : Continuous ρ.rangeRestrict := (continuous_pi fun j => (f j).continuous.comp continuous_subtype_val).subtype_mk _
  have := ρ.rangeRestrict_surjective.compactSpace c
  have : SecondCountableTopology ρ.range := TopologicalSpace.secondCountableTopology_induced _ _ _
  have := TopologicalSpace.metrizableSpace_of_t3_secondCountable ρ.range
  let ph : Z →* Z.ker := Z.phase.codRestrict _ Z.pos_phase
  have coe z : (ph z).1 = Z.real (-Z.pos z) * z := rfl
  have e (t) (g : Z.ker) : ph (Z.real t * g) = g := Subtype.ext (by rw [coe]; simp [Z.mem_ker.1 g.2, Z.real_neg])
  let g : Z →ₜ* GaussianFoundations.Flow.prod ρ.range := ⟨Z.posHom.prod (ρ.rangeRestrict.comp ph), Z.continuous_pos.prodMk (c.comp (Z.continuous_phase.subtype_mk _))⟩
  let v : GaussianFoundations.Flow.prod ρ.range →ₜ* ∀ j, Y j := .comp ⟨ρ.range.subtype, continuous_subtype_val⟩ (GaussianFoundations.Flow.snd _)
  have snd z : GaussianFoundations.Flow.snd _ (g z) = ρ.rangeRestrict (ph z) := rfl
  obtain ⟨σ, faithful⟩ := LanglandsGroupTheory.Profiles.exists_faithful lie
  refine ⟨_, ⟨g, fun z => ?_, fun _ => rfl, fun t => Prod.ext (Z.pos_real t) ?_⟩, ⟨⟨σ.ι, σ.hom.comp ((Pi.evalMonoidHom _ 0).comp v.toMonoidHom),
    σ.continuous.comp ((continuous_apply 0).comp v.continuous), fun _ => by simp [σ.unitary], fun _ => map_one σ.hom⟩, fun s sub con a x b y => ?_⟩, fun z => ⟨fun h j => ?_, fun h => ?_⟩⟩
  · obtain ⟨k, h⟩ := ρ.rangeRestrict_surjective (GaussianFoundations.Flow.snd _ z)
    exact ⟨Z.real (GaussianFoundations.Flow.pos _ z) * k, GaussianFoundations.Flow.prod_ext (show Z.pos _ = _ by simp [Z.mem_ker.1 k.2]) ((snd _).trans (by rw [e, h]))⟩
  · change ρ.rangeRestrict (ph _) = 1; simpa using congrArg ρ.rangeRestrict (e t 1)
  · refine GaussianFoundations.Flow.prod_ext ((sub x).1.trans (sub y).1.symm) (Subtype.ext (funext fun j => finite j ((v · j) '' s)
      (Set.image_subset_iff.2 fun z m => ?_) (con.image _ ((continuous_apply j).comp v.continuous).continuousOn) ⟨a, x, rfl⟩ ⟨b, y, rfl⟩))
    obtain ⟨k, h : ρ k = v z⟩ := (GaussianFoundations.Flow.snd _ z).2
    exact ⟨k, faithful _ ((pos k).trans k.2) ((congrArg σ.hom (congrFun h 0)).trans (sub m).2), congrFun h j⟩
  · have p : Z.pos z = 0 := (congrArg (GaussianFoundations.Flow.pos _) h).trans (by simp)
    simpa [coe, p] using show f j (ph z) = 1 from congr(v $h j)
  · have p : Z.pos z = 0 := (pos z).symm.trans (by simp [h])
    exact GaussianFoundations.Flow.prod_ext (p.trans (by simp)) (Subtype.ext (funext fun j => show f j (ph z) = 1 by simp [coe, p, h]))

variable (W) in
def FixesMembers (z : Z) (K : SubField L) : Prop := ∀ (ι : Type) [Finite ι] (X : L.Sub ι), K X → W.field X → W.act z X = X

theorem fixesMembers_iff {f} (r : Maass.Legs.Restricts W M f) : FixesMembers W z M.field ↔ f z = 1 := by
  refine ⟨fun h => M.faithful _ ?_ fun _ _ X m => (r.act_eq z m).trans (h _ X m (r.le m)), fun e _ _ X m _ => by rw [← r.act_eq z m, e, M.act.one_apply m]⟩
  simpa [r.pos_eq] using W.injective_theta ((W.act_theta z 0).symm.trans (h _ _ (M.le ((thetaCode L).mem 0)) (W.le ((thetaCode L).mem 0))))

theorem le_of_fixesMembers {K : SubField L} (low : (thetaCode L).field ≤ K) (sub : M.field ≤ W.field) (h : ∀ z, FixesMembers W z K → FixesMembers W z M.field) : M.field ≤ K := fun _ _ X m =>
  inf_le_left (a := K) (b := W.field) <| W.galExt.intermediate (Integers.rich (thetaCode L).constants_le) (le_inf low W.le) inf_le_right (sub m) fun g k =>
    h g.1 (fun _ _ Y a b => k _ Y (by simpa using ⟨a, b⟩)) _ X m (sub m)

variable [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [FormsAsCovers.Graph.IsGauss (Fld n)]

theorem fixesMembers_cover : FixesMembers W z C.cover.field ↔ ∃ w, Fast.incl Λ w = z ∧ C.q w = 1 := by
  obtain ⟨f, r, e, mem⟩ := C.exists_restricts
  refine (fixesMembers_iff r).trans ⟨fun h => ?_, fun ⟨w, a, b⟩ => a ▸ (e w).symm.trans (congrArg Subtype.val b)⟩
  exact ⟨⟨z, (mem z).1 (h ▸ one_mem _)⟩, rfl, Subtype.ext ((e _).trans h)⟩

theorem fixesMembers_incl {w} : FixesMembers W (Fast.incl Λ w) C.cover.field ↔ C.q w = 1 := fixesMembers_cover.trans ⟨fun ⟨_, a, b⟩ => Subtype.ext a ▸ b, fun h => ⟨w, rfl, h⟩⟩

theorem le_iff_field : C ≤ C' ↔ C.cover.field ≤ C'.cover.field :=
  ⟨fun l => le_of_fixesMembers C'.cover.le C.restricts.choose_spec.1.le fun _ h => fixesMembers_cover.2 ((fixesMembers_cover.1 h).imp fun w => .imp_right (l w)),
    fun l _ e => fixesMembers_incl.1 fun _ _ X m => fixesMembers_incl.2 e _ X (l m)⟩

structure Exhausts (D : ℕ → LieCover Λ) (F : CoverField L) : Prop where
  le (j : ℕ) : (CoverField.of (D j).cover).field ≤ F.field
  least {K : SubField L} : (∀ j, (D j).cover.field ≤ K) → F.field ≤ K
  eventually {C : LieCover Λ} : C.cover.field ≤ F.field → ∀ᶠ j in atTop, C ≤ D j

theorem Exhausts.nested {F} (h : Exhausts D F) (i) : ∀ᶠ j in atTop, D i ≤ D j := h.eventually (h.le i)

theorem exhausts_of (sub : M.field ≤ W.field) (nested : ∀ i, ∀ᶠ j in atTop, D i ≤ D j) (h : ∀ z, FixesMembers W z M.field ↔ ∀ j, FixesMembers W z (D j).cover.field) : Exhausts D (.of M) := by
  refine ⟨fun j => le_of_fixesMembers M.le (D j).restricts.choose_spec.1.le fun z k => (h z).1 k j,
    fun l => le_of_fixesMembers ((D 0).cover.le.trans (l 0)) sub fun z k => (h z).2 fun j _ _ X m => k _ X (l j m), fun {C} l => ?_⟩
  obtain ⟨U, u, few⟩ := lie_flow C.labels C.lie
  have closed (j) : IsClosed {w | (D j).q w = 1} := isClosed_eq (D j).q.2 continuous_const
  obtain ⟨i, small⟩ := exists_subset_nhds_of_isCompact' (V := fun j => {w | (D j).q w = 1}) (U := C.q ⁻¹' U) (fun i j => ((nested i).and (nested j)).exists)
    (fun j => (flow Λ).isCompact_ker.of_isClosed_subset (closed j) fun w (e : (D j).q w = 1) => (flow Λ).mem_ker.2 (((D j).restricts.pos w).symm.trans (by simp [e]))) closed <|
    mem_nhdsSet_iff_forall.2 fun w m => C.q.2.tendsto' w 1 (fixesMembers_incl.1 fun _ _ X x => (h _).2 (fun j => fixesMembers_incl.2 (Set.mem_iInter.1 m j)) _ X (l x)) u
  exact (nested i).mono fun j le w e => (Subgroup.map_eq_bot_iff _).1 (few ((D i).q.1.ker.map C.q.1) (Set.image_subset_iff.2 small)) (le w e)

theorem exists_join (C : ℕ → LieCover Λ) (finite : ∀ j, ((C j).q '' {w | (C 0).q w = 1}).Finite) (nested : ∀ i, ∀ᶠ j in atTop, C i ≤ C j) :
    ∃ (Y : GaussianFoundations.Flow) (N : Integers.Cover (thetaCode L) Y), FiniteDim Y ∧ Exhausts C (.of N) := by
  choose f r e using fun j => (C j).restricts
  obtain ⟨Y, g, dim, ker⟩ := exists_finiteDim_ker f (C 0).lie (r 0).pos_eq fun j => (((finite j).image (·.1)).subset (Set.image_subset_iff.2 fun z k =>
    let ⟨w, a, b⟩ := fixesMembers_cover.1 ((fixesMembers_iff (r 0)).2 k); ⟨_, ⟨w, b, rfl⟩, a ▸ e j w⟩)).countable.isTotallyDisconnected
  obtain ⟨N, mem, act⟩ := W.exists_quotient g
  have res : Maass.Legs.Restricts W N g.1 := ⟨fun _ _ _ m => (mem.1 m).1, g.surjective, g.pos_map, act⟩
  exact ⟨Y, N, dim, exhausts_of res.le nested fun z => (fixesMembers_iff res).trans ((ker z).trans (forall_congr' fun j => (fixesMembers_iff (r j)).symm))⟩

variable (Λ) in
theorem exists_exhausting : ∃ C : LieCover Λ, ∀ {Y} (M : Integers.Cover (thetaCode L) Y), C.cover.field ≤ M.field → M.field ≤ W.field →
    ∃ D : ℕ → LieCover Λ, (∀ j, (D j).IsStraight) ∧ Exhausts D (.of M) := by
  obtain ⟨V, v, covers⟩ := Fibres.exists_nhds_real Λ
  obtain ⟨_, π, lie, small⟩ := Integers.exists_lie_hom (inter_mem v (Λ.isOpen.mem_nhds (one_mem _)))
  have key {Y} (f : Z.Hom Y) (lie : Y.Lie) (le : ∀ z, f z = 1 → π z = 1) : ∃ C : LieCover Λ, C.IsStraight ∧ ∀ z, FixesMembers W z C.cover.field ↔ f z = 1 :=
    (covers f lie fun z m => (small z (le z m)).1).imp fun C => .imp_right fun e z => fixesMembers_cover.trans
      ⟨fun ⟨w, a, b⟩ => a ▸ (e w).1 b, fun m => ⟨⟨z, (small z (le z m)).2⟩, rfl, (e _).2 m⟩⟩
  refine (key π lie fun _ => id).imp fun C ⟨_, first⟩ Y M large sub => ?_
  obtain ⟨ρ, r⟩ := Maass.Legs.exists_restricts W M sub
  obtain ⟨Z', f, null⟩ : ∃ (Z' : GaussianFoundations.Flow) (f : Z.Hom Z'), ∀ z, f z = 1 ↔ FixesMembers W z M.field := ⟨_, Z.toQuotient ρ.1.ker (isClosed_eq ρ.2 continuous_const)
    fun z (m : ρ z = 1) => Z.mem_ker.2 ((r.pos_eq z).symm.trans (by simp [m])), fun _ => (QuotientGroup.eq_one_iff _).trans (fixesMembers_iff r).symm⟩
  choose Y g lies near using fun j : ℕ => Integers.exists_lie_hom (Metric.ball_mem_nhds (1 : Z') (Nat.one_div_pos_of_nat (n := j)))
  have below {Y} (ρ : Z.Hom Y) (lie : Y.Lie) (le : ∀ z, f z = 1 → ρ z = 1) : ∀ᶠ j in atTop, ∀ z, g j (f z) = 1 → ρ z = 1 := by
    obtain ⟨U, u, few⟩ := lie
    refine (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_ball_subset
      (map_one f ▸ f.isOpenMap.image_mem_nhds ((map_continuous ρ).tendsto' 1 1 (map_one ρ) u)))).mono fun j l _ m =>
        (Subgroup.map_eq_bot_iff _).1 (few (((g j).comp f).1.1.ker.map ρ.1.1) (Set.image_subset_iff.2 fun z m => ?_)) m
    obtain ⟨w, mem, e⟩ := l (near j (f z) m)
    exact Set.mem_of_eq_of_mem (x := ρ z) (by simpa [mul_inv_eq_one] using le (z * w⁻¹) (by simp [e])) mem
  obtain ⟨k, late⟩ := eventually_atTop.1 (below π lie fun z e => (first z).1 fun _ _ X m => (null z).1 e _ X (large m))
  choose D real eq using fun j => key ((g (j + k)).comp f) (lies _) (late _ (Nat.le_add_left ..))
  have one (j z) (e : f z = 1) : g j (f z) = 1 := by simp [e]
  refine ⟨D, real, exhausts_of sub (fun i => ((tendsto_add_atTop_nat k).eventually (below ((g (i + k)).comp f) (lies _) (one _))).mono fun j l w m =>
    fixesMembers_incl.1 ((eq i _).2 (l _ ((eq j _).1 (fixesMembers_incl.2 m))))) fun z => (null z).symm.trans ⟨fun e j => (eq j z).2 (one _ z e), fun h => ?_⟩⟩
  exact dist_le_zero.1 (ge_of_tendsto' (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat k)) fun j => le_of_lt (near _ _ ((eq j z).1 (h j))))

end FormsAsCovers.Summit.LieCover

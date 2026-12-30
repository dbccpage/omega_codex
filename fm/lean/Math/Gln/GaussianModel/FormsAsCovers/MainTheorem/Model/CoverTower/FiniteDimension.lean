import Gln.GaussianModel.FormsAsCovers.Cover.Base.LieCoverLabels
import Gln.GaussianModel.FormsAsCovers.FibrePowers.FunctionFields.Group

noncomputable section
namespace FormsAsCovers.Cover
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Grand FormsAsCovers.Period FormsAsCovers.Close FormsAsCovers.Graph.Base Filter Topology NumberField LanglandsGroupTheory
open Maass.Legs (Restricts)
open FormsAsCovers.Powers (FiniteDim)
open Maass.Legs (Restricts)

variable {L : Lin} [World L] [Arith L] {Z : GaussianFoundations.Flow} {W : Integers.Cover (thetaCode L) Z} {n : ℕ} [HasField n]

theorem exists_finiteDim_hom {Y : ℕ → GaussianFoundations.Flow} (f : ∀ j, Z →ₜ* Y j) (lie : (Y 0).Lie) (pos : ∀ z, (Y 0).pos (f 0 z) = Z.pos z)
    (finite : ∀ j, IsTotallyDisconnected (f j '' {z | f 0 z = 1})) : ∃ (Z' : GaussianFoundations.Flow) (g : Z.Hom Z'), FiniteDim Z' ∧ ∀ z, g z = 1 → ∀ j, f j z = 1 := by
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
    σ.continuous.comp ((continuous_apply 0).comp v.continuous), fun _ => by simp [σ.unitary], fun _ => map_one σ.hom⟩, fun s sub con a x b y => ?_⟩, fun z (h : g z = 1) j => ?_⟩
  · obtain ⟨k, h⟩ := ρ.rangeRestrict_surjective (GaussianFoundations.Flow.snd _ z)
    exact ⟨Z.real (GaussianFoundations.Flow.pos _ z) * k, GaussianFoundations.Flow.prod_ext (show Z.pos _ = _ by simp [Z.mem_ker.1 k.2]) ((snd _).trans (by rw [e, h]))⟩
  · change ρ.rangeRestrict (ph _) = 1; simpa using congrArg ρ.rangeRestrict (e t 1)
  · refine GaussianFoundations.Flow.prod_ext ((sub x).1.trans (sub y).1.symm) (Subtype.ext (funext fun j => finite j ((v · j) '' s)
      (Set.image_subset_iff.2 fun z m => ?_) (con.image _ ((continuous_apply j).comp v.continuous).continuousOn) ⟨a, x, rfl⟩ ⟨b, y, rfl⟩))
    obtain ⟨k, h : ρ k = v z⟩ := (GaussianFoundations.Flow.snd _ z).2
    exact ⟨k, faithful _ ((pos k).trans k.2) ((congrArg σ.hom (congrFun h 0)).trans (sub m).2), congrFun h j⟩
  · have p : Z.pos z = 0 := (congrArg (GaussianFoundations.Flow.pos _) h).trans (by simp)
    simpa [coe, p] using show f j (ph z) = 1 from congr(v $h j)

theorem exists_finiteDim {Y : ℕ → GaussianFoundations.Flow} {M : ∀ j, Integers.Cover (thetaCode L) (Y j)} {f} (r : ∀ j, Restricts W (M j) ((f : ∀ j, Z →ₜ* Y j) j)) (lie : (Y 0).Lie)
    (finite : ∀ j, IsTotallyDisconnected (f j '' {z | f 0 z = 1})) : ∃ (Z' : GaussianFoundations.Flow) (N : Integers.Cover (thetaCode L) Z'), FiniteDim Z' ∧ ∀ j, (M j).field ≤ N.field := by
  obtain ⟨Z', g, dim, ker⟩ := exists_finiteDim_hom f lie (r 0).pos_eq finite
  obtain ⟨N, mem, -⟩ := W.exists_quotient g
  exact ⟨Z', N, dim, fun j _ _ X m => mem.2 ⟨(r j).le m, fun z e => by rw [← (r j).act_eq z m, ker z e, (M j).act.one_apply m]⟩⟩

theorem exists_finiteDim_sup (abs : LanglandsGroupTheory.IsAbsolute W) {Y Y' : GaussianFoundations.Flow} (N : Integers.Cover (thetaCode L) Y) (dim : FiniteDim Y) (M : Integers.Cover (thetaCode L) Y')
    (lie : Y'.Lie) : ∃ (Z' : GaussianFoundations.Flow) (K : Integers.Cover (thetaCode L) Z'), FiniteDim Z' ∧ N.field ≤ K.field ∧ M.field ≤ K.field := by
  obtain ⟨⟨g, res⟩, ⟨h, r⟩, ⟨U, u, few⟩, σ, dis⟩ := And.intro (Maass.Legs.exists_restricts W M (abs.le M))
    (And.intro (Maass.Legs.exists_restricts W N (abs.le N)) (And.intro lie dim))
  obtain ⟨Y₀, M₀, f, lie, r₀, ker, field⟩ := Maass.Legs.ReciprocityClassField.ClassField.exists_lie_sub W (inter_mem ((map_continuous g).tendsto' 1 1 (map_one g) u)
    ((((Powers.Cover.continuous_far (σ := σ)).comp (map_continuous h)).tendsto' 1 0 (by simp)).eventually_lt_const one_half_pos))
  let A : ℕ → Σ' (Y : GaussianFoundations.Flow) (M : Integers.Cover (thetaCode L) Y) (f : _), Restricts W M f := Nat.rec ⟨_, _, _, r₀⟩ fun _ _ => ⟨_, _, _, r⟩
  obtain ⟨Z', K, dim, le⟩ := exists_finiteDim (fun j => (A j).2.2.2) lie <| by
    rintro (_ | _)
    · exact fun _ sub _ a x b y => let ⟨_, p, e⟩ := sub x; let ⟨_, q, k⟩ := sub y; (e.symm.trans p).trans (q.symm.trans k)
    refine fun s sub => dis s (sub.trans (Set.image_subset_iff.2 fun z (e : f.1 z = 1) => ⟨(r.pos_eq z).trans ((r₀.pos_eq z).symm.trans (by simp [e])), by_contra fun ne => ?_⟩))
    exact Powers.Cover.far_induction (σ := σ) (p := fun y => ∀ z, f z = 1 → h z ≠ y) le_rfl (fun _ l z m e => (e ▸ l).not_gt (ker z m).2)
      (fun _ _ k z m e => k (z * z) (by simp [m]) (by simp [e])) ne z e rfl
  refine ⟨Z', K, dim, le 1, fun _ _ X m => le 0 (field (abs.le M m) fun z e => ?_)⟩
  rw [← res.act_eq z m, show g z = 1 from (Subgroup.map_eq_bot_iff _).1 (few (f.toMonoidHom.ker.map g.toMonoidHom)
    (Set.image_subset_iff.2 fun z m => (ker z m).1)) e, M.act.one_apply m]

theorem exists_nhds_labels (Λ : Labels W (Fld n)) : ∃ V ∈ 𝓝 (1 : Z), ∀ {Y' : GaussianFoundations.Flow} {M : Integers.Cover (thetaCode L) Y'} {f}, Restricts W M f → Y'.Lie →
    (∀ z, f z = 1 → z ∈ V) → ∃ (Γ : Labels M (Fld n)) (q : flow Λ →ₜ* flow Γ), ∀ w, (q w).1 = f w.1 := by
  obtain ⟨V, v, few'⟩ := lie_ideleClasses (E := Fld n)
  refine ⟨_, Λ.isOpen.isOpenMap_subtype_val.image_mem_nhds (x := (1 : Λ.group)) ((map_continuous Λ.cls).tendsto' 1 1 (map_one _) v), fun {Y' M f} r lie' ker => ?_⟩
  have inside : f.toMonoidHom.ker ≤ Λ.group := fun z m => let ⟨w, _, e⟩ := ker z m; e ▸ w.2
  have opens := MonoidHom.isOpenMap_of_sigmaCompact f.toMonoidHom r.surjective f.continuous
  let π := f.toMonoidHom.subgroupMap Λ.group
  have cont : Continuous π := (f.continuous.comp continuous_subtype_val).subtype_mk _
  have onto := f.toMonoidHom.subgroupMap_surjective Λ.group
  obtain ⟨cls, eq⟩ : ∃ cls : Λ.group.map f.toMonoidHom →* _, ∀ w, cls (π w) = Λ.cls w := ⟨π.liftOfSurjective onto ⟨Λ.cls.toMonoidHom, (Subgroup.map_eq_bot_iff _).1 <|
    few' _ (Set.image_subset_iff.2 fun w m => let ⟨_, k, e⟩ := ker w (congrArg Subtype.val m); Subtype.ext e ▸ k)⟩, π.liftOfRightInverse_comp_apply _ _ _⟩
  have mem {z} : f.toMonoidHom z ∈ Λ.group.map f.toMonoidHom ↔ z ∈ Λ.group := SetLike.ext_iff.1 (Subgroup.comap_map_eq_self inside) z
  refine ⟨⟨Λ.group.map f.toMonoidHom, opens _ Λ.isOpen, (Subgroup.index_map_eq _ r.surjective inside).trans Λ.index, ⟨cls,
    (IsOpenMap.isQuotientMap ((opens.comp Λ.isOpen.isOpenMap_subtype_val).subtype_mk _) cont onto).continuous_iff.2 ((map_continuous Λ.cls).congr (eq · |>.symm))⟩, ?_⟩,
    ⟨π, cont⟩, fun _ => rfl⟩
  · filter_upwards [Λ.cycles, (IsMorphism.of_restricts r).frobenius (.id Y') lie'] with p h conj θ k
    obtain ⟨x, e : f.toMonoidHom _ = x * θ * x⁻¹⟩ := conj θ _ k (isFrobenius_frob W p)
    obtain ⟨s, b, t⟩ := h _ (isFrobenius_frob W p)
    obtain ⟨x, rfl⟩ : ∃ y, f.toMonoidHom y = x := r.surjective x
    refine ⟨fun 𝔭 => f.toMonoidHom (x⁻¹ * s 𝔭), ⟨fun i j h => b.1 (QuotientGroup.eq.2 (mem.1 (Set.mem_of_eq_of_mem ?_ (QuotientGroup.eq.1 h)))),
      QuotientGroup.mk_surjective.forall.2 <| (show Function.Surjective f.toMonoidHom from r.surjective).forall.2 fun z =>
        (b.2 ↑(x * z)).imp fun i h => QuotientGroup.eq.2 (Set.mem_of_eq_of_mem ?_ (mem.2 (QuotientGroup.eq.1 h)))⟩,
      fun 𝔭 => (t 𝔭).elim fun w k => ⟨π w, (congrArg f.toMonoidHom k.1).trans ?_, (eq w).trans k.2⟩⟩
    all_goals simp only [map_mul, map_inv, map_pow, e, conj_pow]; group

end FormsAsCovers.Cover

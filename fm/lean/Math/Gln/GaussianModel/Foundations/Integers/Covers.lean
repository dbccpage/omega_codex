import Gln.GaussianModel.Foundations.Integers.Basic
import Gln.GaussianModel.Foundations.Flow.Constructions

noncomputable section
namespace GaussianFoundations.Integers
open Lin.Sub Filter Topology Galois TopologicalSpace
variable {ι : Type} [Finite ι] {Z Z' : Flow} {G : Type} [Group G] [TopologicalSpace G]

theorem noSmallSubgroups_of_injective {H : Type} [Group H] [TopologicalSpace H] (f : G →ₜ* H) (i : Function.Injective f) :
    NoSmallSubgroups H → NoSmallSubgroups G := fun ⟨V, n, h⟩ => ⟨f ⁻¹' V, (map_continuous f).tendsto' 1 1 (map_one f) n, fun S s =>
  (S.map_eq_bot_iff_of_injective (f := f.toMonoidHom) i).1 (h _ (Set.image_subset_iff.2 s))⟩

theorem lie_iff : Z.Lie ↔ NoSmallSubgroups Z.ker := by
  refine ⟨noSmallSubgroups_of_injective ⟨Z.ker.subtype, continuous_subtype_val⟩ Subtype.val_injective, fun ⟨V, n, h⟩ => ?_⟩
  obtain ⟨U, u, s⟩ := (mem_nhds_subtype ..).1 n
  obtain ⟨W, w, k⟩ := Flow.line.lie
  refine ⟨_, inter_mem u ((map_continuous Z.toLine).tendsto' 1 1 (map_one _) w), fun S l => ?_⟩
  have le : S ≤ Z.ker := (S.map_eq_bot_iff (f := Z.toLine.toMonoidHom)).1 (k _ (Set.image_subset_iff.2 fun _ m => (l m).2))
  exact (Subgroup.subgroupOf_eq_bot.1 (h (S.subgroupOf Z.ker) fun _ m => s (l m).1)).eq_bot_of_le le

section
variable {Ω : Lin} [Sited Ω] {K N : SubField Ω} (E : GalExt K N G) (H : Subgroup G) {X : Ω.Sub ι}

def fixedBy : SubField Ω := ⨅ g : H, agree (E g) ((SitedFieldEmbedding.id Ω).toPartialFieldEmb ⊤)

theorem fixedBy_apply : fixedBy E H X ↔ N X ∧ ∀ g ∈ H, E g X = X := by
  simp only [fixedBy, SubField.iInf_apply, agree_apply, forall_and, forall_const]; simp

def subExt : GalExt (fixedBy E H) N H :=
  ⟨fun g => E g, fun _ => E.mem _, E.one_apply, fun _ _ => E.mul_apply _ _, fun h => (E.continuous h).comp continuous_subtype_val,
    fun g h => Subtype.ext (E.faithful g h), by simp [fixedBy_apply]⟩

@[simp] theorem subExt_apply (g) : subExt E H g = E g := rfl

theorem le_fixedBy : K ≤ fixedBy E H := fun _ _ _ h => (fixedBy_apply E H).2 ((E.fixed_iff.1 h).imp_right fun k g _ => k g)
end

variable [Theory] {L : Lin} [World L] [HasCopies L] {Θ : Theta L} {K F : SubField L} {X : L.Sub ι}

theorem exists_lie_hom {V : Set Z} (n : V ∈ 𝓝 1) : ∃ (Z' : Flow) (f : Z.Hom Z'), Z'.Lie ∧ ∀ g, f g = 1 → g ∈ V := by
  obtain ⟨H, _, _, _, _, _, π, lie, c, s, k⟩ := Theory.exists_lie Z.ker (continuous_subtype_val.tendsto 1 n)
  have := s.compactSpace c
  let ph : Z →* Z.ker := Z.phase.codRestrict _ Z.pos_phase
  have coe z : (ph z).1 = Z.real (-Z.pos z) * z := rfl
  have e (t) (g : Z.ker) : ph (Z.real t * g) = g := Subtype.ext (by rw [coe]; simp [Z.mem_ker.1 g.2, Z.real_neg])
  let f : Z →ₜ* Flow.prod H := ⟨Z.posHom.prod (π.comp ph), Z.continuous_pos.prodMk (c.comp (Z.continuous_phase.subtype_mk _))⟩
  have pos z : (Flow.prod H).pos (f z) = Z.pos z := rfl
  have snd z : Flow.snd H (f z) = π (ph z) := rfl
  refine ⟨.prod H, ⟨f, fun z => ?_, pos, fun t => Prod.ext (Z.pos_real t) ?_⟩, lie_iff.2 ?_, fun g (h : f g = 1) => ?_⟩
  · obtain ⟨g, h⟩ := s (Flow.snd H z)
    exact ⟨Z.real (Flow.pos _ z) * g, Flow.prod_ext ((pos _).trans (by simp [Z.mem_ker.1 g.2])) ((snd _).trans (by rw [e, h]))⟩
  · change π (ph _) = 1; simpa using congrArg π (e t 1)
  · exact noSmallSubgroups_of_injective ((Flow.snd H).comp ⟨Subgroup.subtype _, continuous_subtype_val⟩)
      (fun a b h => Subtype.ext (Flow.prod_ext (Eq.trans a.2 (Eq.symm b.2)) h)) lie
  · have p : Z.pos g = 0 := by simp [← pos, h]
    simpa [coe, p] using k (ph g) (by simp [← snd, h])

variable [IsTopologicalGroup G] [CompactSpace G]

theorem facts [T2Space G] (E : GalExt K F G) (h : constants L ≤ K) : E.Facts := (Theory.out L).facts E (rich h)
theorem Cover.facts (N : Cover Θ Z) : N.galExt.Facts := Integers.facts _ Θ.constants_le

theorem exists_cover [MetrizableSpace G] (M : Above Θ Z) (E : GalExt Θ.field F G) :
    ∃ N : Cover Θ (.prod G), N.field = F ∧ ∀ {ι : Type} [Finite ι] (g) {X : L.Sub ι}, F X → N.act (Flow.inr G g) X = E g X := by
  obtain ⟨β, ext, h⟩ := (facts E Θ.constants_le).flow (fun t => (M.act (Z.real t)).restrict M.le) fun ι _ X m =>
    ⟨fun _ => M.apply_mem _ m, by simp [M.le m], by simp [M.le m, Z.real_add], (M.act.continuous (M.le m)).comp Z.continuous_real⟩
  let ρ (u : Flow.prod G) := (β (Flow.pos _ u)).comp (E (Flow.snd G u)) fun _ _ _ => E.mem _
  have base {ι : Type} [Finite ι] u {X : L.Sub ι} (m : Θ.field X) : ρ u X = M.act (Z.real (Flow.pos _ u)) X := by
    simp [ρ, (E.fixed_iff.1 m).2, ext _ m]
  have inr {ι : Type} [Finite ι] g {X : L.Sub ι} (m : F X) : ρ (Flow.inr G g) X = E g X := (h (E.mem g m)).2.1
  refine ⟨⟨⟨F, ⟨ρ, Θ.constants_le.trans E.le, fun _ _ m => (h (E.mem _ m)).1 _, fun m => (inr 1 m).trans (E.one_apply m), fun u u' X m => ?_,
    fun {_ _ X} m => ?_, fun u X n => by simp [base u (Θ.constants_le n), n]⟩, E.le, by simp [base, M.act_theta]⟩, fun g p k => ?_,
    fun m k => E.fixed_iff.2 ⟨m, fun g => inr g m ▸ k _ rfl⟩⟩, rfl, inr⟩
  · simp [ρ, E.mul_apply _ _ m, (h (E.mem _ (E.mem _ m))).2.2.1, (h (E.mem _ m)).2.2.2.2]
  · refine continuous_iff_continuousAt.2 fun z => (((h (E.mem (Flow.snd G z) m)).2.2.2.1.comp (Flow.continuous_pos _)).tendsto z).congr_dist ?_
    simpa [ρ, E.mem _ m] using (tendsto_const_nhds (x := E (Flow.snd G z) X)).dist (((E.continuous m).comp (map_continuous (Flow.snd G))).tendsto z)
  · have e : Flow.inr G (Flow.snd G g) = g := Flow.prod_ext p.symm rfl
    rw [← e, E.faithful (Flow.snd G g) fun ι _ X m => by rw [← inr _ m, e]; exact k ι X m, _root_.map_one]

theorem Cover.exists_quotient (N : Cover Θ Z) (f : Z.Hom Z') : ∃ M : Cover Θ Z',
    (∀ {ι : Type} [Finite ι] {X : L.Sub ι}, M.field X ↔ N.field X ∧ ∀ g, f g = 1 → N.act g X = X) ∧
      ∀ {ι : Type} [Finite ι] (u) {X : L.Sub ι}, M.field X → M.act (f u) X = N.act u X := by
  let H := f.toMonoidHom.ker.subgroupOf Z.ker
  have pos {g} (h : f g = 1) : Z.pos g = 0 := by rw [← f.pos_map, h, Z'.pos_one]
  have mem {ι : Type} [Finite ι] {X : L.Sub ι} : fixedBy N.galExt H X ↔ N.field X ∧ ∀ g, f g = 1 → N.act g X = X :=
    (fixedBy_apply ..).trans (and_congr_right' ⟨fun h g e => h ⟨g, pos e⟩ e, fun h g => h g⟩)
  choose s hs using f.surjective
  have key {ι : Type} [Finite ι] u {X : L.Sub ι} (m : fixedBy N.galExt H X) : N.act (s (f u)) X = N.act u X := by
    rw [← inv_mul_cancel_right (s _) u, N.act.mul_apply _ _ (mem.1 m).1, (mem.1 m).2 (_ * u⁻¹) (by simp [hs])]
  have stable {ι : Type} [Finite ι] u {X : L.Sub ι} (m : fixedBy N.galExt H X) : fixedBy N.galExt H (N.act u X) :=
    mem.2 ⟨N.act.mem u (mem.1 m).1, fun g e => by rw [N.act.apply_apply _ _ (mem.1 m).1, ← key _ m, map_mul, e, mul_one, key _ m]⟩
  have le := le_fixedBy N.galExt H
  refine ⟨⟨⟨fixedBy N.galExt H, ⟨fun u => (N.act (s u)).restrict fun _ _ _ m => (mem.1 m).1, Θ.constants_le.trans le, fun _ => stable _,
    fun m => by simpa [(mem.1 m).1] using key 1 m, f.surjective.forall₂.2 fun u u' X m => ?_, fun m => ?_, fun _ => N.act.const _⟩, le,
    by simp [N.act_theta, ← f.pos_map, hs]⟩, f.surjective.forall.2 fun g p k => ?_, fun m k => ?_⟩, mem, key⟩
  · simp only [PartialFieldEmb.restrict_apply, ← map_mul, key _ m, key _ (stable u m), N.act.mul_apply _ _ (mem.1 m).1]
  · exact f.isOpenQuotientMap.continuous_comp_iff.1 ((N.act.continuous (mem.1 m).1).congr fun u => (key u m).symm)
  · exact N.facts.subgroup (H := H) (g := ⟨g, by simpa using p⟩) (isClosed_singleton.preimage ((map_continuous f).comp continuous_subtype_val))
      fun ι _ X m h => have m := (fixedBy_apply ..).2 ⟨m, h⟩; (key g m).symm.trans (k ι X m)
  · exact N.fixed (mem.1 m).1 fun g p => (key g m).symm.trans (k _ (by simpa))

theorem Cover.exists_lie (N : Cover Θ Z) (m : N.field X) {ε : ℝ} (e : 0 < ε) : ∃ (Z' : Flow) (f : Z.Hom Z') (M : Cover Θ Z'), Z'.Lie ∧
    M.field ≤ N.field ∧ (∀ {ι : Type} [Finite ι] (u) {X : L.Sub ι}, M.field X → M.act (f u) X = N.act u X) ∧ ∃ Y, M.field Y ∧ dist X Y < ε := by
  obtain ⟨Z', f, lie, h⟩ := exists_lie_hom (Metric.tendsto_nhds.1 (N.act.tendsto_one m) (ε / 3) (by positivity))
  obtain ⟨M, mem, act⟩ := N.exists_quotient f
  have : CompactSpace (f.toMonoidHom.ker.subgroupOf Z.ker) :=
    isCompact_iff_compactSpace.1 (isClosed_singleton.preimage ((map_continuous f).comp continuous_subtype_val)).isCompact
  obtain ⟨Y, y, l⟩ := (Integers.facts (subExt N.galExt (f.toMonoidHom.ker.subgroupOf Z.ker)) (Θ.constants_le.trans (le_fixedBy _ _))).near_fixed m
    fun g => (dist_comm ..).trans_le (le_of_lt (h g.1 g.2))
  rw [fixedBy_apply] at y
  exact ⟨Z', f, M, lie, fun _ _ _ m => (mem.1 m).1, act, Y, mem.2 ⟨y.1, fun g e => y.2 ⟨g, by simp [← f.pos_map, e]⟩ e⟩, by linarith⟩

theorem exists_cover_mem [T2Space G] (M : Above Θ Z) (E : GalExt Θ.field F G) {α : Type} [Countable α] {X : α → L.Sub ι} (m : ∀ a, F (X a)) :
    ∃ (Z' : Flow) (N : Cover Θ Z'), N.field ≤ F ∧ ∀ a, N.field (X a) := by
  choose H _ _ _ _ _ π _ c _ k using fun p : α × ℕ =>
    Theory.exists_lie G (Metric.tendsto_nhds.1 ((E.continuous (m p.1)).tendsto 1) (1 / (p.2 + 1)) (by positivity))
  let f := MonoidHom.pi π
  have cf : Continuous f.rangeRestrict := (continuous_pi c).subtype_mk _
  have := f.rangeRestrict_surjective.compactSpace cf
  obtain ⟨F', E', mem, -⟩ := (facts E Θ.constants_le).quotient _ cf f.rangeRestrict_surjective
  have : MetrizableSpace (∀ p, H p) := UniformSpace.metrizableSpace
  have : MetrizableSpace f.range := IsEmbedding.subtypeVal.metrizableSpace
  obtain ⟨N, rfl, -⟩ := exists_cover M E'
  refine ⟨_, N, fun _ _ _ m => (mem.1 m).1, fun a => mem.2 ⟨m a, fun g e => eq_of_forall_dist_le fun ε p => ?_⟩⟩
  obtain ⟨n, l⟩ := exists_nat_one_div_lt p
  simpa [E.one_apply (m a)] using (lt_trans (k (a, n) g (congrArg (·.1 (a, n)) e)) l).le

end GaussianFoundations.Integers

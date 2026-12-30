import Gln.GaussianModel.MaassForms.TwoLegs.Reciprocity.ClassField.PairedPlaces
import Gln.GaussianModel.Foundations.Motives.NumberFields.Cover.Tower

noncomputable section
namespace Maass.Legs.ReciprocityClassField.ClassField
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Filter Topology
open GaussianFoundations.Ideles (Place Onto)

variable {F : Type} [Field F] [NumberField F] {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Y Z : Flow} {q : Onto F Y} {div : Place F → L.Div}
  {ι : Type} [Finite ι] {X : L.Sub ι} {N : Cover Θ Z} {z w : Z} {c d : Y}

variable (Θ q div) in
structure Setup extends Numbers Θ div where
  deg : Module.finrank ℚ F ∣ 2
  θ : Classes Θ.primes Y
  ours : GivesPrimeIdealClasses q div θ
  moves : Moves θ

namespace Setup
variable (S : Setup Θ q div)

theorem spread : Spread S.θ := S.ours.spread

abbrev LF : SubField L := classField S.θ

abbrev act : Acts Y S.LF := S.spread.act

variable (N) in
abbrev group : Subgroup Z := fixingSubgroupOfFlow N S.field

theorem faithful (h : ∀ X : L.Sub Unit, S.LF X → S.act c X = X) : c = 1 :=
  by_contra fun n => (S.moves c n).elim fun A ⟨a, ne⟩ => ne (by simpa [S.spread.act_code a] using h _ (code_mem a 1))

theorem tendsto_one {α : Type} {l : Filter α} {g : α → Y} (pos : Tendsto (Y.pos <| g ·) l (𝓝 0))
    (h : ∀ X : L.Sub Unit, S.LF X → Tendsto (fun a => S.act (g a) X) l (𝓝 X)) : Tendsto g l (𝓝 1) :=
  Motives.Fields.tendsto_one (B := fun (X : {X : L.Sub Unit // S.LF X}) c => S.act c X.1) (fun X => S.act.continuous X.2)
    (fun _ _ e => S.faithful fun X m => (e ⟨X, m⟩).trans (S.act.one_apply m)) pos fun X => (S.act.one_apply X.2).symm ▸ h _ X.2

variable [HasCopies L]

variable (N) in
abbrev rel : Subgroup (Z × Y) := S.spread.rel N

theorem le_fixed : S.field ≤ S.act.fixed := by
  obtain ⟨Z, M, _, e, one⟩ := S.exists_cover S.deg
  obtain ⟨le, r⟩ := S.spread.le_of_split (N := M) <| most_le_likely <| by
    filter_upwards [exists_frob M, S.frob_fixes S.deg e.ge] with x ⟨u, f⟩ h g
    rwa [← f.2, ← mul_one (Z.real _), ← one u ((h u f).2 (S.ours.given.1 g)), Z.real_mul_phase]
  exact e ▸ fun _ _ X m => S.act.fixed_apply.2 ⟨le m, fun g p => by simpa [p, M.act.one_apply m] using (Spread.rel_act (r g) (le m) m).symm⟩

theorem field_le_LF : S.field ≤ S.LF := S.le_fixed.trans S.act.fixed_le

theorem frob_conj (le : S.field ≤ N.field) (lie : Z.Lie) {Q : Z → Prop} (h : ∀ᶠ x in most Θ.primes, x ∈ S.θ.given → ∀ u, Frob N x u → Q u) :
    ∀ᶠ x in most Θ.primes, ∀ u, Frob N x u → ∀ g, g * u * g⁻¹ ∈ S.group N → ∃ k ∈ S.group N, Q (k * (g * u * g⁻¹) * k⁻¹) := by
  have index := S.index_dvd S.deg le
  filter_upwards [h, most_le_likely (S.frob_fixes S.deg le),
    eventually_imp_distrib_left.2 fun two => S.most_partner le two lie (h.and (most_le_likely (exists_frob N)))] with x h split partner u f g m
  obtain ⟨𝔭, s⟩ := (split u f).1 ((conj_mem_iff index).1 m)
  by_cases k : g ∈ S.group N
  · exact ⟨g⁻¹, inv_mem k, by simpa [mul_assoc] using h (S.ours.given.2 ⟨𝔭, s⟩) u f⟩
  obtain ⟨w, 𝔮, ne, t, ⟨good, u', f'⟩, swap⟩ := partner (((Nat.dvd_prime Nat.prime_two).1 S.deg).resolve_left fun e =>
    k ((Subgroup.index_eq_one.1 ((S.index_fixingSubgroupOfFlow S.deg le).trans e)).ge trivial)) 𝔭 s
  obtain ⟨γ, out, rfl⟩ := swap ne s t f f'
  exact ⟨γ * g⁻¹, (mul_mem_iff index).2 (iff_of_false out (mt inv_mem_iff.1 k)), by simpa [mul_assoc] using good (S.ours.given.2 ⟨𝔮, t⟩) _ f'⟩

theorem fixed_eq {U : SubField L} (ρ : Acts Y U) (lo : S.field ≤ U) (hi : U ≤ S.LF) (e : ∀ {ι : Type} [Finite ι] (c) (X : L.Sub ι), ρ c X = S.act c X) :
    ρ.fixed = S.field := by
  have ge : S.field ≤ ρ.fixed := fun _ _ X m => ρ.fixed_apply.2 ⟨lo m, by simpa only [e] using (S.act.fixed_apply.1 (S.le_fixed m)).2⟩
  let E : Above Θ .line := ⟨ρ.fixed, ρ.flow, S.le_field.trans ge, fun u t => by simp [ρ.flow_apply, e, S.spread.act_theta]⟩
  obtain ⟨a, b⟩ := Interpolation.out E S.θ.toLine fun _ _ B m => (S.spread.isCode_act (hi (ρ.fixed_le m))).of_pos (θ := S.θ) (θ' := S.θ.toLine) rfl rfl
    fun z z' p => (e ..).symm.trans ((ρ.apply_of_fixed z m).trans (p ▸ rfl))
  obtain ⟨Ω, cl⟩ := exists_isClosure Θ
  obtain ⟨Z, N, _, le⟩ := (FinitenessCriterion.out E.le (hasPackings Θ.constants_le) (rich E.act.constants_le).swaps a b).exists_cover cl
  have lie : Z.Lie := lie_iff.2 ⟨{1}, by simp, fun S s => S.eq_bot_iff_forall.2 s⟩
  let H := fixingSubgroupOfFlow N ρ.fixed
  have split (g : Z.ker) : ∀ᶠ x in most Θ.primes, x ∈ S.θ.given → ∀ u, Frob N x u → Z.phase u = g → g.1 ∈ H := by
    by_cases k : g.1 ∈ H; · simp [k]
    simp only [H, mem_fixers, not_forall, phase_eq g.2] at k
    obtain ⟨_, _, X, m, n, ne⟩ := k
    refine (S.spread.near_class (hi (ρ.fixed_le m)) n (dist_pos.2 (Ne.symm ne))).mono fun x h o u f p => ((h o u f).ne ?_).elim
    have flow t : ρ (Y.real t) X = N.act (Z.real t) X := N.flow_eq E le m (Flow.line.real t)
    rw [← e, ρ.apply_of_fixed _ m, flow, ← N.act.dist_mul n n _ _ u, inv_mul_cancel, N.act.one_apply n, ← p, Y.pos_inv, S.θ.pos_cls, ← f.2]; rfl
  let H₁ := (S.group N).subgroupOf Z.ker
  have all : (H.subgroupOf Z.ker).subgroupOf H₁ = ⊤ := eq_top_of_isConj fun g => by
    have o := (Z.continuous_phase.subtype_mk (p := (· ∈ Z.ker)) Z.pos_phase).tendsto' g.1.1 g.1 (Subtype.ext (phase_eq g.1.2)) ((isOpen_discrete {g.1}).mem_nhds rfl)
    obtain ⟨t, u, h, p⟩ := (dense_frob N (Q := fun y => y ∈ S.group N → ∃ k ∈ S.group N, k * y * k⁻¹ ∈ H) (S.frob_conj (ge.trans le) lie (Q := (· ∈ H)) <|
      (eventually_all.2 split).mono fun x h o u f => phase_mem_fixingSubgroupOfFlow.1 (h ⟨_, Z.pos_phase u⟩ o u f rfl)) o).exists
    replace p : Z.phase u = g.1.1 := by simpa using congrArg Subtype.val p
    obtain ⟨k, m, n⟩ := h (phase_mem_fixingSubgroupOfFlow.1 (p ▸ g.2))
    refine ⟨_, ?_, (isConj_iff.2 ⟨⟨⟨_, Z.pos_phase k⟩, phase_mem_fixingSubgroupOfFlow.2 m⟩, rfl⟩).symm⟩
    simpa only [map_mul, map_inv, p] using! phase_mem_fixingSubgroupOfFlow.2 n
  refine le_antisymm (fun κ (_ : Finite κ) X m => ?_) ge
  exact mem_of_fixingSubgroupOfFlow S.le_field (ge.trans le) (le m) fun g k p => phase_eq p ▸ all.ge (x := ⟨⟨g, p⟩, k⟩) trivial _ X m (le m)

theorem fixed_all : S.act.fixed = S.field := by
  let U (C : AnyCode S.θ) := S.field ⊔ fieldOf C.A
  have hi C : U C ≤ S.LF := sup_le S.field_le_LF (fieldOf_le_classField C.code)
  obtain ⟨_, M, -, eq, -⟩ := S.exists_cover S.deg
  have stable C c : U C ≤ into (S.act c) (U C) := by
    refine sup_le (fun _ _ X m => ?_) fun _ _ X m => ?_
    · obtain ⟨z, r⟩ := S.spread.surjective M c
      exact into_apply.2 ⟨S.field_le_LF m, le_sup_left (a := S.field) (eq.le (Spread.rel_act r (S.field_le_LF m) (eq.ge m) ▸ M.act.mem z (eq.ge m)))⟩
    · exact into_apply.2 ⟨fieldOf_le_classField C.code m, le_sup_right (a := S.field) (S.spread.act_mem C.code c m)⟩
  let ρ C : Acts Y (U C) := S.act.restrict (le_sup_of_le_right (constants_le_fieldOf _)) (hi C) fun _ _ c X m => (stable C c m).2
  have fixed C := S.fixed_eq (ρ C) le_sup_left (hi C) fun _ _ => rfl
  have galois C : IsGaloisExt S.field (U C) := fixed C ▸ (ρ C).isGaloisExt
  choose G _ _ _ _ _ E using galois
  refine le_antisymm (fun κ (_ : Finite κ) X k => ?_) S.le_fixed
  obtain ⟨m, inv⟩ := S.act.fixed_apply.1 k
  choose C B b d using fun ε : Set.Ioi (0 : ℝ) => (SubField.iSup_directed directed_codes).1 m _ (half_pos ε.2)
  obtain ⟨H, E', -, res⟩ := (Theory.out L).compositum (fun ε => (E (C ε)).some) (fun _ => .refl _) S.field
    (fun _ => rich (Θ.constants_le.trans S.le_field)) fun _ _ _ _ m => m
  have sub ε : U (C ε) ≤ S.field ⊔ ⨆ ε, (PartialFieldEmb.refl (U (C ε))).range := le_sup_of_le_right (le_iSup_of_le ε PartialFieldEmb.range_refl.ge)
  replace b ε : U (C ε) (B ε) := le_sup_right (a := S.field) (b ε)
  have all : (S.field ⊔ ⨆ ε, (PartialFieldEmb.refl (U (C ε))).range) X := ((S.field ⊔ ⨆ ε, (PartialFieldEmb.refl (U (C ε))).range).closed κ).closure_subset <|
    Metric.mem_closure_iff.2 fun ε e => ⟨_, sub _ (b ⟨ε, e⟩), (d ⟨ε, e⟩).trans (half_lt_self e)⟩
  refine E'.fixed_iff.2 ⟨all, fun h => eq_of_forall_dist_le fun ε e => ?_⟩
  lift ε to Set.Ioi (0 : ℝ) using e
  obtain ⟨g, tr⟩ := (ρ (C ε)).action.conjugate (U (C ε)).incl.toPoint ((E (C ε)).some (h.1 ε)).toSitedFieldEmbedding.toPoint fun _ _ _ m =>
    ((E (C ε)).some.fixed_iff.1 ((fixed _).le ((ρ _).fixed_action.le m))).2 _
  have eq : E' h (B ε) = S.act g (B ε) := (res h ε (b ε)).trans (by simpa [Acts.incl_action, b, ρ] using tr ((U (C ε)).toLin (B ε)))
  have := dist_triangle_right (E' h X) (S.act g X) (E' h (B ε))
  rw [(E' h).dist_eq all (sub _ (b ε)), eq, (S.act g).dist_eq m (hi _ (b ε)), inv g g.2] at this
  linarith [d ε]

def galExt : GalExt S.field S.LF Y.ker := S.act.galExt (fun _ _ h => S.faithful (h _)) S.fixed_all

theorem le_of_moves {E : SubField L} (lo : S.field ≤ E) (h : ∀ g ≠ 1, ∃ X : L.Sub Unit, S.LF X ∧ E X ∧ S.act g X ≠ X) : S.LF ≤ E := fun _ _ X m =>
  And.right <| (facts S.galExt (Θ.constants_le.trans S.le_field)).intermediate (le_inf S.field_le_LF lo) inf_le_left m fun g k => by
    obtain rfl : g = 1 := Subtype.ext (by_contra fun n => (h g n).elim fun X ⟨a, b, c⟩ => c (k _ X ⟨a, b⟩))
    exact S.act.one_apply m

theorem eventually_le : ∀ᶠ N in covers Θ, S.LF ≤ N.2.field := by
  choose A a ne using fun g : {g : Y // g ≠ 1} => S.moves g.1 g.2
  obtain ⟨T, c, e⟩ := TopologicalSpace.isOpen_iUnion_countable (fun g => {h | A g h ≠ A g 1}) fun g => isOpen_ne_fun (a g).uniformContinuous.continuous continuous_const
  filter_upwards [eventually_le_covers S.cover, (eventually_countable_ball c).2 fun g _ => eventually_fieldOf_le (a g)] with N x y
  refine S.le_of_moves (S.field_le.trans x) fun g n => ?_
  obtain ⟨k, m, h⟩ := Set.mem_iUnion₂.1 (e.superset (Set.mem_iUnion.2 ⟨⟨g, n⟩, ne ⟨g, n⟩⟩))
  exact ⟨A k 1, code_mem (a k) 1, y k m (fieldOf_self _ 1), by rwa [S.spread.act_code (a k), one_mul]⟩

theorem mem_of_rel (le : S.field ≤ N.field) (r : (z, c) ∈ S.rel N) : z ∈ S.group N := by
  obtain ⟨w, s⟩ := S.spread.surjective N (Y.real (-Y.pos c / 2))
  have t := mul_mem r (mul_mem s s)
  simp only [Prod.mk_mul_mk] at t
  have p : Y.pos (c * (Y.real (-Y.pos c / 2) * Y.real (-Y.pos c / 2))) = 0 := by simp
  refine (mul_mem_cancel_right ((mul_mem_iff (a := w) (S.index_dvd S.deg le)).2 .rfl)).1 (mem_fixers.2 fun _ _ X m n => ?_)
  rw [phase_eq ((Spread.rel_pos t).trans p), Spread.rel_act t (S.field_le_LF m) n]
  exact (S.act.fixed_apply.1 (S.le_fixed m)).2 _ p

open scoped Classical in
variable (N) in
def art (z : Z) : Y := if h : ∃ c, (z, c) ∈ S.rel N then h.choose else 1

section
variable (le : S.LF ≤ N.field)
include le

theorem existsUnique_rel (m : z ∈ S.group N) : ∃! c, (z, c) ∈ S.rel N := by
  refine existsUnique_of_exists_of_unique ?_ fun c d r s => div_eq_one.1 (S.faithful fun X m => by
    simpa [N.act.one_apply (le m)] using (Spread.rel_act (z := z / z) (c := c / d) (div_mem r s) m (le m)).symm)
  obtain ⟨w, r⟩ := S.spread.surjective N (Y.real (Z.pos z))
  have l := S.field_le_LF.trans le
  obtain ⟨g, e⟩ := S.galExt.conjugate (S.act (Y.real (Z.pos z))) ((N.act z).restrict le) fun _ _ X k => by
    rw [PartialFieldEmb.restrict_apply, ← Spread.rel_act r (S.field_le_LF k) (l k), act_fixingSubgroupOfFlow m k (l k), act_fixingSubgroupOfFlow (S.mem_of_rel l r) k (l k), Spread.rel_pos r, Y.pos_real]
  exact ⟨g * Y.real (Z.pos z), by simp [Y.mem_ker.1 g.2], fun _ _ X k _ => (e k).trans (S.act.apply_apply _ _ k)⟩

theorem rel_artinMap (m : z ∈ S.group N) : (z, S.art N z) ∈ S.rel N := by
  have h := (S.existsUnique_rel le m).exists
  simpa only [art, h, dite_true] using h.choose_spec

theorem art_eq_of_mem_rel (r : (z, c) ∈ S.rel N) : S.art N z = c := have m := S.mem_of_rel (S.field_le_LF.trans le) r; (S.existsUnique_rel le m).unique (S.rel_artinMap le m) r

theorem artinMap_level_mul (m : z ∈ S.group N) (n : w ∈ S.group N) : S.art N (z * w) = S.art N z * S.art N w := S.art_eq_of_mem_rel le (mul_mem (S.rel_artinMap le m) (S.rel_artinMap le n))

def artinHom : S.group N →ₜ* Y :=
  let f : S.group N →* Y := .mk' (S.art N ·) fun a b => S.artinMap_level_mul le a.2 b.2
  ⟨f, continuous_of_continuousAt_one f <| by
    rw [ContinuousAt, map_one]
    exact S.tendsto_one (((Z.continuous_pos.comp continuous_subtype_val).tendsto' (1 : S.group N) 0 Z.pos_one).congr fun z => Spread.rel_pos (S.rel_artinMap le z.2))
      fun X m => ((N.act.tendsto_one (le m)).comp (continuous_subtype_val.tendsto (1 : S.group N))).congr fun z => Spread.rel_act (S.rel_artinMap le z.2) m (le m)⟩

theorem artin_frob_near_cls {V : Set Y} (o : V ∈ 𝓝 1) : ∀ᶠ x in most Θ.primes, x ∈ S.θ.given → ∀ u, Frob N x u → u ∈ S.group N ∧ (S.art N u)⁻¹ * S.θ.cls x ∈ V := by
  have near := S.tendsto_one (l := comap Prod.fst (most Θ.primes) ⊓ 𝓟 {a : _ × Z | a.1 ∈ S.θ.given ∧ Frob N a.1 a.2 ∧ a.2 ∈ S.group N})
    (g := fun a => (S.art N a.2)⁻¹ * S.θ.cls a.1)
    (tendsto_nhds_of_eventually_eq (eventually_inf_principal.2 (.of_forall fun a ⟨_, f, m⟩ => by simp [← Spread.rel_pos (S.rel_artinMap le m), f.2, S.θ.pos_cls])))
    (fun X k => Metric.tendsto_nhds.2 fun ε e => eventually_inf_principal.2 (((S.spread.near_class k (le k) e).comap _).mono fun a h ⟨g, f, m⟩ => by
      have := h g _ f
      rwa [Spread.rel_act (z := a.2⁻¹) (c := (S.art N a.2)⁻¹) (inv_mem (S.rel_artinMap le m)) k (le k), ← S.act.dist_mul k k _ _ (S.θ.cls a.1), inv_mul_cancel, S.act.one_apply k] at this)) o
  filter_upwards [eventually_comap.1 (eventually_inf_principal.1 near), most_le_likely (S.frob_fixes S.deg (S.field_le_LF.trans le))] with x h split g u f
  have m := (split u f).2 (S.ours.given.1 g)
  exact ⟨m, h (x, u) rfl ⟨g, f, m⟩⟩

end

omit [HasCopies L] in
theorem extension [Integers.Large L] {L' : Lin} [World L'] [Sheaves L'] [Places L'] [Integers.Large L'] (φ : Ext L L') (slopes : φ.KeepsSlopes)
    (S' : Setup (Θ.map φ.weak) q (φ.div <| div ·)) :
    S'.LF = constants L' ⊔ S.LF.image φ.toFieldEmbedding ∧ ∀ {ι : Type} [Finite ι] (c) {X : L.Sub ι}, S.LF X → S'.act c (φ X) = φ (S.act c X) := by
  have up {ι : Type} [Finite ι] {X : L.Sub ι} (m : S.LF X) : S'.LF (φ X) ∧ ∀ c, S'.act c (φ X) = φ (S.act c X) := by
    have a := S.ours.isCode_map φ S'.ours (S.spread.isCode_act m)
    simpa only [one_mul, S.act.one_apply m] using And.intro (code_mem a 1) (S'.spread.act_code a · 1)
  set E := constants L' ⊔ S.LF.image φ.toFieldEmbedding
  have mem {ι : Type} [Finite ι] {X : L.Sub ι} (m : S.LF X) : E (φ X) := le_sup_right (a := constants L') (b := S.LF.image φ.toFieldEmbedding) ⟨X, m, rfl⟩
  refine ⟨le_antisymm (S'.le_of_moves ?_ fun g n => ?_) (sup_le S'.act.constants_le fun _ _ _ ⟨X, m, e⟩ => e ▸ (up m).1), fun c _ m => (up m).2 c⟩
  swap
  · contrapose! n; exact S.faithful fun X m => φ.eq_iff.1 (((up m).2 g).symm.trans (n _ (up m).1 (mem m)))
  have lo : (Θ.map φ.weak).field ≤ E := fieldOf_le.2 ⟨le_sup_left, fun t => mem (le_classField (Θ.mem t))⟩
  refine fun _ _ X m => And.left <| mem_of_fixingSubgroupOfFlow (E := E ⊓ S'.field) (le_inf lo S'.le_field) (inf_le_right.trans S'.field_le) (S'.field_le m) fun g k p => ?_
  suffices g ∈ S'.group S'.cover from phase_eq p ▸ this _ X m (S'.field_le m)
  by_contra out
  refine out ((Subgroup.index_eq_one.1 ?_).ge trivial)
  rw [S'.index_fixingSubgroupOfFlow S.deg S'.field_le, ← S.index_fixingSubgroupOfFlow S.deg S.field_le, Subgroup.index_eq_one, eq_top_iff]
  refine fun z _ => mem_fixers.2 fun _ _ X m n => ?_
  have l := S.field_le_LF m
  have m' : S'.field (φ X) := S'.fixed_all.le (S'.act.fixed_apply.2 ⟨(up l).1, fun g p => by rw [(up l).2, (S.act.fixed_apply.1 (S.le_fixed m)).2 g p]⟩)
  have sub : S'.group S'.cover ≤ fixingSubgroupOfFlow S'.cover (E ⊓ S'.field) := fun _ h => mem_fixers.2 fun _ _ X m => h _ X m.2
  have base := S'.cover.fixed (S'.field_le m') fun h p => phase_eq p ▸ mem_fixers.1 ((em (h ∈ S'.group S'.cover)).elim (sub ·) fun o =>
    (mul_mem_cancel_left k).1 (sub ((mul_mem_iff (S'.index_dvd S.deg S'.field_le)).2 (iff_of_false out o)))) _ _ ⟨mem l, m'⟩ (S'.field_le m')
  obtain ⟨Ω, cl⟩ := exists_isClosure Θ
  obtain ⟨G, _, _, _, _, _, ⟨A⟩⟩ := cl.1
  obtain ⟨-, A', e⟩ := (fieldOfIntegers.2 L Θ).2.2.2 A cl L' φ slopes
  have o := le_closure_of_galois cl S.cover.isGaloisExt n
  exact (S.cover.act.fixed_apply.1 (S.cover.le_fixed (A.fixed_iff.2 ⟨o, fun g => φ.eq_iff.1 ((e _ g X o).symm.trans ((A'.fixed_iff.1 base).2 g))⟩))).2 _ (Flow.pos_phase ..)

end Setup
end Maass.Legs.ReciprocityClassField.ClassField

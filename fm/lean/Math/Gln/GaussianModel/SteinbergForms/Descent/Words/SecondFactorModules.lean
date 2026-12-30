import Gln.GaussianModel.SteinbergForms.Descent.Words.LangtonCommonField
import Gln.GaussianModel.SteinbergForms.Descent.Words.Alphabet

noncomputable section

namespace SteinbergForms.ModuleWords
open GaussianFoundations GaussianFoundations.Galois Maass Finset Descent
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {K α : Type} [Fintype K] [DecidableEq K] {h s d : ℕ} {Y : α → Diagram Ω (Finset K)} {rest : Set Site} {zone : K → Set Site}
  {k 𝔽 𝕟 : SubField Ω} {μ B B' ε η size : ℝ}
set_option linter.unusedSectionVars false

theorem homol_congr {I : Type} [Fintype I] [DecidableEq I] {U V : Finset I → Obj Ω} {F q a} (e : ∀ w ∈ F, U w.toFinset = V w.toFinset) : homol q U F a = homol q V F a := by
  have k {G} (l : G ⊆ F) : src U G = src V G ∧ nullSubspace U G = nullSubspace V G := by
    classical
    constructor <;> exact congrArg total (funext fun w => ite_congr rfl (fun m => by rw [e w (l m)]) fun _ => rfl)
  simp only [homol, ModuleWords.size, rank, k .rfl, fun a => k (G := deg F a) fun _ => And.left]

@[simps] def Cube.Face.all (C : Type) [DecidableEq C] : Cube.Face C C := ⟨.refl _, ∅, ∅, ∅, le_rfl, by simp, by simp⟩

variable (σ : Sample h s d Y rest zone k 𝔽 𝕟 μ B ε η size)

variable (B') in
structure Twin where
  (space ρ : Ω.Sub Unit)
  X : Cube Ω (Fin h × Fin s)
  u : ℝ
  (priv mark : Set Site)
  q : Fin h × Fin s → Ω.Map Unit Unit
  Φ : Ω.Sub (Word (Letter h s) ⊕ Unit)
  top_eq (a : α) (S : Finset K) : (Y a).top S = space
  lies (a : α) : (Y a).LiesOn fun S => rest ∪ ⋃ j ∈ S, zone j
  pos : 0 < u
  subset : σ.all ⊆ priv
  top : On (priv \ σ.all) X.space ∧ ∀ j, On (priv \ σ.all) (X.x j)
  rel (S : Finset (Fin h × Fin s)) : On ((priv ∪ mark) \ σ.all) (X.rel S)
  mem : ∀ C ∈ [k.toClass, Apart Φ], C X.space ∧ (∀ S, C (X.rel S)) ∧ ∀ j, C (X.x j) ∧ C (q j).graph
  packing : IsPacking Φ ∧ k Φ ∧ On (priv \ σ.all) Φ
  on_ρ : On (priv ∪ mark) ρ ∧ (∀ j, On (σ.own j)ᶜ ρ) ∧ ∀ j, On (X.sites j)ᶜ ρ
  on_q (j : Fin h × Fin s) : On (priv \ σ.all ∪ zone (σ.pick j)) (q j).graph ∧ (q j).image X.space ≤ X.space ∧ (∀ i ≠ j, Indep (q j).graph (X.x i)) ∧
    ∀ S, j ∉ S → Indep (q j).graph (X.rel S)
  bound (S : Finset (Fin h × Fin s)) : X.rank S ∅ ≤ B' * u
  vanishes : X.Vanishes d (ε * u)
  lifts (a : α) {j : Fin h × Fin s} {S : Finset K} {T : Finset (Fin h × Fin s)} : σ.pick j ∈ S → j ∈ T → letI Z := (Y a).obj S * .of X.space (X.rel T)
    letI δ := ε * ((Y a).unit * μ ^ #S * (u * X.μ ^ #T))
    exc ((1 + q j).image Z.top) (Z.rel ⊔ Z.top ⊓ ρ) ≤ δ ∧ exc ((q j).image (Z.top ⊓ ρ)) Z.rel ≤ δ

namespace Sample

theorem sites_subset (S) : σ.sites S ⊆ σ.all := Set.subset_union_of_subset_left (σ.mono (subset_univ S)) _
theorem own_subset_all (j) : σ.own j ⊆ σ.all := Set.subset_union_of_subset_right (Set.subset_iUnion ..) _
theorem on_x (j) : On (σ.own j) (σ.x j) := (σ.x_spec j).2.1

def sections : Mod Ω (Letter h s) :=
  ⟨fun t => ⟨(t.toLeft.map σ.pick).inf σ.x, ⊥, bot_le⟩, fun _ _ l => inf_mono (map_subset_map.2 (toLeft_subset_toLeft l)), antitone_const⟩

theorem sections_in {C : Class Ω} {t} (h : ∀ j, .inl j ∈ t → C (σ.x (σ.pick j))) : (σ.sections t).In C :=
  ⟨C.finsetInf (forall_mem_map.2 fun j m => h j (mem_toLeft.1 m)), C.bot⟩

theorem sections_off (t : Finset (Letter h s)) : (σ.sections t).In (On (σ.all \ σ.sites t.toLeftᶜ)) :=
  σ.sections_in fun j m => On.mono (σ.on_x _) (Set.subset_sdiff.2 ⟨σ.own_subset_all _, (σ.off (by simpa)).symm⟩)

def mod (D : Diagram Ω (Finset (Letter h s))) : Mod Ω (Letter h s) := ⟨(D.obj ·ᶜ), D.top_mono.comp_antitone compl_anti, D.bot_mono.comp_antitone compl_anti⟩ * σ.sections

theorem mod_on {D : Diagram Ω (Finset (Letter h s))} (o : D.LiesOn (σ.sites ·.toLeft)) (t) : (σ.mod D t).In (On σ.all) :=
  .mul (.on ⟨(o _).1, (o _).2⟩ (σ.sites_subset _)) ((σ.sections_off t).on Set.sdiff_subset)

theorem assoc {D N : Obj Ω} {t : Finset (Letter h s)} (a : D.In (On (σ.sites t.toLeftᶜ))) (b : N.In (On σ.allᶜ)) : D * σ.sections t * N = σ.sections t * N * D :=
  (Obj.mul_assoc (((σ.sections_off t).on (Set.sdiff_subset_compl ..)).pair.apart a.pair).symm (b.pair.apart (a.on (σ.sites_subset _)).pair).symm
    (b.pair.apart ((σ.sections_off t).on Set.sdiff_subset).pair).symm).trans (mul_comm ..)

end Sample

theorem toLeft_compl (t : Finset (Letter h s)) : tᶜ.toLeft = t.toLeftᶜ := by ext; simp

namespace Twin
variable {σ} (w : Twin B' σ) (a : α) {D : Diagram Ω (Finset (Letter h s))}

def cube : Cube Ω K :=
  have off {j S} (n : j ∉ S) : rest ∪ ⋃ i ∈ S, zone i ⊆ (σ.own j)ᶜ := Set.union_subset (σ.x_spec j).2.2.2.2.subset_compl_right
    (Set.iUnion₂_subset fun i m => (σ.x_spec i).2.2.2.1.trans (σ.disjoint (ne_of_mem_of_not_mem (s := (S : Finset K)) m n)).subset_compl_right)
  ⟨w.space, (Y a).bot, σ.x, μ, σ.own, σ.pos, (Y a).bot_mono, σ.disjoint, σ.on_x, (σ.x_spec · |>.2.2.1), fun j => w.top_eq a ∅ ▸ On.mono (w.lies a ∅).1 (off (notMem_empty j)),
    fun n => On.mono (w.lies a _).2 (off n), fun S => .of_le (w.top_eq a S ▸ (Y a).bot_le S)⟩

theorem obj_eq (S) : (Y a).obj S = .of (w.cube a).space ((w.cube a).rel S) :=
  Obj.ext (w.top_eq a S) (inf_eq_right.2 (((Y a).bot_le S).trans_eq (w.top_eq a S))).symm

abbrev N : Mod Ω (Letter h s) := w.X.mod _ (.all _)
abbrev Q : Letter h s → Ω.Map Unit Unit := Sum.elim w.q 0
def unit : ℝ := w.u * w.X.unit (.all _)
theorem unit_pos : 0 < w.unit := mul_pos w.pos (Cube.unit_pos ..)

theorem N_on (t) : (w.N t).In (On ((w.priv ∪ w.mark) \ σ.all)) := have l := Set.sdiff_subset_sdiff_left (t := σ.all) (Set.subset_union_left (s := w.priv) (t := w.mark))
  w.X.mod_in _ (On.mono w.top.1 l) (w.rel _) fun j _ => On.mono (w.top.2 j) l

theorem N_top (t) : On (w.priv \ σ.all) (w.N t).top := Class.inf _ w.top.1 (Class.finsetInf _ fun j _ => w.top.2 j)

theorem Q_on : ∀ j, (On w.priv).HasMap (w.Q j) :=
  Sum.rec (fun j => On.mono (w.on_q j).1 (Set.union_subset Set.sdiff_subset ((σ.x_spec _).2.2.2.1.trans ((σ.own_subset_all _).trans w.subset)))) fun _ => .zero

theorem N_off (t) : (w.N t).In (On σ.allᶜ) := (w.N_on t).on (Set.sdiff_subset_compl ..)

theorem N_mem {C} (m : C ∈ [k.toClass, Apart w.Φ]) : (∀ t, (w.N t).In C) ∧ ∀ j, C.HasMap (w.Q j) :=
  have ⟨a, b, c⟩ := w.mem C m; ⟨fun _ => w.X.mod_in _ a (b _) fun j _ => (c j).1, Sum.rec (c · |>.2) fun _ => .zero⟩

theorem N_acts : Acts w.Q w.N := w.X.acts _ (w.on_q · |>.2.1) (w.on_q · |>.2.2.1) (w.on_q · |>.2.2.2)
theorem N_le (t) : (w.N t).dim ≤ B' * w.unit := by rw [Cube.dim_mod, unit, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (w.bound _) (Cube.unit_pos ..).le

theorem q_off {j U} (l : U ⊆ σ.all) (n : Disjoint U (σ.own (σ.pick j))) : On Uᶜ (w.q j).graph :=
  On.compl (w.on_q j).1 ((Set.disjoint_sdiff_right.mono_left l).union_right (n.mono_right (σ.x_spec _).2.2.2.1))

theorem indep_x (j i) (n : i ≠ σ.pick j) : Indep (w.q j).graph (σ.x i) := (On.indep_compl (σ.on_x i) (w.q_off (σ.own_subset_all i) (σ.disjoint n))).symm

theorem acts : Acts w.Q σ.sections := ⟨⟨Mod.top_anti _, by
  rintro (j | j) t n
  exacts [((w.q j).image_mono σ.sections.top_le).trans (image_le (Indep.symm (σ.sections_in (C := Apart _) fun i m =>
    (w.indep_x j _ (σ.pick.injective.ne fun e => n (e ▸ m))).symm).top)), by simp]⟩, Mod.rel_anti _, by simp [Sample.sections]⟩

theorem acts_mod (o : D.LiesOn (σ.sites ·.toLeft)) : Acts w.Q (σ.mod D) := by
  have i {j t} {X : Ω.Sub Unit} (o : On (σ.sites (insert (.inl j) t : Finset (Letter h s))ᶜ.toLeft) X) :=
    image_le (On.indep_compl o (w.q_off (j := j) (σ.sites_subset _) (σ.off (by simp)))).symm
  refine .mul ⟨⟨Mod.top_anti _, ?_⟩, Mod.rel_anti _, ?_⟩ w.acts <;> rintro (j | j) t -
  exacts [(i (o _).1).trans (D.top_mono (compl_anti (subset_insert ..))), by simp, (i (o _).2).trans (D.bot_mono (compl_anti (subset_insert ..))), by simp]

include w a in
theorem dim_sections (t) : (σ.sections t).dim = μ ^ #t.toLeft := (excess_bot₂ _).trans (((w.cube a).rk_inf _).trans (by rw [card_map]; rfl))

include w a in
theorem dim_mod (o : D.LiesOn (σ.sites ·.toLeft)) (t) : (σ.mod D t).dim = D.rank tᶜ / μ ^ #t.toLeftᶜ * (D.unit * μ ^ (h * s)) := by
  refine (Obj.dim_mul ⟨(o tᶜ).1, (o tᶜ).2⟩ (by simpa only [toLeft_compl] using (σ.sections_off t).on (Set.sdiff_subset_compl ..))).trans ?_
  have := σ.pos; have := D.unit_pos
  rw [w.dim_sections a, show h * s = #t.toLeftᶜ + #t.toLeft by simp, Diagram.rank, pow_add]; field_simp; rfl

include w in
theorem defect {i : Fin h → Fin s} {f l : List (Letter h s)} (e : f = .ofFn (fun b => .inl (b, i b)) ++ .ofFn .inr) (r : f.Sublist l) (nd : l.Nodup) (n) :
    homol 0 (σ.mod (σ.flat a)) (pattern l f) n ≤ η * ((σ.flat a).unit * μ ^ (h * s)) := by
  let D := σ.flat a; let x : Letter h s → _ := Sum.elim (σ.x <| σ.pick ·) ⊤; let u := l.toFinset \ f.toFinset
  have inf (t : Finset (Letter h s)) : (σ.sections t).top = t.inf x := by ext; simp [Sample.sections, x, -mem_map, forall_mem_map]
  let V : Mod Ω (Letter h s) := ⟨fun t => ⟨D.top tᶜ ⊓ (t ∩ f.toFinset).inf x, D.bot tᶜ ⊓ (t ∩ f.toFinset).inf x, inf_le_inf_right _ (D.bot_le _)⟩,
    fun _ _ l => inf_le_inf (D.top_mono (compl_anti l)) (inf_mono (inter_subset_inter_right l)),
    fun _ _ l => inf_le_inf (D.bot_mono (compl_anti l)) (inf_mono (inter_subset_inter_right l))⟩
  let U : Mod Ω (Letter h s) := ⟨(V <| · ∪ u), fun _ _ l => V.top_anti (union_subset_union_left l), fun _ _ l => V.rel_anti (union_subset_union_left l)⟩
  have same (v) (m : v ∈ pattern l f) : U v.toFinset = V v.toFinset := congrArg V (union_eq_left.2 fun k => by simpa [u] using m.2 k)
  have o (t) : (U t).In (On (⋃ j ∈ u.toLeft, σ.own (σ.pick j))ᶜ) := by
    have a : Disjoint (⋃ j ∈ u.toLeft, σ.own (σ.pick j)) (σ.sites (t ∪ u)ᶜ.toLeft) := Set.disjoint_iUnion₂_left.2 fun j m => (σ.off (by simp [mem_toLeft.1 m])).symm
    have b := (σ.sections_in (t := (t ∪ u) ∩ f.toFinset) (C := On (⋃ j ∈ u.toLeft, σ.own (σ.pick j))ᶜ) fun j m => On.compl (σ.on_x _) (Set.disjoint_iUnion₂_left.2
      fun i n => σ.disjoint (σ.pick.injective.ne fun e => (mem_sdiff.1 (mem_toLeft.1 n)).2 (e ▸ mem_of_mem_inter_right m)))).top
    rw [inf] at b; exact ⟨Class.inf _ (On.compl ((σ.flat_spec _).1 _).1 a) b, Class.inf _ (On.compl ((σ.flat_spec _).1 _).2 a) b⟩
  have all (j) : .inr j ∈ l := r.subset (by simp [e])
  rw [homol_congr (V := (U * .const (σ.sections u) : Mod ..)) fun v m => by
    have : v.toFinset.inf x = (v.toFinset ∩ f.toFinset).inf x ⊓ u.inf x := by
      rw [← inf_union]; congr 1; ext k; have := m.2 k; have := m.1.subset (a := k); simp [u]; tauto
    rw [Mod.mul_apply, same v m]; ext : 1 <;> simp [Sample.mod, Obj.mul_rel, inf, this, show ∀ t, (σ.sections t).rel = ⊥ from fun _ => rfl, V, inf_assoc, Diagram.obj, D]]
  have := σ.pos
  grw [homol_mul_const o (σ.sections_in fun j m => by rw [compl_compl]; exact On.mono (σ.on_x _) (Set.subset_iUnion₂_of_subset j (mem_toLeft.2 m) .rfl)), w.dim_sections a,
    homol_congr same, homol_le_koszul (x := x) D r nd (fun _ => rfl) fun _ => rfl, Cx.h_le_size, show l.toFinsetᶜ = l.toFinset.toLeftᶜ.disjSum ∅ by ext (_ | _) <;> simp [all]]
  nth_rw 1 [e]; grw [σ.defect a i _ fun b => by simpa using r.subset (by simp [e])]
  have : #u.toLeft + h = #l.toFinset.toLeft := by
    rw [← card_sdiff_add_card_eq_card (toLeft_subset_toLeft (show f.toFinset ⊆ l.toFinset from fun _ => by simpa using (r.subset ·))), ← toLeft_sdiff,
      show f.toFinset.toLeft = univ.image fun b => (b, i b) by ext; simp [e], card_image_of_injective _ fun _ _ => congrArg Prod.fst, card_fin]
  rw [show h * s = #l.toFinset.toLeftᶜ + #l.toFinset.toLeft by simp, ← this]; apply le_of_eq; ring

include w in
theorem Y_on {S} {U} (r : rest ⊆ U) (l : ∀ j ∈ S, σ.own j ⊆ U) : ((Y a).obj S).In (On U) :=
  .on ⟨(w.lies a S).1, (w.lies a S).2⟩ (Set.union_subset r (Set.iUnion₂_subset fun j m => (σ.x_spec j).2.2.2.1.trans (l j m)))

include w in
theorem Y_all (S) : ((Y a).obj S).In (On σ.all) := w.Y_on a (σ.rest_subset.1.trans (σ.sites_subset _)) fun _ _ => σ.own_subset_all _

variable (z : Cube.Face K (Fin h × Fin s))

abbrev split : Mod Ω (Letter h s) := (w.cube a).mod _ z
def us : ℝ := (Y a).unit * (w.cube a).unit z
theorem secondFactorConstant_pos : 0 < w.us a z := mul_pos (Y a).unit_pos (Cube.unit_pos ..)

theorem split_on (t) : (w.split a z t).In (On σ.all) :=
  Cube.mod_in _ _ (w.obj_eq a ∅ ▸ w.Y_all a ∅).top (w.Y_all a _).rel fun j _ => On.mono (σ.on_x j) (σ.own_subset_all j)

variable {z} (e : z.e = σ.pick)
include e

theorem acts_split : Acts w.Q (w.split a z) :=
  have i {j S} (n : σ.pick j ∉ S) := w.Y_on a (S := S) (U := σ.all \ σ.own (σ.pick j))
    (Set.subset_sdiff.2 ⟨σ.rest_subset.1.trans (σ.sites_subset _), (σ.x_spec _).2.2.2.2⟩) fun _ m => Set.subset_sdiff.2 ⟨σ.own_subset_all _, σ.disjoint (ne_of_mem_of_not_mem m n)⟩
  have o {j} := w.q_off (j := j) Set.sdiff_subset Set.disjoint_sdiff_left
  Cube.acts _ _ (fun _ => image_le (On.indep_compl (w.obj_eq a ∅ ▸ i (notMem_empty _)).top o).symm) (e ▸ w.indep_x) fun _ _ n => (On.indep_compl (i (e ▸ n)).rel o).symm

theorem exists_factor (t) : letI Z := (Y a).obj (z.corner t) * .of w.X.space (w.X.rel t.toLeftᶜ); letI V := (w.split a z * w.N : Mod ..) t
    ∃ X, V.top = Z.top ⊓ X ∧ Z.rel ⊓ X ≤ V.rel ∧ (z.c = ∅ → V.rel = Z.rel ⊓ X) ∧ On w.priv X ∧ Z.In (Apart X) ∧ Indep w.ρ X ∧ (∀ j, .inl j ∉ t → Indep (w.q j).graph X) ∧
      (Y a).unit * μ ^ #(z.corner t) * (w.u * w.X.μ ^ #t.toLeftᶜ) * rk X = w.us a z * w.unit := by
  let X := (t.toLeft.map z.e ∪ z.f).inf σ.x; let X' := t.toLeft.inf w.X.x
  have o : On σ.all X := Class.finsetInf _ fun j _ => On.mono (σ.on_x j) (σ.own_subset_all j)
  have o' : On (w.priv \ σ.all) X' := Class.finsetInf _ fun j _ => w.top.2 j
  have i {A B : Ω.Sub Unit} {U} (a : On σ.all A) (b : On (U \ σ.all) B) := On.indep a b Set.disjoint_sdiff_right
  have y := w.Y_all a (z.corner t); rw [w.obj_eq] at y ⊢
  have y₁ : (Obj.of (w.cube a).space ((w.cube a).rel (z.corner t))).In (Apart X) :=
    .of ((w.cube a).indep fun k _ => Cube.off_space _ k).symm ((w.cube a).indep fun k m => Cube.off_rel _ (disjoint_left.1 (z.apart t) m)).symm
  have n₁ : (Obj.of w.X.space (w.X.rel t.toLeftᶜ)).In (Apart X) := .of (i o w.top.1).symm (i o (w.rel _)).symm
  have n₂ : (Obj.of w.X.space (w.X.rel t.toLeftᶜ)).In (Apart X') := .of (w.X.indep fun k _ => w.X.off_space k).symm (w.X.indep fun k m => w.X.off_rel (notMem_compl.2 m)).symm
  have y₂ : Obj.In _ (Apart (X ⊓ X')) := ⟨Indep.inf_right y₁.top (i y.top o'), Indep.inf_right y₁.rel (i y.rel o')⟩
  have n : Obj.In _ (Apart (X ⊓ X')) := ⟨Indep.inf_right n₁.top n₂.top, Indep.inf_right n₁.rel n₂.rel⟩
  have k : (Obj.of (w.cube a).space ((w.cube a).rel (z.corner t)) * .of w.X.space (w.X.rel t.toLeftᶜ)).rel ⊓ (X ⊓ X') =
      ((w.cube a).obj (t.toLeft.map z.e ∪ z.f) (z.corner t) ∅ * w.N t).rel := by
    rw [Obj.mul_rel, Indep.sup_inf (Indep.inf_left y₂.rel n.top) (Indep.inf_left y₂.top n.rel)]
    simp only [Obj.mul_rel, Cube.mod, Cube.obj, Obj.of_rel, Obj.of_top, Cube.Face.corner, Cube.Face.all, map_refl, union_empty, sup_empty, sup_bot_eq]
    change _ = _ ⊓ X ⊓ _ ⊓ (_ ⊓ X') ⊔ _ ⊓ X ⊓ (_ ⊓ X' ⊓ _); ac_rfl
  refine ⟨X ⊓ X', by simp [Cube.mod, Cube.obj]; exact inf_inf_inf_comm .., k.trans_le (sup_le_sup_right (inf_le_inf_right _ (inf_le_inf_left _ (by simp))) _),
    fun c => by rw [k, ← c]; rfl, Class.inf _ (On.mono o w.subset) (On.mono o' Set.sdiff_subset), y₂.mul n,
    (((w.cube a).indep fun j _ => w.on_ρ.2.1 j).inf_left (w.X.indep fun j _ => w.on_ρ.2.2 j)).symm, fun j n => .symm (.inf_left
      ((Apart _).finsetInf fun i m => (w.indep_x j i (ne_of_mem_of_not_mem m (e ▸ z.notMem n))).symm)
      ((Apart _).finsetInf fun i m => ((w.on_q j).2.2.1 i (ne_of_mem_of_not_mem m (by simpa))).symm)), ?_⟩
  rw [(i o o').rk_inf, us, unit, Cube.unit_eq _ z t, Cube.unit_eq _ (.all _) t]; simp [Cube.Face.corner, cube, X, X']; ring

theorem splits {j t} (n : .inl j ∉ t) : letI V := w.split a z * w.N
    exc ((1 + w.q j).image (V (insert (.inl j) t)).top) (V.mod w.ρ t).rel ≤ ε * (w.us a z * w.unit) ∧
      exc ((w.q j).image ((V (insert (.inl j) t)).top ⊓ w.ρ)) (V t).rel ≤ ε * (w.us a z * w.unit) := by
  obtain ⟨X, top, rel, -, -, i, ρ, q, u⟩ := w.exists_factor a e t
  have ⟨x, y⟩ := w.lifts a (e ▸ z.mem n) (show j ∈ t.toLeftᶜ by simpa)
  have l := ((w.split a z * w.N).top_le (k := .inl j)).trans_eq top
  rw [← u, ← mul_assoc ε]
  exact ⟨(excess_image_le_mul_rank l ((Indep.sup_inf i.rel (.inf_left i.top ρ)).trans_le (sup_le_sup rel (by rw [inf_right_comm, ← top])))
    (Class.HasMap.add (P := Apart X) .one (q j n)) i.top (.sup_left i.rel (.inf_left i.top ρ))).trans (mul_le_mul_of_nonneg_right x (rk_nonneg _)),
    (excess_image_le_mul_rank ((inf_le_inf_right _ l).trans_eq (inf_right_comm ..)) rel (q j n) (.inf_left i.top ρ) i.rel).trans (mul_le_mul_of_nonneg_right y (rk_nonneg _))⟩

theorem solves {i j t} (n : .inl i ∉ insert (.inl j) t) (m : .inl j ∉ t) : letI V := w.split a z * w.N
    exc ((w.q j * (1 + w.q i)).image (V (insert (.inl i) (insert (.inl j) t))).top) (V t).rel ≤ 2 * ε * (w.us a z * w.unit) := by
  have x := (w.splits a e n).1; have y := (w.splits a e m).2; have r := ((w.acts_split a e).mul w.N_acts).rel.image m
  generalize w.split a z * w.N = V at x y r
  rw [Lin.Map.mul_eq_comp, Lin.Map.image_comp, mul_assoc, two_mul]
  refine (excess_triangle₄ _ _ _).trans (add_le_add (((w.q j).excess_image_le₄ ..).trans x) ?_)
  rw [Mod.mod_rel, Lin.Map.image_sup]; exact (excess_sup_le₂ ..).trans (add_le_of_nonpos_of_le (excess_eq_zero₂.2 r).le y)

end Twin
end SteinbergForms.ModuleWords

import Gln.GaussianModel.MaassForms.Curve.GroundField
import Gln.GaussianModel.MaassForms.Curve.Extension.Ultraproduct

noncomputable section

namespace Maass

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function GenericPoints

variable {k Ω Ω' : Lin} [Tensor k] [Tensor Ω] [Tensor Ω'] {G : HaarGroup} {P P' P'' : Type} [MulAction G P] [MulAction G P'] [MulAction G P'']

namespace Divisor

variable (i : P →[G] P') (h : Injective i)

def push (E : Divisor G P) : Divisor G P' := ⟨extend i E 0, fun y => by classical rw [extend_def]; split <;> simp,
  fun y => by
    obtain ⟨x, rfl⟩ | n := em (∃ x, i x = y)
    · simpa only [← map_smul, h.extend_apply] using E.continuous_orbit x
    exact (continuous_const (y := 0)).congr fun g => (extend_apply' E (0 : P' → ℝ) _ fun ⟨x, e⟩ => n ⟨g⁻¹ • x, by simp [e]⟩).symm,
  by
    filter_upwards [compl_image_mem_far i E.eventually_zero] with y m
    obtain ⟨x, rfl⟩ | n := em (∃ x, i x = y)
    exacts [(h.extend_apply ..).trans (by_contra fun n => m ⟨x, n, rfl⟩), extend_apply' _ _ _ n]⟩

@[simp] theorem push_apply (E : Divisor G P) (x) : E.push i h (i x) = E x := h.extend_apply ..
theorem push_apply_of_notMem (E : Divisor G P) {y} (n : y ∉ Set.range i) : E.push i h y = 0 := extend_apply' _ _ _ n
theorem mem_range_of_push {E : Divisor G P} {y} (n : E.push i h y ≠ 0) : y ∈ Set.range i := not_imp_comm.1 (push_apply_of_notMem i h E) n

theorem push_eq {E : Divisor G P} {E' : Divisor G P'} (a : ∀ x, E' (i x) = E x) (b : ∀ y ∉ Set.range i, E' y = 0) : E.push i h = E' := by
  ext y; obtain ⟨x, rfl⟩ | n := em (y ∈ Set.range i)
  exacts [by simp [a], by rw [b y n, push_apply_of_notMem i h E n]]

@[simp] theorem push_zero : (0 : Divisor G P).push i h = 0 := push_eq i h (by simp) (by simp)
@[simp] theorem push_add (E E' : Divisor G P) : (E + E').push i h = E.push i h + E'.push i h :=
  push_eq i h (by simp) (by simp +contextual [push_apply_of_notMem])
@[simp] theorem push_sup (E E' : Divisor G P) : (E ⊔ E').push i h = E.push i h ⊔ E'.push i h :=
  push_eq i h (by simp) (by simp +contextual [push_apply_of_notMem])
@[simp] theorem push_inf (E E' : Divisor G P) : (E ⊓ E').push i h = E.push i h ⊓ E'.push i h :=
  push_eq i h (by simp) (by simp +contextual [push_apply_of_notMem])
@[simp] theorem push_smul (c : ℝ) (E : Divisor G P) : (c • E).push i h = c • E.push i h :=
  push_eq i h (by simp) (by simp +contextual [push_apply_of_notMem])
@[simp] theorem push_translate (g : G) (E : Divisor G P) : (g • E).push i h = g • E.push i h :=
  push_eq i h (fun x => by simp only [translate_apply, ← map_smul, push_apply]) fun y n => push_apply_of_notMem i h E fun ⟨x, e⟩ => n ⟨g • x, by simp [e]⟩
@[simp] theorem push_sum {J : Type*} (s : Finset J) (E : J → Divisor G P) : (∑ a ∈ s, E a).push i h = ∑ a ∈ s, (E a).push i h :=
  push_eq i h (by simp) (by simp +contextual [push_apply_of_notMem])
@[simp] theorem push_id (E : Divisor G P) (h) : E.push (.id G) h = E := push_eq _ h (by simp) (by simp)
theorem push_push (j : P' →[G] P'') (h' : Injective j) (E : Divisor G P) : (E.push i h).push j h' = E.push (j.comp i) (h'.comp h) :=
  ext fun y => congrFun (h.extend_comp h' E 0).symm y
theorem push_mono {E E' : Divisor G P} (l : E ≤ E') : E.push i h ≤ E'.push i h := by rw [← sup_eq_right, ← push_sup, sup_eq_right.2 l]
theorem exists_push {E : Divisor G P'} (l : support E ⊆ .range i) : ∃ A : Divisor G P, A.push i h = E :=
  ⟨⟨fun x => E (i x), by simp, fun x => by simpa using E.continuous_orbit (i x), (tendsto_far_of_injective i h).eventually E.eventually_zero⟩,
    push_eq i h (by simp) (support_subset_iff'.1 l)⟩

variable [LocallyFree G P] [LocallyFree G P']

@[simp] theorem push_about (ψ : Profile G) (x : P) : (ψ.about x).push i h = ψ.about (i x) :=
  push_eq i h (fun y => by simp only [about_apply, ← map_smul, h.eq_iff]) <| support_subset_iff'.1 <|
    (ψ.support_about _).trans fun _ ⟨g, e⟩ => ⟨g • x, by simpa⟩
@[simp] theorem mass_push (E : Divisor G P) : (E.push i h).mass = E.mass := by
  obtain ⟨n, ψ, x, -, rfl⟩ := E.exists_cells univ_mem; simp

omit [LocallyFree G P] in
theorem disjoint_push (E : Divisor G P) (ψ : Profile G) {y} (n : y ∉ Set.range i) : Disjoint (E.push i h) (ψ.about y) := disjoint_def.2 fun z => by
  by_contra! p
  obtain ⟨x, e⟩ := mem_range_of_push i h p.1; obtain ⟨g, rfl⟩ := ψ.support_about y p.2
  exact n ⟨g⁻¹ • x, by simp [e]⟩

theorem _root_.Maass.IsBox.push {ψ} {A B : Divisor G P} (b : IsBox ψ A B) : IsBox ψ (A.push i h) (B.push i h) := fun y x p q => by
  obtain ⟨y, rfl⟩ := mem_range_of_push i h p.ne'; obtain ⟨x, rfl⟩ := mem_range_of_push i h q.ne'
  simp only [← push_about i h, push_apply] at p q ⊢; exact b y x p q

end Divisor

variable [Points G P] [Points G P'] [Points G P'']

@[simps] def Frame.restrict (T : Frame k G P') (i : P →[G] P') (h : Injective i) : Frame k G P :=
  ⟨fun E => T.K (E.push i h), T.width, T.unit, T.sites, T.unit_pos, T.countable, fun _ => T.on_K _, by simp [T.rk_K], by simp [T.K_sup]⟩

namespace Frame

variable (T : Frame k G P') {T' : Frame k G P'} (i : P →[G] P') (h : Injective i)

theorem restrict_sub (E : Divisor G P) : (T.sub (E.push i h)).restrict i h = (T.restrict i h).sub E := by apply Frame.ext <;> simp [funext_iff]
theorem restrict_translate (g) : (T.translate g).restrict i h = (T.restrict i h).translate g := by apply Frame.ext <;> simp [funext_iff]
theorem restrict_move (g) : (T.move g).restrict i h = (T.restrict i h).move g := rfl
theorem restrict_map (j : SitedFieldEmbedding k Ω) : (T.map j).restrict i h = (T.restrict i h).map j := rfl
@[simp] theorem restrict_id (h) : T.restrict (.id G) h = T := by apply Frame.ext <;> simp [funext_iff]
theorem restrict_comp (j : P'' →[G] P) (h' : Injective j) : T.restrict (i.comp j) (h.comp h') = (T.restrict i h).restrict j h' :=
  Frame.ext (funext fun E => congrArg T.K (E.push_push j h' i h).symm) rfl rfl rfl

variable {T}

theorem _root_.Maass.GenericPoints.Obeys.restrict {c V ψ D} (o : Obeys c V T T' ψ D) : Obeys c V (T.restrict i h) (T'.restrict i h) ψ D := by
  intro E E' l l'
  have r := o (E.push i h) (E'.push i h) (by simpa) (by simpa)
  rw [← restrict_sub, ← restrict_sub]
  generalize T.sub _ = U, T'.sub _ = U' at r
  refine ⟨fun b => by simpa [box] using r.le_box (b.push i h), by simpa using r.exc_le, fun {E A} s l l' le m => ?_⟩
  simpa [box] using r.excess_box_le (E := E.push i h) s (by simpa) (by simpa) (Divisor.push_mono i h le) fun u x p q => by
    obtain ⟨x, rfl⟩ := Divisor.mem_range_of_push i h q.ne'
    simp only [← map_smul, Divisor.push_apply] at q ⊢; exact m u x p q

theorem exists_descent {N : SubField k} (o : ∀ x, T.Over N (i x)) : ∃ U : Frame N.lin G P, T.restrict i h = U.map N.incl := by
  obtain ⟨x⟩ := Points.nonempty G (P := P)
  choose K e using fun E : Divisor G P => N.exists_incl ((o x).K (E := E.push i h) fun _ n => (Divisor.mem_range_of_push i h n).elim fun x e => e ▸ o x)
  exact ⟨⟨K, T.width, T.unit, T.sites, T.unit_pos, T.countable, fun E => N.incl.on_iff.1 (e E ▸ T.on_K _),
    fun E => by rw [← N.incl.rk_eq, e, T.rk_K, Divisor.mass_push], fun E E' => N.incl.eq_iff.1 (by rw [N.incl.map_inf]; simp [e, T.K_sup])⟩,
    Frame.ext (funext e).symm rfl rfl rfl⟩

end Frame

theorem Points.of_injective {Q : Type} [MulAction G Q] [Nonempty Q] (i : Q →[G] P) (h : Injective i) : Points G Q :=
  { free := (LocallyFree.free (G := G) (P := P)).mono fun g f x e => f (i x) (by rw [← map_smul, e])
    nonempty := ‹_›
    unbounded x := by simpa only [frequently_orbit_iff, ← map_smul, h.ne_iff] using Points.unbounded (G := G) (i x) }

namespace Curve

@[simps] def restrict (C : Curve k G P') (i : P →[G] P') (h : Injective i) : Curve k G P :=
  ⟨(·.restrict i h) '' C.frames, C.bound, C.nhd, C.bound_nonneg, C.nhd_mem,
    fun w => let ⟨T, m, l⟩ := C.unbounded w; ⟨_, ⟨T, m, rfl⟩, l⟩,
    fun ⟨T, m, e⟩ E => e ▸ ⟨_, C.sub_mem m _, T.restrict_sub i h E⟩, fun ⟨T, m, e⟩ g => e ▸ ⟨_, C.translate_mem m g, T.restrict_translate i h g⟩,
    fun ⟨_, m, e⟩ g => e ▸ ⟨_, C.move_mem m g, rfl⟩,
    by rintro _ _ ⟨T, m, rfl⟩ ⟨T', m', rfl⟩ d ψ; exact (C.compatible m m' d ψ).imp fun _ => Obeys.restrict i h⟩

theorem exists_descent (C : Curve k G P'') (N : SubField Ω) (i : P →[G] P') (h : Injective i) (s : Set (Frame Ω G P'))
    (wide : ∀ w, ∃ T ∈ s, w ≤ T.width) (sub : ∀ T ∈ s, ∀ E : Divisor G P, T.sub (E.push i h) ∈ s) (translate : ∀ T ∈ s, ∀ g, T.translate g ∈ s)
    (move : ∀ T ∈ s, ∀ g, T.move g ∈ s) (o : ∀ T ∈ s, ∀ x, T.Over N (i x))
    (diag : ∀ T ∈ s, ∀ T' ∈ s, Disjoint T.sites T'.sites → ∀ ψ, ∃ D, N D ∧ Obeys C.bound C.nhd T T' ψ D) :
    ∃ C₀ : Curve N.lin G P, C₀.bound = C.bound ∧ C₀.nhd = C.nhd ∧ ∀ U, U ∈ C₀.frames ↔ ∃ T ∈ s, T.restrict i h = U.map N.incl := by
  refine ⟨⟨{U | ∃ T ∈ s, T.restrict i h = U.map N.incl}, _, _, C.bound_nonneg, C.nhd_mem, fun w => ?_,
    fun ⟨T, m, e⟩ E => ⟨_, sub T m E, by rw [Frame.restrict_sub, e]; rfl⟩, fun ⟨T, m, e⟩ g => ⟨_, translate T m g, by rw [Frame.restrict_translate, e]; rfl⟩,
    fun ⟨T, m, e⟩ g => ⟨_, move T m g, by rw [Frame.restrict_move, e]; apply Frame.ext <;> simp [funext_iff]⟩,
    fun {U U'} ⟨T, m, e⟩ ⟨T', m', e'⟩ d ψ => ?_⟩, rfl, rfl, fun _ => .rfl⟩
  · obtain ⟨T, m, l⟩ := wide w
    obtain ⟨U, e⟩ := Frame.exists_descent i h (o T m)
    exact ⟨U, ⟨T, m, e⟩, l.trans_eq (congrArg Frame.width e)⟩
  obtain ⟨_, n, r⟩ := diag T m T' m' (d.mono (congrArg Frame.sites e).le (congrArg Frame.sites e').le) ψ
  obtain ⟨D, rfl⟩ := N.exists_incl n
  exact ⟨D, (obeys_map N.incl).1 (e ▸ e' ▸ r.restrict i h)⟩

structure Ext (C : Curve k G P) (C' : Curve Ω G P') where
  emb : SitedFieldEmbedding k Ω
  pt : P →[G] P'
  injective : Injective pt
  frame : Frame k G P → Frame Ω G P'
  mem {T} : T ∈ C.frames → frame T ∈ C'.frames
  restrict_frame {T} : T ∈ C.frames → (frame T).restrict pt injective = T.map emb

namespace Ext

variable {C : Curve k G P} {C' : Curve Ω G P'} {C'' : Curve Ω' G P''} (e : C.Ext C') {T T' : Frame k G P}

@[simps emb pt frame] def refl (C : Curve k G P) : C.Ext C := ⟨.id k, .id G, injective_id, id, id, fun _ => Frame.restrict_id ..⟩
@[simps emb pt frame] def comp (e' : C'.Ext C'') (e : C.Ext C') : C.Ext C'' :=
  ⟨e'.emb.comp e.emb, e'.pt.comp e.pt, e'.injective.comp e.injective, e'.frame ∘ e.frame, fun m => e'.mem (e.mem m), fun m => by
    rw [comp_apply, Frame.restrict_comp _ _ e'.injective _ e.injective, e'.restrict_frame (e.mem m), Frame.restrict_map, e.restrict_frame m]; rfl⟩
@[simps emb pt frame] def ofMap (C : Curve k G P) (j : SitedFieldEmbedding k Ω) : C.Ext (C.map j) := ⟨j, .id G, injective_id, (·.map j), fun m => ⟨_, m, rfl⟩,
  fun _ => Frame.restrict_id ..⟩

theorem width_eq (m : T ∈ C.frames) : (e.frame T).width = T.width := congrArg Frame.width (e.restrict_frame m)
theorem unit_eq (m : T ∈ C.frames) : (e.frame T).unit = T.unit := congrArg Frame.unit (e.restrict_frame m)
theorem sites_eq (m : T ∈ C.frames) : (e.frame T).sites = T.sites := congrArg Frame.sites (e.restrict_frame m)
theorem K_push (m : T ∈ C.frames) (E : Divisor G P) : (e.frame T).K (E.push e.pt e.injective) = e.emb (T.K E) :=
  congrArg (·.K E) (e.restrict_frame m)
theorem K_about (m : T ∈ C.frames) (ψ : Profile G) (x) : (e.frame T).K (ψ.about (e.pt x)) = e.emb (T.K (ψ.about x)) := by simp [← e.K_push m]
theorem K_zero (m : T ∈ C.frames) : (e.frame T).K 0 = e.emb (T.K 0) := by simp [← e.K_push m]

variable [Complete k]

@[simps] def ground (F : C.Ground) : C'.Ground := ⟨F.const.image e.emb, e.pt F.base, F.rich.image _, fun w =>
  let ⟨T, m, l, o⟩ := F.wide w; ⟨_, e.mem m, e.width_eq m ▸ l, fun ψ => ⟨_, o ψ, (e.K_about m ψ _).symm⟩⟩⟩

theorem frame_mem {F : C.Ground} (m : T ∈ F.frames) : e.frame T ∈ (e.ground F).frames :=
  ⟨e.mem m.1, fun ψ => ⟨_, m.2 ψ, (e.K_about m.1 ψ _).symm⟩⟩

omit [Complete k] in
theorem generic_of_tendsto [Complete Ω] {F : C'.Ground} {x : P'} (h : ∀ (ι : Type) [Finite ι] (T : ι → Frame Ω G P') (ψ X), (∀ i, T i ∈ F.frames) → F.const X →
    Tendsto (fun y => exc (Frame.block T ψ (e.pt y)) X) (far G P) (𝓝 (exc (Frame.block T ψ x) X))) : F.Generic x := fun ι _ T ψ X m c => by
  obtain ⟨r, t⟩ := exists_tendsto_excess (fun i => (m i).1) ψ X
  rwa [tendsto_nhds_unique (h ι T ψ X m c) (t.comp (tendsto_far_of_injective _ e.injective))]

end Ext

end Curve

variable {I : Type}

namespace Points.Ultra

variable {𝒰 : Ultrafilter I} (Λ : Points.Ultra G P P' 𝒰) {T : Frame k G P} {T' : Frame (FieldUltrapower 𝒰 k) G P'}

theorem lifts_push (E : Divisor G P) : Λ.Lifts (fun _ => E) (E.push Λ.diag Λ.diag_injective) := by
  obtain ⟨n, ψ, x, -, rfl⟩ := E.exists_cells univ_mem
  simpa [diag_apply] using Λ.lifts_sum .univ fun a => Λ.lifts_about (ψ a) fun _ => x a

variable {Λ} (t : Λ.Lim (fun _ => T) T')
include t

theorem Lim.K_push (E : Divisor G P) : T'.K (E.push Λ.diag Λ.diag_injective) = udiag 𝒰 k (T.K E) := by simp [t.K_eq (Λ.lifts_push E)]

theorem Lim.restrict : T'.restrict Λ.diag Λ.diag_injective = T.map (udiag 𝒰 k) :=
  have := nonempty_of_neBot (𝒰 : Filter I)
  Frame.ext (funext t.K_push) (tendsto_const_nhds_iff.1 t.width).symm (tendsto_const_nhds_iff.1 t.unit).symm (t.sites.trans (Set.iUnion_const _))

theorem Lim.exists_sub {E' : Divisor G P'} {Y} (c : udiag 𝒰 k Y = T'.K E') : ∃ E, Λ.Lim (fun _ => T.sub E) (T'.sub E') := by
  suffices ∃ E : Divisor G P, T'.sub (E.push Λ.diag Λ.diag_injective) = T'.sub E' from let ⟨E, e⟩ := this; ⟨E, e ▸ t.sub (Λ.lifts_push E)⟩
  obtain l | l := le_or_gt T'.width E'.mass
  · obtain ⟨ψ, e⟩ := exists_profile_mass G E'.mass_nonneg
    obtain ⟨x⟩ := Points.nonempty G (P := P)
    refine ⟨ψ.about x, Frame.ext (funext fun A => (T'.K_eq_bot.2 ?_).trans (T'.K_eq_bot.2 ?_).symm) (by simp [e]) rfl rfl⟩ <;>
      simpa [e] using le_add_of_le_of_nonneg l A.mass_nonneg
  refine (Divisor.exists_push _ _ fun y p => by_contra fun new => ?_).imp fun _ => congrArg _
  obtain ⟨ψ, part⟩ := exists_part E' y
  have pos : 0 < ψ.mass := Divisor.mass_pos.2 fun z => p (by simpa [z] using (part y).symm)
  obtain ⟨E, e, m⟩ := Λ.exists_lifts E'
  have := t.hasLim
  obtain ⟨i, a⟩ := ((ultralimit_le_iff.1 ((t.K_eq e).symm.trans ((ulim_const_eq_ultrapowerDiagonal Y).trans c).symm).le).eventually_lt_const
    (mul_pos T'.unit_pos (sub_pos.2 (max_lt (sub_lt_self (T'.width - E'.mass) pos) (sub_pos.2 l))))).exists
  rw [← (udiag 𝒰 k).excess_hom_eq, c, ← t.K_push] at a
  have d : Disjoint ((E i).push Λ.diag Λ.diag_injective) (ψ.about y) := Divisor.disjoint_push _ _ _ _ new
  have := (excess_mono₃ le_rfl (T'.K_anti (E := ψ.about y) (Divisor.le_def.2 fun z => by rw [part]; split <;> simp))).trans_lt a
  simp [excess_eq_rank_sub_rank_inf₂, ← T'.K_add d, T'.rk_K, m, l.le, sub_add_eq_sub_sub, ← mul_sub] at this

end Points.Ultra

theorem Curve.exists_ultrapower₂ [Complete k] (C : Curve k G P) {𝒰 : Ultrafilter I} (Λ : Points.Ultra G P P' 𝒰) :
    ∃ (C' : Curve (FieldUltrapower 𝒰 k) G P') (e : C.Ext C'), C'.bound = C.bound ∧ C'.nhd = C.nhd ∧ e.emb = udiag 𝒰 k ∧ (∀ x, e.pt x = Λ.lim fun _ => x) ∧
      (∀ T ∈ C.frames, Λ.Lim (fun _ => T) (e.frame T)) ∧ C'.frames = {T' | ∃ T : I → Frame k G P, (∀ i, T i ∈ C.frames) ∧ Λ.Lim T T'} := by
  have := nonempty_of_neBot (𝒰 : Filter I)
  have c (T : Frame k G P) : (⋃ _ : I, T.sites).Countable := by rw [Set.iUnion_const]; exact T.countable
  obtain ⟨C', b, n, f⟩ := exists_uprod Λ (fun _ => C) (fun _ => ⟨rfl, rfl⟩) <| frequently_atTop.2 fun w =>
    let ⟨T, m, l⟩ := C.unbounded w; ⟨_, l, fun _ => T, _, c T, fun _ => ⟨m, rfl, rfl⟩⟩
  choose frame t using fun T : Frame k G P => Λ.exists_lim (T := fun _ => T) (c T) tendsto_const_nhds tendsto_const_nhds T.unit_pos
  exact ⟨C', ⟨udiag 𝒰 k, Λ.diag, Λ.diag_injective, frame, fun m => f ▸ ⟨_, fun _ => m, t _⟩, fun _ => (t _).restrict⟩, b, n, rfl, fun _ => rfl,
    fun T _ => t T, f⟩

structure GenericPoints.IsFar {C : Curve k G P} {C' : Curve Ω G P'} (e : C.Ext C') (z : P') : Prop where
  translate {T} : T ∈ C.frames → ∀ g, e.frame (T.translate g) = (e.frame T).translate g
  move {T} : T ∈ C.frames → ∀ g, e.frame (T.move g) = (e.frame T).move g
  sub {T E Y} : T ∈ C.frames → e.emb Y = (e.frame T).K E → ∃ U ∈ C.frames, e.frame U = (e.frame T).sub E
  diag {T T'} : T ∈ C.frames → T' ∈ C.frames → Disjoint T.sites T'.sites → ∀ ψ, ∃ D, Obeys C.bound C.nhd (e.frame T) (e.frame T') ψ (e.emb D)
  tendsto {ι : Type} [Finite ι] {T : ι → Frame k G P} (ψ X) : (∀ i, T i ∈ C.frames) →
    Tendsto (fun y => exc (Frame.block T ψ y) X) (far G P) (𝓝 (exc (Frame.block (fun i => e.frame (T i)) ψ z) (e.emb X)))

theorem GenericPoints.exists_isFar [Complete k] (C : Curve k G P) {𝒰 : Ultrafilter P} (l : 𝒰 ≤ far G P) (Λ : Points.Ultra G P P' 𝒰) :
    ∃ (C' : Curve (FieldUltrapower 𝒰 k) G P') (e : C.Ext C'), IsFar e (Λ.lim id) := by
  obtain ⟨C', e, -, -, emb, -, t, -⟩ := C.exists_ultrapower₂ Λ
  refine ⟨C', e, fun m g => (t _ (C.translate_mem m g)).unique ((t _ m).translate g), fun m g => (t _ (C.move_mem m g)).unique ((t _ m).move g),
    fun m c => ?_, fun m m' d ψ => (C.compatible m m' d ψ).imp fun D h => ?_, fun {ι _ T} ψ X m => ?_⟩
  · obtain ⟨E, s⟩ := (t _ m).exists_sub (emb ▸ c)
    exact ⟨_, C.sub_mem m E, (t _ (C.sub_mem m E)).unique s⟩
  · simpa [emb] using (t _ m).obeys (t _ m') (D := fun _ => D) fun _ => h
  obtain ⟨r, h⟩ := Curve.exists_tendsto_excess m ψ X
  have := fun i => (t _ (m i)).hasLim
  have := tendsto_nhds_unique (h.mono_left l) (tendsto_exc_ultralimit 𝒰 (fun y => pi fun i => (T i).K ((ψ i).about y)) fun _ => X)
  simpa [this, emb, Frame.block, (t _ (m _)).K_about] using h

theorem GenericPoints.IsFar.exists_var [Complete k] [IsRich k] [Complete Ω] {C : Curve k G P} {C₁ : Curve Ω G P'} {e₁ : C.Ext C₁} {z : P'}
    (f : IsFar e₁ z) (x : P) : ∃ (N : SubField Ω) (Q : SubMulAction G P') (_ : Points G Q) (C' : Curve N.lin G Q) (e : C.Ext C') (v : C'.Var),
      C'.bound = C.bound ∧ C'.nhd = C.nhd ∧ v.toGround = e.ground (C.ground x) ∧ v.field = ⊤ ∧ v.frames = e.frame '' C.frames ∧
        ∀ y, v.Rational (e.pt y) := by
  let N := e₁.emb.range.adjoin fun p : C.frames × Profile G => (e₁.frame p.1).K (p.2.about z)
  have const ⦃ι : Type⦄ [Finite ι] (X : k.Sub ι) : N (e₁.emb X) := SubField.adjoin_const (e₁.emb.range_self X)
  let Q : SubMulAction G P' := ⟨{y | ∀ T ∈ C.frames, (e₁.frame T).Over N y}, fun g _ h T m => (h T m).smul g⟩
  let z' : Q := ⟨z, fun T m ψ => SubField.adjoin_self _ (fun p : C.frames × Profile G => (e₁.frame p.1).K (p.2.about z)) (⟨T, m⟩, ψ)⟩
  let pt : P →[G] Q := ⟨fun y => ⟨e₁.pt y, fun T m ψ => e₁.K_about m ψ y ▸ const _⟩, fun g y => Subtype.ext (e₁.pt.map_smul g y)⟩
  have inj : Injective pt := .of_comp (f := Subtype.val) e₁.injective
  have val : Injective Q.subtype := Subtype.val_injective
  have : Nonempty Q := ⟨z'⟩
  have := Points.of_injective _ val
  obtain ⟨C', bound, nhd, frames⟩ := C.exists_descent N _ val {U | ∃ T ∈ C.frames, ∃ E : Divisor G Q, (e₁.frame T).sub (E.push _ val) = U}
    (fun w => let ⟨T, m, l⟩ := C.unbounded w; ⟨_, ⟨T, m, 0, rfl⟩, by simpa [e₁.width_eq m]⟩)
    (by rintro _ ⟨T, m, E, rfl⟩ A; exact ⟨T, m, E + A, by simp⟩)
    (by rintro _ ⟨T, m, E, rfl⟩ g; exact ⟨_, C.translate_mem m g, g⁻¹ • E, by apply Frame.ext <;> simp [funext_iff, f.translate m]⟩)
    (by rintro _ ⟨T, m, E, rfl⟩ g; exact ⟨_, C.move_mem m g, E, by rw [f.move m]; rfl⟩)
    (by rintro _ ⟨T, m, E, rfl⟩ y; exact (y.2 T m).sub fun _ n => (Divisor.mem_range_of_push _ _ n).elim fun y e => e ▸ y.2 T m)
    (by
      rintro _ ⟨T, m, E, rfl⟩ _ ⟨T', m', E', rfl⟩ d ψ
      obtain ⟨D, h⟩ := f.diag m m' (by simpa [e₁.sites_eq, m, m'] using d) ψ
      exact ⟨_, const D, h.sub _ _⟩)
  have := (C'.unbounded 0).nonempty
  choose! frame eq using fun T m => Frame.exists_descent _ val fun y => y.2 T m
  have K {T} (m : T ∈ C.frames) (ψ : Profile G) (y : Q) : N.incl ((frame T).K (ψ.about y)) = (e₁.frame T).K (ψ.about y) := by
    simpa using congrArg (·.K (ψ.about y)) (eq T m).symm
  let e : C.Ext C' := ⟨e₁.emb.codRestrict N const, pt, inj, frame, fun {T} m => (frames _).2 ⟨_, ⟨T, m, 0, by simp⟩, eq T m⟩,
    fun {T} m => map_injective N.incl <| by
      dsimp only; rw [← Frame.restrict_map, ← eq T m, ← Frame.restrict_comp]
      exact (e₁.restrict_frame m).trans (by apply Frame.ext <;> simp [funext_iff])⟩
  have old : (e.ground (C.ground x)).frames = e.frame '' C.frames := by
    refine Set.Subset.antisymm (fun U u => ?_) (Set.image_subset_iff.2 fun T m => e.frame_mem ⟨m, fun _ => trivial⟩)
    obtain ⟨_, ⟨T, m, E, rfl⟩, r⟩ := (frames U).1 u.1
    obtain ⟨Y, -, y : e.emb Y = _⟩ := u.2.K_zero
    obtain ⟨T', m', s⟩ := f.sub (E := E.push _ val) (Y := Y) m (by simpa [← y, e] using congrArg (·.K 0) r.symm)
    exact ⟨T', m', map_injective N.incl ((eq T' m').symm.trans (s ▸ r))⟩
  let v : C'.Var := ⟨e.ground (C.ground x), z', e.generic_of_tendsto <| by
    rintro ι _ U ψ _ u ⟨X, -, rfl⟩
    rw [old] at u; choose T m r using u
    obtain rfl := funext r
    convert f.tendsto ψ X m using 2
    · rw [← e.emb.excess_hom_eq]; simp [Frame.block, e.K_about (m _)]
    · rw [← N.incl.excess_hom_eq]; simp [Frame.block, e, K (m _), z']⟩
  refine ⟨N, Q, ‹_›, C', e, v, bound, nhd, rfl, top_unique ?_, old, fun y U u ψ => ?_⟩
  · have : N ≤ v.field.image N.incl := SubField.adjoin_le.2 ⟨e₁.emb.range_le.2 fun _ _ X => ⟨e.emb X, v.const_le ⟨X, trivial, rfl⟩, by simp [e]⟩,
      fun p => ⟨_, v.field_K (old.ge ⟨_, p.1.2, rfl⟩) p.2, K p.1.2 p.2 z'⟩⟩
    intro ι _ X _
    obtain ⟨Y, y, r⟩ := this (N.incl_mem X)
    exact N.incl.eq_iff.1 r ▸ y
  · obtain ⟨T, m, rfl⟩ := old.le u
    exact ⟨_, trivial, (e.K_about m ψ y).symm⟩

theorem Curve.exists_var [Complete k] [IsRich k] (C : Curve k G P) (x : P) : ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (_ : IsRich Ω)
    (P' : Type) (_ : MulAction G P') (_ : Points G P') (C' : Curve Ω G P') (e : C.Ext C') (v : C'.Var), C'.bound = C.bound ∧ C'.nhd = C.nhd ∧
      v.toGround = e.ground (C.ground x) ∧ v.field = ⊤ ∧ v.frames = e.frame '' C.frames ∧ ∀ y, v.Rational (e.pt y) := by
  obtain ⟨P', _, _, ⟨Λ⟩⟩ := C.exists_ultraPoints (.of (far G P))
  obtain ⟨_, _, f⟩ := exists_isFar C (Ultrafilter.of_le _) Λ
  obtain ⟨N, Q, _, C', e, v, h⟩ := f.exists_var x
  exact ⟨N.lin, _, inferInstance, ⟨h.2.2.2.1 ▸ v.rich_field⟩, Q, _, _, C', e, v, h⟩

end Maass

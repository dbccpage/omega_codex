import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.PackedTestNumber
import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.FlatValuedField

noncomputable section

namespace SteinbergForms.Lifting.Field
open Finset GaussianFoundations GaussianFoundations.Galois Maass IntegralOperators Filter
open RankTwoForms (ValuedField IsScalingEmbedding)
open RankTwoForms.ValuedField

variable {K K₁ K' : Lin} [Tensor K] [ValuedField K] [Tensor K₁] [ValuedField K₁] [Tensor K'] [ValuedField K'] {n : ℕ} [NeZero n] {U V : Set Site}
  {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem exists_additive {B R : Type} [AddCommGroup B] [Module ℚ B] [AddCommGroup R] (H : Submodule ℚ B) (f : H → R) (h : ∀ s t, f (s + t) = f s + f t) :
    ∃ φ : B →+ R, (∀ s : H, φ s = f s) ∧ ∀ s, ∃ t, φ s = f t :=
  let ⟨π, e⟩ := H.subtype.exists_leftInverse_of_injective H.ker_subtype
  ⟨(AddMonoidHom.mk' f h).comp π.toAddMonoidHom, fun s => congrArg f congr($e s), fun _ => ⟨_, rfl⟩⟩

theorem act_onMap_le {σ : SitedFieldEmbedding K K'} (h : IsScalingEmbedding σ 1) {a : K.Map α β} {t} : (σ.onMap a).act (ball 0) ≤ ball t ↔ a.act (ball 0) ≤ ball t := by
  rw [← h.mod_le_iff, act_eq_relImage a, h.mod_relImage, h.mod_ball, Hom.map_graph, ← act_eq_relImage, div_one]

@[reducible] def Transport.of {σ : SitedFieldEmbedding K K'} (h : IsScalingEmbedding σ 1) : Transport K K' :=
  ⟨σ.toEmb, .refl _, .mk' ⟨⟨fun a => .mk (σ.onMap (val a)) ((act_onMap_le h).2 a.lattice_le), IntegralOperators.ext (by simp)⟩, fun _ _ => IntegralOperators.ext (Hom.onMap_comp ..)⟩
    fun _ _ => IntegralOperators.ext (by simp), fun _ => rfl, fun o => by simpa using σ.on o, fun t => by
      change (σ.onMap _).act _ = _
      rw [act_eq_relImage, ← Hom.map_graph, ← zero_div 1, ← h.mod_ball, ← h.mod_sub, ← Hom.map_relImage, ← act_eq_relImage]; simp [IntegralOperators.lattice, IntegralOperators.power, h.mod_ball]⟩

theorem val_entry (a : α → β → IntegralOperators K) (p q) :
    val (a p q) = ((Lin.Map.ofMat (.pull fun _ => q)).comp (matMap a)).comp (.ofMat (.of fun v i => if i = p then v () else 0)) := by
  ext v; simpa using (Fintype.sum_eq_single (f := fun i => val (a i q) (fun _ => if i = p then v () else 0) ()) p fun _ z => by simp [z, ← Pi.zero_def]).symm

theorem hasMap_entry {C : Class K} {a : α → β → IntegralOperators K} (h : C (matMap a).graph) (p q) : C.HasMap (val (a p q)) := by
  rw [val_entry]; exact .comp (.comp (.ofMat _) h) (.ofMat _)

namespace Packing
variable (A : Packing K α U) (B : Packing K β U) {a b : α → β → IntegralOperators K}

theorem matMap_entry (w) : matMap (A.entry B a) w = B.swap (matMap a (A.swap w)) := by
  rw [← Lin.Map.comp_apply, ← Lin.Map.comp_apply, swap, swap, matMap_comp, matMap_comp]; simp only [sum_mul]; rfl

theorem hat_entry {g} (o : ∀ p q, g p q ∈ onSites K Uᶜ) (e : (matMap g).comp (matMap a) = matMap b) (x y) : B.hat g * A.entry B a x y = A.entry B b x y := by
  rw [← funext₂ (matMap_inj ((matMap_comp ..).symm.trans e)), ← A.entry_mul B]; simp [B.entry_self o]

theorem entry_hat {g} (o : ∀ p q, g p q ∈ onSites K Uᶜ) (e : (matMap a).comp (matMap g) = matMap b) (x y) : A.entry B a x y * A.hat g = A.entry B b x y := by
  rw [← funext₂ (matMap_inj ((matMap_comp ..).symm.trans e)), ← A.entry_mul A]; simp [A.entry_self o]

end Packing

variable (n K) in
structure Frames where
  Y : Scheme n
  q : ℕ
  [neZero : NeZero q]
  cut : Y.Cut q
  dim : (Fin 2 → ℕ) → ℕ
  [pos : ∀ a, NeZero (dim a)]
  rep : Lifting.Rep K Y.nets.degrees fun a => Fin (dim a)
  adic : rep.IsAdic fun _ : Unit => cut.parts
  sites : Set Site
  countable : sites.Countable
  lies {a b : Fin 2 → ℕ} {s : Y.B} : s ∈ Y.nets.hom a b → On sites (rep.act a b s).graph

attribute [instance] Frames.neZero Frames.pos

namespace Frames
variable (X : Frames K n) {a b : Fin 2 → ℕ} {s : X.Y.B}

abbrev frame (a) := (X.rep.act a a 1).range

theorem one_mem (a) : 1 ∈ X.Y.nets.hom a a := X.Y.nets.degrees.one_mem a

theorem exists_mat (a b) : ∃ m : X.Y.B →+ Fin (X.dim a) → Fin (X.dim b) → IntegralOperators K, (∀ s ∈ X.Y.nets.hom a b, matMap (m s) = X.rep.act a b s) ∧
    ∀ s p q, m s p q ∈ onSites K X.sites := by
  choose m e o using fun s : X.Y.nets.hom a b => exists_matMap _ (X.adic.integral s.2)
  refine (exists_additive _ m fun s t => funext₂ (matMap_inj ((e _).trans ((X.rep.act_add s.2 t.2).trans ?_)))).imp fun φ h =>
    ⟨fun s k => (congrArg _ (h.1 ⟨s, k⟩)).trans (e _), fun s => (h.2 s).elim fun t k => k ▸ o t (X.lies t.2)⟩
  ext; simp [← e, sum_add_distrib]

def mat (a b) := (X.exists_mat a b).choose
theorem matMap_mat (m : s ∈ X.Y.nets.hom a b) : matMap (X.mat a b s) = X.rep.act a b s := (X.exists_mat a b).choose_spec.1 s m
theorem mat_mem (s p q) : X.mat a b s p q ∈ onSites K X.sites := (X.exists_mat a b).choose_spec.2 ..

structure Units where
  sites : Set Site
  get (a : Fin 2 → ℕ) : Packing K (Fin (X.dim a)) sites
  countable : sites.Countable
  off : Disjoint sites X.sites

namespace Units
variable {X} (u : X.Units)

def act (a b : Fin 2 → ℕ) (x y : ℕ) : X.Y.B →+ IntegralOperators K := if h : x < X.dim a ∧ y < X.dim b then
  .mk' (fun s => (u.get a).entry (u.get b) (X.mat a b s) ⟨x, h.1⟩ ⟨y, h.2⟩) (by simp [Packing.entry, mul_add, add_mul, sum_add_distrib]) else 0

theorem act_eq (x : Fin _) (y : Fin _) : u.act a b x.1 y.1 s = (u.get a).entry (u.get b) (X.mat a b s) x y := by rw [act, dite_eq_left ⟨x.2, y.2⟩]; rfl

@[elab_as_elim] theorem act_cases {p : IntegralOperators K → Prop} (x y) (zero : p 0) (h : ∀ x y, p ((u.get a).entry (u.get b) (X.mat a b s) x y)) : p (u.act a b x y s) := by
  unfold act; split; exacts [h .., zero]

abbrev factor : Factor n K where
  __ := X
  sites := X.sites ∪ u.sites
  act := u.act
  countable := X.countable.union u.countable
  act_mem _ _ x y _ := u.act_cases x y (zero_mem _) (Packing.entry_mem _ _ (fun _ _ => On.inl (X.mat_mem ..)) le_sup_right)
  act_mul {a b c s t} h k x z := by
    by_cases l : x < X.dim a ∧ z < X.dim c; swap; obtain l | l := not_and_or.1 l <;> simp [act, l]
    obtain ⟨⟨x, rfl⟩, z, rfl⟩ : (∃ i : Fin (X.dim a), i = x) ∧ ∃ i : Fin (X.dim c), i = z := ⟨⟨⟨x, l.1⟩, rfl⟩, ⟨z, l.2⟩, rfl⟩
    simp only [sum_range, act_eq, Packing.entry_mul]
    exact congrArg (Packing.entry _ _ · x z) (funext₂ (matMap_inj (by
      rw [← matMap_comp, X.matMap_mat h, X.matMap_mat k, X.matMap_mat (X.Y.nets.degrees.mul_mem h k), X.rep.act_mul h k])))
  small t := by
    obtain ⟨δ, p, h⟩ := X.adic.small ()
    have le a (k : ℕ) : (X.rep.act a a (X.cut.ϖ ^ k)).act (ball 0) ≤ ball (k * δ) := by
      induction k with
      | zero => simpa using X.adic.integral (X.one_mem a)
      | succ k ih =>
        rw [pow_succ', X.rep.act_mul (by simpa using! X.cut.parts.pow_hom 1 a) (X.cut.parts.pow_hom k a), act_comp]
        refine (h ..).trans ?_
        grw [← act_comp, ← X.rep.act_mul (X.one_mem a) (X.cut.parts.pow_hom k a), one_mul, ih]; simp [add_mul, add_comm]
    refine ((tendsto_natCast_atTop_atTop.atTop_mul_const p).eventually_ge_atTop |t|).mono fun k l a x y => u.act_cases x y (dvd_zero _) fun _ _ =>
      dvd_sum fun p _ => dvd_sum fun q _ => .mul_right ?_ _
    obtain ⟨c, e⟩ : IntegralOperators.power K t ∣ X.mat a a (X.cut.ϖ ^ k) p q := dvd_iff.2 <| by
      grw [lattice, val_entry, X.matMap_mat (X.cut.parts.pow_hom k a), act_comp, act_comp, act_ofMat, act_ofMat, map_ball_le, le, map_ball_le, ← l]
      simp [lattice, IntegralOperators.power]
    exact ⟨_, by rw [e, (commute_power ..).left_comm]⟩

theorem stable {P : ∀ a, K.Sub (Fin (X.dim a))} (s : X.rep.Stable P) (o : ∀ a, On u.sitesᶜ (P a)) : u.factor.Stable fun a => (u.get a).sub (P a) := fun a b t m x y => by
  refine u.act_cases (p := fun r => (val r).image _ ≤ _) x y (by simp [SetLike.le_def]) fun x y => u.act_eq x y ▸ ?_
  let ρ : Action X.Y.nets.degrees (fun a => Fin (X.dim a)) (IntegralOperators K) :=
    ⟨fun a b x y => u.act a b x y, fun h k x z => by simpa only [sum_range] using u.factor.act_mul h k x z⟩
  have : Packs X.rep ρ u.get fun _ => .refl _ := fun a b s m w => by
    rw [← X.matMap_mat m, ← Packing.matMap_entry]; simp only [ρ, act_eq, Equiv.coe_refl, Function.comp_id]
  exact this.stable s o m x y

end Units

def IsRational (σ : SitedFieldEmbedding K K') (C : ∀ {ι : Type} [Finite ι], K'.Sub ι → Prop) (U : Set Site) (rel : ∀ a, K.Sub (Fin (X.dim a))) : Prop := ∃ g h : ∀ a, K'.Map (Fin (X.dim a)) (Fin (X.dim a)),
  (∀ a, ∀ f ∈ [g a, h a], f.act (ball 0) ≤ ball 0 ∧ On U f.graph) ∧ (∀ a, (h a).comp (g a) = σ.onMap (X.rep.act a a 1)) ∧
    (∀ a b, ∀ s ∈ X.Y.nets.hom a b, C (((g b).comp (σ.onMap (X.rep.act a b s))).comp (h a)).graph) ∧ ∀ a, C ((g a).image (σ (rel a)))

end Frames

theorem exists_twin (τ : Transport K K') {σ : SitedFieldEmbedding K₁ K'} (v : IsScalingEmbedding σ 1) (X : Factor n K) (c : U.Countable) (g h : _ → onSites K' U)
    (o : ∀ a b x y s, τ.hom (X.act a b x y s) ∈ onSites K' U) (e : ∀ a b, ∀ s ∈ X.Y.nets.hom a b, ∀ x y, letI r := τ.hom (X.act a b x y s)
      (h b).1 * (g b * r) = r ∧ r * h a * g a = r ∧ σ.range (IntegralOperators.val ((g b).1 * r * (h a).1)).graph) :
    ∃ T : Twin τ (.of v) X, T.sites = U ∧ ∀ a, (T.g a).1 = g a ∧ (T.h a).1 = h a := by
  let u := (Transport.of v).hom
  have inj : Function.Injective u := fun _ _ e => graph_inj (σ.eq_iff.1 (by simpa only [Hom.map_graph] using! congr((val $e).graph)))
  have ex a b x y : ∃ φ : X.Y.B →+ IntegralOperators K₁, (∀ s ∈ X.Y.nets.hom a b, u (φ s) = g b * τ.hom (X.act a b x y s) * h a) ∧ ∀ s, u (φ s) ∈ onSites K' U := by
    have k (s : X.Y.nets.hom a b) : ∃ r, u r = g b * τ.hom (X.act a b x y s) * h a := (exists_onMap σ (e a b s s.2 x y).2.2).elim fun f e =>
      ⟨.mk f ((act_onMap_le v).1 (e ▸ lattice_le _)), IntegralOperators.ext e⟩
    choose f k using k
    exact (exists_additive _ f fun _ _ => inj (by simp [k, mul_add, add_mul])).imp fun φ p => ⟨fun s m => (congrArg u (p.1 ⟨s, m⟩)).trans (k _), fun s =>
      (p.2 s).elim fun t e => by rw [e, k]; exact mul_mem (mul_mem (g b).2 (o ..)) (h a).2⟩
  choose act eq mem using ex
  have one := X.Y.nets.degrees.one_mem
  have left {a b s} (m) x y z := (mul_assoc ..).symm.trans (congrArg (· * z) (e a b s m x y).1)
  have right {a b s} (m) x y := (e a b s m x y).2.1
  simp only [mul_assoc] at left right
  refine ⟨⟨U, act, c, fun _ _ _ _ _ => σ.on_iff.1 (by rw [Hom.map_graph]; exact mem ..), fun m n x z => inj ?_, fun t => (X.small t).mono fun k d a x y => ?_, g, h,
    fun _ _ _ _ _ => ⟨o .., mem ..⟩, fun m x y => ?_, fun a x y => ⟨(mul_assoc ..).trans (e _ _ _ (one a) x y).1, ?_⟩⟩, rfl, fun _ => ⟨rfl, rfl⟩⟩
  · simp [eq _ _ _ _ _ m, eq _ _ _ _ _ n, eq _ _ _ _ _ (X.Y.nets.degrees.mul_mem m n), ← X.act_mul m n, Finset.mul_sum, sum_mul, mul_assoc, left n]
  · obtain ⟨r, z⟩ := (dvd_iff.2 (τ.lattice_power t).le).trans (map_dvd τ.hom (d a x y))
    have : IntegralOperators.power K' t ∣ u (act a a x y (X.cut.ϖ ^ k)) := by
      rw [eq _ _ _ _ _ (X.cut.parts.pow_hom k a)]; exact .mul_right ⟨_, by rw [z, (commute_power ..).left_comm]⟩ _
    rw [dvd_iff] at this ⊢
    simpa [lattice, IntegralOperators.power] using (act_onMap_le v (t := |t|)).1 (this.trans (by simp [lattice, IntegralOperators.power]))
  · change u _ * _ = _ ∧ _ = _ * u _; simp [eq _ _ _ _ _ m, mul_assoc, left m, right m]
  change _ * u _ = u _; simp [eq _ _ _ _ _ (one a), mul_assoc, left (one a)]

theorem Frames.IsRational.exists_twin {X : Frames K n} {σ : SitedFieldEmbedding K K'} {σ₁ : SitedFieldEmbedding K₁ K'} {rel} (r : X.IsRational σ (σ₁.range ·) U rel) (v : IsScalingEmbedding σ 1)
    (v₁ : IsScalingEmbedding σ₁ 1) (u : X.Units) (rat : ∀ a p q, σ₁.range (σ (val ((u.get a).u p q)).graph)) (c : U.Countable) (le : X.sites ⊆ U) (off : Disjoint u.sites U)
    (sub : ∀ a, rel a ≤ X.frame a) : ∃ T : Twin (.of v) (.of v₁) u.factor, T.sites = U ∪ u.sites ∧
      ∀ a, ∀ P ∈ [X.frame a, rel a], ∃ Q, Iso (T.g a) (T.h a) (σ ((u.get a).sub P)) (σ₁ Q) := by
  obtain ⟨g, h, int, inv, forms, rels⟩ := r
  let τ := Transport.of v
  have keep {U} a (o : a ∈ onSites K U) : τ.hom a ∈ onSites K' U := mem_onSites.2 (by simpa only [Hom.map_graph] using! σ.on (mem_onSites.1 o))
  let A a := (u.get a).map τ keep
  have unit a p q : σ₁.range.HasMap (val ((A a).u p q)) := by simpa only [Hom.map_graph] using! rat a p q
  choose G eg og using fun a => exists_matMap (g a) (int a _ (by simp)).1
  choose H eh oh using fun a => exists_matMap (h a) (int a _ (by simp)).1
  replace og a := og a (int a _ (by simp)).2
  replace oh a := oh a (int a _ (by simp)).2
  have pg a p q := onSites_mono off.subset_compl_left (og a p q)
  have ph a p q := onSites_mono off.subset_compl_left (oh a p q)
  have mem {a G} (o : ∀ p q, G p q ∈ onSites K' U) : (A a).hat G ∈ onSites K' (U ∪ u.sites) :=
    sum_mem fun _ _ => sum_mem fun _ _ => mul_mem (On.inl (o ..)) (On.inr ((A a).mem ..))
  refine (Field.exists_twin τ v₁ u.factor (c.union u.countable) (fun a => ⟨_, mem (og a)⟩) (fun a => ⟨_, mem (oh a)⟩)
    (fun _ _ _ _ _ => keep _ (onSites_mono (Set.union_subset_union_left _ le) (u.factor.act_mem ..))) fun a b s m x y => ?_).imp fun T e => ⟨e.1, fun a P m => ?_⟩
  · dsimp only
    refine u.act_cases x y ⟨by simp, by simp, by rw [map_zero, mul_zero, zero_mul]; exact zero_mem (σ₁.range.subring Unit)⟩ fun x y => ?_
    have e : matMap (τ.hom <| X.mat a b s · ·) = σ.onMap (X.rep.act a b s) := X.matMap_mat m ▸ τ.matMap.symm
    rw [show τ.hom ((u.get a).entry ..) = (A a).entry (A b) (τ.hom <| X.mat a b s · ·) x y by simp [Packing.entry, A, Packing.map],
      Packing.hat_entry _ _ (pg b) (matMap_comp ..), Packing.entry_hat _ _ (ph a) (matMap_comp ..), Packing.entry_hat _ _ (ph a) (matMap_comp ..)]
    refine ⟨Packing.hat_entry _ _ (ph b) ?_ x y, Packing.entry_hat _ _ (pg a) ?_ x y, ?_⟩
    · rw [← matMap_comp, ← Lin.Map.comp_assoc, eg, eh, inv, e, ← Hom.onMap_comp, ← X.rep.act_mul (X.one_mem b) m, one_mul]
    · rw [← matMap_comp, Lin.Map.comp_assoc, eg, eh, inv, e, ← Hom.onMap_comp, ← X.rep.act_mul m (X.one_mem a), mul_one]
    have k := forms a b s m
    rw [← eg, ← eh, ← e, matMap_comp, matMap_comp] at k
    refine sum_mem (S := (σ₁.range.subring Unit).comap val) fun p _ => sum_mem fun q _ => mul_mem (mul_mem (unit ..) ?_) (unit ..)
    exact hasMap_entry (C := σ₁.range.toClass) k p q
  have idem : (σ.onMap (X.rep.act a a 1)).comp (σ.onMap (X.rep.act a a 1)) = σ.onMap (X.rep.act a a 1) := by
    rw [← Hom.onMap_comp, ← X.rep.act_mul (X.one_mem a) (X.one_mem a), one_mul]
  have frame : σ (X.frame a) = (σ.onMap (X.rep.act a a 1)).range := by simp
  obtain ⟨l, k⟩ : P ≤ X.frame a ∧ σ₁.range ((g a).image (σ P)) := by
    obtain rfl | rfl : P = X.frame a ∨ P = rel a := by simpa using m
    swap; exact ⟨sub a, rels a⟩
    refine ⟨le_rfl, (congrArg _ (le_antisymm ?_ ?_)).mp (Class.HasMap.image (forms a a 1 (X.one_mem a)) (Class.top _))⟩ <;> rw [frame]
    · rw [Lin.Map.image_comp, Lin.Map.image_comp, Lin.Map.range]; gcongr; exact le_top
    conv_lhs => rw [← idem]; arg 2; arg 1; arg 2; rw [← inv]
    simp only [Lin.Map.range, Lin.Map.image_comp]; gcongr; exact le_top
  obtain ⟨Q, -, q⟩ := (A a).sub_mem (unit a) k
  refine ⟨Q, ?_⟩
  rw [(e.2 a).1, (e.2 a).2, show σ₁ Q = _ from q, ← eg, ← show _ = σ ((u.get a).sub P) from (u.get a).sub_map τ keep]
  refine (A a).iso (pg a) (ph a) fun w m => ?_
  obtain ⟨z, -, rfl⟩ := Lin.Map.mem_image.1 (frame.le (σ.mono l m))
  rw [eg, eh, ← Lin.Map.comp_apply, inv, ← Lin.Map.comp_apply, idem]

end SteinbergForms.Lifting.Field

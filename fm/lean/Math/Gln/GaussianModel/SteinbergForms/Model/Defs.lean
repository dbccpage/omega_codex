import Gln.GaussianModel.SteinbergForms.Model.FixingAdeles
import Gln.GaussianModel.SteinbergForms.Model.AbstractVariety

noncomputable section

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives Maass Filter Topology CM

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [Legs.Claims O.W] {C : TrueCover O} [C.Large] {E : Lin} [Tensor E] [Complete E] {ι : Type} [Finite ι]

variable (C) in
abbrev TrueCover.Triple := (C.Z × C.Z) × (Full D)ˣ

@[simps] def TrueCover.Triple.label (φ : C.Triple) (l : CM.Label) : CM.Label := (φ.2⁻¹ * l.1, l.2 + C.Z.pos φ.1.1)

def TrueCover.Triple.scale (φ : C.Triple) : Width := fun i => Real.exp (C.Z.pos (![φ.1.1, φ.1.2] i))

omit [Legs.Claims O.W] [C.Large] in
@[simp] theorem TrueCover.Triple.scale_apply (φ : C.Triple) (i) : φ.scale i = Real.exp (C.Z.pos (![φ.1.1, φ.1.2] i)) := rfl

omit [Legs.Claims O.W] [C.Large] in
theorem TrueCover.Triple.scale_pos (φ : C.Triple) : φ.scale.Pos := fun _ => Real.exp_pos _

variable (C E) in
structure Scope where
  incl : SitedFieldEmbedding E (LegField C.N)
  base : Action (C.Z × C.Z) E
  incl_base {ι : Type} [Finite ι] (u) (X : E.Sub ι) : incl (base u X) = (legs C.N).act u (incl X)
  patterns : Set (NeutralPattern O)
  level {p} : p ∈ patterns → p.AtLevel
  value_mem {p} : p ∈ patterns → ∀ l, incl.range (C.cmValue .std p l)
  old {p} : p ∈ patterns → ∀ l, old (C.farLegs.emb.comp incl).range (C.farValue p l)

namespace Scope
attribute [simp] incl_base
variable (𝔰 : Scope C E)

abbrev Coord := 𝔰.patterns × CM.units × ℝ

def field : SubField C.FarSpace := (C.farLegs.emb.comp 𝔰.incl).range.adjoin fun q : 𝔰.Coord => C.farValue q.1 (q.2.1, q.2.2)

def Far : Lin := 𝔰.field.lin

instance : Tensor 𝔰.Far := inferInstanceAs (Tensor 𝔰.field.lin)
instance : Complete 𝔰.Far := inferInstanceAs (Complete 𝔰.field.lin)

@[irreducible] def emb : SitedFieldEmbedding 𝔰.Far C.FarSpace := 𝔰.field.incl

theorem range_emb : 𝔰.emb.range = 𝔰.field := by unfold emb; exact 𝔰.field.range_incl

theorem exists_const : ∃ c : SitedFieldEmbedding E 𝔰.Far, ∀ {ι : Type} [Finite ι] (X : E.Sub ι), 𝔰.emb (c X) = C.farLegs.emb (𝔰.incl X) :=
  𝔰.emb.exists_lift (C.farLegs.emb.comp 𝔰.incl) fun _ _ X => 𝔰.range_emb.ge (SubField.adjoin_const (SitedFieldEmbedding.range_self _ X))

theorem exists_coord (q : 𝔰.Coord) : ∃ X, 𝔰.emb X = C.farValue q.1 (q.2.1, q.2.2) :=
  𝔰.emb.range_apply.1 (𝔰.range_emb.ge (SubField.adjoin_self _ (fun q : 𝔰.Coord => C.farValue q.1 (q.2.1, q.2.2)) q))

def const : SitedFieldEmbedding E 𝔰.Far := 𝔰.exists_const.choose

def coord (q : 𝔰.Coord) : 𝔰.Far.Sub Unit := (𝔰.exists_coord q).choose

@[simp] theorem emb_const (X : E.Sub ι) : 𝔰.emb (𝔰.const X) = C.farLegs.emb (𝔰.incl X) := 𝔰.exists_const.choose_spec X
@[simp] theorem emb_coord (q) : 𝔰.emb (𝔰.coord q) = C.farValue q.1 (q.2.1, q.2.2) := (𝔰.exists_coord q).choose_spec

theorem image_const : 𝔰.const.range.image 𝔰.emb = (C.farLegs.emb.comp 𝔰.incl).range := by ext; simp

theorem generates : 𝔰.const.range.adjoin 𝔰.coord = ⊤ := top_unique fun _ _ X _ => by
  rw [← SubField.adjoin_map_iff 𝔰.emb, image_const]; simp only [emb_coord]; exact 𝔰.range_emb.le (𝔰.emb.range_self X)

theorem ext {Ω : Lin} [Tensor Ω] (σ τ : SitedFieldEmbedding 𝔰.Far Ω) (c : ∀ {ι : Type} [Finite ι] (X : E.Sub ι), σ (𝔰.const X) = τ (𝔰.const X))
    (h : ∀ q, σ (𝔰.coord q) = τ (𝔰.coord q)) (X : 𝔰.Far.Sub ι) : σ X = τ X :=
  σ.ext_adjoin τ (by rintro _ _ _ ⟨X, -, rfl⟩; exact c X) h (𝔰.generates.ge trivial)

theorem continuous_coord (p) : Continuous fun l => 𝔰.coord (p, l) := (Isometry.of_dist_eq 𝔰.emb.dist_eq).comp_continuous_iff.1 <| by
  simpa only [Function.comp_def, emb_coord] using (C.continuous_farValue p.1).comp (f := fun l : CM.units × ℝ => (l.1.1, l.2)) (by fun_prop)

structure Induces (φ : C.Triple) (τ : SitedFieldEmbedding 𝔰.Far 𝔰.Far) : Prop where
  unit : φ.2 ∈ CM.units
  modulus_eq : modulus φ.2 = Real.exp (C.Z.pos φ.1.1 - C.Z.pos φ.1.2)
  const {ι : Type} [Finite ι] (X : E.Sub ι) : τ (𝔰.const X) = 𝔰.const (𝔰.base φ.1 X)
  coord (q) : τ (𝔰.coord q) = 𝔰.coord (q.1, (⟨φ.2, unit⟩ : CM.units)⁻¹ * q.2.1, q.2.2 + C.Z.pos φ.1.1)

def Sym : Subgroup C.Triple where
  carrier := {φ | ∃ τ, 𝔰.Induces φ τ}
  one_mem' := ⟨.id _, one_mem _, by simp, by simp [Action.one_apply], fun _ => 𝔰.emb.eq_iff.1 (by simp)⟩
  mul_mem' := fun ⟨σ, a⟩ ⟨τ, b⟩ => ⟨τ.comp σ, mul_mem a.unit b.unit, by simp [a.modulus_eq, b.modulus_eq, ← Real.exp_add, C.Z.pos_mul]; ring,
    by simp [a.const, b.const, Action.mul_apply], fun _ => 𝔰.emb.eq_iff.1 (by simp [a.coord, b.coord, C.Z.pos_mul, mul_assoc, add_assoc])⟩
  inv_mem' := by
    rintro φ ⟨σ, a⟩
    have c {ι : Type} [Finite ι] (X : E.Sub ι) : σ (𝔰.const (𝔰.base φ.1⁻¹ X)) = 𝔰.const X := by simp [a.const]
    have k (q : 𝔰.Coord) : σ (𝔰.coord (q.1, (⟨φ.2⁻¹, inv_mem a.unit⟩ : CM.units)⁻¹ * q.2.1, q.2.2 + C.Z.pos φ.1.1⁻¹)) = 𝔰.coord q :=
      𝔰.emb.eq_iff.1 (by simp [a.coord])
    obtain ⟨τ, e⟩ := σ.exists_lift (.id _) fun _ _ _ => (𝔰.generates ▸
      SubField.adjoin_le.2 ⟨𝔰.const.range_le.2 fun _ _ X => σ.range_apply.2 ⟨_, c X⟩, fun q => σ.range_apply.2 ⟨_, k q⟩⟩ : ⊤ ≤ σ.range) trivial
    exact ⟨τ, inv_mem a.unit, by simp [a.modulus_eq, ← Real.exp_neg]; ring, fun X => σ.eq_iff.1 ((e _).trans (c X).symm),
      fun q => σ.eq_iff.1 ((e _).trans (k q).symm)⟩

variable {𝔰} in
theorem Sym.unit (φ : 𝔰.Sym) : φ.1.2 ∈ CM.units := φ.2.choose_spec.unit

variable {𝔰} in
theorem Sym.modulus_eq (φ : 𝔰.Sym) : modulus φ.1.2 = Real.exp (C.Z.pos φ.1.1.1 - C.Z.pos φ.1.1.2) := φ.2.choose_spec.modulus_eq

theorem exists_act : ∃ ρ : Action 𝔰.Sym 𝔰.Far, ∀ φ, 𝔰.Induces φ.1 (ρ φ) := by
  choose ρ h using fun φ : 𝔰.Sym => φ.2
  refine ⟨⟨ρ, 𝔰.ext (ρ 1) (.id _) (by simp [(h _).const, Action.one_apply]) fun _ => 𝔰.emb.eq_iff.1 (by simp [(h _).coord]),
    fun a b => 𝔰.ext _ ((ρ b).comp (ρ a)) (by simp [(h _).const, Action.mul_apply]) fun _ =>
      𝔰.emb.eq_iff.1 (by simp [(h _).coord, C.Z.pos_mul, mul_assoc, add_assoc]),
    fun _ => SitedFieldEmbedding.continuous_adjoin ρ ?_ (fun q => ?_) (𝔰.generates.ge trivial)⟩, h⟩
  · rintro _ _ _ ⟨X, -, rfl⟩
    exact (𝔰.const.continuous.comp ((𝔰.base.continuous X).comp continuous_subtype_val.fst)).congr fun φ => ((h φ).const X).symm
  · simp only [(h _).coord]; exact (𝔰.continuous_coord q.1).comp (by fun_prop)

def act : Action 𝔰.Sym 𝔰.Far := 𝔰.exists_act.choose

@[simp] theorem act_const (φ) (X : E.Sub ι) : 𝔰.act φ (𝔰.const X) = 𝔰.const (𝔰.base φ.1.1 X) := (𝔰.exists_act.choose_spec φ).const X

@[simp] theorem act_coord (φ q) : 𝔰.act φ (𝔰.coord q) = 𝔰.coord (q.1, (⟨φ.1.2, Sym.unit φ⟩ : CM.units)⁻¹ * q.2.1, q.2.2 + C.Z.pos φ.1.1.1) :=
  (𝔰.exists_act.choose_spec φ).coord q

theorem mem_of_sameType {φ : C.Triple} (u : φ.2 ∈ CM.units) (m : modulus φ.2 = Real.exp (C.Z.pos φ.1.1 - C.Z.pos φ.1.2))
    (t : SameType (C.farLegs.act φ.1) (fun q : 𝔰.Coord => C.farValue q.1 (q.2.1, q.2.2)) fun q => C.farValue q.1 (φ.label (q.2.1, q.2.2))) : φ ∈ 𝔰.Sym := by
  obtain ⟨σ, a, b⟩ := t.exists_emb
  have mem ⦃ι : Type⦄ [Finite ι] (X : E.Sub ι) : C.farLegs.field (C.farLegs.emb (𝔰.incl X)) := C.farLegs.range_emb.le (SitedFieldEmbedding.range_self ..)
  have le ⦃ι : Type⦄ [Finite ι] (X : 𝔰.Far.Sub ι) : (C.farLegs.field.adjoin fun q : 𝔰.Coord => C.farValue q.1 (q.2.1, q.2.2)) (𝔰.emb X) :=
    (sup_le_sup_right ((SitedFieldEmbedding.range_le _).2 mem) _ : 𝔰.field ≤ _) (𝔰.range_emb.le (𝔰.emb.range_self X))
  have c {ι : Type} [Finite ι] (X : E.Sub ι) : 𝔰.emb (𝔰.const (𝔰.base φ.1 X)) = σ.after 𝔰.emb le (𝔰.const X) := by
    rw [PartialFieldEmb.after_apply, emb_const, emb_const, a _ (mem X), incl_base]
    exact (legs C.N).ext (C.farLegs.emb.compPartialFieldEmb ((legs C.N).act φ.1)) ((C.farLegs.act φ.1).comp (C.farLegs.emb.toPartialFieldEmb ⊤) fun _ _ _ _ =>
      C.farLegs.range_emb.le (SitedFieldEmbedding.range_self ..)) le_rfl le_top (fun _ _ _ x => by simp [x, C.N.act.mem]) (by simp)
  have k (q : 𝔰.Coord) : 𝔰.emb (𝔰.coord (q.1, (⟨φ.2, u⟩ : CM.units)⁻¹ * q.2.1, q.2.2 + C.Z.pos φ.1.1)) = σ.after 𝔰.emb le (𝔰.coord q) := by
    rw [PartialFieldEmb.after_apply, emb_coord, emb_coord, b]; rfl
  obtain ⟨τ, e⟩ := 𝔰.emb.exists_lift (σ.after 𝔰.emb le) fun _ _ _ => (𝔰.generates ▸ SubField.adjoin_le.2
    ⟨𝔰.const.range_le.2 fun _ _ X => 𝔰.emb.range_apply.2 ⟨_, c X⟩, fun q => 𝔰.emb.range_apply.2 ⟨_, k q⟩⟩ : ⊤ ≤ 𝔰.emb.range.preimage (σ.after 𝔰.emb le)) trivial
  exact ⟨τ, u, m, fun X => 𝔰.emb.eq_iff.1 ((e _).trans (c X).symm), fun q => 𝔰.emb.eq_iff.1 ((e _).trans (k q).symm)⟩

theorem real_pair_mem (s) {z h} (m : (z, h) ∈ C.pairs) (u : h ∈ CM.units) : ((C.Z.real s, z * C.Z.real s), h) ∈ 𝔰.Sym := by
  refine 𝔰.mem_of_sameType u ?_ (by
    simpa only [TrueCover.Triple.label, C.Z.pos_real] using (C.sameType_farValue s m).comp fun q : 𝔰.Coord => (q.1.1, q.2.1.1, q.2.2))
  have : C.Z.pos z = -Real.log (modulus h) := (C.W.artin baseFieldEmbedding₂).pos_eq (C.mem_pairs.1 m)
  simp [C.Z.pos_mul, this, Real.exp_log (modulus_pos h)]

theorem pair_mem {z h} (m : (z, h) ∈ C.pairs) (u : h ∈ CM.units) : ((1, z), h) ∈ 𝔰.Sym := by simpa using 𝔰.real_pair_mem 0 m u

@[simps] def ofNormOne : NormOneGroup D FullAdeleRing →* 𝔰.Sym where
  toFun g := ⟨(1, g.1), 𝔰.pair_mem (C.mem_pairs.2 (by simp [CM.det, Prod.mk_one_one])) (Model.mem_units g)⟩
  map_one' := rfl
  map_mul' _ _ := Subtype.ext (by simp)

@[simps] def Fr (s : Width) : 𝔰.Sym := ⟨((C.Z.real (s 0), C.Z.real (s 1)), dilate (s 0 - s 1)), by
  simpa [← C.Z.real_add] using 𝔰.real_pair_mem (s 0) (C.real_mem_pairs (s 1 - s 0)) (Model.dilate_mem _)⟩

theorem exists_translate : ∃ ρ : Action LeafGroup 𝔰.Far, ∀ g, ρ (Full.toGc g) = 𝔰.act (𝔰.ofNormOne g) := by
  have o := Full.isOpenQuotientMap_toGc
  obtain ⟨ρ, e⟩ : ∃ ρ : LeafGroup → SitedFieldEmbedding 𝔰.Far 𝔰.Far, ∀ g, ρ (Full.toGc g) = 𝔰.act (𝔰.ofNormOne g) :=
    ⟨_, Function.FactorsThrough.extend_apply (e' := fun _ => .id _) fun g h e => SitedFieldEmbedding.ext fun _ _ => 𝔰.ext _ _ (by simp) fun q => 𝔰.emb.eq_iff.1 <| by
      simpa [mul_assoc] using Model.farValue_unseen C (𝔰.level q.1.2) (h := g⁻¹ * h) (by simp [e]) (h.1⁻¹ * q.2.1) q.2.2⟩
  refine ⟨⟨ρ, fun X => by rw [← map_one Full.toGc, e, map_one, Action.one_apply], o.surjective.forall₂.2 fun g h X => ?_, fun X => o.continuous_comp_iff.1 ?_⟩, e⟩
  · rw [← map_mul, e, e, e, map_mul, Action.mul_apply]
  · simp only [Function.comp_def, e]
    exact (𝔰.act.continuous X).comp ((continuous_const.prodMk continuous_subtype_val).subtype_mk _)

def translate : Action LeafGroup 𝔰.Far := 𝔰.exists_translate.choose

@[simp] theorem translate_toGc (g) : 𝔰.translate (Full.toGc g) = 𝔰.act (𝔰.ofNormOne g) := 𝔰.exists_translate.choose_spec g

def value (p : 𝔰.patterns) (l : CM.Label) : E.Sub Unit := (𝔰.incl.range_apply.1 (𝔰.value_mem p.2 l)).choose

@[simp] theorem incl_value (p l) : 𝔰.incl (𝔰.value p l) = C.cmValue .std p l := (𝔰.incl.range_apply.1 (𝔰.value_mem p.2 l)).choose_spec

instance {T : Type} (p) (l : T → CM.Label) : HasLim fun t => 𝔰.value p (l t) :=
  let ⟨_, c, o⟩ := exists_on_of_continuous (C.continuous_cmValue .std p.1)
  .of_fEmb (fun _ => 𝔰.incl) (.of_on c fun t => 𝔰.incl_value .. ▸ o (l t))

theorem exists_point {T : Type} {𝒰 : Ultrafilter T} {g : T → (Full D)ˣ} (t : Tendsto g 𝒰 (C.genericAt .std)) : ∃ x : SitedFieldEmbedding 𝔰.Far (FieldUltrapower 𝒰 E),
    (∀ {ι : Type} [Finite ι] (X : E.Sub ι), x (𝔰.const X) = udiag 𝒰 E X) ∧ ∀ q, x (𝔰.coord q) = ulim 𝒰 fun i => 𝔰.value q.1 (g i * q.2.1, q.2.2) := by
  have : SameType (𝔰.const.transfer (udiag 𝒰 E)) 𝔰.coord fun q => ulim 𝒰 fun i => 𝔰.value q.1 (g i * q.2.1, q.2.2) := by
    rintro α _ p q _ ⟨X, -, rfl⟩
    have l := (C.tendsToType_cmValue .std p (fun a => ((q a).1.1, (q a).2.1.1, (q a).2.2)) _ (SitedFieldEmbedding.range_self _ (𝔰.incl X))).comp t
    have r := tendsto_rk_ultralimit 𝒰 fun i => Lin.Sub.sigma (fun a => perm (p a) (𝔰.value (q a).1 (g i * (q a).2.1, (q a).2.2))) ⊓ X
    rw [← 𝔰.emb.rk_eq]
    simpa [blockOf, -Emb.rk_eq] using tendsto_nhds_unique r (l.congr fun i => .trans (by simp [blockOf, -Emb.rk_eq]) (𝔰.incl.rk_eq _))
  obtain ⟨σ, a, b⟩ := this.exists_emb
  exact ⟨σ.after (.id _) fun _ _ _ => 𝔰.generates.ge trivial, fun X => (a _ (𝔰.const.range_self X)).trans (by simp), b⟩

instance : (C.genericAt .std).NeBot := frequently_true_iff_neBot _ |>.1 ((C.frequently_genericAt .std (realSplit D ∅ place)).mono fun _ _ => trivial)

variable [IsRich E]

theorem swaps : 𝔰.const.range.Swaps ⊤ := .of_image 𝔰.emb <|
  (Nullstellensatz.Constants.swaps_baseConstants (rich_top.image (C.farLegs.emb.comp 𝔰.incl)).swaps).mono 𝔰.image_const.ge
    (𝔰.range_emb.trans_le (SubField.adjoin_le.2 ⟨le_baseConstantPart, fun q => 𝔰.old q.1.2 _⟩))

instance : IsRich 𝔰.Far := ⟨(rich_top.image 𝔰.const).packings.mono le_top, 𝔰.swaps.mono le_top le_rfl⟩

@[simps const act translate scaling Fr] def functions : Functions 𝔾c 𝔰.Sym E 𝔰.Far where
  const := 𝔰.const
  swaps := 𝔰.swaps
  enough := ⟨_, .of (C.genericAt .std), (𝔰.exists_point (g := id) (Ultrafilter.of_le _)).imp fun _ h => SitedFieldEmbedding.ext fun _ _ => h.1⟩
  base := 𝔰.base.comp ((MonoidHom.fst _ _).comp 𝔰.Sym.subtype) continuous_subtype_val.fst
  act := 𝔰.act
  act_const := 𝔰.act_const
  translate := 𝔰.translate
  translate_const := Full.isOpenQuotientMap_toGc.surjective.forall.2 fun g X => by rw [translate_toGc]; simp [Action.one_apply]
  scaling φ := 𝔾c.scaling φ.1.scale φ.1.scale_pos (Full.toAddr φ.1.2)
  scale_mul _ _ := by ext i; fin_cases i <;> simp [C.Z.pos_mul, Real.exp_add]
  aut_mul _ _ _ := by rw [𝔾c.scaling_aut, 𝔾c.scaling_aut, 𝔾c.scaling_aut]; simp [LeafGroup.conj_mul]
  continuous_scale := continuous_pi (Fin.forall_fin_two.2 (by simp; constructor <;> fun_prop))
  continuous_aut := LeafGroup.continuous_conj₂.comp (f := fun p : 𝔰.Sym × LeafGroup => ((Full.toAddr p.1.1.2)⁻¹, p.2)) (by fun_prop)
  act_translate φ := Full.isOpenQuotientMap_toGc.surjective.forall.2 fun g X => by
    have e : LeafGroup.conj (Full.toAddr φ.1.2)⁻¹ (Full.toGc g) = Full.toGc (G.conj φ.1.2⁻¹ g) :=
      congrArg G.toGc (Subtype.ext (show (Full.toAddr φ.1.2)⁻¹ * Full.toAddr g.1 * (Full.toAddr φ.1.2)⁻¹⁻¹ = Full.toAddr (φ.1.2⁻¹ * g.1 * φ.1.2⁻¹⁻¹) by simp))
    rw [𝔾c.scaling_aut, e, translate_toGc, translate_toGc, ← Action.mul_apply, ← Action.mul_apply]
    exact congrArg (𝔰.act · X) (Subtype.ext (Prod.ext (by simp) (show g.1 * φ.1.2 = φ.1.2 * (φ.1.2⁻¹ * g.1 * φ.1.2⁻¹⁻¹) by group)))
  exists_translate := Full.isOpenQuotientMap_toGc.surjective.forall.2 fun g =>
    ⟨𝔰.ofNormOne g, (𝔰.translate_toGc g).symm, by ext i; fin_cases i <;> simp, fun u => (LeafGroup.conj_val (Full.toG g)⁻¹ u).trans (by simp)⟩
  Fr := 𝔰.Fr
  continuous_Fr := Continuous.subtype_mk (by fun_prop) _
  Fr_add s t := Subtype.ext (by simp [C.Z.real_add, ← Model.dilate_add, add_sub_add_comm])
  Fr_comm _ _ := Subtype.ext (Prod.ext (Prod.ext (C.Z.real_comm ..) (C.Z.real_comm ..)) (Model.dilate_comm ..))
  scale_Fr _ := Fin.forall_fin_two.2 (by simp)
  aut_Fr s g := by rw [𝔾c.scaling_aut, Fr_coe, dilate, ← map_inv, ← map_inv, Model.conj_central]

@[simp] theorem functions_base (φ) : 𝔰.functions.base φ = 𝔰.base φ.1.1 := rfl

end Scope

abbrev Model [IsRich E] (𝔰 : Scope C E) := 𝔰.functions.Framed

end SteinbergForms

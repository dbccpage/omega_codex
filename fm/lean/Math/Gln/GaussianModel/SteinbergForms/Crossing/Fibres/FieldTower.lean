import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.BlockPermutations
import Gln.GaussianModel.SteinbergForms.Descent.Classes.RowClasses
import Gln.GaussianModel.SteinbergForms.Model.Scopes
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.Main
import Gln.GaussianModel.SteinbergForms.Variety.BaseChange
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Points.CountableKernels

noncomputable section
namespace SteinbergForms.Legs.Tower
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms Filter Topology Set
variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] (T T' : Tower C.N) {Ω : Lin} [Tensor Ω] {ι : Type} [Finite ι] {X : O.L.Sub ι} {ε : ℝ}

abbrev scalars : SitedFieldEmbedding T.k T.K := T.second.const.comp T.first.const

theorem mem_of_generators {N : SubField T.K} (c : T.scalars.range ≤ N)
    (h : ∀ (ι : Type) [Finite ι] (X : O.L.Sub ι), C.N.field X → N (T.second.const (T.first.old X)) ∧ N (T.second.old X)) (A : T.K.Sub ι) : N A :=
  have : ⊤ ≤ N.preimage T.second.const := T.first.generate ▸
    sup_le ((SitedFieldEmbedding.range_le _).2 fun _ _ X => c (T.scalars.range_self X)) ((PartialFieldEmb.range_le _).2 fun _ _ _ m => (h _ _ m).1)
  (T.second.generate ▸ sup_le ((SitedFieldEmbedding.range_le _).2 fun _ _ _ => this trivial) ((PartialFieldEmb.range_le _).2 fun _ _ _ m => (h _ _ m).2) : ⊤ ≤ N) trivial

theorem emb_ext {σ τ : SitedFieldEmbedding T.K Ω} (c : ∀ (ι : Type) [Finite ι] (X : T.k.Sub ι), σ (T.second.const (T.first.const X)) = τ (T.second.const (T.first.const X)))
    (h : ∀ (ι : Type) [Finite ι] (X : O.L.Sub ι), C.N.field X →
      σ (T.second.const (T.first.old X)) = τ (T.second.const (T.first.old X)) ∧ σ (T.second.old X) = τ (T.second.old X)) (A : T.K.Sub ι) : σ A = τ A :=
  T.mem_of_generators (N := .equalizer σ τ) ((SitedFieldEmbedding.range_le _).2 c) h A

theorem exists_shift (z) : ∃ σ : SitedFieldEmbedding T.K T.K, σ.comp T.second.const = T.second.const.comp (T.first.act z) ∧
    ∀ (ι : Type) [Finite ι] (A : O.L.Sub ι), C.N.field A → σ (T.second.old A) = T.second.old A :=
  (genericOver_of_conjugate (j := T.second.const.comp (T.first.act z)) fun z =>
    ⟨T.second.act z, SitedFieldEmbedding.ext fun _ _ _ => T.second.act_const .., fun _ _ _ => T.second.act_original z⟩).exists_emb T.second fun _ _ X n => by
      rw [T.second.eq_const_base n, ← T.point n, T.first.eq_const_base n]; simp

@[irreducible] def sym (u : C.Z × C.Z) : SitedFieldEmbedding T.K T.K := .comp (T.second.act u.2) (T.exists_shift u.1).choose

@[simp] theorem sym_const (u) (X : T.K₁.Sub ι) : T.sym u (T.second.const X) = T.second.const (T.first.act u.1 X) := by
  unfold sym; exact (congrArg (T.second.act _ ·) congr($((T.exists_shift u.1).choose_spec.1) X)).trans (T.second.act_const ..)

@[simp] theorem sym_second_embedding_eq_act (u) (m : C.N.field X) : T.sym u (T.second.old X) = T.second.old (C.N.act u.2 X) := by
  rw [sym, SitedFieldEmbedding.comp_apply, (T.exists_shift u.1).choose_spec.2 _ _ m, T.second.act_original _ m]

def action : Action (C.Z × C.Z) T.K where
  toFun := T.sym
  one_apply := T.emb_ext (τ := .id _) (by simp [Action.one_apply]) fun _ _ _ m => by simp [m, Action.one_apply]
  mul_apply u v := T.emb_ext (τ := (T.sym v).comp (T.sym u)) (by simp) fun _ _ _ m => by simp [m, C.N.act.mem _ m, Action.mul_apply]
  continuous A := continuous_iff_continuousAt.2 fun u => tendsto_iff_dist_tendsto_zero.2 <| And.right <|
    have k {ι : Type} [Finite ι] {A : T.K.Sub ι} (c : Continuous (T.sym · A)) : PartialFieldEmb.asymptotic (𝓝 u) (fun v => (T.sym v).toPartialFieldEmb ⊤) (fun _ => (T.sym u).toPartialFieldEmb ⊤) A :=
      ⟨⟨trivial, trivial⟩, tendsto_iff_dist_tendsto_zero.1 (c.tendsto u)⟩
    have c {ι : Type} [Finite ι] (X : T.K₁.Sub ι) := k ((T.second.const.continuous.comp ((T.first.act.continuous X).comp continuous_fst)).congr (T.sym_const · X |>.symm))
    T.mem_of_generators ((SitedFieldEmbedding.range_le _).2 fun _ _ _ => c _) (fun _ _ _ m =>
      ⟨c _, k (((T.second.act.continuous _).comp continuous_snd).congr fun u => (T.second.act_original _ m).trans (T.sym_second_embedding_eq_act u m).symm)⟩) A

@[simp] theorem action_apply (u) : T.action u = T.sym u := rfl

theorem legs_fst (m : C.N.field X) : T.legs.emb ((SteinbergForms.legs C.N).fst X) = T.second.const (T.first.old X) := T.legs.emb_fst m
theorem legs_snd (m : C.N.field X) : T.legs.emb ((SteinbergForms.legs C.N).snd X) = T.second.old X := T.legs.emb_snd m

theorem sym_legs (u) (X : (LegField C.N).Sub ι) : T.sym u (T.legs.emb X) = T.legs.emb ((SteinbergForms.legs C.N).act u X) :=
  (SteinbergForms.legs C.N).ext (((T.sym u).comp T.legs.emb).toPartialFieldEmb ⊤) (T.legs.emb.compPartialFieldEmb ((SteinbergForms.legs C.N).act u)) le_top le_rfl
    (fun _ _ X m => by simp [-emb_fst, -emb_snd, legs_fst, legs_snd, m, C.N.act.mem _ m, T.first.act_original _ m]) (by simp)

structure Hom where
  k : SitedFieldEmbedding T.k T'.k
  emb : SitedFieldEmbedding T.K T'.K
  const {ι : Type} [Finite ι] (X : T.k.Sub ι) : emb (T.second.const (T.first.const X)) = T'.second.const (T'.first.const (k X))
  fst {ι : Type} [Finite ι] {X : O.L.Sub ι} : C.N.field X → emb (T.second.const (T.first.old X)) = T'.second.const (T'.first.old X)
  snd {ι : Type} [Finite ι] {X : O.L.Sub ι} : C.N.field X → emb (T.second.old X) = T'.second.old X

variable {T T'}

theorem nonempty_hom (j : SitedFieldEmbedding T.k T'.k) (b : T'.first.base = j.compPartialFieldEmb T.first.base) : Nonempty (T.Hom T') := by
  obtain ⟨i, e, o⟩ := (genericOver_of_conjugate (j := T'.first.const.comp j) fun z => ⟨T'.first.act z, SitedFieldEmbedding.ext fun _ _ _ => T'.first.act_const ..,
    fun _ _ _ => T'.first.act_original z⟩).exists_emb T.first fun _ _ _ x => by rw [T'.first.eq_const_base x, b]; rfl
  obtain ⟨σ, c, s⟩ := Descent.exists_tower_hom T T' i fun _ _ _ x => o _ _ (C.N.act.constants_le x)
  exact ⟨j, σ, fun X => congr($c _).trans congr(T'.second.const ($e X)), fun m => congr($c _).trans congr(T'.second.const $(o _ _ m)), s _ _⟩

theorem Hom.emb_sym (f : T.Hom T') (u) (A : T.K.Sub ι) : f.emb (T.sym u A) = T'.sym u (f.emb A) :=
  T.emb_ext (σ := f.emb.comp (T.sym u)) (τ := (T'.sym u).comp f.emb) (by simp [f.const]) (fun _ _ _ m => by
    simp [m, f.fst, f.snd, C.N.act.mem _ m, T.first.act_original _ m, T'.first.act_original _ m]) A

theorem Hom.emb_legs (f : T.Hom T') (X : (LegField C.N).Sub ι) : f.emb (T.legs.emb X) = T'.legs.emb X :=
  (SteinbergForms.legs C.N).ext ((f.emb.comp T.legs.emb).toPartialFieldEmb ⊤) (T'.legs.emb.toPartialFieldEmb ⊤) le_top le_top
    (fun _ _ X m => by simp [-emb_fst, -emb_snd, legs_fst, legs_snd, m, f.fst, f.snd]) (by simp)

variable (T) in
theorem exists_merges : ∃ (T' : Tower C.N) (j : SitedFieldEmbedding T.k T'.k), T'.first.base = j.compPartialFieldEmb T.first.base ∧ Merges (⊤ : SubField T'.k) := by
  obtain ⟨k, _, _, j, a, m⟩ := Crossing.Fibres.exists_merges T.k
  have : IsRich k := ⟨m.toRich⟩
  exact ⟨Descent.tower C (base := j.compPartialFieldEmb T.first.base) (T.absolute.trans a), j, Descent.Enlarged.base_eq _, m⟩

theorem merges_scalars (h : Merges (⊤ : SubField T.k)) : Merges T.scalars.range := h.range (T.scalars.toPartialFieldEmb ⊤)

theorem exists_turn (h : Merges (⊤ : SubField T.k)) (A : T.K.Sub ι) {R : Set Site} (r : R.Finite) (p : 0 < ε) :
    ∃ Θ B, On Rᶜ Θ ∧ IsPacking Θ ∧ finitary B ∧ dist (Galois.turn Θ A) B < ε := by
  obtain ⟨P, le, part, gen⟩ := SteinbergRankThree.Constants.Small.exists_generating_part C.N
  let Q := (T.legs.fst.restrict le).range ⊔ (T.legs.snd.restrict le).range
  have leg (x : PartialFieldEmb C.N.field T.K) (c : ∀ (ι : Type) [Finite ι] (X : O.L.Sub ι), Neutral X → x X = T.second.const (T.first.old X)) (l : (x.restrict le).range ≤ Q) :
      C.N.field ≤ x.preimage (T.scalars.range ⊔ Q) := gen.trans (sup_le
    (fun _ _ X n => ⟨C.N.act.constants_le n, SubField.sup_left ((SitedFieldEmbedding.range_apply _).2 ⟨_, ((c _ _ n).trans congr(T.second.const $(T.first.eq_const_base n))).symm⟩)⟩)
    fun _ _ X m => ⟨le m, SubField.sup_right (l ((x.restrict le).range_self m))⟩)
  have mem := T.mem_of_generators (N := T.scalars.range ⊔ Q) le_sup_left (fun _ _ _ m => ⟨(leg T.legs.fst (fun _ _ _ _ => rfl) le_sup_left m).2,
    (leg T.legs.snd (fun _ _ _ n => (T.second.eq_const_base n).trans (by rw [T.point n])) le_sup_right m).2⟩) A
  rw [← Q.gen_members] at mem
  obtain ⟨α, _, q, g, _, ⟨Y, -, rfl⟩, d⟩ := SubField.exists_expr mem (half_pos p)
  obtain ⟨D, -, -, fin, dense⟩ := (IsPart.sup (RankTwoForms.Integers.Gauss.isPart_range part _) (RankTwoForms.Integers.Gauss.isPart_range part _) : IsPart Q).exists_dense
  obtain ⟨u, Z, m, near⟩ := dense (blockOf_mem (F := Q) (A := fun X : Q.Members => X.2.1) (fun X => X.2.2) q g) _ (half_pos p)
  obtain ⟨S, s, o⟩ := finitary_perm u (fin m)
  obtain ⟨Θ, -, off, pack, f⟩ := (merges_scalars h).merge (T.scalars.range_self Y) (r.union s)
  refine ⟨Θ, _, On.mono off (by simp), pack, finitary.relImage f ⟨S, s, o⟩, ?_⟩
  rw [← turnEmb_of_indep pack (X := perm u Z) (by sites), ← turnEmb_apply pack, ← turnEmb_apply pack, ← Hom.map_relImage, Emb.dist_eq, ← add_halves ε]
  exact (dist_triangle ..).trans_lt (add_lt_add d ((GaussianFoundations.dist_relImage ..).trans_lt (by simpa using near)))

variable (T) in
structure Part where
  field : SubField T.K
  part : IsPart field
  rich : field.Rich
  stable (u) : field ≤ field.preimage (T.sym u)
  ground : ∃ k ≤ T.scalars.range ⊓ field, k.Rich ∧ field ≤ old k

theorem top_le_fieldPart_scalars : ⊤ ≤ old T.scalars.range := T.second.const.rich_range.swaps_iff_le_exchangeable.1 T.second.swaps |>.trans <| auxiliary_comparison <| (SitedFieldEmbedding.range_le _).2 fun _ _ X =>
  (show T.scalars.range = T.first.const.range.image T.second.const by ext; simp) ▸
    (T.first.const.rich_range.exchangeable_image_iff _).2 (T.first.const.rich_range.swaps_iff_le_exchangeable.1 T.first.swaps (X := X) trivial)

theorem exists_part (h : Merges (⊤ : SubField T.k)) {P : SubField T.K} (part : IsPart P) : ∃ E : T.Part, P ≤ E.field := by
  obtain ⟨I, _, s, _, A, f, rfl⟩ := part
  let V : SubField T.K := ⨆ i, .gen fun u => T.action u (A i)
  have v : IsPart V := .iSup fun i => .of_separable (TopologicalSpace.isSeparable_range (T.action.continuous (A i))) fun u => (f i).imp fun _ h => ⟨h.1, SitedFieldEmbedding.on _ h.2⟩
  obtain ⟨N, le, q, rich, o⟩ := (merges_scalars h).exists_isPart_rich_le v (le_top.trans top_le_fieldPart_scalars)
  have gen (i u) : (N ⊔ V) (T.action u (A i)) := SubField.sup_right (SubField.mem_iSup i (SubField.gen_self (T.action · (A i)) u))
  refine ⟨⟨N ⊔ V, q.sup v, ⟨rich.packings.mono le_sup_left, (rich.swaps_iff_le_exchangeable.2 (sup_le Maass.le_baseConstantPart o)).mono le_sup_left le_rfl⟩, fun u =>
    sup_le (fun _ _ X m => ?_) (iSup_le fun i => SubField.gen_le.2 fun w => show (N ⊔ V) (T.action u _) from T.action.mul_apply w u (A i) ▸ gen i _),
    N, le_inf le le_sup_left, rich, sup_le Maass.le_baseConstantPart o⟩,
    SubField.gen_le.2 fun i => T.action.one_apply (A i) ▸ gen i 1⟩
  obtain ⟨X, rfl⟩ := (SitedFieldEmbedding.range_apply _).1 (le m)
  exact SubField.preimage_apply.2 (SubField.sup_left (by simpa using m))

namespace Part
variable (P : T.Part)

@[simps] def map (f : T.Hom T') : T'.Part :=
  ⟨P.field.image f.emb, RankTwoForms.Integers.Gauss.isPart_range P.part (f.emb.toPartialFieldEmb _), P.rich.image _, fun u _ _ _ ⟨X, m, e⟩ => ⟨_, P.stable u m, e ▸ f.emb_sym u X⟩, by
    obtain ⟨k, le, r, o⟩ := P.ground
    refine ⟨k.image f.emb, ?_, r.image _, ?_⟩ <;> rintro _ _ _ ⟨X, m, rfl⟩
    · obtain ⟨⟨Y, -, rfl⟩, m⟩ := le m
      exact ⟨⟨_, trivial, (f.const Y).symm⟩, _, m, rfl⟩
    · exact (r.exchangeable_image_iff f.emb).2 (o m)⟩

instance : IsRich P.field.lin := P.rich.isRich_lin

theorem isPart_top : IsPart (⊤ : SubField P.field.lin) := .of_image P.field.incl (show IsPart P.field.incl.range from P.field.range_incl.symm ▸ P.part)

theorem exists_subfield_top_le_fieldPart : ∃ k ≤ T.scalars.range.preimage P.field.incl, k.Rich ∧ ⊤ ≤ old k := by
  obtain ⟨k, le, r, o⟩ := P.ground
  have e : (k.preimage P.field.incl).image P.field.incl = k := le_antisymm (by rintro _ _ _ ⟨X, x, rfl⟩; exact x) <| by
    intro ι _ X m
    obtain ⟨X, rfl⟩ := P.field.exists_incl (le m).2; exact ⟨X, m, rfl⟩
  rw [← e] at r o
  replace r : (k.preimage P.field.incl).Rich := ⟨.of_image _ r.packings, .of_image _ r.swaps⟩
  exact ⟨k.preimage P.field.incl, fun _ _ _ m => (le m).1, r, fun _ _ X _ => (r.exchangeable_image_iff P.field.incl).1 (o (P.field.incl_mem X))⟩

def action : PAction (C.Z × C.Z) P.field :=
  { toFun u := (T.sym u).toPartialFieldEmb _, mem u _ m := P.stable u m, one_apply _ := T.action.one_apply _, mul_apply u w _ _ := T.action.mul_apply u w _,
    continuous _ := T.action.continuous _ }

theorem incl_action (u) (X : P.field.lin.Sub ι) : P.field.incl (P.action.toAction u X) = T.sym u (P.field.incl X) := P.action.incl_toAction ..

variable {E : Lin} [Tensor E] [Complete E] [IsRich E] {𝔰 : Scope C E} (le : (T.legs.emb.comp 𝔰.incl).range ≤ P.field)

@[simps incl proj base] def larger : 𝔰.functions.Larger 𝔰.Sym P.field.lin where
  incl := (T.legs.emb.comp 𝔰.incl).codRestrict _ fun _ _ X => le (SitedFieldEmbedding.range_self _ X)
  proj := .id _
  base := ⟨(P.action.toAction ·.1.1), P.action.toAction.one_apply, fun _ _ => P.action.toAction.mul_apply _ _, fun X => (P.action.toAction.continuous X).comp (by fun_prop)⟩
  base_incl φ X := P.field.incl.eq_iff.1 (by
    simp only [incl_action, SitedFieldEmbedding.incl_codRestrict, SitedFieldEmbedding.comp_apply, sym_legs, ← 𝔰.incl_base]; rfl)
  exists_translate := Full.isOpenQuotientMap_toGc.surjective.forall.2 fun g => ⟨𝔰.ofNormOne g, P.action.toAction.one_apply, (𝔰.translate_toGc g).symm,
    show TrueCover.Triple.scale (C := C) (1, g.1) = 1 by ext i; fin_cases i <;> simp, fun u => (LeafGroup.conj_val (Full.toG g)⁻¹ u).trans (by simp)⟩
  Fr := 𝔰.Fr
  continuous_Fr := 𝔰.functions.continuous_Fr
  Fr_add := 𝔰.functions.Fr_add
  Fr_comm := 𝔰.functions.Fr_comm
  proj_Fr _ := rfl

end Part
end SteinbergForms.Legs.Tower

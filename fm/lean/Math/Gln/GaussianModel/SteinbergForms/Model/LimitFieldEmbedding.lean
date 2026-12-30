import Gln.GaussianModel.SteinbergForms.Model.AdeleCoordinates
import Gln.GaussianModel.SteinbergForms.Model.FaithfulCoordinates
import Gln.GaussianModel.SteinbergForms.Model.RationalStructure
import Gln.GaussianModel.SteinbergForms.Model.LaminationLimit
import Gln.GaussianModel.SteinbergForms.Model.ChowTheorem.JetApproximation
import Gln.GaussianModel.SteinbergForms.Model.Restriction.OpenSubgroupCells02

noncomputable section

namespace SteinbergForms
open NumberField GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives Maass Filter Topology CM Model

variable {Ω : Lin} [Tensor Ω] {P I : Type}

section
variable {H G : DimGroup} [MulAction G P] (f : OpenHom H G)

theorem Sections.pull {K : Cell G → Ω.Sub Unit} {V w θ ε Y B} (h : Sections K V w θ ε Y B) : Sections (fun ψ => K (f.push ψ)) (f ⁻¹' V) w θ ε Y B :=
  ⟨h.share, fun {a _} s l p => by
    simpa only [f.push_smul, f.push_cube, f.tsupport_profile, f.volume_image, f.m_eq] using h.jets (f := f.profile a) (by simpa [f.tsupport_profile])
      (fun u => le_of_not_gt fun k => let ⟨u, m, _⟩ := (f.setOf_profile a (p := (1 < ·)) (by simp)).le k; (l u).not_gt m) p⟩

variable [Complete Ω] {S : Variety Ω G P} {v : S.Var} {B : I → Width → Ω.Sub Unit}

theorem Variety.Var.AreCoordinates.restrict (h : v.AreCoordinates B) (n) : (f.var n v).AreCoordinates B :=
  ⟨fun i _ p => (f.var_field n v).ge (h.mem i p), h.sections.imp fun _ k => k.mono fun _ k i =>
    let ⟨_, m, w, p, k⟩ := k i
    ⟨_, f.tendsto_one m, w, p, fun t p => let ⟨T, m, a, b, o, Y, c, s⟩ := k t p
      ⟨_, ⟨T, m, rfl⟩, a, b, o, Y, c, by simpa [f.push_scale] using s.pull f⟩⟩⟩

theorem Variety.Var.AreCoordinates.act (h : v.AreCoordinates B) (g : G) : v.AreCoordinates fun i t => v.act g (B i t) := by
  let f : OpenHom G G := OpenHom.twist ⟨.id G, .id, rfl, MeasureTheory.Measure.comap_id _⟩
    ⟨MulAut.conj g, show Continuous fun u => g * u * g⁻¹ by fun_prop, show Continuous fun u => g⁻¹ * u * g by fun_prop⟩
    ((MeasureTheory.measurePreserving_mul_right _ g⁻¹).comp (MeasureTheory.measurePreserving_mul_left _ g))
  have e (ψ) : (f.push ψ).about g = g • ψ := Cell.ext fun u a => by
    rw [Cell.mem_about, show u * g⁻¹ = f (g⁻¹ * u) from show _ = g * (g⁻¹ * u) * g⁻¹ by group, f.apply_mem_push]; simp
  refine ⟨fun i _ p => v.act.mem g (h.mem i p), h.sections.imp fun _ k => k.mono fun _ k i => ?_⟩
  obtain ⟨V, m, w, p, k⟩ := k i
  refine ⟨_, f.tendsto_one m, w, p, fun t p => ?_⟩
  obtain ⟨T, m, a, b, o, Y, c, s⟩ := k t p
  refine ⟨_, v.translate_mem m g, a, b, (v.act g).on (h.mem i p) o, Y, c, ?_⟩
  simpa [v.act_const g c, v.act_K g m, T.K_smul, ← f.push_scale, e] using
    ((Sections.map_iff (v.act g) (fun _ => v.field_K m _) (v.const_le c) (h.mem i p)).2 s).pull f

theorem Variety.Var.AreCoordinates.congr (h : v.AreCoordinates B) {A : I → Width → Ω.Sub Unit} (e : ∀ i t, t.Pos → B i t = A i t) : v.AreCoordinates A :=
  ⟨fun i t p => e i t p ▸ h.mem i p, h.sections.imp fun _ k => k.mono fun _ k i => (k i).imp fun _ => .imp_right <| .imp fun _ => .imp_right
    fun k t p => e i t p ▸ k t p⟩

end

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [Legs.Claims O.W] {C : TrueCover O} [C.Large]

variable (C) in
structure TrueCover.Separates (J : Set (NeutralPattern O)) : Prop where
  moves : ∃ p ∈ J, ∃ g : NormOneGroup D FullAdeleRing, G.realPart g = 1 ∧ C.farValue p (g.1, 0) ≠ C.farValue p (1, 0)
  global (g : NormOneGroup D FullAdeleRing) : G.realPart g = 1 → (∀ v h, (ℓ : 𝓞 F) ∉ v.asIdeal → ∃ r : v.adicCompletion F, Addr.fin v h g.1.1 = algebraMap _ _ r) →
    (∀ p ∈ J, C.farValue p (g.1, 0) = C.farValue p (1, 0)) →
      ∃ a : F, ∀ v h, (addrLevel : 𝓞 F) ∈ v.asIdeal → Addr.fin v h g.1.1 = algebraMap _ _ (algebraMap F (v.adicCompletion F) a)

variable [Complete Ω] [IsRich Ω] [MulAction 𝔾 P] {S : Variety Ω 𝔾 P} {E : Lin} [Tensor E] [Complete E] [IsRich E] {𝔰 : Scope C E} {v : S.Var}

variable (𝔰 v) in
structure Scope.Placed where
  const : SitedFieldEmbedding E Ω
  const_mem ⦃ι : Type⦄ [Finite ι] (X : E.Sub ι) : v.const (const X)
  {T : Type}
  𝒰 : Ultrafilter T
  pt : T → P
  tendsto : Tendsto pt 𝒰 S.generic
  limit : PartialFieldEmb v.field (FieldUltrapower 𝒰 Ω)
  limit_eq {ι : Type} [Finite ι] {A : Ω.Sub ι} {Y} {Z : T → Ω.Sub ι} [HasLim Z] : v.Values A Y → Tendsto (fun i => dist (Y (pt i)) (Z i)) 𝒰 (𝓝 0) →
    limit A = ulim 𝒰 Z
  value : SitedFieldEmbedding 𝔰.Far (FieldUltrapower 𝒰 E)
  value_const {ι : Type} [Finite ι] (X : E.Sub ι) : value (𝔰.const X) = udiag 𝒰 E X
  B : 𝔰.Index → Width → Ω.Sub Unit
  coordinates (p) : v.AreCoordinates fun h => B (p, h)
  fixed {u} (i) {s : Width} : s.Pos → u ∈ realFactor.U → v.act (Gd.real u) (B i s) = B i s
  special {g : NormOneGroup D FullAdeleRing} (i) {s : Width} : s.Pos → g.1 ∈ fits {column} →
    limit (v.act (LeafGroup.toTranslationGroup (Full.toGc g)) (B i s)) = const.upow 𝒰 (value (𝔰.translate (Full.toGc g) (𝔰.plain i s)))
  separates : C.Separates 𝔰.patterns
  forms : v.toGround.HasForms Gd.finite
  trivial : ∀ z ∈ Gd.scalars, ∀ T ∈ S.frames, ∀ x ψ, T.K ((z : 𝔾) • x) ψ = T.K x ψ
  top (w : Width) : w.Pos → ∃ T ∈ v.frames, T.width = w ∧ T.space = ⊤
  nhd : S.nhd ⊆ Set.range LeafGroup.toTranslationGroup

namespace Scope.Placed
variable (𝔓 : 𝔰.Placed v)

omit [IsRich Ω] [IsRich E] in
theorem mem (i) {s : Width} (p : s.Pos) : v.field (𝔓.B i s) := (𝔓.coordinates i.1).mem i.2 p

omit [IsRich Ω] in
theorem dist_act {g : NormOneGroup D FullAdeleRing} (e : G.realPart g = 1) (p) {s : Width} (q : s.Pos) : let B := 𝔓.B (p, ⟨1, plain_one, map_one _⟩) s
    dist B (v.act (LeafGroup.toTranslationGroup (Full.toGc g⁻¹)) B) = dist (C.farValue p (g.1, 0)) (C.farValue p (1, 0)) := by
  intro B
  have a := 𝔓.special (g := 1) (p, ⟨1, plain_one, map_one _⟩) q (one_mem _)
  rw [map_one, map_one, v.act.one_apply (𝔓.mem _ q), Action.one_apply] at a
  rw [← 𝔓.limit.dist_eq (𝔓.mem _ q) (v.act.mem _ (𝔓.mem _ q)), a, 𝔓.special _ q (inv_mem (fits_of_finite e _)), Emb.dist_eq, Emb.dist_eq, ← mul_one s,
    ← 𝔰.flow_plain Width.pos_one q, ← flow_translate, Emb.dist_eq, ← 𝔰.emb.dist_eq, dist_comm, translate_toGc]
  simp [plain, label, -map_inv]

theorem faithful : v.AreFaithful fun i : 𝔰.Index × {s : Width // s.Pos} => 𝔓.B i.1 i.2 := by
  obtain ⟨p, m, g, e, d⟩ := 𝔓.separates.moves
  let i : 𝔰.Index := (⟨p, m⟩, ⟨1, plain_one, map_one _⟩)
  refine ⟨𝔓.forms, fun {z} m _ _ X x => ?_, fun i => 𝔓.mem _ i.2.2, fun i => 𝔓.fixed _ i.2.2, ⟨Unit, inferInstance, _, dist_pos.2 d, fun ε q => ?_⟩,
    ⟨(i, ⟨1, Width.pos_one⟩), _, (dist_pos.1 ((dist_pos.2 d).trans_eq (𝔓.dist_act e ⟨p, m⟩ Width.pos_one).symm)).symm⟩, fun g r s f => ?_⟩
  · exact (v.act z).ext_adjoin (.refl v.field) (fun _ => v.act_const z) (fun q => (v.act_K z q.1.2 _).trans (𝔓.trivial z m _ (v.subset q.1.2) ..)) x
  · obtain ⟨n, w, ψ, h⟩ := (𝔓.coordinates i.1).shape 𝔓.top i.2 q
    refine ⟨n, w, ψ, ((continuous_pi fun _ => continuous_id).tendsto' (0 : ℝ) (0 : Width) rfl).frequently ((frequently_gt_nhds 0).mono fun t l => ?_)⟩
    have l := Width.pos_const.2 l
    refine ⟨l, _, 𝔓.mem i l, ?_, h _ l, _, (𝔓.dist_act e ⟨p, m⟩ l).ge⟩
    rintro _ ⟨c, k, rfl⟩
    exact SubField.sup_right (SubField.mem_iSup ((i, ⟨_, l⟩), ⟨c, k⟩) (SubField.single_self _))
  obtain ⟨g, rfl⟩ := Full.toG_surjective g
  rw [Full.realPart_toG_eq_one] at r
  refine (𝔓.separates.global g r (fun v _ l => (s v (notMem_excludedPlaces l) l).imp fun _ => (Full.fin_addr_eq_iff _).1) fun p m => dist_eq_zero.1 ?_).imp
    fun a h v k l => (Full.fin_addr_eq_iff k).2 (h v _ l)
  refine (𝔓.dist_act r ⟨p, m⟩ Width.pos_one).symm.trans (dist_eq_zero.2 (Eq.symm ?_))
  rw [map_inv, map_inv]
  exact (v.functionStabiliser fun i : 𝔰.Index × {s : Width // s.Pos} => 𝔓.mem i.1 i.2.2).inv_mem f (_, ⟨1, Width.pos_one⟩)

def comparison : 𝔰.functions.Comparison (𝔾c.incl.var 𝔓.nhd v) realFactor (𝔰.Index × {s : Width // s.Pos}) :=
  have act (g) (i : 𝔰.Index × {s : Width // s.Pos}) := 𝔾c.incl.var_act 𝔓.nhd v g (𝔓.mem i.1 i.2.2)
  have field := 𝔾c.incl.var_field 𝔓.nhd v
  { const := 𝔓.const
    const_mem := 𝔓.const_mem
    far i := 𝔰.plain i.1 i.2
    gen i := 𝔓.B i.1 i.2
    mem i := field.ge (𝔓.mem _ i.2.2)
    far_fixed _ m := 𝔰.translate_plain m ..
    gen_fixed i m := (act _ i).trans (𝔓.fixed _ i.2.2 m)
    far_generates := top_unique <| 𝔰.generates.ge.trans <| SubField.adjoin_le_adjoin fun q => by
      obtain ⟨g, h, e⟩ := 𝔰.exists_plain q
      exact e ▸ SubField.sup_right (SubField.mem_iSup (((q.1, h), ⟨![_, _],
        Fin.forall_fin_two.2 ⟨Real.exp_pos q.2.2, mul_pos (Real.exp_pos q.2.2) (modulus_pos q.2.1.1)⟩⟩), g) (SubField.single_self _))
    generates := by simp only [field, act]; exact 𝔓.faithful.generates
    fixed _ _ X m := by
      obtain ⟨x, f⟩ := (PAction.fixedBy_apply _).1 m
      simp only [act]
      exact 𝔓.faithful.mem_of_fixed (field.le x) fun u m => (𝔾c.incl.var_act 𝔓.nhd v _ (field.le x)).symm.trans (f _ ⟨u, m, rfl⟩)
    faithful r h := (Gd.proj_real r).symm.trans <| Gd.proj_scalars <| 𝔓.faithful.mem_scalars fun p =>
      have m := v.act.mem (LeafGroup.toTranslationGroup p.2) (𝔓.mem p.1.1 p.1.2.2)
      (𝔾c.incl.var_act 𝔓.nhd v _ m).symm.trans (h _ (field.ge m))
    𝒰 := 𝔓.𝒰
    pt i := 𝔾c.incl.pt.symm (𝔓.pt i)
    tendsto := (𝔾c.incl.tendsto_pt_symm S _).comp 𝔓.tendsto
    limit := 𝔓.limit.restrict field.le
    limit_eq {_ _ _ Y _ _} h := 𝔓.limit_eq ((𝔾c.incl.values_iff 𝔓.nhd v (Y := fun x => Y (𝔾c.incl.pt.symm x))).1 h)
    value := 𝔓.value
    value_const := 𝔓.value_const
    special r := by
      obtain ⟨u, a, w, b, h, p, e⟩ := exists_cartan r
      refine ⟨u, a, w, b, _, e, fun i c k => ?_⟩
      obtain ⟨g, l, rfl⟩ := exists_finite k
      rw [act, incl_ofD, Full.toGc_toG, ← map_mul Full.toGc]
      exact 𝔓.special i.1 i.2.2 (mul_mem (fits_of_finite l _) (.inr fun w => (p w).elim fun s e => (realMat_real h w).trans e.2 ▸ Matrix.isDiag_diagonal _)) }

variable {α : realFactor.R ≃ₜ* realFactor.R} (keeps : KeepsCosets realFactor.U α)

abbrev var := (𝔾c.twisted keeps).var (𝔓.nhd.trans (𝔾c.range_twisted keeps).ge) v

theorem exists_embedding : ∃ (α : _) (keeps : KeepsCosets realFactor.U (α : realFactor.R ≃ₜ* realFactor.R)) (e : 𝔰.functions.Embedding (𝔓.var keeps) (.refl _)),
    e.emb.comp 𝔰.const = 𝔓.const ∧ ∀ i s, s.Pos → e.emb (𝔰.plain i s) = 𝔓.B i s := by
  obtain ⟨α, e, keeps, a, b⟩ := 𝔓.comparison.exists_embedding
  have field := 𝔾c.incl.var_field 𝔓.nhd v
  have n := 𝔓.nhd.trans (𝔾c.range_twisted keeps).ge
  let f := 𝔾c.twisted keeps
  refine ⟨α, keeps, ⟨e.emb, e.const_mem, fun X => (f.var_field n v).ge (field.le (e.mem X)), (f.var_field n v).trans_le (field.ge.trans e.generates),
    fun g X => (e.emb_translate g X).trans ((𝔾c.incl.var_act _ v _ (field.le (e.mem X))).trans (f.var_act n v g (field.le (e.mem X))).symm),
    fun {_ _ X Y} h ε p => ?_⟩, a, fun i s p => b (i, ⟨s, p⟩)⟩
  exact ((f.tendsto_pt_symm S n).comp (𝔾c.incl.tendsto_pt S 𝔓.nhd)).frequently
    (e.values ((𝔾c.incl.values_iff 𝔓.nhd v).2 ((f.values_iff n v (Y := fun x => Y (f.pt.symm x))).1 h)) ε p)

theorem generates (e : 𝔰.functions.Embedding (𝔓.var keeps) (.refl _)) (h : ∀ i s, s.Pos → e.emb (𝔰.plain i s) = 𝔓.B i s) {w : Width} (p : w.Pos) (ψ : Cell 𝔾c)
    {ε : ℝ} (q : 0 < ε) : ∃ (ι : Type) (_ : Finite ι) (B : 𝔰.Far.Sub ι), ∀ t : Width, t.Pos → ∃ T ∈ (𝔓.var keeps).frames, T.width = t * w ∧
      ∃ X : Ω.Sub (ι ⊕ Unit), v.const X ∧ NearIso v.const ε T.space (fun _ : Unit => T.K (𝔓.var keeps).pt (t • ψ)) ⊤ fun _ =>
        X.relImage (e.emb (𝔰.act (𝔰.functions.flow t) B)) := by
  let f := 𝔾c.twisted keeps
  have range : f.range = LeafGroup.toTranslationGroup.range := SetLike.coe_injective (𝔾c.range_twisted keeps)
  have act (g) (X : 𝔰.Far.Sub Unit) : v.act (f g) (e.emb X) = e.emb (𝔰.translate g X) :=
    ((e.emb_translate g X).trans (f.var_act _ v g ((f.var_field _ v).le (e.mem X)))).symm
  let B (t) (i : 𝔰.Index × LeafGroup) := v.act (f i.2) (𝔓.B i.1 t)
  have eq {t s : Width} (p : t.Pos) (q : s.Pos) (i) : B (t * s) i = e.emb (𝔰.act (𝔰.functions.flow t) (𝔰.translate i.2 (𝔰.plain i.1 s))) := by
    rw [flow_translate, 𝔰.flow_plain q p, ← act, h _ _ (p.mul q)]
  have one {t : Width} (p : t.Pos) (i) := mul_one t ▸ eq p Width.pos_one i
  have moves {t : Width} (p : t.Pos) (g i) : dist (B t i) (v.act (f g) (B t i)) =
      dist (𝔰.translate i.2 (𝔰.plain i.1 1)) (𝔰.translate g (𝔰.translate i.2 (𝔰.plain i.1 1))) := by
    rw [one p, act, ← flow_translate, Emb.dist_eq, Emb.dist_eq]
  obtain ⟨n, s, a, pos, k⟩ := 𝔓.forms.generates 𝔓.top (B := B) (G₀ := f.range) (Z := Gd.scalars) (range ▸ Set.image_subset_range ..)
    (fun l => by
      obtain ⟨p, m, g, e, d⟩ := 𝔓.separates.moves
      exact d (dist_eq_zero.1 ((𝔓.dist_act e ⟨p, m⟩ Width.pos_one).symm.trans
        (dist_eq_zero.2 (𝔓.faithful.trivial (l (range.ge ⟨_, rfl⟩)) (𝔓.mem _ Width.pos_one)).symm))))
    (fun _ _ p => v.act.mem _ (𝔓.mem _ p))
    (fun i => (exists_on (𝔰.translate i.2 (𝔰.plain i.1 1))).imp fun _ => .imp_right fun o t p => one p i ▸ e.emb.on ((𝔰.act _).on o))
    (fun i _ => ((𝔓.coordinates i.1.1).act (f i.2)).shape 𝔓.top i.1.2)
    (by rintro _ ⟨g, rfl⟩ i; exact ⟨(i.1, i.2 * g), fun t p => by simp only [B, map_mul, v.act.mul_apply _ _ (𝔓.mem _ p)]⟩)
    (by
      rintro _ ⟨g, rfl⟩ m
      obtain ⟨⟨⟨i, s⟩, u⟩, d⟩ := not_forall.1 (mt 𝔓.faithful.mem_scalars m)
      obtain ⟨k, e⟩ := range.ge ⟨u, rfl⟩
      exact ⟨(i, k), _, dist_pos.2 (Ne.symm d), fun t p => by rw [moves p, ← moves s.2, ← e]⟩) 𝔓.trivial (range ▸ Gd.rigid) p (f.push ψ) q
  refine ⟨_, inferInstance, .pi fun k => 𝔰.translate (a k).2 (𝔰.plain (a k).1 (s k)), fun t p => ?_⟩
  obtain ⟨T, m, w, X, c, l⟩ := k t p
  refine ⟨_, ⟨T, m, rfl⟩, w, X, c, ?_⟩
  simpa [eq p (pos _), OpenHom.push_scale] using l

end Scope.Placed
end SteinbergForms

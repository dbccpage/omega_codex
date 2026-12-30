import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.Main
import Gln.GaussianModel.SteinbergForms.Canonical.LimitComparison.Positions
import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.PartialModel

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology SteinbergForms.Canonical.Types
variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E E' Fn K : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor E'] [Complete E']
  [Tensor Fn] [Complete Fn] [Tensor K] [ValuedField K] {𝔰 : Scope C E} {Φ P : Type} [Group Φ] [TopologicalSpace Φ] {𝓕 : Functions 𝔾c Φ E' Fn} {𝓜₀ : Model 𝔰} {𝓜 : 𝓕.Framed}
  {T : Legs.Tower C.N} {x x₀ : CM.Special} {ι : Type} [Finite ι]

omit [IsRich E] in
theorem _root_.SteinbergForms.Scope.HasValues.conj (h : 𝔰.HasValues x) (δ) : 𝔰.HasValues (x.conj δ) := fun p m l => by
  have := x.cmValue_conj (C := C) δ p ((Alg.unitOf FullAdeleRing δ)⁻¹ * l.1) l.2
  rw [mul_inv_cancel_left] at this; rw [this]; exact h p m _

@[simps] def Gauss.twist (𝒢 : Gauss K Position P 𝓕.const) (s : Φ) (f : Position ≃ₜ Position) : Gauss K Position P 𝓕.const :=
  ⟨𝒢.emb.comp (𝓕.base s), 𝒢.mean, (f.symm <| 𝒢.pos ·), fun y => (𝒢.val y).comp (𝓕.act s).toPoint, by simp [𝒢.val_const]⟩

namespace Base
variable (X : Base 𝓜₀ 𝓜 T)

@[simp] theorem u_incl (B : E.Sub ι) : X.u (X.L.incl B) = T.legs.emb (𝔰.incl B) := congr($X.comm B)

theorem base_incl (s) (B : E.Sub ι) : 𝓕.base s (X.L.incl B) = X.L.incl (𝔰.base (X.L.proj s).1.1 B) := by rw [X.ext.base_eq]; exact X.L.base_incl ..

variable [IsRich E'] [IsRich Fn]

abbrev change (h : 𝔰.HasValues x) : Change E' Fn 𝔰 x where
  const := 𝓕.const
  far := X.ext.emb
  base := X.L.incl
  model := ⟨𝓜₀⟩
  generates := X.ext.range_sup_range
  free := X.ext.isFree
  Ek := T.K
  incl := X.u
  legs := T.legs.emb
  comm := X.comm
  value g q := X.L.incl (𝔰.incl.range_apply.1 (h _ q.1.2 (g.1 * q.2.1, q.2.2))).choose
  incl_value g q := by rw [u_incl, (𝔰.incl.range_apply.1 (h _ q.1.2 _)).choose_spec]

omit [IsRich E'] in
theorem zeroEntropy (𝓜 : 𝓕.Framed) (B) : ZeroEntropy 𝓕.const.range B := by rw [← 𝓜.const_eq]; exact fun _ => (𝓜.v.noEntropy (A := B) (𝓜.field_eq.ge trivial)).direct

abbrev coord (l : Equiv.Perm Site × 𝔰.Coord) : Fn.Sub Unit := perm l.1 (X.ext.emb (𝔰.coord l.2))

omit [IsRich E'] [IsRich Fn] in
theorem act_coord' (s l) : 𝓕.act s (X.coord l) = X.coord (l.1, Crossing.Fibres.relabel (X.L.proj s) l.2) := (SitedFieldEmbedding.map_perm ..).trans (congrArg _ (X.act_coord ..))

omit [IsRich E'] [IsRich Fn] in
theorem sampled {I : Type} {K : I → Lin} [∀ p, Tensor (K p)] [∀ p, ValuedField (K p)] {P : I → Type} {𝒢 : ∀ p, Gauss (K p) Position (P p) 𝓕.const} {s : I → Φ} {f : I → _}
    (h : Sampled X.coord fun p => (𝒢 p).twist (s p) (f p)) (r) (g : Position ≃ₜ Position) : Sampled X.coord fun p => (𝒢 p).twist (r * s p) (g.trans (f p)) := by
  refine ⟨h.zero, h.generates, h.perm, fun q => ?_⟩
  obtain ⟨Γ, cm, 𝒟, 𝒞, gen, lists, H⟩ := h.imitated (g q)
  refine ⟨Γ, fun γ l => 𝓕.base r⁻¹ (cm γ (l.1, Crossing.Fibres.relabel (X.L.proj r) l.2)), 𝒟, 𝒞,
    ⟨fun _ => (gen.sites _).imp fun _ => .imp_right fun o _ => SitedFieldEmbedding.on _ (o _), fun 𝒲 _ γ t => ?_⟩, lists, fun p α _ l ε z => ?_⟩
  · obtain ⟨x, a, b⟩ := gen.emb 𝒲 t
    have lim (l) : HasLim fun i => cm (γ i) l := let ⟨_, c, o⟩ := gen.sites l; .of_on c fun _ => o _
    exact ⟨(SitedFieldEmbedding.uprod 𝒲 fun _ => 𝓕.base r⁻¹).comp (x.comp (𝓕.act r)), fun B => by simp [a, ← ulim_const_eq_ultrapowerDiagonal, -ulim_const_eq_ultrapowerDiagonal]; exact ulim_const_eq_ultrapowerDiagonal .., fun l => by simp only [SitedFieldEmbedding.comp_apply, act_coord', b]; simp⟩
  refine (H p (fun a => ((l a).1, Crossing.Fibres.relabel (X.L.proj r) (l a).2)) ε z).mono fun N H θ z => (H θ z).mono fun γ ⟨A, m, H⟩ =>
    ⟨_, g.continuous.tendsto q m, fun θ z Y => (H θ z Y).mono fun y H m => ?_⟩
  have e {B : E'.Sub Unit} : 𝓕.base r (𝓕.base r⁻¹ B) = B := by simp
  simp only [Gauss.twist_emb, Gauss.twist_val, SitedFieldEmbedding.comp_apply, Point.comp_apply, SitedFieldEmbedding.toPoint_apply, 𝓕.act.mul_apply, 𝓕.base.mul_apply] at H ⊢
  simpa only [Lax.map_pi, act_coord', e] using H (by simpa using m)

def Imitates (h : 𝔰.HasValues x) (t : NormOneGroup D FullAdeleRing) (𝒢 : Gauss K Position P 𝓕.const) : Prop := ∀ g, (X.change h).Imitates t g 𝒢 (.of g)

variable {X} {𝒢 : Gauss K Position P 𝓕.const} {h : 𝔰.HasValues x} {h₀ : 𝔰.HasValues x₀} {s a : Φ} {f f' : Position ≃ₜ Position} {t y : NormOneGroup D FullAdeleRing} {δ : Dˣ}

theorem Imitates.twist (H : X.Imitates h₀ (G.conj (Alg.unitOf FullAdeleRing δ) t * y) (𝒢.twist s f)) (zero : C.Z.pos (X.L.proj a).1.1.1 = 0)
    (pos : ∀ g, f' (.of g) = f (.of (G.conj (Alg.unitOf FullAdeleRing δ) g * y))) (gen : Tendsto (Alg.unitOf FullAdeleRing δ * ·) (C.genericAt x) (C.genericAt x₀))
    (law : ∀ p (g : NormOneGroup D FullAdeleRing) l r, (legs C.N).act (X.L.proj a).1.1 (C.cmValue x p (g.1 * l, r)) =
      C.cmValue x₀ p ((G.conj (Alg.unitOf FullAdeleRing δ) g * y).1 * ((X.L.proj a).1.2⁻¹ * l), r)) : X.Imitates h t (𝒢.twist (a * s) f') := fun g => by
  let c := G.conj (Alg.unitOf FullAdeleRing δ)
  let e : NormOneGroup D FullAdeleRing ≃ₜ NormOneGroup D FullAdeleRing := (equivOfBijective c.toMonoidHom (G.continuous_conj continuous_const continuous_id) c.bijective).toHomeomorph.trans (.mulRight y)
  have real (b) : ∃ b', (realSplit D ∅ CM.place).sl b' = c ((realSplit D ∅ CM.place).sl b) := by
    let R := realSplit D ∅ CM.place
    refine ⟨⟨(R.glAt (Alg.unitOf FullAdeleRing δ) * b.toGL * (R.glAt (Alg.unitOf FullAdeleRing δ))⁻¹).1, (Matrix.det_units_conj ..).trans b.2⟩, Subtype.ext ?_⟩
    refine .trans ?_ (R.conj_gl (Alg.unitOf FullAdeleRing δ) b.toGL).symm; exact congrArg R.gl (Units.ext rfl)
  choose r real using real
  let F (γ : Gamma D × _) := (MulAut.conjNormal δ γ.1, r γ.2)
  have spots (γ) : spot (c t * y) (F γ) = e (spot t γ) := show _ = c _ * y by simp [spot, F, real, c, Position.conj_of, mul_assoc]
  filter_upwards [(e.continuous.tendsto g).image_smallSets.eventually (H (e g))] with U H α _ l ε p
  filter_upwards [H (fun i => ((l i).1, Crossing.Fibres.relabel (X.L.proj a) (l i).2)) ε p] with N H θ pθ
  have lim : Tendsto (F ∘ ·) (lists C x t U N) (lists C x₀ (c t * y) (e '' U) N) := .inf
    (tendsto_comap_iff.2 (((tendsto_ample (Homeomorph.piCongrRight fun _ => e).continuous (Homeomorph.isOpenMap _)).comp tendsto_comap).congr fun _ => funext fun _ => (spots _).symm))
    (tendsto_piMap_pi fun _ => .inf (tendsto_comap_iff.2 ((((C.tendsto_genericAt x₀ (h := Alg.unitOf FullAdeleRing δ⁻¹) (by simp)).comp gen).comp tendsto_comap).congr
      fun _ => by simp [F, ← Position.conj_of, mul_assoc])) (tendsto_principal_principal.2 fun _ m => ⟨_, m, (spots _).symm⟩))
  filter_upwards [lim.eventually (H θ pθ)] with γ ⟨A, m, H⟩
  refine ⟨_, (f.symm.continuous.comp f'.continuous).tendsto' (.of g) _ (by simp [pos]; rfl) m, fun θ le Y => (H θ le Y).mono fun z H m => ?_⟩
  have coord (l) : 𝓕.act a ((X.change h).coord l) = (X.change h₀).coord (l.1, Crossing.Fibres.relabel (X.L.proj a) l.2) :=
    (SitedFieldEmbedding.map_perm ..).trans (congrArg _ (X.act_coord ..))
  have cm (γ l) : 𝓕.base a ((X.change h).cm ((NormOneGroup.of FullAdeleRing γ.1)⁻¹ * g) l) = (X.change h₀).cm ((NormOneGroup.of FullAdeleRing (F γ).1)⁻¹ * e g) (l.1, Crossing.Fibres.relabel (X.L.proj a) l.2) := by
    refine (SitedFieldEmbedding.map_perm ..).trans (congrArg _ ((X.base_incl ..).trans (congrArg _ (𝔰.incl.eq_iff.1 ?_))))
    have spec {B : (LegField C.N).Sub Unit} (p : ∃ A, 𝔰.incl A = B) := p.choose_spec
    rw [𝔰.incl_base, spec, spec, law, show e g = c g * y from rfl]; simp [Crossing.Fibres.relabel, zero, F, c, ← Position.conj_of, mul_assoc]
  simp only [Gauss.twist_emb, Gauss.twist_val, SitedFieldEmbedding.comp_apply, Point.comp_apply, SitedFieldEmbedding.toPoint_apply, 𝓕.act.mul_apply, 𝓕.base.mul_apply] at H ⊢
  simpa only [Lax.map_pi, coord, cm, Function.comp_apply] using H (by simpa using m)

theorem Imitates.conjugation (H : X.Imitates h t (𝒢.twist s f)) {b} (m : b ∈ CM.conjugations C) (fix : b.1 ∈ (C.W.artin x.emb).group) (e : (X.L.proj a).1 = ((b.1, b.1), b.2)) :
    X.Imitates h t (𝒢.twist (a * s) f) :=
  twist (h₀ := h) (δ := 1) (y := 1) (f := f) (by simpa using H) (e ▸ m.1) (by simp) (by simpa using! tendsto_id) fun p g l r => by
    obtain ⟨z, c⟩ := CM.conjugations.central m
    rw [e, CM.conjugations.act_cmValue m fix, ← mul_assoc, ← c, ← map_inv, show central z⁻¹ * g.1 = g.1 * central z⁻¹ from Units.ext (Algebra.commutes ..)]; simp [mul_assoc]

theorem Imitates.adele (H : X.Imitates (h.conj δ) (G.conj (Alg.unitOf FullAdeleRing δ) t * y) (𝒢.twist s (.refl _))) (e : (X.L.proj a).1 = (1, (Alg.unitOf FullAdeleRing δ)⁻¹ * y.1))
    (pos : ∀ g, f (.of g) = .of (G.conj (Alg.unitOf FullAdeleRing δ) g * y)) : X.Imitates h t (𝒢.twist (a * s) f) :=
  H.twist (by simp [e]) pos (x.tendsto_conj δ) fun p g l r => by rw [e, (legs C.N).act.one_apply (by simp), ← x.cmValue_conj δ]; simp [mul_assoc]

end Base
end SteinbergForms.Canonical

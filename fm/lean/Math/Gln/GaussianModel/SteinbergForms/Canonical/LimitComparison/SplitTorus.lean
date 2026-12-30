import Gln.GaussianModel.SteinbergForms.Canonical.LimitComparison.Limit
import Gln.GaussianModel.SteinbergForms.Canonical.Separation.LimitFibre

noncomputable section
namespace SteinbergForms.Canonical.Approach
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Crossing Crossing.Fibres MeasureTheory
variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E E' Fn : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor E'] [Complete E']
  [Tensor Fn] [Complete Fn] {𝔰 : Scope C E} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {𝓕 : Functions 𝔾c Φ E' Fn} {𝓜₀ : Model 𝔰} {𝓜 : 𝓕.Framed} {T : Legs.Tower C.N}
  {X : Base 𝓜₀ 𝓜 T} {𝒱 : Ultrafilter ℕ} [SteinbergRankThree.Datum] (A : Approach X 𝒱) {ι : Type} [Finite ι] {s : Φ} {x : CM.Special}

abbrev sym : 𝔰.Sym := ⟨((A.γ⁻¹, A.γ⁻¹), A.z), CM.conjugations.mem_sym 𝔰 A.mem⟩

def IsPlain (s : Φ) : Prop := X.L.proj s = hecke 𝔰 A.G A.kind * A.sym

theorem size_le (i) : (A.fibre i).Y.toric.size 0 + (A.fibre i).Y.toric.size 1 ≤ 1 + SteinbergRankThree.Datum.ℓ ^ A.kind * SteinbergRankThree.Datum.ℓ :=
  add_le_add (Filling.Filled.size_zero _).le (le_of_tendsto (Filling.Filled.size_one _) ((A.fibre i).tubular.kind.mono fun _ h => by simpa using (h _ (Finset.mem_singleton_self _)).size.2))

theorem families_fixed (i z) (l : CM.Label) :
    Cover.Points.families (A.fibre i).Y (Cover.Points.fixed _ z) ((offset A.G.c.𝔭 A.kind)⁻¹ * l.1, l.2) = A.G.c.fixed (A.fibre i).P.V 0 (A.fibre i).F.pt z l := by
  obtain ⟨F, e⟩ := (A.fibre i).F.exists_multiple (c := SteinbergRankThree.Datum.ℓ ^ A.kind) (NeZero.ne _) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) Padic.norm_p_lt_one.le)
  refine .trans ?_ ((fixed_smul A.G.c e z ((offset A.G.c.𝔭 A.kind)⁻¹ * l.1, l.2)).trans (by rw [mul_inv_cancel_left]))
  simp only [Cover.Points.families, Cover.Points.fixed, Equiv.apply_symm_apply, Local.Choice.fixed]
  exact congrFun (Cover.Points.family_congr ((A.fibre i).pt_out.mono fun i h => by simp [h, e]; rfl)) _

theorem tendsto_special {t} (fix : A.G.c.Fixes x 0 (Matrix.SpecialLinearGroup.toGL t)) {p} (m : p ∈ 𝔰.patterns) (l) : Tendsto (fun i => dist
    ((A.fibre i).b.emb (T.legs.emb ((legs C.N).act (A.γ⁻¹, A.γ⁻¹) (C.cmValue x p l))))
    (((p.push Scope.toAddress).map ((A.fibre i).P.diag.comp A.𝔊.const.toSitedFieldEmbedding)).value (Sheets.fixedFamily A.G.c 0 t.toGL (A.fibre i).F l))) 𝒱 (𝓝 0) := by
  obtain ⟨b, sp, diag⟩ := A.ready.exists_approach A.γ fix A.big (.of_forall A.circle) (A.fibre · |>.anchor.off)
  obtain ⟨y, diag, e⟩ := diag A.field
  choose w one eq using fun i => AtPrime.exists_twist (A.fibre i).b (b i)
  have lim := A.isDiagonal.tendsto_one (w := w) diag (fun i => (A.q.restricts.pos_eq _).symm.trans ((congrArg _ (one i)).trans A.q.Z.pos_one))
    fun B => ⟨A.emb_eq B, by simp only [e, eq]; rfl⟩
  refine (tendsto_iff_dist_tendsto_zero.1 (((T.second.act.continuous (T.legs.emb ((legs C.N).act (A.γ⁻¹, A.γ⁻¹) (C.cmValue x p l)))).tendsto 1).comp lim)).congr fun i => ?_
  have := (sp i).2 (p.push Scope.toAddress)
  rw [Scope.push_toAddress (𝔰.level m) A.ready.small.coprime] at this
  refine .trans ?_ (congrArg _ (this (A.ready.keeps _ m) l).symm)
  rw [eq, T.second.act.one_apply, dist_comm]; exact ((A.fibre i).b.emb.dist_eq ..).symm

variable {A}

theorem IsPlain.aims (h : A.IsPlain s) : A.Aims s := by rw [Aims, h]; simp [hecke, mul_assoc]

variable [IsRich E'] [IsRich Fn] (L : A.Limit) (plain : A.IsPlain s) (h : 𝔰.HasValues x) {t : NormOneGroup D FullAdeleRing} (fix : A.G.c.Fixes x 0 (Types.unlift A.G.c t).2.toGL)

abbrev Limit.fixed : Types.Fixed (X.change h) A.𝔊.K (hyperfilter ℕ) (fun i => (A.fibre (L.π i)).P.V.K) A.G.c 0 (Types.unlift A.G.c t).2 where
  circle i := ⟨_, _, _, A.one_le (L.π i), A.circle _⟩
  const := A.𝔊.const.toSitedFieldEmbedding
  ext _ := .id _
  emb i := ((A.fibre (L.π i)).whole.comp X.u).comp (𝓕.base s)
  marks := A.𝔪
  scales _ := .id
  off _ := (A.fibre _).anchor.off
  packs ι _ _ := by
    obtain ⟨⟨k, le, r, -⟩, g, -, c, e⟩ := And.intro X.old plain.aims.exists_emb
    obtain ⟨Ψ, p, m⟩ := r.packings ι
    obtain ⟨Y, -, y⟩ := le m
    refine ⟨Ψ, A.G.j (T.first.const Y), p, fun f => le_of_eq (.trans (by simp only [← Hom.map_map, Emb.rk_eq]) (A.G.trivialValuation one_pos f Y).symm), fun i => ?_⟩
    exact (congrArg ((A.fibre _).b.emb ·) ((e Ψ).trans ((congrArg (g ·) y.symm).trans congr($c Y)))).trans (((A.fibre _).b.const _).trans (by simp))
  lines := ⟨_, _, _, _, _, A.G.lines⟩
  same _ := A.good.2.mono fun _ h => h (A.fibre _).anchor.off
  takes i := ((A.fibre (L.π i)).anchor.ae_takes (over_shift (σ := A.sym) 𝓜₀ X.ext.isFree X.ext.range_sup_range X.comm rfl A.kind) X.part).mono fun _ ⟨ψ, c, t⟩ =>
    ⟨ψ.comp (𝓕.act s), SitedFieldEmbedding.ext fun _ _ B => (congrArg (ψ ·) (𝓕.act_const ..)).trans congr($c _),
      fun q => (congrArg (ψ ·) (X.ext.emb_act s _).symm).trans (by rw [plain]; exact t q)⟩
  directs := fix.directs
  factor := L.c
  factor_pos := L.c_pos

omit [IsRich E'] [IsRich Fn] in
include plain in
theorem IsPlain.map_coord {i y ψ} (t : Filling.Map.Takes (A.fibre i).Y A.𝔪 A.𝔊.const.toSitedFieldEmbedding 𝓕 (X.ext.emb.comp (𝔰.act (A.fibre i).σ)) (A.fibre i).emb y ψ) (q) :
    (A.fibre i).map y (𝓕.act s (X.ext.emb (𝔰.coord q))) = Filling.Map.value (A.fibre i).Y A.𝔪 A.𝔊.const.toSitedFieldEmbedding y q.1 ((offset A.G.c.𝔭 A.kind)⁻¹ * q.2.1, q.2.2) := by
  rw [FilledFibreOverMultiple.map, (A.fibre _).input.map_eq t, X.act_coord]
  refine .trans ?_ (t.eq (q.1, (⟨_, Scope.Sym.unit (hecke 𝔰 A.G A.kind)⟩ : CM.units)⁻¹ * q.2.1, q.2.2))
  rw [SitedFieldEmbedding.comp_apply, 𝔰.act_coord, plain]
  refine congrArg (ψ <| X.ext.emb <| 𝔰.coord ·) (Prod.ext rfl (Prod.ext (Subtype.ext ?_) ?_)) <;> simp [(A.fibre _).σ_eq, hecke, mul_assoc]

include plain in
theorem IsPlain.value_eq (g q) :
    T.second.act A.frob (X.u (𝓕.base s ((X.change h).value g q))) = T.legs.emb ((legs C.N).act (A.γ⁻¹, A.γ⁻¹) (C.cmValue x q.1 (g.1 * q.2.1, q.2.2))) := by
  have spec {B : (LegField C.N).Sub Unit} (p : ∃ A, 𝔰.incl A = B) := p.choose_spec
  simp only [X.base_incl, X.u_incl, act_legs, ← 𝔰.incl_base, ← Action.mul_apply]
  rw [𝔰.incl_base, spec, plain]; simp [hecke, mul_assoc]

omit [Sheaves O.L] in
theorem mat_offset (c : Local.Choice) (j) : (c.mat (offset c.𝔭 j)⁻¹).1 = .diagonal (Cover.Points.step j) := by
  rw [offset_eq, ← map_pow, ← Local.stretch_pow, ← map_inv, c.mat_adele]
  refine Units.inv_eq_of_mul_eq_one_left ?_
  rw [Local.val_stretch _ (by simp [NeZero.ne]), Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr with i; by_cases h : i = 0 <;> simp [Cover.Points.step, h, NeZero.ne]

theorem Limit.special (g l) :
    Tendsto (fun i => dist ((L.fixed plain h fix).emb i ((X.change h).cm g l)) ((L.fixed plain h fix).val g (Types.unlift A.G.c t).2 l i)) L.𝒰 (𝓝 0) :=
  (A.tendsto_special fix l.2.1.2 (g.1 * l.2.2.1, l.2.2.2) |>.comp L.tendsto).congr fun i => by
    simp only [Function.comp_apply]
    rw [Types.Change.cm, Types.Fixed.val, SitedFieldEmbedding.map_perm, (perm l.1).dist_eq]
    refine congrArg₂ dist ?_ ?_
    · rw [SitedFieldEmbedding.comp_apply, SitedFieldEmbedding.comp_apply, SitedFieldEmbedding.comp_apply]; exact congrArg _ (plain.value_eq h g l.2).symm
    simp only [SitedFieldEmbedding.id_apply, Scope.values, Sheets.fixedFamily, Types.shift, Types.line]

set_option maxHeartbeats 500000 in
include plain fix in
theorem Limit.imitates : X.Imitates h t (L.gauss.twist s (.refl _)) ∧
    ((X.change h).funs (L.gauss.twist s (.refl _))).Homogeneous L.fibre.gauss.mean L.gauss.pos Position.haar (Types.place A.G.c ∘ Cover.Points.flip) := by
  have := X.generating
  obtain ⟨κ, conj⟩ := Types.exists_conj (A.G.c.mat (offset A.G.c.𝔭 A.kind)⁻¹)
  have located := Types.located (Y := fun i => (A.fibre (L.π i)).Y) (M := (A.M <| L.π ·)) (A.fibre 0).tubular.big (A.big.comp L.tendsto) (fun _ => (A.fibre _).tubular.bumps)
    (fun _ => A.onCircle _) (L.fixed plain h fix) (φ := fun i y => ((A.fibre (L.π i)).map y).comp (𝓕.act s)) (fun _ => (A.fibre _).input.ergodic) ⟨_, .of_forall fun _ => A.size_le _⟩
    (fun i y => SitedFieldEmbedding.ext fun _ _ B => (congrArg ((A.fibre _).map y ·) (𝓕.act_const ..)).trans congr($(FilledFibreOverMultiple.map_const _ y) _))
    (fun B _ p => (Mapping.exists_weight (A.mapping s) B p).imp fun _ => .imp_right fun h => .of_forall fun i => by simpa only [map_mapping] using h (L.π i))
    (by simp [offset_eq]) (mat_offset ..) conj (fun _ => ⟨_, (A.fibre _).tubular⟩)
    (fun i => (A.fibre (L.π i)).input.fixed.mono fun z ⟨_, t⟩ => ⟨t.good, fun q => by
      rw [Filling.Map.value, A.families_fixed _ z (q.2.1, q.2.2)]; simp only [SitedFieldEmbedding.id_apply, Scope.values, ← A.𝔪.eq, Theta.Pattern.map_map]
      exact congrArg (fun j => ((A.𝔪.pat q.1).map j).value (A.G.c.fixed (A.fibre (L.π i)).P.V 0 (A.fibre (L.π i)).F.pt z (q.2.1, q.2.2))) (SitedFieldEmbedding.ext (by simp))⟩)
    (fun i r => ((A.fibre (L.π i)).input.deep_takes r).mono fun y t => ⟨t.good, fun g => plain.map_coord (t.move (A.fibre _).input.translate g)⟩)
  have flat := Types.flat_of_framed 𝓜.v 𝓜.const_eq 𝓜.field_eq
  refine (fun t => ⟨fun g => ?_, (L.fixed plain h fix).homogeneous (V := L.V) (𝒢 := L.gauss.twist s (.refl _)) t (A.big.comp L.tendsto) flat (L.special plain h fix) located (Base.zeroEntropy 𝓜) L.law⟩) ?_
  swap
  · rw [← show Types.place A.G.c (Types.unlift A.G.c g) = .of g by rw [Types.place, Types.lift_eq, ContinuousMulEquiv.symm_apply_apply]]
    exact (Types.eventually_near g κ).mono fun _ => (L.fixed plain h fix).imitated g t (A.big.comp L.tendsto) flat (L.special plain h fix) (located _)
  refine ⟨L.fibre.pt, L.fibre.mean_eq, fun y => ?_, fun B => ?_, fun y _ _ B => ?_⟩
  · simpa only [Gauss.twist_pos, Homeomorph.refl_symm, Homeomorph.refl_apply, id] using L.tendsto_pos y
  · simp only [Gauss.twist_emb, gauss_emb, SitedFieldEmbedding.comp_apply, L.emb_eq]
  simp only [Gauss.twist_val, Point.comp_apply, SitedFieldEmbedding.toPoint_apply, SitedFieldEmbedding.comp_apply, L.val_eq]

end SteinbergForms.Canonical.Approach

import Gln.GaussianModel.SteinbergForms.Crossing.ModelClasses
import Gln.GaussianModel.SteinbergForms.Crossing.Averaging.SmallToMiddleFibre
import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.BasisTerms
import Gln.GaussianModel.SteinbergForms.Variety.BaseChange

noncomputable section
namespace SteinbergForms.Crossing
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Matrix Descent Cyc MeasureTheory

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E Fn : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor Fn] [Complete Fn]
  {𝔰 : Scope C E} {𝓜₀ : Model 𝔰} {e : 𝔾c → ℝ}

theorem ultralimit_act {H : Type} [Group H] [TopologicalSpace H] {K : Lin} [Tensor K] [Complete K] (ρ : Action H K) {I ι : Type} [Finite ι] {𝒰 : Ultrafilter I} {x : I → H} {z}
    (t : Tendsto x 𝒰 (𝓝 z)) (X : K.Sub ι) : SitedFieldEmbedding.ulim 𝒰 (ρ <| x ·) X = udiag 𝒰 K (ρ z X) :=
  have : HasLim fun i => ρ (x i) X := let ⟨_, c, o⟩ := exists_on X; .of_on c fun _ => SitedFieldEmbedding.on _ o
  (ultralimit_eq_diagonal_iff ..).2 (((ρ.continuous X).tendsto z).comp t)

variable (𝔰) in
def inert : Subgroup C.Z := 𝔰.Sym.comap ((MonoidHom.inl _ _).comp (.inr _ _))

@[simps] def ofInert : inert 𝔰 →* 𝔰.Sym := ⟨⟨fun z => ⟨((1, z), 1), z.2⟩, rfl⟩, fun _ _ => Subtype.ext (by simp)⟩

theorem pos_inert (z : inert 𝔰) : C.Z.pos z = 0 := by simpa using (Scope.Sym.modulus_eq (ofInert z)).symm

theorem scaling_inert (z : inert 𝔰) : 𝔰.functions.scaling (ofInert z) = 1 :=
  Scaling.ext (funext (Fin.forall_fin_two.2 (by simp [pos_inert]))) (DFunLike.ext _ _ fun g => (𝔾c.scaling_aut ..).trans (by simp; rfl))

instance : CompactSpace (inert 𝔰) := isCompact_iff_compactSpace.1 <| (isCompact_iff_compactSpace.2 (inferInstance : CompactSpace C.Z.ker)).of_isClosed_subset (by
  refine isClosed_iff_clusterPt.2 fun z h => ?_
  obtain ⟨𝒰, t⟩ := exists_ultrafilter_iff.2 (mem_closure_iff_comap_neBot.1 h.mem_closure)
  replace t := tendsto_iff_comap.2 t
  let σ := SitedFieldEmbedding.ulim 𝒰 fun z => 𝔰.act (ofInert z)
  have c {ι : Type} [Finite ι] (X : E.Sub ι) : σ (𝔰.const X) = udiag _ _ (𝔰.const (𝔰.base (1, z) X)) := by
    have : HasLim fun z : inert 𝔰 => 𝔰.act (ofInert z) (𝔰.const X) := let ⟨_, c, o⟩ := exists_on (𝔰.const X); .of_on c fun _ => SitedFieldEmbedding.on _ o
    exact (ultralimit_eq_diagonal_iff (X := fun z : inert 𝔰 => 𝔰.act (ofInert z) (𝔰.const X)) ..).2 (((𝔰.const.continuous.comp (𝔰.base.continuous X)).tendsto _).comp
      (tendsto_const_nhds.prodMk_nhds t) |>.congr fun _ => (𝔰.act_const (ofInert _) X).symm)
  have k (q) : σ (𝔰.coord q) = udiag _ _ (𝔰.coord q) := congrArg (ulim 𝒰) (funext fun z => (𝔰.act_coord ..).trans (by simp [show (⟨1, _⟩ : CM.units) = 1 from rfl]))
  obtain ⟨τ, e⟩ := (udiag 𝒰 𝔰.Far).exists_lift σ fun _ _ _ => (𝔰.generates ▸ SubField.adjoin_le.2 ⟨𝔰.const.range_le.2 fun _ _ X =>
    SubField.preimage_apply.2 (c X ▸ SitedFieldEmbedding.range_self ..), fun q => SubField.preimage_apply.2 (k q ▸ SitedFieldEmbedding.range_self ..)⟩ : ⊤ ≤ (udiag 𝒰 𝔰.Far).range.preimage σ) trivial
  exact ⟨τ, one_mem _, by simp [tendsto_nhds_unique ((C.Z.continuous_pos.tendsto z).comp t) (tendsto_const_nhds.congr fun z => (pos_inert z).symm)],
    fun X => (udiag 𝒰 _).eq_iff.1 ((e _).trans (c X)), fun q => ((udiag 𝒰 _).eq_iff.1 ((e _).trans (k q))).trans (by simp [show (⟨1, _⟩ : CM.units) = 1 from rfl])⟩)
  fun z m => by simpa using pos_inert ⟨z, m⟩

variable [𝓜₀.S.Smooth] (B : Basis 𝓜₀ e) {y : Cyc (FieldUltrapower B.𝒰 B.K) 𝓜₀.v.toGround} {size : ℝ}

def coords (y : Cyc (FieldUltrapower B.𝒰 B.K) 𝓜₀.v.toGround) : Fin B.r → ℝ := (pair B.base e y <| B.y ·) ᵥ* B.matrix⁻¹

def value (y : Cyc (FieldUltrapower B.𝒰 B.K) 𝓜₀.v.toGround) (ξ : (Fin B.r → ℝ) × ℝ) : ℝ := y.frame.unit * (coords B y ⬝ᵥ ξ.1) + (1 - rk y.frame.space) * ξ.2

omit [𝓜₀.S.Smooth] in
variable {B} in
theorem value_sym {s σ M} (h : coords B (y.sym (𝓜₀.sym s) σ) = coords B y ᵥ* M) (ξ) :
    value B (y.sym (𝓜₀.sym s) σ) ξ = value B y ((𝔾c.vol (𝔰.functions.scaling s).scale)⁻¹ • M *ᵥ ξ.1, ξ.2) := by
  have r : rk ((𝓜₀.sym s).frame y.frame).space = rk y.frame.space := by
    rw [← (𝓜₀.sym _).map_space y.mem, 𝓜₀.sym_emb _ (𝓜₀.v.const_space y.mem)]; exact Emb.rk_eq ..
  have u := r
  rw [Frame.rk_space, Frame.rk_space, (𝓜₀.sym s).width_eq y.mem, DimGroup.vol_mul, ← mul_assoc, mul_left_inj' (𝔾c.vol_pos y.frame.width_pos).ne',
    ← eq_mul_inv_iff_mul_eq₀ (𝔾c.vol_pos (Scaling.scale_pos _)).ne'] at u
  simp only [value, h, sym_frame, r, u, dotProduct_smul, dotProduct_mulVec, smul_eq_mul, mul_assoc]

def Still (U : Subgroup (inert 𝔰)) : Prop := ∀ z ∈ U, ∀ σ, B.Extends (ofInert z) σ → ∀ y v, IsBundle B.base y v → coords B (y.sym (𝓜₀.sym (ofInert z)) σ) = coords B y

variable {B} in
theorem isBundle_inert (b : y.IsBundle B.base size) {z σ} (h : B.Extends (ofInert z) σ) : (y.sym (𝓜₀.sym (ofInert z)) σ).IsBundle B.base (Cyc.size 𝔾c Unit size) := by
  convert b.sym 𝓜₀.flatExt_incl (h.twists rfl) (by rw [scaling_inert, Scaling.one_app]; exact b.fits.small) using 1
  rw [scaling_inert]; simp

variable {B} in
theorem coords_sym (symm : ∀ g, e g⁻¹ = e g) {H : Type} [Group H] [TopologicalSpace H] {φ : H →* 𝔰.Sym} {ρ s σ v} (h : B.Represents φ ρ) (fst : (φ s).1.1.1 = 1)
    (b : y.IsBundle B.base size) (ext : B.Extends (φ s) σ) (c : (y.sym (𝓜₀.sym (φ s)) σ).IsBundle B.base v) (keeps : ∀ g, e ((𝔰.functions.scaling (φ s)).aut g) = e g) :
    coords B (y.sym (𝓜₀.sym (φ s)) σ) = coords B y ᵥ* ρ s := by
  have k := B.rankLe.kunneth B.bundles B.bundles B.det_ne (p := fun _ : Unit => _) (fun _ => ⟨_, c⟩) (h.isBundle · ext)
  rw [gram_comm symm (fun a => (B.y a).sym _ σ) B.y, h.gram_eq ext, transpose_mul, show B.matrixᵀ = B.matrix from (gram_comm symm ..).symm] at k
  have m := (Matrix.mul_assoc ..).symm.trans (h.multiplies s)
  have u : IsUnit (ρ s * (B.matrix * (ρ s)ᵀ)) := by
    rw [m, isUnit_iff_isUnit_det, det_smul]; exact (mul_ne_zero (by simp [DimGroup.vol]) B.det_ne).isUnit
  refine vecMul_injective_of_isUnit (isUnit_of_mul_isUnit_right u) ?_
  dsimp only
  conv_rhs => rw [vecMul_vecMul, m, coords, vecMul_vecMul, Matrix.mul_smul, nonsing_inv_mul B.matrix B.det_ne.isUnit, vecMul_smul, vecMul_one]
  ext a
  obtain ⟨_, p, q, r, t⟩ := ((Bundles.eventually fun _ : Unit => ⟨_, b⟩).and (B.bundles.eventually.and ((Bundles.eventually fun _ : Unit => ⟨_, c⟩).and
    (Bundles.eventually (h.isBundle · ext))))).exists
  exact congr($k () a).symm.trans ((ext.twists fst).pair keeps (p ()) (q a) (r ()) (t a))

theorem eventually_still (int : Integrable e) (symm : ∀ g, e g⁻¹ = e g) : ∃ V ∈ 𝓝 (1 : inert 𝔰), ∀ U : Subgroup (inert 𝔰), ↑U ⊆ V → Still B U := by
  have keeps (z : inert 𝔰) (g) : e ((𝔰.functions.scaling (ofInert z)).aut g) = e g := by rw [scaling_inert]; rfl
  obtain ⟨ρ, h⟩ := B.exists_represents int symm (φ := ofInert) (Continuous.subtype_mk (by fun_prop) _) (fun _ => rfl) keeps fun _ a => by
    rw [scaling_inert, Scaling.one_app]; exact (B.isBundle a).fits.small
  obtain ⟨V, nhd, small⟩ := exists_nhds_powers (ι := Fin B.r)
  refine ⟨_, (h.continuous.matrix_map Complex.continuous_ofReal).tendsto' 1 1 (by simp) nhd, fun U le z m σ ext y v b => ?_⟩
  have one : ρ z = 1 := map_injective Complex.ofReal_injective <| (small (Complex.ofRealHom.mapMatrix (ρ z)) fun j => by
    rw [← map_pow, ← map_pow]; exact le (pow_mem m j)).trans (by simp)
  rw [coords_sym symm h rfl b ext (isBundle_inert b ext) (keeps z), one, vecMul_one]

variable {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E' : Lin} [Tensor E'] [Complete E']
  {𝓕 : Functions 𝔾c Φ E' Fn} (𝓜 : 𝓕.Framed)

structure Spread where
  L : 𝔰.functions.Larger Φ E'
  ext : 𝓜₀.Extends 𝓜 L
  u : SitedFieldEmbedding E' B.K
  late [IsRich Fn] {y : Cyc (FieldUltrapower B.𝒰 E') 𝓜₀.v.toGround} {size} {t : ℕ → E'.Sub Unit} : y.IsBundle ((udiag B.𝒰 E').compPartialFieldEmb (Fibres.inside 𝓜₀ L.incl)) size →
    ulim B.𝒰 t = y.rel → Sections.Late 𝓜.v.toGround (Cyc.size 𝔾c Unit size) B.𝒰 (ext.frame y.frame) y.cell (𝓕.const <| t ·)

namespace Spread
variable [IsRich Fn] {B 𝓜} (W : Spread B 𝓜) {t : ℕ → E'.Sub Unit} {S : Set Site}

def Lifts (φ : Φ) (s : 𝔰.Sym) : Prop := W.L.proj φ = s ∧ ∀ X : E'.Sub Unit, W.u (𝓕.base φ X) = B.second.act s.1.1.2 (W.u X)

abbrev grown (size : ℝ) (s : 𝔰.Sym) : ℝ := Cyc.size 𝔾c Unit size * max ‖(𝔰.functions.scaling s).scale‖ ‖(𝔰.functions.scaling s).scale⁻¹‖

variable (S size y t) in
structure Bundle : Prop where
  whole : y.IsBundle B.base size
  part : IsBundle ((udiag B.𝒰 E').compPartialFieldEmb (Fibres.inside 𝓜₀ W.L.incl)) (y.at' (ulim B.𝒰 t)) size
  rel : ulim B.𝒰 (W.u <| t ·) = y.rel
  sites : y.frame.sites ⊆ S
  on (i) : On S (t i)

namespace Bundle
variable {W} (b : W.Bundle y size t S)
include b

abbrev terms : Terms 𝓜 B.𝒰 (Cyc.size 𝔾c Unit size) := ⟨W.ext.frame y.frame, y.cell, _, W.late b.part rfl⟩

theorem lies : b.terms.LiesOn S := ⟨(W.ext.sites_eq (𝓜₀.v.subset y.mem)).trans_le b.sites, fun i => SitedFieldEmbedding.on _ (b.on i)⟩

theorem sym [IsRich E'] {φ : ℕ → Φ} {x : ℕ → 𝔰.Sym} {s} (l : ∀ i, W.Lifts (φ i) (x i)) (lim : Tendsto x B.𝒰 (𝓝 s)) (fst : s.1.1.1 = 1)
    (small : ((𝔰.functions.scaling s).app y.cell).supp ⊆ 𝓜₀.S.nhd) :
    ∃ σ, B.Extends s σ ∧ W.Bundle (y.sym (𝓜₀.sym s) σ) (grown size s) (fun i => 𝓕.base (φ i) (t i)) S := by
  replace lim := (tendsto_subtype_rng.1 lim).fst_nhds
  have ext : B.Extends s (.uprod B.𝒰 fun i => B.second.act (x i).1.1.2) := SitedFieldEmbedding.ext fun _ _ X => (SitedFieldEmbedding.uprod_ultralimit ..).trans (ultralimit_act B.second.act lim.snd_nhds X)
  refine ⟨_, ext, b.whole.sym 𝓜₀.flatExt_incl (ext.twists fst) small, ?_, by simp only [(l _).2]; exact (SitedFieldEmbedding.uprod_ultralimit ..).symm.trans (congrArg _ b.rel),
    ((𝓜₀.sym s).sites_eq y.mem).trans_le b.sites, fun i => SitedFieldEmbedding.on _ (b.on i)⟩
  rw [← SitedFieldEmbedding.uprod_ultralimit]
  refine b.part.sym (f := 𝓜₀.sym s) (σ := .uprod B.𝒰 fun i => 𝓕.base (φ i)) 𝓜₀.flatExt_incl (fun _ _ A c => ?_) small
  rw [𝓜₀.sym_emb s c]
  obtain ⟨X, rfl⟩ := 𝔰.const.range_apply.1 (𝓜₀.const_eq.le c)
  have : HasLim fun i => W.L.incl (𝔰.base (x i).1.1 X) := let ⟨_, c, o⟩ := exists_on X; .of_on c fun _ => SitedFieldEmbedding.on _ (SitedFieldEmbedding.on _ o)
  rw [show 𝔰.functions.act s (𝔰.const X) = _ from 𝔰.act_const s X]
  simp only [SitedFieldEmbedding.compPartialFieldEmb_apply, Fibres.inside_const, W.ext.base_eq]
  exact (SitedFieldEmbedding.uprod_ultralimit ..).trans ((congrArg _ (funext fun i => (l i).1 ▸ W.L.base_incl (φ i) X)).trans
    ((ultralimit_eq_diagonal_iff (X := fun i => W.L.incl (𝔰.base (x i).1.1 X)) ..).2 (((W.L.incl.continuous.comp (𝔰.base.continuous X)).tendsto _).comp lim)))

end Bundle

def fn (y : Cyc (FieldUltrapower B.𝒰 B.K) 𝓜₀.v.toGround) (t : E'.Sub Unit) : Fn.Sub Unit := W.ext.emb y.frame.space ⊓ 𝓕.const t ⊔ W.ext.emb (y.frame.K 𝓜₀.v.pt y.cell)

theorem fn_terms (b : W.Bundle y size t S) (i) : b.terms.fn i = W.fn y (t i) := by
  rw [fn, ← W.ext.space_eq (𝓜₀.v.subset y.mem), ← W.ext.K_eq (𝓜₀.v.subset y.mem), W.ext.pt_generic]; rfl

omit [IsRich Fn] in
variable {W} in
theorem Lifts.fn {φ s} (h : W.Lifts φ s) (y σ t) : 𝓕.act φ (W.fn y t) = W.fn (y.sym (𝓜₀.sym s) σ) (𝓕.base φ t) := by
  obtain ⟨rfl, e⟩ := h
  simp only [Spread.fn, Hom.map_sup, Hom.map_inf, sym_frame, sym_cell, ← W.ext.emb_act, 𝓕.act_const, 𝓜₀.act_K _ (𝓜₀.v.subset y.mem),
    ← (𝓜₀.sym _).map_space y.mem, 𝓜₀.sym_emb _ (𝓜₀.v.const_space y.mem)]

def Linear (T : Track 𝓜 n S) (size : ℝ) (d : Width) (ξ : (Fin B.r → ℝ) × ℝ) : Prop := ∀ (y t) (b : W.Bundle y size t S),
  ∫ g, e g * T.number d b.terms g = value B y ξ

end Spread
end SteinbergForms.Crossing

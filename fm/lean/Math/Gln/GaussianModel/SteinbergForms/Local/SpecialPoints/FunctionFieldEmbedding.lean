import Gln.GaussianModel.SteinbergForms.Local.SpecialPoints.LimitTypes
import Gln.GaussianModel.SteinbergForms.Local.SpecialPoints.LeafCoordinates
import Gln.GaussianModel.SteinbergForms.Local.SpecialPoints.CMTranslates
import Gln.GaussianModel.SteinbergForms.Sheets.GaloisClosure.SpecialBranches

noncomputable section

namespace SteinbergForms.Scope
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter Set MeasureTheory Sheets
open SteinbergForms.Theta (Pattern)
open SteinbergForms.Local (Address Choice)
open RankTwoForms (IsPart ValuedField)
open RankTwoForms.ValuedField (distMod)
open SteinbergRankThree.Constants (Enlargement)
open scoped Topology MatrixGroups

variable [Datum] [SteinbergRankThree.Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [SteinbergForms.Legs.Claims O.W] {C : TrueCover O} [C.Large]

variable (C) in
theorem exists_towards (c : Choice) (sp s z) : ∃ 𝒰 : Ultrafilter ((Gamma D × c.𝔭.G) × ℕ), Unbounded 𝒰.1 ∧ Tendsto Prod.fst 𝒰.1 (c.towards s z) ∧
    Tendsto (fun w => (c.lift (w.1.2, s)).1) 𝒰.1 (C.genericAt sp) := by
  have inv (g : NormOneGroup D FullAdeleRing) := C.tendsto_genericAt sp (h := g.1) (by simp [CM.det])
  let l := comap (fun g => (c.lift (g, s)).1) (C.genericAt sp)
  have : l.NeBot := comap_neBot_iff_frequently.2 <| (inv (c.lift (1, s))).frequently <| (C.frequently_genericAt sp (realSplit D ∅ CM.place)).mono <| by
    rintro _ ⟨a, rfl⟩
    have e : c.lift ((c.𝔭.removed.sl ((realSplit D ∅ CM.place).sl a)).1, 1) = (realSplit D ∅ CM.place).sl a := c.𝔭.removed.sl.injective ((c.sl_lift _).trans
      (Prod.ext rfl (funext fun _ => by rw [Cover.Points.flip_inl]; exact (((c.𝔭.isAt_split _).apart_real CM.place).slAt_sl a).symm)))
    exact ⟨_, by rw [← e, ← Subgroup.coe_mul, ← map_mul, Prod.mk_mul_mk, one_mul]⟩
  have t (h) : Tendsto (· * h) l l := tendsto_comap_iff.2 (((inv (c.lift (h, 1))).comp tendsto_comap).congr fun g => by
    simp only [Function.comp, ← Subgroup.coe_mul, ← map_mul, Prod.mk_mul_mk, mul_one])
  have : (c.towards s z ⊓ comap Prod.snd l).NeBot := (((𝓝 z).basis_sets.comap _).inf (l.basis_sets.comap _)).neBot_iff.2 fun m =>
    let ⟨g, ⟨γ, a⟩, b⟩ := ((c.frequently_near t s m.1).and_eventually m.2).exists; ⟨(γ, g), a, b⟩
  obtain ⟨𝒰, le⟩ := exists_ultrafilter_le ((c.towards s z ⊓ comap Prod.snd l) ×ˢ (atTop : Filter ℕ))
  obtain ⟨a, b⟩ := tendsto_inf.1 (tendsto_fst.mono_left le)
  exact ⟨𝒰, ⟨_, tendsto_snd.mono_left le⟩, a, ((tendsto_comap (x := C.genericAt sp)).comp (tendsto_comap_iff.1 b) :)⟩

variable {S : O.Stretch} {𝒱 𝒦 : Ultrafilter ℕ} {𝔊 : GroundField S 𝒱} {k Ek E E' Fn : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor Ek] [Complete Ek] [Tensor E] [Complete E] [IsRich E]
  [Tensor E'] [Complete E'] [Tensor Fn] [Complete Fn] {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover O.codes.Θ Z} {φ δ : Z} {y : Sheet N (𝔊.leg N) φ 𝒦} {𝓔 : Enlargement C.N k Ek}
  {B : (y.twist δ).Below 𝓔} {P : Power 𝔊.K 𝒦} {F : Fibre P} (𝔰 : Scope C E) (c : Choice) (o : Fin n) (b : B.Branch F) (γ : C.Z)

structure Anchored : Prop where
  small : 𝔰.Small
  keeps : ∀ p ∈ 𝔰.patterns, C.Keeps 𝔊 p
  off : Local.Off (range F.pt) Leaf.Roots.up
  lines : y.FromLines
  fine : ∃ d κ, ∀ᵐ z, 𝔰.Fine (P.diag.comp 𝔊.const.toSitedFieldEmbedding) (c.fixed P.V o F.pt z) d κ
  special : ∃ (x : CM.Special) (s : SL(n, ℚ_[SteinbergRankThree.Datum.ℓ])), c.Fixes x o s.toGL ∧ b.IsSpecial γ x Subtype.val (fixedFamily c o s.toGL)

variable (B) in
structure Over (a : SitedFieldEmbedding E' Fn) (β : SitedFieldEmbedding 𝔰.Far Fn) (u : SitedFieldEmbedding E' Ek) : Prop where
  model : Nonempty (Model 𝔰)
  generates : a.range ⊔ β.range = ⊤
  free : ∃ i, IsFree i 𝔰.const a β ∧ u.comp i = (B.legs.emb.comp (SteinbergForms.Legs.actEmb C.N (γ, γ))).comp 𝔰.incl

variable {𝔰 c o b γ} {a : SitedFieldEmbedding E' Fn} {β : SitedFieldEmbedding 𝔰.Far Fn} {u : SitedFieldEmbedding E' Ek}

theorem Over.adjoin_eq (h : 𝔰.Over B γ a β u) : a.range.adjoin (fun q => β (𝔰.coord q)) = ⊤ := by
  obtain ⟨i, free, -⟩ := h.free
  have : ⊤ ≤ (a.range.adjoin fun q => β (𝔰.coord q)).preimage β := 𝔰.generates.ge.trans <| SubField.adjoin_le.2
    ⟨𝔰.const.range_le.2 fun _ _ X => a.range.le_adjoin _ (a.range_apply.2 ⟨_, (free.agree X).symm⟩), a.range.adjoin_self _⟩
  exact top_unique (h.generates.ge.trans (sup_le (a.range.le_adjoin _) (β.range_le.2 fun _ _ X => this (X := X) trivial)))

namespace Anchored
variable (h : 𝔰.Anchored c o b γ) (base : 𝔰.Over B γ a β u)
include h base

theorem exists_limit : ∃ (V : GL (Fin n) Motives.Qbar) (s : SL(n, ℚ_[SteinbergRankThree.Datum.ℓ])), c.IsAlgebraicDirection (V.1 0) (s.toGL.1 · o) ∧ ∀ z, ∃ (𝒰 : Ultrafilter (_ × ℕ)) (x : SitedFieldEmbedding Fn (FieldUltrapower 𝒰 Ek)),
    Unbounded 𝒰.1 ∧ Tendsto Prod.fst 𝒰.1 (c.towards s z) ∧ (∀ {ι : Type} [Finite ι] (X : E'.Sub ι), b.emb.upow 𝒰 (x (a X)) = ulim 𝒰 fun _ => b.emb (u X)) ∧
      ∀ q, b.emb.upow 𝒰 (x (β (𝔰.coord q))) = ulim 𝒰 fun w => b.V.emb (𝔰.values (P.diag.comp 𝔊.const.toSitedFieldEmbedding) (c.fixed P.V o F.pt (w.1.2, s)) q) := by
  obtain ⟨⟨sp, s, fix, special⟩, i, free, e⟩ := And.intro h.special base.free
  have val (q : 𝔰.Coord) (g) : b.V.emb (𝔰.values (P.diag.comp 𝔊.const.toSitedFieldEmbedding) (c.fixed P.V o F.pt (g, s)) q) =
      b.emb (B.legs.emb (SteinbergForms.Legs.actEmb C.N (γ, γ) (C.cmValue sp q.1 ((c.lift (g, s)).1 * q.2.1, q.2.2)))) := by
    have := special (q.1.1.push toAddress)
    rw [push_toAddress (𝔰.level q.1.2) h.small.coprime] at this
    rw [Choice.fixed_eq_conj, values, Function.comp_apply]; exact this (h.keeps _ q.1.2) _
  refine ⟨_, s, fix.directs, fun z => (exists_towards C c sp s z).imp fun 𝒰 ⟨big, t, gen⟩ =>
    (Scope.exists_limit gen base.model.some free base.generates e).imp fun x k => ⟨big, t, by simp [k.1], fun q => ?_⟩⟩
  simp [k.2, val]

theorem ae_rk (m : ℕ) (p : Fin m → Equiv.Perm Site) (q : Fin m → 𝔰.Coord) (Y) : ∀ᵐ z,
    rk (.pi (fun i => perm (p i) (b.V.emb (𝔰.values (P.diag.comp 𝔊.const.toSitedFieldEmbedding) (c.fixed P.V o F.pt z) (q i)))) ⊓ b.emb (u Y)) =
      rk (.pi (fun i => perm (p i) (β (𝔰.coord (q i)))) ⊓ a Y) := by
  obtain ⟨⟨V, s, d, lim⟩, _, _, fine⟩ := And.intro (h.exists_limit base) h.fine
  have e (p : Pattern 𝔊.K Address) (g) : (p.move g).map P.diag = (p.map P.diag).move g := by simp [Pattern.map, Pattern.move, Label.image, SitedFieldEmbedding.map_perm]
  have mem : ⊤ ≤ ((b.V.emb.comp P.diag).range ⊔ (b.emb.compPartialFieldEmb 𝓔.old).range).preimage b.emb := 𝓔.generate.ge.trans <|
    sup_le (𝓔.const.range_le.2 fun _ _ X => SubField.sup_left ((SitedFieldEmbedding.range_apply _).2 ⟨_, (b.const X).symm⟩)) (by rintro _ _ _ ⟨X, m, rfl⟩; exact SubField.sup_right ⟨X, m, rfl⟩)
  filter_upwards [Choice.ae_tendsto_type h.off h.lines d (fine.mono fun _ => Fine.steady) (p := fun i => (((q i).1.1.push toAddress).map 𝔊.const.toSitedFieldEmbedding).move (p i))
    (l := fun i => ((q i).2.1, (q i).2.2)) (fine.mono fun _ f i => by rw [e]; exact (f.regular (q i).1 _).move _) b.V (x := b.emb.compPartialFieldEmb 𝓔.old)
    (fun m => ⟨_, N.act.mem δ (N.le m), b.old (N.le m)⟩) (mem (X := u Y) trivial)] with z type
  obtain ⟨𝒰, x, _, t, const, coord⟩ := lim z
  rw [← x.rk_eq, ← (b.emb.upow 𝒰).rk_eq]
  refine tendsto_nhds_unique ?_ (tendsto_rk_ultralimit 𝒰 fun w =>
    .pi (fun i => perm (p i) (b.V.emb (𝔰.values (P.diag.comp 𝔊.const.toSitedFieldEmbedding) (c.fixed P.V o F.pt (w.1.2, s)) (q i)))) ⊓ b.emb (u Y)) |>.trans ?_
  · simpa only [e, ← Pattern.perm_value, Lax.map_pi, SitedFieldEmbedding.map_perm, values, Pattern.map_map, Function.comp_def] using type.comp t
  simp only [Hom.map_inf, Lax.map_pi, SitedFieldEmbedding.map_perm, const, coord, ultralimit_inf, ultralimit_pi, ultralimit_perm]

theorem ae_takes (small : IsPart (⊤ : SubField E')) :
    ∀ᵐ z, ∃ ψ : SitedFieldEmbedding Fn b.V.Ω, ψ.comp a = b.emb.comp u ∧ 𝔰.Takes (P.diag.comp 𝔊.const.toSitedFieldEmbedding) (c.fixed P.V o F.pt z) b.V.emb (ψ.comp β) :=
  let ⟨_, _, fine⟩ := h.fine; h.small.eventually_takes small base.adjoin_eq fine (h.ae_rk base)

theorem ae_rational : ∀ᵐ z, ∀ ψ : SitedFieldEmbedding Fn b.V.Ω, ψ.comp a = b.emb.comp u → 𝔰.Takes (P.diag.comp 𝔊.const.toSitedFieldEmbedding) (c.fixed P.V o F.pt z) b.V.emb (ψ.comp β) →
    ∃ (I : Type) (𝒰 : Ultrafilter I) (x : SitedFieldEmbedding Fn (FieldUltrapower 𝒰 Ek)), Unbounded 𝒰.1 ∧ x.comp a = (udiag 𝒰 Ek).comp u ∧
      ∀ {ι : Type} [Finite ι] (A : Fn.Sub ι) (X : I → Ek.Sub ι) [HasLim X], x A = ulim 𝒰 X → ∀ θ > 0, Tendsto (fun i => distMod θ (b.emb (X i)) (ψ A)) 𝒰 (𝓝 0) := by
  obtain ⟨⟨V, s, d, lim⟩, _, _, fine⟩ := And.intro (h.exists_limit base) h.fine
  obtain ⟨l, dense⟩ := TopologicalSpace.exists_dense_seq (CM.units × ℝ)
  have := h.small.countable.to_subtype
  filter_upwards [ae_all_iff.2 fun q : 𝔰.patterns × ℕ => Choice.ae_under h.off h.lines d (fine.mono fun _ => Fine.steady) (p := (q.1.1.push toAddress).map 𝔊.const.toSitedFieldEmbedding)
    (fine.mono fun _ f => f.regular q.1 ((l q.2).1, (l q.2).2))] with z under ψ same takes
  obtain ⟨𝒰, x, big, t, const, coord⟩ := lim z
  obtain ⟨W, -⟩ := RankTwoForms.exists_valuedPow (𝒰 := 𝒰) (K := b.V.Ω) one_pos
  let G := Closure.agreement (W.point.comp ((b.emb.upow 𝒰).comp x).toPoint) ((W.diag one_pos).comp ψ)
  have mem {ι : Type} [Finite ι] (A : Fn.Sub ι) : G A ↔ W.point (b.emb.upow 𝒰 (x A)) = W.lim fun _ => ψ A := by rw [← W.diag_apply one_pos]; rfl
  have top : ⊤ ≤ G := base.adjoin_eq.ge.trans <| SubField.adjoin_le.2 ⟨a.range_le.2 fun _ _ X => (mem _).2 (by rw [const, W.point_ultralimit₂, show ψ (a X) = _ from congr($same X)]; rfl),
    fun ⟨p, r⟩ => dense.induction_on r ((G.closed _).preimage (β.continuous.comp (𝔰.continuous_coord p))) fun i => (mem _).2 <| by
      refine (eq_of_le_of_rk_le ?_ (by rw [← W.diag_apply one_pos, W.point.rk_eq]; simp only [Emb.rk_eq, le_rfl])).symm
      rw [coord, W.point_ultralimit₂, show ψ _ = _ from takes (p, l i), ← excess_eq_zero₂]
      refine tendsto_nhds_unique (ValuedField.tendsto_excMod_atTop ..) (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun θ q =>
        tendsto_nhds_unique ((under (p, i) θ q).comp t) ((W.tendsto_excMod_lim (.of_forall fun _ => one_pos) _ _ q).congr fun w => ?_)))
      rw [mul_one, (Closure.isScalingEmbedding₂ b.V).excMod_eq _ _ q, mul_one]; rfl⟩
  refine ⟨_, 𝒰, x, big, SitedFieldEmbedding.ext fun _ _ X => (b.emb.upow 𝒰).eq_iff.1 ((const X).trans (by simp)), fun A X _ e θ q => ?_⟩
  have := (mem A).1 (top trivial)
  rw [e, show b.emb.upow 𝒰 (ulim 𝒰 X) = ulim 𝒰 (b.emb <| X ·) by simp, W.point_ultralimit₂] at this
  simpa [this] using W.tendsto_distMod_lim (.of_forall fun _ => one_pos) (b.emb <| X ·) (fun _ => ψ A) q

end Anchored
end SteinbergForms.Scope

import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.SecondLegContainment
import Gln.GaussianModel.SteinbergForms.Sheets.GaloisClosure.SpecialBranches

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField Filter Topology Sheets Sheets.Inside
open SteinbergRankThree.Constants (Enlargement)
open SteinbergRankThree (AdicField)
open SteinbergForms.Leaf (Roots)

namespace GroundField
open SteinbergRankThree.Datum (ℓ)
variable [SteinbergRankThree.Datum] {O : SteinbergRankThree.Origin} {S : O.Stretch} {𝒱 : Ultrafilter ℕ} {𝔊 𝔊' 𝔊'' : GroundField S 𝒱} {Z Z' : GaussianFoundations.Flow}
  {N : GaussianFoundations.Integers.Cover O.codes.Θ Z} {M : GaussianFoundations.Integers.Cover O.codes.Θ Z'} {φ : Z}

def Hom.trans (f : 𝔊.Hom 𝔊') (g : 𝔊'.Hom 𝔊'') : 𝔊.Hom 𝔊'' :=
  ⟨g.emb.comp f.emb, by simpa using f.isScalingEmbedding₂.comp g.isScalingEmbedding₂, by simp [f.map_hat, g.map_hat], g.num_eq.trans f.num_eq, fun R a => by
    rw [← g.map_ordMap, ← f.map_ordMap]; exact Lin.Map.graph_injective (by simp [← Hom.map_graph])⟩

def Contains.along {k : Lin} [Tensor k] {e : PartialFieldEmb _ k} (c : 𝔊.Contains e) (f : 𝔊.Hom 𝔊') : 𝔊'.Contains e :=
  ⟨f.emb.comp c.emb, fun θ p _ _ _ _ m X => (f.isScalingEmbedding₂.test_eq m _ p).trans (c.trivialValuation (by simpa) m X), fun n => by
    rw [SitedFieldEmbedding.comp_apply, c.emb_base n]; exact f.map_hat _⟩

theorem Splits.along (h : 𝔊.Splits N φ) (f : 𝔊.Hom 𝔊') : 𝔊'.Splits N φ :=
  ⟨h.toTypical.map f, h.larger f, fun g => h.larger (f.trans g), h.tight.imp fun _ t => ⟨t.1, t.2.2 f, fun g => t.2.2 (f.trans g)⟩⟩

variable (𝔊 N M φ) in
def Closed : Prop := ∀ ⦃𝒦⦄ ⦃s : Sheet N (𝔊.leg N) φ 𝒦⦄, s.FromLines → ∀ ⦃P : Power 𝔊.K 𝒦⦄ (F : Fibre P),
  ∃ y : PartialFieldEmb M.field P.V.K, ∀ {ι : Type} [Finite ι] {X : O.L.Sub ι}, N.field X → y X = s.leg F X

theorem closed_of_branches {f} (r : Maass.Legs.Restricts M N f) {𝒦} {s : Sheet N (𝔊.leg N) φ 𝒦} (h : s.FromLines) {free} (j : 𝔊.Hom 𝔊')
    {τ : SitedFieldEmbedding (Power.plain 𝔊.K free).V.K 𝔊'.K} (sc : IsScalingEmbedding τ 1) (e : τ.comp (Power.plain _ free).diag = j.emb)
    (all : ∀ G, ∃ y : PartialFieldEmb M.field 𝔊'.K, ∀ {ι : Type} [Finite ι] {X : O.L.Sub ι}, N.field X → y X = τ (s.leg G X)) : 𝔊'.Closed N M φ := fun _ s' h' P F => by
  obtain ⟨ρ, pos, spread⟩ := F.spread
  have (k : ℕ) : ∃ x : Roots SteinbergRankThree.Half.Cl, x ≠ 0 ∧ ∀ y, ‖y‖ ≤ ‖x‖ → y ∈ tiny k ∧ ‖y‖ < ρ := by
    obtain ⟨δ, p, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem (tiny_mem k) (Metric.ball_mem_nhds 0 pos))
    obtain ⟨n, l⟩ := (eventually_graph_le p).exists
    have : 0 < ‖(Roots.unity : Roots SteinbergRankThree.Half.Cl)‖ := (Real.rpow_pos_of_pos Leaf.ell_gt_zero _).trans_le le_norm_unity
    refine ⟨(ℓ : ℚ_[ℓ]) ^ n • Roots.unity, ne_zero_of_norm_ne_zero (by rw [norm_graph_le (j := n) (by simp)]; positivity),
      fun y k => by simpa using h (mem_closedBall_zero_iff.2 (k.trans (l _ (by simp))))⟩
  choose x ne small using this
  choose G near circle using fun i => exists_fibre (K := 𝔊.K) free (ne (Prod.fst i)) (F.small i) (small i.1 _ le_rfl).1.1
  choose y ext using fun i => all (G i)
  have first {ι : Type} [Finite ι] (X : O.L.Sub ι) : 𝔊'.leg N X = τ ((Power.plain _ free).diag (𝔊.leg N X)) := (j.map_hat _).symm.trans congr($e.symm _)
  let z : Maass.PPoint M.field P.V.K := (P.V.point.toPPoint ⊤).comp (PartialFieldEmb.ulim _ y).toPPoint fun _ _ _ _ => trivial
  have lim {ι : Type} [Finite ι] {X : O.L.Sub ι} (m : N.field X) : z X = P.V.lim fun i => τ (s.leg (G i) X) := congrArg P.V.lim (funext fun i => ext i m)
  have const {ι : Type} [Finite ι] {X : O.L.Sub ι} (n : Neutral X) : z X = s'.leg F X := by
    simp only [lim (N.act.constants_le n), Zeros.leg_neutral _ _ n, first]; rfl
  have le := O.codes.Θ.constants_le
  have base {ι : Type} [Finite ι] {X : O.L.Sub ι} (m : O.codes.Θ.field X) : z X = s'.leg F X := Split.point_ext (N := O.codes.Θ.cover)
    (x := ⟨fun X => z X, le, fun m => z.rk_eq (M.le m), fun a b => z.le_comap (M.le a) (M.le b), fun g _ m => z.map_perm g (M.le m), fun f _ n => by
      rw [const n, const ((constants O.L).map n), (s'.leg F).map_map _ (N.le (le n))]⟩)
    (y := ⟨fun X => s'.leg F X, le, fun m => (s'.leg F).rk_eq (N.le m), fun a b => (s'.leg F).toPPoint.le_comap (N.le a) (N.le b),
      fun g _ m => (s'.leg F).map_perm g (N.le m), fun f _ n => (s'.leg F).map_map _ (N.le (le n))⟩) Set.countable_empty const
    (fun X m _ => (lim (N.le m)).trans (lim_leg h h' sc (e ▸ j.map_ordMap) first F G pos spread (fun i _ => small _ _ (near ..))
      (fun k => ⟨_, norm_pos_iff.2 (ne k), fun _ => circle (k, _)⟩) m)) m
  let w : PartialFieldEmb M.field P.V.K := z.toPartialFieldEmb fun ι _ X Y p q => by
    rw [Lin.Sub.sup_eq_map, Lin.Sub.sup_eq_map, ← z.map_prod p q]
    refine (Eigen.point_map M.galExt.isGaloisExt (GaussianFoundations.Integers.rich le) z (fun _ _ _ _ f X m => ?_) _ (M.field.toClass.prod p q)).ge
    rw [base m, ← (s'.leg F).map_map _ (N.le m), (s'.leg F).rk_eq (N.field.map (N.le m))]
  obtain ⟨g, -, conj⟩ := Split.exists_conj (w.restrict r.le).toPPoint (s'.leg F).toPPoint fun m => (base m).symm
  obtain ⟨g, rfl⟩ := r.surjective g
  exact ⟨w.comp (M.act g) fun _ _ _ => M.act.mem g, fun m => ((conj m).trans (congrArg (w ·) (r.act_eq g m))).symm⟩

theorem Splits.exists_closed (h : 𝔊.Splits N φ) {f} (r : Maass.Legs.Restricts M N f) : ∃ 𝔊' : GroundField S 𝒱, Nonempty (𝔊.Hom 𝔊') ∧ 𝔊'.Closed N M φ := by
  obtain ⟨s, lines⟩ := h.sheet (hyperfilter ℕ)
  let P := Power.plain 𝔊.K Nat.hyperfilter_le_atTop
  have : Unbounded (hyperfilter ℕ : Filter ℕ) := .of_le_atTop Nat.hyperfilter_le_atTop
  obtain ⟨V, ext⟩ := Closure.exists_closure P.V.K r.le
  obtain ⟨W, -⟩ := exists_valuedPow (hyperfilter ℕ) V.Ω one_pos
  have a : IsScalingEmbedding ((W.diag one_pos).comp V.emb) 1 := by simpa using (Closure.isScalingEmbedding₂ ⟨V.Ω, V.emb, V.test_eq⟩).comp (W.isScalingEmbedding₂ one_pos)
  have b : IsScalingEmbedding (((W.diag one_pos).comp V.emb).comp P.diag) 1 := by simpa using (P.V.isScalingEmbedding₂ one_pos).comp a
  exact ⟨_, ⟨𝔊.toExtend b⟩, closed_of_branches r lines (𝔊.toExtend b) a rfl fun G =>
    let ⟨y, e⟩ := ext (s.leg G); ⟨(W.diag one_pos).compPartialFieldEmb y, fun m => congrArg (W.diag one_pos ·) (e m)⟩⟩

end GroundField

namespace Sheets.Sheet.Below
open Closure

section
variable [SteinbergRankThree.Datum] {L k E K : Lin} [World L] [Tensor k] [Complete k] [Tensor E] {Θ : GaussianFoundations.Integers.Theta L} {Z Z' : GaussianFoundations.Flow}
  {N : GaussianFoundations.Integers.Cover Θ Z} {M : GaussianFoundations.Integers.Cover Θ Z'} {σ : Scale} [Tensor K] [ValuedField K] [AdicField σ K] {𝒦 𝒥 : Ultrafilter ℕ} {P : Power K 𝒦}
  {e : Maass.PPoint N.field K} {φ : Z} {s : Sheet N e φ 𝒦} {𝓔 : Enlargement M k E} {B : s.Below 𝓔} {F F' : Fibre P} {Λ A I : Type}

variable (B F) in
structure Inner where
  emb : SitedFieldEmbedding E P.V.K
  const {ι : Type} [Finite ι] (Y : k.Sub ι) : emb (𝓔.const Y) = P.diag (B.j Y)
  old {ι : Type} [Finite ι] {X : L.Sub ι} : N.field X → emb (𝓔.old X) = s.leg F X

namespace Inner
variable (b : B.Inner F)

abbrev branch : B.Branch F := ⟨⟨P.V.K, .id _, fun _ _ _ => rfl⟩, b.emb, b.const, b.old⟩

@[simps] def twist {g} (one : B.f g = 1) : B.Inner F := ⟨b.emb.comp (𝓔.act g), (b.branch.twist one).const, (b.branch.twist one).old⟩

@[simps] def shift {c : ℚ_[SteinbergRankThree.Datum.ℓ]} (h : F'.pt = c • F.pt) {z} (lift : B.f z = φ ^ c.valuation) : B.Inner F' :=
  ⟨b.emb.comp (𝓔.act z), (b.branch.shift h lift).const, (b.branch.shift h lift).old⟩

variable [GaussianFoundations.Integers.Large L] [IsRich k] [Complete E]

theorem exists_grid : ∃ (c : B.Branch F) (G : c.Grid), ∀ r, G.emb r = (G.fibre r).comp b.emb := by
  have : Unbounded (uiter 𝒦 P.inner : Filter (ℕ × P.J)) := ⟨_, tendsto_fst_uiter.mono_right P.free⟩
  obtain ⟨Ω, _, _, j, row⟩ := exists_row P.V
  have const (r) {ι : Type} [Finite ι] (Y : k.Sub ι) : (j r).comp b.emb (𝓔.const Y) = _ := congrArg (j r ·) (b.const Y)
  have old (r) {ι : Type} [Finite ι] {X : L.Sub ι} (m) : (j r).comp b.emb (𝓔.old X) = _ := congrArg (j r ·) (b.old m)
  exact ⟨⟨{ Ω, emb := j 0, test_eq f X p := by rw [(row.scales 0).test_eq f X p, mul_one] }, _, const 0, old 0⟩, ⟨j, fun r => (j r).comp b.emb, rfl, rfl, row.const,
    fun r _ _ Y => (const r Y).trans (row.const ..), old, row.scales, fun r _ _ _ _ _ _ f Y X θ p => by
      simp only [SitedFieldEmbedding.comp_apply, ← Lax.map_prod, (row.scales _).test_eq _ _ p], B.isGeneric F row const old⟩, fun _ => rfl⟩

theorem exists_approach {ρ : Λ → Λ} {c : Λ → SteinbergForms.Theta.Family K A} {x v} (h : s.Follows ρ c x) (far : IsFarLeg 𝓔 B.j B.ξ 𝒥 (Real.log SteinbergRankThree.Datum.ℓ) v)
    {𝒰 : Ultrafilter I} {Q : I → Power K 𝒦} {F : ∀ i, Fibre (Q i)} {R : I → ℝ} (big : Tendsto R 𝒰 atTop) (circle : ∀ᶠ i in 𝒰, (F i).OnCircle (R i))
    (b : ∀ i, B.Inner (F i)) : ∃ b : ∀ i, B.Inner (F i), (∀ i, (b i).branch.Agrees ρ c x v) ∧ ∀ W : ValuedProd 𝒰 (fun i => (Q i).V.K) R,
      ∃ y : SitedFieldEmbedding E W.K, IsDiagonal 𝓔 B.ξ y ∧ ∀ {ι : Type} [Finite ι] (X : E.Sub ι), y X = W.lim fun i => (b i).emb X := by
  have : Unbounded (𝒰 : Filter I) := .of_tendsto big
  have (i : I) : ∃ b : B.Inner (F i), b.branch.Agrees ρ c x v := let ⟨_, one, k⟩ := (b i).branch.exists_agrees h far; ⟨(b i).twist one, k⟩
  choose b same using this
  obtain ⟨W, -⟩ := exists_valuedProd 𝒰 (fun i => (Q i).V.K) (big.eventually_gt_atTop 0)
  obtain ⟨g, y, one, diag, eq⟩ := s.exists_diagonal_larger big circle B.restricts 𝓔 B.first (fun i => .id) (x := fun i => (b i).emb)
    (fun i => SitedFieldEmbedding.ext fun _ _ => (b i).const) (fun i _ _ _ => (b i).old) W
  refine ⟨fun i => (b i).twist one, agrees_twist h far big circle same one fun m θ p => ?_, fun W' => ?_⟩
  · have := diag.red_eq_red_const m
    rw [eq, eq] at this
    exact tendsto_of_red W big p this
  obtain ⟨τ, sc, lim⟩ := W.exists_emb_of_points W' (fun _ => (SitedFieldEmbedding.id _).toPoint) fun _ _ _ _ _ _ _ _ _ => rfl
  refine ⟨τ.comp y, ⟨fun θ p _ _ _ _ m X => (sc.test_eq m _ p).trans (diag.trivialValuation (by simpa) m X), fun m => ?_⟩, fun X => ?_⟩
  · simp only [SitedFieldEmbedding.comp_apply, ← sc.res_red]; exact congrArg (sc.res ·) (diag.red_eq_red_const m)
  rw [SitedFieldEmbedding.comp_apply, eq, lim]; rfl

end Inner
end

open SteinbergForms.Local
variable [SteinbergRankThree.Datum] {O : SteinbergRankThree.Origin} {S : O.Stretch} {𝒱 𝒦 : Ultrafilter ℕ} {𝔊 : GroundField S 𝒱} {k E : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor E]
  [Complete E] {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover O.codes.Θ Z} {φ δ : Z} {s : Sheet N (𝔊.leg N) φ 𝒦} {I : Type} (lines : s.FromLines)
include lines

theorem nonempty_inner {Z'} {M : GaussianFoundations.Integers.Cover O.codes.Θ Z'} (closed : 𝔊.Closed N M φ) {𝓔 : Enlargement M k E} (B : (s.twist δ).Below 𝓔) {P : Power 𝔊.K 𝒦}
    (F : Fibre P) : Nonempty (B.Inner F) := by
  obtain ⟨y, h⟩ := closed lines F
  obtain ⟨g, e⟩ := B.restricts.surjective δ
  have old ⦃ι : Type⦄ [Finite ι] ⦃X : O.L.Sub ι⦄ (m : N.field X) : y (M.act g X) = s.leg F (N.act δ X) := by rw [← B.restricts.act_eq _ m, e, h (N.act.mem _ m)]
  obtain ⟨x, c, o⟩ := (s.twist δ).exists_emb_larger (B.pos ▸ Real.log_pos SteinbergRankThree.Bop.one_lt) B.restricts B.point B.first F (τ := .id _)
    (y := y.comp (M.act g) fun _ _ _ => M.act.mem g) old
  exact ⟨x, fun Y => congr($c Y), fun m => (o _ _ (B.restricts.le m)).trans (old m)⟩

variable [Datum] [Sheaves O.L] [Places O.L] [SteinbergForms.Legs.Claims O.W] {C : TrueCover O} [C.Large] {𝓔 : Enlargement C.N k E} {B : (s.twist δ).Below 𝓔} {γ : C.Z}
  {c : Choice} {x : CM.Special} {o : Fin n} {V : GL (Fin n) ℚ_[SteinbergRankThree.Datum.ℓ]} (closed : 𝔊.Closed N C.N φ) (fix : c.Fixes x o V) (num : c.num = 𝔊.deep.num)
  (first : ∀ {ι : Type} [Finite ι] {X : O.L.Sub ι}, C.N.field X → B.j (B.ξ (C.N.act γ X)) = 𝔊.leg C.N X)
include closed fix num first

theorem exists_inner_fixed {P : Power 𝔊.K 𝒦} {F : Fibre P} (off : Off (.range F.pt) Roots.up) :
    ∃ b : B.Inner F, b.branch.IsSpecial γ x Subtype.val (fixedFamily c o V) :=
  let ⟨_, _, pos, follows, h⟩ := exists_section B γ lines fix num
  let ⟨_, i⟩ := Closure.exists_idempotent
  let ⟨_, far⟩ := i.exists_farLeg 𝓔 B.j (Real.log_pos SteinbergRankThree.Bop.one_lt) B.point
  let ⟨b⟩ := nonempty_inner lines closed B F
  let ⟨_, one, same⟩ := b.branch.exists_agrees follows far
  ⟨b.twist one, h off (same.isSpecial first pos far)⟩

theorem exists_inner_approach {𝒰 : Ultrafilter I} {Q : I → Power 𝔊.K 𝒦} {F : ∀ i, Fibre (Q i)} {R : I → ℝ} (big : Tendsto R 𝒰 atTop)
    (circle : ∀ᶠ i in 𝒰, (F i).OnCircle (R i)) (off : ∀ i, Off (.range (F i).pt) Roots.up) :
    ∃ b : ∀ i, B.Inner (F i), (∀ i, (b i).branch.IsSpecial γ x Subtype.val (fixedFamily c o V)) ∧ ∀ W : ValuedProd 𝒰 (fun i => (Q i).V.K) R,
      ∃ y : SitedFieldEmbedding E W.K, IsDiagonal 𝓔 B.ξ y ∧ ∀ {ι : Type} [Finite ι] (X : E.Sub ι), y X = W.lim fun i => (b i).emb X :=
  let ⟨_, _, pos, follows, h⟩ := exists_section B γ lines fix num
  let ⟨_, i⟩ := Closure.exists_idempotent
  let ⟨_, far⟩ := i.exists_farLeg 𝓔 B.j (Real.log_pos SteinbergRankThree.Bop.one_lt) B.point
  (Inner.exists_approach follows far big circle fun i => (nonempty_inner lines closed B (F i)).some).imp fun _ =>
    .imp_left fun k i => h (off i) ((k i).isSpecial first pos far)

end Sheets.Sheet.Below
end SteinbergForms

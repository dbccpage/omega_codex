import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.DegreeOnePrimes
import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.WeilGroupAction
import Gln.GaussianModel.SteinbergForms.Local.SpecialPoints.FunctionFieldEmbedding

noncomputable section
namespace SteinbergForms.Crossing.Fibres
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Sheets SteinbergForms.Local SteinbergForms.Legs
open SteinbergForms.Leaf (Roots Shtuka)
open scoped MatrixGroups
variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {T : Legs.Tower C.N} {q : Quot C}
  {E E' Fn : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor E'] [Complete E'] [Tensor Fn] [Complete Fn] {𝔰 : Scope C E} {γ : C.Z} {ι : Type} [Finite ι]

theorem act_legs (g) (X : (LegField C.N).Sub ι) : T.second.act g (T.legs.emb X) = T.legs.emb ((legs C.N).act (1, g) X) :=
  (legs C.N).ext (((T.second.act g : SitedFieldEmbedding _ _).comp T.legs.emb).toPartialFieldEmb ⊤) (T.legs.emb.compPartialFieldEmb ((legs C.N).act (1, g))) le_top le_rfl (fun _ _ X m => by
    simp [m, C.N.act.mem g m, C.N.act.one_apply m]
    exact ⟨T.second.act_const .., T.second.act_original g m⟩) (by simp)

theorem isFree_self : IsFree (.id E) 𝔰.const 𝔰.const (.id _) := by
  obtain ⟨_, 𝒰, x, e⟩ := 𝔰.functions.enough
  refine ⟨fun _ => rfl, fun A s _ p => ?_⟩
  have := (IsFree.upow (.id E) (c := 𝔰.const) x fun X => congr($e X))
  simpa only [← show ∀ X : E.Sub _, _ = udiag 𝒰 E X from this.agree, Emb.excess_hom_eq, SitedFieldEmbedding.id_apply] using this.imitate A s p

theorem isFree_act {i : SitedFieldEmbedding E E'} {a : SitedFieldEmbedding E' Fn} {β} (h : IsFree i 𝔰.const a β) (σ : 𝔰.Sym) : IsFree (i.comp (𝔰.base σ.1.1)) 𝔰.const a (β.comp (𝔰.act σ)) :=
  ⟨by simp [h.agree], fun A s _ p => let ⟨X, k⟩ := h.imitate (𝔰.act σ A) s p; ⟨𝔰.base σ.1.1⁻¹ X, by simpa using k⟩⟩

variable [SteinbergRankThree.Datum] {S : O.Stretch} {𝒱 : Ultrafilter ℕ} {𝔊 : GroundField S 𝒱} (G : AtPrime T q 𝔊) {P : Power 𝔊.K (hyperfilter ℕ)} {F F' : Sheets.Fibre P}

theorem off_smul {I : Type} {y : I → Roots SteinbergRankThree.Half.Cl} (h : Local.Off (.range y) Roots.up) (j : ℕ) : Local.Off (.range ((SteinbergRankThree.Datum.ℓ : ℚ_[SteinbergRankThree.Datum.ℓ]) ^ j • y)) Roots.up := by
  obtain ⟨⟨R, l, a⟩, c, p, b⟩ := h
  simp only [Set.forall_mem_range] at a b
  refine ⟨⟨R, l, Set.forall_mem_range.2 fun i => le_trans ?_ (a i)⟩, ‖(SteinbergRankThree.Datum.ℓ : ℚ_[SteinbergRankThree.Datum.ℓ]) ^ j‖ * c, mul_pos (norm_pos_iff.2 (by simp)) p,
    Set.forall_mem_range.2 fun i => by grw [Pi.smul_apply, map_smul, map_smul, norm_smul, b i]⟩
  rw [Roots.norm_up, Roots.norm_up, Pi.smul_apply, norm_graph_le (j := j) (by simp)]
  exact pow_le_of_le_one (norm_nonneg _) (Roots.norm_lt_one _).le (by simp)

theorem fixed_smul (c : Local.Choice) {j : ℕ} (h : F'.pt = (SteinbergRankThree.Datum.ℓ : ℚ_[SteinbergRankThree.Datum.ℓ]) ^ j • F.pt) (z l) :
    c.fixed P.V 0 F'.pt z l = c.fixed P.V 0 F.pt z (offset c.𝔭 j * l.1, l.2) := by
  have e (m) : Shtuka.diag (0 : Fin n) (F'.pt m) = (Shtuka.diag 0 (F.pt m)).translate (stretch 0 (SteinbergRankThree.Datum.ℓ ^ j)).1 := by
    refine Shtuka.ext (funext₂ fun a b => ?_)
    rw [Shtuka.entry_translate, val_stretch _ (by simp), h]
    obtain rfl | ne := eq_or_ne a b
    · by_cases k : a = 0 <;> simp [Matrix.diagonal_apply, Shtuka.diag, k]
    · simp [Matrix.diagonal_apply, Shtuka.diag, ne]
  rw [offset_eq, ← map_pow, ← stretch_pow]
  simp only [Local.Choice.fixed, Local.Choice.family, Sections.family, Local.Choice.label, map_mul, c.away_adele, c.mat_adele, c.ratio_adele, one_mul, Units.val_mul,
    Shtuka.translate_mul, e, Shtuka.translate_smul]

namespace AtPrime

@[simps] def below (γ : C.Z) : (G.sheet.twist (q.f γ)).Below T.second :=
  ⟨by simpa using G.splits.pos, q.f.1, q.restricts, G.j.comp (T.first.act γ), T.first.old, T.point, fun _ _ X m =>
    (𝔊.leg_restrict q.restricts (q.N.act.mem _ m)).trans (by
      rw [SitedFieldEmbedding.comp_apply, T.first.act_original _ (q.restricts.le m), G.first (C.N.act.mem _ (q.restricts.le m)), ← q.restricts.act_eq _ m]; rfl)⟩

@[simp] theorem below_legs : (G.below γ).legs = T.legs := rfl

theorem below_first {X : O.L.Sub ι} (m : C.N.field X) : (G.below γ).j ((G.below γ).ξ (C.N.act γ⁻¹ X)) = 𝔊.leg C.N X := by
  simp [← T.first.act_original _ m, G.first m]

variable (𝔰 γ) in
abbrev Anchor (b : (G.below γ).Inner F) : Prop := 𝔰.Anchored G.c 0 b.branch γ⁻¹

variable (𝔰) in
structure Ready : Prop where
  small : 𝔰.Small
  keeps : ∀ p ∈ 𝔰.patterns, C.Keeps 𝔊 p
  fine : ∃ d κ, ∀ᵐ z, ∀ {P : Power 𝔊.K (hyperfilter ℕ)} {F : Sheets.Fibre P}, Local.Off (.range F.pt) Roots.up →
    𝔰.Fine (P.diag.comp 𝔊.const.toSitedFieldEmbedding) (G.c.fixed P.V 0 F.pt z) d κ

variable (T q S 𝒱) in
theorem eventually_ready (h : 𝔰.Small) : ∀ᶠ 𝔊 in generalGround S 𝒱, ∀ G : AtPrime T q 𝔊, G.Ready 𝔰 := by
  obtain ⟨d, κ, fine⟩ := h.eventually_fine S 𝒱 0 q.restricts.le
  filter_upwards [fine, (eventually_countable_ball h.countable).2 fun p _ => C.eventually_keeps p] with 𝔊 fine keeps G
  exact ⟨h, keeps, d, κ, (fine G.under).mono fun _ k _ F => k (F.exists_twoLegs C q.restricts.le G.splits.toTypical G.lines).choose⟩

variable (𝔰 γ F) in
structure PrimeFibreData where
  inner : (G.below γ).Inner F
  w : C.Z
  one : q.f w = 1
  mem : ((1, w), 1) ∈ 𝔰.Sym
  anchored : G.Anchor 𝔰 γ (inner.twist one)

variable {G} {b : (G.below γ).Inner F}

@[simps] def Anchor.berth (h : G.Anchor 𝔰 γ b) : G.PrimeFibreData 𝔰 γ F := ⟨b, 1, map_one q.f.1, one_mem _, by
  convert h; obtain ⟨b⟩ := b; simp only [Sheet.Below.Inner.twist]; congr; exact SitedFieldEmbedding.ext fun _ _ _ => by simp [Action.one_apply]⟩

theorem over_self (𝓜 : Model 𝔰) : 𝔰.Over (G.below γ) γ⁻¹ 𝔰.const (.id _) ((T.legs.emb.comp (actEmb C.N (γ⁻¹, γ⁻¹))).comp 𝔰.incl) :=
  ⟨⟨𝓜⟩, top_unique (le_sup_of_le_right fun _ _ X _ => (SitedFieldEmbedding.id _).range_self X), _, isFree_self, rfl⟩

theorem PrimeFibreData.over (B : G.PrimeFibreData 𝔰 γ F) (𝓜 : Model 𝔰) {i : SitedFieldEmbedding E E'} {a : SitedFieldEmbedding E' Fn} {β u} (free : IsFree i 𝔰.const a β) (gen : a.range ⊔ β.range = ⊤)
    (e : SitedFieldEmbedding.comp u i = T.legs.emb.comp 𝔰.incl) {σ : 𝔰.Sym} (h : σ.1.1 = (γ⁻¹, γ⁻¹)) :
    𝔰.Over (G.below γ) γ⁻¹ a (β.comp (𝔰.act (σ * ⟨_, B.mem⟩))) (.comp (T.second.act B.w⁻¹) u) :=
  ⟨⟨𝓜⟩, top_unique (gen.ge.trans (sup_le_sup_left (β.range_le.2 fun _ _ X => (SitedFieldEmbedding.range_apply _).2 ⟨𝔰.act (σ * ⟨_, B.mem⟩)⁻¹ X, by simp [-mul_inv_rev]⟩) _)),
    _, isFree_act free _, SitedFieldEmbedding.ext fun κ _ X => by
      have (X : E.Sub κ) : u (i X) = _ := congr($e X)
      simp only [SitedFieldEmbedding.comp_apply, this, act_legs, below_legs, actEmb_apply, ← 𝔰.incl_base, ← Action.mul_apply]; simp [h]⟩

theorem PrimeFibreData.emb_over (B : G.PrimeFibreData 𝔰 γ F) (u : SitedFieldEmbedding E' T.K) : (B.inner.twist B.one).emb.comp (.comp (T.second.act B.w⁻¹) u) = B.inner.emb.comp u :=
  SitedFieldEmbedding.ext fun _ _ _ => by simp [Sheet.Below.Inner.twist]

theorem PrimeFibreData.act_coord (B : G.PrimeFibreData 𝔰 γ F) (σ : 𝔰.Sym) (c) : 𝔰.act (σ * ⟨_, B.mem⟩) (𝔰.coord c) = 𝔰.act σ (𝔰.coord c) := by simp

theorem exists_twist (b c : (G.below γ).Inner F) : ∃ (w : _) (one : q.f w = 1), c = b.twist one := by
  obtain ⟨w, zero, h⟩ := Split.exists_conj (b.emb.compPartialFieldEmb T.second.old).toPPoint (c.emb.compPartialFieldEmb T.second.old).toPPoint
    fun m => (c.old (q.N.le m)).trans (b.old (q.N.le m)).symm
  have one : q.f w = 1 := q.N.faithful _ ((q.restricts.pos_eq _).trans zero) fun _ _ X m => by
    rw [← dist_eq_zero, ← ((G.sheet.twist (q.f γ)).leg F).dist_eq (q.N.act.mem _ m) m, ← b.old (q.N.act.mem _ m), ← c.old m, dist_eq_zero]
    exact .trans (congrArg (b.emb <| T.second.old ·) (q.restricts.act_eq _ m)) (h (q.restricts.le m)).symm
  have : c.emb = (b.twist one).emb := emb_ext T.second (fun _ _ _ => (c.const _).trans ((b.twist one).const _).symm) fun _ _ _ m =>
    (h m).trans (congrArg (b.emb ·) (T.second.act_original w m).symm)
  exact ⟨w, one, by cases c; cases this; rfl⟩

theorem Anchor.exists_shift (h : G.Anchor 𝔰 γ b) (𝓜 : Model 𝔰) (part : IsPart (⊤ : SubField E)) (r : G.Ready 𝔰) (mem : γ ∈ weil C) (zero : C.Z.pos γ = 0) {j : ℕ}
    (e : F'.pt = (SteinbergRankThree.Datum.ℓ : ℚ_[SteinbergRankThree.Datum.ℓ]) ^ j • F.pt) : ∃ B : G.PrimeFibreData 𝔰 γ F', B.inner.emb = b.emb.comp (T.second.act ((γ * G.z * γ⁻¹) ^ j)) := by
  have off := e ▸ off_smul h.off j
  obtain ⟨x, s, fix, -⟩ := h.special
  obtain ⟨c, sp⟩ := Sheet.Below.exists_inner_fixed (B := G.below γ) G.lines G.closed fix G.under.num G.below_first off
  have k : G.Anchor 𝔰 γ c := ⟨r.small, r.keeps, off, G.lines, r.fine.imp fun _ => .imp fun _ h => h.mono fun _ h => h off, x, s, fix, sp⟩
  obtain ⟨w, one, rfl⟩ := exists_twist (b.shift e (z := (γ * G.z * γ⁻¹) ^ j) (by simp; rfl)) c
  refine ⟨⟨_, w, one, ?_, k⟩, rfl⟩
  obtain ⟨z, ⟨ψ, a, t⟩, χ, a', t'⟩ := ((h.ae_takes (over_self 𝓜) part).and (k.ae_takes (over_self 𝓜) part)).exists
  have unit : offset G.c.𝔭 j ∈ CM.units := inv_mem (pow_mem (gl_mem_units _ _) j)
  have pair := 𝔰.pair_mem (G.artin_conj (one_mem _) j) unit
  have const {ι : Type} [Finite ι] (X : E.Sub ι) : χ (𝔰.const X) = ψ (𝔰.const (𝔰.base (1, γ⁻¹ * w * γ * G.z ^ j) X)) := by
    refine congr($a' X).trans (.trans ?_ congr($a.symm _))
    simp only [SitedFieldEmbedding.comp_apply, Sheet.Below.Inner.twist, Sheet.Below.Inner.shift, act_legs, actEmb_apply, ← 𝔰.incl_base, ← Action.mul_apply, conj_pow]; simp [mul_assoc]
  have coord (c) : χ (𝔰.coord c) = ψ (𝔰.coord (c.1, ⟨_, unit⟩ * c.2.1, c.2.2)) := (t' c).trans (.trans (by simp only [Scope.values, fixed_smul G.c e]; rfl) (t _).symm)
  have le : ⊤ ≤ SubField.preimage χ ψ.range := 𝔰.generates ▸ SubField.adjoin_le.2
    ⟨𝔰.const.range_le.2 fun _ _ X => ψ.range_apply.2 ⟨_, (const X).symm⟩, fun c => ψ.range_apply.2 ⟨_, (coord c).symm⟩⟩
  have pos : C.Z.pos w = 0 := (q.restricts.pos_eq w).symm.trans ((congrArg _ one).trans q.Z.pos_one)
  obtain ⟨τ, eq⟩ : ∃ τ : SitedFieldEmbedding 𝔰.Far 𝔰.Far, ∀ {ι : Type} [Finite ι] {X Y : 𝔰.Far.Sub ι}, χ X = ψ Y → τ X = Y :=
    ⟨ψ.invOn.after χ fun _ _ _ => le trivial, fun e => (congrArg (ψ.invOn ·) e).trans (by simp)⟩
  have key : ((1, γ⁻¹ * w * γ * G.z ^ j), (offset G.c.𝔭 j)⁻¹) ∈ 𝔰.Sym := ⟨τ, inv_mem unit,
    by simpa [pos, Real.exp_neg] using pair.choose_spec.modulus_eq, fun _ => eq (const _), fun _ => (eq (coord _)).trans (by rw [C.Z.pos_one, add_zero]; rfl)⟩
  obtain ⟨v, g⟩ := 𝔰.exists_diagonal_mem mem zero
  simpa [mul_assoc] using mul_mem (mul_mem g (mul_mem key pair)) (inv_mem g)

variable {x : CM.Special} {s : SL(n, ℚ_[SteinbergRankThree.Datum.ℓ])} (r : G.Ready 𝔰)
include r

theorem Ready.anchor (fix : G.c.Fixes x 0 s.toGL) (off : Local.Off (.range F.pt) Roots.up) (sp : b.branch.IsSpecial γ⁻¹ x Subtype.val (fixedFamily G.c 0 s.toGL)) :
    G.Anchor 𝔰 γ b := ⟨r.small, r.keeps, off, G.lines, r.fine.imp fun _ => .imp fun _ h => h.mono fun _ h => h off, x, s, fix, sp⟩

variable (γ) in
theorem Ready.exists_anchor (off : Local.Off (.range F.pt) Roots.up) : ∃ b : (G.below γ).Inner F, G.Anchor 𝔰 γ b :=
  let ⟨_, fix⟩ := G.c.exists_fixes_sl G.torus.choose_spec 0
  (Sheet.Below.exists_inner_fixed G.lines G.closed fix G.under.num G.below_first off).imp fun _ => r.anchor fix off

variable (γ) in
theorem Ready.exists_approach (fix : G.c.Fixes x 0 s.toGL) {I : Type} {𝒰 : Ultrafilter I} {Q : I → Power 𝔊.K (hyperfilter ℕ)} {F : ∀ i, Sheets.Fibre (Q i)} {R : I → ℝ}
    (big : Tendsto R 𝒰 atTop) (circle : ∀ᶠ i in 𝒰, (F i).OnCircle (R i)) (off : ∀ i, Local.Off (.range (F i).pt) Roots.up) :
    ∃ b : ∀ i, (G.below γ).Inner (F i), (∀ i, G.Anchor 𝔰 γ (b i) ∧ (b i).branch.IsSpecial γ⁻¹ x Subtype.val (fixedFamily G.c 0 s.toGL)) ∧
      ∀ W : ValuedProd 𝒰 (fun i => (Q i).V.K) R, ∃ y : SitedFieldEmbedding T.K W.K, IsDiagonal T.second T.first.old y ∧
        ∀ {ι : Type} [Finite ι] (X : T.K.Sub ι), y X = W.lim fun i => (b i).emb X :=
  (Sheet.Below.exists_inner_approach (B := G.below γ) G.lines G.closed fix G.under.num G.below_first big circle off).imp fun _ =>
    .imp_left fun h i => ⟨r.anchor fix (off i) (h i), h i⟩

end AtPrime
end SteinbergForms.Crossing.Fibres

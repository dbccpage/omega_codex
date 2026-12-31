import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.ValuationFromLattices
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.GenericPoints
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.BaseChange.SpecialPointValues
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PointTypes.BlockRanks
import Gln.GaussianModel.SteinbergRankThree.Frobenius.Lattices.GaussPoints
import Gln.GaussianModel.SteinbergRankThree.Frobenius.LocalAction
import Gln.GaussianModel.SteinbergRankThree.Separation.Orbit.Reduction.SimultaneousTranslates
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Main

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField
open scoped MatrixGroups

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {x : Place W σ}
  {ι κ : Type} [Finite ι] [Finite κ] {j : ℤ} {φ : x.pairs}

theorem Place.iwasawa (x : Place W σ) : ∃ C : Set G, IsCompact C ∧ ∀ g, ∃ k ∈ C, x.s.slAt (g * k) 0 1 = 0 ∧ x.s.slAt (g * k) 0 2 = 0 := by
  have := isCompact_iff_compactSpace.1 (Frobenius.Unif.isCompact_K (ϖ := x.unif))
  refine ⟨_, isCompact_range (f := fun k : (x.unif.K : Set x.unif.group) => (x.toG k.2)⁻¹) (.inv (continuous_induced_rng.2 ?_)), fun g => ?_⟩
  · simp only [Function.comp_def, x.val_toG]; fun_prop
  obtain ⟨s, a, b, k, m, e⟩ := Frobenius.Unif.iwasawa (ϖ := x.unif) ⟨x.s.slAt g, 0, by ext; simp⟩
  have : (x.s.slAt (g * (x.toG m)⁻¹)).toGL = s := by
    rw [← mul_inv_eq_of_eq_mul e, _root_.map_mul, _root_.map_mul, _root_.map_inv, _root_.map_inv, show (x.s.slAt (x.toG m)).toGL = k from
      Units.ext (congrArg Subtype.val (x.s.slAt_sl _))]; rfl
  rw [← this] at a b; exact ⟨_, ⟨⟨k, m⟩, rfl⟩, a, b⟩

namespace Setting
variable (𝓢 : Setting 𝓜 x)

theorem const_mem (Y : x.L.Sub ι) : 𝓢.v.const (𝓢.const Y) := 𝓢.const_eq.ge (by simp)

theorem allLattices : AllLattices 𝓢.const 𝓢.Regular := ⟨fun C r => r.prod (regular_const C), fun s r => r.preimage s⟩

theorem exists_frame {T ψ} (f : 𝓢.S.Fits T ψ) : ∃ U, 𝓜.S.Fits U ψ ∧ U.map 𝓢.old = T := by
  rw [𝓢.toFrames_eq] at f
  obtain ⟨⟨U, m, rfl⟩, s, w⟩ := f
  exact ⟨U, ⟨m, s, w⟩, rfl⟩

theorem regular_block {T : ι → Frame 𝓢.F 𝔾 𝓜.P} {ψ} (f : ∀ i, 𝓢.S.Fits (T i) (ψ i)) : 𝓢.Regular (Frame.block T ψ 𝓢.v.pt) := .pi fun i => by
  obtain ⟨U, f, e⟩ := 𝓢.exists_frame (f i)
  rw [← e, 𝓢.pt_eq]; exact regular_baseChange (.inr ⟨U, 𝓜.frames_eq ▸ f.mem, 1, _, f, by simp⟩)

theorem liesOver (y) (g : Gt) : LiesOver ((𝓢.val y).comp (𝓢.ρ.toAction g).toPoint) 𝓢.v ((g : 𝔾) • 𝓜.cm y) where
  const := .of_over 𝓢.const_eq (e := 𝓢.incl) ⟨fun X => (congrArg (𝓢.val y ·) (𝓢.ρ.const g (𝓢.const_mem X))).trans (𝓢.val_const y X)⟩
  rational T m ψ := by
    rw [𝓢.frames_eq, 𝓢.toFrames_eq] at m
    obtain ⟨U, m, rfl⟩ := m
    exact 𝓢.toMap.const ((𝓜.rational y).smul _ U (𝓜.frames_eq ▸ m) ψ)
  eq _ h := by
    obtain ⟨U, f, rfl⟩ := 𝓢.exists_frame h
    have m : U ∈ 𝓜.v.frames := 𝓜.frames_eq ▸ f.mem
    change 𝓢.val y (𝓢.ρ.toAction g (𝓢.old _)) = 𝓢.val y (𝓢.ρ.toAction g (𝓢.old _))
    rw [toAction_baseChange_eq_baseChange_act, toAction_baseChange_eq_baseChange_act, 𝓢.pt_eq, 𝓜.v.act_K _ m, 𝓜.v.act_const _ ((𝓜.rational y).smul _ U m _), 𝓢.val_K _ _ f]

structure Limit where
  𝒰 : Ultrafilter CMPoint
  ordinary : ∀ᶠ y : CMPoint in 𝒰, y.Ordinary x.𝒟.emb x.s
  ζ : 𝓢.B.Pt
  tendsto : Tendsto (fun y => (𝓢.cm y).type) 𝒰 (𝓝 ζ.type)
  packings : 𝓢.B.HasPackings
  maximal {z : 𝓢.B.Pt} : ζ.type ≤ z.type → z.type = ζ.type
  parabolic {g : G} {A} : x.s.slAt g 0 1 = 0 ∧ x.s.slAt g 0 2 = 0 → 𝓢.Regular A → ∀ Y,
    ζ.type (𝓢.ρ.toAction (G.toGt g) A, red (𝓢.incl Y)) = ζ.type (A, red (𝓢.incl Y))

variable {𝓢}

abbrev moved (z : ValuedPoint 𝓢.const) (e : φ.1.1 = x.θ ^ j) : ValuedPoint 𝓢.const where
  Ω := z.Ω
  e := z.e.comp (x.frob j)
  d := z.d * x.p ^ (-j)
  scales := (x.frob_scales j).comp z.scales
  x := z.x.comp (𝓢.act φ).toPoint
  const := ⟨fun X => (congrArg (z.x ·) (𝓢.act_const e X)).trans (z.const.eq _)⟩

theorem type_const (z : 𝓢.B.Pt) (A Y) : z.type (A, red (𝓢.incl Y)) = exc (z.x (𝓢.const Y)) (z.x A) := by
  rw [z.const (𝓢.const_mem Y), c_const]; rfl

namespace Limit
variable (ℓ : 𝓢.Limit)

theorem tendsto_excess₂ (A B : 𝓢.F.Sub ι) : Tendsto (fun y => exc (red (𝓢.val y A)) (red (𝓢.val y B))) ℓ.𝒰 (𝓝 (exc (ℓ.ζ.x A) (ℓ.ζ.x B))) := by
  obtain ⟨t, d, c, -, h⟩ := ℓ.packings.exists_excess_eq A B
  rw [h]; exact (((tendsto_pi_nhds.1 ℓ.tendsto t).const_mul c).add_const d).congr fun y => (h (𝓢.cm y).toPt).symm

theorem exists_point : ∃ z : ValuedPoint 𝓢.const, z.d = 1 ∧ ∀ ⦃ι : Type⦄ [Finite ι] (A B : 𝓢.F.Sub ι),
    exc (red (z.x A)) (red (z.x B)) = exc (ℓ.ζ.x A) (ℓ.ζ.x B) ∧ ∀ ε > 0, ∀ᶠ y in ℓ.𝒰, exc (z.x A) (z.x B) ≤ exc (𝓢.val y A) (𝓢.val y B) + ε := by
  let 𝒱 := uiter ℓ.𝒰 fun _ => hyperfilter ℕ
  obtain ⟨V, -⟩ := exists_valuedPow 𝒱 𝓢.M one_pos
  have s := V.isScalingEmbedding₂ one_pos
  let ξ := V.point.comp (.ulim 𝒱 fun i => 𝓢.val i.1)
  have e {ι : Type} [Finite ι] (A : 𝓢.F.Sub ι) : ξ A = V.lim fun i => 𝓢.val i.1 A := by simp [ξ, ValuedLimit.lim]
  have c {ι : Type} [Finite ι] (X : x.L.Sub ι) : ξ (𝓢.const X) = V.diag one_pos (𝓢.incl X) := by simp [e, V.diag_apply, 𝓢.val_const]
  let z : 𝓢.B.Pt := ⟨V.K.Res, s.res, Galois.Point.comp red ξ, fun m => by
    obtain ⟨X, rfl⟩ := 𝓢.exists_const m
    rw [c_const, s.res_red, ← c]; rfl⟩
  have : z.type = ℓ.ζ.type := ℓ.maximal fun ⟨A, Y⟩ => by
    obtain ⟨Y, rfl⟩ := red_surjective Y
    change _ ≤ exc (s.res _) (red (ξ A))
    rw [s.res_red, V.diag_apply, e, V.le_excess_red_lim_iff]
    refine fun θ p ε q => (((tendsto_pi_nhds.1 ℓ.tendsto (A, red Y)).comp tendsto_fst_uiter).eventually_const_le (sub_lt_self _ q)).mono fun i h => ?_
    change _ ≤ (Tests.of 𝓢.M).exc (θ * 1) _ _ + _
    grw [Tests.excess_of_ultrapower, ← red_le_excMod]; exact sub_le_iff_le_add.1 h
  refine ⟨⟨V.K, _, _, 𝓢.scales.comp s, ξ, ⟨c⟩⟩, mul_one _, fun ι _ A B => ⟨?_, fun ε p => ?_⟩⟩
  · obtain ⟨t, d, c, -, h⟩ := ℓ.packings.exists_excess_eq A B
    rw [h, ← this]; exact h z
  by_contra n
  have := V.excess_lim_le₂ (X := fun i => 𝓢.val i.1 A) (Y := fun i => 𝓢.val i.1 B)
    (tendsto_fst_uiter.eventually ((Ultrafilter.eventually_not.2 n).mono fun _ h => le_sub_iff_add_le.2 (not_le.1 h).le))
  simp only [e] at this; linarith

def point : ValuedPoint 𝓢.const := ℓ.exists_point.choose

@[simp] theorem point_d : ℓ.point.d = 1 := ℓ.exists_point.choose_spec.1

theorem excess_reduction_limit_point (A B : 𝓢.F.Sub ι) : exc (red (ℓ.point.x A)) (red (ℓ.point.x B)) = exc (ℓ.ζ.x A) (ℓ.ζ.x B) := (ℓ.exists_point.choose_spec.2 A B).1

def group : Subgroup x.pairs where
  carrier := {φ | ∀ ⦃A C : 𝓢.F.Sub Unit⦄, 𝓢.Regular A → 𝓢.v.const C → exc (ℓ.ζ.x (𝓢.act φ C)) (ℓ.ζ.x (𝓢.act φ A)) = exc (ℓ.ζ.x C) (ℓ.ζ.x A)}
  one_mem' _ _ _ _ := by simp only [𝓢.act.one_apply]
  mul_mem' {φ _} a b _ _ r c := by rw [𝓢.act.mul_apply, 𝓢.act.mul_apply, ← a r c]; exact b (r.act φ) ((𝓢.actMap φ).const c)
  inv_mem' {φ} a A C r c := by
    simpa only [← 𝓢.act.mul_apply, inv_mul_cancel, 𝓢.act.one_apply] using (a (C := 𝓢.act φ⁻¹ C) (r.act φ⁻¹) ((𝓢.actMap φ⁻¹).const c)).symm

theorem frobPair_mem : x.frobPair ∈ ℓ.group := fun A C r c => by
  obtain ⟨Y, rfl⟩ := 𝓢.exists_const c
  have e : x.frobPair.1.1 = x.θ ^ (1 : ℤ) := by simp
  rw [𝓢.act_const e, ← type_const, ← type_const]
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto_pi_nhds.1 ℓ.tendsto _) (tendsto_pi_nhds.1 ℓ.tendsto _)
    (ℓ.ordinary.mono fun y o => r.type_moves (.of_ordinary o) (by simpa using x.moves o 1) e Y)

theorem shift_mem {g : G} (h : x.s.slAt g 0 1 = 0 ∧ x.s.slAt g 0 2 = 0) : x.shift (G.toGt g) ∈ ℓ.group := fun A C r c => by
  rw [show 𝓢.act _ C = C from 𝓢.ρ.const (G.toGt g) c]
  obtain ⟨Y, rfl⟩ := 𝓢.exists_const c
  rw [← type_const, ← type_const]; exact ℓ.parabolic h r Y

theorem cocompact : ∃ C : Set Gt, IsCompact C ∧ ∀ g ∈ Set.range G.toGt, ∃ k ∈ C, x.shift (k⁻¹ * g) ∈ ℓ.group := by
  obtain ⟨C, c, h⟩ := x.iwasawa
  refine ⟨_, c.image G.isOpenEmbedding_toGt.continuous, Set.forall_mem_range.2 fun g => ?_⟩
  obtain ⟨k, m, p⟩ := h g⁻¹
  exact ⟨_, ⟨k, m, rfl⟩, by simpa using inv_mem (ℓ.shift_mem p)⟩

variable {ℓ}

theorem agree_regular (m : φ ∈ ℓ.group) (e : φ.1.1 = x.θ ^ j) {A : 𝓢.F.Sub ι} (r : 𝓢.Regular A) : (moved ℓ.point e).Agree ℓ.point A := fun Y => by
  obtain _ | _ := isEmpty_or_nonempty ι
  · congr 1 <;> exact Lin.Sub.ext fun v => by simp [Subsingleton.elim v 0]
  obtain ⟨Φ, p, c⟩ : ∃ Φ : x.L.Sub (ι ⊕ Unit), IsPacking Φ ∧ IsPacking (red Φ) := (x.packings ι).elim fun _ h => ⟨_, h.1.hom x.old.toHom, h.2⟩
  obtain ⟨S, s, a⟩ := exists_on A
  obtain ⟨T, t, y⟩ := exists_on Y
  obtain ⟨g, -, o⟩ := exists_perm_off (s.union t) (Class.top (On (L := x.L) _) (ι := Unit)) Φ
  have q : IsPacking (red (perm g Φ)) := by simpa using c.perm g
  replace p := p.perm g
  generalize perm g Φ = Φ at p q o
  have o := 𝓢.const.on o
  have y := 𝓢.const.on y
  have k (z : ValuedPoint 𝓢.const) :
      exc (red (z.x (pack (𝓢.const Φ) (𝓢.const Y)))) (red (z.x (pack (𝓢.const Φ) A))) = exc (red (z.e Y)) (red (z.x A)) / Nat.card ι := by
    let ξ := Galois.Point.comp red z.x
    have q : IsPacking (ξ (𝓢.const Φ)) := by
      change IsPacking (red (z.x _)); rw [z.const.eq, ← z.scales.res_red]; exact q.hom z.scales.res.toHom
    have := ξ.on o; have := ξ.on y; have := ξ.on a
    change exc (ξ _) (ξ _) = _
    rw [point_pack ξ (p.hom 𝓢.const.toHom) q (X := A) (by sites), point_pack ξ (p.hom 𝓢.const.toHom) q (X := 𝓢.const Y) (by sites),
      q.excess_pack_eq_div_card (X := ξ (𝓢.const Y)) (X' := ξ A) (by sites) (by sites), ← z.const.eq]; rfl
  have r : 𝓢.Regular (pack (𝓢.const Φ) A) := fun y f => (r y f).elim fun X h => ⟨pack Φ X, fun Ω _ _ e ξ u w => by
    rw [point_pack ξ (p.hom 𝓢.const.toHom) (u.eq Φ ▸ p.hom e.toHom) (X := A) (by sites), h Ω e ξ u w, u.eq, Hom.map_pack]⟩
  rw [← div_left_inj' (c := (Nat.card ι : ℝ)) (mod_cast Nat.card_pos.ne'), ← k, ← k, ← Hom.map_pack, excess_reduction_limit_point, ← m r (𝓢.const_mem _)]
  exact ℓ.excess_reduction_limit_point ..

variable (ℓ) (dense : 𝓢.v.DenseOrbits (Set.range G.toGt))
include dense

omit ℓ in
theorem _root_.SteinbergRankThree.Gauss.Setting.exists_translates {Ω : Lin} [Tensor Ω] [Complete Ω] {ξ : Galois.Point 𝓢.F Ω} (k : KeepsConst ξ 𝓢.v) :
    ∃ l : Ultrafilter Gt, Set.range G.toGt ∈ l ∧ ∀ ⦃ι : Type⦄ [Finite ι] (X Y : 𝓢.F.Sub ι),
      Tendsto (fun g => exc (ξ (𝓢.ρ.toAction g X)) (ξ (𝓢.ρ.toAction g Y))) l (𝓝 (exc X Y)) := by
  obtain ⟨l, _, m, h⟩ := dense.becomeGeneric (j := k.emb) (x := ξ.toPPoint _) ⟨𝓢.v.const_le_adjoin _, fun _ => rfl⟩
  refine ⟨.of l, Ultrafilter.of_le l m, fun ι _ X Y => ?_⟩
  simp only [excess_eq_rank_sub_rank_inf₂, ξ.rk_eq, (𝓢.ρ.toAction _).rk_eq]
  simp only [ρ_eq]
  exact ((h (𝓢.field_eq.ge trivial) (𝓢.field_eq.ge trivial)).mono_left (Ultrafilter.of_le l)).const_sub _

theorem isGeneric : ℓ.point.IsGeneric := fun ι _ X Y => by
  have keeps := KeepsConst.of_over 𝓢.const_eq ℓ.point.const
  rw [Lin.Sub.sup_eq_map, Lin.Sub.sup_eq_map, ← Lax.map_prod]
  refine keeps.rk_map_le (fun n T ψ X f c => ?_) (𝓢.field_eq.ge trivial) _
  have r := 𝓢.regular_block fun i => (f i).2
  generalize Frame.block T ψ 𝓢.v.pt = A at r
  obtain ⟨l, m, h⟩ := 𝓢.exists_translates dense keeps
  obtain ⟨C, compact, k⟩ := ℓ.cocompact
  choose! k a b using k
  obtain ⟨u, -, t⟩ := compact.ultrafilter_le_nhds' (l.map k) (mem_of_superset (f := l.1) m a)
  have t := ((continuous_excess₃ (ℓ.point.x.continuous.comp (𝓢.ρ.continuous (𝓢.ρ.toAction u⁻¹ A))) (continuous_const (y := ℓ.point.x X))).tendsto u).comp t
  have := tendsto_nhds_unique_of_eventuallyEq (h (𝓢.ρ.toAction u⁻¹ A) X) t <| eventuallyEq_of_mem m fun g m => by
    rw [𝓢.ρ.const g c]
    obtain ⟨X, rfl⟩ := 𝓢.exists_const c
    have e : (x.shift ((k g)⁻¹ * g)).1.1 = x.θ ^ (0 : ℤ) := (zpow_zero _).symm
    have : rk (ℓ.point.x (𝓢.ρ.toAction _ (𝓢.ρ.toAction (k g) (𝓢.ρ.toAction u⁻¹ A))) ⊓ ℓ.point.e (x.frob 0 X)) = _ :=
      ValuedPoint.rk_inf_eq 𝓢.allLattices (agree_regular (b g m) e) ((r.act (x.shift u⁻¹)).act (x.shift (k g))) X
    rw [← 𝓢.ρ.mul_apply (k g), mul_inv_cancel_left, x.frob_zero] at this
    simp [excess_eq_rank_sub_rank_inf₂, ℓ.point.const.eq, this, -_root_.map_inv]; rfl
  rw [← (𝓢.ρ.toAction u).excess_hom_eq, 𝓢.ρ.const u c] at this
  simp only [Function.comp, ← 𝓢.ρ.mul_apply, inv_mul_cancel, 𝓢.ρ.one_apply, excess_eq_rank_sub_rank_inf₂, ℓ.point.x.rk_eq] at this
  linarith

abbrev emb : SitedFieldEmbedding 𝓢.F ℓ.point.Ω := ℓ.point.x.toSitedFieldEmbedding (ℓ.isGeneric dense)

variable {ℓ} in
theorem test_act (m : φ ∈ ℓ.group) (e : φ.1.1 = x.θ ^ j) {t : ℝ} (p : 0 < t) (f : Mat ι κ) (A) :
    test (x.p ^ j * t) f (ℓ.point.x (𝓢.act φ A)) = test t f (ℓ.point.x A) := by
  have g := ℓ.isGeneric dense
  have g' : (moved ℓ.point e).IsGeneric := fun ι _ X Y => le_trans (by rw [← (𝓢.act φ).map_sup, (𝓢.act φ).rk_eq]) (g (𝓢.act φ X) (𝓢.act φ Y))
  have h {ι : Type} [Finite ι] (A : 𝓢.F.Sub ι) : (moved ℓ.point e).Agree ℓ.point A :=
    ValuedPoint.isClosed_agree.closure_subset <| Metric.mem_closure_iff.2 fun ε p => by
      obtain ⟨n, T, ψ, R, f, r, d⟩ := 𝓢.v.exists_expr_fits (A := A) (𝓢.field_eq.ge trivial) univ_mem p
      obtain ⟨R, rfl⟩ := 𝓢.exists_const r
      exact ⟨_, ValuedPoint.agree_relImage 𝓢.allLattices (agree_regular m e) (𝓢.regular_block fun i => (f i).2.1) g' g R, d⟩
  simpa [mul_comm] using ValuedPoint.test_eq (𝓡 := fun _ => True) ⟨fun _ => id, fun _ => id⟩ (fun _ => h _) (A := A) trivial f p

theorem tendsto_generic : Tendsto 𝓜.cm ℓ.𝒰 𝓢.S.generic := by
  simpa using Gauss.tendsto_generic 𝓢.frames_eq 𝓢.field_eq (l := ℓ.𝒰) (𝓢.liesOver · 1) fun ι _ X Y => by
    rw [← (ℓ.emb dense).excess_hom_eq]
    simpa only [Galois.Point.comp_apply, SitedFieldEmbedding.toPoint_apply, 𝓢.ρ.one_apply] using! (ℓ.exists_point.choose_spec.2 X Y).2

end Limit
end Setting
end SteinbergRankThree.Gauss

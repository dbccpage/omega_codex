import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.StandardFlag
import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.ComplexFibre
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IntegralReduced.ReducedOfEtale
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.LevelSchemeHeckePoints
open IwahoriModel.SG (InfiniteLevelPoint Rel IsImageAtLevel)
open UnitaryVanishing (AllPlacesAboveLSetting StdAt LevelModelGeometricPoints LocalGroupProperties)
open _root_.UnitaryShimuraModels (Sp spm)
variable (c : AllPlacesAboveLSetting)

theorem isUnit_dis_field {Ω : Type} [Field Ω] (s : c.O₀ →+* Ω) : IsUnit ((s.comp c.s₀) c.D.dis) :=
  c.ok.2.2.map s

theorem pt_ex (rk : UnitaryVanishing.ModuliProblemHypotheses) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : c.O₀ →+* Ω)
    (hs : Function.Injective s) (y : Sp Ω ⟶ c.S.X) (hy : y ≫ c.S.f = spm s) : ∃ p, c.cx.IsPointOfTowerPoint s p y := by
  obtain ⟨u, hu⟩ := (rk.objAt c.cx).1 Ω s y hy
  have hadm := (c.S.adm s u hs).1 ⟨y, hu⟩
  obtain ⟨p, hp⟩ := ((rk.lvCalc c.k c.D Ω (s.comp c.s₀) c.i (isUnit_dis_field c s)).1 u).1 hadm
  exact ⟨p, u, hp, hu⟩

def eFam {Ω : Type} [CommRing Ω] : ∀ x ∈ (∅ : Set (c.ι × ℕ)), Sp Ω ⟶ (c.SubgroupSchemeAtPlace x.1 x.2).C := fun _ hx => False.elim hx

theorem std_nil {Ω : Type} [Field Ω] {s : c.O₀ →+* Ω} {p : InfiniteLevelPoint c.D (s.comp c.s₀)} {y : Sp Ω ⟶ c.S.X}
    (h : c.cx.IsPointOfTowerPoint s p y) (z : ∀ x ∈ (∅ : Set (c.ι × ℕ)), Sp Ω ⟶ (c.SubgroupSchemeAtPlace x.1 x.2).C) : StdAt c ∅ s y z p :=
  ⟨h, fun _ hx => False.elim hx⟩

theorem one_mem_level_empty : (1 : c.D.G) ∈ c.SchemeLevelSubgroup ∅ := by
  show 1 ∈ c.i.K ∧ _
  refine ⟨one_mem _, ?_⟩
  have : (fun a => (c.lw a).cw (1 : c.D.G)) = 1 := funext fun a => map_one _
  rw [this]; exact one_mem _

variable {c}
variable (xp : LevelModelGeometricPoints) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : c.O₀ →+* Ω)
  (hs : Function.Injective s)
include xp hs

theorem of_uniq (rc : IwahoriModel.SG.RelCalc) {p : InfiniteLevelPoint c.D (s.comp c.s₀)} {y y' : Sp Ω ⟶ c.S.X}
    (h : c.cx.IsPointOfTowerPoint s p y) (h' : c.cx.IsPointOfTowerPoint s p y') : y = y' :=
  (((xp c ∅ (Set.empty_subset _) Ω s hs).2 y (eFam c) p y' (eFam c) p (std_nil c h _) (std_nil c h' _)).2
    ⟨1, one_mem_level_empty c, (rc c.k c.D Ω (s.comp c.s₀)).1 p⟩).1

theorem of_cmp {p q : InfiniteLevelPoint c.D (s.comp c.s₀)} {y : Sp Ω ⟶ c.S.X} (h : c.cx.IsPointOfTowerPoint s p y) (h' : c.cx.IsPointOfTowerPoint s q y) :
    ∃ k ∈ c.i.K, Rel k p q := by
  obtain ⟨k, hk, hr⟩ := ((xp c ∅ (Set.empty_subset _) Ω s hs).2 y (eFam c) p y (eFam c) q (std_nil c h _)
    (std_nil c h' _)).1 ⟨rfl, rfl⟩
  exact ⟨k, (show k ∈ c.i.K ∧ _ from hk).1, hr⟩

theorem of_move {p q : InfiniteLevelPoint c.D (s.comp c.s₀)} {y : Sp Ω ⟶ c.S.X} {k : c.D.G} (h : c.cx.IsPointOfTowerPoint s p y)
    (hk : k ∈ c.SchemeLevelSubgroup ∅) (hr : Rel k p q) : c.cx.IsPointOfTowerPoint s q y := by
  obtain ⟨y'', z'', h''⟩ := (xp c ∅ (Set.empty_subset _) Ω s hs).1 q
  have := (((xp c ∅ (Set.empty_subset _) Ω s hs).2 y (eFam c) p y'' z'' q (std_nil c h _) h'').2 ⟨k, hk, hr⟩).1
  rw [this]; exact h''.1

omit xp hs in
theorem comm_inc {δ : c.D.G} (h : ∀ a g, Commute δ ((c.lw a).inc g)) : ∀ g, Commute δ (c.inc g) := by
  have : (MulAut.conj δ).toMonoidHom.comp c.inc = c.inc := by
    refine MonoidHom.pi_ext fun a x => ?_
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, c.inc_one]
    rw [(h a x).eq, mul_inv_cancel_right]
  intro g
  have h2 := DFunLike.congr_fun this g
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at h2
  exact mul_inv_eq_iff_eq_mul.1 h2

end IwahoriModel.LevelSchemeHeckePoints

namespace IwahoriModel.LevelSchemeHeckePoints
open IwahoriModel.SG (InfiniteLevelPoint Rel IsImageAtLevel Lev)
open UnitaryVanishing (AllPlacesAboveLSetting StdAt LevelModelGeometricPoints LocalGroupProperties SIw)
open _root_.UnitaryShimuraModels (Sp spm)
variable {pc : ℕ} {ι : Type} [Fintype ι] {Φ : TraitSchemeProperty} {W : Tower pc ι Φ} {i i' : Lev W.b.D}
  {X : TowerLevelModel W.b i (Rank.r ^ 2 * Fintype.card ι)} {X' : TowerLevelModel W.b i' (Rank.r ^ 2 * Fintype.card ι)}
  {J : W.Fam X} {J' : W.Fam X'} {δ : W.b.D.G} {a : X'.S.X ⟶ X.S.X}

variable (W X X' J J' δ) in
def IsMapJ (x : ι × ℕ) (m : ((W.cz X' J').SubgroupSchemeAtPlace x.1 x.2).C ⟶ ((W.cz X J).SubgroupSchemeAtPlace x.1 x.2).C) : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : W.b.O₀ →+* Ω), Function.Injective s →
    ∀ g ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ (W.v x.1) (2 * Rank.r) (2 * Rank.r - x.2), ∀ (z : Sp Ω ⟶ ((W.cz X' J').SubgroupSchemeAtPlace x.1 x.2).C)
      (p p' q q' : InfiniteLevelPoint W.b.D (s.comp W.b.s₀)),
      IsogenyCorrespondence.IsPt ((W.cz X' J').SubgroupSchemeAtPlace x.1 x.2) s ((W.lw x.1).inc g) z p p' → Rel δ p q → Rel δ p' q' →
      IsogenyCorrespondence.IsPt ((W.cz X J).SubgroupSchemeAtPlace x.1 x.2) s ((W.lw x.1).inc g) (z ≫ m) q q'

theorem exists_correspondence_pullback_map (cj : HeckeCorrCompatPrimeToL) (h : W.IsHeckeMapPrimeToL X X' δ a) (x : ι × ℕ) (hx : x ∈ SIw ι) :
    ∃ m, IsPullback m ((W.cz X' J').SubgroupSchemeAtPlace x.1 x.2).c₂ ((W.cz X J).SubgroupSchemeAtPlace x.1 x.2).c₂ a ∧ IsMapJ W X X' J J' δ x m := by
  have := h.fin; have := h.et
  have hx2 : 1 ≤ x.2 ∧ x.2 < 2 * Rank.r := hx
  obtain ⟨m, h1, -, h3, -⟩ := cj W.b i i' _ X X' (W.w x.1) W.E (W.v x.1) (W.lw x.1) δ a (2 * Rank.r - x.2)
    ((W.cz X' J').SubgroupSchemeAtPlace x.1 x.2) ((W.cz X J).SubgroupSchemeAtPlace x.1 x.2) (by omega) (Nat.sub_le _ _) h.t_eq h.hk h.conj
    (h.comm x.1) h.int
  exact ⟨m, h1, h3⟩

variable (rk : UnitaryVanishing.ModuliProblemHypotheses) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : W.b.O₀ →+* Ω)
  (hs : Function.Injective s)
include rk hs

theorem ofP_comp_heckeMap (hk : IwahoriModel.SG.HeckePointDescription X.S X'.S δ a) {p q : InfiniteLevelPoint W.b.D (s.comp W.b.s₀)} {y' : Sp Ω ⟶ X'.S.X}
    (h : (W.cz X' J').cx.IsPointOfTowerPoint s p y') (hr : Rel δ p q) : (W.cz X J).cx.IsPointOfTowerPoint s q (y' ≫ a) := by
  obtain ⟨u, hu, hat⟩ := h
  obtain ⟨u', hu'⟩ := rk.entry _ W.b.D Ω (s.comp W.b.s₀) i q
  refine ⟨u', hu', ?_⟩
  have := hk.2 Ω s p q u u' y' hs hr hu hu' hat
  show (y' ≫ a) ≫ _ = _
  rw [Category.assoc]; exact this

theorem stdAt_heckeMap (gm : LocalGroupProperties) (h : W.IsHeckeMapPrimeToL X X' δ a) {S : Set (ι × ℕ)} (hS : S ⊆ SIw ι)
    (mJ : ∀ x ∈ S, ((W.cz X' J').SubgroupSchemeAtPlace x.1 x.2).C ⟶ ((W.cz X J).SubgroupSchemeAtPlace x.1 x.2).C)
    (hm : ∀ x hx, IsMapJ W X X' J J' δ x (mJ x hx)) {y' : Sp Ω ⟶ X'.S.X}
    {z : ∀ x ∈ S, Sp Ω ⟶ ((W.cz X' J').SubgroupSchemeAtPlace x.1 x.2).C} {p q : InfiniteLevelPoint W.b.D (s.comp W.b.s₀)}
    (hst : StdAt (W.cz X' J') S s y' z p) (hr : Rel δ p q) :
    StdAt (W.cz X J) S s (y' ≫ a) (fun x hx => z x hx ≫ mJ x hx) q := by
  refine ⟨ofP_comp_heckeMap rk s hs h.hk hst.1 hr, fun x hx => ?_⟩
  obtain ⟨p', hp'⟩ := hst.2 x hx
  obtain ⟨q', hq'⟩ := rk.act _ W.b.D Ω (s.comp W.b.s₀) p' δ (isUnit_dis_field (W.cz X J) s)
  have hx2 : 1 ≤ x.2 ∧ x.2 < 2 * Rank.r := hS hx
  exact ⟨q', hm x hx Ω s hs _ ((gm (W.cz X J)).1 x.1 x.2 (by omega)).1 _ p p' q q' hp' hr hq'⟩

end IwahoriModel.LevelSchemeHeckePoints

namespace IwahoriModel.LevelSchemeHeckePoints
open IwahoriModel.SG (InfiniteLevelPoint Rel IsImageAtLevel Lev)
open UnitaryVanishing (AllPlacesAboveLSetting StdAt LevelModelGeometricPoints LocalGroupProperties SIw)
open _root_.UnitaryShimuraModels (Sp spm)
variable {pc : ℕ} {ι : Type} [Fintype ι] {Φ : TraitSchemeProperty} {W : Tower pc ι Φ} {i i' : Lev W.b.D}
  {X : TowerLevelModel W.b i (Rank.r ^ 2 * Fintype.card ι)} {X' : TowerLevelModel W.b i' (Rank.r ^ 2 * Fintype.card ι)}
  {J : W.Fam X} {J' : W.Fam X'} {δ : W.b.D.G} {a : X'.S.X ⟶ X.S.X}

theorem std_back (rk : UnitaryVanishing.ModuliProblemHypotheses) (xp : LevelModelGeometricPoints) (gm : LocalGroupProperties) (h : W.IsHeckeMapPrimeToL X X' δ a) {S : Set (ι × ℕ)}
    (hS : S ⊆ SIw ι) (mJ : ∀ x ∈ S, ((W.cz X' J').SubgroupSchemeAtPlace x.1 x.2).C ⟶ ((W.cz X J).SubgroupSchemeAtPlace x.1 x.2).C)
    (hm : ∀ x hx, IsMapJ W X X' J J' δ x (mJ x hx))
    (hpb : ∀ x hx, IsPullback (mJ x hx) ((W.cz X' J').SubgroupSchemeAtPlace x.1 x.2).c₂ ((W.cz X J).SubgroupSchemeAtPlace x.1 x.2).c₂ a)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : W.b.O₀ →+* Ω) (hs : Function.Injective s)
    (y' : Sp Ω ⟶ X'.S.X) (hy' : y' ≫ X'.S.f = spm s)
    (zx : ∀ x ∈ S, Sp Ω ⟶ ((W.cz X J).SubgroupSchemeAtPlace x.1 x.2).C) (z' : ∀ x ∈ S, Sp Ω ⟶ ((W.cz X' J').SubgroupSchemeAtPlace x.1 x.2).C)
    (h1 : ∀ x hx, z' x hx ≫ ((W.cz X' J').SubgroupSchemeAtPlace x.1 x.2).c₂ = y') (h2 : ∀ x hx, z' x hx ≫ mJ x hx = zx x hx)
    {q : InfiniteLevelPoint W.b.D (s.comp W.b.s₀)} (hq : StdAt (W.cz X J) S s (y' ≫ a) zx q) :
    ∃ p, StdAt (W.cz X' J') S s y' z' p := by
  have hu := isUnit_dis_field (W.cz X J) s
  have rc := rk.relCalc _ W.b.D Ω (s.comp W.b.s₀)
  obtain ⟨p₀, hp₀⟩ := pt_ex (W.cz X' J') rk s hs y' hy'
  obtain ⟨q₀, hq₀⟩ := rk.act _ W.b.D Ω (s.comp W.b.s₀) p₀ δ hu
  obtain ⟨k, hk, hkq⟩ := of_cmp (c := W.cz X J) xp s hs (ofP_comp_heckeMap rk s hs h.hk hp₀ hq₀) hq.1
  obtain ⟨hkL, hkc⟩ := (gm (W.cz X J)).2.2.2.1 k hk
  let κ : UnitaryVanishing.GG W.v := fun b => (W.lw b).cw k
  have hinc : (W.cz X J).inc κ ∈ i.K := ((gm (W.cz X J)).2.2.1 κ).2 hkL
  have hinc' : (W.cz X' J').inc κ ∈ (W.cz X' J').SchemeLevelSubgroup ∅ := by
    show _ ∈ i'.K ∧ _
    refine ⟨((gm (W.cz X' J')).2.2.1 κ).2 hkL, ?_⟩
    have : (fun b => ((W.cz X' J').lw b).cw ((W.cz X' J').inc κ)) = κ :=
      funext fun b => (gm (W.cz X' J')).2.1 κ b
    rw [this]
    simp only [UnitaryVanishing.AllPlacesAboveLSetting.LocalLevelStabiliser, UnitaryVanishing.LatticeChainStabiliser, Subgroup.mem_inf, Subgroup.mem_pi, Subgroup.mem_iInf]
    exact ⟨fun b _ => hkL b, fun x hx => False.elim hx⟩
  obtain ⟨p₁, hp₁⟩ := rk.act _ W.b.D Ω (s.comp W.b.s₀) p₀ ((W.cz X J).inc κ) hu
  have hof₁ : (W.cz X' J').cx.IsPointOfTowerPoint s p₁ y' := of_move (c := W.cz X' J') xp s hs hp₀ hinc' hp₁
  have hδ := comm_inc (c := W.cz X J) h.comm κ
  have hke : Commute k ((W.cz X J).inc κ) := by
    have := (hkc κ).mul_left (Commute.refl ((W.cz X J).inc κ))
    rwa [inv_mul_cancel_right] at this
  have hr : Rel (δ * (k * ((W.cz X J).inc κ)⁻¹)) p₁ q := by
    have := rc.2.1 _ _ _ _ _ (rc.2.1 _ _ _ _ _ (rc.2.2.1 _ _ _ hp₁) hq₀) hkq
    rwa [← hδ.inv_right.eq, mul_assoc, ← hke.inv_right.eq] at this
  have he : k * ((W.cz X J).inc κ)⁻¹ ∈ i.K := mul_mem hk (inv_mem hinc)
  refine ⟨p₁, hof₁, fun x hx => ?_⟩
  obtain ⟨qx, hqx⟩ := hq.2 x hx
  have hx2 : 1 ≤ x.2 ∧ x.2 < 2 * Rank.r := hS hx
  have hT := ((gm (W.cz X J)).1 x.1 x.2 (by omega)).1
  obtain ⟨p₁x, hp₁x⟩ := rk.act _ W.b.D Ω (s.comp W.b.s₀) p₁ ((W.lw x.1).inc ((W.cz X J).dl x.1 x.2)) hu
  have cp' := rk.cjPts (W.cz X' J').cx (W.w x.1) _ ((W.cz X' J').SubgroupSchemeAtPlace x.1 x.2) W.E (W.v x.1) (W.lw x.1) Ω s
    (by omega) (Nat.sub_le _ _) hs _ hT
  have cp := rk.cjPts (W.cz X J).cx (W.w x.1) _ ((W.cz X J).SubgroupSchemeAtPlace x.1 x.2) W.E (W.v x.1) (W.lw x.1) Ω s
    (by omega) (Nat.sub_le _ _) hs _ hT
  obtain ⟨w, hw, -⟩ := cp'.1 p₁ p₁x hp₁x
  have hw2 : w ≫ ((W.cz X' J').SubgroupSchemeAtPlace x.1 x.2).c₂ = y' := of_uniq (c := W.cz X' J') xp s hs rk.relCalc (cp'.2.1 w p₁ p₁x hw).1 hof₁
  obtain ⟨r, hr1⟩ := rk.act _ W.b.D Ω (s.comp W.b.s₀) p₁ δ hu
  obtain ⟨rx, hrx⟩ := rk.act _ W.b.D Ω (s.comp W.b.s₀) p₁x δ hu
  have hwm := hm x hx Ω s hs _ hT w p₁ p₁x r rx hw hr1 hrx
  have hrq : Rel (k * ((W.cz X J).inc κ)⁻¹) r q := by
    have := rc.2.1 _ _ _ _ _ (rc.2.2.1 _ _ _ hr1) hr
    rwa [inv_mul_cancel_left] at this
  have hcx : Commute (k * ((W.cz X J).inc κ)⁻¹) ((W.lw x.1).inc ((W.cz X J).dl x.1 x.2)) := by
    have := hkc (@Pi.mulSingle _ _ _ (W.cz X J).dι x.1 ((W.cz X J).dl x.1 x.2))
    rwa [(W.cz X J).inc_one] at this
  have heq : w ≫ mJ x hx = zx x hx := (cp.2.2.2.2 _ hT _ _ r rx q qx hwm hqx).2
    ⟨_, he, hrq, by rw [mul_assoc, hcx.eq, inv_mul_cancel_left]; exact he⟩
  have : w = z' x hx := (hpb x hx).hom_ext (by rw [heq, h2]) (by rw [hw2, h1])
  exact ⟨p₁x, this ▸ hw⟩

end IwahoriModel.LevelSchemeHeckePoints
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel
open IwahoriModel.SG (InfiniteLevelPoint Rel Lev)
open UnitaryVanishing (AllPlacesAboveLSetting StdAt LevelModelGeometricPoints LocalGroupProperties SIw FlagLevelScheme)
open _root_.UnitaryShimuraModels (Sp spm SmallScheme₄)
namespace LevelSchemeHeckePoints

theorem gen_pts {C : SmallScheme₄} {R : Type} [CommRing R] [IsDomain R] (f : C ⟶ Sp R) [Flat f] (t : C) :
    ∃ t' : C, t' ⤳ t ∧ (f t').asIdeal = ⊥ := by
  let g : Sp R := ⟨⊥, Ideal.isPrime_bot⟩
  have hg : g ⤳ f t := (PrimeSpectrum.le_iff_specializes _ _).1 bot_le
  obtain ⟨x', hx', he⟩ := Flat.generalizingMap f hg
  exact ⟨x', hx', by rw [he]⟩

end LevelSchemeHeckePoints
open LevelSchemeHeckePoints in
theorem levelScheme_hecke_compatible (rk : UnitaryVanishing.ModuliProblemHypotheses) (xp : LevelModelGeometricPoints) (gm : LocalGroupProperties) (cj : HeckeCorrCompatPrimeToL) : LevelSchemeHeckeCompatible := by
  intro pc ι _ Φ W i i' X X' J J' S Y Y' δ a hS h
  have := h.fin; have := h.et
  choose mJ hpb hm using fun x (hx : x ∈ S) => exists_correspondence_pullback_map (J := J) (J' := J') cj h x (hS hx)
  have hf : a ≫ X.S.f = X'.S.f := h.hk.1
  have : Flat Y'.toXL₀.f := Y'.flat
  obtain ⟨m, hmπ, hmpr⟩ := Y.lift Y'.C (Y'.π ≫ a) (fun x hx => Y'.pr x hx ≫ mJ x hx) Y'.red
    (fun t => by
      obtain ⟨t', h1, h2⟩ := gen_pts Y'.toXL₀.f t
      exact ⟨t', h1, by rw [Category.assoc, hf]; exact h2⟩)
    (fun x hx => by rw [Category.assoc, (hpb x hx).w, ← Category.assoc, Y'.ov x hx])
    (fun Ω _ _ _ s t hs ht => by
      obtain ⟨p, hp⟩ := Y'.surj Ω s t hs (by simp only [Category.assoc, hf] at ht; exact ht)
      obtain ⟨q, hq⟩ := rk.act _ W.b.D Ω (s.comp W.b.s₀) p δ (isUnit_dis_field (W.cz X J) s)
      have := stdAt_heckeMap rk s hs gm h hS mJ hm hp hq
      exact ⟨q, by simpa only [Category.assoc] using this⟩)
  have : Flat Y.toXL₀.f := Y.flat
  have : IsReduced Y.C := Y.red
  have : IsProper Y.π := Y.isProperProj
  have : SmoothOfRelativeDimension (Rank.r ^ 2 * Fintype.card ι) (W.cz X J).S.f := X.sm
  have : Smooth (W.cz X J).S.f := SmoothOfRelativeDimension.smooth (Rank.r ^ 2 * Fintype.card ι) _
  have : LocallyOfFiniteType (W.cz X J).S.f := inferInstance
  have : LocallyOfFiniteType Y.toXL₀.f := inferInstance
  have : IsLocallyNoetherian Y.C := LocallyOfFiniteType.isLocallyNoetherian Y.toXL₀.f
  have : IsReduced (pullback Y.π a) := isReduced_of_etale (pullback.fst Y.π a)
  choose zP hz1 hz2 using fun x (hx : x ∈ S) =>
    (⟨(hpb x hx).lift (pullback.fst Y.π a ≫ Y.pr x hx) (pullback.snd Y.π a)
      (by rw [Category.assoc, Y.ov x hx, pullback.condition]), (hpb x hx).lift_fst _ _ _,
      (hpb x hx).lift_snd _ _ _⟩ : ∃ z, z ≫ mJ x hx = pullback.fst Y.π a ≫ Y.pr x hx ∧
        z ≫ ((W.cz X' J').SubgroupSchemeAtPlace x.1 x.2).c₂ = pullback.snd Y.π a)
  obtain ⟨n, hnπ, hnpr⟩ := Y'.lift (pullback Y.π a) (pullback.snd Y.π a) zP inferInstance
    (fun t => by
      obtain ⟨t', h1, h2⟩ := gen_pts (pullback.fst Y.π a ≫ Y.toXL₀.f) t
      refine ⟨t', h1, ?_⟩
      have e : pullback.snd Y.π a ≫ X'.S.f = pullback.fst Y.π a ≫ Y.toXL₀.f := by
        rw [← hf, ← Category.assoc, ← pullback.condition, Category.assoc]
      rw [e]; exact h2)
    hz2
    (fun Ω _ _ _ s t hs ht => by
      have ht' : (t ≫ pullback.fst Y.π a) ≫ Y.toXL₀.f = spm s := by
        show (t ≫ pullback.fst Y.π a) ≫ Y.π ≫ X.S.f = spm s
        simp only [Category.assoc]; rw [pullback.condition_assoc, hf]; exact ht
      obtain ⟨q, hq⟩ := Y.surj Ω s (t ≫ pullback.fst Y.π a) hs ht'
      have hq' : StdAt (W.cz X J) S s ((t ≫ pullback.snd Y.π a) ≫ a)
          (fun x hx => (t ≫ pullback.fst Y.π a) ≫ Y.pr x hx) q := by
        have e : (t ≫ pullback.snd Y.π a) ≫ a = (t ≫ pullback.fst Y.π a) ≫ Y.π := by
          simp only [Category.assoc, pullback.condition]
        rw [e]; exact hq
      exact std_back rk xp gm h hS mJ hm hpb s hs (t ≫ pullback.snd Y.π a)
        (by simpa only [Category.assoc] using ht) _ (fun x hx => t ≫ zP x hx)
        (fun x hx => by rw [Category.assoc, hz2]) (fun x hx => by rw [Category.assoc, hz1, Category.assoc]) hq')
  let m' : Y'.C ⟶ pullback Y.π a := pullback.lift m Y'.π hmπ
  have e1 : m' ≫ n = 𝟙 _ := by
    apply Y'.ext
    · rw [Category.assoc, hnπ, pullback.lift_snd, Category.id_comp]
    · intro x hx
      rw [Category.assoc, hnpr, Category.id_comp]
      apply (hpb x hx).hom_ext
      · rw [Category.assoc, hz1, pullback.lift_fst_assoc, hmpr]
      · rw [Category.assoc, hz2, pullback.lift_snd, Y'.ov]
  have e2 : n ≫ m' = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply Y.ext
      · rw [Category.assoc, hmπ, ← Category.assoc, hnπ, pullback.condition]
      · intro x hx
        rw [Category.assoc, hmpr, ← Category.assoc, hnpr, hz1]
    · rw [Category.assoc, pullback.lift_snd, hnπ, Category.id_comp]
  refine ⟨m, IsPullback.of_iso_pullback ⟨hmπ⟩ ⟨m', n, e1, e2⟩ (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _), ?_⟩
  intro Ω _ _ _ s z q q' hs hL hr
  have := stdAt_heckeMap rk s hs gm h hS mJ hm hL hr
  show StdAt _ S s ((z ≫ m) ≫ Y.π) (fun x hx => (z ≫ m) ≫ Y.pr x hx) q'
  simp only [Category.assoc, hmπ, hmpr]
  simpa only [Category.assoc] using this

end IwahoriModel
end
end

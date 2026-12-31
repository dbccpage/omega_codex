import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.Statement
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChangeLemmas
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
open _root_.MiddleDegreeVanishing (GenericallyEtaleCorrespondence)
open _root_.MiddleDegreeVanishing.HeckeCorrespondence (ClosedPointsClosure)
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG
namespace LocalCorrespondenceGeometry
instance (c : Cy) : IsAlgClosed c.κ := c.tr.cl'
variable {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E}
theorem gd0 (hJ : HeckeCorrespondenceExists) (hC : HeckeCorrIntegralPoints) (hR : ReductionSystemExists) (c : Cy) (w : c.D.I) (lw : PELLocalDataAtPlace c.D c.L w v) :
    Nonempty (GD₀ c w v) := by
  let J : ∀ j, 1 ≤ j → j ≤ 2 * Rank.r → HeckeCorrespondenceScheme c.toCx w j := fun j _ h => (hJ c.toCx w j h).some
  have h : ∀ j h₁ h₂, ∃ T : GenericallyEtaleCorrespondence c.A, IsBaseChangeHeckeCorr (J j h₁ h₂) T := fun j h₁ h₂ => (hC c w j _ E v lw h₁ h₂).1
  choose T hT using h
  classical
  exact ⟨⟨lw, J, fun j => if h : 1 ≤ j ∧ j ≤ 2 * Rank.r then T j h.1 h.2 else T 1 le_rfl (by have := Rank.pos; omega),
    fun j h₁ h₂ => by simp only [dif_pos (And.intro h₁ h₂)]; exact hT j h₁ h₂, (hR c w E v lw).some⟩⟩
def geo (sm : StrMem) (ga : HeckeLiftsAndCounts) (gb : OrdinaryReductionAndStrata) (gf : FrobeniusOnClosedPoints) (rw' : ReductionSystemSubspaces) {c : Cy} {w : c.D.I} (G : PlaceGeometricData c w v)
    (hκ : (c.L.l : c.κ) = 0) (m : ℕ) (hm : m + 1 = c.dm) (hY : EtaleCohomologyTheory.TrLe c.A.fs (c.clo (c.NonOrdinaryStratum w)) m) : Geo c.A v where
  P := G.R.P
  act := G.R.act
  act_one := G.R.act_one
  act_mul := G.R.act_mul
  pt := G.R.pt
  pt_K := (ga c w E v G.toGD₀).1
  red_surj := (ga c w E v G.toGD₀).2.2.1
  T := G.T
  cnt j h₁ h₂ := ((ga c w E v G.toGD₀).2.2.2 j h₁ h₂).1
  Y := c.clo (c.NonOrdinaryStratum w)
  clY := isClosed_closure
  dimY := ⟨m, by omega, hY⟩
  W₁ := G.R.sys.W₁
  W₂ := G.R.sys.W₂
  W₁_act p δ := ((rw' _ _ c.L _ c.κ E v w _ G.R.sys hκ G.lw.deg c.ht p).1 δ).1
  W₂_act p δ := ((rw' _ _ c.L _ c.κ E v w _ G.R.sys hκ G.lw.deg c.ht p).1 δ).2
  W_ord p h := (rw' _ _ c.L _ c.κ E v w _ G.R.sys hκ G.lw.deg c.ht p).2.2.2.2.1
    (not_not.1 fun h' => h (((sm c w).2.2.2 _ _ (G.R.holds_at_field p)).2.2.1.2 h'))
  W_non p h := (rw' _ _ c.L _ c.κ E v w _ G.R.sys hκ G.lw.deg c.ht p).2.2.2.2.2
    (((sm c w).2.2.2 _ _ (G.R.holds_at_field p)).2.2.1.1 h)
  red_eq := (gb c w E v G.toGD₀).1
  fin := (gb c w E v G.toGD₀).2.1
  F := G.Φ.F
  F_over := G.Φ.ov
  F_rel := (gf c w E v G).1
  F_ord := (gf c w E v G).2.1
  S := G.S
  S_over₂ := G.S_over₂
  S_rel := G.S_rel
  FS := (gf c w E v G).2.2.2.2.2
end LocalCorrespondenceGeometry
open LocalCorrespondenceGeometry in
theorem corLoc_of (hJ : HeckeCorrespondenceExists) (hC : HeckeCorrIntegralPoints) (hR : ReductionSystemExists) (sm : StrMem) (ga : HeckeLiftsAndCounts) (gb : OrdinaryReductionAndStrata) (gd : FrobeniusCentralElementExist) (gf : FrobeniusOnClosedPoints)
    (rw' : ReductionSystemSubspaces) (oc : OrdinaryCMPoints₂) (cp : ClosedPointsClosure) : CorLoc := by
  intro c ι _ w E _ _ v lw hdm hw hd
  have hκ : (c.L.l : c.κ) = 0 := by
    have := (residue_eq_zero_iff _).2 (map_nonunit c.r _ c.ov.1)
    simpa using this
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = c.dm := ⟨c.dm - 1, by omega⟩
  have hc : Fintype.card c.D.I * Rank.r = c.D.g := by rw [c.D.cardI, mul_comm]; exact c.D.rk
  have hI : 0 < Fintype.card c.D.I := Nat.pos_of_ne_zero fun h => by
    have := c.D.g_pos; rw [← hc, h] at this; simp at this
  have hall : ∀ (x : c.A.Pts) u, c.AtK x u → ((∀ w', c.L.IsOrdinaryAtPlace₂ w' (toAbelianSchemeWithAction u)) ↔
      Nat.card {y : u.X.P c.κ // c.L.l • y = 0} = c.L.l ^ c.D.g) := fun x u h =>
    (oc _ _ c.L _ c.κ hκ (toAbelianSchemeWithAction u) ((sm c (w := c.D.cI (Classical.choice (Fintype.card_pos_iff.1 hI)))).2.2.2 x u h).2.1 hc).1
  have : SmoothOfRelativeDimension (m + 1) c.A.fs := by
    rw [show m + 1 = c.dm by omega]
    have := smoothOfRelativeDimension_isStableUnderBaseChange (n := c.dm)
    exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension c.dm) c.A.sqs c.A.sm
  have : Smooth c.A.fs := SmoothOfRelativeDimension.smooth (m + 1) _
  have : QuasiCompact c.A.f := by
    have := c.A.qs.qc; exact (quasiCompact_iff_compactSpace _).2 this
  have : QuasiCompact c.A.fs := MorphismProperty.of_isPullback (P := @QuasiCompact) c.A.sqs inferInstance
  have hY : ∀ w', OrdDense c w' ∧ EtaleCohomologyTheory.TrLe c.A.fs (c.clo (c.NonOrdinaryStratum w')) m := fun w' => by
    obtain ⟨h1, h2⟩ := (cp c.κ _ c.A.fs).2.2.2.2 m (c.clo (c.NonOrdinaryStratum w')) isClosed_closure fun U hU hne hs => by
      obtain ⟨x, u, hx, hu, hn⟩ := hd U hU hne
      exact ((sm c w').2.2.2 x u hu).2.2.1.1 (hs hx) ((hall x u hu).2 hn w')
    refine ⟨?_, h2⟩
    have h3 := (cp c.κ _ c.A.fs).2.2.1 _ isClosed_closure h1
    refine h3.mono (Set.image_mono fun x hx hx' => ?_)
    exact (hx : x.pt ∉ c.clo (c.NonOrdinaryStratum w')) (subset_closure ⟨x, hx', rfl⟩)
  have hG : ∀ a, Nonempty (PlaceGeometricData c (w a) (v a)) := fun a => by
    obtain ⟨G₀⟩ := gd0 hJ hC hR c (w a) (lw a)
    obtain ⟨G, -⟩ := gd c _ E _ G₀ (hY _).1
    exact ⟨G⟩
  let G := fun a => (hG a).some
  refine ⟨fun a => geo sm ga gb gf rw' (G a) hκ m hm (hY _).2, ?_, ?_, ?_⟩
  · intro a a' j h₁ h₂ x' x h
    exact ((gb c _ E _ (G a).toGD₀).2.2.1 (w a') j h₁ h₂ x' x h).1
  · intro x u hu
    rw [Ne, ← hall x u hu, Set.mem_iUnion]
    constructor
    · rintro ⟨a, ha⟩ h
      exact ((sm c (w a)).2.2.2 x u hu).2.2.1.1 ha (h _)
    · intro h
      obtain ⟨w', hw'⟩ := not_forall.1 h
      obtain ⟨a, rfl | rfl⟩ := hw w'
      · exact ⟨a, ((sm c (w a)).2.2.2 x u hu).2.2.1.2 hw'⟩
      · exact ⟨a, ((sm c (w a)).2.2.2 x u hu).2.2.1.2 fun h' => hw' (((sm c (w a)).2.2.2 x u hu).2.2.2.2.2.1 h')⟩
  · exact fun a j h₁ h₂ => ⟨(G a).J j h₁ h₂, (G a).hT j h₁ h₂⟩
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom orderActionOnPoints)
open _root_.UnitaryShimuraModels.AbS
namespace CorrespondenceLocalIsogeny
variable {O : Type} [CommRing O] {R : Type} [CommRing R] {g : ℕ}

theorem pt_mul {X : AbS R g} (i : O →+* End X) (a b : O) {S : SmallScheme₄} {t : S ⟶ Sp R} (x : X.Pt t) :
    orderActionOnPoints i (a * b) x = orderActionOnPoints i a (orderActionOnPoints i b x) := by
  simp only [orderActionOnPoints]
  rw [show End.h (i (a * b)) = Hom.comp (End.h (i a)) (End.h (i b)) by rw [map_mul]; rfl, Hom.comp_app]
theorem pt_add {X : AbS R g} (i : O →+* End X) (a b : O) {S : SmallScheme₄} {t : S ⟶ Sp R} (x : X.Pt t) :
    orderActionOnPoints i (a + b) x = orderActionOnPoints i a x + orderActionOnPoints i b x := by
  simp only [orderActionOnPoints]
  rw [show End.h (i (a + b)) = End.h (i a) + End.h (i b) by rw [map_add]; rfl, Hom.add_app]
theorem pt_one {X : AbS R g} (i : O →+* End X) {S : SmallScheme₄} {t : S ⟶ Sp R} (x : X.Pt t) : orderActionOnPoints i 1 x = x := by
  simp only [orderActionOnPoints]
  rw [show End.h (i 1) = Hom.id X by rw [map_one]; rfl]
  exact Subtype.ext (Category.comp_id _)
theorem pt_nat {X : AbS R g} (i : O →+* End X) (n : ℕ) {S : SmallScheme₄} {t : S ⟶ Sp R} (x : X.Pt t) :
    orderActionOnPoints i (n : O) x = n • x := by
  induction n with
  | zero =>
    have : (((0 : ℕ) : O)) = 0 := Nat.cast_zero
    rw [this, zero_nsmul]; simp only [orderActionOnPoints]
    rw [show End.h (i 0) = 0 by rw [map_zero]; rfl]
    exact Hom.app_zero _ _
  | succ n ih => rw [Nat.cast_succ, pt_add, pt_one, ih, succ_nsmul]

theorem exists_pow (a : O) (n : ℕ) : ∃ q, (1 - a) ^ n = 1 - a * q := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨q + 1 - a * q, by rw [pow_succ, hq]; ring⟩

variable [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents O W)

theorem act_e_zero {X : AbelianSchemeWithAction O R g} {u w : W} (h : u ≠ w) {S : SmallScheme₄} {t : S ⟶ Sp R} (x : X.X.Pt t)
    (hl : L.l • x = 0) {n : ℕ} (hn : orderActionOnPoints X.i ((1 - L.e u) ^ n) x = 0) : orderActionOnPoints X.i (L.e w) x = 0 := by
  obtain ⟨q, hq⟩ := exists_pow (L.e u) n
  obtain ⟨b, hb⟩ := L.e_orth u w h
  have h1 : x = orderActionOnPoints X.i (L.e u * q) x := by
    have := pt_add X.i (1 - L.e u * q) (L.e u * q) x
    rw [sub_add_cancel, pt_one, ← hq, hn, zero_add] at this
    exact this
  rw [h1, ← pt_mul, show L.e w * (L.e u * q) = (b * q) * (L.l : O) by
    linear_combination q * (mul_comm (L.e w) (L.e u)).trans hb, pt_mul, pt_nat, hl]
  exact map_zero _

variable [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [IsNoetherianRing R]

theorem divides_at_place_of_ne (K : LocalIsogenyCalculus) {X Y : AbelianSchemeWithAction O R g} {f : Hom X.X Y.X} (c : _root_.UnitaryShimuraModels.Cl.Pic X.X.A)
    (lin : IsOrderLinearHom X.i Y.i f) {w u : W} (h : u ≠ w)
    (k : Kills (L.l • Hom.id X.X) (Hom.comp f (End.h (X.i (1 - L.e w))))) : L.DividesAtPlace u (L.mul X 1) f := by
  have at1 := (K.atPlace₃ O W L g R u X X X c c c).1 1
  have q := ((K.atPlace₃ O W L g R u X X X c c c).2 1 _ at1).1
  refine (((K.dv O W L g R).2.2.2.2.2 u X X Y (L.mul X 1) f q lin).1).2 ?_
  rintro T _ _ x ⟨hx, hp⟩
  refine ⟨?_, hp⟩
  obtain ⟨n, -, hn⟩ := hp
  have hl : L.l • x = 0 := by simpa using hx
  have hz := act_e_zero L h x hl hn
  have h2 := pt_add X.i (1 - L.e w) (L.e w) x
  rw [sub_add_cancel, pt_one, hz, add_zero] at h2
  have h3 := k T x (by simpa using hl)
  rw [Hom.comp_app] at h3
  rw [h2]; exact h3

theorem atPlace_and_divides_of_kills (K : LocalIsogenyCalculus) {X Y : AbelianSchemeWithAction O R g} {c : _root_.UnitaryShimuraModels.Cl.Pic X.X.A} {c' : _root_.UnitaryShimuraModels.Cl.Pic Y.X.A} {t : ℕ}
    (ht : ¬ L.l ∣ t) (pX : IsPol X c t) (pY : IsPol Y c' t) {f : Hom X.X Y.X} (lin : IsOrderLinearHom X.i Y.i f)
    (mult : Mult c c' f (L.l ^ 2)) {ψ : Hom Y.X X.X} (hψ : Hom.comp ψ f = L.mul X 2) (w : W)
    (k : Kills (L.l • Hom.id X.X) (Hom.comp f (End.h (X.i (1 - L.e w))))) :
    L.AtW w 1 c c' f ∧ L.DividesAtPlace (L.c w) (L.mul X 1) f ∧ L.DividesAtPlace w f (L.mul X 1) := by
  have at1 := fun u => (K.atPlace₃ O W L g R u X X X c c c).1 1
  have hm : Hom.comp (L.mul X 1) (L.mul X 1) = L.mul X 2 := by
    simp only [SplitPlaceIdempotents.mul, Hom.comp_nsmul_id, smul_smul, ← pow_add]
  have fw : ∀ u, L.DividesAtPlace u (L.mul X 1) f ↔ L.DividesAtPlace (L.c u) f (L.mul X 1) := fun u =>
    ((K.fw O W L g R u 2 t X X Y c c c' (L.mul X 1) f ht pX pY).1 (L.mul X 1) ψ (at1 u).lin lin hm hψ
      (at1 u).mult mult).1
  have d1 : ∀ u, u ≠ w → L.DividesAtPlace u (L.mul X 1) f := fun u h => divides_at_place_of_ne L K c lin h k
  have d2 : ∀ u, u ≠ L.c w → L.DividesAtPlace u f (L.mul X 1) := fun u h => by
    have := (fw (L.c u)).1 (d1 _ fun e => h (by rw [← e, L.cc]))
    rwa [L.cc] at this
  exact ⟨⟨lin, ⟨ψ, hψ⟩, mult, fun u h h' => ⟨d2 u h', d1 u h⟩⟩, d1 _ (L.c_ne w), d2 _ (L.c_ne w).symm⟩

end CorrespondenceLocalIsogeny
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct
set_option linter.unusedVariables false
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence.HomDifferentials
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Lie
section
variable {R : Type} [CommRing R] {g g' g'' : ℕ} {X : AbS R g} {Y : AbS R g'} {Z : AbS R g''}
def dif (d : X.Lie) (d' : Y.Lie) (φ : Hom X Y) : d.V →ₗ[R] d'.V := (lieD_holds R g g' X Y d d' φ).choose
theorem dif_spec (d : X.Lie) (d' : Y.Lie) (φ : Hom X Y) : AbS.Lie.IsDifferentialOf d d' φ (dif d d' φ) :=
  (lieD_holds R g g' X Y d d' φ).choose_spec.1
theorem dif_eq {d : X.Lie} {d' : Y.Lie} {φ : Hom X Y} {D : d.V →ₗ[R] d'.V} (h : AbS.Lie.IsDifferentialOf d d' φ D) :
    D = dif d d' φ := (lieD_holds R g g' X Y d d' φ).choose_spec.2 D h
theorem isDifferential_comp₂ {d : X.Lie} {d' : Y.Lie} {d'' : Z.Lie} {φ : Hom X Y} {ψ : Hom Y Z} {D : d.V →ₗ[R] d'.V}
    {E : d'.V →ₗ[R] d''.V} (hD : AbS.Lie.IsDifferentialOf d d' φ D) (hE : AbS.Lie.IsDifferentialOf d' d'' ψ E) :
    AbS.Lie.IsDifferentialOf d d'' (Hom.comp ψ φ) (E ∘ₗ D) := fun T _ _ I h a v => by
  rw [Hom.comp_app, hD, hE]; rfl
theorem dif_comp (d : X.Lie) (d' : Y.Lie) (d'' : Z.Lie) (φ : Hom X Y) (ψ : Hom Y Z) :
    dif d d'' (Hom.comp ψ φ) = dif d' d'' ψ ∘ₗ dif d d' φ :=
  (dif_eq (isDifferential_comp₂ (dif_spec d d' φ) (dif_spec d' d'' ψ))).symm
theorem dif_id (d : X.Lie) : dif d d (Hom.id X) = LinearMap.id :=
  (dif_eq (D := LinearMap.id) fun T _ _ I h a v => Subtype.ext (Category.comp_id _)).symm
end
section
variable {T κ : Type} [CommRing T] [Field κ] {g g' : ℕ} {X : AbS T g} {Y : AbS T g'}
  {X' : AbS κ g} {Y' : AbS κ g'} {gX : X'.A ⟶ X.A} {gY : Y'.A ⟶ Y.A}
def Cmp (σ : T →+* κ) (gX : X'.A ⟶ X.A) (d : X.Lie) (d' : X'.Lie) (ev : d.V →+ d'.V) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra T A] [Algebra κ A], (algebraMap κ A).comp σ = algebraMap T A →
    ∀ (I : Ideal A) (h : I * I = ⊥) (a : I) (v : d.V), (d'.τ A I h (a ⊗ₜ ev v)).1 ≫ gX = (d.τ A I h (a ⊗ₜ v)).1
structure IsBaseChangeEvaluation {M N : Type} [AddCommGroup M] [Module T M] [AddCommGroup N] [Module κ N] (σ : T →+* κ)
    (ev : M →+ N) : Prop where
  smul : ∀ t m, ev (t • m) = σ t • ev m
  surj : Function.Surjective ev
  fn : ∀ ξ : M →ₗ[T] T, ∃ ξ' : N →ₗ[κ] κ, ∀ m, ξ' (ev m) = σ (ξ m)
theorem IsBaseChangeEvaluation.lift {M N : Type} [AddCommGroup M] [Module T M] [AddCommGroup N] [Module κ N] {σ : T →+* κ}
    {ev : M →+ N} (H : IsBaseChangeEvaluation σ ev) (hs : Function.Surjective σ) [Module.Finite T M] [Module.Projective T M]
    (η : N →ₗ[κ] κ) : ∃ ξ : M →ₗ[T] T, ∀ m, σ (ξ m) = η (ev m) := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' T M
  obtain ⟨s, hs'⟩ := Module.projective_lifting_property π LinearMap.id hπ
  choose t ht using fun i : Fin n => hs (η (ev (π (Pi.single i 1))))
  refine ⟨∑ i, t i • (LinearMap.proj i ∘ₗ s), fun m => ?_⟩
  have hm : m = ∑ i, s m i • π (Pi.single i 1) := by
    conv_lhs => rw [show m = π (s m) from (LinearMap.congr_fun hs' m).symm]
    rw [LinearMap.pi_apply_eq_sum_univ π (s m)]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2; ext j; simp [Pi.single_apply, eq_comm]
  conv_rhs => rw [hm]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum,
    map_mul, smul_eq_mul, H.smul, map_smul, ht]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _
theorem ex_ev (σ : T →+* κ) (hs : Function.Surjective σ) (hb : IsBC σ X X' gX) (d : X.Lie) (d' : X'.Lie) :
    ∃ ev : d.V →+ d'.V, IsBaseChangeEvaluation σ ev ∧ Cmp σ gX d d' ev := by
  let _ : Algebra T κ := σ.toAlgebra
  obtain ⟨e, he⟩ := lieBC_holds T κ g X X' gX hb d d'
  let ev : d.V →+ d'.V := AddMonoidHom.mk' (fun v => e (1 ⊗ₜ v)) fun a b => by rw [TensorProduct.tmul_add, map_add]
  have hev : ∀ v, ev v = e (1 ⊗ₜ v) := fun _ => rfl
  refine ⟨ev, ⟨fun t m => ?_, fun n => ?_, fun ξ => ?_⟩, ?_⟩
  · rw [hev, hev, ← TensorProduct.smul_tmul, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      Algebra.smul_def, mul_one]
    rfl
  · have h1 : ∀ z : κ ⊗[T] d.V, ∃ m : d.V, z = 1 ⊗ₜ m := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | add x y hx hy =>
        obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hy
        exact ⟨a + b, by rw [TensorProduct.tmul_add]⟩
      | tmul c m =>
        obtain ⟨t, rfl⟩ := hs c
        refine ⟨t • m, ?_⟩
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
        rfl
    obtain ⟨m, hm⟩ := h1 (e.symm n)
    exact ⟨m, by rw [hev, ← hm, LinearEquiv.apply_symm_apply]⟩
  · refine ⟨(TensorProduct.AlgebraTensorModule.rid T κ κ).toLinearMap ∘ₗ ξ.baseChange κ ∘ₗ e.symm.toLinearMap,
      fun m => ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hev, LinearEquiv.symm_apply_apply,
      LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def, mul_one]
    rfl
  · intro A _ _ _ hA I h a v
    have : IsScalarTower T κ A := IsScalarTower.of_algebraMap_eq' hA.symm
    exact he A I h a v
theorem dif_cmp (σ : T →+* κ) (hY : IsBC σ Y Y' gY) (φ : Hom X Y) (φ' : Hom X' Y')
    (hφ : Hom.m φ' ≫ gY = gX ≫ Hom.m φ) {d : X.Lie} {d₂ : Y.Lie} {d' : X'.Lie} {d₂' : Y'.Lie}
    {e₁ : d.V →+ d'.V} {e₂ : d₂.V →+ d₂'.V} (h₁ : Cmp σ gX d d' e₁) (h₂ : Cmp σ gY d₂ d₂' e₂)
    (v : d.V) : dif d' d₂' φ' (e₁ v) = e₂ (dif d d₂ φ v) := by
  let _ : Algebra T κ := σ.toAlgebra
  apply (TensorProduct.lid κ _).symm.injective
  apply tangentPoint_injective d₂' κ
  rw [TensorProduct.lid_symm_apply, TensorProduct.lid_symm_apply, tS_tmul_eq_tau_tmul, tS_tmul_eq_tau_tmul]
  apply UnitaryAlgebraSetting.pt_ext hY
  have hA : (algebraMap κ (Ex κ κ)).comp σ = algebraMap T (Ex κ κ) := (IsScalarTower.algebraMap_eq T κ (Ex κ κ)).symm
  have h1 := dif_spec d' d₂' φ' (Ex κ κ) (Ex.J κ κ) Ex.J_sq (Ex.jE κ κ 1) (e₁ v)
  rw [← h1, Hom.app_val, Category.assoc, hφ, ← Category.assoc, h₁ _ hA, h₂ _ hA]
  exact congrArg Subtype.val (dif_spec d d₂ φ _ _ Ex.J_sq _ v)
end
variable {O W : Type} [CommRing O] [StarRing O] [Fintype W] (L : SplitPlaceIdempotents O W)
def dE (w : W) {R : Type} [CommRing R] {g : ℕ} (X : AbelianSchemeWithAction O R g) (d : X.X.Lie) : d.V →ₗ[R] d.V :=
  dif d d (End.h (X.i (L.e w)))
section
variable {κ : Type} [Field κ] {g : ℕ}
theorem liePlaceComponent_eq_range (w : W) (X : AbelianSchemeWithAction O κ g) (d : X.X.Lie) : L.LieAlgebraPart w X d = LinearMap.range (dE L w X d) := by
  apply le_antisymm
  · exact iSup₂_le fun D hD => by rw [dif_eq hD]; exact le_rfl
  · exact le_iSup₂_of_le (dE L w X d) (dif_spec _ _ _) le_rfl
theorem tangentKernel_eq_inf_ker (w : W) (X : AbelianSchemeWithAction O κ g) (d : X.X.Lie) {Y : AbS κ g} (d' : Y.Lie) (h : Hom X.X Y) :
    L.TangentKernelAt w X d h = L.LieAlgebraPart w X d ⊓ LinearMap.ker (dif d d' h) := by
  unfold SplitPlaceIdempotents.TangentKernelAt
  congr 1
  apply le_antisymm
  · exact iInf_le_of_le d' (iInf_le_of_le _ (iInf_le_of_le (dif_spec d d' h) le_rfl))
  · refine le_iInf fun d'' => le_iInf fun D => le_iInf fun hD => ?_
    rw [dif_eq hD]
    intro v hv
    have h1 : dif d d'' h = dif d' d'' (Hom.id Y) ∘ₗ dif d d' h := by
      rw [← dif_comp]; congr 1
    rw [LinearMap.mem_ker, h1, LinearMap.comp_apply, LinearMap.mem_ker.1 hv, map_zero]
theorem tangentKernel_eq_liePlaceComponent_iff (w : W) (X : AbelianSchemeWithAction O κ g) (d : X.X.Lie) {Y : AbS κ g} (d' : Y.Lie) (h : Hom X.X Y) :
    L.TangentKernelAt w X d h = L.LieAlgebraPart w X d ↔ ∀ v, dif d d' h (dE L w X d v) = 0 := by
  rw [tangentKernel_eq_inf_ker L w X d d' h, inf_eq_left, liePlaceComponent_eq_range]
  exact ⟨fun H v => H ⟨v, rfl⟩, fun H _ ⟨v, e⟩ => e ▸ H v⟩
theorem tangentKernel_eq_bot_iff (w : W) (X : AbelianSchemeWithAction O κ g) (d : X.X.Lie) {Y : AbS κ g} (d' : Y.Lie) (h : Hom X.X Y) :
    L.TangentKernelAt w X d h = ⊥ ↔ ∀ v, dif d d' h (dE L w X d v) = 0 → dE L w X d v = 0 := by
  rw [tangentKernel_eq_inf_ker L w X d d' h, liePlaceComponent_eq_range, Submodule.eq_bot_iff]
  refine ⟨fun H v hv => H _ ⟨⟨v, rfl⟩, hv⟩, fun H x ⟨⟨v, e⟩, hx⟩ => ?_⟩
  subst e
  exact H v hx
end
structure ClosedPointLieData {T κ : Type} [CommRing T] [Field κ] {g : ℕ} (σ : T →+* κ) {M M' : Type} [AddCommGroup M] [Module T M]
    [AddCommGroup M'] [Module T M'] (D₁ : M' →ₗ[T] M) (E' : W → M' →ₗ[T] M') (Y : AbelianSchemeWithAction O κ g) : Type 1 where
  N : Type
  N' : Type
  [g₀ : AddCommGroup N]
  [g₁ : AddCommGroup N']
  [m₀ : Module κ N]
  [m₁ : Module κ N']
  ev : M →+ N
  ev' : M' →+ N'
  h₀ : IsBaseChangeEvaluation σ ev
  h₁ : IsBaseChangeEvaluation σ ev'
  B₁ : N' →ₗ[κ] N
  F' : W → N' →ₗ[κ] N'
  c₁ : ∀ v, B₁ (ev' v) = ev (D₁ v)
  cF' : ∀ w v, F' w (ev' v) = ev' (E' w v)
  rk' : ∀ w, Module.finrank κ (LinearMap.range (F' w)) = Rank.r
  ord : ∀ w, L.IsOrdinaryAtPlace₂ w Y ↔ ∀ v, B₁ (F' w v) = 0 → F' w v = 0
attribute [instance] ClosedPointLieData.g₀ ClosedPointLieData.g₁ ClosedPointLieData.m₀ ClosedPointLieData.m₁
variable [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O]
theorem differential_comm_idempotent {R : Type} [CommRing R] {g : ℕ} {X Y : AbelianSchemeWithAction O R g} (d : X.X.Lie) (d' : Y.X.Lie) (f : Hom X.X Y.X)
    (hf : IsOrderLinearHom X.i Y.i f) (w : W) (v : d.V) : dif d d' f (dE L w X d v) = dE L w Y d' (dif d d' f v) := by
  have h := congrArg (dif d d') (hf (L.e w))
  rw [dif_comp d d d', dif_comp d d' d'] at h
  exact LinearMap.congr_fun h v
theorem nonempty_fibreData_of_isActionBaseChange (hK : LocalIsogenyCalculus) (hR : RkCalc) (hN : NilCalc) {T κ : Type} [CommRing T] [IsNoetherianRing T] [Field κ] [IsAlgClosed κ]
    {g : ℕ} (hT : (L.l : T) = 0) (σ : T →+* κ) (hs : Function.Surjective σ) {X X' : AbelianSchemeWithAction O T g} (τ₁ : L.FrobeniusTwistData₃ 1 X X')
    (d : X.X.Lie) (d' : X'.X.Lie) (Y : AbelianSchemeWithAction O κ g) (a : Y.X.A ⟶ X.X.A) (hY : IsActionBaseChange σ X Y a) (hRk : L.HasHeightAndDimension Y) :
    Nonempty (ClosedPointLieData L σ (dif d' d τ₁.V) (fun w => dE L w X' d') Y) := by
  have hl : (L.l : κ) = 0 := by rw [← map_natCast σ, hT, map_zero]
  obtain ⟨X₁, ⟨t₁⟩⟩ := (hK.tw O W L g κ hl).1 1 Y
  have hb := hK.bc O W L g T κ σ
  obtain ⟨Y₁, b₁, hb₁⟩ := hb.1 X'
  obtain ⟨e₁, he₁, -, -, hV₁⟩ := (hb.2 X X' X Y Y₁ Y a b₁ a hY hb₁ hY).2.1 hT 1 τ₁ X₁ t₁
  have q₁ := (hK.tw O W L g κ hl).2.2 1 Y X₁ t₁
  have hRk₁ : L.HasHeightAndDimension X₁ := ((hR O W L g κ hl Y).2 hRk).1 X₁ t₁.F q₁.1
  obtain ⟨f₀⟩ := (lieEx_holds κ g Y.X).1
  obtain ⟨f₁⟩ := (lieEx_holds κ g X₁.X).1
  obtain ⟨v₀, i₀, j₀⟩ := ex_ev σ hs hY.bc d f₀
  obtain ⟨v₁, i₁, j₁⟩ := ex_ev σ hs he₁.bc d' f₁
  have rkk : ∀ w, Module.finrank κ (LinearMap.range (dE L w X₁ f₁)) = Rank.r := by
    intro w
    rw [← liePlaceComponent_eq_range]
    exact ((hR O W L g κ hl X₁).1 f₁ fun w => (hRk₁ w).1).2 hRk₁ w
  have n₀ := fun w => hN O W L g κ hl w Y hRk
  refine ⟨{ N := f₀.V, N' := f₁.V, ev := v₀, ev' := v₁, h₀ := i₀, h₁ := i₁, B₁ := dif f₁ f₀ t₁.V,
            F' := fun w => dE L w X₁ f₁, c₁ := dif_cmp σ hY.bc _ _ hV₁ j₁ j₀,
            cF' := fun w => dif_cmp σ he₁.bc _ _ (he₁.lin _) j₁ j₁, rk' := rkk, ord := fun w => ?_ }⟩
  rw [((n₀ w).2.1 X₁ t₁ f₁).2.1, tangentKernel_eq_bot_iff L w X₁ f₁ f₀]
end IwahoriModel.IsogenyCorrespondence.HomDifferentials
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct
set_option linter.unusedVariables false
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence.StrataDeterminantEquations
open _root_.IwahoriModel.IsogenyCorrespondence.HomDifferentials
def dt {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] (ξ : Fin Rank.r → M →ₗ[A] A) (a : Fin Rank.r → M) : A :=
  (Matrix.of fun i j => ξ i (a j)).det
section
variable {κ N N' : Type} [Field κ] [AddCommGroup N] [Module κ N] [AddCommGroup N'] [Module κ N']
theorem ex_fn {v : N} (hv : v ≠ 0) : ∃ η : N →ₗ[κ] κ, η v ≠ 0 := by
  by_contra h
  exact hv ((Module.forall_dual_apply_eq_zero_iff κ v).1 fun f => by_contra fun e => h ⟨f, e⟩)
theorem linearIndependent_of_dt_ne_zero {ξ : Fin Rank.r → N →ₗ[κ] κ} {a : Fin Rank.r → N} (h : dt ξ a ≠ 0) : LinearIndependent κ a := by
  rw [Fintype.linearIndependent_iff]
  intro c e
  have hm : (Matrix.of fun i j => ξ i (a j)).mulVec c = 0 := by
    ext i
    have := congrArg (ξ i) e
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero h hm)
theorem exists_dual_det_ne_zero {a : Fin Rank.r → N} (h : LinearIndependent κ a) : ∃ ξ : Fin Rank.r → N →ₗ[κ] κ, dt ξ a ≠ 0 := by
  let φ : (Fin Rank.r → κ) →ₗ[κ] N := Fintype.linearCombination κ a
  have hφ : LinearMap.ker φ = ⊥ := LinearMap.ker_eq_bot'.2 fun c e =>
    funext (Fintype.linearIndependent_iff.1 h c (by simpa [φ, Fintype.linearCombination_apply] using e))
  obtain ⟨g, hg⟩ := φ.exists_leftInverse_of_injective hφ
  have ga : ∀ j, g (a j) = Pi.single j 1 := fun j => by
    have := LinearMap.congr_fun hg (Pi.single j 1)
    simpa [φ, Fintype.linearCombination_apply_single] using this
  refine ⟨fun i => LinearMap.proj i ∘ₗ g, ?_⟩
  have e : (Matrix.of fun i j => (LinearMap.proj i ∘ₗ g : N →ₗ[κ] κ) (a j)) = 1 := by
    ext i j
    simp [ga, Matrix.one_apply, Pi.single_apply]
  rw [dt, e, Matrix.det_one]
  exact one_ne_zero
theorem ex_fam (F : N →ₗ[κ] N) (hr : Module.finrank κ (LinearMap.range F) = Rank.r) :
    ∃ a : Fin Rank.r → N, LinearIndependent κ fun i => F (a i) := by
  have := Module.finite_of_finrank_pos (R := κ) (M := LinearMap.range F) (by have := Rank.pos; omega)
  let bs := Module.finBasisOfFinrankEq κ (LinearMap.range F) hr
  choose a ha using fun i => (bs i).2
  refine ⟨a, ?_⟩
  have h := bs.linearIndependent.map' (LinearMap.range F).subtype (Submodule.ker_subtype _)
  have e : (fun i => F (a i)) = (LinearMap.range F).subtype ∘ bs := funext fun i => by simp [ha]
  rwa [e]
theorem ord_of_ind {B : N' →ₗ[κ] N} {F : N' →ₗ[κ] N'} (hr : Module.finrank κ (LinearMap.range F) = Rank.r)
    {a : Fin Rank.r → N'} (h : LinearIndependent κ fun i => B (F (a i))) (v : N') (hv : B (F v) = 0) : F v = 0 := by
  have := Module.finite_of_finrank_pos (R := κ) (M := LinearMap.range F) (by have := Rank.pos; omega)
  have li : LinearIndependent κ fun i => F (a i) := LinearIndependent.of_comp B h
  have lb : LinearIndependent κ fun i => (⟨F (a i), a i, rfl⟩ : LinearMap.range F) :=
    LinearIndependent.of_comp (LinearMap.range F).subtype li
  have sp := lb.span_eq_top_of_card_eq_finrank' (by simp [hr])
  have hm : (⟨F v, v, rfl⟩ : LinearMap.range F) ∈
      Submodule.span κ (Set.range fun i => (⟨F (a i), a i, rfl⟩ : LinearMap.range F)) := by rw [sp]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun κ).1 hm
  have e : F v = ∑ i, c i • F (a i) := by simpa using (congrArg Subtype.val hc).symm
  have z : ∑ i, c i • B (F (a i)) = 0 := by
    rw [← hv, e]; simp [map_sum]
  have c0 := Fintype.linearIndependent_iff.1 h c z
  rw [e]; simp [c0]
theorem ind_of_ord {B : N' →ₗ[κ] N} {F : N' →ₗ[κ] N'} {a : Fin Rank.r → N'} (H : ∀ v, B (F v) = 0 → F v = 0)
    (h : LinearIndependent κ fun i => F (a i)) : LinearIndependent κ fun i => B (F (a i)) := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro c e
  refine h c ?_
  have := H (∑ j, c j • a j) (by simpa [map_sum] using e)
  simpa [map_sum] using this
end
variable {O W : Type} [CommRing O] [StarRing O] [Fintype W] (L : SplitPlaceIdempotents O W)
  {T κ : Type} [CommRing T] [Field κ] {g : ℕ} {M M' : Type} [AddCommGroup M] [Module T M] [Module.Finite T M]
  [Module.Projective T M] [AddCommGroup M'] [Module T M'] {D₁ : M' →ₗ[T] M} {E' : W → M' →ₗ[T] M'}
theorem dualDet_semilinear_map {N : Type} [AddCommGroup N] [Module κ N] {σ : T →+* κ} {ev : M →+ N} {ξ : Fin Rank.r → M →ₗ[T] T}
    {η : Fin Rank.r → N →ₗ[κ] κ} (h : ∀ i m, η i (ev m) = σ (ξ i m)) (a : Fin Rank.r → M) :
    dt η (fun i => ev (a i)) = σ (dt ξ a) := by
  simp only [dt]
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [h]
theorem fb₁ {σ : T →+* κ} {Y : AbelianSchemeWithAction O κ g} (f : ClosedPointLieData L σ D₁ E' Y) (w : W) (m : M') :
    f.B₁ (f.F' w (f.ev' m)) = f.ev (D₁ (E' w m)) := by rw [f.cF', f.c₁]
theorem open_ord {σ₀ : T →+* κ} (hs : Function.Surjective σ₀) {Y₀ : AbelianSchemeWithAction O κ g} (f₀ : ClosedPointLieData L σ₀ D₁ E' Y₀) (w : W)
    (h : L.IsOrdinaryAtPlace₂ w Y₀) : ∃ t : T, σ₀ t ≠ 0 ∧ ∀ (σ : T →+* κ) (Y : AbelianSchemeWithAction O κ g) (f : ClosedPointLieData L σ D₁ E' Y), σ t ≠ 0 → L.IsOrdinaryAtPlace₂ w Y := by
  rw [f₀.ord] at h
  obtain ⟨a, hi⟩ := ex_fam (f₀.F' w) (f₀.rk' w)
  choose m hm using fun i => f₀.h₁.surj (a i)
  obtain rfl : a = fun i => f₀.ev' (m i) := funext fun i => (hm i).symm
  obtain ⟨η, hη⟩ := exists_dual_det_ne_zero (ind_of_ord h hi)
  choose ξ hξ using fun i => f₀.h₀.lift hs (η i)
  simp only [fb₁] at hη
  rw [dualDet_semilinear_map (fun i m => (hξ i m).symm)] at hη
  refine ⟨_, hη, fun σ Y f ht => ?_⟩
  choose ζ k using fun i => f.h₀.fn (ξ i)
  rw [← dualDet_semilinear_map k] at ht
  simp only [← fb₁] at ht
  exact (f.ord w).2 (ord_of_ind (f.rk' w) (linearIndependent_of_dt_ne_zero ht))
end IwahoriModel.IsogenyCorrespondence.StrataDeterminantEquations
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct
set_option linter.unusedVariables false
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
open _root_.MiddleDegreeVanishing.HeckeCorrespondence (ClosedPointsClosure RationalPointOver)
namespace StrataLocallyClosedEquations
section
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
variable {κ : Type} [Field κ] {X : SmallScheme₄}
theorem pt_of_mem {T : Type} [CommRing T] (f : X ⟶ Sp κ) (u : Sp T ⟶ X) [IsOpenImmersion u] (α : κ →+* T)
    (hu : u ≫ f = spm α) (x : RationalPointOver f) (hx : x.pt ∈ Set.range u) :
    ∃ σ : T →+* κ, σ.comp α = RingHom.id κ ∧ x.1 = spm σ ≫ u := by
  have hr : Set.range x.1 ⊆ Set.range u := by
    rintro _ ⟨p, rfl⟩
    rwa [Subsingleton.elim p (closedPoint κ)]
  let l := IsOpenImmersion.lift u x.1 hr
  have hl : l ≫ u = x.1 := IsOpenImmersion.lift_fac u x.1 hr
  let s : CommRingCat.of T ⟶ CommRingCat.of κ := Spec.preimage l
  have hs : Spec.map s = l := Spec.map_preimage _
  refine ⟨s.hom, ?_, ?_⟩
  · have h1 : spm (s.hom.comp α) = 𝟙 _ := by
      have : spm (s.hom.comp α) = l ≫ spm α := by
        rw [← hs]; exact Spec.map_comp _ _
      rw [this, ← hu, ← Category.assoc, hl]; exact x.2
    have := Spec.map_injective (h1.trans (Spec.map_id (CommRingCat.of κ)).symm)
    exact congrArg CommRingCat.Hom.hom this
  · rw [← hl, ← hs]; rfl
theorem mem_basic {T : Type} [CommRing T] (σ : T →+* κ) (t : T) :
    (spm σ) (closedPoint κ) ∈ PrimeSpectrum.basicOpen t ↔ σ t ≠ 0 := by
  show t ∉ (Ideal.comap σ (closedPoint κ).asIdeal) ↔ _
  rw [Ideal.mem_comap]
  show σ t ∉ maximalIdeal κ ↔ _
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero, not_not]
variable {U : X.Opens} (hU : IsAffineOpen U)
theorem chart (f : X ⟶ Sp κ) : ∃ α : κ →+* Γ(X, U), (hU.fromSpec : Sp Γ(X, U) ⟶ X) ≫ f = spm α ∧
    ∀ x : RationalPointOver f, x.pt ∈ U → ∃ σ : Γ(X, U) →+* κ, σ.comp α = RingHom.id κ ∧ x.1 = spm σ ≫ (hU.fromSpec : Sp Γ(X, U) ⟶ X) ∧
      ∀ t : Γ(X, U), x.pt ∈ X.basicOpen t ↔ σ t ≠ 0 := by
  let φ : CommRingCat.of κ ⟶ Γ(X, U) := Spec.preimage (hU.fromSpec ≫ f)
  have hφ : spm φ.hom = (hU.fromSpec : Sp Γ(X, U) ⟶ X) ≫ f := Spec.map_preimage _
  refine ⟨φ.hom, hφ.symm, fun x hx => ?_⟩
  obtain ⟨σ, h1, h2⟩ := pt_of_mem (T := Γ(X, U)) f hU.fromSpec φ.hom hφ.symm x (by rw [hU.range_fromSpec]; exact hx)
  refine ⟨σ, h1, h2, fun t => ?_⟩
  rw [← mem_basic σ t]
  have hp : x.pt = hU.fromSpec ((spm σ) (closedPoint κ)) := by
    show x.1 _ = _
    rw [h2]; rfl
  rw [hp, ← hU.fromSpec_preimage_basicOpen]
  rfl
theorem noeth (f : X ⟶ Sp κ) [LocallyOfFiniteType f] (α : κ →+* Γ(X, U))
    (h : (hU.fromSpec : Sp Γ(X, U) ⟶ X) ≫ f = spm α) : IsNoetherianRing Γ(X, U) := by
  have : LocallyOfFiniteType (spm α) := by rw [← h]; infer_instance
  have h2 : RingHom.FiniteType α := HasRingHomProperty.Spec_iff.mp ‹_›
  let _ := α.toAlgebra
  have : Algebra.FiniteType κ Γ(X, U) := (RingHom.finiteType_algebraMap).1 h2
  exact Algebra.FiniteType.isNoetherianRing κ _
end
section
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS lieEx_holds)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG _root_.IwahoriModel.IsogenyCorrespondence.HomDifferentials _root_.IwahoriModel.IsogenyCorrespondence.HomDifferentials _root_.IwahoriModel.IsogenyCorrespondence.StrataLocallyClosedEquations
structure Fam {O W : Type} [CommRing O] [StarRing O] [Fintype W] (T : Type) [CommRing T] where
  M : Type
  M' : Type
  [a₀ : AddCommGroup M]
  [a₁ : AddCommGroup M']
  [b₀ : Module T M]
  [b₁ : Module T M']
  [c₀ : Module.Finite T M]
  [d₀ : Module.Projective T M]
  D₁ : M' →ₗ[T] M
  E' : W → M' →ₗ[T] M'
attribute [instance] Fam.a₀ Fam.a₁ Fam.b₀ Fam.b₁ Fam.c₀ Fam.d₀
variable (c : Cy)
instance : IsAlgClosed c.κ := c.tr.cl'
theorem l_zero : (c.L.l : c.κ) = 0 := by
  have h1 : (c.L.l : c.O₀) ∈ maximalIdeal c.O₀ := c.ov.1
  have h2 : c.r (c.L.l : c.O₀) ∈ maximalIdeal c.𝒪 := (map_mem_nonunits_iff c.r _).2 h1
  have h3 := (residue_eq_zero_iff _).2 h2
  rwa [map_natCast, map_natCast] at h3
theorem specialFibre_inclusion_comp_structure : c.ia ≫ c.S.f = c.A.fs ≫ spm c.sκ := by
  show (c.A.i ≫ c.a) ≫ c.S.f = _
  rw [Category.assoc, c.sq.w, ← Category.assoc, c.A.sqs.w, Category.assoc]
  show c.A.fs ≫ spm (residue c.𝒪) ≫ spm c.r = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
theorem rk_at (hA : ObjAt) {x : c.A.Pts} {u : NaiveModuliObject c.i c.κ} (h : c.AtK x u) : c.L.HasHeightAndDimension (toAbelianSchemeWithAction u) :=
  have : IsLocalHom c.sκ := inferInstanceAs (IsLocalHom ((residue c.𝒪).comp c.r))
  (hA c.toCx).2.2.2.2.2.2 c.κ c.sκ _ u h
theorem obj_at (hA : ObjAt) (x : RationalPointOver c.A.fs) : ∃ u, c.AtK ⟨x.1, x.2⟩ u :=
  (hA c.toCx).1 c.κ c.sκ _ (by
    rw [Category.assoc, specialFibre_inclusion_comp_structure, ← Category.assoc, x.2, Category.id_comp])
theorem fam (hA : ObjAt) (hK : LocalIsogenyCalculus) (hR : RkCalc) (hN : NilCalc) [LocallyOfFiniteType c.A.fs] {U : c.A.Xs.Opens} (hU : IsAffineOpen U) :
    ∃ F : Fam (O := c.D.O) (W := c.D.I) Γ(c.A.Xs, U), ∀ x : RationalPointOver c.A.fs, x.pt ∈ U → ∃ σ : Γ(c.A.Xs, U) →+* c.κ,
      Function.Surjective σ ∧ (∀ t : Γ(c.A.Xs, U), x.pt ∈ c.A.Xs.basicOpen t ↔ σ t ≠ 0) ∧
      ∀ u, c.AtK ⟨x.1, x.2⟩ u → Nonempty (ClosedPointLieData c.L σ F.D₁ F.E' (toAbelianSchemeWithAction u)) := by
  obtain ⟨α, hα, hx⟩ := chart hU c.A.fs
  have := noeth hU c.A.fs α hα
  have hl : (c.L.l : Γ(c.A.Xs, U)) = 0 := by rw [← map_natCast α, l_zero, map_zero]
  let s : c.O₀ →+* Γ(c.A.Xs, U) := α.comp c.sκ
  let xT : Sp Γ(c.A.Xs, U) ⟶ c.S.X := hU.fromSpec ≫ c.ia
  have hxT : xT ≫ c.S.f = spm s := by
    show (hU.fromSpec ≫ c.ia) ≫ _ = _
    rw [Category.assoc, specialFibre_inclusion_comp_structure, ← Category.assoc, hα]
    exact (Spec.map_comp _ _).symm
  obtain ⟨u, hu⟩ := (hA c.toCx).1 _ s xT hxT
  obtain ⟨X', ⟨τ₁⟩⟩ := (hK.tw _ _ c.L _ _ hl).1 1 (toAbelianSchemeWithAction u)
  obtain ⟨d⟩ := (lieEx_holds _ _ (toAbelianSchemeWithAction u).X).1
  obtain ⟨d'⟩ := (lieEx_holds _ _ X'.X).1
  refine ⟨{ M := d.V, M' := d'.V, D₁ := dif d' d τ₁.V, E' := fun w => dE c.L w _ d' }, fun x hxU => ?_⟩
  obtain ⟨σ, h1, h2, h3⟩ := hx x hxU
  have hs : Function.Surjective σ := fun a => ⟨α a, by simpa using congrArg (· a) (congrArg DFunLike.coe h1)⟩
  refine ⟨σ, hs, h3, fun v hv => ?_⟩
  have e1 : σ.comp s = c.sκ := by
    show σ.comp (α.comp c.sκ) = _
    rw [← RingHom.comp_assoc, h1, RingHom.id_comp]
  have hv' : c.toCx.IsObjectAtPoint (σ.comp s) (spm σ ≫ xT) v := by
    rw [e1]
    show c.toCx.IsObjectAtPoint c.sκ (spm σ ≫ hU.fromSpec ≫ c.ia) v
    rw [← Category.assoc, ← h2]
    exact hv
  obtain ⟨gv, hg⟩ := ((hA c.toCx).2.2.1 _ _ s σ xT u v hu).1 hv'
  exact nonempty_fibreData_of_isActionBaseChange c.L hK hR hN hl σ hs τ₁ d d' (toAbelianSchemeWithAction v) gv ⟨hg.1, hg.2.1⟩ (rk_at c hA hv)
end
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG _root_.IwahoriModel.IsogenyCorrespondence.HomDifferentials _root_.IwahoriModel.IsogenyCorrespondence.HomDifferentials _root_.IwahoriModel.IsogenyCorrespondence.StrataDeterminantEquations _root_.IwahoriModel.IsogenyCorrespondence.StrataLocallyClosedEquations
variable (c : Cy)
theorem locallyOfFiniteType_specialFibre₂ : LocallyOfFiniteType c.A.fs := by
  have := SmoothOfRelativeDimension.smooth c.dm c.A.f
  exact MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) c.A.sqs inferInstance
theorem closed_of (hA : ObjAt) (hK : LocalIsogenyCalculus) (hR : RkCalc) (hN : NilCalc) (Q : AbelianSchemeWithAction c.D.O c.κ c.D.g → Prop)
    (h : ∀ (T : Type) [CommRing T] (F : Fam (O := c.D.O) (W := c.D.I) T) (σ₀ : T →+* c.κ) (Y₀ : AbelianSchemeWithAction c.D.O c.κ c.D.g),
      Function.Surjective σ₀ → ClosedPointLieData c.L σ₀ F.D₁ F.E' Y₀ → ¬ Q Y₀ → ∃ t : T, σ₀ t ≠ 0 ∧
        ∀ (σ : T →+* c.κ) (Y : AbelianSchemeWithAction c.D.O c.κ c.D.g), ClosedPointLieData c.L σ F.D₁ F.E' Y → σ t ≠ 0 → ¬ Q Y) :
    PtClosed (c.Has Q) := by
  intro y hy
  have := locallyOfFiniteType_specialFibre₂ c
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := y.pt) trivial
  obtain ⟨F, hF⟩ := fam c hA hK hR hN hU
  obtain ⟨σ₀, hs, hb, hf⟩ := hF y hyU
  obtain ⟨u₀, hu₀⟩ := obj_at c hA y
  obtain ⟨f₀⟩ := hf u₀ hu₀
  obtain ⟨t, ht, H⟩ := h _ F σ₀ _ hs f₀ fun q => hy ⟨u₀, hu₀, q⟩
  refine ⟨c.A.Xs.basicOpen t, (hb t).2 ht, fun x hx ⟨u, hu, q⟩ => ?_⟩
  obtain ⟨σ, -, hb', hf'⟩ := hF x (c.A.Xs.basicOpen_le t hx)
  obtain ⟨f⟩ := hf' u hu
  exact H σ _ f ((hb' t).1 hx) q
end StrataLocallyClosedEquations
open StrataLocallyClosedEquations StrataDeterminantEquations in
theorem strEq (hA : ObjAt) (hK : LocalIsogenyCalculus) (hR : RkCalc) (hN : NilCalc) (hC : ClosedPointsClosure) (hO : OrdSymC) : StrEq := by
  intro c w
  refine ⟨closed_of c hA hK hR hN _ fun T _ F σ₀ Y₀ hs f₀ hq => ?_, trivial, trivial, trivial⟩
  obtain ⟨t, ht, H⟩ := open_ord c.L hs f₀ w (not_not.1 hq)
  exact ⟨t, ht, fun σ Y f e q => q (H σ Y f e)⟩
end IwahoriModel.IsogenyCorrespondence
end
end

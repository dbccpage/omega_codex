import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.Defs
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ObjectDescent
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyCriterion
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.IsogenyLifting
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.Statements
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel.PointsAtPlaceDichotomy
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.PlacesAboveResidueChar _root_.IwahoriModel.OrderActionQuasiInverse _root_.IwahoriModel.IsogenyDegreeFrobenius
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
theorem perf (hl : (L.l : κ) = 0) : Function.Bijective (fun y : κ => y ^ L.l) := by
  have : Fact L.l.Prime := ⟨L.prime⟩
  have : CharP κ L.l := (CharP.charP_iff_prime_eq_zero L.prime).2 hl
  have h := bijective_frobenius κ L.l
  rwa [show (frobenius κ L.l : κ → κ) = fun y => y ^ L.l from funext fun y => frobenius_def L.l y] at h
def NoPt (w : W) (X : AbelianSchemeWithAction O κ g) : Prop := ∀ x : X.X.P κ, L.IsPrimaryPoint X w x → x = 0
theorem map_comp {n : ℕ} {X X' Y Y' Z Z' : AbelianSchemeWithAction O κ g} {τ : L.FrobeniusTwistData₃ n X X'} {τ' : L.FrobeniusTwistData₃ n Y Y'} {τ'' : L.FrobeniusTwistData₃ n Z Z'}
    {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X} {k : Hom Y.X Z.X} {k' : Hom Y'.X Z'.X} (h₁ : τ.Map τ' f f')
    (h₂ : τ'.Map τ'' k k') : τ.Map τ'' (Hom.comp k f) (Hom.comp k' f') := by
  unfold SplitPlaceIdempotents.FrobeniusTwistData₃.Map at *
  simp only [Hom.comp_m, Category.assoc]
  rw [h₂, ← Category.assoc, h₁, Category.assoc]
theorem map_act {n : ℕ} {X X' : AbelianSchemeWithAction O κ g} (τ : L.FrobeniusTwistData₃ n X X') (b : O) :
    τ.Map τ (End.h (X.i b)) (End.h (X'.i b)) := τ.lin b
theorem map_mul {n : ℕ} {X X' : AbelianSchemeWithAction O κ g} (τ : L.FrobeniusTwistData₃ n X X') (r : ℕ) : τ.Map τ (L.mul X r) (L.mul X' r) := by
  have h := map_act L τ ((L.l ^ r : ℕ) : O)
  rwa [act_nat, act_nat] at h
section twist
variable (K : LocalIsogenyCalculus) (hl : (L.l : κ) = 0)
include K hl
variable {n : ℕ} {X X' Y Y' : AbelianSchemeWithAction O κ g}
theorem isLinearQuasiInvertible_frobenius (τ : L.FrobeniusTwistData₃ n X X') : IsLinearQuasiInvertible τ.F := ((K.tw O W L g κ hl).2.2 n X X' τ).1
theorem isLinearQuasiInvertible_verschiebung (τ : L.FrobeniusTwistData₃ n X X') : IsLinearQuasiInvertible τ.V := ((K.tw O W L g κ hl).2.2 n X X' τ).2.1
theorem frobenius_comp_verschiebung (τ : L.FrobeniusTwistData₃ n X X') : Hom.comp τ.F τ.V = L.mul X' n := ((K.tw O W L g κ hl).2.2 n X X' τ).2.2.1
theorem ex_up (τ : L.FrobeniusTwistData₃ n X X') (τ' : L.FrobeniusTwistData₃ n Y Y') (f : Hom X.X Y.X) : ∃ f', τ.Map τ' f f' :=
  (((K.tw O W L g κ hl).2.2 n X X' τ).2.2.2.2.2.2.2 Y Y' τ').1 f
theorem ex_dn (τ : L.FrobeniusTwistData₃ n X X') (τ' : L.FrobeniusTwistData₃ n Y Y') (f' : Hom X'.X Y'.X) : ∃ f, τ.Map τ' f f' :=
  (((K.tw O W L g κ hl).2.2 n X X' τ).2.2.2.2.2.2.2 Y Y' τ').2.1 (perf L hl) f'
theorem sq_F {τ : L.FrobeniusTwistData₃ n X X'} {τ' : L.FrobeniusTwistData₃ n Y Y'} {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X} (hm : τ.Map τ' f f') :
    Hom.comp τ'.F f = Hom.comp f' τ.F := ((((K.tw O W L g κ hl).2.2 n X X' τ).2.2.2.2.2.2.2 Y Y' τ').2.2 f f' hm).1
theorem sq_V {τ : L.FrobeniusTwistData₃ n X X'} {τ' : L.FrobeniusTwistData₃ n Y Y'} {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X} (hm : τ.Map τ' f f') :
    Hom.comp f τ.V = Hom.comp τ'.V f' := ((((K.tw O W L g κ hl).2.2 n X X' τ).2.2.2.2.2.2.2 Y Y' τ').2.2 f f' hm).2.1
theorem map_q {τ : L.FrobeniusTwistData₃ n X X'} {τ' : L.FrobeniusTwistData₃ n Y Y'} {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X} (hm : τ.Map τ' f f')
    (hq : IsLinearQuasiInvertible f') : IsLinearQuasiInvertible f :=
  (((((K.tw O W L g κ hl).2.2 n X X' τ).2.2.2.2.2.2.2 Y Y' τ').2.2 f f' hm).2.2 (perf L hl)).1 hq
theorem map_fun {τ : L.FrobeniusTwistData₃ n X X'} {τ' : L.FrobeniusTwistData₃ n Y Y'} {f : Hom X.X Y.X} {f₁ f₂ : Hom X'.X Y'.X} (h₁ : τ.Map τ' f f₁)
    (h₂ : τ.Map τ' f f₂) : f₁ = f₂ :=
  cancel (isLinearQuasiInvertible_frobenius L K hl τ).2 ((sq_F L K hl h₁).symm.trans (sq_F L K hl h₂))
theorem map_inj {τ : L.FrobeniusTwistData₃ n X X'} {τ' : L.FrobeniusTwistData₃ n Y Y'} {f₁ f₂ : Hom X.X Y.X} {f' : Hom X'.X Y'.X} (h₁ : τ.Map τ' f₁ f')
    (h₂ : τ.Map τ' f₂ f') : f₁ = f₂ := by
  have e := congrArg (Hom.comp τ'.V) ((sq_F L K hl h₁).trans (sq_F L K hl h₂).symm)
  rw [← Hom.comp_assoc, ← Hom.comp_assoc, τ'.VF] at e
  unfold SplitPlaceIdempotents.mul at e
  rw [Hom.nsmul_id_comp, Hom.nsmul_id_comp] at e
  exact tors_free (pow_pos L.prime.pos n) e
theorem map_F {X₁ : AbelianSchemeWithAction O κ g} (τ₁ : L.FrobeniusTwistData₃ n X₁ X) (τ : L.FrobeniusTwistData₃ n X X') : τ₁.Map τ τ₁.F τ.F := by
  obtain ⟨f', hm⟩ := ex_up L K hl τ₁ τ τ₁.F
  have := cancel (isLinearQuasiInvertible_frobenius L K hl τ₁).2 (sq_F L K hl hm)
  rwa [← this] at hm
theorem map_V {X₁ : AbelianSchemeWithAction O κ g} (τ : L.FrobeniusTwistData₃ n X X') (τ₁ : L.FrobeniusTwistData₃ n X₁ X) : τ.Map τ₁ τ₁.V τ.V := by
  obtain ⟨f', hm⟩ := ex_up L K hl τ τ₁ τ₁.V
  have e := sq_F L K hl hm
  rw [frobenius_comp_verschiebung L K hl τ₁, ← τ.VF] at e
  rwa [← cancel (isLinearQuasiInvertible_frobenius L K hl τ).2 e] at hm
theorem dvdAt_iff_dvdAt_twist (w : W) {Y₁ Y₁' Y₂ Y₂' : AbelianSchemeWithAction O κ g} {τ : L.FrobeniusTwistData₃ n X X'} {τ₁ : L.FrobeniusTwistData₃ n Y₁ Y₁'} {τ₂ : L.FrobeniusTwistData₃ n Y₂ Y₂'}
    {f₁ : Hom X.X Y₁.X} {f₁' : Hom X'.X Y₁'.X} {f₂ : Hom X.X Y₂.X} {f₂' : Hom X'.X Y₂'.X} (h₁ : τ.Map τ₁ f₁ f₁')
    (h₂ : τ.Map τ₂ f₂ f₂') : L.DividesAtPlace w f₁ f₂ ↔ L.DividesAtPlace w f₁' f₂' := by
  constructor
  · rintro ⟨b, ρ, hU, he⟩
    obtain ⟨ρ', hm⟩ := ex_up L K hl τ₁ τ₂ ρ
    refine ⟨b, ρ', hU, map_fun L K hl (f := Hom.comp f₂ (End.h (X.i b))) (map_comp L (map_act L τ b) h₂) ?_⟩
    rw [he]; exact map_comp L h₁ hm
  · rintro ⟨b, ρ', hU, he⟩
    obtain ⟨ρ, hm⟩ := ex_dn L K hl τ₁ τ₂ ρ'
    refine ⟨b, ρ, hU, map_inj L K hl (map_comp L (map_act L τ b) h₂) ?_⟩
    rw [he]; exact map_comp L h₁ hm
theorem degreeAt_of_degreeAt_twist (w : W) {τ : L.FrobeniusTwistData₃ n X X'} {τ' : L.FrobeniusTwistData₃ n Y Y'} {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X} (hm : τ.Map τ' f f')
    (hq : IsLinearQuasiInvertible f') {d : ℕ} (hd : L.HasKernelDegreeAtPlace w f' d) : IsLinearQuasiInvertible f ∧ L.HasKernelDegreeAtPlace w f d := by
  have hf := map_q L K hl hm hq
  obtain ⟨e, he⟩ := exists_degreeAt₂ L K w f hf
  have := degreeAt_unique₂ L K w hq (degreeAt_twist L K w τ τ' hm hf he).2 hd
  exact ⟨hf, this ▸ he⟩
end twist
section points
variable {R : Type} [CommRing R]
theorem pow_annihilates_of_le {X : AbelianSchemeWithAction O R g} {w : W} {S : SmallScheme₄} {t : S ⟶ Sp R} {x : X.X.Pt t} {n m : ℕ} (h : n ≤ m)
    (a : L.l ^ n • x = 0) (b : orderActionOnPoints X.i ((1 - L.e w) ^ n) x = 0) :
    L.l ^ m • x = 0 ∧ orderActionOnPoints X.i ((1 - L.e w) ^ m) x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨by rw [pow_add, mul_comm, mul_smul, a, smul_zero], ?_⟩
  rw [pow_add, mul_comm, pt_mul, b]; exact map_zero _
theorem primaryAt_zero (X : AbelianSchemeWithAction O R g) (w : W) {S : SmallScheme₄} {t : S ⟶ Sp R} : L.IsPrimaryPoint X w (0 : X.X.Pt t) :=
  ⟨0, smul_zero _, map_zero _⟩
theorem primaryAt_sub_schemePoint {X : AbelianSchemeWithAction O R g} {w : W} {S : SmallScheme₄} {t : S ⟶ Sp R} {x y : X.X.Pt t} (hx : L.IsPrimaryPoint X w x)
    (hy : L.IsPrimaryPoint X w y) : L.IsPrimaryPoint X w (x - y) := by
  obtain ⟨n, a, b⟩ := hx
  obtain ⟨m, c, d⟩ := hy
  obtain ⟨a', b'⟩ := pow_annihilates_of_le L (Nat.le_add_right n m) a b
  obtain ⟨c', d'⟩ := pow_annihilates_of_le L (Nat.le_add_left m n) c d
  refine ⟨n + m, by rw [smul_sub, a', c', sub_zero], ?_⟩
  rw [IsogenyPointLifting.orderActionOnPoints_eq_actHom, map_sub, ← IsogenyPointLifting.orderActionOnPoints_eq_actHom, ← IsogenyPointLifting.orderActionOnPoints_eq_actHom, b', d', sub_zero]
theorem primaryAt_map_of_orderLinear {X Y : AbelianSchemeWithAction O R g} {f : Hom X.X Y.X} (hf : IsOrderLinearHom X.i Y.i f) {w : W} {S : SmallScheme₄} {t : S ⟶ Sp R}
    {x : X.X.Pt t} (hx : L.IsPrimaryPoint X w x) : L.IsPrimaryPoint Y w (Hom.app f t x) := by
  obtain ⟨n, a, b⟩ := hx
  exact ⟨n, by rw [← map_nsmul, a, map_zero], by rw [← IsogenyPointLifting.isOrderLinearHom_app hf, b, map_zero]⟩
theorem lin_act (X : AbelianSchemeWithAction O R g) (b : O) : IsOrderLinearHom X.i X.i (End.h (X.i b)) := fun b' => by
  rw [← act_mul, ← act_mul, mul_comm]
theorem lin_id (X : AbelianSchemeWithAction O R g) : IsOrderLinearHom X.i X.i (Hom.id X.X) := fun b' => by rw [Hom.comp_id, Hom.id_comp]
theorem primaryAt_action_schemePoint {X : AbelianSchemeWithAction O R g} {w : W} {S : SmallScheme₄} {t : S ⟶ Sp R} {x : X.X.Pt t} (hx : L.IsPrimaryPoint X w x) (b : O) :
    L.IsPrimaryPoint X w (orderActionOnPoints X.i b x) := primaryAt_map_of_orderLinear L (lin_act X b) hx
theorem unitAt_pow (w : W) {b : O} (h : L.IsUnitAtPlace w b) (k : ℕ) : L.IsUnitAtPlace w (b ^ k) := by
  induction k with
  | zero => simpa using unitAt_one₂ L w
  | succ k ih => rw [pow_succ]; exact unitAt_mul₂ L w ih h
end points
section dg
variable (K : LocalIsogenyCalculus)
include K
variable {X Y Z : AbelianSchemeWithAction O κ g}
theorem dvdAt_symm_of_degreeAt_eq (w : W) {f : Hom X.X Y.X} {f' : Hom X.X Z.X} (hf : IsLinearQuasiInvertible f) (hf' : IsLinearQuasiInvertible f') {d : ℕ} (h : L.HasKernelDegreeAtPlace w f d)
    (h' : L.HasKernelDegreeAtPlace w f' d) (hv : L.DividesAtPlace w f f') : L.DividesAtPlace w f' f :=
  ((K.dg O W L g κ w X Y Z f hf).2.2.2.1 f' d d hf' h h' hv).2 rfl
theorem degreeAt_action_zero_of_unitAt (w : W) {b : O} (hU : L.IsUnitAtPlace w b) : L.HasKernelDegreeAtPlace w (End.h (X.i b)) 0 :=
  (K.dg O W L g κ w X X X _ (q_act X (ne_zero_of_unitAt L w hU))).2.2.2.2.2 b hU
theorem dvdAt_id_of_degreeAt_zero (w : W) {f : Hom X.X Y.X} (hf : IsLinearQuasiInvertible f) (h : L.HasKernelDegreeAtPlace w f 0) : L.DividesAtPlace w f (Hom.id X.X) :=
  ((K.dg O W L g κ w X Y X f hf).2.2.2.2.1).1 h
theorem unit_inj (w : W) {b : O} (hU : L.IsUnitAtPlace w b) {T : Type} [CommRing T] [Algebra κ T] {x : X.X.P T}
    (hp : L.IsPrimaryPoint X w x) (h0 : orderActionOnPoints X.i b x = 0) : x = 0 := by
  have dv := dvdAt_id_of_degreeAt_zero L K w (q_act X (ne_zero_of_unitAt L w hU)) (degreeAt_action_zero_of_unitAt L K w hU)
  have := (kernelAt_le_of_dividesAt L (lin_id X) dv T x ⟨h0, hp⟩).1
  rwa [Hom.app_id] at this
end dg
section pts
variable (K : LocalIsogenyCalculus)
theorem lie_ex (X : AbS κ g) : Nonempty X.Lie := (lieEx_holds κ g X).1
theorem pt_surj {X Y : AbS κ g} (f : Hom X Y) (hq : HasQuasiInverse f) (y : Y.P κ) : ∃ x : X.P κ, Hom.app f _ x = y := by
  obtain ⟨ψ, n, hn, e⟩ := hq
  obtain ⟨-, -, hs⟩ := (isogOf_holds κ g X Y f ψ n hn e).1
  exact HeckeRelationIntegrality.lift_pt f y (IsLocalRing.closedPoint κ) (hs.surj _)
theorem nsmul_id_apply_point {R : Type} [CommRing R] {X : AbS R g} (N : ℕ) {S : SmallScheme₄} {t : S ⟶ Sp R} (x : X.Pt t) :
    Hom.app (N • Hom.id X) t x = N • x := by
  induction N with
  | zero => rw [zero_smul, zero_smul]; exact Hom.app_zero t x
  | succ N ih => rw [succ_nsmul, Hom.add_app, ih, Hom.app_id, succ_nsmul]
include K
theorem noPt_of_isQ {w : W} {X Y : AbelianSchemeWithAction O κ g} (h : NoPt L w X) {f : Hom X.X Y.X} (hq : IsLinearQuasiInvertible f) : NoPt L w Y := by
  intro y hp
  obtain ⟨x, rfl⟩ := pt_surj f hq.2 y
  obtain ⟨n, h1, -⟩ := id hp
  obtain ⟨ψ, N, hN, e⟩ := hq.2
  obtain ⟨a, m, hm, hNm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' L.l L.prime.ne_one
  have t0 : L.l ^ (n + a) • (m • x) = 0 := by
    have e1 : N • x = Hom.app ψ _ (Hom.app f _ x) := by rw [← Hom.comp_app, e, nsmul_id_apply_point]
    have e2 : L.l ^ (n + a) • (m • x) = L.l ^ n • (N • x) := by
      rw [smul_smul, smul_smul, hNm, pow_add, mul_assoc]
    rw [e2, e1, ← map_nsmul, h1, map_zero]
  obtain ⟨c, hc⟩ := idem_dvd L w
  have p1 : L.IsPrimaryPoint X w (orderActionOnPoints X.i (L.e w ^ (n + a)) (m • x)) := by
    refine ⟨n + a, by rw [IsogenyPointLifting.orderActionOnPoints_eq_actHom, ← map_nsmul, t0, map_zero], ?_⟩
    rw [← pt_mul, show (1 - L.e w) ^ (n + a) * L.e w ^ (n + a) = c ^ (n + a) * ((L.l ^ (n + a) : ℕ) : O) by
      rw [← mul_pow, mul_comm (1 - L.e w), hc, mul_pow]; push_cast; ring]
    exact pt_kill X.i _ _ _ t0
  have z := h _ p1
  refine unit_inj L K w (unitAt_mul₂ L w (unitAt_pow L w (unitAt_idempotent L w) (n + a)) (unitAt_natCast_of_not_dvd L w hm)) hp ?_
  rw [pt_mul, pt_nat, ← map_nsmul, ← IsogenyPointLifting.isOrderLinearHom_app hq.1, z, map_zero]
theorem frob_inj {X X' : AbelianSchemeWithAction O κ g} (hl : (L.l : κ) = 0) (τ : L.FrobeniusTwistData₃ 1 X X') (x : X.X.P κ)
    (h : Hom.app τ.F _ x = 0) : x = 0 := by
  have e1 := τ.frob κ τ.σ x τ.hσ
  have e0 := τ.frob κ τ.σ (0 : X.X.P κ) τ.hσ
  rw [h] at e1
  rw [map_zero] at e0
  have hb : Function.Bijective τ.σ := by
    have := perf L hl
    convert this using 2 with y
    rw [τ.hσ, pow_one]
  have : IsIso (CommRingCat.ofHom τ.σ) := (RingEquiv.ofBijective τ.σ hb).toCommRingCatIso.isIso_hom
  exact Subtype.ext ((cancel_epi (spm τ.σ)).1 (e1.symm.trans e0))
theorem divides_or_kernel_disjoint (w : W) {X Y X₁ : AbelianSchemeWithAction O κ g} {h : Hom X.X Y.X} (hq : IsLinearQuasiInvertible h) (hd : L.HasKernelDegreeAtPlace w h 1) {V : Hom X.X X₁.X}
    (hV : IsOrderLinearHom X.i X₁.i V) : L.DividesAtPlace w h V ∨ ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.X.P T),
      L.KernelAtPlace w h T x → Hom.app V _ x = 0 → x = 0 := by
  obtain ⟨d⟩ := lie_ex X.X
  obtain ⟨n', -, ho⟩ := (K.fs κ g X.X d (L.KernelAtPlace w h) (L.l ^ 1) hd).1 g X₁.X V
  obtain ⟨ψ, N, hN, e⟩ := hq.2
  have kill : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.X.P T), L.KernelAtPlace w h T x → N • x = 0 :=
    fun T _ _ x hx => by rw [← nsmul_id_apply_point, ← e, Hom.comp_app, hx.1, map_zero]
  have hg : ((L.KernelAtPlace w h).ker V).IsGrp := fun T _ _ => ⟨⟨⟨map_zero _, primaryAt_zero L X w⟩, map_zero _⟩, fun x y hx hy =>
    ⟨⟨by rw [map_sub, hx.1.1, hy.1.1, sub_zero], primaryAt_sub_schemePoint L hx.1.2 hy.1.2⟩, by rw [map_sub, hx.2, hy.2, sub_zero]⟩⟩
  obtain ⟨Q, π, π', lin, e', ker⟩ := K.qt O g κ X _ n' N hg ho hN fun T _ _ x hx => ⟨kill T x hx.1, fun b =>
    ⟨⟨by rw [IsogenyPointLifting.isOrderLinearHom_app hq.1, hx.1.1]; exact map_zero _, primaryAt_action_schemePoint L hx.1.2 b⟩,
      by rw [IsogenyPointLifting.isOrderLinearHom_app hV, hx.2]; exact map_zero _⟩⟩
  have hπ : IsLinearQuasiInvertible π := ⟨lin, π', N, hN, e'⟩
  have kπ : (L.KernelAtPlace w π).le (L.KernelAtPlace w h) := fun T _ _ x hx => ((ker T x).1 hx.1).1
  obtain ⟨b, ρ, hU, he⟩ := dividesAt_of_kernelAt_le L hπ kπ
  have hb := q_act X (ne_zero_of_unitAt L w hU)
  have hρ : IsLinearQuasiInvertible ρ := q_cancel hπ (he ▸ q_comp hb hq)
  obtain ⟨a, ha⟩ := exists_degreeAt₂ L K w π hπ
  obtain ⟨a', ha'⟩ := exists_degreeAt₂ L K w ρ hρ
  have hs := degreeAt_add_eq_of_square L K w hπ hρ hb hq he.symm ha ha' (degreeAt_action_zero_of_unitAt L K w hU) hd
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  · right
    intro T _ _ x hx hv
    have := (kernelAt_le_of_dividesAt L (lin_id X) (dvdAt_id_of_degreeAt_zero L K w hπ ha) T x ⟨(ker T x).2 ⟨hx, hv⟩, hx.2⟩).1
    rwa [Hom.app_id] at this
  · left
    have hv : L.DividesAtPlace w h π := dvdAt_symm_of_degreeAt_eq L K w hπ hq ha hd ⟨b, ρ, hU, he⟩
    refine dividesAt_of_kernelAt_le L hq fun T _ _ x hx => ?_
    have := kernelAt_le_of_dividesAt L lin hv T x hx
    exact ⟨((ker T x).1 this.1).2, hx.2⟩
end pts
end IwahoriModel.PointsAtPlaceDichotomy
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel.SuperspecialTwist
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.PlacesAboveResidueChar _root_.IwahoriModel.OrderActionQuasiInverse _root_.IwahoriModel.IsogenyDegreeFrobenius _root_.IwahoriModel.PointsAtPlaceDichotomy
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] (K : LocalIsogenyCalculus) (hl : (L.l : κ) = 0)
include K hl
theorem tw_up (n : ℕ) (X : AbelianSchemeWithAction O κ g) : ∃ X', Nonempty (L.FrobeniusTwistData₃ n X X') := (K.tw O W L g κ hl).1 n X
end IwahoriModel.SuperspecialTwist
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel.FrobeniusTwistNeighbour
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.PlacesAboveResidueChar _root_.IwahoriModel.OrderActionQuasiInverse _root_.IwahoriModel.IsogenyDegreeFrobenius _root_.IwahoriModel.PointsAtPlaceDichotomy _root_.IwahoriModel.SuperspecialTwist
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
theorem pmap_self {R : Type} [CommRing R] (X : AbS R g) {T : Type} [CommRing T] [Algebra R T] (x : X.P T) :
    P.map X (AlgHom.id R T) x = x := by
  apply Subtype.ext
  show spm (RingHom.id T) ≫ x.1 = x.1
  rw [spm, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
variable (K : LocalIsogenyCalculus)
variable (hl : (L.l : κ) = 0)
include K hl
theorem kill_F (nil : NilCalc) {w : W} {X Y X' : AbelianSchemeWithAction O κ g} {f : Hom X.X Y.X} (hR : L.HasHeightAndDimension X) (hq : IsLinearQuasiInvertible f)
    (hO : L.IsOrdinaryAtPlace₂ w X) (hv : L.DividesAtPlace w f (L.mul X 1)) {e : ℕ} (hd : L.HasKernelDegreeAtPlace w f e)
    (hno : ∀ x : X.X.P κ, L.KernelAtPlace w f κ x → x = 0) (τ : L.FrobeniusTwistData₃ 1 X X') : L.DividesAtPlace w f τ.F := by
  obtain ⟨B, _, _, x₀, hfin, -, hrk, hrep⟩ := hd
  have hnt : Nontrivial B := by
    by_contra hc
    have := not_nontrivial_iff_subsingleton.1 hc
    have h0 : Module.finrank κ B = 0 := Module.finrank_zero_of_subsingleton
    have := pow_pos L.prime.pos e
    omega
  have hx₀ : L.KernelAtPlace w f B x₀ := (hrep B x₀).1.2 ⟨AlgHom.id κ B, pmap_self _ _⟩
  have hpt : ∀ t : B →ₐ[κ] κ, P.map X.X t x₀ = 0 := fun t => hno _ ((hrep κ _).1.2 ⟨t, rfl⟩)
  have hun : ∀ t t' : B →ₐ[κ] κ, t = t' := fun t t' => (hrep κ (P.map X.X t x₀)).2 t t' (by rw [hpt, hpt])
  obtain ⟨M, hM⟩ := Ideal.exists_maximal B
  obtain ⟨t, ht⟩ := MiddleDegreeVanishing.DerivationCotangentSquare.max_pt (κ := κ) M
  have : IsLocalRing B := IsLocalRing.of_unique_max_ideal ⟨M, hM, fun M' hM' => by
    obtain ⟨t', ht'⟩ := MiddleDegreeVanishing.DerivationCotangentSquare.max_pt (κ := κ) M'
    rw [← ht, ← ht', hun t t']⟩
  obtain ⟨d⟩ := lie_ex X'.X
  have hF := ((nil O W L g κ hl w X hR).2.1 X' τ d).2.2.2 hO B x₀ t (kernelAt_le_of_dividesAt L (lin_mul L X 1) hv B x₀ hx₀) (hpt t)
  refine dividesAt_of_kernelAt_le L hq fun T _ _ x hx => ⟨?_, hx.2⟩
  obtain ⟨u, rfl⟩ := (hrep T x).1.1 hx
  exact (Hom.app_res τ.F _ _ x₀).trans (by rw [hF]; exact map_zero _)
end IwahoriModel.FrobeniusTwistNeighbour
namespace IwahoriModel
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.OrderActionQuasiInverse _root_.IwahoriModel.IsogenyDegreeFrobenius _root_.IwahoriModel.PointsAtPlaceDichotomy _root_.IwahoriModel.SuperspecialTwist _root_.IwahoriModel.FrobeniusTwistNeighbour
theorem frobeniusAtPlaceRecognition_of_localIsogenyCalculus (K : LocalIsogenyCalculus) (nil : NilCalc) : FrobeniusAtPlaceRecognition := by
  intro O _ _ _ _ _ W _ L g κ _ _ hl w t X Y c c' ht hR hp hp'
  refine ⟨fun f d hT => ?_, fun f hT hO => ?_, trivial, trivial⟩
  · have hq := ((K.atPlace₃ O W L g κ w X Y Y c c' c').2 1 _ hT.toAtW).1
    have hdg : L.HasKernelDegreeAtPlace w f Rank.r := by
      have h := hT.dg
      rwa [show 2 * Rank.r - Rank.r = Rank.r by omega] at h
    obtain ⟨X₀, ⟨τ₀⟩⟩ := tw_up L K hl 1 X
    constructor
    · rintro ⟨-, hE⟩
      exact ((K.dz O W L g κ hl w X X₀ τ₀ d).2.1 Y f hT.lin).2.1 (hE X₀ τ₀).2
    · intro e
      refine ⟨hT, fun X' τ => ?_⟩
      have v := ((K.dz O W L g κ hl w X X' τ d).2.1 Y f hT.lin).2.2 e
      exact ⟨dvdAt_symm_of_degreeAt_eq L K w (isLinearQuasiInvertible_frobenius L K hl τ) hq ((hR w).2 X' τ) hdg v, v⟩
  · have hq := ((K.atPlace₃ O W L g κ w X Y Y c c' c').2 1 _ hT.toAtW).1
    have hdg : L.HasKernelDegreeAtPlace w f Rank.r := by
      have h := hT.dg
      rwa [show 2 * Rank.r - Rank.r = Rank.r by omega] at h
    constructor
    · rintro ⟨-, hE⟩ x hx
      obtain ⟨X₀, ⟨τ₀⟩⟩ := tw_up L K hl 1 X
      exact frob_inj L K hl τ₀ x (kernelAt_le_of_dividesAt L (isLinearQuasiInvertible_frobenius L K hl τ₀).1 (hE X₀ τ₀).1 κ x hx).1
    · intro hno
      refine ⟨hT, fun X' τ => ?_⟩
      have v := kill_F L K hl nil hR hq hO hT.dv hdg hno τ
      exact ⟨v, dvdAt_symm_of_degreeAt_eq L K w hq (isLinearQuasiInvertible_frobenius L K hl τ) hdg ((hR w).2 X' τ) v⟩
end IwahoriModel
end
end

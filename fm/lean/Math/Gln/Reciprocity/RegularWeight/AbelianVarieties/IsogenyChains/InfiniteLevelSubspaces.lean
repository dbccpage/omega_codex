import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModels.BaseSchemes
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.LocalTheorem
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ObjectDescent
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.TorsionRigidity
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.Defs
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModels.SubgroupSchemeMap
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.FrobeniusKernel
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ VLf)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace InfiniteLevelSubspaces
variable {c : AllPlacesAboveLSetting} (R : GoodReductionInfiniteLevelPoints c)
def sys (a : c.ι) : IwahoriModel.ReductionSystem c.κ c.D.g c.L (c.w a) (c.v a) c.i.t where
  P := R.P
  act p δ := R.mv p a δ
  act_one p := by simp only [GoodReductionInfiniteLevelPoints.mv, Pi.mulSingle_one, R.act_one]
  act_mul p x y := by simp only [GoodReductionInfiniteLevelPoints.mv]; rw [Pi.mulSingle_mul, R.act_mul]
  ob p := toAbelianSchemeWithAction (R.u p)
  c p := pcl (R.u p)
  pol := R.pol
  rk := R.rk
  s₁ p := (R.sp p).comp (c.lw a).ι₁
  s₂ p := (R.sp p).comp (c.lw a).ι₂
  sp₁ p := R.sp₁ p a
  sp₂ p := R.sp₂ p a
  isog p δ r h := (R.isog p a δ r h).imp fun _ h => h.red
def rsysWAtPoint (h : ModuliProblemHypotheses) (a : c.ι) (p : R.P) := h.rsysW _ _ c.L _ c.κ c.E (c.v a) (c.w a) _ (sys R a)
  (IwahoriModel.IsogenyCorrespondence.StrataLocallyClosedEquations.l_zero c.toCy) (c.lw a).deg c.ht p
theorem localSubspace_translate_one {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} (W : Subs u) : mvW (1 : LocalGL₃ u) W = W := by
  ext y; simp [mvW]
theorem localSubspace_translate_mul {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} (x y : LocalGL₃ u) (W : Subs u) :
    mvW (x * y) W = mvW y (mvW x W) := by
  ext z; simp [mvW, Matrix.mulVec_mulVec]
theorem conn_le {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {A A' : Type} [AddCommGroup A] [AddCommGroup A']
    (s : VLf u →+ A) (s' : VLf u →+ A') (f : A →+ A') (n : ℕ) (hn : (n : DefiniteUnitaryGroup.Ew E u) ≠ 0)
    (h : ∀ y, f (s y) = n • s' y) : IwahoriModel.conn s ≤ IwahoriModel.conn s' := by
  intro y hy t
  have hy' : ∀ a : DefiniteUnitaryGroup.Ew E u, s (a • y) = 0 := hy
  have key : t • y = n • ((t / n) • y) := by
    rw [← Nat.cast_smul_eq_nsmul (DefiniteUnitaryGroup.Ew E u), smul_smul, mul_div_cancel₀ _ hn]
  rw [key, map_nsmul, ← h, hy', map_zero]
theorem l_ne (a : c.ι) (r : ℕ) : ((c.L.l ^ r : ℕ) : DefiniteUnitaryGroup.Ew c.E (c.v a)) ≠ 0 := by
  have h := (c.lw a).deg.2
  rw [Nat.cast_pow]
  refine pow_ne_zero _ fun h0 => ?_
  rw [h0, map_zero] at h
  exact WithZero.coe_ne_zero h.symm
theorem same_at (h : ModuliProblemHypotheses) (p : R.P) (a : c.ι) (δ : LocalGL₃ (c.v a)) :
    R.W₁ (R.mv p a δ) a = mvW δ (R.W₁ p a) ∧ R.W₂ (R.mv p a δ) a = mvW δ (R.W₂ p a) :=
  (rsysWAtPoint R h a p).1 δ
theorem off_le {q q' : R.P} {a a' : c.ι} (hne : a' ≠ a) {r : ℕ} {δ : LocalGL₃ (c.v a')} {φ : Hom (R.u q).X (R.u q').X}
    (hR : IsReductionAtPlace c a' r δ (R.u q) (R.u q') (R.sp q) (R.sp q') φ) :
    IwahoriModel.conn ((R.sp q).comp (c.lw a).ι₁) ≤ IwahoriModel.conn ((R.sp q').comp (c.lw a).ι₁) ∧
    IwahoriModel.conn ((R.sp q).comp (c.lw a).ι₂) ≤ IwahoriModel.conn ((R.sp q').comp (c.lw a).ι₂) := by
  constructor
  · refine conn_le _ _ (Hom.app φ _) (c.L.l ^ r) (l_ne a r) fun y => ?_
    have h1 := hR.pin ((c.lw a).ι₁ y)
    rw [(c.lw a').inc₀ δ _ (c.off a' a hne y).1, map_nsmul] at h1
    exact h1
  · refine conn_le _ _ (Hom.app φ _) (c.L.l ^ r) (l_ne a r) fun y => ?_
    have h1 := hR.pin ((c.lw a).ι₂ y)
    rw [(c.lw a').inc₀ δ _ (c.off a' a hne y).2, map_nsmul] at h1
    exact h1
theorem off_eq (h : ModuliProblemHypotheses) (p : R.P) {a a' : c.ι} (hne : a' ≠ a) (δ : LocalGL₃ (c.v a')) :
    R.W₁ (R.mv p a' δ) a = R.W₁ p a ∧ R.W₂ (R.mv p a' δ) a = R.W₂ p a := by
  obtain ⟨r, hr⟩ := (h.latT c.E (c.v a') c.L.l (c.lw a').deg).1 δ
  have hb : IwahoriModel.HasBoundedDenominators c.L.l r δ := hr r le_rfl
  have hb' : IwahoriModel.HasBoundedDenominators c.L.l r δ⁻¹ := ⟨hb.2, by rw [inv_inv]; exact hb.1⟩
  obtain ⟨φ, hφ⟩ := R.isog p a' δ r hb
  obtain ⟨ψ, hψ⟩ := R.isog (R.mv p a' δ) a' δ⁻¹ r hb'
  have e : R.act (R.mv p a' δ) (Pi.mulSingle a' δ⁻¹) = p := by
    simp only [GoodReductionInfiniteLevelPoints.mv]; rw [← R.act_mul, ← Pi.mulSingle_mul, mul_inv_cancel, Pi.mulSingle_one, R.act_one]
  have h1 := off_le R hne hφ
  have h2 := off_le R hne hψ
  rw [e] at h2
  exact ⟨congrArg IwahoriModel.perp (le_antisymm h2.2 h1.2), le_antisymm h2.1 h1.1⟩
theorem one_move (h : ModuliProblemHypotheses) (p : R.P) (b a : c.ι) (δ : LocalGL₃ (c.v b)) :
    R.W₁ (R.act p (Pi.mulSingle b δ)) a = mvW ((Pi.mulSingle b δ : GG c.v) a) (R.W₁ p a) ∧
    R.W₂ (R.act p (Pi.mulSingle b δ)) a = mvW ((Pi.mulSingle b δ : GG c.v) a) (R.W₂ p a) := by
  by_cases hb : b = a
  · subst hb; rw [Pi.mulSingle_eq_same]; exact same_at R h p b δ
  · rw [Pi.mulSingle_eq_of_ne (Ne.symm hb), localSubspace_translate_one, localSubspace_translate_one]; exact off_eq R h p hb δ
theorem list_move (h : ModuliProblemHypotheses) (g : GG c.v) (a : c.ι) (l : List c.ι) : ∀ p : R.P,
    R.W₁ (R.act p (l.map fun b => (Pi.mulSingle b (g b) : GG c.v)).prod) a =
      mvW ((l.map fun b => (Pi.mulSingle b (g b) : GG c.v)).prod a) (R.W₁ p a) ∧
    R.W₂ (R.act p (l.map fun b => (Pi.mulSingle b (g b) : GG c.v)).prod) a =
      mvW ((l.map fun b => (Pi.mulSingle b (g b) : GG c.v)).prod a) (R.W₂ p a) := by
  induction l with
  | nil => intro p; simp only [List.map_nil, List.prod_nil, R.act_one, Pi.one_apply, localSubspace_translate_one, and_self]
  | cons b l ih =>
    intro p
    simp only [List.map_cons, List.prod_cons]
    rw [R.act_mul, Pi.mul_apply, localSubspace_translate_mul, localSubspace_translate_mul]
    obtain ⟨h1, h2⟩ := ih (R.act p (Pi.mulSingle b (g b)))
    obtain ⟨h3, h4⟩ := one_move R h p b a (g b)
    rw [h1, h2, h3, h4]; exact ⟨rfl, rfl⟩
theorem prod_at (g : GG c.v) (a : c.ι) (l : List c.ι) (hl : l.Nodup) :
    (l.map fun b => (Pi.mulSingle b (g b) : GG c.v)).prod a = if a ∈ l then g a else 1 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.prod_cons, Pi.mul_apply]
    rw [ih hl.2]
    by_cases hab : a = b
    · subst hab; rw [Pi.mulSingle_eq_same, if_neg hl.1, mul_one, if_pos List.mem_cons_self]
    · rw [Pi.mulSingle_eq_of_ne hab, one_mul]
      simp only [List.mem_cons, hab, false_or]
theorem all_move (h : ModuliProblemHypotheses) (g : GG c.v) (a : c.ι) (p : R.P) :
    R.W₁ (R.act p g) a = mvW (g a) (R.W₁ p a) ∧ R.W₂ (R.act p g) a = mvW (g a) (R.W₂ p a) := by
  have e : (Finset.univ.toList.map fun b => (Pi.mulSingle b (g b) : GG c.v)).prod = g := funext fun a => by
    rw [prod_at g a _ (Finset.nodup_toList _), if_pos (Finset.mem_toList.2 (Finset.mem_univ a))]
  have := list_move R h g a Finset.univ.toList p
  rw [e] at this
  exact this
theorem app_inj {R0 : Type} [CommRing R0] {g g' : ℕ} {X : AbS R0 g} {Y : AbS R0 g'} (θ : Hom X Y)
    [IsIso (Hom.m θ)] {T : SmallScheme₄} (t : T ⟶ Sp R0) : Function.Injective (Hom.app θ t) := fun x y hxy => by
  have := congrArg Subtype.val hxy
  rw [Hom.app_val, Hom.app_val] at this
  exact Subtype.ext ((cancel_mono _).1 this)
theorem conn_eq {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {A A' : Type} [AddCommGroup A] [AddCommGroup A']
    (s : VLf u →+ A) (s' : VLf u →+ A') (f : A →+ A') (hf : Function.Injective f) (h : ∀ y, f (s y) = s' y) :
    IwahoriModel.conn s = IwahoriModel.conn s' := by
  apply le_antisymm
  · exact conn_le s s' f 1 (by simp) fun y => by rw [one_smul]; exact h y
  · intro y hy t
    have hy' : ∀ a : DefiniteUnitaryGroup.Ew E u, s' (a • y) = 0 := hy
    exact hf (by rw [h, hy', map_zero])
theorem sim_eq (a : c.ι) (p p' : R.P) (hs : R.Sim a p p') : R.W₁ p a = R.W₁ p' a ∧ R.W₂ p a = R.W₂ p' a := by
  obtain ⟨θ, hi, -, -, -, hpt, -⟩ := hs
  have : IsIso (Hom.m θ) := hi
  exact ⟨congrArg IwahoriModel.perp (conn_eq _ _ _ (app_inj θ _) fun y => (hpt y).2),
    conn_eq _ _ _ (app_inj θ _) fun y => (hpt y).1⟩
theorem red_eq {p q : R.P} {a' : c.ι} {r : ℕ} {δ : LocalGL₃ (c.v a')} {φ φ' : Hom (R.u p).X (R.u q).X}
    (h1 : IsReductionAtPlace c a' r δ (R.u p) (R.u q) (R.sp p) (R.sp q) φ)
    (h2 : IsReductionAtPlace c a' r δ (R.u p) (R.u q) (R.sp p) (R.sp q) φ') : φ = φ' := by
  have key : ∀ (n : ℕ) (x : (R.u p).X.P c.κ), 0 < n → n • x = 0 → Hom.app (φ - φ') _ x = 0 := by
    intro n x hn hx
    obtain ⟨y, rfl⟩ := R.specializationSurjTorsion p n x hn hx
    have e : (c.lw a').inc δ • ((c.lw a').inc δ⁻¹ • y) = y := by
      rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
    rw [Hom.app_sub, ← e, h1.pin, h2.pin, sub_self]
  have hq : ∃ q : ℕ, q.Prime ∧ (q : c.κ) ≠ 0 := by
    by_cases h2' : (2 : c.κ) = 0
    · refine ⟨3, Nat.prime_three, ?_⟩
      have e3 : ((3 : ℕ) : c.κ) = 2 + 1 := by norm_num
      rw [e3, h2', zero_add]; exact one_ne_zero
    · exact ⟨2, Nat.prime_two, by exact_mod_cast h2'⟩
  obtain ⟨q, hqp, hq0⟩ := hq
  have := _root_.UnitaryShimuraModels.AbelianSchemeRigidity.rigid_tor c.κ _ _ _ _ (φ - φ') q hqp hq0 fun n x hx =>
    key (q ^ (n + 1)) x (pow_pos hqp.pos _) (by rw [pow_succ', mul_smul, hx, smul_zero])
  exact sub_eq_zero.1 this
theorem refl_sim (a : c.ι) (p : R.P) : R.Sim a p p := by
  refine ⟨Hom.id _, by rw [Hom.m_id]; infer_instance, fun b => by rw [Hom.comp_id, Hom.id_comp],
    fun T s x y => by simp only [Hom.app_id, one_smul],
    ⟨fun j => by rw [Hom.app_id, one_smul], fun s => by rw [Hom.app_id, one_smul]⟩,
    fun y => by simp only [Hom.app_id, and_self], fun a' _ b _ _ φ φ' h1 h2 => ?_⟩
  rw [red_eq R h1 h2, Hom.comp_id]
  exact ⟨IwahoriModel.OrderActionQuasiInverse.dividesAt_refl c.L _ _, IwahoriModel.OrderActionQuasiInverse.dividesAt_refl c.L _ _⟩
end InfiniteLevelSubspaces
open InfiniteLevelSubspaces in
theorem infiniteLevelSubspacesExist_of (h : ModuliProblemHypotheses) (hm : ModelSchemeHypotheses) : InfiniteLevelSubspacesExist := fun c R =>
  { W₁_act := fun p g a => (all_move R h g a p).1
    W₂_act := fun p g a => (all_move R h g a p).2
    ord := fun p a ho => (rsysWAtPoint R h a p).2.2.2.2.1 ho
    non := fun p a ho => (rsysWAtPoint R h a p).2.2.2.2.2 ho
    refl := refl_sim R
    sim := sim_eq R }
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf AbelianSchemeWithAction Tgt IsRed IsPrimaryPointsMarking HasBoundedDenominators SameInv DegOne SplitPlaceIdempotents)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom orderActionOnPoints)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace KernelComparisonAtReduction
set_option linter.unusedSectionVars false
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {R : Type} [CommRing R] {g : ℕ}

theorem app_id {X : AbS R g} {T : SmallScheme₄} (t : T ⟶ Sp R) (x : X.Pt t) : Hom.app (Hom.id X) t x = x :=
  Subtype.ext (Category.comp_id _)

theorem lin_app {X Y : AbelianSchemeWithAction O R g} {θ : Hom X.X Y.X} (hθ : IsOrderLinearHom X.i Y.i θ) (b : O) {T : SmallScheme₄} {t : T ⟶ Sp R}
    (x : X.X.Pt t) : Hom.app θ t (orderActionOnPoints X.i b x) = orderActionOnPoints Y.i b (Hom.app θ t x) := by
  have := congrArg (fun φ => Hom.app φ t x) (hθ b)
  simpa only [Hom.comp_app] using this

theorem primary_app_of_linear (L : SplitPlaceIdempotents O W) (w : W) {X Y : AbelianSchemeWithAction O R g} {θ : Hom X.X Y.X} (hθ : IsOrderLinearHom X.i Y.i θ) {T : SmallScheme₄}
    {t : T ⟶ Sp R} {x : X.X.Pt t} (h : L.IsPrimaryPoint X w x) : L.IsPrimaryPoint Y w (Hom.app θ t x) := by
  obtain ⟨n, h1, h2⟩ := h
  exact ⟨n, by rw [← map_nsmul, h1, map_zero], by rw [← lin_app hθ, h2, map_zero]⟩

theorem lin_comp {X Y Z : AbelianSchemeWithAction O R g} {f : Hom Y.X Z.X} {θ : Hom X.X Y.X} (hf : IsOrderLinearHom Y.i Z.i f)
    (hθ : IsOrderLinearHom X.i Y.i θ) : IsOrderLinearHom X.i Z.i (Hom.comp f θ) := by
  intro b
  apply Hom.ext'
  have h1 := congrArg Hom.m (hf b)
  have h2 := congrArg Hom.m (hθ b)
  simp only [Hom.comp_m] at h1 h2 ⊢
  rw [← Category.assoc, h2, Category.assoc, h1, Category.assoc]

theorem ker_iff [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [IsNoetherianRing R] (L : SplitPlaceIdempotents O W) (w : W)
    {X Y₁ Y₂ : AbelianSchemeWithAction O R g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X}
    (h1 : IsOrderLinearHom X.i Y₁.i f₁) (h2 : IsOrderLinearHom X.i Y₂.i f₂) (he : L.Eqv w f₁ f₂) {A : Type} [CommRing A] [Algebra R A]
    (x : X.X.P A) (hx : L.IsPrimaryPoint X w x) : Hom.app f₁ _ x = 0 ↔ Hom.app f₂ _ x = 0 :=
  ⟨fun h => (IwahoriModel.OrderActionQuasiInverse.kernelAt_le_of_dividesAt L h2 he.1 A x ⟨h, hx⟩).1, fun h => (IwahoriModel.OrderActionQuasiInverse.kernelAt_le_of_dividesAt L h1 he.2 A x ⟨h, hx⟩).1⟩

def CommonL : Prop := ∀ (c : AllPlacesAboveLSetting) (R : GoodReductionInfiniteLevelPoints c) (Jf : c.ι → Finset ℕ) (X : FlagLevelScheme c (sJ Jf)) (M : ModelBaseChange₃ c.toCy X.toXL₀.f)
  (pt : R.P → M.A.Pt), OkJ Jf → R.IsPtM M pt → ∀ (p : R.P) (K : IsogenyChainsAtPoint X c.sκ (M.uq (pt p).red)) (a : c.ι),
  ∃ θ : Hom (R.u p).X K.u.X, IsIso (Hom.m θ) ∧ IsOrderLinearHom (R.u p).ι K.u.ι θ ∧
    ∀ b ∈ Jf a, ∃ φ, R.Red p a 1 (c.dl a b) φ ∧
      c.L.Eqv (c.w a) (X := toAbelianSchemeWithAction (R.u p)) (Y₁ := ((K.C a).y b).Y) (Y₂ := toAbelianSchemeWithAction (R.u _)) (Hom.comp ((K.C a).y b).f θ) φ ∧
      c.L.Eqv (c.L.c (c.w a)) (X := toAbelianSchemeWithAction (R.u p)) (Y₁ := ((K.C a).y b).Y) (Y₂ := toAbelianSchemeWithAction (R.u _))
        (Hom.comp ((K.C a).y b).f θ) φ

theorem kerCmp_of (hd : DK) (hc : CommonL) : TypeFromKernelComparison.KerCmp := by
  intro c R Jf X M pt hJ hM p K a b b' hb hb' φ φ' hφ hφ'
  obtain ⟨θ, hi, l1, hE⟩ := hc c R Jf X M pt hJ hM p K a
  have := hi
  have l2 := InversePointMap.linear_inverseHom θ l1
  have e2 := InversePointMap.comp_inverseHom θ
  set θ' := InversePointMap.inverseHom θ
  have key : ∀ u, (u = c.w a ∨ u = c.L.c (c.w a)) → ∀ d ∈ Jf a, ∀ ψ, R.Red p a 1 (c.dl a d) ψ →
      ∀ x₀ : (toAbelianSchemeWithAction (R.u p)).X.P c.κ, c.L.IsPrimaryPoint (toAbelianSchemeWithAction (R.u p)) u x₀ →
      (Hom.app ((K.C a).y d).f _ (Hom.app θ _ x₀) = 0 ↔ Hom.app ψ _ x₀ = 0) := by
    intro u hu d hdJ ψ hψ x₀ hx
    rw [← Hom.comp_app]
    have lf := KernelComparisonAtReduction.lin_comp (X := toAbelianSchemeWithAction (R.u p)) (Y := toAbelianSchemeWithAction K.u) ((K.C a).typ d hdJ).2.lin l1
    obtain ⟨φ₀, h₀, hE₁, hE₂⟩ := hE d hdJ
    have Q := fun (ψ₁ ψ₂ : Hom (R.u p).X (R.u (R.mv p a (c.dl a d))).X) (h₁ : R.Red p a 1 (c.dl a d) ψ₁)
      (h₂ : R.Red p a 1 (c.dl a d) ψ₂) =>
      (hd.rsysQ _ _ c.L _ c.κ _ (c.v a) (c.w a) _ (TypeFromKernelComparison.sysAt R a) (TypeFromKernelComparison.l_zero c.toCy) (c.lw a).deg c.ht p).2.2
        (c.dl a d) (c.dl a d) 1 ψ₁ ψ₂ (TypeFromKernelComparison.vertex_matrix_bounded a d) (TypeFromKernelComparison.vertex_matrix_bounded a d) h₁.red h₂.red
    rcases hu with rfl | rfl
    · rw [KernelComparisonAtReduction.ker_iff c.L _ lf h₀.red.atPlace₃.lin hE₁ x₀ hx]
      exact ⟨fun h => (Q ψ φ₀ hψ h₀).1.2 subset_rfl x₀ hx h, fun h => (Q φ₀ ψ h₀ hψ).1.2 subset_rfl x₀ hx h⟩
    · rw [KernelComparisonAtReduction.ker_iff c.L _ lf h₀.red.atPlace₃.lin hE₂ x₀ hx]
      exact ⟨fun h => (Q φ₀ ψ h₀ hψ).2.1.2 subset_rfl x₀ hx h, fun h => (Q ψ φ₀ hψ h₀).2.1.2 subset_rfl x₀ hx h⟩
  have back : ∀ x : (toAbelianSchemeWithAction K.u).X.P c.κ, Hom.app θ _ (Hom.app θ' _ x) = x := fun x => by
    rw [← Hom.comp_app, e2, KernelComparisonAtReduction.app_id]
  constructor
  · constructor
    · rintro ⟨x, hx, h1, h2⟩
      have hx₀ := KernelComparisonAtReduction.primary_app_of_linear c.L _ (X := toAbelianSchemeWithAction K.u) (Y := toAbelianSchemeWithAction (R.u p)) l2 hx
      refine ⟨_, hx₀, ?_, ?_⟩
      · rw [← key _ (Or.inl rfl) b' hb' φ' hφ' _ hx₀, back]; exact h1
      · rw [Ne, ← key _ (Or.inl rfl) b hb φ hφ _ hx₀, back]; exact h2
    · rintro ⟨x₀, hx, h1, h2⟩
      refine ⟨_, KernelComparisonAtReduction.primary_app_of_linear c.L _ (X := toAbelianSchemeWithAction (R.u p)) (Y := toAbelianSchemeWithAction K.u) l1 hx, ?_, ?_⟩
      · exact (key _ (Or.inl rfl) b' hb' φ' hφ' _ hx).2 h1
      · exact fun h => h2 ((key _ (Or.inl rfl) b hb φ hφ _ hx).1 h)
  · constructor
    · rintro ⟨x, hx, h1, h2⟩
      have hx₀ := KernelComparisonAtReduction.primary_app_of_linear c.L _ (X := toAbelianSchemeWithAction K.u) (Y := toAbelianSchemeWithAction (R.u p)) l2 hx
      refine ⟨_, hx₀, ?_, ?_⟩
      · rw [← key _ (Or.inr rfl) b hb φ hφ _ hx₀, back]; exact h1
      · rw [Ne, ← key _ (Or.inr rfl) b' hb' φ' hφ' _ hx₀, back]; exact h2
    · rintro ⟨x₀, hx, h1, h2⟩
      refine ⟨_, KernelComparisonAtReduction.primary_app_of_linear c.L _ (X := toAbelianSchemeWithAction (R.u p)) (Y := toAbelianSchemeWithAction K.u) l1 hx, ?_, ?_⟩
      · exact (key _ (Or.inr rfl) b hb φ hφ _ hx).2 h1
      · exact fun h => h2 ((key _ (Or.inr rfl) b' hb' φ' hφ' _ hx).1 h)

end KernelComparisonAtReduction
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf AbelianSchemeWithAction Tgt IsRed IsLinearQuasiInvertible IsPol SplitPlaceIdempotents LocalIsogenyCalculus IsoBy)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom orderActionOnPoints)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace DeltaIntegralDeterminant
set_option linter.unusedSectionVars false
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {R : Type} [CommRing R] [IsNoetherianRing R] {g : ℕ} (L : SplitPlaceIdempotents O W)

theorem act_one (X : AbelianSchemeWithAction O R g) : End.h (X.i 1) = Hom.id X.X := by
  rw [map_one]; rfl

theorem dvdAt_of_comp_eq₂ (k : LocalIsogenyCalculus) (w : W) {X Y₁ Y₂ : AbelianSchemeWithAction O R g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (ρ : Hom Y₁.X Y₂.X)
    (e : Hom.comp ρ f₁ = f₂) : L.DividesAtPlace w f₁ f₂ :=
  ⟨1, ρ, ((k.dv O W L g R).1 w).1, by rw [act_one, Hom.comp_id, e]⟩

theorem eqv_of (k : LocalIsogenyCalculus) (w : W) {X Y₁ Y₂ : AbelianSchemeWithAction O R g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (ρ : Hom Y₁.X Y₂.X)
    (hi : IsIso (Hom.m ρ)) (e : Hom.comp ρ f₁ = f₂) : L.Eqv w f₁ f₂ :=
  ⟨dvdAt_of_comp_eq₂ L k w ρ e, dvdAt_of_comp_eq₂ L k w (InversePointMap.inverseHom ρ) (by
    rw [← e, ← Hom.comp_assoc, InversePointMap.inverseHom_comp, Hom.id_comp])⟩

theorem dvdAt_trans₃ (k : LocalIsogenyCalculus) (w : W) {X Y₁ Y₂ Y₃ : AbelianSchemeWithAction O R g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} {f₃ : Hom X.X Y₃.X}
    (q₁ : IsLinearQuasiInvertible f₁) (q₂ : IsLinearQuasiInvertible f₂) (q₃ : IsLinearQuasiInvertible f₃) (h₁ : L.DividesAtPlace w f₁ f₂) (h₂ : L.DividesAtPlace w f₂ f₃) : L.DividesAtPlace w f₁ f₃ := by
  have K := (k.dv O W L g R).2.2.2.2.2 w X
  have a := (K Y₁ Y₂ f₁ f₂ q₁ q₂.1).1.1 h₁
  have b := (K Y₂ Y₃ f₂ f₃ q₂ q₃.1).1.1 h₂
  exact (K Y₁ Y₃ f₁ f₃ q₁ q₃.1).1.2 fun T _ _ x hx => b T x (a T x hx)

theorem mul_zero' (X : AbelianSchemeWithAction O R g) : L.mul X 0 = Hom.id X.X := by
  simp only [SplitPlaceIdempotents.mul, pow_zero, one_nsmul]

theorem atW_zero_of_leftInverse (k : LocalIsogenyCalculus) (w : W) {X Y : AbelianSchemeWithAction O R g} {c c'} {θ : Hom X.X Y.X} {θi : Hom Y.X X.X}
    (e : Hom.comp θi θ = Hom.id _) (l : IsOrderLinearHom X.i Y.i θ) (m : IwahoriModel.Mult c c' θ 1) : L.AtW w 0 c c' θ where
  lin := l
  qi := ⟨θi, by rw [mul_zero, mul_zero']; exact e⟩
  mult := by rw [mul_zero, pow_zero]; exact m
  off u _ _ := by
    rw [mul_zero']
    exact ⟨dvdAt_of_comp_eq₂ L k u θi e, dvdAt_of_comp_eq₂ L k u θ (Hom.comp_id _)⟩

theorem comp_mul {X Y : AbelianSchemeWithAction O R g} (θ : Hom X.X Y.X) (r : ℕ) :
    Hom.comp (L.mul Y r) θ = Hom.comp θ (L.mul X r) := by
  rw [Hom.nsmul_id_comp, Hom.comp_nsmul_id]

theorem ends [IsLocalRing R] (k : LocalIsogenyCalculus) (w : W) {t : ℕ} (ht : ¬ L.l ∣ t) {X X' Y Y' : AbelianSchemeWithAction O R g} {c c' e e'}
    {θ : Hom X.X X'.X} {θi : Hom X'.X X.X} (e₁ : Hom.comp θi θ = Hom.id _) (l : IsOrderLinearHom X.i X'.i θ)
    (m : IwahoriModel.Mult c c' θ 1) {f : Hom X'.X Y'.X} {φ : Hom X.X Y.X} (p : IsPol Y e t) (p' : IsPol Y' e' t) {b : ℕ}
    (hb : b = 0 ∨ b = 2 * Rank.r) (hf : L.IsIsogenyOfHeckeType w (2 * Rank.r - b) c' e' f) (hφ : L.AtW w 1 c e φ)
    (dφ : L.DividesAtPlace w φ (L.mul X 1)) (gφ : L.HasKernelDegreeAtPlace w φ b) (hX : L.HasKernelDegreeAtPlace w (L.mul X 1) (2 * Rank.r)) (u : W) :
    L.Eqv u (Hom.comp f θ) φ := by
  have aθ : L.AtW w 0 c c' θ := atW_zero_of_leftInverse L k w e₁ l m
  have A := k.atPlace₃ O W L g R w
  have qθ : IsLinearQuasiInvertible θ := ((A X X' Y' c c' e').2 0 θ aθ).1
  have qf : IsLinearQuasiInvertible f := ((A X' Y' Y' c' e' e').2 1 f hf.toAtW).1
  have qφ : IsLinearQuasiInvertible φ := ((A X Y Y c e e).2 1 φ hφ).1
  have af : L.AtW w 1 c e' (Hom.comp f θ) := ((A X X' Y' c c' e').2 0 θ aθ).2.2.2.1 1 f hf.toAtW
  have qc : IsLinearQuasiInvertible (Hom.comp f θ) := ((A X Y' Y' c e' e').2 1 _ af).1
  have qm : ∀ r, IsLinearQuasiInvertible (X := X) (Y := X) (L.mul X r) := fun r => ((A X X X c c c).2 r _ ((A X X X c c c).1 r)).1
  have qm' : IsLinearQuasiInvertible (X := X') (Y := X') (L.mul X' 1) := ((A X' X' X' c' c' c').2 1 _ ((A X' X' X' c' c' c').1 1)).1
  have G := k.dg O W L g R w X
  have g0 : L.HasKernelDegreeAtPlace w θ 0 := (G X' X' θ qθ).2.2.2.2.1.2 (dvdAt_of_comp_eq₂ L k w θi e₁)
  have gc : L.HasKernelDegreeAtPlace w (Hom.comp f θ) (0 + (2 * Rank.r - (2 * Rank.r - b))) :=
    (G X' Y' θ qθ).2.2.1 f _ _ qf g0 hf.dg
  have hw : L.Eqv w (Hom.comp f θ) φ := by
    rcases hb with rfl | rfl
    · have qi : IsLinearQuasiInvertible (X := X) (Y := X) (Hom.id X.X) := mul_zero' L X ▸ qm 0
      rw [show 0 + (2 * Rank.r - (2 * Rank.r - 0)) = 0 by omega] at gc
      exact ⟨dvdAt_trans₃ L k w qc qi qφ ((G Y' Y' _ qc).2.2.2.2.1.1 gc) (dvdAt_of_comp_eq₂ L k w φ (Hom.comp_id _)),
        dvdAt_trans₃ L k w qφ qi qc ((G Y Y _ qφ).2.2.2.2.1.1 gφ) (dvdAt_of_comp_eq₂ L k w _ (Hom.comp_id _))⟩
    · rw [show 0 + (2 * Rank.r - (2 * Rank.r - 2 * Rank.r)) = 2 * Rank.r by omega] at gc
      have d1 : L.DividesAtPlace w (Y₂ := X') (Hom.comp f θ) (Hom.comp (L.mul X' 1) θ) :=
        (((k.dv O W L g R).2.2.2.2.2 w X' Y' X' f _ qf qm'.1).2.1 X θ qθ).2 hf.dv
      have d2 : L.DividesAtPlace w (Y₁ := X') (Y₂ := X) (Hom.comp (L.mul X' 1) θ) (L.mul X 1) :=
        dvdAt_of_comp_eq₂ L k w θi (by rw [comp_mul, ← Hom.comp_assoc, e₁, Hom.id_comp])
      have d3 := dvdAt_trans₃ L k w qc ((k.dv O W L g R).2.2.1 X X' X' θ _ qθ qm') (qm 1) d1 d2
      have d4 := ((G Y' X _ qc).2.2.2.1 _ _ _ (qm 1) gc hX d3).2 rfl
      have d5 := ((G Y X _ qφ).2.2.2.1 _ _ _ (qm 1) gφ hX dφ).2 rfl
      exact ⟨dvdAt_trans₃ L k w qc (qm 1) qφ d3 d5, dvdAt_trans₃ L k w qφ (qm 1) qc dφ d4⟩
  obtain ⟨η, hi, -, -, he⟩ := (k.fw O W L g R w 1 t X Y' Y c e' e _ φ ht p' p).2 af hφ (Or.inl hw)
  exact eqv_of L k u η hi he

variable {c : AllPlacesAboveLSetting}
theorem valuation_dl_entry_le_one (a : c.ι) (b : ℕ) (i j : Fin (2 * Rank.r)) : Valued.v ((c.dl a b).val i j) ≤ 1 := by
  simp only [AllPlacesAboveLSetting.dl, dlt, diagonalPrimePowers]
  by_cases h : i = j
  · subst h; rw [Matrix.diagonal_apply_eq]
    split_ifs
    · simp
    · rw [zpow_one]; exact TypeFromKernelComparison.v_l_le a
  · rw [Matrix.diagonal_apply_ne _ h]; simp

theorem valuation_pow_mul_det_inv_dl (a : c.ι) {b : ℕ} (hb : b = 0 ∨ b = 2 * Rank.r) :
    Valued.v ((c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a)) ^ (2 * Rank.r * 1) * (c.dl a b)⁻¹.val.det) = WithZero.exp (-(b : ℤ)) := by
  have hl : (c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a)) ≠ 0 := JumpCoordinateCovering.l_ne' (c.lw a).deg
  show Valued.v ((c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a)) ^ (2 * Rank.r * 1) * (Matrix.diagonal fun i : Fin (2 * Rank.r) =>
    (c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v a)) ^ (-(if i.val < b then (0 : ℤ) else 1))).det) = _
  rw [Matrix.det_diagonal, mul_one]
  rcases hb with rfl | rfl
  · simp [hl]
  · simp only [Fin.is_lt, if_true, neg_zero, zpow_zero, Finset.prod_const_one, mul_one, map_pow, (c.lw a).deg.2]
    rw [← WithZero.exp_nsmul]; simp

end DeltaIntegralDeterminant
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct Matrix
noncomputable section
namespace UnitaryVanishing.StepDegreeTangentBound
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {κ : Type} [Field κ] [IsAlgClosed κ] {g : ℕ}
theorem tan_le (K : IwahoriModel.LocalIsogenyCalculus) (hl : (L.l : κ) = 0) (w : W) (X Y : AbelianSchemeWithAction O κ g) (d : X.X.Lie) (ρ : Hom X.X Y.X)
    (hρ : IsOrderLinearHom X.i Y.i ρ) (N : ℕ) (hN : L.HasKernelDegreeAtPlace w ρ N) (hlt : N < 2) : Module.finrank κ (L.TangentKernelAt w X d ρ) ≤ 1 := by
  by_contra hc
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (R := κ) (M := L.TangentKernelAt w X d ρ) (n := 2) (not_le.1 hc)
  obtain ⟨X', ⟨τ⟩⟩ := (K.tw O W L g κ hl).1 1 X
  have hT := ((K.dz O W L g κ hl w X X' τ d).2.1 Y ρ hρ).1
  have h := IwahoriModel.ModuliPoints.tangent_lower_bound_holds κ L.l g (L.l ^ N) 2 X.X d (L.KernelAtPlace w ρ) (fun i => (f i : d.V)) L.prime hl
    (IwahoriModel.FrobeniusKernelOrder.kernelAt_isGrp (L := L) X w ρ) hN (hf.map' _ (Submodule.ker_subtype _)) (fun i => (hT _).1 (f i).2)
  have h1 := Nat.pow_le_pow_right L.prime.pos (show N ≤ 1 by omega)
  have h2 := Nat.pow_lt_pow_right L.prime.one_lt (show 1 < 2 by norm_num)
  omega
variable {w : W} {t : ℕ} {X : AbelianSchemeWithAction O κ g} {c : Cl.Pic X.X.A} {J : Finset ℕ}
theorem chain_step_isogeny_degree (K : IwahoriModel.LocalIsogenyCalculus) (C : IsogenyChainAtPlace L w t X c J) {a a' : ℕ} (b : O) (ρ : Hom (C.y a).Y.X (C.y a').Y.X)
    (ha : a ∈ J) (ha' : a' ∈ J) (hb : L.IsUnitAtPlace w b)
    (hc : Hom.comp (C.y a').f (End.h (X.i b)) = Hom.comp ρ (C.y a).f) :
    IsLinearQuasiInvertible ρ ∧ L.HasKernelDegreeAtPlace w ρ (a' - a) ∧ a ≤ a' := by
  have hdv := K.dv O W L g κ
  have hQ : ∀ a ∈ J, IsLinearQuasiInvertible (C.y a).f := fun a ha =>
    ((K.atPlace₃ O W L g κ w X (C.y a).Y X c (C.y a).c c).2 1 _ (C.typ a ha).2.toAtW).1
  have hbQ : IsLinearQuasiInvertible (X := X) (Y := X) (End.h (X.i b)) := hdv.2.1 X b ((hdv.1 w).2.2.2.2.1 b hb)
  have hcQ : IsLinearQuasiInvertible (Hom.comp ρ (C.y a).f) := hc ▸ hdv.2.2.1 _ _ _ _ _ hbQ (hQ a' ha')
  have hρ : IsLinearQuasiInvertible ρ := (hdv.2.2.2.2.1 X (C.y a).Y (C.y a').Y (C.y a).f ρ ρ (hQ a ha)).2.2.1 hcQ
  have hdg : ∀ a ∈ J, L.HasKernelDegreeAtPlace w (C.y a).f a := fun a ha => by
    have := (C.typ a ha).2.dg
    rwa [Nat.sub_sub_self (C.typ a ha).1] at this
  obtain ⟨d, hd⟩ := (K.dg O W L g κ w (C.y a).Y (C.y a').Y (C.y a').Y ρ hρ).1
  have h1 := (K.dg O W L g κ w X (C.y a).Y (C.y a').Y (C.y a).f (hQ a ha)).2.2.1 ρ a d hρ (hdg a ha) hd
  have h2 := (K.dg O W L g κ w X X (C.y a').Y _ hbQ).2.2.1 (C.y a').f 0 a' (hQ a' ha')
    ((K.dg O W L g κ w X X X _ hbQ).2.2.2.2.2 b hb) (hdg a' ha')
  rw [hc] at h2
  have := (K.dg O W L g κ w X (C.y a').Y X (Hom.comp ρ (C.y a).f) hcQ).2.1 _ _ h1 h2
  refine ⟨hρ, ?_, by omega⟩
  convert hd using 1; omega
end UnitaryVanishing.StepDegreeTangentBound
end
end

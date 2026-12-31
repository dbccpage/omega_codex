import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.TowerPoints
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.OrdersAndHeight
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.PairingsIsogenyAdjoints
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ObjectDescent
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HodgeBundleFrames
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.QuotientExistence
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.FrobeniusKernel
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.PrimeOrderDichotomy
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.PlacesAndUnits
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.SpecialisationMaps
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.InfiniteLevelPoints
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.GL4Generation
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.Statement
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HomomorphismBaseChange
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.DiscreteValuationCompletion
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.Defs
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.PolarizationKernel
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.DescentFromPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel _root_.IwahoriModel.OrderActionQuasiInverse _root_.IwahoriModel.IsogenyDegreeFrobenius _root_.IwahoriModel.KernelSplittingProjector
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {X Y₁ Y₂ Z : AbelianSchemeWithAction O κ g}
theorem primaryAt_action_over_field {u : W} {S : SmallScheme₄} {t : S ⟶ Sp κ} {x : X.X.Pt t} (b : O) (h : L.IsPrimaryPoint X u x) : L.IsPrimaryPoint X u (orderActionOnPoints X.i b x) := by
  obtain ⟨n, h1, h2⟩ := h
  refine ⟨n, ?_, ?_⟩
  · simp only [orderActionOnPoints] at *
    rw [← map_nsmul, h1, map_zero]
  · rw [← pt_mul, mul_comm, pt_mul, h2]; simp only [orderActionOnPoints]; exact map_zero _
theorem primaryAt_of_primaryAt_map_of_ker {u : W} {π : Hom X.X Z.X} (hl : IsOrderLinearHom X.i Z.i π) (hk : ∀ y : X.X.P κ, Hom.app π _ y = 0 → L.IsPrimaryPoint X u y)
    {y : X.X.P κ} (h : L.IsPrimaryPoint Z u (Hom.app π _ y)) : L.IsPrimaryPoint X u y := by
  obtain ⟨n, h1, h2⟩ := h
  obtain ⟨m, a1, -⟩ := hk (L.l ^ n • y) (by rw [map_nsmul, h1])
  obtain ⟨m', -, b2⟩ := hk (orderActionOnPoints X.i ((1 - L.e u) ^ n) y) (by rw [app_act hl, h2])
  refine ⟨(m' + n) + (m + n), ?_, ?_⟩
  · rw [pow_add _ (m' + n), mul_smul, pow_add _ m n, mul_smul, a1, smul_zero]
  · rw [add_comm, pow_add _ (m + n), pow_add _ m' n, pt_mul, pt_mul, b2]; simp only [orderActionOnPoints]; exact map_zero _
theorem divides_iff_kernel_le (K : LocalIsogenyCalculus) {u : W} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (q : IsLinearQuasiInvertible f₁) (l : IsOrderLinearHom X.i Y₂.i f₂) :
    L.DividesAtPlace u f₁ f₂ ↔ (L.KernelAtPlace u f₁).le (L.KernelAtPlace u f₂) := ((K.dv O W L g κ).2.2.2.2.2 u X Y₁ Y₂ f₁ f₂ q l).1
theorem orderLinear_id (X : AbelianSchemeWithAction O κ g) : IsOrderLinearHom X.i X.i (Hom.id X.X) := fun _ => by rw [Hom.comp_id, Hom.id_comp]
theorem triv_of (K : LocalIsogenyCalculus) {u : W} {f : Hom X.X Y₁.X} (q : IsLinearQuasiInvertible f) (h : L.HasKernelDegreeAtPlace u f 0) {T : Type} [CommRing T] [Algebra κ T]
    {x : X.X.P T} (hx : L.KernelAtPlace u f T x) : x = 0 := by
  have d := ((K.dg O W L g κ u X Y₁ X f q).2.2.2.2.1).1 h
  have := (divides_iff_kernel_le L K q (orderLinear_id X)).1 d T x hx
  simpa [Hom.app_id] using this.1
theorem eq_zero_of_unitAt_of_localIsogenyCalculus (K : LocalIsogenyCalculus) {u : W} {b : O} (hb : L.IsUnitAtPlace u b) {x : X.X.P κ} (h : L.IsPrimaryPoint X u x)
    (h0 : orderActionOnPoints X.i b x = 0) : x = 0 := by
  have q := q_act X (IwahoriModel.PlacesAboveResidueChar.ne_zero_of_unitAt L u hb)
  exact triv_of L K q ((K.dg O W L g κ u X X X _ q).2.2.2.2.2 b hb) ⟨h0, h⟩
theorem act_sub' {A : AbS κ g} (i : O →+* End A) (b : O) {S : SmallScheme₄} {t : S ⟶ Sp κ} (x y : A.Pt t) :
    orderActionOnPoints i b (x - y) = orderActionOnPoints i b x - orderActionOnPoints i b y := by simp only [orderActionOnPoints]; exact map_sub _ _ _
theorem quot_int (K : LocalIsogenyCalculus) (u : W) {h₁ : Hom X.X Y₁.X} {h₂ : Hom X.X Y₂.X} (q₁ : IsLinearQuasiInvertible h₁) (l₂ : IsOrderLinearHom X.i Y₂.i h₂) :
    ∃ (Z : AbelianSchemeWithAction O κ g) (π : Hom X.X Z.X), IsLinearQuasiInvertible π ∧ ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.X.P T),
      Hom.app π _ x = 0 ↔ L.KernelAtPlace u h₁ T x ∧ Hom.app h₂ _ x = 0 := by
  obtain ⟨ψ, N, hN, e⟩ := q₁.2
  obtain ⟨c, hc⟩ := exists_proj L u hN
  have key := kernelAt_iff_app_eq_zero_and_act_eq L hc (ker_kill e)
  obtain ⟨d₀⟩ := (lieEx_holds κ g X.X).1
  obtain ⟨d, hd⟩ := exists_degreeAt₂ L K u h₁ q₁
  obtain ⟨n', -, ho⟩ := (K.fs κ g X.X d₀ _ _ hd).1 g Y₂.X h₂
  have gp : ((L.KernelAtPlace u h₁).ker h₂).IsGrp := fun T _ _ => ⟨⟨IwahoriModel.IsogenyDegreeAtPlace.kernelAt_zero L u h₁ T, map_zero _⟩, fun x y hx hy => by
    obtain ⟨a₁, a₂⟩ := (key T x).1 hx.1
    obtain ⟨b₁, b₂⟩ := (key T y).1 hy.1
    exact ⟨(key T _).2 ⟨by rw [map_sub, a₁, b₁, sub_zero], by rw [act_sub', a₂, b₂]⟩, by rw [map_sub, hx.2, hy.2, sub_zero]⟩⟩
  obtain ⟨Z, π, π', hl, he, hk⟩ := K.qt O g κ X _ n' N gp ho hN (fun T _ _ x hx => ⟨ker_kill e T x hx.1.1, fun b => by
    obtain ⟨a₁, a₂⟩ := (key T x).1 hx.1
    exact ⟨(key T _).2 ⟨by rw [app_act q₁.1, a₁]; simp only [orderActionOnPoints]; exact map_zero _,
      by rw [← pt_mul, mul_comm, pt_mul, a₂]⟩, by rw [app_act l₂, hx.2]; simp only [orderActionOnPoints]; exact map_zero _⟩⟩)
  exact ⟨Z, π, ⟨hl, π', N, hN, he⟩, hk⟩
variable {Z' : AbelianSchemeWithAction O κ g}
theorem int_triv (K : LocalIsogenyCalculus) {u : W} {h₁ : Hom X.X Y₁.X} {h₂ : Hom X.X Y₂.X} {π : Hom X.X Z.X} {a₁ : Hom Z.X Y₁.X}
    {a₂ : Hom Z.X Y₂.X} {β₁ β₂ : O} (q₁ : IsLinearQuasiInvertible h₁) (q₂ : IsLinearQuasiInvertible h₂) (qπ : IsLinearQuasiInvertible π)
    (hk : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.X.P T), Hom.app π _ x = 0 ↔ L.KernelAtPlace u h₁ T x ∧ Hom.app h₂ _ x = 0)
    (u₁ : L.IsUnitAtPlace u β₁) (u₂ : L.IsUnitAtPlace u β₂) (e₁ : Hom.comp h₁ (End.h (X.i β₁)) = Hom.comp a₁ π)
    (e₂ : Hom.comp h₂ (End.h (X.i β₂)) = Hom.comp a₂ π) {T : Type} [CommRing T] [Algebra κ T] {x : Z.X.P T}
    (hx : L.KernelAtPlace u a₁ T x) (hy : Hom.app a₂ _ x = 0) : x = 0 := by
  have qa₁ : IsLinearQuasiInvertible a₁ := q_cancel qπ (e₁ ▸ q_comp (q_act X (IwahoriModel.PlacesAboveResidueChar.ne_zero_of_unitAt L u u₁)) q₁)
  have la₂ : IsOrderLinearHom Z.i Y₂.i a₂ := lin_cancel qπ (e₂ ▸ (q_comp (q_act X (IwahoriModel.PlacesAboveResidueChar.ne_zero_of_unitAt L u u₂)) q₂).1)
  obtain ⟨Z', π₃, q₃, k₃⟩ := quot_int L K u qa₁ la₂
  have D₁ : L.DividesAtPlace u π₃ a₁ := (divides_iff_kernel_le L K q₃ qa₁.1).2 fun T _ _ y hy => ⟨((k₃ T y).1 hy.1).1.1, hy.2⟩
  have D₂ : L.DividesAtPlace u π₃ a₂ := (divides_iff_kernel_le L K q₃ la₂).2 fun T _ _ y hy => ⟨((k₃ T y).1 hy.1).2, hy.2⟩
  have E₁ : L.DividesAtPlace u (Hom.comp π₃ π) h₁ :=
    dividesAt_trans L (e₁ ▸ dividesAt_comp_right L qπ.1 D₁) ⟨β₁, Hom.id _, u₁, (Hom.id_comp _).symm⟩
  have E₂ : L.DividesAtPlace u (Hom.comp π₃ π) h₂ :=
    dividesAt_trans L (e₂ ▸ dividesAt_comp_right L qπ.1 D₂) ⟨β₂, Hom.id _, u₂, (Hom.id_comp _).symm⟩
  have q₃π := q_comp qπ q₃
  have E : L.DividesAtPlace u (Hom.comp π₃ π) π := (divides_iff_kernel_le L K q₃π qπ.1).2 fun T _ _ y hy =>
    ⟨(hk T y).2 ⟨(divides_iff_kernel_le L K q₃π q₁.1).1 E₁ T y hy, ((divides_iff_kernel_le L K q₃π q₂.1).1 E₂ T y hy).1⟩, hy.2⟩
  obtain ⟨d, hd⟩ := exists_degreeAt₂ L K u π qπ
  obtain ⟨d', hd'⟩ := exists_degreeAt₂ L K u π₃ q₃
  have le := ((K.dg O W L g κ u X Z' Z _ q₃π).2.2.2.1 π _ _ qπ (degreeAt_comp₂ L K u qπ q₃ hd hd') hd E).1
  have d0 : d' = 0 := by omega
  exact triv_of L K q₃ (d0 ▸ hd') ⟨(k₃ T x).2 ⟨hx, hy⟩, hx.2⟩
theorem no_pts (K : LocalIsogenyCalculus) {u : W} {h₁ : Hom X.X Y₁.X} {h₂ : Hom X.X Y₂.X} {π : Hom X.X Z.X} {a₁ : Hom Z.X Y₁.X}
    {β₁ : O} (qπ : IsLinearQuasiInvertible π)
    (hk : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.X.P T), Hom.app π _ x = 0 ↔ L.KernelAtPlace u h₁ T x ∧ Hom.app h₂ _ x = 0)
    (u₁ : L.IsUnitAtPlace u β₁) (e₁ : Hom.comp h₁ (End.h (X.i β₁)) = Hom.comp a₁ π)
    (H : ∀ y : X.X.P κ, L.IsPrimaryPoint X u y → Hom.app h₁ _ y = 0 → Hom.app h₂ _ y = 0) {x : Z.X.P κ}
    (hx : L.KernelAtPlace u a₁ κ x) : x = 0 := by
  obtain ⟨y, rfl⟩ := pt_surj qπ.2 x
  have py := primaryAt_of_primaryAt_map_of_ker L qπ.1 (fun y h => ((hk κ y).1 h).1.2) hx.2
  have e : Hom.app h₁ _ (orderActionOnPoints X.i β₁ y) = 0 := by
    have := congrArg (fun f => Hom.app f _ y) e₁
    simp only [Hom.comp_app] at this
    exact this.trans hx.1
  have p1 := primaryAt_action_over_field L β₁ py
  exact eq_zero_of_unitAt_of_localIsogenyCalculus L K u₁ hx.2 (by rw [← app_act qπ.1]; exact (hk κ _).2 ⟨⟨e, p1⟩, H _ p1 e⟩)
end IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel _root_.IwahoriModel.OrderActionQuasiInverse _root_.IwahoriModel.IsogenyDegreeFrobenius _root_.IwahoriModel.KernelSplittingProjector
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {X X' Y Y' : AbelianSchemeWithAction O κ g} {n : ℕ}
theorem fr_inj (τ : L.FrobeniusTwistData₃ n X X') {x : X.X.P κ} (h : Hom.app τ.F _ x = 0) : x = 0 :=
  by
  have hb : Function.Bijective τ.σ := ⟨τ.σ.injective, fun y => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq y (pow_pos L.prime.pos n)
    exact ⟨z, by rw [τ.hσ, hz]⟩⟩
  have e1 := τ.frob κ τ.σ x τ.hσ
  have e2 := τ.frob κ τ.σ (0 : X.X.P κ) τ.hσ
  rw [h] at e1
  rw [map_zero] at e2
  have h3 : spm τ.σ ≫ x.1 = spm τ.σ ≫ (0 : X.X.P κ).1 := e1.symm.trans e2
  have : IsIso (CommRingCat.ofHom τ.σ) := (ConcreteCategory.isIso_iff_bijective (CommRingCat.ofHom τ.σ)).2 hb
  have : IsIso (spm τ.σ) := inferInstance
  exact Subtype.ext ((cancel_epi _).1 h3)
variable (K : LocalIsogenyCalculus) (hl : (L.l : κ) = 0)
include K hl
theorem tq (τ : L.FrobeniusTwistData₃ n X X') : IsLinearQuasiInvertible τ.F := ((K.tw O W L g κ hl).2.2 n X X' τ).1
theorem tv (τ : L.FrobeniusTwistData₃ n X X') : IsLinearQuasiInvertible τ.V := ((K.tw O W L g κ hl).2.2 n X X' τ).2.1
theorem tm (τ : L.FrobeniusTwistData₃ n X X') (c : Cl.Pic X.X.A) : Mult c (Cl.pbc τ.gA c) τ.F (L.l ^ n) :=
  (((K.tw O W L g κ hl).2.2 n X X' τ).2.2.2.1 c).1
theorem existenceProperty (τ : L.FrobeniusTwistData₃ n X X') (τ' : L.FrobeniusTwistData₃ n Y Y') (f : Hom X.X Y.X) : ∃ f', τ.Map τ' f f' :=
  (((K.tw O W L g κ hl).2.2 n X X' τ).2.2.2.2.2.2.2 Y Y' τ').1 f
theorem map_comm_frobenius_verschiebung {τ : L.FrobeniusTwistData₃ n X X'} {τ' : L.FrobeniusTwistData₃ n Y Y'} {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X} (hm : τ.Map τ' f f') :
    Hom.comp τ'.F f = Hom.comp f' τ.F ∧ Hom.comp f τ.V = Hom.comp τ'.V f' := by
  obtain ⟨a, b, -⟩ := (((K.tw O W L g κ hl).2.2 n X X' τ).2.2.2.2.2.2.2 Y Y' τ').2.2 f f' hm
  exact ⟨a, b⟩
theorem tw_desc {Z Z' : AbelianSchemeWithAction O κ g} {τ : L.FrobeniusTwistData₃ n X X'} {τ₁ : L.FrobeniusTwistData₃ n Y Y'} {τ₂ : L.FrobeniusTwistData₃ n Z Z'} {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X}
    {h : Hom X.X Z.X} {h' : Hom X'.X Z'.X} (hf : τ.Map τ₁ f f') (hh : τ.Map τ₂ h h') (qf : IsLinearQuasiInvertible f) (lh : IsOrderLinearHom X.i Z.i h)
    {u : W} (d : L.DividesAtPlace u f' h') : L.DividesAtPlace u f h := by
  have bj : Function.Bijective τ.σ := ⟨τ.σ.injective, fun y => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq y (pow_pos L.prime.pos n)
    exact ⟨z, by rw [τ.hσ, hz]⟩⟩
  exact (((K.bc O W L g κ κ τ.σ).2 X Y Z X' Y' Z' τ.gA τ₁.gA τ₂.gA ⟨τ.bc, τ.lin⟩ (isActionBaseChange_of_frobeniusTwist L K τ₁ τ.σ τ.hσ)
    (isActionBaseChange_of_frobeniusTwist L K τ₂ τ.σ τ.hσ)).2.2 f f' hf).2.2.2.2.2 u h h' hh |>.2 (RingHom.FaithfullyFlat.of_bijective bj) qf lh d
variable {Y₁ Y₂ Y₂' : AbelianSchemeWithAction O κ g} {c : Cl.Pic X.X.A} {c₁ : Cl.Pic Y₁.X.A} {c₂ : Cl.Pic Y₂.X.A}
  {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} {f₂' : Hom X'.X Y₂'.X}
theorem twist_dvdAt_comp_verschiebung {u : W} {r M t d : ℕ} (τ : L.FrobeniusTwistData₃ M X X') (τ₂ : L.FrobeniusTwistData₃ M Y₂ Y₂') (ht : ¬ L.l ∣ t) (pX : IsPol X c t)
    (p₁ : IsPol Y₁ c₁ t) (a₁ : L.AtW u r c c₁ f₁) (a₂ : L.AtW u r c c₂ f₂) (hm : τ.Map τ₂ f₂ f₂')
    (hd : L.HasKernelDegreeAtPlace (L.c u) f₁ d) (hdM : d ≤ M)
    (H : ∀ x : X.X.P κ, L.IsPrimaryPoint X (L.c u) x → Hom.app f₁ _ x = 0 → Hom.app f₂ _ x = 0) :
    L.DividesAtPlace u f₂' (Hom.comp f₁ τ.V) := by
  obtain ⟨g₁, e₁⟩ := a₁.qi
  obtain ⟨g₂, e₂⟩ := a₂.qi
  have q₁ : IsLinearQuasiInvertible f₁ := ((K.atPlace₃ O W L g κ u X Y₁ Y₁ c c₁ c₁).2 r f₁ a₁).1
  have q₂ : IsLinearQuasiInvertible f₂ := ((K.atPlace₃ O W L g κ u X Y₂ Y₂ c c₂ c₂).2 r f₂ a₂).1
  obtain ⟨d₀⟩ := (lieEx_holds κ g X.X).1
  have hle : L.l ^ d ≤ L.l ^ M := Nat.pow_le_pow_right L.prime.pos hdM
  have hS := (K.fs κ g X.X d₀ _ _ hd).2.2.2.2.2 L.l M τ₂.σ g Y₂.X Y₂'.X τ₂.gA τ₂.F f₂ L.prime hl τ₂.hσ τ₂.bc τ₂.frob hle
    (fun x hx => H x hx.2 hx.1)
  have D0 : L.DividesAtPlace (L.c u) f₁ (Hom.comp τ₂.F f₂) :=
    (divides_iff_kernel_le L K q₁ (q_comp q₂ (tq L K hl τ₂)).1).2 fun T _ _ x hx => ⟨(hS T x hx).2, hx.2⟩
  have M₂ : Mult c (Cl.pbc τ₂.gA c₂) (Hom.comp τ₂.F f₂) (L.l ^ (2 * r) * L.l ^ M) := by
    have := IwahoriModel.IsogenyAtPlaceCancellation.mult_comp a₂.mult (tm L K hl τ₂ c₂)
    rwa [mul_comm] at this
  have E₂ : Hom.comp (Hom.comp g₂ τ₂.V) (Hom.comp τ₂.F f₂) = (L.l ^ (2 * r) * L.l ^ M) • Hom.id X.X := by
    rw [Hom.comp_assoc, ← Hom.comp_assoc τ₂.V τ₂.F f₂, τ₂.VF, mul_left L, ← Hom.comp_assoc, e₂, mul_comp L]
    show L.l ^ (M + 2 * r) • _ = _
    rw [pow_add, mul_comm]
  have D1 := dividesAt_conj_nsmul_of_multiplier L K.adj (w := L.c u) (pow_pos L.prime.pos _) (pow_pos L.prime.pos M) (IwahoriModel.IsogenyAtPlaceCancellation.cop_pow ht _) p₁ pX
    e₁ E₂ a₁.mult M₂ D0
  rw [L.cc, (map_comm_frobenius_verschiebung L K hl hm).1, show L.l ^ M • f₁ = Hom.comp (Hom.comp f₁ τ.V) τ.F by
    rw [Hom.comp_assoc, τ.VF]; exact (Hom.comp_nsmul_id _ _).symm] at D1
  exact (dividesAt_comp_right_iff L (tq L K hl τ)).1 D1
theorem ind_no {V : Type} [AddCommGroup V] [Module κ V] [Module.Finite κ V] {U : Submodule κ V} (h : Module.finrank κ U ≤ 1)
    {v v' : V} (hv : v ∈ U) (hv' : v' ∈ U) : ¬ LinearIndependent κ ![v, v'] := fun hi => by
  have h1 := finrank_span_eq_card hi
  have h2 : Submodule.span κ (Set.range ![v, v']) ≤ U := Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hv
    · exact hv')
  have := Submodule.finrank_mono h2
  simp at h1
  omega
theorem fr_kill {u : W} {A B Y₁ : AbelianSchemeWithAction O κ g} {a : Hom A.X Y₁.X} {e m : ℕ} (ρ : L.FrobeniusTwistData₃ m A B) (d₀ : A.X.Lie) (hd : L.HasKernelDegreeAtPlace u a e)
    (he : e ≤ m) (z : ∀ x, L.KernelAtPlace u a κ x → x = 0) : (L.KernelAtPlace u a).le ((L.KernelAtPlace u a).ker ρ.F) :=
  (((K.fs κ g A.X d₀ _ _ hd).2.2.2.2.1 (IwahoriModel.IsogenyDegreeAtPlace.kernelAt_zero L u a κ) z).2 L.l m ρ.σ B.X ρ.gA ρ.F L.prime hl ρ.hσ ρ.bc
    ρ.frob).1 (Nat.pow_le_pow_right L.prime.pos he)
theorem chain_end (nc : NilCalc) {u : W} {M : ℕ} {A A' : AbelianSchemeWithAction O κ g} (τ : L.FrobeniusTwistData₃ M A A') {a₁ : Hom A'.X Y₁.X}
    {a₂ : Hom A'.X Y₂.X} (q₁ : IsLinearQuasiInvertible a₁) (q₂ : IsLinearQuasiInvertible a₂) (hM : 2 ≤ M) (hR : L.HasHeightAndDimension A) (hN : L.IsOrdinaryAtPlace₂ u A)
    (k₁ : (L.KernelAtPlace u a₁).le (L.KernelAtPlace u τ.V)) (k₂ : (L.KernelAtPlace u a₂).le (L.KernelAtPlace u τ.V)) (z₁ : ∀ x, L.KernelAtPlace u a₁ κ x → x = 0)
    (z₂ : ∀ x, L.KernelAtPlace u a₂ κ x → x = 0) : (L.KernelAtPlace u a₁).le (L.KernelAtPlace u a₂) ∨ (L.KernelAtPlace u a₂).le (L.KernelAtPlace u a₁) := by
  obtain ⟨d₀⟩ := (lieEx_holds κ g A'.X).1
  obtain ⟨e₁, h₁⟩ := exists_degreeAt₂ L K u a₁ q₁
  obtain ⟨e₂, h₂⟩ := exists_degreeAt₂ L K u a₂ q₂
  obtain ⟨e, he⟩ := exists_degreeAt₂ L K u τ.V (tv L K hl τ)
  obtain ⟨B, ⟨ρ⟩⟩ := (K.tw O W L g κ hl).1 (e₁ + e₂) A'
  obtain ⟨B₁, ⟨ρ₁⟩⟩ := (K.tw O W L g κ hl).1 1 A'
  obtain ⟨n', -, ho⟩ := (K.fs κ g A'.X d₀ _ _ he).1 g B.X ρ.F
  have hf : Module.finrank κ (L.TangentKernelAt u A' d₀ τ.V) ≤ 1 :=
    (nc O W L g κ hl u A hR).2.2.2.2.2.2.1 M A' τ hN d₀ hM
  have mem : ∀ v, TanIn d₀ ((L.KernelAtPlace u τ.V).ker ρ.F) v → v ∈ L.TangentKernelAt u A' d₀ τ.V := fun v hv =>
    (((K.dz O W L g κ hl u A' B₁ ρ₁ d₀).2.1 A τ.V (tv L K hl τ).1).1 v).2 fun h => (hv h).1
  exact ((K.fs κ g A'.X d₀ _ _ ho).2.2.2.2.1 ⟨IwahoriModel.IsogenyDegreeAtPlace.kernelAt_zero L u _ κ, map_zero _⟩
    (fun x hx => fr_inj L ρ hx.2)).1 (fun v v' hv hv' => ind_no L K hl hf (mem v hv) (mem v' hv')) _ _ _ _ h₁ h₂
    (fun T _ _ x hx => ⟨k₁ T x hx, (fr_kill L K hl ρ d₀ h₁ (Nat.le_add_right _ _) z₁ T x hx).2⟩)
    (fun T _ _ x hx => ⟨k₂ T x hx, (fr_kill L K hl ρ d₀ h₂ (Nat.le_add_left _ _) z₂ T x hx).2⟩)
end IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel _root_.IwahoriModel.OrderActionQuasiInverse _root_.IwahoriModel.IsogenyDegreeFrobenius _root_.IwahoriModel.KernelSplittingProjector
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {X X' A A' Y Y' Y₁ Y₂ Y₁' Y₂' : AbelianSchemeWithAction O κ g} {n : ℕ} {u : W}
theorem dvR {f : Hom X.X Y.X} (hf : IsOrderLinearHom X.i Y.i f) (b : O) : L.DividesAtPlace u f (Hom.comp f (End.h (X.i b))) :=
  ⟨1, End.h (Y.i b), IwahoriModel.PlacesAboveResidueChar.unitAt_one₂ L u, by rw [act_one, Hom.comp_id, hf b]⟩
theorem dvL {f : Hom X.X Y.X} {b : O} (hb : L.IsUnitAtPlace u b) : L.DividesAtPlace u (Hom.comp f (End.h (X.i b))) f :=
  ⟨b, Hom.id _, hb, (Hom.id_comp _).symm⟩
theorem primaryAt_map_over_field {f : Hom X.X Y.X} (hf : IsOrderLinearHom X.i Y.i f) {S : SmallScheme₄} {t : S ⟶ Sp κ} {x : X.X.Pt t} (h : L.IsPrimaryPoint X u x) :
    L.IsPrimaryPoint Y u (Hom.app f _ x) := by
  obtain ⟨m, h1, h2⟩ := h
  exact ⟨m, by rw [← map_nsmul, h1, map_zero], by rw [← app_act hf, h2, map_zero]⟩
variable (K : LocalIsogenyCalculus) (hl : (L.l : κ) = 0)
include K hl
theorem tw_fac {τ : L.FrobeniusTwistData₃ n X X'} {τA : L.FrobeniusTwistData₃ n A A'} {τ₁ : L.FrobeniusTwistData₃ n Y Y'} {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X}
    {π : Hom X.X A.X} {π' : Hom X'.X A'.X} {b : Hom A.X Y.X} {b' : Hom A'.X Y'.X} {β : O} (m : τ.Map τ₁ f f')
    (mπ : τ.Map τA π π') (mb : τA.Map τ₁ b b') (e : Hom.comp f (End.h (X.i β)) = Hom.comp b π) :
    Hom.comp f' (End.h (X'.i β)) = Hom.comp b' π' := by
  refine cancel (tq L K hl τ).2 ?_
  rw [Hom.comp_assoc, ← (tq L K hl τ).1 β, ← Hom.comp_assoc, ← (map_comm_frobenius_verschiebung L K hl m).1, Hom.comp_assoc, e, ← Hom.comp_assoc,
    (map_comm_frobenius_verschiebung L K hl mb).1, Hom.comp_assoc, (map_comm_frobenius_verschiebung L K hl mπ).1, Hom.comp_assoc]
theorem tw_kill {τ : L.FrobeniusTwistData₃ n X X'} {τA : L.FrobeniusTwistData₃ n A A'} {f₁ : Hom X.X Y₁.X} {f₂' : Hom X'.X Y₂'.X} {π : Hom X.X A.X}
    {π' : Hom X'.X A'.X} {b₁ : Hom A.X Y₁.X} {b₂' : Hom A'.X Y₂'.X} {β₁ β₂ : O} (mπ : τ.Map τA π π') (qπ' : IsLinearQuasiInvertible π')
    (q₁ : IsLinearQuasiInvertible f₁) (u₂ : L.IsUnitAtPlace u β₂) (e₁ : Hom.comp f₁ (End.h (X.i β₁)) = Hom.comp b₁ π)
    (E₂ : Hom.comp f₂' (End.h (X'.i β₂)) = Hom.comp b₂' π') (D : L.DividesAtPlace u f₂' (Hom.comp f₁ τ.V)) :
    L.DividesAtPlace u b₂' (Hom.comp b₁ τA.V) := by
  refine (dividesAt_comp_right_iff L qπ').1 ?_
  have h : Hom.comp (Hom.comp b₁ τA.V) π' = Hom.comp (Hom.comp f₁ τ.V) (End.h (X'.i β₁)) := by
    rw [Hom.comp_assoc, ← (map_comm_frobenius_verschiebung L K hl mπ).2, ← Hom.comp_assoc, ← e₁, Hom.comp_assoc, Hom.comp_assoc,
      (tv L K hl τ).1 β₁]
  rw [h, ← E₂]
  have l : IsOrderLinearHom X'.i Y₁.i (Hom.comp f₁ τ.V) := (q_comp (tv L K hl τ) q₁).1
  exact dividesAt_trans L (dvL L u₂) (dividesAt_trans L D (dvR L l β₁))
theorem tw_pts {τA : L.FrobeniusTwistData₃ n A A'} {τ₁ : L.FrobeniusTwistData₃ n Y Y'} {b : Hom A.X Y.X} {b' : Hom A'.X Y'.X} (mb : τA.Map τ₁ b b')
    (z : ∀ x, L.KernelAtPlace u b κ x → x = 0) {x : A'.X.P κ} (hx : L.KernelAtPlace u b' κ x) : x = 0 := by
  obtain ⟨y, rfl⟩ := pt_surj (tq L K hl τA).2 x
  have e : Hom.app τ₁.F _ (Hom.app b _ y) = 0 := by
    have := congrArg (fun f => Hom.app f _ y) (map_comm_frobenius_verschiebung L K hl mb).1
    simp only [Hom.comp_app] at this
    exact this.trans hx.1
  have py := primaryAt_of_primaryAt_map_of_ker L (tq L K hl τA).1 (fun y h => by
    rw [fr_inj L τA h]; exact (IwahoriModel.IsogenyDegreeAtPlace.kernelAt_zero L u b κ).2) hx.2
  rw [z y ⟨fr_inj L τ₁ e, py⟩, map_zero]
theorem core (rk : RkCalc) (nc : NilCalc) {r t : ℕ} {c : Cl.Pic X.X.A} {c₁ : Cl.Pic Y₁.X.A} {c₂ : Cl.Pic Y₂.X.A}
    {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (ht : ¬ L.l ∣ t) (hR : L.HasHeightAndDimension X) (pX : IsPol X c t) (p₁ : IsPol Y₁ c₁ t)
    (p₂ : IsPol Y₂ c₂ t) (a₁ : L.AtW u r c c₁ f₁) (a₂ : L.AtW u r c c₂ f₂) (hN : L.IsOrdinaryAtPlace₂ u X)
    (H : ∀ x : X.X.P κ, L.IsPrimaryPoint X u x ∨ L.IsPrimaryPoint X (L.c u) x → (Hom.app f₁ _ x = 0 ↔ Hom.app f₂ _ x = 0)) :
    L.DividesAtPlace u f₁ f₂ ∨ L.DividesAtPlace u f₂ f₁ := by
  have q₁ : IsLinearQuasiInvertible f₁ := ((K.atPlace₃ O W L g κ u X Y₁ Y₁ c c₁ c₁).2 r f₁ a₁).1
  have q₂ : IsLinearQuasiInvertible f₂ := ((K.atPlace₃ O W L g κ u X Y₂ Y₂ c c₂ c₂).2 r f₂ a₂).1
  obtain ⟨d₁, h₁⟩ := exists_degreeAt₂ L K (L.c u) f₁ q₁
  obtain ⟨d₂, h₂⟩ := exists_degreeAt₂ L K (L.c u) f₂ q₂
  obtain ⟨M, hM⟩ : ∃ M, M = d₁ + d₂ + 2 := ⟨_, rfl⟩
  obtain ⟨X', ⟨τ⟩⟩ := (K.tw O W L g κ hl).1 M X
  obtain ⟨Y₁', ⟨τ₁⟩⟩ := (K.tw O W L g κ hl).1 M Y₁
  obtain ⟨Y₂', ⟨τ₂⟩⟩ := (K.tw O W L g κ hl).1 M Y₂
  obtain ⟨f₁', m₁⟩ := existenceProperty L K hl τ τ₁ f₁
  obtain ⟨f₂', m₂⟩ := existenceProperty L K hl τ τ₂ f₂
  have D₁ := twist_dvdAt_comp_verschiebung L K hl τ τ₂ ht pX p₁ a₁ a₂ m₂ h₁ (by omega) fun x hx h => (H x (Or.inr hx)).1 h
  have D₂ := twist_dvdAt_comp_verschiebung L K hl τ τ₁ ht pX p₂ a₂ a₁ m₁ h₂ (by omega) fun x hx h => (H x (Or.inr hx)).2 h
  obtain ⟨A, π, qπ, hk⟩ := quot_int L K u q₁ q₂.1
  obtain ⟨β₁, b₁, u₁, e₁⟩ : L.DividesAtPlace u π f₁ := (divides_iff_kernel_le L K qπ q₁.1).2 fun T _ _ y hy => ((hk T y).1 hy.1).1
  obtain ⟨β₂, b₂, u₂, e₂⟩ : L.DividesAtPlace u π f₂ := (divides_iff_kernel_le L K qπ q₂.1).2 fun T _ _ y hy => ⟨((hk T y).1 hy.1).2, hy.2⟩
  obtain ⟨A', ⟨τA⟩⟩ := (K.tw O W L g κ hl).1 M A
  obtain ⟨π', mπ⟩ := existenceProperty L K hl τ τA π
  obtain ⟨b₁', n₁⟩ := existenceProperty L K hl τA τ₁ b₁
  obtain ⟨b₂', n₂⟩ := existenceProperty L K hl τA τ₂ b₂
  have E₁ := tw_fac L K hl m₁ mπ n₁ e₁
  have E₂ := tw_fac L K hl m₂ mπ n₂ e₂
  have qπ' : IsLinearQuasiInvertible π' := q_cancel (tq L K hl τ) ((map_comm_frobenius_verschiebung L K hl mπ).1 ▸ q_comp qπ (tq L K hl τA))
  have qf₁ : IsLinearQuasiInvertible f₁' := q_cancel (tq L K hl τ) ((map_comm_frobenius_verschiebung L K hl m₁).1 ▸ q_comp q₁ (tq L K hl τ₁))
  have qf₂ : IsLinearQuasiInvertible f₂' := q_cancel (tq L K hl τ) ((map_comm_frobenius_verschiebung L K hl m₂).1 ▸ q_comp q₂ (tq L K hl τ₂))
  have qb₁ : IsLinearQuasiInvertible b₁' := q_cancel qπ' (E₁ ▸ q_comp (q_act X' (IwahoriModel.PlacesAboveResidueChar.ne_zero_of_unitAt L u u₁)) qf₁)
  have qb₂ : IsLinearQuasiInvertible b₂' := q_cancel qπ' (E₂ ▸ q_comp (q_act X' (IwahoriModel.PlacesAboveResidueChar.ne_zero_of_unitAt L u u₂)) qf₂)
  have lV := (tv L K hl τA).1
  have K₁ := tw_kill L K hl mπ qπ' q₁ u₂ e₁ E₂ D₁
  have K₂ := tw_kill L K hl mπ qπ' q₂ u₁ e₂ E₁ D₂
  have lb₁ : IsOrderLinearHom A'.i Y₁.i (Hom.comp b₁ τA.V) := (q_comp (tv L K hl τA) (q_cancel qπ (e₁ ▸ q_comp (q_act X (IwahoriModel.PlacesAboveResidueChar.ne_zero_of_unitAt L u u₁)) q₁))).1
  have lb₂ : IsOrderLinearHom A'.i Y₂.i (Hom.comp b₂ τA.V) := (q_comp (tv L K hl τA) (q_cancel qπ (e₂ ▸ q_comp (q_act X (IwahoriModel.PlacesAboveResidueChar.ne_zero_of_unitAt L u u₂)) q₂))).1
  have kV : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : A'.X.P T), L.IsPrimaryPoint A' u x → Hom.app (Hom.comp b₁ τA.V) _ x = 0 →
      Hom.app (Hom.comp b₂ τA.V) _ x = 0 → Hom.app τA.V _ x = 0 := fun T _ _ x hp h₁ h₂ =>
    int_triv L K q₁ q₂ qπ hk u₁ u₂ e₁ e₂ ⟨h₁, primaryAt_map_over_field L lV hp⟩ h₂
  have app0 : ∀ {Y Y' : AbelianSchemeWithAction O κ g} (τ' : L.FrobeniusTwistData₃ M Y Y') {b : Hom A.X Y.X} {b' : Hom A'.X Y'.X}, τA.Map τ' b b' →
      ∀ (T : Type) [CommRing T] [Algebra κ T] (x : A'.X.P T), Hom.app b' _ x = 0 → Hom.app (Hom.comp b τA.V) _ x = 0 :=
    fun τ' _ _ hm T _ _ x h => by rw [(map_comm_frobenius_verschiebung L K hl hm).2, Hom.comp_app, h, map_zero]
  have k₁ : (L.KernelAtPlace u b₁').le (L.KernelAtPlace u τA.V) := fun T _ _ x hx =>
    ⟨kV T x hx.2 (app0 τ₁ n₁ T x hx.1) ((divides_iff_kernel_le L K qb₁ lb₂).1 K₂ T x hx).1, hx.2⟩
  have k₂ : (L.KernelAtPlace u b₂').le (L.KernelAtPlace u τA.V) := fun T _ _ x hx =>
    ⟨kV T x hx.2 ((divides_iff_kernel_le L K qb₂ lb₁).1 K₁ T x hx).1 (app0 τ₂ n₂ T x hx.1), hx.2⟩
  have hk' : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.X.P T), Hom.app π _ x = 0 ↔ L.KernelAtPlace u f₂ T x ∧ Hom.app f₁ _ x = 0 :=
    fun T _ _ x => (hk T x).trans ⟨fun h => ⟨⟨h.2, h.1.2⟩, h.1.1⟩, fun h => ⟨⟨h.2, h.1.2⟩, h.1.1⟩⟩
  have z₁ : ∀ x, L.KernelAtPlace u b₁' κ x → x = 0 := fun x hx => tw_pts L K hl n₁
    (fun y hy => no_pts L K qπ hk u₁ e₁ (fun y p h => (H y (Or.inl p)).1 h) hy) hx
  have z₂ : ∀ x, L.KernelAtPlace u b₂' κ x → x = 0 := fun x hx => tw_pts L K hl n₂
    (fun y hy => no_pts L K qπ hk' u₂ e₂ (fun y p h => (H y (Or.inl p)).2 h) hy) hx
  have hRA : L.HasHeightAndDimension A := ((rk O W L g κ hl X).2 hR).1 A π qπ
  have hNA : L.IsOrdinaryAtPlace₂ u A := (((nc O W L g κ hl u X hR).2.2.2.2.2.1 A π qπ).2.1).1 hN
  rcases chain_end L K hl nc τA qb₁ qb₂ (by omega) hRA hNA k₁ k₂ z₁ z₂ with h | h
  · left
    have d := dividesAt_comp_right L qπ'.1 ((divides_iff_kernel_le L K qb₁ qb₂.1).2 h)
    rw [← E₁, ← E₂] at d
    exact tw_desc L K hl m₁ m₂ q₁ q₂.1 (dividesAt_trans L (dvR L qf₁.1 β₁) (dividesAt_trans L d (dvL L u₂)))
  · right
    have d := dividesAt_comp_right L qπ'.1 ((divides_iff_kernel_le L K qb₂ qb₁.1).2 h)
    rw [← E₁, ← E₂] at d
    exact tw_desc L K hl m₂ m₁ q₂ q₁.1 (dividesAt_trans L (dvR L qf₂.1 β₂) (dividesAt_trans L d (dvL L u₁)))
end IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel.ModuliPoints
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel _root_.IwahoriModel.OrderActionQuasiInverse _root_.IwahoriModel.IsogenyDegreeFrobenius _root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace
theorem ordinaryIsogenyDeterminedByPoints_of_calculus (K : LocalIsogenyCalculus) (rk : RkCalc) (nc : NilCalc) : OrdinaryIsogenyDeterminedByPoints := by
  intro O _ _ _ _ _ W _ L g κ _ _ hl w r t X Y₁ Y₂ c c₁ c₂ f₁ f₂ d ht hR pX p₁ p₂ a₁ a₂ hO _ h₁ h₂ H
  have q₁ : IsLinearQuasiInvertible f₁ := ((K.atPlace₃ O W L g κ w X Y₁ Y₁ c c₁ c₁).2 r f₁ a₁).1
  have q₂ : IsLinearQuasiInvertible f₂ := ((K.atPlace₃ O W L g κ w X Y₂ Y₂ c c₂ c₂).2 r f₂ a₂).1
  have fw := (K.fw O W L g κ w r t X Y₁ Y₂ c c₁ c₂ f₁ f₂ ht p₁ p₂).2 a₁ a₂
  have fin : L.DividesAtPlace w f₁ f₂ ∨ L.DividesAtPlace w f₂ f₁ → IsoBy c₁ c₂ f₁ f₂ := by
    rintro (h | h)
    · exact fw (Or.inl ⟨h, ((K.dg O W L g κ w X Y₁ Y₂ f₁ q₁).2.2.2.1 f₂ d d q₂ h₁ h₂ h).2 rfl⟩)
    · exact fw (Or.inl ⟨((K.dg O W L g κ w X Y₂ Y₁ f₂ q₂).2.2.2.1 f₁ d d q₁ h₂ h₁ h).2 rfl, h⟩)
  exact fin (core L K hl rk nc ht hR pX p₁ p₂ a₁ a₂ hO H)
theorem finiteIsogenyType_of_localIsogenyCalculus (K : LocalIsogenyCalculus) (rk : RkCalc) (nc : NilCalc) : FiniteIsogenyType := by
  intro O _ _ _ _ _ W _ L g κ _ _ hl w r t X c ht hR pX hO hO'
  obtain ⟨d₀⟩ := (lieEx_holds κ g X.X).1
  have hm : ∀ u, L.HasKernelDegreeAtPlace u (L.mul X (2 * r)) (2 * Rank.r * (2 * r)) := fun u => degreeAt_mul_pow L K u X (hR u).1 (2 * r)
  let T := {x : X.X.P κ // L.KernelAtPlace w (L.mul X (2 * r)) κ x ∨ L.KernelAtPlace (L.c w) (L.mul X (2 * r)) κ x}
  have fT : Finite T := by
    have a := (K.fs κ g X.X d₀ _ _ (hm w)).2.1
    have b := (K.fs κ g X.X d₀ _ _ (hm (L.c w))).2.1
    exact Set.Finite.to_subtype ((@Set.toFinite _ {x | L.KernelAtPlace w (L.mul X (2 * r)) κ x} a).union
      (@Set.toFinite _ {x | L.KernelAtPlace (L.c w) (L.mul X (2 * r)) κ x} b))
  have bd : ∀ y : Tgt X t, L.AtW w r c y.c y.f → ∃ d : Fin (2 * Rank.r * (2 * r) + 1), L.HasKernelDegreeAtPlace w y.f d := fun y hy => by
    have q : IsLinearQuasiInvertible y.f := ((K.atPlace₃ O W L g κ w X y.Y y.Y c y.c y.c).2 r y.f hy).1
    obtain ⟨f', e⟩ := hy.qi
    obtain ⟨d, hd⟩ := exists_degreeAt₂ L K w y.f q
    have D : L.DividesAtPlace w y.f (L.mul X (2 * r)) := ⟨1, f', IwahoriModel.PlacesAboveResidueChar.unitAt_one₂ L w, by rw [act_one, Hom.comp_id, e]⟩
    have := ((K.dg O W L g κ w X y.Y X y.f q).2.2.2.1 _ d _ (q_mul L X (2 * r)) hd (hm w) D).1
    exact ⟨⟨d, by omega⟩, hd⟩
  classical
  refine ⟨Fin (2 * Rank.r * (2 * r) + 1) × Set T, inferInstance, fun y => (if h : ∃ d : Fin (2 * Rank.r * (2 * r) + 1), L.HasKernelDegreeAtPlace w y.f d then h.choose else 0,
    {x | Hom.app y.f _ x.1 = 0}), fun y y' hy hy' e => ?_⟩
  have sp : ∀ y : Tgt X t, L.AtW w r c y.c y.f →
      L.HasKernelDegreeAtPlace w y.f (if h : ∃ d : Fin (2 * Rank.r * (2 * r) + 1), L.HasKernelDegreeAtPlace w y.f d then h.choose else 0 : Fin (2 * Rank.r * (2 * r) + 1)) := fun y hy => by
    rw [dif_pos (bd y hy)]; exact (bd y hy).choose_spec
  have mem : ∀ (y : Tgt X t) (x : X.X.P κ), L.AtW w r c y.c y.f → L.IsPrimaryPoint X w x ∨ L.IsPrimaryPoint X (L.c w) x → Hom.app y.f _ x = 0 →
      L.KernelAtPlace w (L.mul X (2 * r)) κ x ∨ L.KernelAtPlace (L.c w) (L.mul X (2 * r)) κ x := fun y x hy hx h => by
    obtain ⟨f', e⟩ := hy.qi
    have k : Hom.app (L.mul X (2 * r)) _ x = 0 := by rw [← e, Hom.comp_app, h, map_zero]
    exact hx.imp (fun p => ⟨k, p⟩) fun p => ⟨k, p⟩
  have e₁ := congrArg Prod.fst e
  have e₂ := congrArg Prod.snd e
  simp only at e₁ e₂
  refine ordinaryIsogenyDeterminedByPoints_of_calculus K rk nc O W L g κ hl w r t X y.Y y'.Y c y.c y'.c y.f y'.f _ ht hR pX y.pol y'.pol hy hy' hO hO' (sp y hy)
    (e₁ ▸ sp y' hy') fun x hx => ⟨fun h => ?_, fun h => ?_⟩
  · have : (⟨x, mem y x hy hx h⟩ : T) ∈ {x : T | Hom.app y.f _ x.1 = 0} := h
    rw [e₂] at this
    exact this
  · have : (⟨x, mem y' x hy' hx h⟩ : T) ∈ {x : T | Hom.app y'.f _ x.1 = 0} := h
    rw [← e₂] at this
    exact this
end IwahoriModel.ModuliPoints
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
namespace IwahoriModel.LocDone
theorem localIsogenyCalculus_holds : LocalIsogenyCalculus :=
  have tw := twist_calculus_of_divisibility_adjoint divisibilityAtPlaceCalculus_holds adjointCalculus_holds
  ⟨adjointCalculus_holds, divisibilityAtPlaceCalculus_holds, factorisationAtPlace_of_adjointCalculus divisibilityAtPlaceCalculus_holds adjointCalculus_holds, isogenyAt_calculus_of_adjoint adjointCalculus_holds, degreeAtPlaceCalculus_holds, baseChange_calculus_of_divisibility divisibilityAtPlaceCalculus_holds, tw, quotientExistence_holds,
    finiteSubgroup_holds, derivativeZero_of_placeCalculi divisibilityAtPlaceCalculus_holds degreeAtPlaceCalculus_holds tw finiteSubgroup_holds⟩
theorem height : Height := height_holds₂
theorem rkCalc : RkCalc := rank_calculus_of_localIsogenyCalculus localIsogenyCalculus_holds
theorem nilCalc : NilCalc := IwahoriModel.ModuliPoints.nilpotent_calculus_of_localIsogenyCalculus localIsogenyCalculus_holds
theorem factP : OrdinaryIsogenyDeterminedByPoints := IwahoriModel.ModuliPoints.ordinaryIsogenyDeterminedByPoints_of_calculus localIsogenyCalculus_holds rkCalc nilCalc
theorem finTyp : FiniteIsogenyType := IwahoriModel.ModuliPoints.finiteIsogenyType_of_localIsogenyCalculus localIsogenyCalculus_holds rkCalc nilCalc
theorem frobenius_twist_calculus : FrobeniusAtPlaceCalculus := frobeniusAtPlaceCalculus_of_localIsogenyCalculus localIsogenyCalculus_holds
theorem allPhi : AllPhi := allPhi_of_localIsogenyCalculus localIsogenyCalculus_holds
theorem frobenius_twist_over_field : FrobeniusAtPlaceRecognition := frobeniusAtPlaceRecognition_of_localIsogenyCalculus localIsogenyCalculus_holds nilCalc
theorem latticesOfHeckeType_holds : LatticesOfHeckeType := latT_holds
theorem reductionSystemSubspaces_holds : ReductionSystemSubspaces := reductionSystemSubspaces_of_localIsogenyCalculus localIsogenyCalculus_holds rkCalc nilCalc latticesOfHeckeType_holds
theorem rSysEq : RSysEq := rSysEq_of_frobeniusAtPlaceRecognition reductionSystemSubspaces_holds factP frobenius_twist_over_field latticesOfHeckeType_holds
theorem polOf : SG.PolOf := SG.polarisation_of_height_rank localIsogenyCalculus_holds height rkCalc
end IwahoriModel.LocDone
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NumberField
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints KEq)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG _root_.UnitaryShimuraModels.Cl _root_.UnitaryShimuraModels.Md
namespace CorrespondenceObjectBaseChange
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {T T' : Type} [CommRing T] [CommRing T']
theorem moduliBaseChange_of_levelObjectBaseChange {σ : T →+* T'} {u : NaiveModuliObject i T} {v : NaiveModuliObject i T'} {g : v.X.A ⟶ u.X.A} (h : IsBaseChangeUpToLocallyTrivial σ u v g) :
    IwahoriModel.SG.Md.NaiveObjectBaseChange σ u v g :=
  ⟨⟨h.1, (locIso_iff v.u.f (invertible_pullback _ u.u.pol_isInvertible) v.u.pol_isInvertible).1 h.2.2.1, h.2.2.2.1⟩, h.2.1,
    h.2.2.2.2⟩
theorem levelObjectBaseChange_of_moduliBaseChange {σ : T →+* T'} {u : NaiveModuliObject i T} {v : NaiveModuliObject i T'} {g : v.X.A ⟶ u.X.A} (h : IwahoriModel.SG.Md.NaiveObjectBaseChange σ u v g) :
    IsBaseChangeUpToLocallyTrivial σ u v g :=
  ⟨h.b.bc, h.ι, (locIso_iff v.u.f (invertible_pullback _ u.u.pol_isInvertible) v.u.pol_isInvertible).2 h.b.li, h.b.P, h.Q⟩
theorem moduliBaseChange_of_baseChange {σ : T →+* T'} {u : NaiveModuliObject i T} {v : NaiveModuliObject i T'} {g : v.X.A ⟶ u.X.A} (h : u.IsNaiveObjectBaseChange σ v g) :
    IwahoriModel.SG.Md.NaiveObjectBaseChange σ u v g :=
  ⟨⟨h.1, PolarisedLocalBaseChange.picClass_sub_mem_of_pullback_iso h.2.2.1, h.2.2.2.1⟩, h.2.1, h.2.2.2.2⟩
theorem exists_iso_of_moduliBaseChange {σ : T →+* T'} {u : NaiveModuliObject i T} {v v' : NaiveModuliObject i T'} {a : v.X.A ⟶ u.X.A} {b : v'.X.A ⟶ u.X.A}
    (h : IwahoriModel.SG.Md.NaiveObjectBaseChange σ u v a) (h' : IwahoriModel.SG.Md.NaiveObjectBaseChange σ u v' b) : ∃ θ, IwahoriModel.SG.Md.NaiveObjectBaseChange (RingHom.id T') v v' θ := by
  obtain ⟨θ, e, hθ⟩ := h.b.cancel (ψ := RingHom.id T') h'.b (RingHom.id_comp _)
  obtain ⟨-, w, -⟩ := isBaseChange_id_iff.1 hθ.bc
  have w' : θ ≫ v.X.f = v'.X.f := w
  refine ⟨θ, hθ, fun c => h.b.bc.pb.hom_ext ?_ ?_, fun j => h.b.bc.pb.hom_ext ?_ ?_⟩
  · rw [Category.assoc, e, h'.ι, Category.assoc, h.ι, ← Category.assoc, e]
  · rw [Category.assoc, Category.assoc, w', Hom.over, Hom.over, w']
  · rw [Category.assoc, e, h'.Q, Category.assoc, h.Q, AbS.specMap_id₁₀, Category.id_comp]
  · rw [Category.assoc, Category.assoc, w', (v'.Q j).2, (v.Q j).2, AbS.specMap_id₁₀]; simp
theorem point_comp_eq_specMap_comp_of_baseChange (hO : ObjectBaseChange₂) {R : Type} [CommRing R] (S : Mod i R) (s : R →+* T) (σ : T →+* T') {u : NaiveModuliObject i T}
    {v : NaiveModuliObject i T'} {g : v.X.A ⟶ u.X.A} (h : IwahoriModel.SG.Md.NaiveObjectBaseChange σ u v g) : S.pt (σ.comp s) v = spm σ ≫ S.pt s u := by
  obtain ⟨u', gA, hb⟩ := (hO k D T T' σ).1 i u
  rw [← S.pt_bc s σ u u' gA hb, S.pt_iff]
  exact IwahoriModel.SG.Md.NaiveObjectBaseChange.iso_iff.2 (exists_iso_of_moduliBaseChange (moduliBaseChange_of_baseChange hb) h)
theorem coprime_zero {G : Type*} [AddCommGroup G] {a : G} {p q : ℕ} (h : Nat.Coprime p q) (hp : p • a = 0)
    (hq : q • a = 0) : a = 0 := by
  have := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hp) (addOrderOf_dvd_of_nsmul_eq_zero hq)
  rw [h] at this
  exact AddMonoid.addOrderOf_eq_one_iff.1 (Nat.dvd_one.1 this)
theorem level_eq {u u' : NaiveModuliObject i T} (θ : Hom u.X u'.X) (N : ℕ) (hn : Nat.Coprime N i.n) (hm : Nat.Coprime N i.m)
    (h : Lvl N u u' (N • θ)) :
    (∀ j, (u.u.P j).1 ≫ Hom.m θ = (u'.u.P j).1) ∧ ∀ s, (u.Q s).1 ≫ Hom.m θ = (u'.Q s).1 := by
  refine ⟨fun j => ?_, fun s => ?_⟩
  · have e : Hom.app θ _ (show u.X.Pt (𝟙 _) from u.u.P j) - (show u'.X.Pt (𝟙 _) from u'.u.P j) = 0 := by
      refine coprime_zero hn ?_ ?_
      · have := h.1 j
        rw [Hom.app_nsmul] at this
        rw [smul_sub, this, sub_self]
      · have h1 : i.n • (show u.X.Pt (𝟙 _) from u.u.P j) = 0 := u.u.P_torsion j
        have h2 : i.n • (show u'.X.Pt (𝟙 _) from u'.u.P j) = 0 := u'.u.P_torsion j
        rw [smul_sub, h2, ← map_nsmul, h1, map_zero, sub_zero]
    have e2 := sub_eq_zero.1 e
    exact congrArg Subtype.val e2
  · have e : Hom.app θ _ (u.Q s) - u'.Q s = 0 := by
      refine coprime_zero hm ?_ ?_
      · have := h.2 s
        rw [Hom.app_nsmul] at this
        rw [smul_sub, this, sub_self]
      · rw [smul_sub, u'.Q_tors, ← map_nsmul, u.Q_tors, map_zero, sub_zero]
    have e2 := sub_eq_zero.1 e
    exact congrArg Subtype.val e2
theorem comp_neg_one {R : Type} [CommRing R] {g : ℕ} {X Y : AbS R g} (θ : Hom X Y) :
    Hom.comp θ (End.h (-1 : End X)) = Hom.comp (End.h (-1 : End Y)) θ := by
  have e1 : Hom.comp θ (End.h (-1 : End X)) + θ = 0 := by
    have := Hom.comp_add θ (End.h (-1 : End X)) (Hom.id X)
    rw [Hom.comp_id] at this
    rw [← this]
    have h0 : End.h (-1 : End X) + Hom.id X = 0 := neg_add_cancel (1 : End X)
    rw [h0, Hom.comp_zero]
  have e2 : Hom.comp (End.h (-1 : End Y)) θ + θ = 0 := by
    have := Hom.add_comp (End.h (-1 : End Y)) (Hom.id Y) θ
    rw [Hom.id_comp] at this
    rw [← this]
    have h0 : End.h (-1 : End Y) + Hom.id Y = 0 := neg_add_cancel (1 : End Y)
    rw [h0, Hom.zero_comp]
  exact add_right_cancel (e1.trans e2.symm)
theorem normalised_pullback_of_commute {R : Type} [CommRing R] {g : ℕ} {X Y : AbS R g} (θ : Hom X Y) {α β : End X} {α' β' : End Y}
    (h1 : Hom.comp θ (End.h α) = Hom.comp (End.h α') θ) (h2 : Hom.comp θ (End.h β) = Hom.comp (End.h β') θ)
    {c : Pic Y.A} (h : PullbackClassesLocallyEqual α' β' c) : PullbackClassesLocallyEqual α β (pbc (Hom.m θ) c) := by
  have e1 : em α ≫ Hom.m θ = Hom.m θ ≫ em α' := congrArg Hom.m h1
  have e2 : em β ≫ Hom.m θ = Hom.m θ ≫ em β' := congrArg Hom.m h2
  have := picPullback_mem_loc_of_mem_loc X.f (Hom.m θ) (𝟙 _) (by rw [Hom.over, Category.comp_id]) h
  rw [map_sub, picPullback_comp, picPullback_comp, ← e1, ← e2, ← picPullback_comp, ← picPullback_comp (em β)] at this
  exact this
theorem locallyIso_pullback_of_multiplier_one {u u' : NaiveModuliObject i T} [IsNoetherianRing T] (θ : Hom u.X u'.X) (h1 : IsOrderLinearHom u.ι u'.ι θ)
    (h2 : Mult (pcl u) (pcl u') θ 1) : LocallyIsomorphicOnBase u.X (pb (Hom.m θ) u'.u.pol) u.u.pol := by
  have hM := u.u.pol_isInvertible
  have hM' := u'.u.pol_isInvertible
  have hP := invertible_pullback (Hom.m θ) hM'
  have e : cl (pb (Hom.m θ) u'.u.pol) hP = pbc (Hom.m θ) (cl u'.u.pol hM') := cl_pullback₂ _ hM' hP
  have hs : _root_.UnitaryShimuraModels.AbS.SameCl u.X (pb (Hom.m θ) u'.u.pol) u.u.pol := (sameCl_iff hP hM).2 fun T t x y => by
    rw [e, bil_picPullback_eq_bil_app]
    exact (h2 T t x y).trans (one_smul ℕ _)
  have hN : _root_.UnitaryShimuraModels.Nrm u.X u.ι (D.a : D.O) (pb (Hom.m θ) u'.u.pol) := by
    have := (nrm_iff u'.ι (D.a : D.O) hM').1 u'.nrm
    refine (nrm_iff u.ι (D.a : D.O) hP).2 ?_
    rw [e]
    exact ⟨normalised_pullback_of_commute θ (comp_neg_one θ) (by exact (Hom.comp_id θ).trans (Hom.id_comp θ).symm) this.1,
      normalised_pullback_of_commute θ (h1 _) (h1 _) this.2⟩
  exact ((_root_.UnitaryShimuraModels.Done.rosCalc T D.g u.X D.O u.ι).2.2.2.2 (D.a : D.O) D.t₀ D.a.2 D.odd D.a_tr).1 _ _ hP hM hs hN u.nrm
theorem clause3 (hO : ObjectBaseChange₂) (c : Cx) (T T' : Type) [CommRing T] [CommRing T'] (s : c.O₀ →+* T) (σ : T →+* T')
    (x : Sp T ⟶ c.S.X) (u : NaiveModuliObject c.i T) (v : NaiveModuliObject c.i T') (h : c.IsObjectAtPoint s x u) :
    c.IsObjectAtPoint (σ.comp s) (spm σ ≫ x) v ↔ ∃ g, IsBaseChangeUpToLocallyTrivial σ u v g := by
  constructor
  · intro hv
    obtain ⟨u', gA, hb⟩ := (hO c.k c.D T T' σ).1 c.i u
    have e : c.S.pt (σ.comp s) v = c.S.pt (σ.comp s) u' := by
      rw [c.S.pt_bc s σ u u' gA hb, ← (show x ≫ c.S.c = c.S.pt s u from h)]
      exact hv.symm.trans (Category.assoc _ _ _)
    obtain ⟨θ, hθ⟩ := IwahoriModel.SG.Md.NaiveObjectBaseChange.iso_iff.1 ((c.S.pt_iff _ v u').1 e)
    exact ⟨θ ≫ gA, levelObjectBaseChange_of_moduliBaseChange ((moduliBaseChange_of_baseChange hb).comp hθ (RingHom.id_comp _))⟩
  · rintro ⟨g, hg⟩
    refine (Category.assoc _ _ _).trans ?_
    rw [point_comp_eq_specMap_comp_of_baseChange hO c.S.toMod s σ (moduliBaseChange_of_levelObjectBaseChange hg)]
    exact congrArg (spm σ ≫ ·) h
theorem clause5 (c : Cx) (T : Type) [CommRing T] [IsNoetherianRing T] (s : c.O₀ →+* T) (x x' : Sp T ⟶ c.S.X)
    (u u' : NaiveModuliObject c.i T) (θ : Hom u.X u'.X) (m : ℕ) (hx : c.IsObjectAtPoint s x u) (hx' : c.IsObjectAtPoint s x' u') (h0 : IsIso (Hom.m θ))
    (h1 : IsOrderLinearHom u.ι u'.ι θ) (h2 : Mult (pcl u) (pcl u') θ 1) (h3 : Lvl (c.L.l ^ m) u u' (c.L.l ^ m • θ)) :
    x = x' ∧ IsBaseChangeUpToLocallyTrivial (RingHom.id T) u' u (Hom.m θ) := by
  have hl := locallyIso_pullback_of_multiplier_one θ h1 h2
  obtain ⟨h4, h5⟩ := level_eq θ _ (Nat.Coprime.pow_left m ((Nat.Prime.coprime_iff_not_dvd c.L.prime).2 c.hn))
    (Nat.Coprime.pow_left m ((Nat.Prime.coprime_iff_not_dvd c.L.prime).2 c.hm)) h3
  have hi : u.Iso u' := ⟨θ, h0, h1, hl, h4, h5⟩
  have := c.S.cl
  refine ⟨(cancel_mono c.S.c).1 ?_, isBaseChange_id_iff.2 ⟨h0, Hom.over θ, θ.2⟩, fun b => congrArg Hom.m (h1 b), hl,
    fun j => ?_, fun j => ?_⟩
  · exact hx.trans (((c.S.pt_iff s u u').2 hi).trans hx'.symm)
  · rw [AbS.specMap_id₁₀, Category.id_comp]; exact h4 j
  · rw [AbS.specMap_id₁₀, Category.id_comp]; exact h5 j
theorem clause6 (c : Cx) (T : Type) [CommRing T] (u v : NaiveModuliObject c.i T) (g : v.X.A ⟶ u.X.A) (h : IsBaseChangeUpToLocallyTrivial (RingHom.id T) u v g) :
    ∃ θ : Hom v.X u.X, Hom.m θ = g ∧ IsIso g ∧ IsOrderLinearHom v.ι u.ι θ ∧ Mult (pcl v) (pcl u) θ 1 ∧ Lvl 1 v u θ := by
  obtain ⟨hb, hl, hp, hP, hQ⟩ := h
  obtain ⟨h0, w, hh⟩ := isBaseChange_id_iff.1 hb
  let θ : Hom v.X u.X := ⟨⟨g, w⟩, hh⟩
  have hM := u.u.pol_isInvertible
  have hM' := v.u.pol_isInvertible
  refine ⟨θ, rfl, h0, fun b => Hom.ext' (hl b), fun T t x y => ?_,
    fun j => ?_, fun s => ?_⟩
  · have h1 := (locIso_iff v.X.f (invertible_pullback g hM) hM').1 hp
    have e : cl (pb g u.u.pol) (invertible_pullback g hM) = pbc g (cl u.u.pol hM) := cl_pullback₂ _ hM _
    rw [e] at h1
    have h2 := bil_of_mem_loc h1 x y
    rw [bil_sub, sub_eq_zero] at h2
    rw [one_smul, ← bil_picPullback_eq_bil_app θ]
    exact h2
  · have := hP j
    rw [AbS.specMap_id₁₀, Category.id_comp] at this
    rw [one_nsmul]
    exact Subtype.ext this
  · have := hQ s
    rw [AbS.specMap_id₁₀, Category.id_comp] at this
    rw [one_nsmul]
    exact Subtype.ext this
end CorrespondenceObjectBaseChange
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NumberField IsLocalRing
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints KEq lieEx_holds lieD_holds lieBC_holds)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG _root_.UnitaryShimuraModels.Cl _root_.UnitaryShimuraModels.Md _root_.UnitaryShimuraModels.Obj
namespace KottwitzConditionOnFibres
variable {T : Type} [CommRing T] {g : ℕ}
def PolarisationKernelEqTorsionOver (X : AbS T g) (M : X.A.Modules) (t : ℕ) {Ω : Type} [CommRing Ω] (φ : T →+* Ω) : Prop :=
  ∃ (X' : AbS Ω g) (gA : X'.A ⟶ X.A) (L' : X'.A.Modules), IsBC φ X X' gA ∧ Inv L' ∧ LocallyIsomorphicOnBase X' (pb gA M) L' ∧
    KEq X' L' t
theorem memKernel_iff_nsmul_eq_zero_over_ring {X : AbS T g} {M : X.A.Modules} (hM : Inv M) {t : ℕ} {Ω : Type} [CommRing Ω] [Algebra T Ω]
    (h : PolarisationKernelEqTorsionOver X M t (algebraMap T Ω)) {S : Type} [CommRing S] [Algebra T S] [Algebra Ω S] [IsScalarTower T Ω S]
    (z : X.P S) : Polarisation.MemKernel X.f X.L M _ z ↔ t • z = 0 := by
  obtain ⟨X', gA, L', hb, hL', hi, hk⟩ := h
  have hs : spm (algebraMap Ω S) ≫ spm (algebraMap T Ω) = spm (algebraMap T S) := by
    rw [← _root_.UnitaryShimuraModels.Md.specMap_ringHom_comp₂, ← IsScalarTower.algebraMap_eq]
  obtain ⟨y, rfl⟩ := exists_pu_eq hb _ _ hs z
  rw [← memKernel_baseChange_iff hb hM hL' hi, ← map_nsmul, ← map_zero (pu hb _ _ hs), (pushforwardPoint_injective hb _ _ hs).eq_iff]
  exact hk S y
theorem specMap_includeRight_comp {C Ω : Type} [CommRing C] [Algebra T C] [CommRing Ω] [Algebra T Ω] :
    spm (Algebra.TensorProduct.includeRight (R := T) (A := Ω) (B := C)).toRingHom ≫ spm (algebraMap T C) =
      spm (algebraMap T (Ω ⊗[T] C)) := by
  rw [← _root_.UnitaryShimuraModels.Md.specMap_ringHom_comp₂]; congr 1
  exact (Algebra.TensorProduct.includeRight (R := T) (A := Ω) (B := C)).comp_algebraMap
theorem exists_factor_of_localizations {X : AbS T g} {M : X.A.Modules} (hM : Inv M) {K : SmallScheme₄} (ι : K ⟶ X.A) [IsClosedImmersion ι]
    (hK : ∀ (R : Type) [CommRing R] (s : Sp R ⟶ Sp T) (x : X.Pt s),
      (∃ k : Sp R ⟶ K, k ≫ ι = x.1) ↔ Polarisation.MemKernel X.f X.L M s x)
    {B : Type} [CommRing B] [Algebra T B] (j : Sp B ⟶ X.A)
    (hj : j ≫ X.f = spm (algebraMap T B)) {t : ℕ} (ht : t • (show X.P B from ⟨j, hj⟩) = 0)
    (Fam : ∀ (m : Ideal T) [m.IsMaximal], PolarisationKernelEqTorsionOver X M t (algebraMap T (Localization.AtPrime m))) :
    ∃ k : Sp B ⟶ K, k ≫ ι = j := by
  obtain ⟨J, hJ⟩ := _root_.UnitaryShimuraModels.Md.IsClosedCondition.of_closed (pullback.snd ι j) inferInstance
  have hJ0 : J = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun a ha => ?_
    by_contra ha0
    have hne : LinearMap.ker (LinearMap.toSpanSingleton T B a) ≠ ⊤ := fun h => ha0 (by
      have : (1 : T) ∈ LinearMap.ker (LinearMap.toSpanSingleton T B a) := h ▸ Submodule.mem_top
      simpa using this)
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    let Ω := Localization.AtPrime m
    let inc := (Algebra.TensorProduct.includeRight (R := T) (A := Ω) (B := B)).toRingHom
    have hz : t • Pt.res X (spm inc) specMap_includeRight_comp (show X.P B from ⟨j, hj⟩) = 0 := by rw [← map_nsmul, ht, map_zero]
    obtain ⟨k, hk⟩ := (hK _ _ _).2 ((memKernel_iff_nsmul_eq_zero_over_ring hM (Fam m) (S := Ω ⊗[T] B) _).2 hz)
    have hk' : k ≫ ι = spm inc ≫ j := hk
    have h3 := (hJ (Ω ⊗[T] B) inc).1 ⟨pullback.lift k (spm inc) hk', pullback.lift_snd _ _ _⟩
    have h4 : TensorProduct.mk T Ω B 1 a = 0 := h3 ha
    obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_zero_iff m.primeCompl (TensorProduct.mk T Ω B 1)).1 h4
    have hc' : (c : T) • a = 0 := hc
    exact c.2 (hle (by simpa using hc'))
  obtain ⟨y, hy⟩ := (hJ B (RingHom.id B)).2 (hJ0 ▸ bot_le)
  refine ⟨y ≫ pullback.fst ι j, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, hy, _root_.UnitaryShimuraModels.Md.specMap_ringHom_id₆, Category.id_comp]
namespace Rank
open Polynomial
variable {T' : Type} [CommRing T'] [Algebra T T'] {V : Type} [AddCommGroup V] [Module T V]
  {V' : Type} [AddCommGroup V'] [Module T' V']
theorem conj_aeval (e : T' ⊗[T] V ≃ₗ[T'] V') (A : Module.End T V) (q : T[X]) :
    Φ e (aeval A q) = aeval (Φ e A) (q.map (algebraMap T T')) := by
  rw [aeval_def, aeval_def, eval₂_map, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun t => Φ_alg e t
theorem idem_rel {P : Module.End T V} (hP : IsIdempotentElem P) :
    (P - algebraMap T _ 1) * (P - algebraMap T _ 0) = 0 := by
  rw [map_zero, sub_zero, map_one, sub_mul, one_mul, hP.eq, sub_self]
theorem range_idem {P : Module.End T V} (hP : IsIdempotentElem P) :
    LinearMap.ker (P - algebraMap T _ 1) = LinearMap.range P := by
  rw [ker_eq_range P 1 0 (by simp) (idem_rel hP), map_zero, sub_zero]
theorem rank_eigenspace_baseChange {k : Type} [Field k] [NumberField k] (D : Dat k) [Module.Finite T V] [Module.Projective T V]
    (e : T' ⊗[T] V ≃ₗ[T'] V') (s : 𝓞 k →+* T) (Dv : D.O →+* Module.End T V)
    (hs : IsUnit (s D.dis)) (j : D.I) (p : PrimeSpectrum T') :
    Module.rankAtStalk (LinearMap.ker (Φ e (Dv D.α) - algebraMap T T' (s (D.τ j D.α)) • (1 : Module.End T' V'))) p =
      Module.rankAtStalk (LinearMap.ker (Dv D.α - s (D.τ j D.α) • (1 : Module.End T V)))
        (p.comap (algebraMap T T')) := by
  obtain ⟨q, hq0, hq1⟩ := Adm.LagrangeEigenspaceKernel.lagrange_poly D s Dv hs j
  have hP := Adm.LagrangeEigenspaceKernel.ker_lagrange _ _ _ hq0 hq1
  have hP' := Adm.LagrangeEigenspaceKernel.ker_lagrange (Φ e (Dv D.α)) (algebraMap T T' (s (D.τ j D.α))) (q.map (algebraMap T T'))
    (by rw [← Polynomial.map_X (algebraMap T T'), ← Polynomial.map_C, ← Polynomial.map_sub, ← Polynomial.map_mul,
      ← conj_aeval, hq0, map_zero])
    (by rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hq1, map_one])
  rw [hP'.2, ← conj_aeval, ← range_idem (hP.1.map (Φ e)), ← map_one (algebraMap T T'),
    rank_base_change e _ 1 0 (by simp) (idem_rel hP.1) p, range_idem hP.1, ← hP.2]
end Rank
variable {k : Type} [Field k] [NumberField k]
theorem kottwitz_of_fields_above_primes (D : Dat k) (s : 𝓞 k →+* T) (hs : IsUnit (s D.dis)) (X : AbS T D.g) (ι : D.O →+* End X)
    (H : ∀ p : PrimeSpectrum T, ∃ (Ω : Type) (_ : Field Ω) (φ : T →+* Ω) (X' : AbS Ω D.g) (ι' : D.O →+* End X')
      (gA : X'.A ⟶ X.A), (⊥ : PrimeSpectrum Ω).comap φ = p ∧ IsBC φ X X' gA ∧
      (∀ b, Hom.m (End.h (ι' b)) ≫ gA = gA ≫ Hom.m (End.h (ι b))) ∧ KottwitzCondition D (φ.comp s) X' ι') : KottwitzCondition D s X ι := by
  obtain ⟨⟨d⟩, -⟩ := lieEx_holds T D.g X
  obtain ⟨Dv, hD⟩ := diffHom lieD_holds d ι
  refine ⟨d, Dv, hD, fun j p => ?_⟩
  obtain ⟨Ω, _, φ, X', ι', gA, hp, hb, hl, d', Dv', hD', hR⟩ := H p
  let _ := φ.toAlgebra
  obtain ⟨e, he⟩ := lieBC_holds T Ω D.g X X' gA hb d d'
  have h1 : ∀ b, Lie.IsDifferentialOf d' d' (End.h (ι' b)) (Φ e (Dv b)) := fun b => isDifferential_baseChange hb d d' e he (hl b) _ (hD b)
  have h2 : ∀ b, Φ e (Dv b) = Dv' b := fun b => (lieD_holds Ω D.g D.g X' X' d' d' _).unique (h1 b) (hD' b)
  rw [← hp]
  refine (Rank.rank_eigenspace_baseChange D e s Dv hs j ⊥).symm.trans ?_
  rw [h2]
  exact hR j ⊥
end KottwitzConditionOnFibres
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NumberField IsLocalRing
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints KEq)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG _root_.UnitaryShimuraModels.Cl _root_.UnitaryShimuraModels.Md _root_.UnitaryShimuraModels.Obj
namespace CorrespondenceLocalPoints
theorem at_local (hS : ShEx) (c : Cx) (T : Type) [CommRing T] [IsLocalRing T] (s : c.O₀ →+* T) (x : Sp T ⟶ c.S.X)
    (u : NaiveModuliObject c.i T) (h : c.IsObjectAtPoint s x u) : KottwitzCondition c.D (s.comp c.s₀) u.X u.ι ∧ KEq u.X u.u.pol c.i.t := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x (closedPoint T)) (by simp)
  have hle : ⊤ ≤ x ⁻¹ᵁ U := fun p _ =>
    ((specializes_closedPoint (R := T) p).map x.continuous).mem_open U.isOpen hx
  exact ((hS c.k c.D c.i c.O₀ c.s₀ c.inj c.ok).2 c.S).2 T s u x U hU hle h
theorem base (hO : ObjectBaseChange₂) (hS : ShEx) (c : Cx) (T : Type) [CommRing T] (s : c.O₀ →+* T) (x : Sp T ⟶ c.S.X)
    (u : NaiveModuliObject c.i T) (h : c.IsObjectAtPoint s x u) (Ω : Type) [CommRing Ω] [IsLocalRing Ω] (φ : T →+* Ω) :
    ∃ (u' : NaiveModuliObject c.i Ω) (gA : u'.X.A ⟶ u.X.A), u.IsNaiveObjectBaseChange φ u' gA ∧ KottwitzCondition c.D ((φ.comp s).comp c.s₀) u'.X u'.ι ∧
      KEq u'.X u'.u.pol c.i.t := by
  obtain ⟨u', gA, hb⟩ := (hO c.k c.D T Ω φ).1 c.i u
  have hA : c.IsObjectAtPoint (φ.comp s) (spm φ ≫ x) u' :=
    (CorrespondenceObjectBaseChange.clause3 hO c T Ω s φ x u u' h).2 ⟨gA, CorrespondenceObjectBaseChange.levelObjectBaseChange_of_moduliBaseChange (CorrespondenceObjectBaseChange.moduliBaseChange_of_baseChange hb)⟩
  exact ⟨u', gA, hb, at_local hS c Ω _ _ u' hA⟩
theorem clause4 (hO : ObjectBaseChange₂) (hS : ShEx) (c : Cx) (T : Type) [CommRing T] [IsNoetherianRing T] (s : c.O₀ →+* T)
    (x : Sp T ⟶ c.S.X) (u : NaiveModuliObject c.i T) (h : c.IsObjectAtPoint s x u) :
    KottwitzCondition c.D (s.comp c.s₀) u.X u.ι ∧ KEq u.X u.u.pol c.i.t ∧ IsPol (toAbelianSchemeWithAction u) (pcl u) c.i.t := by
  have hM := u.u.pol_isInvertible
  have ht0 : 0 < c.i.t := by have := c.i.ht; omega
  have htu : IsUnit (c.i.t : T) := by simpa using c.ok.2.1.map s
  have hdis : IsUnit ((s.comp c.s₀) c.D.dis) := c.ok.2.2.map s
  have hK : KottwitzCondition c.D (s.comp c.s₀) u.X u.ι := KottwitzConditionOnFibres.kottwitz_of_fields_above_primes c.D _ hdis u.X u.ι fun p => by
    let φ := algebraMap T p.asIdeal.ResidueField
    obtain ⟨u', gA, hb, hk, -⟩ := base hO hS c T s x u h p.asIdeal.ResidueField φ
    refine ⟨p.asIdeal.ResidueField, inferInstance, φ, u'.X, u'.ι, gA, PrimeSpectrum.ext ?_, hb.1, hb.2.1, hk⟩
    show Ideal.comap φ ⊥ = p.asIdeal
    rw [← RingHom.ker_eq_comap_bot, Ideal.ker_algebraMap_residueField]
  have hE : KEq u.X u.u.pol c.i.t := of_fib u.X hM ht0 htu
    (fun ι _ hK _ _ _ _ j hj ht => KottwitzConditionOnFibres.exists_factor_of_localizations hM ι hK j hj ht fun m _ => by
      obtain ⟨u', gA, hb, -, hk⟩ := base hO hS c T s x u h (Localization.AtPrime m) (algebraMap T _)
      exact ⟨u'.X, gA, u'.u.pol, hb.1, u'.u.pol_isInvertible, locIso_of_iso _ hb.2.2.1, hk⟩)
    fun Ω _ _ φ => by
      obtain ⟨u', gA, hb, -, hk⟩ := base hO hS c T s x u h Ω φ
      exact ⟨u'.X, gA, u'.u.pol, hb.1, u'.u.pol_isInvertible, locIso_of_iso _ hb.2.2.1, hk⟩
  refine ⟨hK, hE, ⟨fun b S t y z => ?_, fun A _ _ y H => ?_⟩⟩
  · have := (rosati_iff_isRosatiFamily u.ι hM).1 u.ros (star b) S t y z
    rw [star_star] at this
    exact this.symm
  · exact (hE A y).1 ((inK_iff_pairing_eq_zero hM y).2 fun T' ψ z => by rw [bil_comm]; exact H T' ψ z)
theorem clause7 (hO : ObjectBaseChange₂) (hS : ShEx) (hK : LocalIsogenyCalculus) (hH : Height) (hR : RkCalc) (c : Cx) (κ : Type) [Field κ]
    [IsAlgClosed κ] (s : c.O₀ →+* κ) [IsLocalHom s] (x : Sp κ ⟶ c.S.X) (u : NaiveModuliObject c.i κ) (h : c.IsObjectAtPoint s x u) :
    c.L.HasHeightAndDimension (toAbelianSchemeWithAction u) := by
  obtain ⟨⟨d, Dv, hD, hr⟩, -, -⟩ := clause4 hO hS c κ s x u h
  let sk := s.comp c.s₀
  have h0 : ∀ a ∈ maximalIdeal c.O₀, s a = 0 := fun a ha => by
    by_contra h1
    exact (mem_maximalIdeal a).1 ha (isUnit_of_map_unit s a (IsUnit.mk0 _ h1))
  have hl : (c.L.l : κ) = 0 := by
    have := h0 _ c.ov.1
    simpa using this
  let ρ : c.D.I → c.D.O →+* κ := fun w => sk.comp (c.D.τ w)
  have he : ∀ w w', ρ w (c.L.e w') = if w = w' then 1 else 0 := fun w w' => by
    have := h0 _ (c.ov.2.2 w w')
    rw [map_sub, sub_eq_zero] at this
    refine this.trans ?_
    split_ifs <;> simp
  have hlv : ∀ y : d.V, (c.L.l : Module.End κ d.V) y = 0 := fun y => by
    rw [Module.End.natCast_apply, ← Nat.cast_smul_eq_nsmul κ, hl, zero_smul]
  have rel : ∀ (b e b' : c.D.O) (n : ℤ), b * e = n * e + (c.L.l : c.D.O) * b' → ∀ v, Dv b (Dv e v) = (n : κ) • Dv e v :=
    fun b e b' n hb v => by
      have := congrArg (fun f => Dv f v) hb
      simp only [map_mul, map_add, map_intCast, map_natCast, LinearMap.add_apply, Module.End.mul_apply, hlv, add_zero,
        Module.End.intCast_apply] at this
      rw [this, Int.cast_smul_eq_zsmul]
  have rρ : ∀ (w : c.D.I) (b e b' : c.D.O) (n : ℤ), b * e = n * e + (c.L.l : c.D.O) * b' → ρ w e = 1 → ρ w b = n :=
    fun w b e b' n hb h1 => by
      have := congrArg (ρ w) hb
      simpa only [map_mul, map_add, map_intCast, map_natCast, h1, hl, zero_mul, add_zero, mul_one] using this
  have hww : ∀ w, ρ w (c.L.e w) = 1 := fun w => by rw [he, if_pos rfl]
  have key1 : ∀ w v, Dv (c.L.e w) v = v → Dv c.D.α v = ρ w c.D.α • v := fun w v hv => by
    obtain ⟨n, b', hb⟩ := c.L.split w c.D.α
    have r1 := rel _ _ _ _ hb v
    rw [hv] at r1
    rw [rρ w _ _ _ _ hb (hww w)]
    exact r1
  have hidem : ∀ w v, Dv (c.L.e w) (Dv (c.L.e w) v) = Dv (c.L.e w) v := fun w v => by
    obtain ⟨n, b', hb⟩ := c.L.split w (c.L.e w)
    rw [rel _ _ _ _ hb v, ← rρ w _ _ _ _ hb (hww w), hww w, one_smul]
  have hcomm : ∀ (b : c.D.O) v, Dv c.D.α (Dv b v) = Dv b (Dv c.D.α v) := fun b v => by
    have := congrArg (fun f => Dv f v) (mul_comm c.D.α b)
    simpa only [map_mul, Module.End.mul_apply] using this
  have hdist : ∀ w w', w ≠ w' → ρ w c.D.α - ρ w' c.D.α ≠ 0 := fun w w' hne heq => by
    have hu : IsUnit (sk c.D.dis) := c.ok.2.2.map s
    have hd : (c.D.τ w c.D.α - c.D.τ w' c.D.α) ∣ c.D.dis := by
      unfold Dat.dis
      exact Dvd.dvd.mul_left ((Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩)).trans
        (Finset.dvd_prod_of_mem (fun j => ∏ j' ∈ Finset.univ.erase j, (c.D.τ j c.D.α - c.D.τ j' c.D.α))
          (Finset.mem_univ w))) _
    have h1 := isUnit_of_dvd_unit (map_dvd sk hd) hu
    rw [map_sub, show sk (c.D.τ w c.D.α) - sk (c.D.τ w' c.D.α) = 0 from heq] at h1
    exact not_isUnit_zero h1
  have key2 : ∀ w v, Dv c.D.α v = ρ w c.D.α • v → Dv (c.L.e w) v = v := fun w v hv => by
    have hz : ∀ w', w' ≠ w → Dv (c.L.e w') v = 0 := fun w' hne => by
      have y1 := key1 w' _ (hidem w' v)
      rw [hcomm, hv, map_smul] at y1
      have y2 : (ρ w c.D.α - ρ w' c.D.α) • Dv (c.L.e w') v = 0 := by rw [sub_smul, y1, sub_self]
      exact (smul_eq_zero.1 y2).resolve_left (hdist _ _ hne.symm)
    obtain ⟨b, hb⟩ := c.L.e_sum
    have h1 := congrArg (fun f => Dv f v) hb
    simp only [map_sum, LinearMap.sum_apply, map_add, map_one, map_mul, map_natCast, LinearMap.add_apply,
      Module.End.mul_apply, Module.End.one_apply, hlv, add_zero] at h1
    rwa [Finset.sum_eq_single w (fun w' _ hne => hz w' hne) (by simp)] at h1
  have hfin : ∀ w, Module.finrank κ (c.L.LieAlgebraPart w (toAbelianSchemeWithAction u) d) = Rank.r := fun w => by
    obtain ⟨X', ⟨τ⟩⟩ := (hK.tw c.D.O c.D.I c.L c.D.g κ hl).1 1 (toAbelianSchemeWithAction u)
    have hv := ((hK.dz c.D.O c.D.I c.L c.D.g κ hl w (toAbelianSchemeWithAction u) X' τ d).2.2 Dv hD).2
    have e : c.L.LieAlgebraPart w (toAbelianSchemeWithAction u) d = LinearMap.ker (Dv c.D.α - sk (c.D.τ w c.D.α) • (1 : Module.End κ d.V)) := by
      ext v
      rw [hv, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.smul_apply, Module.End.one_apply]
      exact ⟨key1 w v, key2 w v⟩
    rw [e]
    have := hr w ⊥
    rwa [Module.rankAtStalk_eq_finrank_of_free] at this
  exact ((hR c.D.O c.D.I c.L c.D.g κ hl (toAbelianSchemeWithAction u)).1 d
    fun w => hH c.D.O c.D.I c.L c.D.g κ w (toAbelianSchemeWithAction u) c.D.g_pos c.D.rk).1 hfin
end CorrespondenceLocalPoints
theorem objAt (hO : ObjectBaseChange₂) (hS : ShEx) (hK : LocalIsogenyCalculus) (hH : Height) (hR : RkCalc) : ObjAt := fun c =>
  ⟨fun T _ s x hx => let ⟨u, hu⟩ := c.S.pt_surj s (x ≫ c.S.c) ((Category.assoc _ _ _).trans hx); ⟨u, hu.symm⟩,
   fun T _ s x u h => by
    have h' : x ≫ c.S.c = c.S.pt s u := h
    show x ≫ c.S.c ≫ c.S.π = _
    rw [← Category.assoc, h', c.S.pt_over],
   fun T T' _ _ s σ x u v h => CorrespondenceObjectBaseChange.clause3 hO c T T' s σ x u v h,
   fun T _ _ s x u h => CorrespondenceLocalPoints.clause4 hO hS c T s x u h,
   fun T _ _ s x x' u u' θ m h1 h2 h3 h4 h5 h6 => CorrespondenceObjectBaseChange.clause5 c T s x x' u u' θ m h1 h2 h3 h4 h5 h6,
   fun T _ u v _ g h => CorrespondenceObjectBaseChange.clause6 c T u v g h,
   fun κ _ _ s _ x u h => CorrespondenceLocalPoints.clause7 hO hS hK hH hR c κ s x u h⟩
end IwahoriModel.IsogenyCorrespondence
end
end

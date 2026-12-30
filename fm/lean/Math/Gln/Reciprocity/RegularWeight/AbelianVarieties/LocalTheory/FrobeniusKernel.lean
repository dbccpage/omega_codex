import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.PlacesAsIdeals
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ObjectDescent
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.Defs
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace IwahoriModel.FrobeniusKernelOrder
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS UnitaryShimuraModels.FiniteAlgebraDimension
variable {κ : Type} [Field κ] {g : ℕ} {X Y : AbS κ g} {T : Type} [CommRing T] [Algebra κ T]
  {σ : κ →+* κ} {gA : Y.A ⟶ X.A} {Q : ℕ} {F : Hom X Y}
theorem frob_ex {p : ℕ} (hp : p.Prime) (hl : (p : κ) = 0) (T : Type) [CommRing T] [Algebra κ T] :
    ∃ σ' : T →+* T, ∀ y, σ' y = y ^ p := by
  rcases subsingleton_or_nontrivial T with h | h
  · exact ⟨RingHom.id T, fun _ => Subsingleton.elim _ _⟩
  · have : CharP κ p := (CharP.charP_iff_prime_eq_zero hp).2 hl
    have := charP_of_injective_algebraMap (algebraMap κ T).injective p
    have := Fact.mk hp
    exact ⟨frobenius T p, fun y => frobenius_def _ y⟩
theorem frob_iff (bc : IsBC σ X Y gA) (hF : IsFrob gA Q F) {σ' : T →+* T} (h : ∀ y, σ' y = y ^ Q) (x : X.P T) :
    Hom.app F _ x = 0 ↔ spm σ' ≫ x.1 = spm σ' ≫ (0 : X.P T).1 := by
  rw [← hF T σ' x h, ← hF T σ' 0 h, map_zero]
  refine ⟨fun e => by rw [e], fun e => Subtype.ext (bc.pb.hom_ext e ?_)⟩
  rw [(Hom.app F _ x).2, (0 : Y.P T).2]
theorem frob_tau (bc : IsBC σ X Y gA) (hF : IsFrob gA Q F) {σ' : T →+* T} (h : ∀ y, σ' y = y ^ Q)
    (d : X.Lie) (I : Ideal T) (hI : I * I = ⊥) (hker : ∀ t ∈ I, σ' t = 0) (z : I ⊗[κ] d.V) :
    Hom.app F _ (d.τ T I hI z) = 0 := by
  rw [frob_iff bc hF h]
  have e1 : spm σ' = spm (Ideal.Quotient.lift I σ' hker) ≫ spm (Ideal.Quotient.mk I) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, Ideal.Quotient.lift_comp_mk]
  have e2 : spm (Ideal.Quotient.mk I) ≫ (d.τ T I hI z).1 = spm (Ideal.Quotient.mk I) ≫ (0 : X.P T).1 := by
    change (P.map X (Ideal.Quotient.mkₐ κ I) (d.τ T I hI z)).1 = (P.map X (Ideal.Quotient.mkₐ κ I) 0).1
    rw [(d.range T I hI _).1 ⟨z, rfl⟩, map_zero]
  rw [e1, Category.assoc, Category.assoc, e2]
theorem rep_inj {S : Fn X} {A : Type} [CommRing A] [Algebra κ A] {x₀ : X.P A} (r : Rep X S A x₀)
    {T : Type} [CommRing T] (f f' : A →+* T) (hc : ∀ a, f' (algebraMap κ A a) = f (algebraMap κ A a))
    (e : spm f ≫ x₀.1 = spm f' ≫ x₀.1) : f = f' := by
  let := (f.comp (algebraMap κ A)).toAlgebra
  exact congrArg AlgHom.toRingHom (r.inj (h := ⟨f, fun _ => rfl⟩) (h' := ⟨f', hc⟩) (Subtype.ext e))
theorem frob_rep (bc : IsBC σ X Y gA) (hF : IsFrob gA Q F) {σ' : T →+* T} (hσ : ∀ y, σ' y = y ^ Q)
    {S : Fn X} {A : Type} [CommRing A] [Algebra κ A] {x₀ : X.P A} (r : Rep X S A x₀) {ε : A →ₐ[κ] κ}
    (hε : P.map X ε x₀ = 0) (h : A →ₐ[κ] T) :
    Hom.app F _ (P.map X h x₀) = 0 → ∀ u, ε u = 0 → h u ^ Q = 0 := by
  have h0 : P.map X ((Algebra.ofId κ T).comp ε) x₀ = 0 := by rw [← map_map, hε, map_zero]
  have hh : ∀ h : A →ₐ[κ] T, spm σ' ≫ (P.map X h x₀).1 = spm (σ'.comp h.toRingHom) ≫ x₀.1 := fun h => by
    change spm σ' ≫ spm h.toRingHom ≫ x₀.1 = _
    rw [← Category.assoc, ← Spec.map_comp]; rfl
  rw [frob_iff bc hF hσ, ← h0, hh, hh]
  intro e u hu
  have := DFunLike.congr_fun (rep_inj r _ _ (by simp) e) u
  rw [← hσ]
  simpa [hu] using this
end IwahoriModel.FrobeniusKernelOrder
namespace IwahoriModel
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace FrobeniusKernelOrder
open UnitaryShimuraModels.FiniteAlgebraDimension DifferentialTangentAction
variable {κ : Type} [Field κ] {g : ℕ} {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W)
theorem primaryAt_sub_algebraPoint (X : AbelianSchemeWithAction O κ g) (w : W) {T : Type} [CommRing T] [Algebra κ T] {x y : X.X.P T}
    (hx : L.IsPrimaryPoint X w x) (hy : L.IsPrimaryPoint X w y) : L.IsPrimaryPoint X w (x - y) := by
  obtain ⟨n, h1, h2⟩ := hx
  obtain ⟨n', h1', h2'⟩ := hy
  refine ⟨n + n', ?_, ?_⟩
  · have ex' : L.l ^ (n + n') • x = 0 := by rw [add_comm, pow_add, mul_smul, h1, smul_zero]
    have ey' : L.l ^ (n + n') • y = 0 := by rw [pow_add, mul_smul, h1', smul_zero]
    rw [smul_sub, ex', ey', sub_self]
  · have ex : ∀ z : X.X.P T, orderActionOnPoints X.i ((1 - L.e w) ^ (n + n')) z =
        orderActionOnPoints X.i ((1 - L.e w) ^ n') (orderActionOnPoints X.i ((1 - L.e w) ^ n) z) := fun z => by
      rw [← OrderActionQuasiInverse.pt_mul, ← pow_add, add_comm]
    have ey : orderActionOnPoints X.i ((1 - L.e w) ^ (n + n')) y =
        orderActionOnPoints X.i ((1 - L.e w) ^ n) (orderActionOnPoints X.i ((1 - L.e w) ^ n') y) := by
      rw [← OrderActionQuasiInverse.pt_mul, ← pow_add]
    simp only [orderActionOnPoints] at ex ey h2 h2' ⊢
    rw [map_sub, ex, ey, h2, h2', map_zero, map_zero, sub_self]
theorem kernelAt_isGrp (X : AbelianSchemeWithAction O κ g) (w : W) {Y : AbS κ g} (f : Hom X.X Y) : (L.KernelAtPlace w f).IsGrp := fun T _ _ =>
  ⟨⟨map_zero _, 0, by simp, by simp [orderActionOnPoints]⟩, fun x y hx hy => ⟨by rw [map_sub, hx.1, hy.1, sub_self],
    primaryAt_sub_algebraPoint L X w hx.2 hy.2⟩⟩
theorem ker_grp {X : AbS κ g} {S : PointSubfunctor X} (hS : S.IsGrp) {g' : ℕ} {Y : AbS κ g'} (h : Hom X Y) :
    (S.ker h).IsGrp := fun T _ _ =>
  ⟨⟨(hS T).1, map_zero _⟩, fun x y hx hy => ⟨(hS T).2 x y hx.1 hy.1, by rw [map_sub, hx.2, hy.2, sub_self]⟩⟩
variable (hl : (L.l : κ) = 0)
include hl
theorem frobenius_apply_tangentVector_eq_zero {X X' : AbelianSchemeWithAction O κ g} (τ : L.FrobeniusTwistData₃ 1 X X') (d : X.X.Lie) (v : d.V) : Hom.app τ.F _ (tv d v) = 0 := by
  obtain ⟨σ', hσ'⟩ := frob_ex L.prime hl (DualNumber κ)
  refine frob_tau τ.bc τ.frob (σ' := σ') (fun y => by rw [pow_one]; exact hσ' y) d (_root_.UnitaryShimuraModels.FiniteAlgebraDimension.dualNumberEpsIdeal κ) _root_.UnitaryShimuraModels.FiniteAlgebraDimension.dualNumberEpsIdeal_mul_self₂
    (fun t ht => ?_) _
  have h2 : t * t = 0 := by
    have := Ideal.mul_mem_mul ht ht
    rwa [_root_.UnitaryShimuraModels.FiniteAlgebraDimension.dualNumberEpsIdeal_mul_self₂, Ideal.mem_bot] at this
  rw [hσ', ← Nat.sub_add_cancel L.prime.two_le, pow_add, pow_two, h2, mul_zero]
theorem tangent_in_kernelAt_frobenius {X X' : AbelianSchemeWithAction O κ g} (τ : L.FrobeniusTwistData₃ 1 X X') (d : X.X.Lie) (w : W) {v : d.V} (hv : v ∈ L.LieAlgebraPart w X d) :
    TanIn d (L.KernelAtPlace w τ.F) v := by
  refine (mem_tangentKernelAt_iff L hl X d τ.F w v).1 (Submodule.mem_inf.2 ⟨hv, ?_⟩)
  refine (Submodule.mem_iInf _).2 fun d' => (Submodule.mem_iInf _).2 fun D => (Submodule.mem_iInf _).2 fun hD => ?_
  exact tangentVector_injective d' (by rw [← app_tv_eq_tv_of_isD hD, frobenius_apply_tangentVector_eq_zero L hl τ d v, map_zero])
theorem degreeAt_frobenius_eq_finrank_lie [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (dg : DegreeAtPlaceCalculus) (tw : TwCalc) (tl : IwahoriModel.ModuliPoints.TanLow)
    (w : W) (X X' : AbelianSchemeWithAction O κ g) (τ : L.FrobeniusTwistData₃ 1 X X') (d : X.X.Lie) :
    L.HasKernelDegreeAtPlace w τ.F (Module.finrank κ (L.LieAlgebraPart w X d)) := by
  have hQ : IsLinearQuasiInvertible τ.F := ((tw O W L g κ hl).2.2 1 X X' τ).1
  obtain ⟨⟨dd, hdd⟩, -⟩ := dg O W L g κ w X X' X τ.F hQ
  obtain ⟨A, _, _, x₀, _, hA, r⟩ := ord_rep (S := L.KernelAtPlace w τ.F) hdd
  have h0 : L.KernelAtPlace w τ.F κ 0 := ((kernelAt_isGrp L X w τ.F) κ).1
  obtain ⟨ε, hε⟩ := r.ex h0
  obtain ⟨σ', hσ'⟩ := frob_ex L.prime hl A
  have hσ1 : ∀ y, σ' y = y ^ L.l ^ 1 := fun y => by rw [pow_one]; exact hσ' y
  have hq : ∀ u, ε u = 0 → u ^ L.l = 0 := fun u hu => by
    have := frob_rep τ.bc τ.frob hσ1 r hε (AlgHom.id κ A) (by rw [map_id]; exact r.self.1) u hu
    simpa using this
  have hU : ∀ v, L.KernelAtPlace w τ.F (DualNumber κ) (tv d v) → v ∈ L.LieAlgebraPart w X d := fun v hv =>
    (mem_lieAlgebraPart_iff L hl X d w (actionDifferential X.i d) (isDifferential_actionDifferential X.i d) v).2 ((primary_tangentVector_iff L hl X d w v).1 hv.2)
  have hup := MiddleDegreeVanishing.DualNumberTangentRankBound.upper d r ε hε L.prime.pos hq _ hU
  let bs := Module.finBasis κ (L.LieAlgebraPart w X d)
  have hli : LinearIndependent κ (fun i => (bs i : d.V)) :=
    bs.linearIndependent.map' _ (Submodule.ker_subtype _)
  have hlow := tl κ L.l g _ _ X.X d (L.KernelAtPlace w τ.F) (fun i => (bs i : d.V)) L.prime hl (kernelAt_isGrp L X w τ.F) hdd
    hli (fun i => tangent_in_kernelAt_frobenius L hl τ d w (bs i).2)
  rw [hA] at hup
  have h1 := L.prime.one_lt
  have : dd = Module.finrank κ (L.LieAlgebraPart w X d) :=
    le_antisymm ((Nat.pow_le_pow_iff_right h1).1 hup) ((Nat.pow_le_pow_iff_right h1).1 hlow)
  rw [← this]; exact hdd
end FrobeniusKernelOrder
end IwahoriModel
namespace IwahoriModel.FrobeniusKernelOrder
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS UnitaryShimuraModels.FiniteAlgebraDimension DifferentialTangentAction
variable {κ : Type} [Field κ] {g : ℕ} {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W) (hl : (L.l : κ) = 0)
include hl
theorem mem_tangentKernel_iff_derivative_eq_zero {X : AbelianSchemeWithAction O κ g} {Y : AbS κ g} (d : X.X.Lie) (h : Hom X.X Y) (w : W) {v : d.V} :
    v ∈ L.TangentKernelAt w X d h ↔ v ∈ L.LieAlgebraPart w X d ∧ ∀ (d' : Y.Lie) (D : d.V →ₗ[κ] d'.V), Lie.IsDifferentialOf d d' h D → D v = 0 := by
  simp only [SplitPlaceIdempotents.TangentKernelAt, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
theorem tangentKernel_eq_lie_of_frobenius_dvdAt {X X' Y : AbelianSchemeWithAction O κ g} (τ : L.FrobeniusTwistData₃ 1 X X') (d : X.X.Lie) (w : W) (h : Hom X.X Y.X)
    (hdv : L.DividesAtPlace w τ.F h) : L.TangentKernelAt w X d h = L.LieAlgebraPart w X d := by
  refine le_antisymm inf_le_left fun v hv => (mem_tangentKernel_iff_derivative_eq_zero L hl d h w).2 ⟨hv, fun d' D hD => tangentVector_injective d' ?_⟩
  obtain ⟨b, ρ, hb, hc⟩ := hdv
  obtain ⟨c, hc0, hcb⟩ := proj_unit L hl (actionDifferential X.i d) hb
  have hP := (mem_lieAlgebraPart_iff L hl X d w (actionDifferential X.i d) (isDifferential_actionDifferential X.i d) v).1 hv
  have hv' : actionDifferential X.i d b (c⁻¹ • v) = v := by
    rw [map_smul, ← hP, ← Module.End.mul_apply, hcb, LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ hc0,
      one_smul]
  rw [map_zero, ← app_tv_eq_tv_of_isD hD, ← hv', ← act_tangentVector₂, orderActionOnPoints, ← Hom.comp_app, hc, Hom.comp_app, frobenius_apply_tangentVector_eq_zero L hl τ d, map_zero]
theorem action_eq_self_of_pow_smul_eq_zero {X : AbelianSchemeWithAction O κ g} (w : W) {b b' b'' : O} {n : ℕ}
    (hb1 : b - 1 = (L.l : O) ^ (n + 1) * b' + (1 - L.e w) ^ (n + 1) * b'') {T : Type} [CommRing T] [Algebra κ T]
    {x : X.X.P T} (hn1 : L.l ^ n • x = 0) (hn2 : orderActionOnPoints X.i ((1 - L.e w) ^ n) x = 0) : orderActionOnPoints X.i b x = x := by
  have hb : b = 1 + ((b' * (L.l : O)) * ((L.l ^ n : ℕ) : O) + (b'' * (1 - L.e w)) * (1 - L.e w) ^ n) := by
    push_cast; linear_combination hb1
  have t1 : orderActionOnPoints X.i ((L.l ^ n : ℕ) : O) x = 0 := by rw [OrderActionQuasiInverse.pt_nat, hn1]
  rw [hb, OrderActionQuasiInverse.pt_add, OrderActionQuasiInverse.pt_one, OrderActionQuasiInverse.pt_add, OrderActionQuasiInverse.pt_mul X.i (b' * (L.l : O)) _ x,
    OrderActionQuasiInverse.pt_mul X.i (b'' * (1 - L.e w)) _ x, t1, hn2]
  simp [orderActionOnPoints]
theorem dif_b {V : Type} [AddCommGroup V] [Module κ V] (D : O →+* Module.End κ V) (w : W) {b b' b'' : O} (n : ℕ)
    (hb1 : b - 1 = (L.l : O) ^ (n + 1) * b' + (1 - L.e w) ^ (n + 1) * b'')
    (hbu : ∀ u, u ≠ w → ∃ b₁ b₂, b = (L.l : O) ^ (n + 1) * b₁ + (1 - L.e u) ^ (n + 1) * b₂) :
    D b = D (L.e w) := by
  have key : ∀ u (b₁ b₂ : O), D ((L.l : O) ^ (n + 1) * b₁ * L.e u + (1 - L.e u) ^ (n + 1) * L.e u * b₂) = 0 := by
    intro u b₁ b₂
    have hi : IsIdempotentElem (D (L.e u)) := proj_idem L hl D u
    have e1 : (L.l : O) ^ (n + 1) * b₁ * L.e u = (L.l : O) * ((L.l : O) ^ n * b₁ * L.e u) := by ring
    have e2 : D ((1 - L.e u) ^ (n + 1) * L.e u * b₂) = 0 := by
      rw [map_mul, map_mul, map_pow, map_sub, map_one, hi.one_sub.pow_succ_eq n, sub_mul, one_mul, hi.eq, sub_self,
        zero_mul]
    rw [map_add, e1, differential_prime_mul_eq_zero L hl D, e2, add_zero]
  have hu : ∀ u, u ≠ w → D b * D (L.e u) = 0 := by
    intro u hu
    obtain ⟨b₁, b₂, h⟩ := hbu u hu
    rw [← map_mul, h, show ((L.l : O) ^ (n + 1) * b₁ + (1 - L.e u) ^ (n + 1) * b₂) * L.e u =
      (L.l : O) ^ (n + 1) * b₁ * L.e u + (1 - L.e u) ^ (n + 1) * L.e u * b₂ by ring, key]
  have hw : D b * D (L.e w) = D (L.e w) := by
    rw [← map_mul, show b * L.e w = L.e w + ((L.l : O) ^ (n + 1) * b' * L.e w + (1 - L.e w) ^ (n + 1) * L.e w * b'')
      by linear_combination (L.e w) * hb1, map_add, key, add_zero]
  calc D b = D b * ∑ u, D (L.e u) := by rw [proj_sum L hl D, mul_one]
    _ = D b * D (L.e w) := by rw [Finset.mul_sum, Finset.sum_eq_single w (fun u _ h => hu u h) (by simp)]
    _ = _ := hw
theorem frobenius_dvdAt_of_tangentKernel_eq_lie [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [IsAlgClosed κ] (dv : DivisibilityAtPlaceCalculus) (dg : DegreeAtPlaceCalculus)
    (tw : TwCalc) (fs : FinSub) (tl : IwahoriModel.ModuliPoints.TanLow) (w : W) {X X' Y : AbelianSchemeWithAction O κ g} (τ : L.FrobeniusTwistData₃ 1 X X') (d : X.X.Lie)
    (h : Hom X.X Y.X) (hlin : IsOrderLinearHom X.i Y.i h) (heq : L.TangentKernelAt w X d h = L.LieAlgebraPart w X d) : L.DividesAtPlace w τ.F h := by
  have hQ : IsLinearQuasiInvertible τ.F := ((tw O W L g κ hl).2.2 1 X X' τ).1
  rw [((dv O W L g κ).2.2.2.2.2 w X X' Y τ.F h hQ hlin).1]
  have hdg := _root_.IwahoriModel.FrobeniusKernelOrder.degreeAt_frobenius_eq_finrank_lie L hl dg tw tl w X X' τ d
  obtain ⟨A, _, _, x₀, _, hA, r⟩ := ord_rep (S := L.KernelAtPlace w τ.F) hdg
  obtain ⟨d'⟩ := (UnitaryShimuraModels.lieEx_holds κ g Y.X).1
  obtain ⟨Dh, hDh⟩ := exists_isDifferential₂ d d' h
  have hz : ∀ v, Dh (actionDifferential X.i d (L.e w) v) = 0 := fun v => by
    have hv : actionDifferential X.i d (L.e w) v ∈ L.LieAlgebraPart w X d := by
      rw [lieAlgebraPart_eq_range L X d w _ (isDifferential_actionDifferential X.i d)]; exact ⟨v, rfl⟩
    rw [← heq] at hv
    exact ((mem_tangentKernel_iff_derivative_eq_zero L hl d h w).1 hv).2 d' Dh hDh
  intro T _ _ x hx
  obtain ⟨hFx, hPr⟩ := hx
  refine ⟨?_, hPr⟩
  obtain ⟨n, hn1, hn2⟩ := hPr
  obtain ⟨b, -, ⟨b', b'', hb1⟩, hbu⟩ := ((dv O W L g κ).1 w).2.2.2.2.2.2 (n + 1)
  have hD'' : Lie.IsDifferentialOf d d' (Hom.comp h (End.h (X.i b))) 0 := by
    have := _root_.IwahoriModel.DifferentialTangentAction.isDifferential_comp₃ (isDifferential_actionDifferential X.i d b) hDh
    rwa [dif_b L hl (actionDifferential X.i d) w n hb1 hbu, show Dh ∘ₗ actionDifferential X.i d (L.e w) = 0 from LinearMap.ext hz] at this
  let bs := Module.finBasis κ (L.LieAlgebraPart w X d)
  have hli : LinearIndependent κ (fun i => (bs i : d.V)) :=
    bs.linearIndependent.map' _ (Submodule.ker_subtype _)
  obtain ⟨n', hn', hord'⟩ := (fs κ g X.X d (L.KernelAtPlace w τ.F) _ hdg).1 g Y.X (Hom.comp h (End.h (X.i b)))
  have hlow := tl κ L.l g n' _ X.X d ((L.KernelAtPlace w τ.F).ker (Hom.comp h (End.h (X.i b)))) (fun i => (bs i : d.V))
    L.prime hl (ker_grp (kernelAt_isGrp L X w τ.F) _) hord' hli (fun i hh =>
      ⟨tangent_in_kernelAt_frobenius L hl τ d w (bs i).2 hh, by rw [tan_eq, app_tv_eq_tv_of_isD hD'', LinearMap.zero_apply, map_zero]⟩)
  obtain ⟨B, _, _, y₀, _, hB, r'⟩ := ord_rep hord'
  have hx' := r.le_of_rank r' (r'.self).1 (by rw [hA, hB]; exact le_antisymm hlow hn') ⟨hFx, n, hn1, hn2⟩
  rw [← action_eq_self_of_pow_smul_eq_zero L hl w hb1 hn1 hn2, orderActionOnPoints, ← Hom.comp_app]
  exact hx'.2
end IwahoriModel.FrobeniusKernelOrder
namespace IwahoriModel
open DifferentialTangentAction FrobeniusKernelOrder
theorem derivativeZero_of_tangent_lower_bound (dv : DivisibilityAtPlaceCalculus) (dg : DegreeAtPlaceCalculus) (tw : TwCalc) (fs : FinSub) (tl : IwahoriModel.ModuliPoints.TanLow) : ZeroDifferentialFrobeniusDegree := by
  intro O _ _ _ _ _ W _ L g κ _ _ hl w X X' τ d
  exact ⟨_root_.IwahoriModel.FrobeniusKernelOrder.degreeAt_frobenius_eq_finrank_lie L hl dg tw tl w X X' τ d, fun Y h hlin => ⟨fun v => mem_tangentKernelAt_iff L hl X d h w v,
    ⟨tangentKernel_eq_lie_of_frobenius_dvdAt L hl τ d w h, frobenius_dvdAt_of_tangentKernel_eq_lie L hl dv dg tw fs tl w τ d h hlin⟩⟩,
    fun D hD => ⟨lieAlgebraPart_eq_range L X d w D hD, fun v => mem_lieAlgebraPart_iff L hl X d w D hD v⟩⟩
theorem derivativeZero_of_placeCalculi (dv : DivisibilityAtPlaceCalculus) (dg : DegreeAtPlaceCalculus) (tw : TwCalc) (fs : FinSub) : ZeroDifferentialFrobeniusDegree :=
  derivativeZero_of_tangent_lower_bound dv dg tw fs IwahoriModel.ModuliPoints.tangent_lower_bound_holds
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option linter.unusedVariables false
noncomputable section
namespace IwahoriModel
namespace FrobeniusTypeIsogeny
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.PlacesAboveResidueChar _root_.IwahoriModel.OrderActionQuasiInverse _root_.IwahoriModel.IsogenyAtPlaceCancellation
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {R : Type} [CommRing R] [IsNoetherianRing R] {g : ℕ} {u w : W}

theorem eqv_trans {X Y₁ Y₂ Y₃ : AbelianSchemeWithAction O R g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} {f₃ : Hom X.X Y₃.X}
    (h : L.Eqv u f₁ f₂) (h' : L.Eqv u f₂ f₃) : L.Eqv u f₁ f₃ :=
  ⟨dividesAt_trans L h.1 h'.1, dividesAt_trans L h'.2 h.2⟩
theorem eqv_symm {X Y₁ Y₂ : AbelianSchemeWithAction O R g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (h : L.Eqv u f₁ f₂) : L.Eqv u f₂ f₁ :=
  ⟨h.2, h.1⟩
theorem eqv_pre {X Y Y₁ Y₂ : AbelianSchemeWithAction O R g} {f : Hom X.X Y.X} {g₁ : Hom Y.X Y₁.X} {g₂ : Hom Y.X Y₂.X} (hf : IsOrderLinearHom X.i Y.i f)
    (h : L.Eqv u g₁ g₂) : L.Eqv u (Hom.comp g₁ f) (Hom.comp g₂ f) :=
  ⟨dividesAt_comp_right L hf h.1, dividesAt_comp_right L hf h.2⟩
theorem eqv_smul {X Y₁ Y₂ : AbelianSchemeWithAction O R g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} {n : ℕ} (hn : 0 < n)
    (h : L.Eqv u f₁ f₂) : L.Eqv u (n • f₁) (n • f₂) :=
  ⟨(dividesAt_nsmul_iff L hn).2 h.1, (dividesAt_nsmul_iff L hn).2 h.2⟩
theorem dvdAt_comp_of_dvdAt {X Y₁ Y₂ Y₃ : AbelianSchemeWithAction O R g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (k : Hom Y₂.X Y₃.X)
    (h : L.DividesAtPlace u f₁ f₂) : L.DividesAtPlace u f₁ (Hom.comp k f₂) := by
  obtain ⟨b, ρ, hU, he⟩ := h
  exact ⟨b, Hom.comp k ρ, hU, by rw [Hom.comp_assoc, he, Hom.comp_assoc]⟩
theorem dvdAt_comp_self {X Y Y₁ : AbelianSchemeWithAction O R g} (f : Hom X.X Y.X) (k : Hom Y.X Y₁.X) : L.DividesAtPlace u f (Hom.comp k f) :=
  dvdAt_comp_of_dvdAt k (dividesAt_refl L u f)

section twist
variable (hT : TwCalc) (hl : (L.l : R) = 0)
include hT hl
theorem tw_ex (n : ℕ) (X : AbelianSchemeWithAction O R g) : ∃ X', Nonempty (L.FrobeniusTwistData₃ n X X') := (hT O W L g R hl).1 n X
theorem tw_q {n : ℕ} {X X' : AbelianSchemeWithAction O R g} (τ : L.FrobeniusTwistData₃ n X X') : IsLinearQuasiInvertible τ.F := ((hT O W L g R hl).2.2 n X X' τ).1
theorem tw_map {n : ℕ} {X X' Y Y' : AbelianSchemeWithAction O R g} (τ : L.FrobeniusTwistData₃ n X X') (τ' : L.FrobeniusTwistData₃ n Y Y') (f : Hom X.X Y.X) :
    ∃ f', Hom.comp τ'.F f = Hom.comp f' τ.F := by
  have h := ((hT O W L g R hl).2.2 n X X' τ).2.2.2.2.2.2.2 Y Y' τ'
  obtain ⟨f', hf⟩ := h.1 f
  exact ⟨f', (h.2.2 f f' hf).1⟩
theorem dvdAt_twist_of_dvdAt {n : ℕ} {X X' Y₁ Y₁' Y₂ Y₂' : AbelianSchemeWithAction O R g} (τ : L.FrobeniusTwistData₃ n X X') (τ₁ : L.FrobeniusTwistData₃ n Y₁ Y₁') (τ₂ : L.FrobeniusTwistData₃ n Y₂ Y₂')
    {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} {f₁' : Hom X'.X Y₁'.X} {f₂' : Hom X'.X Y₂'.X}
    (h₁ : Hom.comp τ₁.F f₁ = Hom.comp f₁' τ.F) (h₂ : Hom.comp τ₂.F f₂ = Hom.comp f₂' τ.F)
    (hd : L.DividesAtPlace u f₁ f₂) : L.DividesAtPlace u f₁' f₂' := by
  obtain ⟨b, ρ, hU, he⟩ := hd
  obtain ⟨ρ', hρ⟩ := tw_map hT hl τ₁ τ₂ ρ
  have hq := tw_q hT hl τ
  refine ⟨b, ρ', hU, cancel hq.2 ?_⟩
  rw [Hom.comp_assoc, ← hq.1 b, ← Hom.comp_assoc, ← h₂, Hom.comp_assoc, he, ← Hom.comp_assoc, hρ,
    Hom.comp_assoc, h₁, Hom.comp_assoc]
theorem eqv_tw {n : ℕ} {X X' Y₁ Y₁' Y₂ Y₂' : AbelianSchemeWithAction O R g} (τ : L.FrobeniusTwistData₃ n X X') (τ₁ : L.FrobeniusTwistData₃ n Y₁ Y₁') (τ₂ : L.FrobeniusTwistData₃ n Y₂ Y₂')
    {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} {f₁' : Hom X'.X Y₁'.X} {f₂' : Hom X'.X Y₂'.X}
    (h₁ : Hom.comp τ₁.F f₁ = Hom.comp f₁' τ.F) (h₂ : Hom.comp τ₂.F f₂ = Hom.comp f₂' τ.F)
    (hd : L.Eqv u f₁ f₂) : L.Eqv u f₁' f₂' :=
  ⟨dvdAt_twist_of_dvdAt hT hl τ τ₁ τ₂ h₁ h₂ hd.1, dvdAt_twist_of_dvdAt hT hl τ τ₂ τ₁ h₂ h₁ hd.2⟩
theorem eqv_F {n : ℕ} {X X' X'' : AbelianSchemeWithAction O R g} (τ : L.FrobeniusTwistData₃ n X X') (τ' : L.FrobeniusTwistData₃ n X X'') : L.Eqv u τ.F τ'.F := by
  obtain ⟨θ, -, -, -, e, -⟩ := ((hT O W L g R hl).2.2 n X X' τ).2.2.2.2.1 X'' τ'
  obtain ⟨θ', -, -, -, e', -⟩ := ((hT O W L g R hl).2.2 n X X'' τ').2.2.2.2.1 X' τ
  exact ⟨e ▸ dvdAt_comp_self _ _, e' ▸ dvdAt_comp_self _ _⟩
theorem eqv_F2 {X X₁ X₂ X' : AbelianSchemeWithAction O R g} (τ₁ : L.FrobeniusTwistData₃ 1 X X₁) (τ₂ : L.FrobeniusTwistData₃ 1 X₁ X₂) (τ : L.FrobeniusTwistData₃ 2 X X') :
    L.Eqv u (Hom.comp τ₂.F τ₁.F) τ.F := by
  obtain ⟨τ', -, e, -⟩ := ((hT O W L g R hl).2.2 1 X X₁ τ₁).2.2.2.2.2.1 1 X₂ τ₂
  rw [← e]
  exact eqv_F hT hl (n := 2) τ' τ
end twist

section unique
variable {t : ℕ} {X Y₁ Y₂ : AbelianSchemeWithAction O R g} {c : Cl.Pic X.X.A} {c₁ : Cl.Pic Y₁.X.A} {c₂ : Cl.Pic Y₂.X.A}
theorem id_dvdAt₂ {X Y : AbelianSchemeWithAction O R g} (f : Hom X.X Y.X) : L.DividesAtPlace u (Hom.id X.X) f := by
  have := dvdAt_comp_self (L := L) (u := u) (X := X) (Y := X) (Hom.id X.X) f
  rwa [Hom.comp_id] at this
theorem dvdAt_id_of_type_two_mul_rank (K : LocalIsogenyCalculus) [IsLocalRing R] {f : Hom X.X Y₁.X} (h : L.IsIsogenyOfHeckeType w (2 * Rank.r) c c₁ f) : L.DividesAtPlace w f (Hom.id X.X) := by
  have h0 : L.HasKernelDegreeAtPlace w f 0 := by simpa using h.dg
  exact ((K.dg O W L g R w X Y₁ Y₁ f (isQuasiInvertible_of_isogenyAtPlace h.toAtW)).2.2.2.2.1).1 h0
theorem frobeniusAtPlace_unique (K : LocalIsogenyCalculus) (hl : (L.l : R) = 0) (ht : ¬ L.l ∣ t) (p₁ : IsPol Y₁ c₁ t) (p₂ : IsPol Y₂ c₂ t)
    {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (h₁ : L.IsFrobeniusType w c c₁ f₁) (h₂ : L.IsFrobeniusType w c c₂ f₂) : IsoBy c₁ c₂ f₁ f₂ := by
  obtain ⟨X', ⟨τ⟩⟩ := tw_ex K.tw hl 1 X
  exact (K.fw O W L g R w 1 t X Y₁ Y₂ c c₁ c₂ f₁ f₂ ht p₁ p₂).2 h₁.1.toAtW h₂.1.toAtW
    (Or.inl (eqv_trans (h₁.2 X' τ) (eqv_symm (h₂.2 X' τ))))
theorem phi_unique (K : LocalIsogenyCalculus) (hl : (L.l : R) = 0) (ht : ¬ L.l ∣ t) (p₁ : IsPol Y₁ c₁ t) (p₂ : IsPol Y₂ c₂ t)
    {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (h₁ : L.IsPhi w c c₁ f₁) (h₂ : L.IsPhi w c c₂ f₂) : IsoBy c₁ c₂ f₁ f₂ := by
  obtain ⟨X', ⟨τ⟩⟩ := tw_ex K.tw hl 2 X
  exact (K.fw O W L g R w 1 t X Y₁ Y₂ c c₁ c₂ f₁ f₂ ht p₁ p₂).2 h₁.1 h₂.1
    (Or.inl (eqv_trans (h₁.2 X' τ) (eqv_symm (h₂.2 X' τ))))
theorem type_two_mul_rank_unique (K : LocalIsogenyCalculus) [IsLocalRing R] (ht : ¬ L.l ∣ t) (p₁ : IsPol Y₁ c₁ t) (p₂ : IsPol Y₂ c₂ t)
    {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (h₁ : L.IsIsogenyOfHeckeType w (2 * Rank.r) c c₁ f₁) (h₂ : L.IsIsogenyOfHeckeType w (2 * Rank.r) c c₂ f₂) : IsoBy c₁ c₂ f₁ f₂ :=
  (K.fw O W L g R w 1 t X Y₁ Y₂ c c₁ c₂ f₁ f₂ ht p₁ p₂).2 h₁.toAtW h₂.toAtW
    (Or.inl ⟨dividesAt_trans L (dvdAt_id_of_type_two_mul_rank K h₁) (id_dvdAt₂ f₂), dividesAt_trans L (dvdAt_id_of_type_two_mul_rank K h₂) (id_dvdAt₂ f₁)⟩)
theorem mul_dvdAt_of_ne_place (K : LocalIsogenyCalculus) (ht : ¬ L.l ∣ t) (pX : IsPol X c t) (p₁ : IsPol Y₁ c₁ t) {a : Hom X.X Y₁.X}
    (A : L.AtW w 1 c c₁ a) (hd : L.DividesAtPlace w a (L.mul X 1)) (hu : u ≠ w) : L.DividesAtPlace u (L.mul X 1) a := by
  by_cases h : u = L.c w
  · subst h
    obtain ⟨a', e⟩ := A.qi
    exact ((K.fw O W L g R w (2 * 1) t X Y₁ X c c₁ c a (L.mul X 1) ht p₁ pX).1 a' (L.mul X 1) A.lin (mul_lin L X 1) e
      (by rw [mul_mul', two_mul']) A.mult (mult_mul L X c 1)).1.1 hd
  · exact (A.off u hu h).2
end unique
end FrobeniusTypeIsogeny
namespace FrobeniusTypeIsogeny
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.PlacesAboveResidueChar _root_.IwahoriModel.OrderActionQuasiInverse _root_.IwahoriModel.IsogenyAtPlaceCancellation _root_.IwahoriModel.FrobeniusTypeIsogeny
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {R : Type} [CommRing R] [IsNoetherianRing R] {g : ℕ} {u w : W} {t : ℕ}
  {X Y₁ Y₂ Y₃ : AbelianSchemeWithAction O R g} {c : Cl.Pic X.X.A} {c₁ : Cl.Pic Y₁.X.A} {c₂ : Cl.Pic Y₂.X.A} {c₃ : Cl.Pic Y₃.X.A}

theorem mul_two_dvdAt_comp {a₁ : Hom X.X Y₁.X} {a₂ : Hom Y₁.X Y₂.X} (hl₁ : IsOrderLinearHom X.i Y₁.i a₁) (d₁ : L.DividesAtPlace u (L.mul X 1) a₁)
    (d₂ : L.DividesAtPlace u (L.mul Y₁ 1) a₂) : L.DividesAtPlace u (L.mul X 2) (Hom.comp a₂ a₁) := by
  have e1 := (dividesAt_nsmul_iff L (pow_pos (l_pos L) 1)).2 d₁
  rw [mul_eq L X (a := 1) (b := 1) (d := 2) rfl] at e1
  have e2 := dividesAt_comp_right L hl₁ d₂
  rw [Hom.nsmul_id_comp] at e2
  exact dividesAt_trans L e1 e2

theorem mul_two_dvdAt_comp_of_dvdAt_id {s : Hom Y₃.X Y₂.X} {s' : Hom Y₂.X Y₃.X} {P : Hom X.X Y₂.X} (hs : IsLinearQuasiInvertible s) (hP : IsOrderLinearHom X.i Y₂.i P)
    (e : Hom.comp s' s = L.mul Y₃ 2) (hd : L.DividesAtPlace w s (Hom.id Y₃.X)) : L.DividesAtPlace w (L.mul X 2) (Hom.comp s' P) := by
  obtain ⟨b, ρ, hU, he⟩ := hd
  rw [Hom.id_comp] at he
  have h1 : Hom.comp s ρ = End.h (Y₂.i b) := cancel hs.2 (by rw [Hom.comp_assoc, ← he, hs.1 b])
  refine ⟨b, Hom.comp ρ P, hU, ?_⟩
  rw [Hom.comp_assoc, hP b, ← h1, Hom.comp_assoc, ← Hom.comp_assoc s', e, Hom.nsmul_id_comp, Hom.comp_nsmul_id]

theorem phi_F (K : LocalIsogenyCalculus) (hl : (L.l : R) = 0) {a₁ : Hom X.X Y₁.X} {a₂ : Hom Y₁.X Y₂.X}
    (h₁ : L.IsFrobeniusType w c c₁ a₁) (h₂ : L.IsFrobeniusType w c₁ c₂ a₂) {X' : AbelianSchemeWithAction O R g} (τ : L.FrobeniusTwistData₃ 2 X X') :
    L.Eqv w (Hom.comp a₂ a₁) τ.F := by
  obtain ⟨X₁, ⟨τ₁⟩⟩ := tw_ex K.tw hl 1 X
  obtain ⟨X₂, ⟨τ₂⟩⟩ := tw_ex K.tw hl 1 X₁
  obtain ⟨Y', ⟨τY⟩⟩ := tw_ex K.tw hl 1 Y₁
  obtain ⟨a', ha'⟩ := tw_map K.tw hl τ₁ τY a₁
  have e2 := eqv_pre h₁.1.lin (h₂.2 Y' τY)
  have e4 := eqv_tw K.tw hl τ₁ τY τ₂ ha' rfl (h₁.2 X₁ τ₁)
  have e5 := eqv_pre (tw_q K.tw hl τ₁).1 e4
  rw [ha'] at e2
  exact eqv_trans e2 (eqv_trans e5 (eqv_F2 K.tw hl τ₁ τ₂ τ))

theorem phi_exists (K : LocalIsogenyCalculus) [IsLocalRing R] (hl : (L.l : R) = 0) (ht : ¬ L.l ∣ t) (pX : IsPol X c t)
    (p₁ : IsPol Y₁ c₁ t) (p₂ : IsPol Y₂ c₂ t) {a₁ : Hom X.X Y₁.X} {a₂ : Hom Y₁.X Y₂.X} {s : Hom Y₃.X Y₂.X}
    (h₁ : L.IsFrobeniusType w c c₁ a₁) (h₂ : L.IsFrobeniusType w c₁ c₂ a₂) (hs : L.IsIsogenyOfHeckeType w (2 * Rank.r) c₃ c₂ s) :
    ∃ h, L.IsPhi w c c₃ h ∧ Hom.comp s h = Hom.comp a₂ a₁ := by
  have A₁ := h₁.1.toAtW
  have A₂ := h₂.1.toAtW
  have S := hs.toAtW
  have hsq := isQuasiInvertible_of_isogenyAtPlace S
  have lp : ∀ r, 0 < L.l ^ r := fun r => pow_pos (l_pos L) r
  obtain ⟨s', e⟩ := S.qi
  have S' := isogenyAt_symm_of_comp_eq_mul K.adj S e
  have e' : Hom.comp s s' = L.mul Y₂ 2 := (q_flip (lp 2) S.lin e).2
  have AP := isogenyAt_comp A₁ A₂
  have AG := isogenyAt_comp AP S'
  have hdv : ∀ v, L.DividesAtPlace v (L.mul X 2) (Hom.comp s' (Hom.comp a₂ a₁)) := fun v => by
    by_cases hv : v = w
    · subst hv
      exact mul_two_dvdAt_comp_of_dvdAt_id hsq AP.lin e (dvdAt_id_of_type_two_mul_rank K hs)
    · exact dvdAt_comp_of_dvdAt s' (mul_two_dvdAt_comp A₁.lin (mul_dvdAt_of_ne_place K ht pX p₁ A₁ h₁.1.dv hv) (mul_dvdAt_of_ne_place K ht p₁ p₂ A₂ h₂.1.dv hv))
  obtain ⟨h, hh⟩ := factor_all L (mul_lin L X 2) (f' := Hom.id X.X) (r := 2) (Hom.id_comp _) hdv
  rw [Hom.comp_nsmul_id] at hh
  have AH : L.AtW w 1 c c₃ h := isogenyAt_of_pow_smul K.adj (s := 2) (d := 1) ht pX (by rw [hh]; exact AG)
  have hc : Hom.comp s h = Hom.comp a₂ a₁ := tors_free (lp 2) (by
    rw [← Hom.comp_nsmul, hh, ← Hom.comp_assoc, e', Hom.nsmul_id_comp])
  refine ⟨h, ⟨AH, fun X' τ => ?_⟩, hc⟩
  obtain ⟨b, ρ, hU, he⟩ := dvdAt_id_of_type_two_mul_rank K hs
  rw [Hom.id_comp] at he
  have e1 : L.Eqv w h (Hom.comp a₂ a₁) := by
    rw [← hc]
    exact ⟨dvdAt_comp_self _ _, ⟨b, ρ, hU, by rw [← Hom.comp_assoc, ← he, AH.lin b]⟩⟩
  exact eqv_trans e1 (phi_F K hl h₁ h₂ τ)

end FrobeniusTypeIsogeny

theorem frobeniusAtPlaceCalculus_of_localIsogenyCalculus (K : LocalIsogenyCalculus) : FrobeniusAtPlaceCalculus := by
  intro O _ _ _ _ _ W _ L g R _ _ hl w t X Y₁ Y₂ c c₁ c₂ ht pX p₁ p₂
  refine ⟨fun f₁ f₂ => FrobeniusTypeIsogeny.frobeniusAtPlace_unique K hl ht p₁ p₂, fun f₁ f₂ => FrobeniusTypeIsogeny.phi_unique K hl ht p₁ p₂,
    fun hR f₁ f₂ => ?_, fun hR Y₃ c₃ a₁ a₂ s p₃ h₁ h₂ hs => ?_⟩
  · exact FrobeniusTypeIsogeny.type_two_mul_rank_unique K ht p₁ p₂
  · exact FrobeniusTypeIsogeny.phi_exists K hl ht pX p₁ p₂ h₁ h₂ hs
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option linter.unusedVariables false
noncomputable section
namespace IwahoriModel
namespace IsogenyChainInvariant
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.PlacesAboveResidueChar _root_.IwahoriModel.OrderActionQuasiInverse _root_.IwahoriModel.IsogenyAtPlaceCancellation _root_.IwahoriModel.FrobeniusTypeIsogeny
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {R : Type} [CommRing R] [IsNoetherianRing R] {g : ℕ} {t : ℕ} {X : AbelianSchemeWithAction O R g} {c : Cl.Pic X.X.A}

structure ChainCompositeInvariant (L : SplitPlaceIdempotents O W) (X : AbelianSchemeWithAction O R g) (c : Cl.Pic X.X.A) (ws : List W) (y : Tgt X t) : Prop where
  lin : IsOrderLinearHom X.i y.Y.i y.f
  qi : ∃ k : Hom y.Y.X X.X, Hom.comp k y.f = L.mul X (2 * ws.length)
  mult : Mult c y.c y.f (L.l ^ (2 * ws.length))
  off : ∀ u, u ∉ ws → L.c u ∉ ws → L.Eqv u y.f (L.mul X ws.length)
  old : ∀ u, u ∈ ws → ∀ (X' : AbelianSchemeWithAction O R g) (τ : L.FrobeniusTwistData₃ 2 X X'), L.Eqv u y.f (L.l ^ (ws.length - 1) • τ.F)

theorem mul_zero' (X : AbelianSchemeWithAction O R g) : L.mul X 0 = Hom.id X.X := by simp [SplitPlaceIdempotents.mul]

theorem inv_nil (h : IsPol X c t) : ChainCompositeInvariant L X c [] (⟨X, c, h, Hom.id X.X⟩ : Tgt X t) := by
  refine ⟨fun b => by rw [Hom.id_comp, Hom.comp_id], ⟨L.mul X 0, by simp only [List.length_nil, Nat.mul_zero, Hom.comp_id]⟩,
    ?_, fun u _ _ => ?_, fun u hu => absurd hu (by simp)⟩
  · have := mult_mul L X c 0
    rwa [mul_zero'] at this
  · simp only [List.length_nil, mul_zero']
    exact ⟨dividesAt_refl L u _, dividesAt_refl L u _⟩

theorem inv_cons (hT : TwCalc) (hl : (L.l : R) = 0) {w : W} {ws : List W} {y : Tgt X t} {Z : AbelianSchemeWithAction O R g}
    {c' : Cl.Pic Z.X.A} {hp : IsPol Z c' t} {h : Hom y.Y.X Z.X} (I : ChainCompositeInvariant L X c ws y) (hφ : L.IsPhi w y.c c' h)
    (hnd : (w :: ws).Nodup) (hc : ∀ v ∈ w :: ws, L.c v ∉ w :: ws) :
    ChainCompositeInvariant L X c (w :: ws) (⟨Z, c', hp, Hom.comp h y.f⟩ : Tgt X t) := by
  have lp : ∀ r, 0 < L.l ^ r := fun r => pow_pos (l_pos L) r
  have hw : w ∉ ws := (List.nodup_cons.1 hnd).1
  have hcw : L.c w ∉ ws := fun hm => hc w (by simp) (List.mem_cons_of_mem _ hm)
  have hlen : (w :: ws).length = ws.length + 1 := rfl
  have hnear : ∀ u, u ≠ w → u ≠ L.c w → L.Eqv u (Hom.comp h y.f) (L.l ^ 1 • y.f) := fun u h1 h2 => by
    have := eqv_pre I.lin (hφ.1.off u h1 h2)
    rwa [Hom.nsmul_id_comp] at this
  refine ⟨fun b => ?_, ?_, ?_, fun u h1 h2 => ?_, fun u hu X' τ => ?_⟩
  · show Hom.comp (Hom.comp h y.f) _ = Hom.comp _ (Hom.comp h y.f)
    rw [Hom.comp_assoc, I.lin b, ← Hom.comp_assoc, hφ.1.lin b, Hom.comp_assoc]
  · obtain ⟨k, hk⟩ := I.qi
    obtain ⟨k', hk'⟩ := hφ.1.qi
    refine ⟨Hom.comp k k', ?_⟩
    show Hom.comp (Hom.comp k k') (Hom.comp h y.f) = _
    rw [Hom.comp_assoc, ← Hom.comp_assoc k', hk', Hom.nsmul_id_comp, Hom.comp_nsmul, hk,
      mul_eq L X (a := 2 * 1) (b := 2 * ws.length) (d := 2 * (w :: ws).length) (by rw [hlen]; ring)]
  · have := mult_comp I.mult hφ.1.mult
    rw [← pow_add] at this
    rwa [show 2 * 1 + 2 * ws.length = 2 * (w :: ws).length by rw [hlen]; ring] at this
  · have hu₁ : u ≠ w := fun e => h1 (e ▸ List.mem_cons_self)
    have hu₂ : u ≠ L.c w := fun e => h2 (by rw [e, L.cc]; exact List.mem_cons_self)
    have e1 := eqv_smul (lp 1) (I.off u (fun m => h1 (List.mem_cons_of_mem _ m)) (fun m => h2 (List.mem_cons_of_mem _ m)))
    rw [mul_eq L X (a := 1) (b := ws.length) (d := (w :: ws).length) (by rw [hlen]; ring)] at e1
    exact eqv_trans (hnear u hu₁ hu₂) e1
  · rw [hlen, Nat.add_sub_cancel]
    rcases List.mem_cons.1 hu with rfl | hm
    · obtain ⟨Y', ⟨τY⟩⟩ := tw_ex hT hl 2 y.Y
      obtain ⟨f', hf'⟩ := tw_map hT hl τ τY y.f
      have e1 := eqv_pre I.lin (hφ.2 Y' τY)
      rw [hf'] at e1
      have e2 := eqv_tw hT hl τ τY τ hf' (f₂ := L.mul X ws.length) (f₂' := L.mul X' ws.length)
        (by rw [Hom.comp_nsmul_id, Hom.nsmul_id_comp]) (I.off u hw hcw)
      have e3 := eqv_pre (tw_q hT hl τ).1 e2
      rw [Hom.nsmul_id_comp] at e3
      exact eqv_trans e1 e3
    · have hu₁ : u ≠ w := fun e => hw (e ▸ hm)
      have hu₂ : u ≠ L.c w := fun e => hcw (e ▸ hm)
      have e1 := eqv_smul (lp 1) (I.old u hm X' τ)
      have hpos : 0 < ws.length := List.length_pos_of_mem hm
      rw [smul_smul, ← pow_add, show 1 + (ws.length - 1) = ws.length by omega] at e1
      exact eqv_trans (hnear u hu₁ hu₂) e1

theorem chain_inv (hT : TwCalc) (hl : (L.l : R) = 0) {ws : List W} {y : Tgt X t} (h : PhiIsogenyChain L t X c ws y) :
    ws.Nodup → (∀ v ∈ ws, L.c v ∉ ws) → ChainCompositeInvariant L X c ws y := by
  induction h with
  | nil hp => exact fun _ _ => inv_nil hp
  | cons w ws y Z c' hp h _ hφ ih =>
    intro hnd hc
    refine inv_cons hT hl (ih (List.nodup_cons.1 hnd).2 fun v hv hm => ?_) hφ hnd hc
    exact hc v (List.mem_cons_of_mem _ hv) (List.mem_cons_of_mem _ hm)
end IsogenyChainInvariant
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS

theorem allPhi_of_localIsogenyCalculus (K : LocalIsogenyCalculus) : AllPhi := by
  intro O _ _ _ _ _ W _ L g R _ _ hl t X X' c ws y τ ht pX hne hnd hiff hch
  have lp : ∀ r, 0 < L.l ^ r := fun r => pow_pos (IsogenyAtPlaceCancellation.l_pos L) r
  have I := IsogenyChainInvariant.chain_inv K.tw hl hch hnd (fun v hv => (hiff v).1 hv)
  have hpos : 0 < ws.length := List.length_pos_iff.2 hne
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil ws hne
  have hq := FrobeniusTypeIsogeny.tw_q K.tw hl τ
  have hM := (((K.tw O W L g R hl).2.2 2 X X' τ).2.2.2.1 c).1
  have p' : IsPol X' (Cl.pbc τ.gA c) t :=
    ((K.bc O W L g R R τ.σ).2 X X X X' X' X' τ.gA τ.gA τ.gA ⟨τ.bc, τ.lin⟩ ⟨τ.bc, τ.lin⟩ ⟨τ.bc, τ.lin⟩).1 c t pX
  obtain ⟨k, hk⟩ := I.qi
  have hk₂ : Hom.comp (L.l ^ (ws.length - 1) • τ.V) (L.l ^ (ws.length - 1) • τ.F) = L.mul X (2 * ws.length) := by
    rw [Hom.comp_nsmul, Hom.nsmul_comp, τ.VF, IsogenyAtPlaceCancellation.mul_eq L X (a := ws.length - 1) (b := 2) (d := ws.length + 1) (by omega),
      IsogenyAtPlaceCancellation.mul_eq L X (a := ws.length - 1) (b := ws.length + 1) (d := 2 * ws.length) (by omega)]
  have hm₂ : Mult c (Cl.pbc τ.gA c) (L.l ^ (ws.length - 1) • τ.F) (L.l ^ (2 * ws.length)) := by
    have := IsogenyAtPlaceCancellation.mult_nsmul hM (L.l ^ (ws.length - 1))
    rwa [← pow_mul, ← pow_add, show (ws.length - 1) * 2 + 2 = 2 * ws.length by omega] at this
  refine ((K.fw O W L g R w (2 * ws.length) t X y.Y X' c y.c (Cl.pbc τ.gA c) y.f (L.l ^ (ws.length - 1) • τ.F) ht y.pol p').1
    k _ I.lin (IsogenyAtPlaceCancellation.smul_lin hq.1 _) hk hk₂ I.mult hm₂).2 fun u => ?_
  by_cases hu : u ∈ ws
  · exact Or.inl (I.old u hu X' τ)
  · refine Or.inr (I.old (L.c u) ((hiff _).2 ?_) X' τ)
    rwa [L.cc]
end IwahoriModel
end
end

import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.Degrees
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.PairingsIsogenyAdjoints
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
section
set_option linter.unusedSectionVars false
open CategoryTheory
noncomputable section
namespace UnitaryCusps.AdjointBaseChange
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl IwahoriModel IwahoriModel.AbelianSchemeProduct
section core
variable {O : Type} [CommRing O] [StarRing O] {R : Type} [CommRing R] {g : ℕ} {X Y₁ Y₂ : AbelianSchemeWithAction O R g}
  {c : Pic X.X.A} {c₁ : Pic Y₁.X.A} {c₂ : Pic Y₂.X.A} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X}
  {g₁ : Hom Y₁.X X.X} {g₂ : Hom Y₂.X X.X}
theorem adjComp {Z : AbelianSchemeWithAction O R g} {c₃ : Pic Z.X.A} {F : Hom Y₁.X Z.X} {V : Hom Z.X Y₁.X}
    (A : Adj c c₁ f₁ g₁) (B : Adj c₁ c₃ F V) : Adj c c₃ (Hom.comp F f₁) (Hom.comp g₁ V) := by
  intro T s x y
  simp only [Hom.comp_app]
  rw [B, A]
theorem adjSmul (n : ℕ) (A : Adj c c₁ f₁ g₁) : Adj c c₁ (n • f₁) (n • g₁) := by
  intro T s x y
  rw [Hom.app_nsmul, Hom.app_nsmul, bil_nsmul_left, bil_nsmul_right, A]
theorem oLinear_nsmul (n : ℕ) (l₁ : IsOrderLinearHom X.i Y₁.i f₁) : IsOrderLinearHom X.i Y₁.i (n • f₁) := fun b => by
  rw [Hom.nsmul_comp, Hom.comp_nsmul, l₁ b]
theorem adjCore (ad : AdjCalc) [IsNoetherianRing R] {t N₁ N₂ : ℕ} (hN : 0 < N₁) (hco : Nat.Coprime t N₁)
    (p₁ : IsPol Y₁ c₁ t) (p₂ : IsPol Y₂ c₂ t)
    (l₂ : IsOrderLinearHom X.i Y₂.i f₂) (A₁ : Adj c c₁ f₁ g₁) (k₁ : Hom.comp f₁ g₁ = N₁ • Hom.id Y₁.X)
    (A₂ : Adj c c₂ f₂ g₂) (e₂ : Hom.comp g₂ f₂ = N₂ • Hom.id X.X) {b : O} {ρ : Hom Y₁.X Y₂.X}
    (hρ : Hom.comp f₂ (End.h (X.i b)) = Hom.comp ρ f₁) :
    ∃ ρ' : Hom Y₂.X Y₁.X, N₁ • Hom.comp ρ' f₂ = N₂ • Hom.comp f₁ (End.h (X.i (star b))) := by
  have hh : N₁ • ρ = Hom.comp (End.h (Y₂.i b)) (Hom.comp f₂ g₁) := by
    rw [← Hom.comp_nsmul_id ρ, ← k₁, ← comp_assoc', ← hρ, l₂ b, comp_assoc']
  have A : Adj c₂ c₁ (Hom.comp f₁ (Hom.comp g₂ (End.h (Y₂.i (star b))))) (N₁ • ρ) := by
    intro T s y₂ y₁
    rw [hh]
    simp only [Hom.comp_app]
    have h1 := A₁ T s (Hom.app g₂ s (Hom.app (End.h (Y₂.i (star b))) s y₂)) y₁
    have h2 := p₂.ros b T s (Hom.app f₂ s (Hom.app g₁ s y₁)) y₂
    have h3 := A₂ T s (Hom.app g₁ s y₁) (Hom.app (End.h (Y₂.i (star b))) s y₂)
    rw [h1, bil_comm c₂, bil_comm c]
    exact (h2.trans h3).symm
  obtain ⟨ρ', hρ'⟩ := (ad R g Y₂.X Y₁.X c₂ c₁).2.2.2 O Y₁.i t N₁ _ _ ρ p₁ hN hco A rfl
  refine ⟨ρ', ?_⟩
  rw [← Hom.nsmul_comp _ ρ' f₂, ← hρ', comp_assoc', comp_assoc', ← l₂ (star b), ← comp_assoc' g₂, e₂,
    Hom.nsmul_id_comp, Hom.comp_nsmul]
end core
end UnitaryCusps.AdjointBaseChange
namespace UnitaryCusps.AdjointBaseChange
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl IwahoriModel IwahoriModel.AbelianSchemeProduct UnitaryVanishing
theorem cancelN {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type}
    [Fintype W] {L : SplitPlaceIdempotents O W} {g : ℕ} {R : Type} [CommRing R] [IsNoetherianRing R] (dv : DivisibilityAtPlaceCalculus) {X Z : AbelianSchemeWithAction O R g}
    {n : ℕ} (hn : 0 < n) {ρ ρ' : Hom X.X Z.X} (h : n • ρ = n • ρ') : ρ = ρ' := by
  obtain ⟨-, d2, -, -, d5, -⟩ := dv O W L g R
  exact (d5 X X Z (End.h (X.i 1)) ρ ρ' (d2 X 1 one_ne_zero)).2.2.2 n hn h
end UnitaryCusps.AdjointBaseChange
namespace UnitaryCusps.AdjointBaseChange
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl IwahoriModel IwahoriModel.AbelianSchemeProduct UnitaryVanishing
theorem conjugatePlaceDvdReversal_holds (K : IwahoriModel.LocalIsogenyCalculus) : ConjugatePlaceDvdReversal := by
  intro O _ _ _ _ _ W _ L g T _ _ w t X c y₁ y₂ ht hX a₁ a₂
  obtain ⟨g₁, e₁⟩ := a₁.qi
  obtain ⟨g₂, e₂⟩ := a₂.qi
  refine ⟨((K.fw O W L g T w 2 t X y₁.Y y₂.Y c y₁.c y₂.c y₁.f y₂.f ht y₁.pol y₂.pol).1 g₁ g₂ a₁.lin a₂.lin e₁ e₂
    a₁.mult a₂.mult).1, ?_⟩
  intro hl Y' τ
  obtain ⟨d1, d2, d3, d4, d5, -⟩ := K.dv O W L g T
  obtain ⟨-, -, tw⟩ := K.tw O W L g T hl
  obtain ⟨qF, qV, FV, adjF, -⟩ := tw 1 y₁.Y Y' τ
  have ob : IsActionBaseChange τ.σ y₁.Y Y' τ.gA := ⟨τ.bc, τ.lin⟩
  have pol' : IsPol Y' (Cl.pbc τ.gA y₁.c) t :=
    ((K.bc O W L g T T τ.σ).2 y₁.Y y₁.Y y₁.Y Y' Y' Y' τ.gA τ.gA τ.gA ob ob ob).1 y₁.c t y₁.pol
  have hl0 : 0 < L.l := L.prime.pos
  have h2 : 0 < L.l ^ 2 := pow_pos hl0 2
  have hco : ∀ n, Nat.Coprime t (L.l ^ n) := fun n =>
    Nat.Coprime.pow_right n (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd L.prime).2 ht))
  have A₁ : Adj c y₁.c y₁.f g₁ := ((K.adj T g X.X y₁.Y.X c y₁.c).1 y₁.f g₁ _ h2 a₁.mult e₁).1
  have A₂ : Adj c y₂.c y₂.f g₂ := ((K.adj T g X.X y₂.Y.X c y₂.c).1 y₂.f g₂ _ h2 a₂.mult e₂).1
  have k₁ : Hom.comp y₁.f g₁ = L.l ^ 2 • Hom.id y₁.Y.X := (d4 X y₁.Y y₁.f g₁ _ h2 a₁.lin e₁).2
  have k₂ : Hom.comp y₂.f g₂ = L.l ^ 2 • Hom.id y₂.Y.X := (d4 X y₂.Y y₂.f g₂ _ h2 a₂.lin e₂).2
  have q₁ : IsLinearQuasiInvertible (X := X) (Y := y₁.Y) y₁.f := ⟨a₁.lin, g₁, _, h2, e₁⟩
  have qf : IsLinearQuasiInvertible (X := X) (Y := Y') (Hom.comp τ.F y₁.f) := d3 X y₁.Y Y' y₁.f τ.F q₁ qF
  have Af : Adj c (Cl.pbc τ.gA y₁.c) (Hom.comp τ.F y₁.f) (Hom.comp g₁ τ.V) := adjComp A₁ (adjF y₁.c).2
  have ef : Hom.comp (Hom.comp g₁ τ.V) (Hom.comp τ.F y₁.f) = L.l ^ 3 • Hom.id X.X := by
    rw [comp_assoc', ← comp_assoc' τ.V, τ.VF, Hom.nsmul_id_comp, Hom.comp_nsmul, e₁, smul_smul]
    congr 1; ring
  have kf : Hom.comp (Hom.comp τ.F y₁.f) (Hom.comp g₁ τ.V) = L.l ^ 3 • Hom.id Y'.X := by
    rw [comp_assoc', ← comp_assoc' y₁.f, k₁, Hom.nsmul_id_comp, Hom.comp_nsmul, FV, smul_smul]
    congr 1; ring
  constructor
  · rintro ⟨b, ρ, hb, hρ⟩
    obtain ⟨ρ', hρ'⟩ := adjCore K.adj h2 (hco 2) y₂.pol pol' qf.1 A₂ k₂ Af ef hρ
    refine ⟨star b, ρ', ((d1 w).2.2.2.1 b).1 hb, cancelN (L := L) K.dv h2 ?_⟩
    rw [Hom.nsmul_comp, smul_smul, hρ', ← pow_succ]
  · rintro ⟨b, ρ, hb, hρ⟩
    have h3 : 0 < L.l ^ 3 := pow_pos hl0 3
    have e₂' : Hom.comp (L.l • g₂) (L.l • y₂.f) = L.l ^ 4 • Hom.id X.X := by
      rw [Hom.nsmul_comp, Hom.comp_nsmul, e₂, smul_smul, smul_smul]
      congr 1; ring
    obtain ⟨ρ', hρ'⟩ := adjCore K.adj h3 (hco 3) pol' y₂.pol (oLinear_nsmul _ a₂.lin) Af kf (adjSmul _ A₂) e₂' hρ
    have hu := ((d1 (L.c w)).2.2.2.1 b).1 hb
    rw [L.cc] at hu
    refine ⟨star b, ρ', hu, (cancelN (L := L) K.dv (pow_pos hl0 4) ?_).symm⟩
    rw [← hρ', Hom.comp_nsmul, smul_smul, ← pow_succ]
end UnitaryCusps.AdjointBaseChange
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
def VerschiebungTangentKernelBound : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ], (L.l : κ) = 0 →
  ∀ (u : W) (M : ℕ) (X₀ X X' : AbelianSchemeWithAction O κ g) (c : Cl.Pic X₀.X.A) (t : ℕ) (π : Hom X₀.X X.X) (τ : L.FrobeniusTwistData₃ M X X') (d : X'.X.Lie),
  1 ≤ M → ¬ L.l ∣ t → IsPol X₀ c t → IsLinearQuasiInvertible π → L.HasHeightAndDimension X₀ → L.l ^ (Rank.r - 1) ≤ primaryTorsionPointCard L (L.c u) X₀ κ →
  Module.finrank κ (L.TangentKernelAt u X' d τ.V) ≤ 1
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace UnitaryCusps.DifferentialBaseChangeFrame
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Lie
variable {R : Type} [CommRing R] {g g' g'' : ℕ} {X : AbS R g} {Y : AbS R g'} {Z : AbS R g''}

theorem dif_spec (d : X.Lie) (d' : Y.Lie) (φ : Hom X Y) : Lie.IsDifferentialOf d d' φ (UnitaryVanishing.dif d d' φ) :=
  Classical.epsilon_spec ((UnitaryShimuraModels.lieD_holds R g g' X Y d d' φ).exists)

theorem dif_eq (d : X.Lie) (d' : Y.Lie) (φ : Hom X Y) (D : d.V →ₗ[R] d'.V) (h : Lie.IsDifferentialOf d d' φ D) :
    UnitaryVanishing.dif d d' φ = D :=
  (UnitaryShimuraModels.lieD_holds R g g' X Y d d' φ).unique (dif_spec d d' φ) h

theorem app_id {T : SmallScheme₄} (t : T ⟶ Sp R) (x : X.Pt t) : Hom.app (Hom.id X) t x = x :=
  Subtype.ext (Category.comp_id _)

theorem app_zero {T : SmallScheme₄} (t : T ⟶ Sp R) (x : X.Pt t) : Hom.app (0 : Hom X Y) t x = 0 :=
  map_zero (Pt.res Y x.1 x.2)

theorem dif_id (d : X.Lie) : UnitaryVanishing.dif d d (Hom.id X) = LinearMap.id :=
  dif_eq d d _ _ fun T _ _ I h a v => by rw [app_id]; rfl

theorem dif_comp (d : X.Lie) (d' : Y.Lie) (d'' : Z.Lie) (ψ : Hom Y Z) (φ : Hom X Y) :
    UnitaryVanishing.dif d d'' (Hom.comp ψ φ) = UnitaryVanishing.dif d' d'' ψ ∘ₗ UnitaryVanishing.dif d d' φ :=
  dif_eq d d'' _ _ fun T _ _ I h a v => by
    rw [Hom.comp_app, dif_spec d d' φ, dif_spec d' d'' ψ]; rfl

theorem dif_add (d : X.Lie) (d' : Y.Lie) (φ ψ : Hom X Y) :
    UnitaryVanishing.dif d d' (φ + ψ) = UnitaryVanishing.dif d d' φ + UnitaryVanishing.dif d d' ψ :=
  dif_eq d d' _ _ fun T _ _ I h a v => by
    rw [Hom.add_app, dif_spec d d' φ, dif_spec d d' ψ, LinearMap.add_apply, TensorProduct.tmul_add, map_add]

theorem dif_zero (d : X.Lie) (d' : Y.Lie) : UnitaryVanishing.dif d d' (0 : Hom X Y) = 0 :=
  dif_eq d d' _ _ fun T _ _ I h a v => by
    rw [app_zero, LinearMap.zero_apply, TensorProduct.tmul_zero, map_zero]

theorem dif_nsmul (d : X.Lie) (d' : Y.Lie) (φ : Hom X Y) (n : ℕ) :
    UnitaryVanishing.dif d d' (n • φ) = n • UnitaryVanishing.dif d d' φ := by
  induction n with
  | zero => rw [zero_smul, zero_smul, dif_zero]
  | succ n ih => rw [succ_nsmul, succ_nsmul, dif_add, ih]

theorem differential_baseChange_one_tmul {R' : Type} [CommRing R'] [Algebra R R'] {X' : AbS R' g} {Y' : AbS R' g'} {a : X'.A ⟶ X.A}
    {b : Y'.A ⟶ Y.A} (HY : IsBC (algebraMap R R') Y Y' b)
    (d : X.Lie) (dY : Y.Lie) (d' : X'.Lie) (dY' : Y'.Lie) (eX : R' ⊗[R] d.V ≃ₗ[R'] d'.V) (eY : R' ⊗[R] dY.V ≃ₗ[R'] dY'.V)
    (hX : ∀ (T : Type) [CommRing T] [Algebra R T] [Algebra R' T] [IsScalarTower R R' T]
      (I : Ideal T) (h : I * I = ⊥) (c : I) (v : d.V), (d'.τ T I h (c ⊗ₜ eX (1 ⊗ₜ v))).1 ≫ a = (d.τ T I h (c ⊗ₜ v)).1)
    (hY : ∀ (T : Type) [CommRing T] [Algebra R T] [Algebra R' T] [IsScalarTower R R' T]
      (I : Ideal T) (h : I * I = ⊥) (c : I) (v : dY.V), (dY'.τ T I h (c ⊗ₜ eY (1 ⊗ₜ v))).1 ≫ b = (dY.τ T I h (c ⊗ₜ v)).1)
    (φ : Hom X Y) (φ' : Hom X' Y') (hφ : Hom.m φ' ≫ b = a ≫ Hom.m φ) (v : d.V) :
    UnitaryVanishing.dif d' dY' φ' (eX (1 ⊗ₜ v)) = eY (1 ⊗ₜ UnitaryVanishing.dif d dY φ v) := by
  have key : Hom.app φ' _ (d'.τ (Ex R' R') (Ex.J R' R') Ex.J_sq (Ex.jE R' R' 1 ⊗ₜ eX (1 ⊗ₜ v))) =
      dY'.τ (Ex R' R') (Ex.J R' R') Ex.J_sq (Ex.jE R' R' 1 ⊗ₜ eY (1 ⊗ₜ UnitaryVanishing.dif d dY φ v)) := by
    apply (baseChangePoint_bijective HY (Ex R' R')).1
    apply Subtype.ext
    rw [baseChangePoint_val₂, baseChangePoint_val₂, Hom.app_val, Category.assoc, hφ, ← Category.assoc, hX, hY, ← Hom.app_val,
      dif_spec d dY φ]
  rw [dif_spec d' dY' φ'] at key
  have h2 := dY'.inj _ _ _ key
  have h3 : tS dY' R' (1 ⊗ₜ UnitaryVanishing.dif d' dY' φ' (eX (1 ⊗ₜ v))) = tS dY' R' (1 ⊗ₜ eY (1 ⊗ₜ UnitaryVanishing.dif d dY φ v)) := by
    rw [tS_tmul_eq_tau_tmul, tS_tmul_eq_tau_tmul]; exact congrArg _ h2
  have h4 := congrArg (TensorProduct.lid R' dY'.V) (tangentPoint_injective dY' R' h3)
  simpa using h4

end UnitaryCusps.DifferentialBaseChangeFrame
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace UnitaryCusps.DifferentialBaseChangeFrame
open IwahoriModel (Rank)
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel UnitaryVanishing
variable [Rank] {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {L : SplitPlaceIdempotents O W} {T : Type} [CommRing T]
  {g : ℕ} {E : PlaceEmbeddings L T} {X Y Z : AbelianSchemeWithAction O T g}

theorem hom_comp_id {A B : AbS T g} (φ : Hom A B) : Hom.comp φ (Hom.id A) = φ := Hom.ext' (Category.id_comp _)
theorem hom_id_comp {A B : AbS T g} (φ : Hom A B) : Hom.comp (Hom.id B) φ = φ := Hom.ext' (Category.comp_id _)
theorem orderLinear_id₃ (X : AbelianSchemeWithAction O T g) : IsOrderLinearHom X.i X.i (Hom.id X.X) := fun b => by rw [hom_comp_id, hom_id_comp]

theorem eig' (F : Frm E X) (b : O) (p : W × Fin Rank.r) :
    dif F.d F.d (End.h (X.i b)) (F.β p) = E.χ p.1 b • F.β p := F.eig b p.1 p.2

theorem repr_diag (F : Frm E X) (b : O) (v : F.d.V) (q : W × Fin Rank.r) :
    F.β.repr (dif F.d F.d (End.h (X.i b)) v) q = E.χ q.1 b * F.β.repr v q := by
  conv_lhs => rw [← F.β.sum_repr v]
  rw [map_sum]
  simp_rw [map_smul, eig' F, smul_smul]
  rw [F.β.repr_sum_self]
  ring

theorem dif_eig (F : Frm E X) (F' : Frm E Y) (φ : Hom X.X Y.X) (hφ : IsOrderLinearHom X.i Y.i φ) (b : O) (p : W × Fin Rank.r) :
    dif F'.d F'.d (End.h (Y.i b)) (dif F.d F'.d φ (F.β p)) = E.χ p.1 b • dif F.d F'.d φ (F.β p) := by
  rw [← LinearMap.comp_apply, ← dif_comp, ← hφ b, dif_comp F.d F.d F'.d, LinearMap.comp_apply, eig', map_smul]

theorem repr_off (F : Frm E X) (F' : Frm E Y) (φ : Hom X.X Y.X) (hφ : IsOrderLinearHom X.i Y.i φ) (w u : W) (huw : u ≠ w)
    (i k : Fin Rank.r) : F'.β.repr (dif F.d F'.d φ (F.β (w, i))) (u, k) = 0 := by
  obtain ⟨b, hb⟩ := E.sep u w huw
  have e1 := congrArg (fun z => F'.β.repr z (u, k)) (dif_eig F F' φ hφ b (w, i))
  simp only [repr_diag, map_smul, Finsupp.smul_apply, smul_eq_mul] at e1
  have : (E.χ w b - E.χ u b) * F'.β.repr (dif F.d F'.d φ (F.β (w, i))) (u, k) = 0 := by
    rw [sub_mul]; exact sub_eq_zero.2 e1.symm
  exact (hb.mul_right_eq_zero).1 this

theorem dif_expand (F : Frm E X) (F' : Frm E Y) (φ : Hom X.X Y.X) (hφ : IsOrderLinearHom X.i Y.i φ) (w : W) (i : Fin Rank.r) :
    dif F.d F'.d φ (F.β (w, i)) = ∑ k, F.mat F' w φ k i • F'.β (w, k) := by
  conv_lhs => rw [← F'.β.sum_repr (dif F.d F'.d φ (F.β (w, i)))]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single w]
  · rfl
  · intro u _ hu
    simp [repr_off F F' φ hφ w u hu]
  · simp

theorem mat_comp (F : Frm E X) (F' : Frm E Y) (F'' : Frm E Z) (w : W) (ψ : Hom Y.X Z.X) (φ : Hom X.X Y.X)
    (hφ : IsOrderLinearHom X.i Y.i φ) : F.mat F'' w (Hom.comp ψ φ) = F'.mat F'' w ψ * F.mat F' w φ := by
  ext k i
  rw [Matrix.mul_apply]
  show F''.β.repr (dif F.d F''.d (Hom.comp ψ φ) (F.β (w, i))) (w, k) = _
  rw [dif_comp F.d F'.d F''.d, LinearMap.comp_apply, dif_expand F F' φ hφ w i, map_sum, map_sum,
    Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  rfl

theorem mat_id (F : Frm E X) (w : W) : F.mat F w (Hom.id X.X) = 1 := by
  ext k i
  simp only [Frm.mat, Matrix.of_apply, dif_id, LinearMap.id_apply, Module.Basis.repr_self, Matrix.one_apply]
  by_cases h : i = k
  · subst h; simp
  · simp [Ne.symm h]

theorem mat_h (F : Frm E X) (w : W) (b : O) : F.mat F w (End.h (X.i b)) = E.χ w b • (1 : Matrix _ _ T) := by
  ext k i
  simp only [Frm.mat, Matrix.of_apply, F.eig, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Matrix.smul_apply,
    Matrix.one_apply]
  by_cases h : i = k
  · subst h; simp
  · simp [Ne.symm h]

theorem mat_nsmul (F : Frm E X) (F' : Frm E Y) (w : W) (φ : Hom X.X Y.X) (n : ℕ) :
    F.mat F' w (n • φ) = n • F.mat F' w φ := by
  ext k i
  simp only [Frm.mat, Matrix.of_apply, dif_nsmul, LinearMap.smul_apply, map_nsmul, Matrix.smul_apply,
    Finsupp.smul_apply]

theorem isUnit_det_id (F₁ F₂ : Frm E X) (w : W) : IsUnit (F₁.mat F₂ w (Hom.id X.X)).det := by
  have h : F₁.mat F₂ w (Hom.id X.X) * F₂.mat F₁ w (Hom.id X.X) = 1 := by
    rw [← mat_comp F₂ F₁ F₂ w _ _ (orderLinear_id₃ X), hom_id_comp, mat_id]
  exact isUnit_iff_exists_inv.2 ⟨(F₂.mat F₁ w (Hom.id X.X)).det, by rw [← Matrix.det_mul, h, Matrix.det_one]⟩

theorem isDifferentialDetAt_assoc (w : W) (φ : Hom X.X Y.X) (hφ : IsOrderLinearHom X.i Y.i φ) (δ δ' : T) (h : IsDifferentialDetAt E w φ δ)
    (h' : IsDifferentialDetAt E w φ δ') : Associated δ δ' := by
  obtain ⟨F₁, F₁', rfl⟩ := h
  obtain ⟨F₂, F₂', rfl⟩ := h'
  have e : F₂.mat F₂' w φ = F₁'.mat F₂' w (Hom.id Y.X) * (F₁.mat F₁' w φ * F₂.mat F₁ w (Hom.id X.X)) := by
    calc F₂.mat F₂' w φ = F₂.mat F₂' w (Hom.comp (Hom.id Y.X) (Hom.comp φ (Hom.id X.X))) := by
          rw [hom_comp_id, hom_id_comp]
      _ = _ := by
          rw [mat_comp F₂ F₁' F₂' w _ _ (by rw [hom_comp_id]; exact hφ), mat_comp F₂ F₁ F₁' w _ _ (orderLinear_id₃ X)]
  have u₁ := isUnit_det_id F₁' F₂' w
  have u₂ := isUnit_det_id F₂ F₁ w
  refine ⟨u₁.unit * u₂.unit, ?_⟩
  rw [e, Matrix.det_mul, Matrix.det_mul, Units.val_mul, IsUnit.unit_spec, IsUnit.unit_spec]
  ring

end UnitaryCusps.DifferentialBaseChangeFrame
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace UnitaryCusps.DifferentialBaseChangeFrame
open IwahoriModel (Rank)
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel UnitaryVanishing
variable [Rank] {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {L : SplitPlaceIdempotents O W} {T : Type} [CommRing T]
  {g : ℕ} {E : PlaceEmbeddings L T}

theorem exists_frame_baseChange_mat_eq_map {T' : Type} [CommRing T'] (σ : T →+* T') (X Y : AbelianSchemeWithAction O T g) (X' Y' : AbelianSchemeWithAction O T' g)
    (a : X'.X.A ⟶ X.X.A) (b : Y'.X.A ⟶ Y.X.A) (HX : IsActionBaseChange σ X X' a) (HY : IsActionBaseChange σ Y Y' b) (F : Frm E X) (G : Frm E Y) :
    ∃ (F' : Frm (E.map σ) X') (G' : Frm (E.map σ) Y'), ∀ (φ : Hom X.X Y.X) (φ' : Hom X'.X Y'.X),
      Hom.m φ' ≫ b = a ≫ Hom.m φ → ∀ u, F'.mat G' u φ' = (F.mat G u φ).map σ := by
  letI : Algebra T T' := σ.toAlgebra
  obtain ⟨dX'⟩ := (UnitaryShimuraModels.lieEx_holds T' g X'.X).1
  obtain ⟨dY'⟩ := (UnitaryShimuraModels.lieEx_holds T' g Y'.X).1
  obtain ⟨eX, hX⟩ := UnitaryShimuraModels.lieBC_holds T T' g X.X X'.X a HX.bc F.d dX'
  obtain ⟨eY, hY⟩ := UnitaryShimuraModels.lieBC_holds T T' g Y.X Y'.X b HY.bc G.d dY'
  have eigX : ∀ (c : O) u i, dif dX' dX' (End.h (X'.i c)) (((F.β.baseChange T').map eX) (u, i)) =
      (E.map σ).χ u c • ((F.β.baseChange T').map eX) (u, i) := fun c u i => by
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply,
      differential_baseChange_one_tmul HX.bc F.d F.d dX' dX' eX eX hX hX _ _ (HX.lin c), F.eig, TensorProduct.tmul_smul,
      ← algebraMap_smul T', LinearEquiv.map_smul]
    rfl
  have eigY : ∀ (c : O) u i, dif dY' dY' (End.h (Y'.i c)) (((G.β.baseChange T').map eY) (u, i)) =
      (E.map σ).χ u c • ((G.β.baseChange T').map eY) (u, i) := fun c u i => by
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply,
      differential_baseChange_one_tmul HY.bc G.d G.d dY' dY' eY eY hY hY _ _ (HY.lin c), G.eig, TensorProduct.tmul_smul,
      ← algebraMap_smul T', LinearEquiv.map_smul]
    rfl
  refine ⟨⟨dX', (F.β.baseChange T').map eX, eigX⟩, ⟨dY', (G.β.baseChange T').map eY, eigY⟩,
    fun φ φ' hφ u => ?_⟩
  ext k i
  simp only [Frm.mat, Matrix.of_apply, Matrix.map_apply]
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, differential_baseChange_one_tmul HY.bc F.d G.d dX' dY' eX eY hX hY φ φ' hφ,
    Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, Module.Basis.baseChange_repr_tmul,
    Algebra.smul_def, mul_one]
  rfl

theorem frCalc : UnitaryVanishing.FrCalc := by
  intro O _ _ _ _ _ W _ L g T _ E w
  refine ⟨fun X Y F F' φ => ⟨dif_spec _ _ _, fun n => mat_nsmul F F' w φ n, fun hφ =>
    ⟨dif_expand F F' φ hφ w, fun Z F'' ψ => mat_comp F F' F'' w ψ φ hφ, isDifferentialDetAt_assoc w φ hφ⟩⟩,
    fun X F => ⟨mat_id F w, mat_h F w⟩, ?_⟩
  intro T' _ σ X Y X' Y' a b HX HY F G
  exact exists_frame_baseChange_mat_eq_map σ X Y X' Y' a b HX HY F G

end UnitaryCusps.DifferentialBaseChangeFrame
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField
open scoped TensorProduct
noncomputable section
namespace UnitaryCusps.DifferentialBaseChangeFrame
open IwahoriModel (Rank)
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel UnitaryVanishing
variable [Rank] {k : Type} [Field k] [NumberField k] {D : IwahoriModel.SG.Dat k} {L : SplitPlaceIdempotents D.O D.I} {R : Type} [CommRing R]
  [IsLocalRing R] {s₀ : 𝓞 k →+* R}

theorem isUnit_embedding_of_Un (hL : IwahoriModel.SG.OvL L s₀) (w : D.I) (b : D.O) (hb : L.IsUnitAtPlace w b) : IsUnit (s₀ (D.τ w b)) := by
  by_contra hu
  have hu' : s₀ (D.τ w b) ∈ maximalIdeal R := (mem_maximalIdeal _).2 hu
  obtain ⟨n, b', h⟩ := L.split w b
  have he : s₀ (D.τ w (L.e w)) - 1 ∈ maximalIdeal R := by simpa using hL.2.2 w w
  have heu : IsUnit (s₀ (D.τ w (L.e w))) := by
    by_contra h'
    have := sub_mem ((mem_maximalIdeal _).2 h') he
    simp at this
  have h1 := congrArg (fun z => s₀ (D.τ w z)) h
  simp only [map_mul, map_add, map_intCast, map_natCast] at h1
  have hn : (n : R) * s₀ (D.τ w (L.e w)) ∈ maximalIdeal R := by
    have : (n : R) * s₀ (D.τ w (L.e w)) = s₀ (D.τ w b) * s₀ (D.τ w (L.e w)) - L.l * s₀ (D.τ w b') := by
      rw [h1]; ring
    rw [this]
    exact sub_mem (Ideal.mul_mem_right _ _ hu') (Ideal.mul_mem_right _ _ hL.1)
  have hn' : (n : R) ∈ maximalIdeal R := by
    have := Ideal.mul_mem_right (↑heu.unit⁻¹ : R) _ hn
    rwa [mul_assoc, IsUnit.mul_val_inv, mul_one] at this
  have hp : Prime (L.l : ℤ) := Nat.prime_iff_prime_int.1 L.prime
  by_cases hd : (L.l : ℤ) ∣ n
  · obtain ⟨n', rfl⟩ := hd
    apply hb (n' * L.e w + b')
    rw [h]; push_cast; ring
  · obtain ⟨x, y, hxy⟩ := (hp.irreducible.coprime_iff_not_dvd).2 hd
    have h2 := congrArg (Int.cast : ℤ → R) hxy
    push_cast at h2
    have : (1 : R) ∈ maximalIdeal R := by
      rw [← h2]; exact add_mem (Ideal.mul_mem_left _ _ hL.1) (Ideal.mul_mem_left _ _ hn')
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 this)

theorem isUnit_embedding_sub_of_ne (hd : IsUnit (s₀ D.dis)) (u w : D.I) (huw : u ≠ w) :
    IsUnit (s₀ (D.τ w D.α) - s₀ (D.τ u D.α)) := by
  rw [← map_sub]
  refine isUnit_of_dvd_unit (map_dvd s₀ ?_) hd
  unfold IwahoriModel.SG.Dat.dis
  exact Dvd.dvd.mul_left ((Finset.dvd_prod_of_mem (fun j' => D.τ w D.α - D.τ j' D.α)
    (Finset.mem_erase.2 ⟨huw, Finset.mem_univ _⟩)).trans
    (Finset.dvd_prod_of_mem (fun j => ∏ j' ∈ Finset.univ.erase j, (D.τ j D.α - D.τ j' D.α)) (Finset.mem_univ w))) _

def compEmbeddings (hL : IwahoriModel.SG.OvL L s₀) (hd : IsUnit (s₀ D.dis)) : PlaceEmbeddings L R where
  χ j := s₀.comp (D.τ j)
  un w b h := isUnit_embedding_of_Un hL w b h
  sep u w h := ⟨D.α, isUnit_embedding_sub_of_ne hd u w h⟩

end UnitaryCusps.DifferentialBaseChangeFrame
end
end
section
set_option linter.unusedSectionVars false
open NumberField Polynomial
noncomputable section
namespace UnitaryCusps.DifferentialBaseChangeFrame
open IwahoriModel (Rank)

theorem pow_eig {T V : Type} [CommRing T] [AddCommGroup V] [Module T V] (A : Module.End T V) (t : T) (v : V)
    (hv : A v = t • v) (n : ℕ) : (A ^ n) v = t ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Module.End.mul_apply, hv, map_smul, ih, smul_smul, pow_succ, mul_comm]

theorem aeval_eig {T V : Type} [CommRing T] [AddCommGroup V] [Module T V] (A : Module.End T V) (t : T) (v : V)
    (hv : A v = t • v) (P : ℤ[X]) : (aeval A P) v = aeval t P • v := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, pow_eig A t v hv, smul_assoc]

theorem cop_X {T : Type} [CommRing T] (a b : T) (h : IsUnit (a - b)) : IsCoprime (X - C a) (X - C b) := by
  have e : C (↑h.unit⁻¹ : T) * C (a - b) = 1 := by rw [← C_mul, IsUnit.val_inv_mul, C_1]
  rw [C_sub] at e
  exact ⟨-C ↑h.unit⁻¹, C ↑h.unit⁻¹, by linear_combination e⟩

theorem iSup_ker {T V ι : Type} [CommRing T] [AddCommGroup V] [Module T V] [DecidableEq ι] (A : Module.End T V)
    (t : ι → T) (hu : ∀ i j, i ≠ j → IsUnit (t i - t j)) (s : Finset ι) :
    ⨆ i ∈ s, LinearMap.ker (aeval A (X - C (t i))) = LinearMap.ker (aeval A (∏ i ∈ s, (X - C (t i)))) := by
  induction s using Finset.induction_on with
  | empty => simp [Module.End.one_eq_id]
  | insert i s hi ih =>
    rw [Finset.iSup_insert, ih, Finset.prod_insert hi, sup_ker_aeval_eq_ker_aeval_mul_of_coprime]
    exact IsCoprime.prod_right fun j hj => cop_X _ _ (hu i j fun h => hi (h ▸ hj))

theorem isInternal_ker_aeval_X_sub_C {T V ι : Type} [CommRing T] [AddCommGroup V] [Module T V] [Fintype ι] [DecidableEq ι]
    (A : Module.End T V) (t : ι → T) (hu : ∀ i j, i ≠ j → IsUnit (t i - t j))
    (h0 : aeval A (∏ i, (X - C (t i))) = 0) :
    DirectSum.IsInternal fun i => LinearMap.ker (aeval A (X - C (t i))) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_def]
    intro i
    have e : (⨆ j, ⨆ (_ : j ≠ i), LinearMap.ker (aeval A (X - C (t j)))) =
        ⨆ j ∈ Finset.univ.erase i, LinearMap.ker (aeval A (X - C (t j))) := by
      simp [Finset.mem_erase]
    rw [e, iSup_ker A t hu]
    exact disjoint_ker_aeval_of_isCoprime A
      (IsCoprime.prod_right fun j hj => cop_X _ _ (hu i j (Finset.ne_of_mem_erase hj).symm))
  · have e : (⨆ i, LinearMap.ker (aeval A (X - C (t i)))) = ⨆ i ∈ Finset.univ, LinearMap.ker (aeval A (X - C (t i))) := by
      simp
    rw [e, iSup_ker A t hu, h0, LinearMap.ker_zero]

theorem ker_X_sub {T V : Type} [CommRing T] [AddCommGroup V] [Module T V] (A : Module.End T V) (t : T) :
    LinearMap.ker (aeval A (X - C t)) = LinearMap.ker (A - t • (1 : Module.End T V)) := by
  rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]

variable [Rank] {k : Type} [Field k] [NumberField k] {D : IwahoriModel.SG.Dat k} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R}

theorem isUnit_dZ (hd : IsUnit (s₀ D.dis)) {T : Type} [CommRing T] (s : R →+* T) : IsUnit (D.dZ : T) := by
  have h : IsUnit (s (s₀ D.dis)) := hd.map s
  unfold IwahoriModel.SG.Dat.dis at h
  rw [map_mul, map_mul] at h
  simpa using isUnit_of_mul_isUnit_left h

theorem act_eig (hd : IsUnit (s₀ D.dis)) {T V : Type} [CommRing T] [AddCommGroup V] [Module T V] (s : R →+* T)
    (Dv : D.O →+* Module.End T V) (j : D.I) (v : V) (hv : Dv D.α v = s (s₀ (D.τ j D.α)) • v) (b : D.O) :
    Dv b v = s (s₀ (D.τ j b)) • v := by
  obtain ⟨Q, hQ⟩ := D.gen b
  have h1 : Dv (aeval D.α Q) v = aeval (s (s₀ (D.τ j D.α))) Q • v := by
    have e : Dv (aeval D.α Q) = aeval (Dv D.α) Q := (Polynomial.aeval_algHom_apply Dv.toIntAlgHom D.α Q).symm
    rw [e]
    exact aeval_eig _ _ v hv Q
  have h2 : aeval (s (s₀ (D.τ j D.α))) Q = s (s₀ (D.τ j (aeval D.α Q))) := by
    exact Polynomial.aeval_algHom_apply ((s.comp s₀).comp (D.τ j)).toIntAlgHom D.α Q
  rw [h2, ← hQ] at h1
  simp only [map_zsmul, LinearMap.smul_apply] at h1
  have hu := isUnit_dZ hd s
  rw [← Int.cast_smul_eq_zsmul T, ← Int.cast_smul_eq_zsmul T, smul_assoc] at h1
  exact hu.smul_left_cancel.1 h1

end UnitaryCusps.DifferentialBaseChangeFrame
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField Polynomial
open scoped TensorProduct
noncomputable section
namespace UnitaryCusps.DifferentialBaseChangeFrame
open IwahoriModel (Rank)
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel UnitaryVanishing

theorem free_spread {T M : Type} [CommRing T] [AddCommGroup M] [Module T M] [Module.Finite T M]
    [Module.Projective T M] (𝔭 : PrimeSpectrum T) (n : ℕ) (h : Module.rankAtStalk M 𝔭 = n) :
    ∃ f ∉ 𝔭.asIdeal, ∀ (T' : Type) [CommRing T'] [Algebra T T'], IsUnit (algebraMap T T' f) →
      Nonempty (Module.Basis (Fin n) T' (T' ⊗[T] M)) := by
  have := Module.finitePresentation_of_projective T M
  have : Module.Free (Localization.AtPrime 𝔭.asIdeal) (LocalizedModule 𝔭.asIdeal.primeCompl M) :=
    Module.free_of_flat_of_isLocalRing
  obtain ⟨r, hr, hfree, hrank⟩ := Module.FinitePresentation.exists_free_localizedModule_powers 𝔭.asIdeal.primeCompl
    (LocalizedModule.mkLinearMap 𝔭.asIdeal.primeCompl M) (Localization.AtPrime 𝔭.asIdeal)
  refine ⟨r, hr, fun T' _ _ hu => ?_⟩
  have hu' : IsUnit (algebraMap T (Localization.AtPrime 𝔭.asIdeal) r) :=
    IsLocalization.map_units (Localization.AtPrime 𝔭.asIdeal) (⟨r, hr⟩ : 𝔭.asIdeal.primeCompl)
  have : Nontrivial (Localization.Away r) := (IsLocalization.Away.lift r hu').domain_nontrivial
  let b0 := Module.finBasisOfFinrankEq (Localization.Away r) (LocalizedModule.Away r M) (hrank.trans h)
  let _ : Algebra (Localization.Away r) T' := (IsLocalization.Away.lift r hu).toAlgebra
  have : IsScalarTower T (Localization.Away r) T' :=
    IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.Away.lift_eq r hu x).symm
  let e1 := (TensorProduct.AlgebraTensorModule.cancelBaseChange T (Localization.Away r) T' T' M).symm
  let e2 := (LocalizedModule.isBaseChange (Submonoid.powers r) M).equiv
  exact ⟨(b0.baseChange T').map (e1 ≪≫ₗ LinearEquiv.baseChange (Localization.Away r) T' _ _ e2).symm⟩

theorem ker_proj {T V ι : Type} [CommRing T] [AddCommGroup V] [Module T V] [Module.Finite T V] [Module.Projective T V]
    [Fintype ι] [DecidableEq ι] (A : Module.End T V) (t : ι → T) (hu : ∀ i j, i ≠ j → IsUnit (t i - t j))
    (h0 : aeval A (∏ i, (Polynomial.X - C (t i))) = 0) (j : ι) :
    Module.Finite T (LinearMap.ker (aeval A (Polynomial.X - C (t j)))) ∧
      Module.Projective T (LinearMap.ker (aeval A (Polynomial.X - C (t j)))) := by
  have hI := isInternal_ker_aeval_X_sub_C A t hu h0
  have hc : IsCompl (LinearMap.ker (aeval A (Polynomial.X - C (t j))))
      (⨆ i, ⨆ (_ : i ≠ j), LinearMap.ker (aeval A (Polynomial.X - C (t i)))) :=
    ⟨hI.submodule_iSupIndep j, codisjoint_iff.2
      ((iSup_split_single (fun i => LinearMap.ker (aeval A (Polynomial.X - C (t i)))) j).symm.trans
        hI.submodule_iSup_eq_top)⟩
  have hp := Submodule.projectionOnto_apply_left hc
  exact ⟨Module.Finite.of_surjective (Submodule.projectionOnto _ _ hc) fun x => ⟨x, hp x⟩,
    Module.Projective.of_split (Submodule.subtype _) (Submodule.projectionOnto _ _ hc) (LinearMap.ext hp)⟩

theorem ker_base_change {T T' V V' ι : Type} [CommRing T] [CommRing T'] [Algebra T T'] [AddCommGroup V] [Module T V]
    [AddCommGroup V'] [Module T' V'] [Fintype ι] [DecidableEq ι] (A : Module.End T V) (A' : Module.End T' V')
    (t : ι → T) (hu : ∀ i j, i ≠ j → IsUnit (t i - t j)) (h0 : aeval A (∏ i, (Polynomial.X - C (t i))) = 0)
    (e : T' ⊗[T] V ≃ₗ[T'] V') (he : ∀ z, A' (e z) = e (A.baseChange T' z)) (j : ι) :
    Nonempty (LinearMap.ker (aeval A' (Polynomial.X - C (algebraMap T T' (t j)))) ≃ₗ[T']
      T' ⊗[T] LinearMap.ker (aeval A (Polynomial.X - C (t j)))) := by
  have hX : ∀ a : T, (aeval A (Polynomial.X - C a)).baseChange T' = A.baseChange T' - (algebraMap T T' a) • 1 := by
    intro a
    rw [map_sub, aeval_X, aeval_C, LinearMap.baseChange_sub, Algebra.algebraMap_eq_smul_one, LinearMap.baseChange_smul,
      LinearMap.baseChange_one, algebraMap_smul]
  have heig : ∀ (s : Finset ι) (z : T' ⊗[T] V) (c : T'), A.baseChange T' z = c • z →
      (aeval A (∏ i ∈ s, (Polynomial.X - C (t i)))).baseChange T' z = (∏ i ∈ s, (c - algebraMap T T' (t i))) • z := by
    intro s z c hz
    induction s using Finset.induction_on with
    | empty => simp [LinearMap.baseChange_one]
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, map_mul, LinearMap.baseChange_mul, Module.End.mul_apply, ih, map_smul, hX,
        LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, hz, Finset.prod_insert hi]
      module
  have hm : ∀ (a : T) (x : V), x ∈ LinearMap.ker (aeval A (Polynomial.X - C a)) ↔ A x = a • x := fun a x => by
    rw [LinearMap.mem_ker, map_sub, aeval_X, aeval_C, LinearMap.sub_apply, sub_eq_zero,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply]
  have hm' : ∀ (a : T') (x : V'), x ∈ LinearMap.ker (aeval A' (Polynomial.X - C a)) ↔ A' x = a • x := fun a x => by
    rw [LinearMap.mem_ker, map_sub, aeval_X, aeval_C, LinearMap.sub_apply, sub_eq_zero,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply]
  set M := LinearMap.ker (aeval A (Polynomial.X - C (t j)))
  have hI := isInternal_ker_aeval_X_sub_C A t hu h0
  have hc : IsCompl M (⨆ i, ⨆ (_ : i ≠ j), LinearMap.ker (aeval A (Polynomial.X - C (t i)))) :=
    ⟨hI.submodule_iSupIndep j, codisjoint_iff.2
      ((iSup_split_single (fun i => LinearMap.ker (aeval A (Polynomial.X - C (t i)))) j).symm.trans
        hI.submodule_iSup_eq_top)⟩
  have hPι : (Submodule.projectionOnto _ _ hc).comp M.subtype = LinearMap.id :=
    LinearMap.ext (Submodule.projectionOnto_apply_left hc)
  have hιinj : Function.Injective (M.subtype.baseChange T') :=
    Function.LeftInverse.injective (g := (Submodule.projectionOnto _ _ hc).baseChange T') fun y => by
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hPι, LinearMap.baseChange_id, LinearMap.id_apply]
  have hQ : ∀ v, aeval A (∏ i ∈ Finset.univ.erase j, (Polynomial.X - C (t i))) v ∈ M := fun v => by
    rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← map_mul, Finset.mul_prod_erase Finset.univ (fun i => Polynomial.X - C (t i)) (Finset.mem_univ j), h0,
      LinearMap.zero_apply]
  let Rq := (aeval A (∏ i ∈ Finset.univ.erase j, (Polynomial.X - C (t i)))).codRestrict M hQ
  have hιR : M.subtype.comp Rq = aeval A (∏ i ∈ Finset.univ.erase j, (Polynomial.X - C (t i))) :=
    LinearMap.subtype_comp_codRestrict _ _ _
  have hAι : A.comp M.subtype = t j • M.subtype := LinearMap.ext fun m => (hm _ _).1 m.2
  let Ψ := e.toLinearMap.comp (M.subtype.baseChange T')
  have hinj : Function.Injective Ψ := e.injective.comp hιinj
  have hrange : LinearMap.range Ψ = LinearMap.ker (aeval A' (Polynomial.X - C (algebraMap T T' (t j)))) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      rw [hm']
      show A' (e _) = _ • e _
      rw [he, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hAι, LinearMap.baseChange_smul,
        LinearMap.smul_apply, ← algebraMap_smul T', map_smul]
    · intro hx
      rw [hm'] at hx
      have hz : A.baseChange T' (e.symm x) = algebraMap T T' (t j) • e.symm x :=
        e.injective (by rw [← he, e.apply_symm_apply, hx, map_smul, e.apply_symm_apply])
      have hu' : IsUnit (∏ i ∈ Finset.univ.erase j, (algebraMap T T' (t j) - algebraMap T T' (t i))) :=
        Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one fun i hi => by
          rw [← map_sub]; exact (hu j i (Finset.ne_of_mem_erase hi).symm).map _
      refine ⟨(↑hu'.unit⁻¹ : T') • Rq.baseChange T' (e.symm x), ?_⟩
      show e (M.subtype.baseChange T' _) = x
      rw [map_smul, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hιR, heig _ _ _ hz, smul_smul,
        IsUnit.val_inv_mul, one_smul, e.apply_symm_apply]
  exact ⟨((LinearEquiv.ofInjective Ψ hinj).trans (LinearEquiv.ofEq _ _ hrange)).symm⟩

variable [Rank] {k : Type} [Field k] [NumberField k] {D : IwahoriModel.SG.Dat k} {R : Type} [CommRing R] [IsLocalRing R] {s₀ : 𝓞 k →+* R}

theorem loc_free (hd : IsUnit (s₀ D.dis)) {T : Type} [CommRing T] (s : R →+* T) (X : AbelianSchemeWithAction D.O T D.g)
    (𝔭 : PrimeSpectrum T) (hK : IwahoriModel.SG.KottwitzCondition D (s.comp s₀) X.X X.i) :
    ∃ f ∉ 𝔭.asIdeal, ∀ (T' : Type) [CommRing T'] (σ : T →+* T') (X' : AbelianSchemeWithAction D.O T' D.g) (a : X'.X.A ⟶ X.X.A),
      IsUnit (σ f) → IsActionBaseChange σ X X' a → ∀ (d' : X'.X.Lie) (j : D.I), Nonempty (Module.Basis (Fin Rank.r) T'
        (LinearMap.ker (aeval (dif d' d' (End.h (X'.i D.α))) (Polynomial.X - C (σ (s (s₀ (D.τ j D.α)))))))) := by
  obtain ⟨d, Dv, hIsD, hrk⟩ := hK
  let t : D.I → T := fun j => s (s₀ (D.τ j D.α))
  have hu : ∀ i j, i ≠ j → IsUnit (t i - t j) := fun i j h => by
    have := (isUnit_embedding_sub_of_ne hd j i (Ne.symm h)).map s
    simpa [t, map_sub] using this
  have h0 : aeval (Dv D.α) (∏ j, (Polynomial.X - C (t j))) = 0 := by
    have e1 : (∏ j, (Polynomial.X - C (t j))) = D.pol.map (algebraMap ℤ T) := by
      have e2 := congrArg (Polynomial.map (s.comp s₀)) D.pol_map
      rw [Polynomial.map_map, Polynomial.map_prod] at e2
      have e3 : (s.comp s₀).comp (Int.castRingHom (𝓞 k)) = algebraMap ℤ T := RingHom.ext_int _ _
      rw [e3] at e2
      rw [e2]
      simp [t, Polynomial.map_sub]
    rw [e1, Polynomial.aeval_map_algebraMap]
    have e4 := Polynomial.aeval_algHom_apply Dv.toIntAlgHom D.α D.pol
    rw [D.pol_α, map_zero] at e4
    exact e4
  have hr : ∀ j, Module.rankAtStalk (LinearMap.ker (aeval (Dv D.α) (Polynomial.X - C (t j)))) 𝔭 = Rank.r :=
    fun j => by rw [ker_X_sub]; exact hrk j 𝔭
  have hF : ∀ j, ∃ f ∉ 𝔭.asIdeal, ∀ (T' : Type) [CommRing T'] [Algebra T T'], IsUnit (algebraMap T T' f) →
      Nonempty (Module.Basis (Fin Rank.r) T' (T' ⊗[T] LinearMap.ker (aeval (Dv D.α) (Polynomial.X - C (t j))))) :=
    fun j => by
      have := (ker_proj (Dv D.α) t hu h0 j).1
      have := (ker_proj (Dv D.α) t hu h0 j).2
      exact free_spread 𝔭 Rank.r (hr j)
  choose f hf H using hF
  refine ⟨∏ j, f j, fun hmem => ?_, fun T' _ σ X' a hσ hbc d' j => ?_⟩
  · obtain ⟨j, _, hj⟩ := Ideal.IsPrime.prod_mem_iff.1 hmem
    exact hf j hj
  let _ : Algebra T T' := σ.toAlgebra
  obtain ⟨e, he⟩ := UnitaryShimuraModels.lieBC_holds T T' D.g X.X X'.X a hbc.bc d d'
  have hj : IsUnit (algebraMap T T' (f j)) :=
    isUnit_of_dvd_unit (map_dvd σ (Finset.dvd_prod_of_mem f (Finset.mem_univ j))) hσ
  obtain ⟨B⟩ := H j T' hj
  have hA : ∀ z, dif d' d' (End.h (X'.i D.α)) (e z) = e ((Dv D.α).baseChange T' z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r v =>
      have : r ⊗ₜ[T] v = r • ((1 : T') ⊗ₜ[T] v) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this]
      simp only [map_smul]
      congr 1
      rw [LinearMap.baseChange_tmul, differential_baseChange_one_tmul hbc.bc d d d' d' e e he he _ _ (hbc.lin D.α) v,
        dif_eq d d _ (Dv D.α) (hIsD D.α)]
  obtain ⟨φ⟩ := ker_base_change (Dv D.α) (dif d' d' (End.h (X'.i D.α))) t hu h0 e hA j
  exact ⟨B.map φ.symm⟩

end UnitaryCusps.DifferentialBaseChangeFrame
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField Polynomial
open scoped TensorProduct
noncomputable section
namespace UnitaryCusps.DifferentialBaseChangeFrame
open IwahoriModel (Rank)
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel UnitaryVanishing

theorem frm_of_dec [Rank] {I O T' : Type} [CommRing O] [Fintype I] [DecidableEq I] [CommRing T'] {g : ℕ} {X' : AbS T' g}
    (i' : O →+* End X') (d' : X'.Lie) (χ : I → O → T') (N : I → Submodule T' d'.V) (hN : DirectSum.IsInternal N)
    (hb : ∀ j, Nonempty (Module.Basis (Fin Rank.r) T' (N j)))
    (hv : ∀ b j, ∀ v ∈ N j, dif d' d' (End.h (i' b)) v = χ j b • v) :
    ∃ β : Module.Basis (I × Fin Rank.r) T' d'.V, ∀ b j k, dif d' d' (End.h (i' b)) (β (j, k)) = χ j b • β (j, k) := by
  refine ⟨(hN.collectedBasis fun j => (hb j).some).reindex (Equiv.sigmaEquivProd I (Fin Rank.r)), fun b j k => ?_⟩
  rw [Module.Basis.reindex_apply]
  exact hv b j _ (hN.collectedBasis_mem (fun j => (hb j).some) ⟨j, k⟩)

def differentialRingHom {O T' : Type} [Ring O] [CommRing T'] {g : ℕ} {X' : AbS T' g} (i' : O →+* End X') (d' : X'.Lie) :
    O →+* Module.End T' d'.V where
  toFun b := dif d' d' (End.h (i' b))
  map_one' := by rw [map_one]; exact dif_id d'
  map_mul' a b := by rw [map_mul]; exact dif_comp d' d' d' _ _
  map_zero' := by rw [map_zero]; exact dif_zero d' d'
  map_add' a b := by rw [map_add]; exact dif_add d' d' _ _

variable [Rank] {k : Type} [Field k] [NumberField k] {D : IwahoriModel.SG.Dat k} {L : SplitPlaceIdempotents D.O D.I} {R : Type} [CommRing R]
  [IsLocalRing R] {s₀ : 𝓞 k →+* R}

theorem loc_dec (hd : IsUnit (s₀ D.dis)) {T : Type} [CommRing T] (s : R →+* T) (X : AbelianSchemeWithAction D.O T D.g)
    (𝔭 : PrimeSpectrum T) (hK : IwahoriModel.SG.KottwitzCondition D (s.comp s₀) X.X X.i) :
    ∃ f ∉ 𝔭.asIdeal, ∀ (T' : Type) [CommRing T'] (σ : T →+* T') (X' : AbelianSchemeWithAction D.O T' D.g) (a : X'.X.A ⟶ X.X.A),
      IsUnit (σ f) → IsActionBaseChange σ X X' a → ∃ (d' : X'.X.Lie) (N : D.I → Submodule T' d'.V), DirectSum.IsInternal N ∧
        (∀ j, Nonempty (Module.Basis (Fin Rank.r) T' (N j))) ∧
        ∀ b j, ∀ v ∈ N j, dif d' d' (End.h (X'.i b)) v = σ (s (s₀ (D.τ j b))) • v := by
  obtain ⟨f, hf, H⟩ := loc_free hd s X 𝔭 hK
  refine ⟨f, hf, fun T' _ σ X' a hu hbc => ?_⟩
  obtain ⟨d'⟩ := (UnitaryShimuraModels.lieEx_holds T' D.g X'.X).1
  let t : D.I → T' := fun j => σ (s (s₀ (D.τ j D.α)))
  have hu' : ∀ i j, i ≠ j → IsUnit (t i - t j) := fun i j h => by
    have := (isUnit_embedding_sub_of_ne hd j i (Ne.symm h)).map (σ.comp s)
    simpa [t, map_sub] using this
  have h0 : aeval (differentialRingHom X'.i d' D.α) (∏ j, (Polynomial.X - C (t j))) = 0 := by
    have e1 : (∏ j, (Polynomial.X - C (t j))) = D.pol.map (algebraMap ℤ T') := by
      have e2 := congrArg (Polynomial.map ((σ.comp s).comp s₀)) D.pol_map
      rw [Polynomial.map_map, Polynomial.map_prod] at e2
      have e3 : ((σ.comp s).comp s₀).comp (Int.castRingHom (𝓞 k)) = algebraMap ℤ T' := RingHom.ext_int _ _
      rw [e3] at e2
      rw [e2]
      simp [t, Polynomial.map_sub]
    rw [e1, Polynomial.aeval_map_algebraMap]
    have e4 := Polynomial.aeval_algHom_apply (differentialRingHom X'.i d').toIntAlgHom D.α D.pol
    rw [D.pol_α, map_zero] at e4
    exact e4
  refine ⟨d', fun j => LinearMap.ker (aeval (differentialRingHom X'.i d' D.α) (Polynomial.X - C (t j))), isInternal_ker_aeval_X_sub_C _ t hu' h0,
    fun j => H T' σ X' a hu hbc d' j, fun b j v hv => ?_⟩
  have hv' : differentialRingHom X'.i d' D.α v = (σ.comp s) (s₀ (D.τ j D.α)) • v := by
    rw [LinearMap.mem_ker, map_sub, aeval_X, aeval_C, LinearMap.sub_apply, sub_eq_zero,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply] at hv
    exact hv
  exact act_eig hd (σ.comp s) (differentialRingHom X'.i d') j v hv' b

theorem frm_loc (hL : IwahoriModel.SG.OvL L s₀) (hd : IsUnit (s₀ D.dis)) {T : Type} [CommRing T] (s : R →+* T)
    (X : AbelianSchemeWithAction D.O T D.g) (𝔭 : PrimeSpectrum T) (hK : IwahoriModel.SG.KottwitzCondition D (s.comp s₀) X.X X.i) :
    ∃ f ∉ 𝔭.asIdeal, ∀ (T' : Type) [CommRing T'] (σ : T →+* T') (X' : AbelianSchemeWithAction D.O T' D.g) (a : X'.X.A ⟶ X.X.A),
      IsUnit (σ f) → IsActionBaseChange σ X X' a → Nonempty (Frm ((compEmbeddings hL hd).map (σ.comp s)) X') := by
  obtain ⟨f, hf, H⟩ := loc_dec hd s X 𝔭 hK
  refine ⟨f, hf, fun T' _ σ X' a hu hbc => ?_⟩
  obtain ⟨d', N, hN, hb, hv⟩ := H T' σ X' a hu hbc
  obtain ⟨β, hβ⟩ := frm_of_dec X'.i d' (fun j b => σ (s (s₀ (D.τ j b)))) N hN hb hv
  exact ⟨⟨d', β, fun b u i => hβ b u i⟩⟩

end UnitaryCusps.DifferentialBaseChangeFrame
end
end
section
set_option linter.unusedSectionVars false
open NumberField
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]

theorem frCalc_of : FrCalc := UnitaryCusps.DifferentialBaseChangeFrame.frCalc

theorem frEx_of : FrEx := by
  intro k _ _ D L R _ _ s₀ hL hd
  exact ⟨UnitaryCusps.DifferentialBaseChangeFrame.compEmbeddings hL hd, fun j => rfl, fun T _ s X 𝔭 hK => UnitaryCusps.DifferentialBaseChangeFrame.frm_loc hL hd s X 𝔭 hK⟩

end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace UnitaryCusps.AdjointBaseChange
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
section pts
variable {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {n : ℕ}
theorem exists_baseChange_points_equiv {X : AbS R n} {X' : AbS R' n} {gA : X'.A ⟶ X.A} (h : IsBC σ X X' gA) {S : SmallScheme₄} (t' : S ⟶ Sp R')
    (t₀ : S ⟶ Sp R) (ht : t' ≫ spm σ = t₀) : ∃ E : X'.Pt t' ≃+ X.Pt t₀, ∀ x, (E x).1 = x.1 ≫ gA := by
  subst ht; exact bcPt_holds R R' σ n X X' gA h S t'
theorem baseChange_hom_app {n' : ℕ} {X : AbS R n} {X' : AbS R' n} {Y : AbS R n'} {Y' : AbS R' n'} {gX : X'.A ⟶ X.A}
    {gY : Y'.A ⟶ Y.A} {S : SmallScheme₄} {t' : S ⟶ Sp R'} {t₀ : S ⟶ Sp R} (E : X'.Pt t' ≃+ X.Pt t₀)
    (hE : ∀ x, (E x).1 = x.1 ≫ gX) (F : Y'.Pt t' ≃+ Y.Pt t₀) (hF : ∀ y, (F y).1 = y.1 ≫ gY) (f : Hom X Y)
    (f' : Hom X' Y') (hf : Hom.m f' ≫ gY = gX ≫ Hom.m f) (x : X'.Pt t') :
    F (Hom.app f' t' x) = Hom.app f t₀ (E x) := by
  apply Subtype.ext
  rw [hF, Hom.app_val, Hom.app_val, hE, Category.assoc, hf, Category.assoc]
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents O W) {g : ℕ}
theorem baseChange_primary_iff {X : AbelianSchemeWithAction O R g} {X' : AbelianSchemeWithAction O R' g} {e : X'.X.A ⟶ X.X.A} (ho : IsActionBaseChange σ X X' e) {S : SmallScheme₄}
    {t' : S ⟶ Sp R'} {t₀ : S ⟶ Sp R} (E : X'.X.Pt t' ≃+ X.X.Pt t₀) (hE : ∀ x, (E x).1 = x.1 ≫ e) (u : W)
    (x : X'.X.Pt t') : L.IsPrimaryPoint X' u x ↔ L.IsPrimaryPoint X u (E x) := by
  have ha : ∀ b (z : X'.X.Pt t'), E (orderActionOnPoints X'.i b z) = orderActionOnPoints X.i b (E z) := fun b z =>
    baseChange_hom_app E hE E hE _ _ (ho.lin b) z
  refine exists_congr fun k => and_congr ?_ ?_
  · rw [← map_nsmul, AddEquiv.map_eq_zero_iff]
  · rw [← ha, AddEquiv.map_eq_zero_iff]
end pts
end UnitaryCusps.AdjointBaseChange
namespace UnitaryCusps.AdjointBaseChange
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel UnitaryVanishing
theorem type_baseChange_holds : StepTypeBaseChange := by
  intro O _ _ _ _ _ W _ L g T T' A _ _ _ _ _ σ w t J X c C X' c' C' e ea hA hBC
  have ht : spm (algebraMap T' A) ≫ spm σ = spm (algebraMap T A) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hA]
  obtain ⟨hX, -, hY⟩ := hBC
  obtain ⟨E, hE⟩ := exists_baseChange_points_equiv hX.bc _ _ ht
  have key : ∀ a ∈ J, ∀ x : X'.X.P A, Hom.app (C'.y a).f _ x = 0 ↔ Hom.app (C.y a).f _ (E x) = 0 := by
    intro a ha x
    obtain ⟨F, hF⟩ := exists_baseChange_points_equiv (hY a ha).1.bc _ _ ht
    rw [← baseChange_hom_app E hE F hF _ _ (hY a ha).2.2 x, AddEquiv.map_eq_zero_iff]
  have pr : ∀ u (x : X'.X.P A), L.IsPrimaryPoint X' u x ↔ L.IsPrimaryPoint X u (E x) := fun u x => baseChange_primary_iff L hX E hE u x
  have mulk : ∀ x : X'.X.P A, Hom.app (L.mul X' 1) _ x = 0 ↔ Hom.app (L.mul X 1) _ (E x) = 0 := by
    intro x; rw [Hom.app_nsmul_id, Hom.app_nsmul_id, ← map_nsmul, AddEquiv.map_eq_zero_iff]
  refine ⟨fun u => ?_, fun a ha b hb => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · unfold primaryTorsionPointCard
    exact (Nat.card_congr (E.toEquiv.subtypeEquiv fun x => and_congr (mulk x) (pr u x))).symm
  · rintro ⟨x, h1, h2, h3⟩
    obtain ⟨x', rfl⟩ := E.surjective x
    exact ⟨x', (pr w x').2 h1, (key b hb x').2 h2, fun h => h3 ((key a ha x').1 h)⟩
  · rintro ⟨x', h1, h2, h3⟩
    exact ⟨E x', (pr w x').1 h1, (key b hb x').1 h2, fun h => h3 ((key a ha x').2 h)⟩
  · rintro ⟨x, h1, h2, h3⟩
    obtain ⟨x', rfl⟩ := E.surjective x
    exact ⟨x', (pr (L.c w) x').2 h1, (key a ha x').2 h2, fun h => h3 ((key b hb x').1 h)⟩
  · rintro ⟨x', h1, h2, h3⟩
    exact ⟨E x', (pr (L.c w) x').1 h1, (key a ha x').1 h2, fun h => h3 ((key b hb x').2 h)⟩
end UnitaryCusps.AdjointBaseChange
end
end
section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
theorem conjugatePlaceDvdReversal_holds₂ (K : IwahoriModel.LocalIsogenyCalculus) : ConjugatePlaceDvdReversal := UnitaryCusps.AdjointBaseChange.conjugatePlaceDvdReversal_holds K
theorem stepTypeBaseChange_holds (_K : IwahoriModel.LocalIsogenyCalculus) : StepTypeBaseChange := UnitaryCusps.AdjointBaseChange.type_baseChange_holds
end UnitaryVanishing
end

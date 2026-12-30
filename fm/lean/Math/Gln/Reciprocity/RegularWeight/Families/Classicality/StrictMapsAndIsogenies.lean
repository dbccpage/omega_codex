import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
section tw
variable {R : ℕ → Type} [∀ n, CommRing (R n)] (U : Ultrafilter ℕ)
structure StrictTowerHom (T T' : ComplexTower₂ R) : Type where
  f : ∀ n i, NonnegCochainMap (T.X n i) (T'.X n i)
  comm : ∀ n {i i' : ℕ} (h : i ≤ i') j v, (f n i).f j ((T.tr n h).f j v) = (T'.tr n h).f j ((f n i').f j v)
def StrictTowerHom.hom {T T' : ComplexTower₂ R} (φ : StrictTowerHom T T') : T.Hom T' := ⟨id, monotone_id, φ.f, φ.comm⟩
def StrictShortExact {T₁ T₂ T₃ : ComplexTower₂ R} (f : StrictTowerHom T₁ T₂) (g : StrictTowerHom T₂ T₃) : Prop := ∀ i, ∀ᶠ n in (U : Filter ℕ), ∀ j,
  Function.Injective ((f.f n i).f j) ∧ Function.Surjective ((g.f n i).f j) ∧
    LinearMap.range ((f.f n i).f j) = LinearMap.ker ((g.f n i).f j)
def HasStrictShortExact (T₁ T₂ T₃ : ComplexTower₂ R) : Prop := ∃ (f : StrictTowerHom T₁ T₂) (g : StrictTowerHom T₂ T₃), StrictShortExact U f g
def Acyc (T : ComplexTower₂ R) : Prop := ∀ i j, ∀ᶠ n in (U : Filter ℕ), Subsingleton (ComplexCohomology (T.X n i) j)
def Isog {T : Type} [CommRing T] (b : T) (M M' : Type) [AddCommGroup M] [Module T M] [AddCommGroup M'] [Module T M'] : Prop :=
  ∃ (e : ℕ) (φ : M →ₗ[T] M') (ψ : M' →ₗ[T] M), (∀ x, ψ (φ x) = b ^ e • x) ∧ ∀ y, φ (ψ y) = b ^ e • y
def ConeCohomologyPowerTorsion (θ b : ∀ n, R n) (T : ComplexTower₂ R) : Prop := ∀ j, ∃ e : ℕ, ∀ x : (T.cone θ).L U j, b ^ e • x = 0
def ConeIsogenousShift (θ b : ∀ n, R n) (T T' : ComplexTower₂ R) (k : ℕ) : Prop :=
  (∀ q, Isog b ((T.cone θ).L U (q + k)) ((T'.cone θ).L U q)) ∧ ∀ q < k, ∃ e : ℕ, ∀ x : (T.cone θ).L U q, b ^ e • x = 0
end tw

section nrm
variable {R Γ Γ' : Type} [CommRing R] [Group Γ] [Group Γ'] (π : Γ →* Γ') (s : Γ' →* Γ) (N : Rep.{0} R Γ)
def uC : NonnegCochainComplex R where
  X j := IntegralDuality.coch (Γ := π.ker) (Y := π.ker) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (Rep.res π.ker.subtype N) j
  d j := IntegralDuality.dCo _ _ _ j
  dd j v := IntegralDuality.dCo_dCo _ _ _ j v
def cjK (g : Γ) : π.ker →* π.ker := (MulAut.conjNormal g⁻¹ : MulAut π.ker).toMonoidHom
variable {N} in
def uM {N' : Rep.{0} R Γ} (u : N ⟶ N') (g : Γ) : NonnegCochainMap (uC π N) (uC π N') :=
  let m : IntegralDuality.Mor (Γ := π.ker) (Γ' := π.ker) (Y := π.ker) (Y' := π.ker) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp :=
    ⟨cjK π g, cjK π g, fun γ y => map_mul _ γ y, fun _ _ => trivial, fun _ _ h => h⟩
  let w : Rep.res m.φ (Rep.res π.ker.subtype N) ⟶ Rep.res π.ker.subtype N' := Rep.ofHom
    ⟨N'.ρ g ∘ₗ u.hom.toLinearMap, fun γ => LinearMap.ext fun v => by
      show N'.ρ g (u.hom (N.ρ (cjK π g γ) v)) = N'.ρ γ (N'.ρ g (u.hom v))
      rw [Rep.hom_comm_apply, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
      congr 2
      simp [cjK, mul_assoc]⟩
  ⟨fun j => m.pull w j, fun j v => (m.pull_d w j v).symm⟩
theorem conjugationCochainMap_val {N N' : Rep.{0} R Γ} (u : N ⟶ N') (g : Γ) (j : ℕ) (v : (uC π N).X j) (y) :
    ((uM π u g).f j v).1 y = N'.ρ g (u.hom (v.1 fun i => cjK π g (y i))) := if_pos trivial
def uH (b : ℕ) : Rep.{0} R Γ' := Rep.of (X := ComplexCohomology (uC π N) b)
  { toFun := fun g => hm (uM π (𝟙 N) (s g)) b
    map_one' := LinearMap.ext fun x => by
      induction x using Submodule.Quotient.induction_on with
      | H v => exact congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext (funext fun y => by
          refine (conjugationCochainMap_val π (𝟙 N) (s 1) b v.1 y).trans ?_
          simp [cjK])))
    map_mul' := fun g h => LinearMap.ext fun x => by
      refine Eq.trans ?_ (cohomologyMap_comp₅ _ _ b x).symm
      refine cohomologyMap_congr₃ _ _ b (fun v => Subtype.ext (funext fun y => ?_)) x
      refine (conjugationCochainMap_val π (𝟙 N) _ b v y).trans (Eq.trans ?_ (conjugationCochainMap_val π (𝟙 N) (s g) b _ y).symm)
      show _ = N.ρ (s g) (((uM π (𝟙 N) (s h)).f b v).1 _)
      rw [conjugationCochainMap_val]
      simp [cjK] }
variable {N} in
def kernelCohomologyMap {N' : Rep.{0} R Γ} (u : N ⟶ N') (b : ℕ) : uH π s N b ⟶ uH π s N' b := Rep.ofHom
  ⟨hm (uM π u 1) b, fun g => LinearMap.ext fun x => by
    show hm (uM π u 1) b (hm (uM π (𝟙 N) (s g)) b x) = hm (uM π (𝟙 N') (s g)) b (hm (uM π u 1) b x)
    rw [cohomologyMap_comp₅, cohomologyMap_comp₅]
    refine cohomologyMap_congr₃ _ _ b (fun v => Subtype.ext (funext fun y => ?_)) x
    refine (conjugationCochainMap_val π u 1 b _ y).trans (Eq.trans ?_ (conjugationCochainMap_val π (𝟙 N') (s g) b _ y).symm)
    show N'.ρ 1 (u.hom (((uM π (𝟙 N) (s g)).f b v).1 _)) = N'.ρ (s g) (((uM π u 1).f b v).1 _)
    rw [conjugationCochainMap_val, conjugationCochainMap_val]
    simp [cjK, Rep.hom_comm_apply]⟩
end nrm
def RepTower.uH {R : ℕ → Type} [∀ n, CommRing (R n)] {Γ Γ' : Type} [Group Γ] [Group Γ'] (𝒩 : RepTower R Γ) (π : Γ →* Γ') (s : Γ' →* Γ)
    (b : ℕ) : RepTower R Γ' where
  N n i := Classicality.uH π s (𝒩.N n i) b
  tr n _ _ h := kernelCohomologyMap π s (𝒩.tr n h) b
  tr_id n i x := by
    induction x using Submodule.Quotient.induction_on with
    | H v => exact congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext (funext fun y => by
        refine (conjugationCochainMap_val π (𝒩.tr n (le_refl i)) 1 b v.1 y).trans ?_
        simp [cjK, 𝒩.tr_id])))
  tr_tr n _ _ _ h h' x := by
    refine (cohomologyMap_comp₅ _ _ b x).trans (cohomologyMap_congr₃ _ _ b (fun v => Subtype.ext (funext fun y => ?_)) x)
    refine (conjugationCochainMap_val π (𝒩.tr n h) 1 b _ y).trans (Eq.trans ?_ (conjugationCochainMap_val π _ 1 b v y).symm)
    rw [conjugationCochainMap_val]
    simp [cjK, 𝒩.tr_tr]
structure Infl {Γ Γ' Y Y' : Type} [Group Γ] [Group Γ'] [MulAction Γ Y'] [MulAction Γ' Y] (π : Γ →* Γ') (s : Γ' →* Γ)
    (𝒜' ℬ' : IntegralDuality.InvariantDownwardFamily Γ Y') (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ' Y) : Prop where
  sec : ∀ g, π (s g) = g
  ex : ∃ ψ : Y' ≃ Y, (∀ γ y, ψ (γ • y) = π γ • ψ y) ∧ (∀ A, 𝒜'.mem A ↔ 𝒜.mem (ψ '' A)) ∧ ∀ A, ℬ'.mem A ↔ ℬ.mem (ψ '' A)

section pm
variable {A Δ : Type} [CommRing A] [Monoid Δ]
def resP {Δ' : Type} [Monoid Δ'] (φ : Δ' →* Δ) (M : ProfiniteCoefficientModule A Δ) : ProfiniteCoefficientModule A Δ' where
  X := M.X
  act := M.act.comp φ
  F := M.F
  anti := M.anti
  stab i δ := M.stab i (φ δ)
  fin := M.fin
def twP (χ : Δ →* A) (M : ProfiniteCoefficientModule A Δ) : ProfiniteCoefficientModule A Δ where
  X := M.X
  act := { toFun := fun δ => χ δ • M.act δ, map_one' := by simp
           map_mul' := fun x y => by rw [map_mul, map_mul, smul_mul_smul_comm] }
  F := M.F
  anti := M.anti
  stab i δ v hv := Submodule.smul_mem _ _ (M.stab i δ v hv)
  fin := M.fin
def FilteredShortExact (M₁ M₂ M₃ : ProfiniteCoefficientModule A Δ) : Prop := ∃ (f : M₁.X →ₗ[A] M₂.X) (g : M₂.X →ₗ[A] M₃.X),
  (∀ δ v, f (M₁.act δ v) = M₂.act δ (f v)) ∧ (∀ δ v, g (M₂.act δ v) = M₃.act δ (g v)) ∧ Function.Injective f ∧
  Function.Surjective g ∧ Function.Exact f g ∧ ∀ i, (M₂.F i).comap f = M₁.F i ∧ (M₂.F i).map g = M₃.F i
def FilteredModuleIsomorphic (M M' : ProfiniteCoefficientModule A Δ) : Prop := ∃ e : M.X ≃ₗ[A] M'.X, (∀ δ v, e (M.act δ v) = M'.act δ (e v)) ∧
  ∀ i, (M.F i).map (e : M.X →ₗ[A] M'.X) = M'.F i
inductive SuccessiveExtension (S : ProfiniteCoefficientModule A Δ → Prop) : ProfiniteCoefficientModule A Δ → Prop
  | base {M : ProfiniteCoefficientModule A Δ} : S M → SuccessiveExtension S M
  | mid {M₁ M₂ M₃ : ProfiniteCoefficientModule A Δ} : FilteredShortExact M₁ M₂ M₃ → SuccessiveExtension S M₁ → SuccessiveExtension S M₃ → SuccessiveExtension S M₂
inductive SubquotientModulo (S : ProfiniteCoefficientModule A Δ → Prop) (M₀ : ProfiniteCoefficientModule A Δ) : ProfiniteCoefficientModule A Δ → Prop
  | base {M : ProfiniteCoefficientModule A Δ} : FilteredModuleIsomorphic M M₀ → SubquotientModulo S M₀ M
  | sub {M₁ M₂ M₃ : ProfiniteCoefficientModule A Δ} : FilteredShortExact M₁ M₂ M₃ → SuccessiveExtension S M₁ → SubquotientModulo S M₀ M₃ → SubquotientModulo S M₀ M₂
  | quo {M₁ M₂ M₃ : ProfiniteCoefficientModule A Δ} : FilteredShortExact M₁ M₂ M₃ → SubquotientModulo S M₀ M₁ → SuccessiveExtension S M₃ → SubquotientModulo S M₀ M₂
end pm
def SmP {A Γ 𝒢 σ : Type} [CommRing A] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ) (a : σ) (ϖ : A) (k : ℕ) (M : ProfiniteCoefficientModule A P.Δ) : Prop :=
  ∃ ψ : Module.End A M.X, (∀ v, M.act (P.t a) v = ϖ ^ k • ψ v) ∧ (∀ i, ∀ v ∈ M.F i, ψ v ∈ M.F i) ∧
    ∀ x y (hx : x ∈ P.K) (hy : y ∈ P.K), x * P.t a = P.t a * y → ∀ v, M.act ⟨x, P.le x hx⟩ (ψ v) = ψ (M.act ⟨y, P.le y hy⟩ v)
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
section
variable {A Γ 𝒢 σ : Type} [CommRing A] [Group Γ] [Group 𝒢] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
def cR (σ : Type) (r : ∀ n, R n) : ∀ n, MvPolynomial σ (R n) := fun n => C (r n)
def PrimeToPFunctor.cA (𝒳 : PrimeToPFunctor A Γ U R) (σ : Type) (a : A) : ∀ n, MvPolynomial σ (R n) := fun n => C (𝒳.s n a)
def uX (R : ℕ → Type) [∀ n, CommRing (R n)] (a : σ) : ∀ n, MvPolynomial σ (R n) := fun _ => X a
def PrimeToPFunctor.Sees {Δ : Type} [Monoid Δ] (𝒳 : PrimeToPFunctor A Γ U R) (M : ProfiniteCoefficientModule A Δ) : Prop := ∀ i, ∃ k, ∀ x ∈ 𝒳.I ^ k, ∀ v, x • v ∈ M.F i
def PrimeToPFunctor.inf {Γ' : Type} [Group Γ'] (𝒳 : PrimeToPFunctor A Γ' U R) (π : Γ →* Γ') : PrimeToPFunctor A Γ U R where
  s := 𝒳.s
  I := 𝒳.I
  κ := 𝒳.κ
  lim := 𝒳.lim
  F n := 𝒳.F n ⋙ Rep.resFunctor π
  add n := haveI := 𝒳.add n; ⟨fun {_ _ f g} => by ext v; simp; rfl⟩
  smul := 𝒳.smul
  exact := 𝒳.exact
def HeckeMonoidDatum.bare (P : HeckeMonoidDatum Γ 𝒢 σ) : HeckeMonoidDatum Γ 𝒢 PEmpty where
  ι := P.ι
  K := P.K
  Δ := P.K.toSubmonoid
  le _ h := h
  t a := a.elim
  rep a := a.elim
  dc a := a.elim
  uniq a := a.elim
  comm a := a.elim
def FinAll {Y : Type} [MulAction Γ Y] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (D : ℕ) : Prop :=
  ∀ M : ProfiniteCoefficientModule A P.bare.Δ, 𝒳.Sees M → ((𝒳.tw P.bare M).cy 𝒜 ℬ).Bdd U ∧ ((𝒳.tw P.bare M).cy 𝒜 ℬ).Top U D
structure Cells {𝔓 : Type} [Group 𝔓] (P : HeckeMonoidDatum Γ 𝒢 σ) (j : 𝔓 →* 𝒢) {r : ℕ} (ℓ : 𝒢 → Fin r) (w : Fin r → 𝒢)
    (Q : Fin r → HeckeMonoidDatum Γ 𝔓 σ) (φ : ∀ c, (Q c).Δ →* P.Δ) : Prop where
  inj : Function.Injective j
  iot : ∀ c γ, j ((Q c).ι γ) = P.ι γ
  cell : ∀ g c, ℓ g = c ↔ ∃ x, ∃ k ∈ P.K, g = j x * w c * k
  down : ∀ g, ∀ x ∈ P.Δ, ℓ (g * x) ≤ ℓ g
  conj : ∀ c δ, (φ c δ : 𝒢) = (w c)⁻¹ * j δ * w c
  lev : ∀ c x, x ∈ (Q c).K ↔ (w c)⁻¹ * j x * w c ∈ P.K
  tt : ∀ c a, φ c ((Q c).t a) = P.t a
  stay : ∀ c a, ∀ k ∈ P.K, ℓ (w c * (k * P.t a)) = c → ∃ (k' : 𝔓) (hk' : k' ∈ (Q c).K), ((φ c ⟨k', (Q c).le k' hk'⟩ : P.Δ) * P.t a : 𝒢)⁻¹ * (k * P.t a) ∈ P.K
structure UnipotentRadicalData (p : ℕ) [Fact p.Prime] {Γ' 𝔓 σ' : Type} [Group Γ'] [Group 𝔓] (π : Γ →* Γ') (s : Γ' →* Γ) (Q : HeckeMonoidDatum Γ 𝔓 σ')
    (P : HeckeMonoidDatum Γ' 𝒢 σ) (pr : 𝔓 →* 𝒢) (sc : 𝒢 →* 𝔓) {ρ : ℕ} (y : Multiplicative (Fin ρ → ℚ_[p]) →* 𝔓)
    (Ad : 𝒢 →* Matrix (Fin ρ) (Fin ρ) ℚ_[p]) : Prop where
  sec : ∀ g, pr (sc g) = g
  y_injective : Function.Injective y
  ker : y.range = pr.ker
  ad : ∀ g x, sc g * y (Multiplicative.ofAdd x) * (sc g)⁻¹ = y (Multiplicative.ofAdd ((Ad g).mulVec x))
  iot : ∀ γ, pr (Q.ι γ) = P.ι (π γ)
  iota_section : ∀ γ, Q.ι (s γ) = sc (P.ι γ)
  injU : ∀ γ ∈ π.ker, Q.ι γ = 1 → γ = 1
  dense : ∀ (x : Fin ρ → ℚ_[p]) (k : ℕ), ∃ γ ∈ π.ker, ∃ z : Fin ρ → ℤ_[p],
    Q.ι γ = y (Multiplicative.ofAdd (x + (p : ℚ_[p]) ^ k • fun i => (z i : ℚ_[p])))
  lat : ∃ (e : Multiplicative (Fin ρ → ℚ) →* Γ) (B : Matrix (Fin ρ) (Fin ρ) ℚ_[p]), e.range = π.ker ∧ IsUnit B.det ∧
    ∀ x, Q.ι (e (Multiplicative.ofAdd x)) = y (Multiplicative.ofAdd (B.mulVec fun i => (x i : ℚ_[p])))
  lev : ∀ x g, y (Multiplicative.ofAdd x) * sc g ∈ Q.K ↔ (∀ i, ‖x i‖ ≤ 1) ∧ g ∈ P.K
structure Unip (p : ℕ) [Fact p.Prime] {Γ' 𝔓 : Type} [Group Γ'] [Group 𝔓] (Q : HeckeMonoidDatum Γ 𝔓 σ)
    (P : HeckeMonoidDatum Γ' 𝒢 σ) (pr : 𝔓 →* 𝒢) (sc : 𝒢 →* 𝔓) {ρ : ℕ}
    (Ad : 𝒢 →* Matrix (Fin ρ) (Fin ρ) ℚ_[p]) (I₀ : Finset (Fin ρ)) (φ : Q.Δ →* P.Δ) (χ : P.Δ →* ℤ_[p]ˣ) : Prop where
  phi : ∀ δ, (φ δ : 𝒢) = pr δ
  tt : ∀ a, (Q.t a : 𝔓) = sc (P.t a)
  blk : ∀ δ ∈ P.Δ, ∀ i k, ¬ (i ∈ I₀ ↔ k ∈ I₀) → Ad δ i k = 0
  con : ∀ δ ∈ P.Δ, ∀ i ∈ I₀, ∀ k, ‖Ad δ i k‖ ≤ 1
  exp : ∀ δ ∈ P.Δ, ∀ i ∉ I₀, ∀ k, ‖Ad δ⁻¹ i k‖ ≤ 1
  chi : ∀ δ : P.Δ, ∃ v : ℕ, ((χ δ : ℤ_[p]) : ℚ_[p]) * ((Ad δ).submatrix ((↑) : I₀ → Fin ρ) (↑)).det = (p : ℚ_[p]) ^ v
structure CentralElementData (p : ℕ) [Fact p.Prime] {Y : Type} [MulAction Γ Y] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (γ : ℕ → Γ) (c : ∀ n, R n)
    {ρ : ℕ} (Ad : 𝒢 →* Matrix (Fin ρ) (Fin ρ) ℚ_[p]) (ζ : Fin ρ → ℤ_[p]ˣ) : Prop where
  cen : ∀ n g, Commute (γ n) g
  commute_inclusion : ∀ n g, Commute (P.ι (γ n)) g
  mem : ∀ n, P.ι (γ n) ∈ P.K
  fix : ∀ n (z : Y), γ n • z = z
  op : ∀ n (M : Type) [AddCommGroup M] [Module A M] (v : ((𝒳.F n).obj (ModuleCat.of A M)).V),
    c n • ((𝒳.F n).obj (ModuleCat.of A M)).ρ (γ n) v = v
  lim : ∀ k : ℕ, ∀ᶠ n in (U : Filter ℕ), ∀ i l, ‖(Ad (P.ι (γ n)) - Matrix.diagonal fun i => ((ζ i : ℤ_[p]) : ℚ_[p])) i l‖ ≤ ‖(p : ℚ_[p])‖ ^ k
def Scal (P : HeckeMonoidDatum Γ 𝒢 σ) (U : Ultrafilter ℕ) (g : ℕ → 𝒢) (e : A) (M : ProfiniteCoefficientModule A P.Δ) : Prop :=
  ∀ i, ∀ᶠ n in (U : Filter ℕ), ∀ (h : g n ∈ P.Δ) v, M.act ⟨g n, h⟩ v - e • v ∈ M.F i
def Triv {𝒢' : Type} [Group 𝒢'] (P : HeckeMonoidDatum Γ 𝒢 σ) (pr : 𝒢 →* 𝒢') (M : ProfiniteCoefficientModule A P.Δ) : Prop :=
  ∀ x (hx : x ∈ P.K), pr x = 1 → ∀ v, M.act ⟨x, P.le x hx⟩ v = v
def NilpotentOnQuotients {Δ : Type} [Monoid Δ] (x : A) (M : ProfiniteCoefficientModule A Δ) : Prop := ∀ i, ∃ k : ℕ, ∀ v, x ^ k • v ∈ M.F i
def centralAnnihilatorProduct {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] A] (𝒳 : PrimeToPFunctor A Γ U R) (σ : Type) (c : ∀ n, R n) {ρ : ℕ} (ζ : Fin ρ → ℤ_[p]ˣ) (e : A)
    (𝒮 : Finset (Finset (Fin ρ))) : ∀ n, MvPolynomial σ (R n) :=
  ∏ I ∈ 𝒮, (cR σ c - 𝒳.cA σ (e * algebraMap ℤ_[p] A ((∏ i ∈ I, ζ i)⁻¹ : ℤ_[p]ˣ)))
end
def characterToAlgebra {p : ℕ} [Fact p.Prime] (A : Type) [CommRing A] [Algebra ℤ_[p] A] {Δ : Type} [Monoid Δ] (χ : Δ →* ℤ_[p]ˣ) : Δ →* A :=
  (algebraMap ℤ_[p] A : ℤ_[p] →* A).comp ((Units.coeHom _).comp χ)

namespace T
def Calc : Prop := ForallRingSeqUltrafilter fun R _ U => ∀ θ b : ∀ n, R n,
  (∀ T₁ T₂ T₃ : ComplexTower₂ R, HasStrictShortExact U T₁ T₂ T₃ →
    (T₁.Bdd U → T₃.Bdd U → T₂.Bdd U) ∧ (T₁.Bdd U → T₂.Bdd U → T₃.Bdd U) ∧ (T₂.Bdd U → T₃.Bdd U → T₁.Bdd U) ∧
    (∀ D, T₁.Top U D → T₃.Top U D → T₂.Top U D) ∧
    (T₁.Bdd U → T₃.Bdd U → (ConeCohomologyPowerTorsion U θ b T₁ → ConeIsogenousShift U θ b T₂ T₃ 0) ∧ (ConeCohomologyPowerTorsion U θ b T₃ → ConeIsogenousShift U θ b T₂ T₁ 0) ∧
      (ConeCohomologyPowerTorsion U θ b T₁ → ConeCohomologyPowerTorsion U θ b T₃ → ConeCohomologyPowerTorsion U θ b T₂) ∧ (ConeCohomologyPowerTorsion U θ b T₂ → ConeIsogenousShift U θ b T₁ T₃ 1))) ∧
  (∀ (T₁ T₂ T₃ : ComplexTower₂ R) k l, ConeIsogenousShift U θ b T₁ T₂ k → ConeIsogenousShift U θ b T₂ T₃ l → ConeIsogenousShift U θ b T₁ T₃ (k + l)) ∧
  (∀ (T₁ T₂ : ComplexTower₂ R) k, ConeIsogenousShift U θ b T₁ T₂ k → (ConeCohomologyPowerTorsion U θ b T₂ → ConeCohomologyPowerTorsion U θ b T₁) ∧ (k = 0 → ConeIsogenousShift U θ b T₂ T₁ 0) ∧
    ∀ b', ConeIsogenousShift U θ (b * b') T₁ T₂ k) ∧
  (∀ T : ComplexTower₂ R, ConeIsogenousShift U θ b T T 0 ∧ ((∀ j, ∃ e : ℕ, T.KillsCohomology₂ U j (b ^ e)) → ConeCohomologyPowerTorsion U θ b T) ∧
    ((∀ j, ∃ e : ℕ, (T.cone θ).KillsCohomology₂ U j (b ^ e)) → ConeCohomologyPowerTorsion U θ b T) ∧ (∀ b', ConeCohomologyPowerTorsion U θ b T → ConeCohomologyPowerTorsion U θ (b * b') T) ∧
    ∀ b' e, b ^ e = b' → ConeCohomologyPowerTorsion U θ b' T → ConeCohomologyPowerTorsion U θ b T) ∧
  ∀ (T T' : ComplexTower₂ R) (f : StrictTowerHom T T'), f.hom.IsEventualQuasiIso U → ConeIsogenousShift U θ b T T' 0
def HS : Prop := ForallRingSeqUltrafilter fun R _ U => ∀ (Γ Γ' Y Y' : Type) [Group Γ] [Group Γ'] [MulAction Γ Y'] [MulAction Γ' Y] (π : Γ →* Γ')
  (s : Γ' →* Γ) (𝒜' ℬ' : IntegralDuality.InvariantDownwardFamily Γ Y') (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ' Y) (𝒩 : RepTower R Γ), Infl π s 𝒜' ℬ' 𝒜 ℬ →
  (∀ b, ((𝒩.uH π s b).cy 𝒜 ℬ).Bdd U) → (𝒩.cy 𝒜' ℬ').Bdd U ∧
    (∀ D ρ, (∀ b, ((𝒩.uH π s b).cy 𝒜 ℬ).Top U D) → (∀ b > ρ, Acyc U ((𝒩.uH π s b).cy 𝒜 ℬ)) → (𝒩.cy 𝒜' ℬ').Top U (D + ρ)) ∧
    ∀ θ β, ((∀ b, ConeCohomologyPowerTorsion U θ β ((𝒩.uH π s b).cy 𝒜 ℬ)) → ConeCohomologyPowerTorsion U θ β (𝒩.cy 𝒜' ℬ')) ∧
      ∀ b₀, (∀ b ≠ b₀, ConeCohomologyPowerTorsion U θ β ((𝒩.uH π s b).cy 𝒜 ℬ)) → ConeIsogenousShift U θ β (𝒩.cy 𝒜' ℬ') ((𝒩.uH π s b₀).cy 𝒜 ℬ) b₀
def ForallTowerSetting (Φ : ∀ (A Γ 𝒢 σ Y : Type) [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] (U : Ultrafilter ℕ) (R : ℕ → Type)
    [∀ n, CommRing (R n)], PrimeToPFunctor A Γ U R → HeckeMonoidDatum Γ 𝒢 σ → IntegralDuality.InvariantDownwardFamily Γ Y → IntegralDuality.InvariantDownwardFamily Γ Y → Prop) : Prop :=
  ∀ (A Γ 𝒢 σ Y : Type) [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] (U : Ultrafilter ℕ) (R : ℕ → Type) [∀ n, CommRing (R n)]
    (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y), Φ A Γ 𝒢 σ Y U R 𝒳 P 𝒜 ℬ
def Coef : Prop := ForallTowerSetting fun A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ =>
  (∀ M₁ M₂ M₃ : ProfiniteCoefficientModule A P.Δ, 𝒳.Sees M₂ → FilteredShortExact M₁ M₂ M₃ → 𝒳.Sees M₁ ∧ 𝒳.Sees M₃ ∧
    HasStrictShortExact U ((𝒳.tw P M₁).cy 𝒜 ℬ) ((𝒳.tw P M₂).cy 𝒜 ℬ) ((𝒳.tw P M₃).cy 𝒜 ℬ)) ∧
  (∀ M M' : ProfiniteCoefficientModule A P.Δ, FilteredModuleIsomorphic M M' → (𝒳.Sees M → 𝒳.Sees M') ∧
    ∃ f : StrictTowerHom ((𝒳.tw P M).cy 𝒜 ℬ) ((𝒳.tw P M').cy 𝒜 ℬ), f.hom.IsEventualQuasiIso U) ∧
  (∀ (M : ProfiniteCoefficientModule A P.Δ) (a : σ) (ϖ : A) (v : Aˣ) (k h : ℕ), h < k → SmP P a ϖ k M → NilpotentOnQuotients ϖ M → ∀ j,
    (((𝒳.tw P M).cy 𝒜 ℬ).cone (uX R a - 𝒳.cA σ (ϖ ^ h * v))).KillsCohomology₂ U j (𝒳.cA σ ϖ ^ (2 * h))) ∧
  ∀ D, FinAll 𝒳 P 𝒜 ℬ D → ∀ M : ProfiniteCoefficientModule A P.Δ, 𝒳.Sees M → ((𝒳.tw P M).cy 𝒜 ℬ).Bdd U ∧ ((𝒳.tw P M).cy 𝒜 ℬ).Top U D
def CellDecomposition : Prop := ForallTowerSetting fun A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ => ∀ (𝔓 : Type) [Group 𝔓] (j : 𝔓 →* 𝒢) (r : ℕ) (ℓ : 𝒢 → Fin r)
  (w : Fin r → 𝒢) (Q : Fin r → HeckeMonoidDatum Γ 𝔓 σ) (φ : ∀ c, (Q c).Δ →* P.Δ) (M : ProfiniteCoefficientModule A P.Δ), Cells P j ℓ w Q φ →
  (∀ c, ((𝒳.tw (Q c) (resP (φ c) M)).cy 𝒜 ℬ).Bdd U) → ((𝒳.tw P M).cy 𝒜 ℬ).Bdd U ∧
    (∀ D, (∀ c, ((𝒳.tw (Q c) (resP (φ c) M)).cy 𝒜 ℬ).Top U D) → ((𝒳.tw P M).cy 𝒜 ℬ).Top U D) ∧
    ∀ θ β c₀, (∀ c ≠ c₀, ConeCohomologyPowerTorsion U θ β ((𝒳.tw (Q c) (resP (φ c) M)).cy 𝒜 ℬ)) →
      ConeIsogenousShift U θ β ((𝒳.tw P M).cy 𝒜 ℬ) ((𝒳.tw (Q c₀) (resP (φ c₀) M)).cy 𝒜 ℬ) 0
def CentralActsByCoefficients : Prop := ForallTowerSetting fun A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ => ∀ (n : ℕ) (γ : Γ) (c : R n) (M : FiniteCoefficientModule A P.Δ) (h : P.ι γ ∈ P.K)
  (Φ : Polynomial A), (∀ g, Commute γ g) → (∀ g, Commute (P.ι γ) g) → (∀ z : Y, γ • z = z) →
  (∀ v : FX P (𝒳.F n) M, c • ((𝒳.F n).obj (ModuleCat.of A M.X)).ρ γ v = v) →
  Polynomial.aeval (M.act ⟨_, P.le _ h⟩) Φ = 0 → ∀ j (x : ComplexCohomology (cyC 𝒜 ℬ (indRep P (𝒳.F n) M)) j),
    (C (Φ.eval₂ (𝒳.s n) c) : MvPolynomial σ (R n)) • x = 0
def ForallUnipotentSetting (Φ : ∀ (p : ℕ) [Fact p.Prime] (A Γ Γ' 𝔓 𝒢 σ σ' Y Y' : Type) [CommRing A] [Algebra ℤ_[p] A] [Group Γ] [Group Γ'] [Group 𝔓]
    [Group 𝒢] [MulAction Γ Y'] [MulAction Γ' Y] (U : Ultrafilter ℕ) (R : ℕ → Type) [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ' U R)
    (π : Γ →* Γ') (s : Γ' →* Γ) (Q : HeckeMonoidDatum Γ 𝔓 σ') (P : HeckeMonoidDatum Γ' 𝒢 σ) (pr : 𝔓 →* 𝒢) (sc : 𝒢 →* 𝔓) (ρ : ℕ)
    (Ad : 𝒢 →* Matrix (Fin ρ) (Fin ρ) ℚ_[p]),
    IntegralDuality.InvariantDownwardFamily Γ Y' → IntegralDuality.InvariantDownwardFamily Γ Y' → IntegralDuality.InvariantDownwardFamily Γ' Y → IntegralDuality.InvariantDownwardFamily Γ' Y → ℕ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A Γ Γ' 𝔓 𝒢 σ σ' Y Y' : Type) [CommRing A] [Algebra ℤ_[p] A] [Group Γ] [Group Γ'] [Group 𝔓]
    [Group 𝒢] [MulAction Γ Y'] [MulAction Γ' Y] (U : Ultrafilter ℕ) (R : ℕ → Type) [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ' U R)
    (π : Γ →* Γ') (s : Γ' →* Γ) (Q : HeckeMonoidDatum Γ 𝔓 σ') (P : HeckeMonoidDatum Γ' 𝒢 σ) (pr : 𝔓 →* 𝒢) (sc : 𝒢 →* 𝔓) (ρ : ℕ)
    (y : Multiplicative (Fin ρ → ℚ_[p]) →* 𝔓) (Ad : 𝒢 →* Matrix (Fin ρ) (Fin ρ) ℚ_[p])
    (𝒜' ℬ' : IntegralDuality.InvariantDownwardFamily Γ Y') (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ' Y) (D : ℕ), UnipotentRadicalData p π s Q P pr sc y Ad →
    Infl π s 𝒜' ℬ' 𝒜 ℬ → FinAll 𝒳 P 𝒜 ℬ D → (p : A) ∈ 𝒳.I → Φ p A Γ Γ' 𝔓 𝒢 σ σ' Y Y' U R 𝒳 π s Q P pr sc ρ Ad 𝒜' ℬ' 𝒜 ℬ D
def UnipotentCohomologyGroups : Prop := ForallUnipotentSetting fun p _ A Γ Γ' 𝔓 𝒢 σ σ' Y Y' _ _ _ _ _ _ _ _ U R _ 𝒳 π s Q P pr sc ρ Ad 𝒜' ℬ' 𝒜 ℬ D =>
  ∀ (M : ProfiniteCoefficientModule A Q.Δ) (b : ℕ), 𝒳.Sees M → Triv Q pr M →
    (((((𝒳.inf π).tw Q M).uH π s b).cy 𝒜 ℬ).Bdd U ∧ ((((𝒳.inf π).tw Q M).uH π s b).cy 𝒜 ℬ).Top U D ∧
      (ρ < b → Acyc U ((((𝒳.inf π).tw Q M).uH π s b).cy 𝒜 ℬ))) ∧
    ∀ γ c ζ e, CentralElementData (Y := Y) p 𝒳 P γ c Ad ζ → Scal Q U (fun n => Q.ι (s (γ n))) e M → ∀ j,
      ((((𝒳.inf π).tw Q M).uH π s b).cy 𝒜 ℬ).KillsCohomology₂ U j (centralAnnihilatorProduct 𝒳 σ' c ζ e (Finset.univ.powersetCard b))
def UnipotentTopCohomology : Prop := ∀ (p : ℕ) [Fact p.Prime] (A Γ Γ' 𝔓 𝒢 σ Y : Type) [CommRing A] [Algebra ℤ_[p] A] [Group Γ] [Group Γ'] [Group 𝔓]
    [Group 𝒢] [MulAction Γ' Y] (U : Ultrafilter ℕ) (R : ℕ → Type) [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ' U R)
    (π : Γ →* Γ') (s : Γ' →* Γ) (Q : HeckeMonoidDatum Γ 𝔓 σ) (P : HeckeMonoidDatum Γ' 𝒢 σ) (pr : 𝔓 →* 𝒢) (sc : 𝒢 →* 𝔓) (ρ : ℕ)
    (y : Multiplicative (Fin ρ → ℚ_[p]) →* 𝔓) (Ad : 𝒢 →* Matrix (Fin ρ) (Fin ρ) ℚ_[p]) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ' Y) (D : ℕ)
    (I₀ : Finset (Fin ρ)) (φ : Q.Δ →* P.Δ) (χ : P.Δ →* ℤ_[p]ˣ), UnipotentRadicalData p π s Q P pr sc y Ad → Unip p Q P pr sc Ad I₀ φ χ →
    (∀ g, π (s g) = g) → FinAll 𝒳 P 𝒜 ℬ D → (p : A) ∈ 𝒳.I →
  ∀ (M : ProfiniteCoefficientModule A P.Δ) γ c ζ e, 𝒳.Sees M → CentralElementData (Y := Y) p 𝒳 P γ c Ad ζ → Scal P U (fun n => P.ι (γ n)) e M →
    ∃ T₁ : ComplexTower₂ fun n => MvPolynomial σ (R n), T₁.Bdd U ∧ (∀ j, T₁.KillsCohomology₂ U j (centralAnnihilatorProduct 𝒳 σ c ζ e ((Finset.univ.powersetCard I₀.card).erase I₀))) ∧
      HasStrictShortExact U T₁ ((((𝒳.inf π).tw Q (resP φ M)).uH π s I₀.card).cy 𝒜 ℬ) ((𝒳.tw P (twP (characterToAlgebra A χ) M)).cy 𝒜 ℬ)
def UnipotentBoundedCohomology : Prop := ForallUnipotentSetting fun p _ A Γ Γ' 𝔓 𝒢 σ σ' Y Y' _ _ _ _ _ _ _ _ U R _ 𝒳 π s Q P pr sc ρ Ad 𝒜' ℬ' 𝒜 ℬ D =>
  FinAll (𝒳.inf π) Q 𝒜' ℬ' (D + ρ)
end T
end Classicality
end
end
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
structure MonoidActionMatrices (B₀ Δ Mo : Type) [CommRing B₀] [Monoid Δ] (ϖ : B₀) (deg : Mo → ℕ) (C : ℕ) : Type where
  a : Δ → Mo → Mo → B₀
  pos : 0 < C
  fin : ∀ d, {j | deg j ≤ d}.Finite
  bnd : ∀ δ j l r, deg j + C * r ≤ deg l + (C - 1) → ϖ ^ r ∣ a δ j l
  one : ∀ j l, a 1 j l = if j = l then 1 else 0
  mul : ∀ δ δ' j l' (r : ℕ) (S : Finset Mo), (∀ l, deg l ≤ deg j + C * r → l ∈ S) →
    ϖ ^ r ∣ a (δ * δ') j l' - ∑ l ∈ S, a δ j l * a δ' l l'
section
variable {B₀ B Δ Mo : Type} [CommRing B₀] [CommRing B] [IsLocalRing B] [Monoid Δ] {ϖ : B₀} {deg : Mo → ℕ} {C : ℕ}
def IsMono (𝔞 : MonoidActionMatrices B₀ Δ Mo ϖ deg C) (f : B₀ →+* B) (S : Set Mo) (M : ProfiniteCoefficientModule B Δ) : Prop :=
  ∃ e : M.X ≃ₗ[B] (S → B), (∀ i μ, μ ∈ M.F i ↔ ∀ j : S, e μ j ∈ maximalIdeal B ^ ((i - deg j) / C)) ∧
    ∀ δ μ (j : S) (r : ℕ) (T : Finset S), (∀ l : S, deg l ≤ deg j + C * r → l ∈ T) →
      f ϖ ^ r ∣ e (M.act δ μ) j - ∑ l ∈ T, f (𝔞.a δ j l) * e μ l
def MonoidActionMatrices.Res {Δ' Mo' : Type} [Monoid Δ'] {deg' : Mo' → ℕ} (𝔞 : MonoidActionMatrices B₀ Δ Mo ϖ deg C) (𝔟 : MonoidActionMatrices B₀ Δ' Mo' ϖ deg' C)
    {Δ'' : Type} (φ : Δ'' → Δ) (φ' : Δ'' → Δ') (ι : Mo' → Mo) (χ : Δ'' → B₀) : Prop :=
  Function.Injective ι ∧ (∀ j, deg (ι j) = deg' j) ∧ ∀ δ j l, 𝔞.a (φ δ) (ι j) (ι l) = χ δ * 𝔟.a (φ' δ) j l
end
structure CompleteLocalCoefficient (B : Type) [CommRing B] [IsLocalRing B] (ϖ : B) : Prop where
  noe : IsNoetherianRing B
  cpl : IsAdicComplete (maximalIdeal B) B
  fin : Finite (ResidueField B)
  mem : ϖ ∈ maximalIdeal B
  nzd : ϖ ∈ nonZeroDivisors B
structure CellWeightGrading {B₀ Γ 𝔓 𝒢 σ Mo V : Type} [CommRing B₀] [Group Γ] [Group 𝔓] [Group 𝒢] [Fintype V] (Q : HeckeMonoidDatum Γ 𝔓 σ) (pr : 𝔓 →* 𝒢)
    {Δ : Type} [Monoid Δ] {ϖ : B₀} {deg : Mo → ℕ} {C : ℕ} (𝔞 : MonoidActionMatrices B₀ Δ Mo ϖ deg C) (φ : Q.Δ →* Δ) (wt : Mo → V → ℤ) (a₀ : σ) : Prop where
  up : ∀ δ j l, 𝔞.a (φ δ) j l ≠ 0 → ∑ v, wt j v ≤ ∑ v, wt l v
  unip : ∀ x (hx : x ∈ Q.K), pr x = 1 → ∀ j l, ∑ v, wt j v = ∑ v, wt l v → 𝔞.a (φ ⟨x, Q.le x hx⟩) j l = if j = l then 1 else 0
  levi : ∀ δ j l, ∑ v, wt j v = ∑ v, wt l v → wt j ≠ wt l → 𝔞.a (φ δ) j l = 0
  diag : ∀ j l, j ≠ l → 𝔞.a (φ (Q.t a₀)) j l = 0
  div : ∀ j, ϖ ^ deg j ∣ 𝔞.a (φ (Q.t a₀)) j j
  sz : ∀ j, ∑ v, |wt j v| ≤ deg j
def ActsByWeightInLimit {B₀ Δ Mo V : Type} [CommRing B₀] [Monoid Δ] {ϖ : B₀} {deg : Mo → ℕ} {C : ℕ} (𝔞 : MonoidActionMatrices B₀ Δ Mo ϖ deg C) (U : Ultrafilter ℕ)
    (g : ℕ → Δ) (wt : Mo → V → ℤ) (ε : (V → ℤ) → B₀) : Prop :=
  ∀ r : ℕ, ∀ᶠ n in (U : Filter ℕ), ∀ j l, wt j = wt l → ϖ ^ r ∣ 𝔞.a (g n) j l - if j = l then ε (wt j) else 0
def weightBox (V : Type) [Fintype V] (k : ℕ) : Finset (V → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(k : ℤ)) k
structure IwahoriFactorization {𝒢 : Type} [Group 𝒢] (K Kp Km : Subgroup 𝒢) (Tp : Submonoid 𝒢) : Prop where
  lp : Kp ≤ K
  lm : Km ≤ K
  fac : ∀ k ∈ K, ∃ x ∈ Kp, ∃ y ∈ Km, k = x * y
  com : ∀ t ∈ Tp, ∀ t' ∈ Tp, Commute t t'
  cp : ∀ t ∈ Tp, ∀ x ∈ Kp, t * x * t⁻¹ ∈ Kp
  cm : ∀ t ∈ Tp, ∀ y ∈ Km, t⁻¹ * y * t ∈ Km
  cap : ∀ t ∈ Tp, ∀ x ∈ Kp, t⁻¹ * x * t ∈ K → t⁻¹ * x * t ∈ Kp
  fin : ∀ t ∈ Tp, (Kp.map (MulAut.conj t).toMonoidHom).relIndex Kp ≠ 0
def monomialSubstitution₂ {A Γ σ σ' : Type} [CommRing A] [Group Γ] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R)
    (ε : σ' → A) (m : σ' → σ →₀ ℕ) (n : ℕ) : MvPolynomial σ' (R n) →+* MvPolynomial σ (R n) :=
  eval₂Hom C fun a => monomial (m a) (𝒳.s n (ε a))
namespace T
def ForallMonoidMatrices (Φ : ∀ (B₀ B Δ Mo : Type) [CommRing B₀] [CommRing B] [IsLocalRing B] [Monoid Δ] (ϖ : B₀) (deg : Mo → ℕ) (C : ℕ),
    MonoidActionMatrices B₀ Δ Mo ϖ deg C → (B₀ →+* B) → Prop) : Prop :=
  ∀ (B₀ B Δ Mo : Type) [CommRing B₀] [CommRing B] [IsLocalRing B] [Monoid Δ] (ϖ : B₀) (deg : Mo → ℕ) (C : ℕ)
    (𝔞 : MonoidActionMatrices B₀ Δ Mo ϖ deg C) (f : B₀ →+* B), CompleteLocalCoefficient B (f ϖ) → Φ B₀ B Δ Mo ϖ deg C 𝔞 f
def MonomialModuleProperties : Prop := ForallMonoidMatrices fun B₀ B Δ Mo _ _ _ _ ϖ deg C 𝔞 f =>
  (∃ M, IsMono 𝔞 f Set.univ M) ∧ (∀ S M M', IsMono 𝔞 f S M → IsMono 𝔞 f S M' → FilteredModuleIsomorphic M M') ∧
  (∀ S M, IsMono 𝔞 f S M → IsTopologicallyNilpotentOn (maximalIdeal B) M ∧
    ∀ x : B, (∀ i, ∃ k, ∀ y, x * y ∈ maximalIdeal B ^ k → y ∈ maximalIdeal B ^ i) → IsContinuouslyRegular M x ∧ ∀ v : M.X, x • v = 0 → v = 0) ∧
  (∀ (Δ' Mo' Δ'' : Type) [Monoid Δ'] [Monoid Δ''] (deg' : Mo' → ℕ) (𝔟 : MonoidActionMatrices B₀ Δ' Mo' ϖ deg' C) (𝔠 : MonoidActionMatrices B₀ Δ'' Mo ϖ deg C)
    (φ : Δ'' →* Δ) (φ' : Δ'' →* Δ') (ι : Mo' → Mo) (χ : Δ'' →* B₀) M₀ M', (∀ δ, 𝔠.a δ = 𝔞.a (φ δ)) → 𝔞.Res 𝔟 φ φ' ι χ →
    IsMono 𝔠 f (Set.range ι) M₀ → IsMono 𝔟 f Set.univ M' → FilteredModuleIsomorphic M₀ (twP ((f : B₀ →* B).comp χ) (resP φ' M'))) ∧
  (∀ (Δ'' : Type) [Monoid Δ''] (φ : Δ'' →* Δ), ∃ 𝔠 : MonoidActionMatrices B₀ Δ'' Mo ϖ deg C, (∀ δ, 𝔠.a δ = 𝔞.a (φ δ)) ∧
    ∀ S M, IsMono 𝔞 f S M → IsMono 𝔠 f S (resP φ M)) ∧
  ∀ (x : B) (B' : Type) [CommRing B'] [IsLocalRing B'] (g : B →+* B') M M', Function.Surjective g → RingHom.ker g = Ideal.span {x} →
    IsMono 𝔞 f Set.univ M → IsMono 𝔞 (g.comp f) Set.univ M' →
    ∃ e : (filteredQuotientSMul M x).X ≃+ M'.X, (∀ b v, e (b • v) = g b • e v) ∧ (∀ δ v, e ((filteredQuotientSMul M x).act δ v) = M'.act δ (e v)) ∧
      ∀ i v, v ∈ (filteredQuotientSMul M x).F i ↔ e v ∈ M'.F i
def RegularModuloPowers {B : Type} [CommRing B] (ϖ : B) (xs l : List B) : Prop := ∀ r : ℕ,
  RingTheory.Sequence.IsWeaklyRegular (B ⧸ (Ideal.ofList xs ⊔ Ideal.span {ϖ ^ r})) l ∧
    Finite (B ⧸ (Ideal.ofList xs ⊔ Ideal.span {ϖ ^ r} ⊔ Ideal.ofList l))
def MonomialModuleCompactness : Prop := ∀ (B₀ B Γ 𝒢 σ Mo : Type) [CommRing B₀] [CommRing B] [IsLocalRing B] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (ϖ : B₀) (deg : Mo → ℕ) (C : ℕ) (𝔞 : MonoidActionMatrices B₀ P.Δ Mo ϖ deg C) (f : B₀ →+* B) (a : σ) (M : ProfiniteCoefficientModule B P.Δ) (xs l : List B) (k : ℕ),
  CompleteLocalCoefficient B (f ϖ) → IsMono 𝔞 f Set.univ M → (∀ j l, j ≠ l → 𝔞.a (P.t a) j l = 0) → (∀ j, ϖ ^ deg j ∣ 𝔞.a (P.t a) j j) →
  (∀ x ∈ xs ++ l, x ∈ maximalIdeal B) → RingTheory.Sequence.IsWeaklyRegular B (xs ++ [f ϖ]) → RegularModuloPowers (f ϖ) xs l →
  CompactnessFiltrationData P a (f ϖ) k l (xs.foldl filteredQuotientSMul M) ∧ IsTopologicallyNilpotentOn (maximalIdeal B) (xs.foldl filteredQuotientSMul M) ∧
    ∀ x ∈ maximalIdeal B, RingTheory.Sequence.IsWeaklyRegular B (xs ++ [x]) → IsContinuouslyRegular (xs.foldl filteredQuotientSMul M) x
def WtFil : Prop := ∀ (B₀ B Γ 𝔓 𝒢 σ Mo V : Type) [CommRing B₀] [CommRing B] [IsLocalRing B] [Group Γ] [Group 𝔓] [Group 𝒢] [Fintype V]
  (Q : HeckeMonoidDatum Γ 𝔓 σ) (pr : 𝔓 →* 𝒢) (ϖ : B₀) (deg : Mo → ℕ) (C : ℕ) (𝔞 : MonoidActionMatrices B₀ Q.Δ Mo ϖ deg C) (f : B₀ →+* B) (wt : Mo → V → ℤ) (a₀ : σ)
  (U : Ultrafilter ℕ) (g : ℕ → Q.Δ) (ε : (V → ℤ) → B₀) (k : ℕ) (M : ProfiniteCoefficientModule B Q.Δ), CompleteLocalCoefficient B (f ϖ) → CellWeightGrading Q pr 𝔞 (MonoidHom.id _) wt a₀ →
  ActsByWeightInLimit 𝔞 U g wt ε → IsMono 𝔞 f Set.univ M →
  let S : Finset (V → ℤ) → ProfiniteCoefficientModule B Q.Δ → Prop := fun W N => (SmP Q a₀ (f ϖ) k N ∧ NilpotentOnQuotients (f ϖ) N) ∨
    ∃ e ∈ W, Triv Q pr N ∧ Scal Q U (fun n => g n) (f (ε e)) N
  SuccessiveExtension (S (weightBox V k)) M ∧ ∃ M₀, IsMono 𝔞 f {j | wt j = 0} M₀ ∧ SubquotientModulo (S ((weightBox V k).erase 0)) M₀ M
def MkP : Prop := ∀ (Γ 𝒢 σ : Type) [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢) (K Kp Km : Subgroup 𝒢) (Tp Δ : Submonoid 𝒢) (t : σ → 𝒢),
  IwahoriFactorization K Kp Km Tp → (∀ a, t a ∈ Tp) → (∀ k ∈ K, k ∈ Δ) → Tp ≤ Δ → ∃ P : HeckeMonoidDatum Γ 𝒢 σ, P.ι = ι ∧ P.K = K ∧ P.Δ = Δ ∧ ∀ a, (P.t a : 𝒢) = t a
def ReindexAndUnramifiedTwist : Prop := ForallTowerSetting fun A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ => ∀ (σ' : Type) (P' : HeckeMonoidDatum Γ 𝒢 σ') (Kp Km : Subgroup 𝒢) (Tp : Submonoid 𝒢)
  (φ : P'.Δ →* P.Δ) (χ : P'.Δ →* A) (m : σ' → σ →₀ ℕ) (M : ProfiniteCoefficientModule A P.Δ), P'.ι = P.ι → P'.K = P.K → IwahoriFactorization P.K Kp Km Tp →
  (∀ a, (P.t a : 𝒢) ∈ Tp) → (∀ δ, (φ δ : 𝒢) = δ) → (∀ δ : P'.Δ, (δ : 𝒢) ∈ P.K → χ δ = 1) →
  (∀ a, ∃ l : List σ, Multiset.toFinsupp (l : Multiset σ) = m a ∧ (P'.t a : 𝒢) = (l.map fun b => (P.t b : 𝒢)).prod) →
  ∃ f : StrictTowerHom ((𝒳.tw P' (twP χ (resP φ M))).cy 𝒜 ℬ) (((𝒳.tw P M).cy 𝒜 ℬ).res (monomialSubstitution₂ 𝒳 (fun a => χ (P'.t a)) m)), f.hom.IsEventualQuasiIso U
end T
end Classicality
end
end
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
structure CentralAdjointLimitData {A Γ 𝒢 σ : Type} [CommRing A] [Group Γ] [Group 𝒢] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
    (p : ℕ) [Fact p.Prime] (Y : Type) [MulAction Γ Y] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (γ : ℕ → Γ) (c : ∀ n, R n) : Prop where
  cen : ∀ n g, Commute (γ n) g
  commute_inclusion : ∀ n g, Commute (P.ι (γ n)) g
  mem : ∀ n, P.ι (γ n) ∈ P.K
  fix : ∀ n (z : Y), γ n • z = z
  op : ∀ n (M : Type) [AddCommGroup M] [Module A M] (v : ((𝒳.F n).obj (ModuleCat.of A M)).V),
    c n • ((𝒳.F n).obj (ModuleCat.of A M)).ρ (γ n) v = v
def MatrixUltralimit₂ {p ρ : ℕ} [Fact p.Prime] (U : Ultrafilter ℕ) (g : ℕ → Matrix (Fin ρ) (Fin ρ) ℚ_[p]) (Z : Matrix (Fin ρ) (Fin ρ) ℤ_[p]) : Prop :=
  ∀ k : ℕ, ∀ᶠ n in (U : Filter ℕ), ∀ i l, ‖g n i l - (Z i l : ℚ_[p])‖ ≤ ‖(p : ℚ_[p])‖ ^ k
def homogenizedCentralPolynomial {A Γ : Type} [CommRing A] [Group Γ] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] {p : ℕ} [Fact p.Prime]
    [Algebra ℤ_[p] A] (𝒳 : PrimeToPFunctor A Γ U R) (σ : Type) (c : ∀ n, R n) (Ψ : Polynomial ℤ_[p]) (e : A) : ∀ n, MvPolynomial σ (R n) :=
  fun n => C (((Ψ.map (algebraMap ℤ_[p] A)).scaleRoots e).eval₂ (𝒳.s n) (c n))
structure ClassicalityData (p : ℕ) [Fact p.Prime] (B₀ Γ Γ' 𝒢t 𝔓 𝒢 σt σ Mo Mo' V : Type) [CommRing B₀] [Algebra ℤ_[p] B₀] [Group Γ] [Group Γ']
    [Group 𝒢t] [Group 𝔓] [Group 𝒢] [Fintype V] (π : Γ →* Γ') (s : Γ' →* Γ) (Pt : HeckeMonoidDatum Γ 𝒢t σt) (PG : HeckeMonoidDatum Γ' 𝒢 σ) (ϖ : B₀)
    {deg : Mo → ℕ} {deg' : Mo' → ℕ} {C : ℕ} (𝔞 : MonoidActionMatrices B₀ Pt.Δ Mo ϖ deg C) (𝔟 : MonoidActionMatrices B₀ PG.Δ Mo' ϖ deg' C) (a₀ : σt) (r ρ : ℕ) : Type where
  j : 𝔓 →* 𝒢t
  ℓ : 𝒢t → Fin r
  w : Fin r → 𝒢t
  Q : Fin r → HeckeMonoidDatum Γ 𝔓 σt
  φ : ∀ c, (Q c).Δ →* Pt.Δ
  cells : Cells Pt j ℓ w Q φ
  pr : 𝔓 →* 𝒢
  sc : 𝒢 →* 𝔓
  y : Fin r → Multiplicative (Fin ρ → ℚ_[p]) →* 𝔓
  Ad : Fin r → 𝒢 →* Matrix (Fin ρ) (Fin ρ) ℚ_[p]
  un : ∀ c, UnipotentRadicalData p π s (Q c) PG pr sc (y c) (Ad c)
  wt : Fin r → Mo → V → ℤ
  wd : ∀ c, CellWeightGrading (Q c) pr 𝔞 (φ c) (wt c) a₀
  c₀ : Fin r
  Pw : HeckeMonoidDatum Γ' 𝒢 σt
  pw : Pw.ι = PG.ι ∧ Pw.K = PG.K
  I₀ : Finset (Fin ρ)
  φ₀ : (Q c₀).Δ →* Pw.Δ
  χ : Pw.Δ →* ℤ_[p]ˣ
  ext : Unip p (Q c₀) Pw pr sc (Ad c₀) I₀ φ₀ χ
  ψ : Pw.Δ →* PG.Δ
  hψ : ∀ δ, (ψ δ : 𝒢) = δ
  χa : Pw.Δ →* B₀
  triv : ∀ δ : Pw.Δ, (δ : 𝒢) ∈ PG.K → characterToAlgebra B₀ χ δ * χa δ = 1
  ι : Mo' → Mo
  rng : Set.range ι = {l | wt c₀ l = 0}
  res : 𝔞.Res 𝔟 (φ c₀) (fun δ => ψ (φ₀ δ)) ι fun δ => χa (φ₀ δ)
  m : σt → σ →₀ ℕ
  Kp : Subgroup 𝒢
  Km : Subgroup 𝒢
  Tp : Submonoid 𝒢
  iw : IwahoriFactorization PG.K Kp Km Tp
  tp : ∀ a, (PG.t a : 𝒢) ∈ Tp
  hm : ∀ a, ∃ l : List σ, Multiset.toFinsupp (l : Multiset σ) = m a ∧ (Pw.t a : 𝒢) = (l.map fun b => (PG.t b : 𝒢)).prod
namespace T
def UnipotentCohomologyGeneralLimit : Prop := ∀ (p : ℕ) [Fact p.Prime] (ρ b : ℕ) (Z : Matrix (Fin ρ) (Fin ρ) ℤ_[p]), IsUnit Z.det →
  ∃ Ψ : Polynomial ℤ_[p], Ψ.Monic ∧ IsUnit (Ψ.coeff 0) ∧
  ForallUnipotentSetting fun p' _ A Γ Γ' 𝔓 𝒢 σ σ' Y Y' _ _ _ _ _ _ _ _ U R _ 𝒳 π s Q P pr sc ρ' Ad 𝒜' ℬ' 𝒜 ℬ D => ∀ (hp : p' = p) (hρ : ρ' = ρ)
    (M : ProfiniteCoefficientModule A Q.Δ) γ c e, 𝒳.Sees M → Triv Q pr M → CentralAdjointLimitData p' Y 𝒳 P γ c → MatrixUltralimit₂ U (fun n => Ad (P.ι (γ n))) (by subst hp hρ; exact Z) →
    Scal Q U (fun n => Q.ι (s (γ n))) e M → ∀ j,
      ((((𝒳.inf π).tw Q M).uH π s b).cy 𝒜 ℬ).KillsCohomology₂ U j (homogenizedCentralPolynomial 𝒳 σ' c (by subst hp; exact Ψ : Polynomial ℤ_[p']) e)
def AbstractClassicality : Prop := ∀ (p : ℕ) [Fact p.Prime] (B₀ B Γ Γ' 𝒢t 𝔓 𝒢 σt σ Mo Mo' V Y Y' : Type) [CommRing B₀] [Algebra ℤ_[p] B₀] [CommRing B]
  [IsLocalRing B] [Algebra ℤ_[p] B] [Group Γ] [Group Γ'] [Group 𝒢t] [Group 𝔓] [Group 𝒢] [Fintype V] [MulAction Γ Y'] [MulAction Γ' Y]
  (π : Γ →* Γ') (s : Γ' →* Γ) (Pt : HeckeMonoidDatum Γ 𝒢t σt) (PG : HeckeMonoidDatum Γ' 𝒢 σ) (ϖ : B₀) (deg : Mo → ℕ) (deg' : Mo' → ℕ) (C : ℕ)
  (𝔞 : MonoidActionMatrices B₀ Pt.Δ Mo ϖ deg C) (𝔟 : MonoidActionMatrices B₀ PG.Δ Mo' ϖ deg' C) (a₀ : σt) (r ρ : ℕ)
  (d : ClassicalityData p B₀ Γ Γ' 𝒢t 𝔓 𝒢 σt σ Mo Mo' V π s Pt PG ϖ 𝔞 𝔟 a₀ r ρ) (f : B₀ →ₐ[ℤ_[p]] B) (U : Ultrafilter ℕ) (R : ℕ → Type)
  [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor B Γ' U R) (𝒜' ℬ' : IntegralDuality.InvariantDownwardFamily Γ Y') (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ' Y) (D k h : ℕ) (v : Bˣ) (Mt : ProfiniteCoefficientModule B Pt.Δ)
  (M : ProfiniteCoefficientModule B PG.Δ), CompleteLocalCoefficient B (f ϖ) → 𝒳.I = maximalIdeal B → (p : B) ∈ 𝒳.I → Infl π s 𝒜' ℬ' 𝒜 ℬ → FinAll 𝒳 PG 𝒜 ℬ D → h < k →
  IsMono 𝔞 (f : B₀ →+* B) Set.univ Mt → IsMono 𝔟 (f : B₀ →+* B) Set.univ M →
  let TP := ((𝒳.inf π).tw Pt Mt).cy 𝒜' ℬ'
  let θ := uX R a₀ - 𝒳.cA σt (f ϖ ^ h * v)
  TP.Bdd U ∧ TP.Top U (D + ρ) ∧
  ∀ (γ : ℕ → Γ') (c : ∀ n, R n) (g : ∀ i, ℕ → (d.Q i).Δ) (ε : Fin r → (V → ℤ) → B₀), CentralAdjointLimitData p Y 𝒳 PG γ c →
    (∀ i n, (g i n : 𝔓) = d.sc (PG.ι (γ n))) → (∀ i, ActsByWeightInLimit 𝔞 U (fun n => d.φ i (g i n)) (d.wt i) (ε i)) →
    (∀ Z : Fin r → Matrix (Fin ρ) (Fin ρ) ℤ_[p], (∀ i, IsUnit (Z i).det ∧ MatrixUltralimit₂ U (fun n => d.Ad i (PG.ι (γ n))) (Z i)) →
      ∃ Ψ : Polynomial ℤ_[p], Ψ.Monic ∧ IsUnit (Ψ.coeff 0) ∧
        ConeCohomologyPowerTorsion U θ (𝒳.cA σt (f ϖ) * ∏ i, ∏ e ∈ weightBox V k, homogenizedCentralPolynomial 𝒳 σt c Ψ (f (ε i e))) TP) ∧
    ∀ ζ : Fin ρ → ℤ_[p]ˣ, (∀ i, MatrixUltralimit₂ U (fun n => d.Ad i (PG.ι (γ n))) (Matrix.diagonal fun l => (ζ l : ℤ_[p]))) →
      ConeIsogenousShift U θ (𝒳.cA σt (f ϖ) * (∏ x ∈ (Finset.univ ×ˢ weightBox V k).erase (d.c₀, 0), centralAnnihilatorProduct 𝒳 σt c ζ (f (ε x.1 x.2)) Finset.univ) *
          centralAnnihilatorProduct 𝒳 σt c ζ (f (ε d.c₀ 0)) (Finset.univ.erase d.I₀)) TP
        (((𝒳.tw PG M).cy 𝒜 ℬ).res (monomialSubstitution₂ 𝒳 (fun a => f (characterToAlgebra B₀ d.χ (d.Pw.t a) * d.χa (d.Pw.t a))) d.m)) d.I₀.card
def AbstractClassicalityOfInputs : Prop := Calc → HS → Coef → CellDecomposition → UnipotentCohomologyGroups → UnipotentCohomologyGeneralLimit → UnipotentTopCohomology → UnipotentBoundedCohomology → MonomialModuleProperties → WtFil → ReindexAndUnramifiedTwist → AbstractClassicality
end T
end Classicality
end
end
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
structure LocalDataAtPrime (p : ℕ) [Fact p.Prime] (O E : Type) [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] : Type 1 where
  V : Type
  [fV : Fintype V]
  K : V → Type
  [fld : ∀ v, Field (K v)]
  [alg : ∀ v, Algebra ℚ_[p] (K v)]
  Ov : ∀ v, ValuationSubring (K v)
  ϖ : ∀ v, (K v)ˣ
  mem : ∀ v, (ϖ v : K v) ∈ Ov v ∧ ((ϖ v)⁻¹ : (K v)ˣ).val ∉ Ov v
  fac : ∀ v (x : (K v)ˣ), ∃ (k : ℤ) (u : (K v)ˣ), u.val ∈ Ov v ∧ (u⁻¹).val ∈ Ov v ∧ x = ϖ v ^ k * u
  d : V → ℕ
  bs : ∀ v, Module.Basis (Fin (d v)) ℚ_[p] (K v)
  int : ∀ v x, x ∈ Ov v ↔ ∀ i, ‖(bs v).repr x i‖ ≤ 1
  Emb : Type
  [fE : Fintype Emb]
  pl : Emb → V
  τ : ∀ e, K (pl e) →ₐ[ℚ_[p]] E
  τint : ∀ e, ∀ x ∈ Ov (pl e), τ e x ∈ (algebraMap O E).range
  τϖ : ∀ e (y : O), algebraMap O E y = τ e (ϖ (pl e)) → ¬ IsUnit y
  nrm : ∀ v (x : ∀ v, K v), algebraMap ℚ_[p] E (Algebra.norm ℚ_[p] (x v)) = ∏ e ∈ Finset.univ.filter (pl · = v), τ e (x (pl e))
attribute [instance] LocalDataAtPrime.fV LocalDataAtPrime.fld LocalDataAtPrime.alg LocalDataAtPrime.fE
section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)
abbrev LocalDataAtPrime.dbl : LocalDataAtPrime p O E where
  V := L.V × Bool
  K v := L.K v.1
  Ov v := L.Ov v.1
  ϖ v := L.ϖ v.1
  mem v := L.mem v.1
  fac v := L.fac v.1
  d v := L.d v.1
  bs v := L.bs v.1
  int v := L.int v.1
  Emb := L.Emb × Bool
  pl e := (L.pl e.1, e.2)
  τ e := L.τ e.1
  τint e := L.τint e.1
  τϖ e := L.τϖ e.1
  nrm v x := by
    obtain ⟨v, b⟩ := v
    refine (L.nrm v fun u => x (u, b)).trans ?_
    rw [Finset.prod_filter, Finset.prod_filter, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun e _ => ?_
    cases b <;> simp [Fintype.prod_bool]
abbrev LocalDataAtPrime.G (N : ℕ) : Type := ∀ v, GL (Fin N) (L.K v)
variable (N : ℕ)
def LocalDataAtPrime.SemilocalIwahoriSubgroup : Subgroup (L.G N) := Subgroup.closure {g | ∀ v i j, (g v).val i j ∈ L.Ov v ∧ (g v)⁻¹.val i j ∈ L.Ov v ∧
  (j < i → (g v).val i j * ((L.ϖ v)⁻¹ : (L.K v)ˣ) ∈ L.Ov v)}
variable {N} in
def LocalDataAtPrime.tor (a : L.V → Fin N → ℤ) : L.G N := fun v =>
  ⟨Matrix.diagonal fun i => (L.ϖ v ^ a v i : (L.K v)ˣ), Matrix.diagonal fun i => (L.ϖ v ^ (-a v i) : (L.K v)ˣ),
    by rw [Matrix.diagonal_mul_diagonal]; simp [← Units.val_mul, ← zpow_add, ← Matrix.diagonal_one, -Units.val_zpow_eq_zpow_val], by rw [Matrix.diagonal_mul_diagonal]; simp [← Units.val_mul, ← zpow_add, ← Matrix.diagonal_one, -Units.val_zpow_eq_zpow_val]⟩
def LocalDataAtPrime.Tp : Submonoid (L.G N) := Submonoid.closure {t | ∃ a, (∀ v, Antitone (a v)) ∧ t = L.tor a}
def LocalDataAtPrime.IwahoriDominantMonoid : Submonoid (L.G N) := (L.SemilocalIwahoriSubgroup N).toSubmonoid ⊔ L.Tp N
abbrev LocalDataAtPrime.Var : Type := L.Emb × {x : Fin N × Fin N // x.1 < x.2}
abbrev LocalDataAtPrime.MonomialExponent : Type := L.Var N →₀ ℕ
variable {L N}
def LocalDataAtPrime.deg (j : L.MonomialExponent N) : ℕ := j.sum fun x k => k * (x.2.1.2.val - x.2.1.1.val)
def upperUnipotentMatrix {S : Type} [CommRing S] (y : {x : Fin N × Fin N // x.1 < x.2} → S) : Matrix (Fin N) (Fin N) S :=
  Matrix.of fun i j => if h : i < j then y ⟨(i, j), h⟩ else if i = j then 1 else 0
def LocalDataAtPrime.Dec (δ : L.G N) (y y' : L.Var N → O) (u : L.Emb → Fin N → Oˣ) : Prop := ∀ e, ∃ (b : Matrix (Fin N) (Fin N) E) (k : Fin N → ℤ),
  (∀ i j, i < j → b i j = 0) ∧ (∀ i, b i i = L.τ e (L.ϖ (L.pl e) : L.K (L.pl e)) ^ k i * algebraMap O E (u e i)) ∧
    (δ (L.pl e)).val.map (L.τ e) * (upperUnipotentMatrix fun x => y (e, x)).map (algebraMap O E) = (upperUnipotentMatrix fun x => y' (e, x)).map (algebraMap O E) * b
def LocalDataAtPrime.Pts {Δ : Submonoid (L.G N)} {ϖ : O} {C : ℕ} (β η : L.Emb → Fin N → ℤ)
    (𝔞 : MonoidActionMatrices (PowerSeries O) Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C) : Prop :=
  ∀ (δ : Δ) (y : L.Var N → O), ∃ y' u, LocalDataAtPrime.Dec (δ : L.G N) y y' u ∧ ∀ (ev : PowerSeries O →ₐ[O] O) (r : ℕ), ev PowerSeries.X = p * r →
    ∀ (j : L.MonomialExponent N) (R : ℕ) (S : Finset (L.MonomialExponent N)), (∀ l, LocalDataAtPrime.deg l ≤ LocalDataAtPrime.deg j + C * R → l ∈ S) →
      ϖ ^ R ∣ ∑ l ∈ S, ev (𝔞.a δ j l) * (l.prod fun x k => y x ^ k) -
        ((∏ e, ∏ i, u e i ^ (β e i + p * r * η e i) : Oˣ) : O) * j.prod fun x k => y' x ^ k
def InterpolatesPowers (p : ℕ) (κ : PowerSeries O) (x z : O) : Prop :=
  ∀ (ev : PowerSeries O →ₐ[O] O) (r : ℕ), ev PowerSeries.X = p * r → ev κ = x * z ^ (p * r)
end
structure CoefficientRingConditions (p : ℕ) [Fact p.Prime] (O E : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E] [Algebra O E]
    [Algebra ℚ_[p] E] [Algebra ℤ_[p] O] (ϖ : O) : Prop where
  frac : IsFractionRing O E
  cpl : IsAdicComplete (maximalIdeal O) O
  fin : Finite (ResidueField O)
  irr : Irreducible ϖ
  cmp : ∀ x : ℤ_[p], algebraMap O E (algebraMap ℤ_[p] O x) = algebraMap ℚ_[p] E x
  pm : (p : O) ∈ maximalIdeal O
section sieg
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E) (m : ℕ)
def posB (m : ℕ) (b : Bool) (i : Fin m) : Fin (2 * m) := if b then ⟨m + i, by omega⟩ else ⟨i, by omega⟩
def LocalDataAtPrime.Par : Subgroup (L.G (2 * m)) := Subgroup.closure {g | ∀ v i j, (g v).val (posB m true i) (posB m false j) = 0}
variable {L m}
def IsPr (pr : L.Par m →* L.dbl.G m) : Prop := ∀ g v i j, (pr g v).val i j = (g.1 v.1).val (posB m v.2 i) (posB m v.2 j)
def IsSc (sc : L.dbl.G m →* L.Par m) : Prop := ∀ g v b b' i j,
  ((sc g).1 v).val (posB m b i) (posB m b' j) = if b = b' then (g (v, b)).val i j else 0
def KernelSpansUnipotentBlocks {Γ Γ' : Type} [Group Γ] [Group Γ'] (π : Γ →* Γ') (ι : Γ →* L.Par m) (ρ : ℕ) : Prop :=
  ∃ (e : Multiplicative (Fin ρ → ℚ) →* Γ) (B : (Fin ρ → ℚ_[p]) ≃ₗ[ℚ_[p]] ∀ v, Matrix (Fin m) (Fin m) (L.K v)), e.range = π.ker ∧
    ∀ x v i j, ((ι (e (Multiplicative.ofAdd x))).1 v).val (posB m false i) (posB m true j) = B (fun i => (x i : ℚ_[p])) v i j
def cellBlockPosition (m : ℕ) (o b : Bool) (i : Fin m) : Fin (2 * m) := posB m (if o then b else !b) i
def wtG (o : L.V → Bool) (β : L.Emb → Fin (2 * m) → ℤ) (sh : ℤ) : L.dbl.Emb → Fin m → ℤ := fun e i =>
  β e.1 (cellBlockPosition m (o (L.pl e.1)) e.2 i) + if o (L.pl e.1) then (if e.2 then sh else -sh) else 0
end sieg
def ScLim {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E} {m : ℕ}
    (U : Ultrafilter ℕ) (g : ℕ → L.dbl.G m) (z : ∀ v : L.dbl.V, (L.dbl.K v)ˣ) : Prop :=
  ∃ x : ℕ → ∀ v : L.dbl.V, L.dbl.K v, (∀ n v, (g n v).val = Matrix.scalar _ (x n v)) ∧
    ∀ k : ℕ, ∀ᶠ n in (U : Filter ℕ), ∀ v, (x n v - z v) * ((L.dbl.ϖ v)⁻¹ ^ k : (L.dbl.K v)ˣ) ∈ L.dbl.Ov v
structure CeS {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E) (m ρ : ℕ)
    {Γ Γ' σt σ : Type} [Group Γ] [Group Γ'] (π : Γ →* Γ') (s : Γ' →* Γ) (ιP : Γ →* L.Par m) (Pt : HeckeMonoidDatum Γ (L.G (2 * m)) σt)
    (PG : HeckeMonoidDatum Γ' (L.dbl.G m) σ) (ex : σt → L.V → Fin (2 * m) → ℤ) (a₀ : σt) (o : L.V → Bool) (mm : σt → σ →₀ ℕ) : Prop where
  mpos : 0 < m
  sec : ∀ g, π (s g) = g
  iot : Pt.ι = (L.Par m).subtype.comp ιP
  blk : ∀ γ v i j, (PG.ι (π γ) v).val i j = ((ιP γ).1 v.1).val (posB m v.2 i) (posB m v.2 j)
  lev : ∀ γ v i j, ((ιP (s γ)).1 v).val (posB m false i) (posB m true j) = 0
  injU : ∀ γ ∈ π.ker, ιP γ = 1 → γ = 1
  lat : KernelSpansUnipotentBlocks π ιP ρ
  kt : Pt.K = L.SemilocalIwahoriSubgroup (2 * m) ∧ Pt.Δ = L.IwahoriDominantMonoid (2 * m)
  kg : PG.K = L.dbl.SemilocalIwahoriSubgroup m ∧ PG.Δ = L.dbl.IwahoriDominantMonoid m
  tt : ∀ a, (Pt.t a : L.G (2 * m)) = L.tor (ex a) ∧ ∀ v, Antitone (ex a v)
  st : ∀ v, StrictAnti (ex a₀ v)
  tg : ∀ b, (PG.t b : L.dbl.G m) ∈ L.dbl.Tp m
  hm : ∀ a, ∃ l : List σ, Multiset.toFinsupp (l : Multiset σ) = mm a ∧
    L.dbl.tor (fun v i => ex a v.1 (cellBlockPosition m (o v.1) v.2 i)) = (l.map fun b => (PG.t b : L.dbl.G m)).prod
def ForallLocalData (Φ : ∀ (p : ℕ) [Fact p.Prime] (O E : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E] [Algebra O E]
    [Algebra ℚ_[p] E] [Algebra ℤ_[p] O], O → LocalDataAtPrime p O E → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (O E : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E] [Algebra O E]
    [Algebra ℚ_[p] E] [Algebra ℤ_[p] O] (ϖ : O) (L : LocalDataAtPrime p O E), CoefficientRingConditions p O E ϖ → Φ p O E ϖ L
namespace T
def ModEx : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => ∀ N : ℕ, ∃ C₀ M₀ : ℕ, 0 < M₀ ∧ ∀ C ≥ C₀, ∀ β η : L.Emb → Fin N → ℤ,
  (∀ e i, (M₀ : ℤ) ∣ η e i) → ∃ 𝔞 : MonoidActionMatrices (PowerSeries O) (L.IwahoriDominantMonoid N) (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C, LocalDataAtPrime.Pts β η 𝔞
def PtsId : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => ∀ (J : Type) [Fintype J] (c : (J →₀ ℕ) → PowerSeries O),
  (∀ R : ℕ, {l | ¬ PowerSeries.C ϖ ^ R ∣ c l}.Finite) →
  (∀ (y : J → O) (ev : PowerSeries O →ₐ[O] O) (r : ℕ), ev PowerSeries.X = p * r → ∀ R : ℕ, ∃ S₀ : Finset (J →₀ ℕ), ∀ S ⊇ S₀,
    ϖ ^ R ∣ ∑ l ∈ S, ev (c l) * l.prod fun x k => y x ^ k) → ∀ l, c l = 0
def LocalIwahoriFactorisation : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => ∀ N : ℕ,
  (∀ g, g ∈ L.SemilocalIwahoriSubgroup N ↔ ∀ v i j, (g v).val i j ∈ L.Ov v ∧ (g v)⁻¹.val i j ∈ L.Ov v ∧
    (j < i → (g v).val i j * ((L.ϖ v)⁻¹ : (L.K v)ˣ) ∈ L.Ov v)) ∧
  (∀ t, t ∈ L.Tp N ↔ ∃ a, (∀ v, Antitone (a v)) ∧ t = L.tor a) ∧
  (∀ g, g ∈ L.IwahoriDominantMonoid N ↔ ∃ k ∈ L.SemilocalIwahoriSubgroup N, ∃ t ∈ L.Tp N, ∃ k' ∈ L.SemilocalIwahoriSubgroup N, g = k * t * k') ∧
  (∃ Kp Km, IwahoriFactorization (L.SemilocalIwahoriSubgroup N) Kp Km (L.Tp N) ∧ ∀ g, g ∈ Kp ↔ g ∈ L.SemilocalIwahoriSubgroup N ∧ ∀ v i j, (j < i → (g v).val i j = 0) ∧ (g v).val i i = 1) ∧
  ∀ (C : ℕ) β η (𝔞 : MonoidActionMatrices (PowerSeries O) (L.IwahoriDominantMonoid N) (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C), LocalDataAtPrime.Pts β η 𝔞 → PtsId →
    ∀ (a : L.V → Fin N → ℤ) (h : L.tor a ∈ L.IwahoriDominantMonoid N), (∀ v, StrictAnti (a v)) →
      (∀ j l, j ≠ l → 𝔞.a ⟨_, h⟩ j l = 0) ∧ ∀ j, PowerSeries.C ϖ ^ LocalDataAtPrime.deg j ∣ 𝔞.a ⟨_, h⟩ j j
def ConcreteClassicalityData : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => ∀ (m ρ : ℕ) (Γ Γ' σt σ : Type) [Group Γ] [Group Γ'] (π : Γ →* Γ') (s : Γ' →* Γ)
  (ιP : Γ →* L.Par m) (Pt : HeckeMonoidDatum Γ (L.G (2 * m)) σt) (PG : HeckeMonoidDatum Γ' (L.dbl.G m) σ) (ex : σt → L.V → Fin (2 * m) → ℤ) (a₀ : σt)
  (o : L.V → Bool) (mm : σt → σ →₀ ℕ) (C : ℕ) (β η : L.Emb → Fin (2 * m) → ℤ)
  (𝔞 : MonoidActionMatrices (PowerSeries O) Pt.Δ (L.MonomialExponent (2 * m)) (PowerSeries.C ϖ) LocalDataAtPrime.deg C)
  (𝔟 : MonoidActionMatrices (PowerSeries O) PG.Δ (L.dbl.MonomialExponent m) (PowerSeries.C ϖ) LocalDataAtPrime.deg C), CeS L m ρ π s ιP Pt PG ex a₀ o mm →
  LocalDataAtPrime.Pts β η 𝔞 → LocalDataAtPrime.Pts (wtG o β m) (wtG o η 0) 𝔟 →
  ∃ (r : ℕ) (d : ClassicalityData p (PowerSeries O) Γ Γ' (L.G (2 * m)) (L.Par m) (L.dbl.G m) σt σ (L.MonomialExponent (2 * m)) (L.dbl.MonomialExponent m) L.Emb π s Pt PG
      (PowerSeries.C ϖ) 𝔞 𝔟 a₀ r ρ) (I : Fin r → L.V → Finset (Fin (2 * m))) (pc : Fin ρ → L.V),
    d.m = mm ∧ Function.Injective I ∧ (∀ c v, (I c v).card = m) ∧ (∀ v, I d.c₀ v = Finset.univ.image (cellBlockPosition m (o v) false)) ∧
    (∀ j e, if o (L.pl e) then d.wt d.c₀ j e ≤ 0 else 0 ≤ d.wt d.c₀ j e) ∧
    (∀ v, (Finset.univ.filter (pc · = v)).card = m ^ 2 * L.d v) ∧ d.I₀ = Finset.univ.filter (fun l => o (pc l)) ∧
    (∀ a, d.χa (d.Pw.t a) = 1 ∧ ∃ k : ℕ, ((d.χ (d.Pw.t a) : ℤ_[p]) : ℚ_[p]) * ∏ v ∈ Finset.univ.filter (fun v => o v),
      Algebra.norm ℚ_[p] (L.ϖ v : L.K v) ^ ((m : ℤ) * ∑ i, (ex a v (posB m false i) - ex a v (posB m true i))) = (p : ℚ_[p]) ^ k) ∧
    ∀ (U : Ultrafilter ℕ) (γ : ℕ → Γ') (z : ∀ v : L.dbl.V, (L.dbl.K v)ˣ) (u : L.dbl.Emb → Oˣ), (∀ n, PG.ι (γ n) ∈ PG.K) →
      ScLim U (fun n => PG.ι (γ n)) z → (∀ e, algebraMap O E (u e) = L.dbl.τ e (z (L.dbl.pl e) : L.dbl.K (L.dbl.pl e))) →
      ∃ (g : ∀ i, ℕ → (d.Q i).Δ) (ε : Fin r → (L.Emb → ℤ) → PowerSeries O), (∀ i n, (g i n : L.Par m) = d.sc (PG.ι (γ n))) ∧
        (∀ i, ActsByWeightInLimit 𝔞 U (fun n => d.φ i (g i n)) (d.wt i) (ε i)) ∧
        (∀ i e, InterpolatesPowers p (ε i e)
          (∏ τ, u (τ, false) ^ (∑ x ∈ I i (L.pl τ), β τ x - e τ) * u (τ, true) ^ (∑ x ∈ (I i (L.pl τ))ᶜ, β τ x + e τ) : Oˣ)
          (∏ τ, u (τ, false) ^ (∑ x ∈ I i (L.pl τ), η τ x) * u (τ, true) ^ (∑ x ∈ (I i (L.pl τ))ᶜ, η τ x) : Oˣ)) ∧
        (∃ Z : Fin r → Matrix (Fin ρ) (Fin ρ) ℤ_[p], ∀ i, IsUnit (Z i).det ∧ MatrixUltralimit₂ U (fun n => d.Ad i (PG.ι (γ n))) (Z i)) ∧
        ∀ ζ : L.V → ℤ_[p]ˣ, (∀ v, (z (v, false)).val = algebraMap ℚ_[p] (L.K v) (ζ v : ℤ_[p]) * (z (v, true)).val) →
          ∀ i, MatrixUltralimit₂ U (fun n => d.Ad i (PG.ι (γ n))) (Matrix.diagonal fun l => (ζ (pc l) : ℤ_[p]))
end T
end Classicality
end
end
section

open ChangeOfWeight IsLocalRing
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E} {N : ℕ}
def IsOut (T : Set L.V) (θ : L.G N ≃* L.G N) : Prop :=
  ∀ g v i j, (θ g v).val i j = if v ∈ T then (g v)⁻¹.val j.rev i.rev else (g v).val i j
def dualWeightOn (T : Set L.V) (β : L.Emb → Fin N → ℤ) : L.Emb → Fin N → ℤ := fun e i => if L.pl e ∈ T then -β e i.rev else β e i
end
namespace T
def DualC : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => ∀ (N : ℕ) (T : Set L.V), ∃ θ : L.G N ≃* L.G N, IsOut T θ ∧
  (∀ g, θ (θ g) = g) ∧ (∀ g, θ g ∈ L.SemilocalIwahoriSubgroup N ↔ g ∈ L.SemilocalIwahoriSubgroup N) ∧ (∀ a, θ (L.tor a) = L.tor fun v i => if v ∈ T then -a v i.rev else a v i) ∧
  ∃ φ : L.IwahoriDominantMonoid N →* L.IwahoriDominantMonoid N, (∀ δ, (φ δ : L.G N) = θ δ) ∧ ∀ (C : ℕ) β η
    (𝔞 𝔟 : MonoidActionMatrices (PowerSeries O) (L.IwahoriDominantMonoid N) (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C) (B : Type) [CommRing B] [IsLocalRing B]
    (f : PowerSeries O →+* B) (M M' : ProfiniteCoefficientModule B (L.IwahoriDominantMonoid N)), CompleteLocalCoefficient B (f (PowerSeries.C ϖ)) → LocalDataAtPrime.Pts β η 𝔞 →
    LocalDataAtPrime.Pts (dualWeightOn T β) (dualWeightOn T η) 𝔟 → IsMono 𝔞 f Set.univ M → IsMono 𝔟 f Set.univ M' → FilteredModuleIsomorphic M' (resP φ M)
end T
end Classicality
end
end
section

open ChangeOfWeight IsLocalRing Filter
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
structure LocalDataIso {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L L' : LocalDataAtPrime p O E) : Type where
  pv : L'.V ≃ L.V
  fk : ∀ v, L.K (pv v) ≃+* L'.K v
  ov : ∀ v x, fk v x ∈ L'.Ov v ↔ x ∈ L.Ov (pv v)
  un : ∀ v, fk v (L.ϖ (pv v) : L.K (pv v)) = L'.ϖ v
  em : L'.Emb ≃ L.Emb
  pl : ∀ e, L.pl (em e) = pv (L'.pl e)
  ta : ∀ e (x : ∀ v, L.K v), L'.τ e (fk _ (x (pv (L'.pl e)))) = L.τ (em e) (x (L.pl (em e)))
namespace T
def TowerTransportAlongIso : Prop := ForallTowerSetting fun A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ => ∀ (𝒢' : Type) [Group 𝒢'] (P' : HeckeMonoidDatum Γ 𝒢' σ) (α : 𝒢' ≃* 𝒢) (φ : P'.Δ →* P.Δ)
  (M : ProfiniteCoefficientModule A P.Δ), (∀ γ, α (P'.ι γ) = P.ι γ) → (∀ g, α g ∈ P.K ↔ g ∈ P'.K) → (∀ δ, (φ δ : 𝒢) = α δ) → (∀ a, φ (P'.t a) = P.t a) →
  (∃ f : StrictTowerHom ((𝒳.tw P' (resP φ M)).cy 𝒜 ℬ) ((𝒳.tw P M).cy 𝒜 ℬ), f.hom.IsEventualQuasiIso U) ∧ ∀ D, FinAll 𝒳 P 𝒜 ℬ D ↔ FinAll 𝒳 P' 𝒜 ℬ D
def OuterAutomorphismModules : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => ∀ (L' : LocalDataAtPrime p O E) (I : LocalDataIso L L') (N : ℕ) (T : Set L'.V),
  ∃ α : L.G N ≃* L'.G N, (∀ g v i j, (α g v).val i j =
      if v ∈ T then I.fk v ((g (I.pv v))⁻¹.val j.rev i.rev) else I.fk v ((g (I.pv v)).val i j)) ∧
    (∀ g, α g ∈ L'.SemilocalIwahoriSubgroup N ↔ g ∈ L.SemilocalIwahoriSubgroup N) ∧ (∀ a, α (L.tor a) = L'.tor fun v i => if v ∈ T then -a (I.pv v) i.rev else a (I.pv v) i) ∧
    ∃ φ : L.IwahoriDominantMonoid N →* L'.IwahoriDominantMonoid N, (∀ δ, (φ δ : L'.G N) = α δ) ∧ Function.Bijective φ ∧ ∀ (C : ℕ) (β η : L.Emb → Fin N → ℤ)
      (𝔞 : MonoidActionMatrices (PowerSeries O) (L.IwahoriDominantMonoid N) (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C)
      (𝔟 : MonoidActionMatrices (PowerSeries O) (L'.IwahoriDominantMonoid N) (L'.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C) (B : Type) [CommRing B] [IsLocalRing B]
      (f : PowerSeries O →+* B) (M : ProfiniteCoefficientModule B (L.IwahoriDominantMonoid N)) (M' : ProfiniteCoefficientModule B (L'.IwahoriDominantMonoid N)), CompleteLocalCoefficient B (f (PowerSeries.C ϖ)) → LocalDataAtPrime.Pts β η 𝔞 →
      LocalDataAtPrime.Pts (dualWeightOn T fun e => β (I.em e)) (dualWeightOn T fun e => η (I.em e)) 𝔟 → IsMono 𝔞 f Set.univ M → IsMono 𝔟 f Set.univ M' →
      FilteredModuleIsomorphic M (resP φ M')
def OutAOf : Prop := DualC → LocalIwahoriFactorisation → PtsId → MonomialModuleProperties → OuterAutomorphismModules
def IwahoriLevelBounds : Prop := ∀ (p : ℕ) [Fact p.Prime] (B₀ B Γ Γ' 𝒢t 𝔓 𝒢 σt σ Mo Mo' V Y Y' : Type) [CommRing B₀] [Algebra ℤ_[p] B₀] [CommRing B]
  [Algebra ℤ_[p] B] [Group Γ] [Group Γ'] [Group 𝒢t] [Group 𝔓] [Group 𝒢] [Fintype V] [MulAction Γ Y'] [MulAction Γ' Y]
  (π : Γ →* Γ') (s : Γ' →* Γ) (Pt : HeckeMonoidDatum Γ 𝒢t σt) (PG : HeckeMonoidDatum Γ' 𝒢 σ) (ϖ : B₀) (deg : Mo → ℕ) (deg' : Mo' → ℕ) (C : ℕ)
  (𝔞 : MonoidActionMatrices B₀ Pt.Δ Mo ϖ deg C) (𝔟 : MonoidActionMatrices B₀ PG.Δ Mo' ϖ deg' C) (a₀ : σt) (r ρ : ℕ)
  (d : ClassicalityData p B₀ Γ Γ' 𝒢t 𝔓 𝒢 σt σ Mo Mo' V π s Pt PG ϖ 𝔞 𝔟 a₀ r ρ) (U : Ultrafilter ℕ) (R : ℕ → Type)
  [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor B Γ' U R) (𝒜' ℬ' : IntegralDuality.InvariantDownwardFamily Γ Y') (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ' Y) (D : ℕ),
  (p : B) ∈ 𝒳.I → Infl π s 𝒜' ℬ' 𝒜 ℬ → FinAll 𝒳 PG 𝒜 ℬ D → FinAll (𝒳.inf π) Pt 𝒜' ℬ' (D + ρ)
def IwahoriLevelBoundsOfInputs : Prop := CellDecomposition → UnipotentBoundedCohomology → IwahoriLevelBounds
end T
end Classicality
end
end
section

open ChangeOfWeight IsLocalRing Filter MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace T
def ConcreteClassicalityStatement : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => ∀ (m ρ : ℕ) (Γ Γ' σt σ : Type) [Group Γ] [Group Γ'] (π : Γ →* Γ') (s : Γ' →* Γ)
  (ιP : Γ →* L.Par m) (Pt : HeckeMonoidDatum Γ (L.G (2 * m)) σt) (PG : HeckeMonoidDatum Γ' (L.dbl.G m) σ) (ex : σt → L.V → Fin (2 * m) → ℤ) (a₀ : σt)
  (o : L.V → Bool) (mm : σt → σ →₀ ℕ) (C : ℕ) (β η : L.Emb → Fin (2 * m) → ℤ)
  (𝔞 : MonoidActionMatrices (PowerSeries O) Pt.Δ (L.MonomialExponent (2 * m)) (PowerSeries.C ϖ) LocalDataAtPrime.deg C)
  (𝔟 : MonoidActionMatrices (PowerSeries O) PG.Δ (L.dbl.MonomialExponent m) (PowerSeries.C ϖ) LocalDataAtPrime.deg C) (k h : ℕ), CeS L m ρ π s ιP Pt PG ex a₀ o mm →
  LocalDataAtPrime.Pts β η 𝔞 → LocalDataAtPrime.Pts (wtG o β m) (wtG o η 0) 𝔟 → h < k →
  (∀ e i j, β e (cellBlockPosition m (o (L.pl e)) false i) + k + m ^ 2 < β e (cellBlockPosition m (o (L.pl e)) true j)) →
  ∃ (ε : σt → ℤ_[p]ˣ) (ζ : L.V → ℤ_[p]ˣ),
    (∀ a, ∃ r : ℕ, ((ε a : ℤ_[p]) : ℚ_[p]) * ∏ v ∈ Finset.univ.filter (fun v => o v),
      Algebra.norm ℚ_[p] (L.ϖ v : L.K v) ^ ((m : ℤ) * ∑ i, (ex a v (posB m false i) - ex a v (posB m true i))) = (p : ℚ_[p]) ^ r) ∧
    (∀ v, (p : ℤ_[p]) ∣ (ζ v : ℤ_[p]) - 1) ∧ ρ = m ^ 2 * ∑ v, L.d v ∧
  ∀ (B : Type) [CommRing B] [IsLocalRing B] [Algebra ℤ_[p] B] (f : PowerSeries O →ₐ[ℤ_[p]] B) (U : Ultrafilter ℕ) (R : ℕ → Type)
    [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor B Γ' U R) (u : Bˣ) (Mt : ProfiniteCoefficientModule B Pt.Δ) (M : ProfiniteCoefficientModule B PG.Δ), CompleteLocalCoefficient B (f (PowerSeries.C ϖ)) →
    𝒳.I = maximalIdeal B → IsMono 𝔞 (f : PowerSeries O →+* B) Set.univ Mt → IsMono 𝔟 (f : PowerSeries O →+* B) Set.univ M →
    let θ := uX R a₀ - 𝒳.cA σt (f (PowerSeries.C ϖ) ^ h * u)
    let ρw := monomialSubstitution₂ 𝒳 (fun a => algebraMap ℤ_[p] B (ε a)) mm
    (∀ (Y Y' : Type) [MulAction Γ Y'] [MulAction Γ' Y] (𝒜' ℬ' : IntegralDuality.InvariantDownwardFamily Γ Y') (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ' Y) (D : ℕ), Infl π s 𝒜' ℬ' 𝒜 ℬ →
      FinAll 𝒳 PG 𝒜 ℬ D → FinAll (𝒳.inf π) Pt 𝒜' ℬ' (D + ρ)) ∧
    ∀ (γ : ℕ → Γ') (c : ∀ n, R n) (z : ∀ v : L.dbl.V, (L.dbl.K v)ˣ),
      (∀ v, (z (v, false)).val = algebraMap ℚ_[p] (L.K v) (ζ v : ℤ_[p]) ∧ z (v, true) = 1) → ScLim U (fun n => PG.ι (γ n)) z →
      ∃ b : ∀ n, R n,
        (∀ (Y Y' : Type) [MulAction Γ Y'] [MulAction Γ' Y] (𝒜' ℬ' : IntegralDuality.InvariantDownwardFamily Γ Y') (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ' Y) (D : ℕ), Infl π s 𝒜' ℬ' 𝒜 ℬ →
          FinAll 𝒳 PG 𝒜 ℬ D → CentralAdjointLimitData p Y 𝒳 PG γ c →
          ConeIsogenousShift U θ (cR σt b) (((𝒳.inf π).tw Pt Mt).cy 𝒜' ℬ') (((𝒳.tw PG M).cy 𝒜 ℬ).res ρw)
            (m ^ 2 * ∑ v ∈ Finset.univ.filter (fun v => o v), L.d v)) ∧
        ∀ (Y : Type) [MulAction Γ' Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ' Y) (θ' : ∀ n, MvPolynomial σ (R n)) (z' : Ideal (∀ n, MvPolynomial σ (R n))) (q : ℕ),
          CentralAdjointLimitData p Y 𝒳 PG γ c → z'.IsPrime → 𝒳.cA σ (f PowerSeries.X) ∈ z' → (p : ∀ n, MvPolynomial σ (R n)) ∉ z' →
          ¬ ZeroAt z' ((((𝒳.tw PG M).cy 𝒜 ℬ).cone θ').L U q) → cR σ b ∉ z'
def ConcreteClassicalityOfInputs : Prop := AbstractClassicality → ConcreteClassicalityData → IwahoriLevelBounds → MonomialModuleProperties → TwLaw → ConcreteClassicalityStatement
end T
end Classicality
end
end

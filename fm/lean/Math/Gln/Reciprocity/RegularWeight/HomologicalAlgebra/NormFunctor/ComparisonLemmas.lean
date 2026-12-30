import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.FunctionSpaces
section

open Classicality CategoryTheory
open NormFunctor (GQ MaximalCompactAtQ HyperspecialFactorData)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor.InjectiveEmbeddingTransfer

section trans
variable {V V' W : Type} [AddCommGroup V] [AddCommGroup V'] [AddCommGroup W]
def trans (e : V →+ W) (e' : V' →+ W) (h' : Function.Injective e') (h : ∀ x, ∃ y, e' y = e x) : V →+ V' where
  toFun x := (h x).choose
  map_zero' := h' (by rw [(h 0).choose_spec, map_zero, map_zero])
  map_add' x y := h' (by rw [map_add e', (h x).choose_spec, (h y).choose_spec, (h (x + y)).choose_spec, map_add])
theorem trans_spec (e : V →+ W) (e' : V' →+ W) (h' : Function.Injective e') (h : ∀ x, ∃ y, e' y = e x) (x : V) :
    e' (trans e e' h' h x) = e x := (h x).choose_spec
end trans

section gc
variable {A R Γ : Type} [CommRing A] [CommRing R] [Group Γ] {C G : ModuleCat.{0} A ⥤ Rep.{0} R Γ} {I : Ideal R}
theorem gcEq (hG : G = C ⋙ idealQuotientRepFunctor I) {X : ModuleCat.{0} A} (e : ((C.obj X).V ⧸ (I • ⊤ : Submodule R (C.obj X).V)) = (G.obj X).V)
    (x y : (C.obj X).V) : cast e (Submodule.Quotient.mk x) = cast e (Submodule.Quotient.mk y) ↔
      x - y ∈ (I • ⊤ : Submodule R (C.obj X).V) := by
  subst hG; exact Submodule.Quotient.eq _
theorem gcAdd (hG : G = C ⋙ idealQuotientRepFunctor I) {X : ModuleCat.{0} A} (e : ((C.obj X).V ⧸ (I • ⊤ : Submodule R (C.obj X).V)) = (G.obj X).V)
    (x y : (C.obj X).V) : cast e (Submodule.Quotient.mk (x + y)) = cast e (Submodule.Quotient.mk x) + cast e (Submodule.Quotient.mk y) := by
  subst hG; rfl
theorem gcSmul (hG : G = C ⋙ idealQuotientRepFunctor I) {X : ModuleCat.{0} A} (e : ((C.obj X).V ⧸ (I • ⊤ : Submodule R (C.obj X).V)) = (G.obj X).V)
    (r : R) (x : (C.obj X).V) : cast e (Submodule.Quotient.mk (r • x)) = r • cast e (Submodule.Quotient.mk x) := by
  subst hG; rfl
theorem gcSurj (hG : G = C ⋙ idealQuotientRepFunctor I) {X : ModuleCat.{0} A} (e : ((C.obj X).V ⧸ (I • ⊤ : Submodule R (C.obj X).V)) = (G.obj X).V)
    (v : (G.obj X).V) : ∃ x, cast e (Submodule.Quotient.mk x) = v := by
  subst hG
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective (I • ⊤ : Submodule R (C.obj X).V) v
  exact ⟨x, hx⟩
theorem gcMap (hG : G = C ⋙ idealQuotientRepFunctor I) {X Y : ModuleCat.{0} A} (f : X ⟶ Y)
    (e : ((C.obj X).V ⧸ (I • ⊤ : Submodule R (C.obj X).V)) = (G.obj X).V)
    (e' : ((C.obj Y).V ⧸ (I • ⊤ : Submodule R (C.obj Y).V)) = (G.obj Y).V) (x : (C.obj X).V) :
    (G.map f).hom (cast e (Submodule.Quotient.mk x)) = cast e' (Submodule.Quotient.mk ((C.map f).hom x)) := by
  subst hG; rfl
theorem gcRho (hG : G = C ⋙ idealQuotientRepFunctor I) {X : ModuleCat.{0} A} (e : ((C.obj X).V ⧸ (I • ⊤ : Submodule R (C.obj X).V)) = (G.obj X).V)
    (γ : Γ) (x : (C.obj X).V) : (G.obj X).ρ γ (cast e (Submodule.Quotient.mk x)) = cast e (Submodule.Quotient.mk ((C.obj X).ρ γ x)) := by
  subst hG; rfl
end gc

section cls
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
  {𝒬 : GlobalLevelData Λ m ℋ} {A Γ : Type} [CommRing A] [Group Γ] {J : Ideal A} {𝒞 ℰ : PrimeToPFunctor A Γ U (𝒬.R J)} {M : ℕ → ℕ}
  {P : ∀ n, PlaceRankIndex q m → 𝒬.R J n} (hE : IsElim 𝒞 ℰ M (𝒬.δ J) P)
theorem clsEq (n : ℕ) (X : ModuleCat.{0} A) (x y) : eliminationClass hE n X x = eliminationClass hE n X y ↔
    x - y ∈ (diamondEliminationIdeal (𝒬.δ J n) (P n) • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V) := gcEq (hE.F n) _ x y
theorem clsAdd (n : ℕ) (X : ModuleCat.{0} A) (x y) : eliminationClass hE n X (x + y) = eliminationClass hE n X x + eliminationClass hE n X y :=
  gcAdd (hE.F n) _ x y
theorem clsSmul (n : ℕ) (X : ModuleCat.{0} A) (r : 𝒬.R J n) (x) : eliminationClass hE n X (r • x) = r • eliminationClass hE n X x :=
  gcSmul (hE.F n) _ r x
theorem clsSurj (n : ℕ) (X : ModuleCat.{0} A) (v : ((ℰ.F n).obj X).V) : ∃ x, eliminationClass hE n X x = v := gcSurj (hE.F n) _ v
theorem clsMap (n : ℕ) {X Y : ModuleCat.{0} A} (f : X ⟶ Y) (x) : ((ℰ.F n).map f).hom (eliminationClass hE n X x) = eliminationClass hE n Y (((𝒞.F n).map f).hom x) :=
  gcMap (hE.F n) f _ _ x
theorem clsRho (n : ℕ) (X : ModuleCat.{0} A) (γ : Γ) (x) : ((ℰ.F n).obj X).ρ γ (eliminationClass hE n X x) = eliminationClass hE n X (((𝒞.F n).obj X).ρ γ x) :=
  gcRho (hE.F n) _ γ x
end cls

section dc
variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)}
  {𝒢 : Type} [Group 𝒢] {K : Subgroup 𝒢} (D : HyperspecialFactorData w m 𝒢 K) {Z V : Type} [MulAction 𝒢 Z] [AddCommMonoid V]

theorem mem_lev {J : Subgroup (GQ w m)} {k : 𝒢} : k ∈ D.lev J ↔ k ∈ K ∧ D.p k ∈ J := Iff.rfl

theorem double_coset_sum_invariant (J : Subgroup (GQ w m)) (hJ : J ≤ MaximalCompactAtQ w m) (g : GQ w m) (Y : Multiset 𝒢) (hY : D.IsDoubleCosetList J g Y) (f : Z → V)
    (hf : ∀ k ∈ D.lev J, ∀ z, f (k • z) = f z) : ∀ k ∈ D.lev J, ∀ z,
      (Y.map fun h => f (h⁻¹ • k • z)).sum = (Y.map fun h => f (h⁻¹ • z)).sum := by
  intro k hk z
  obtain ⟨Zs, rfl, hZ1, hZ2⟩ := hY
  obtain ⟨hkK, hc⟩ := (mem_lev D).1 hk
  set c := D.p k with hcdef
  have uq : ∀ x, (∃ a ∈ J, ∃ b ∈ J, x = a * g * b) → ∃! y, y ∈ Zs ∧ y⁻¹ * x ∈ J := by
    rintro x ⟨a, ha, b, hb, rfl⟩
    obtain ⟨y, ⟨hy, hy'⟩, hu⟩ := hZ2 a ha
    refine ⟨y, ⟨hy, ?_⟩, fun y' h => hu y' ⟨h.1, ?_⟩⟩
    · have := J.mul_mem hy' hb; simpa [mul_assoc] using this
    · have := J.mul_mem h.2 (J.inv_mem hb); simpa [mul_assoc] using this
  have hdc : ∀ y ∈ Zs, ∀ d ∈ J, ∃ a ∈ J, ∃ b ∈ J, d * y = a * g * b := fun y hy d hd => by
    obtain ⟨a, ha, b, hb, rfl⟩ := hZ1 y hy
    exact ⟨d * a, J.mul_mem hd ha, b, hb, by simp [mul_assoc]⟩
  choose! φ hφ using fun y hy => (uq (c⁻¹ * y) (hdc y hy _ (J.inv_mem hc))).exists
  rw [Multiset.map_map, Multiset.map_map]
  show ∑ y ∈ Zs, f ((D.j y)⁻¹ • k • z) = ∑ y ∈ Zs, f ((D.j y)⁻¹ • z)
  refine Finset.sum_nbij φ (fun y hy => (hφ y hy).1) ?_ ?_ ?_
  · intro y1 hy1 y2 hy2 he
    have h1 := (hφ y1 hy1).2
    have h2 := (hφ y2 hy2).2
    rw [he] at h1
    have h3 : y2⁻¹ * y1 ∈ J := by
      have := J.mul_mem (J.inv_mem h2) h1; simpa [mul_assoc] using this
    have h0 : y1 ∈ Zs ∧ y1⁻¹ * y1 ∈ J := ⟨hy1, by simp [J.one_mem]⟩
    have := (uq y1 (by obtain ⟨a, ha, b, hb, e⟩ := hZ1 y1 hy1; exact ⟨a, ha, b, hb, e⟩)).unique h0 ⟨hy2, h3⟩
    exact this
  · intro y' hy'
    obtain ⟨y, ⟨hy, hyy⟩, -⟩ := uq (c * y') (hdc y' hy' c hc)
    refine ⟨y, hy, ?_⟩
    have e1 : y'⁻¹ * (c⁻¹ * y) ∈ J := by
      have := J.inv_mem hyy; simpa [mul_assoc] using this
    exact (uq (c⁻¹ * y) (hdc y hy _ (J.inv_mem hc))).unique (hφ y hy) ⟨hy', e1⟩
  · intro y hy
    have hκ := (hφ y hy).2
    set κ := (φ y)⁻¹ * (c⁻¹ * y) with hκdef
    set k₀ := (D.j c)⁻¹ * k with hk₀
    have hjc : D.j c ∈ K := D.jK c (hJ hc)
    have hp0 : D.p k₀ = 1 := by rw [hk₀, map_mul, map_inv, D.pj]; exact inv_mul_cancel _
    have hk0 : k₀ ∈ D.lev J := (mem_lev D).2 ⟨K.mul_mem (K.inv_mem hjc) hkK, by rw [hp0]; exact J.one_mem⟩
    have hkκ : D.j κ⁻¹ ∈ D.lev J := (mem_lev D).2 ⟨D.jK _ (hJ (J.inv_mem hκ)), by rw [D.pj]; exact J.inv_mem hκ⟩
    have e2 : y⁻¹ * c = κ⁻¹ * (φ y)⁻¹ := by rw [hκdef]; simp [mul_assoc]
    have e3 : (D.j y)⁻¹ * k = k₀ * (D.j κ⁻¹ * (D.j (φ y))⁻¹) := by
      have e4 : D.j κ⁻¹ * (D.j (φ y))⁻¹ = D.j (y⁻¹ * c) := by rw [e2, map_mul, map_inv, map_inv]
      rw [e4, (D.cm k₀ _ hp0).eq, map_mul, map_inv, hk₀, mul_assoc, mul_inv_cancel_left]
    rw [smul_smul, e3, mul_smul, hf k₀ hk0, mul_smul, hf _ hkκ]
end dc

section deq
variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : ℕ → Fin q → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)}
  {𝒢 : Type} [Group 𝒢]
theorem dEq {K K' : Subgroup 𝒢} (D : ∀ n, HyperspecialFactorData (w n) m 𝒢 K) (D' : ∀ n, HyperspecialFactorData (w n) m 𝒢 K') (hK : K' = K) (h : HEq D' D)
    (n : ℕ) : (D' n).j = (D n).j ∧ (∀ J, (D' n).lev J = (D n).lev J) ∧ ∀ J g Y, (D' n).IsDoubleCosetList J g Y ↔ (D n).IsDoubleCosetList J g Y := by
  subst hK; obtain rfl := eq_of_heq h; exact ⟨rfl, fun _ => rfl, fun _ _ _ => Iff.rfl⟩
end deq
end NormFunctor.InjectiveEmbeddingTransfer
end
end
section

open Classicality
open scoped Classical

noncomputable section
namespace NormFunctor.DiamondLaurentRingMaps
variable {q m M : ℕ} {T T' O : Type} [CommRing T] [CommRing T'] [CommRing O]

def diamondLaurentMap (f : T →+* T') : LevelLaurentRing T q m M →+* LevelLaurentRing T' q m M := AddMonoidAlgebra.mapRingHom _ f

theorem diamondLaurentMap_dlL (f : T →+* T') (z : PlaceRankIndex q m) : diamondLaurentMap f (laurentDeltaUnit T q m M z : LevelLaurentRing T q m M) = laurentDeltaUnit T' q m M z := by
  show AddMonoidAlgebra.mapRingHom _ f (AddMonoidAlgebra.single _ 1) = AddMonoidAlgebra.single _ 1
  rw [AddMonoidAlgebra.mapRingHom_single, map_one]

theorem diamondLaurentMap_t (f : T →+* T') (z : PlaceRankIndex q m) : diamondLaurentMap f (levelLaurentUnit T q m M z : LevelLaurentRing T q m M) = levelLaurentUnit T' q m M z := by
  show AddMonoidAlgebra.mapRingHom _ f (AddMonoidAlgebra.single _ 1) = AddMonoidAlgebra.single _ 1
  rw [AddMonoidAlgebra.mapRingHom_single, map_one]

theorem diamondLaurentMap_alg (f : T →+* T') (c : T) : diamondLaurentMap f (algebraMap T (LevelLaurentRing T q m M) c) = algebraMap T' (LevelLaurentRing T' q m M) (f c) := by
  show AddMonoidAlgebra.mapRingHom _ f (AddMonoidAlgebra.single 0 c) = AddMonoidAlgebra.single 0 (f c)
  rw [AddMonoidAlgebra.mapRingHom_single]

def laurentToDiamondLaurent (s : O →+* T) : LaurentRingAtQ O q m →+* LevelLaurentRing T q m M :=
  AddMonoidAlgebra.liftNCRingHom ((algebraMap T (LevelLaurentRing T q m M)).comp s) ((Units.coeHom _).comp
    { toFun := fun e : Multiplicative (PlaceRankIndex q m → ℤ) => ∏ z, levelLaurentUnit T q m M z ^ Multiplicative.toAdd e z, map_one' := by simp
      map_mul' := fun x y => by simp [zpow_add, Finset.prod_mul_distrib] }) fun _ _ => Commute.all _ _

theorem laurentToDiamondLaurent_single (s : O →+* T) (e : PlaceRankIndex q m → ℤ) (o : O) :
    laurentToDiamondLaurent (M := M) s (AddMonoidAlgebra.single e o) =
      algebraMap T (LevelLaurentRing T q m M) (s o) * ((∏ z, levelLaurentUnit T q m M z ^ e z : (LevelLaurentRing T q m M)ˣ) : LevelLaurentRing T q m M) :=
  AddMonoidAlgebra.liftNC_single _ _ _ _

def diamondLaurentCombination {h : ℕ} (s : O →+* T) (η : Fin h → T) (c : PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m) (z : PlaceRankIndex q m) : LevelLaurentRing T q m M :=
  ∑ a, algebraMap T (LevelLaurentRing T q m M) (η a) * laurentToDiamondLaurent s (c z a)

theorem diamondLaurentMap_laurent (f : T →+* T') (s : O →+* T) (x : LaurentRingAtQ O q m) : diamondLaurentMap (M := M) f (laurentToDiamondLaurent s x) = laurentToDiamondLaurent (f.comp s) x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | single e o =>
    rw [laurentToDiamondLaurent_single, laurentToDiamondLaurent_single, map_mul, diamondLaurentMap_alg]
    congr 1
    have h1 : ∀ z, Units.map (diamondLaurentMap (M := M) f).toMonoidHom (levelLaurentUnit T q m M z) = levelLaurentUnit T' q m M z := fun z => Units.ext (diamondLaurentMap_t f z)
    show ((Units.map (diamondLaurentMap (M := M) f).toMonoidHom (∏ z, levelLaurentUnit T q m M z ^ e z) : (LevelLaurentRing T' q m M)ˣ) : LevelLaurentRing T' q m M) = _
    simp only [map_prod, map_zpow, h1]

theorem diamondLaurentMap_fam {h : ℕ} (f : T →+* T') (s : O →+* T) (η : Fin h → T) (c : PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m) (z : PlaceRankIndex q m) :
    diamondLaurentMap (M := M) f (diamondLaurentCombination s η c z) = diamondLaurentCombination (f.comp s) (f ∘ η) c z := by
  simp only [diamondLaurentCombination, map_sum, map_mul, diamondLaurentMap_alg, diamondLaurentMap_laurent, Function.comp_apply]

theorem laurentToDiamondLaurent_smul (s : O →+* T) (w : NormFunctor.WQ q m) (x : LaurentRingAtQ O q m) :
    laurentToDiamondLaurent (M := M) s (AddMonoidAlgebra.mapDomain (fun e y => e (w⁻¹ • y)) x) = w • laurentToDiamondLaurent s x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [AddMonoidAlgebra.mapDomain_add, map_add, map_add, smul_add, hx, hy]
  | single e o =>
    have hA : w • algebraMap T (LevelLaurentRing T q m M) (s o) = algebraMap T (LevelLaurentRing T q m M) (s o) := NormFunctor.DiamondLaurentRing.smul_alg (NormFunctor.WQ q m) w _
    rw [AddMonoidAlgebra.mapDomain_single, laurentToDiamondLaurent_single, laurentToDiamondLaurent_single, smul_mul', hA]
    congr 1
    have h1 : ∀ z, Units.map (MulSemiringAction.toRingHom (NormFunctor.WQ q m) (LevelLaurentRing T q m M) w).toMonoidHom (levelLaurentUnit T q m M z) =
        levelLaurentUnit T q m M (w • z) := fun z => Units.ext (NormFunctor.DiamondLaurentRing.smul_t (NormFunctor.WQ q m) w z)
    show _ = ((Units.map (MulSemiringAction.toRingHom (NormFunctor.WQ q m) (LevelLaurentRing T q m M) w).toMonoidHom
      (∏ z, levelLaurentUnit T q m M z ^ e z) : (LevelLaurentRing T q m M)ˣ) : LevelLaurentRing T q m M)
    rw [map_prod, ← Equiv.prod_comp (MulAction.toPerm w)]
    simp only [map_zpow, h1, MulAction.toPerm_apply, inv_smul_smul]

theorem fam_smul {h : ℕ} (s : O →+* T) (η : Fin h → T) (c : PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m)
    (hc : ∀ (w : NormFunctor.WQ q m) z a, c (w • z) a = AddMonoidAlgebra.mapDomain (fun e y => e (w⁻¹ • y)) (c z a))
    (w : NormFunctor.WQ q m) (z : PlaceRankIndex q m) : w • diamondLaurentCombination (M := M) s η c z = diamondLaurentCombination s η c (w • z) := by
  unfold diamondLaurentCombination
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hA : w • algebraMap T (LevelLaurentRing T q m M) (η a) = algebraMap T (LevelLaurentRing T q m M) (η a) := NormFunctor.DiamondLaurentRing.smul_alg (NormFunctor.WQ q m) w _
  rw [smul_mul', hA, hc, laurentToDiamondLaurent_smul]

end NormFunctor.DiamondLaurentRingMaps

end
end
section

open Classicality

noncomputable section
namespace NormFunctor.IntertwiningSubring
variable {q m M : ℕ} {T R V V₀ : Type} [CommRing T] [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup V₀]
  [Module (LevelLaurentRing T q m M) V₀] (β : LevelLaurentRing T q m M →+* R) (Ψ : V →+ V₀)

def intertwinedSubring₃ : Subring (LevelLaurentRing T q m M) where
  carrier := {r | ∀ x, Ψ (β r • x) = r • Ψ x}
  mul_mem' {a b} ha hb x := by
    show Ψ (β (a * b) • x) = (a * b) • Ψ x
    rw [map_mul, mul_smul, ha, hb, mul_smul]
  one_mem' x := by simp
  add_mem' {a b} ha hb x := by
    show Ψ (β (a + b) • x) = (a + b) • Ψ x
    rw [map_add, add_smul, map_add, ha, hb, add_smul]
  zero_mem' x := by simp
  neg_mem' {a} ha x := by
    show Ψ (β (-a) • x) = (-a) • Ψ x
    rw [map_neg, neg_smul, map_neg, ha, neg_smul]

variable {β Ψ}

theorem mem_intertwinedSubring {r : LevelLaurentRing T q m M} : r ∈ intertwinedSubring₃ β Ψ ↔ ∀ x, Ψ (β r • x) = r • Ψ x := Iff.rfl

theorem inv_mem (u : (LevelLaurentRing T q m M)ˣ) (hu : (u : LevelLaurentRing T q m M) ∈ intertwinedSubring₃ β Ψ) : ((u⁻¹ : (LevelLaurentRing T q m M)ˣ) : LevelLaurentRing T q m M) ∈ intertwinedSubring₃ β Ψ := by
  intro x
  have h1 := hu (β ((u⁻¹ : (LevelLaurentRing T q m M)ˣ) : LevelLaurentRing T q m M) • x)
  rw [← mul_smul, ← map_mul, Units.mul_inv, map_one, one_smul] at h1
  rw [h1, ← mul_smul, Units.inv_mul, one_smul]

theorem t_mem (hU : ∀ (y : PlaceRankIndex q m), (∏ i ∈ TameTaylorWilesSystems.firstS m (y.2.val + 1), (levelLaurentUnit T q m M (y.1, i) : LevelLaurentRing T q m M)) ∈ intertwinedSubring₃ β Ψ)
    (v : Fin q) (j : Fin m) : (levelLaurentUnit T q m M (v, j) : LevelLaurentRing T q m M) ∈ intertwinedSubring₃ β Ψ := by
  obtain ⟨k, hk⟩ := j
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  set j : Fin m := ⟨k, hk⟩
  set Q : (LevelLaurentRing T q m M)ˣ := ∏ i ∈ TameTaylorWilesSystems.firstS m j.val, levelLaurentUnit T q m M (v, i)
  have hQ : (Q : LevelLaurentRing T q m M) ∈ intertwinedSubring₃ β Ψ := by
    rw [Units.coe_prod]
    exact Subring.prod_mem _ fun i hi => ih i.val (by simpa [TameTaylorWilesSystems.firstS, j] using hi) i.isLt
  have hs : TameTaylorWilesSystems.firstS m (j.val + 1) = insert j (TameTaylorWilesSystems.firstS m j.val) := by
    ext i; simp only [TameTaylorWilesSystems.firstS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
  have hn : j ∉ TameTaylorWilesSystems.firstS m j.val := by simp [TameTaylorWilesSystems.firstS]
  have h1 := hU (v, j)
  simp only at h1
  rw [hs, Finset.prod_insert hn] at h1
  have h2 : (levelLaurentUnit T q m M (v, j) : LevelLaurentRing T q m M) = ((Q⁻¹ : (LevelLaurentRing T q m M)ˣ) : LevelLaurentRing T q m M) *
      ((levelLaurentUnit T q m M (v, j) : LevelLaurentRing T q m M) * ∏ i ∈ TameTaylorWilesSystems.firstS m j.val, (levelLaurentUnit T q m M (v, i) : LevelLaurentRing T q m M)) := by
    rw [← Units.coe_prod, mul_comm (levelLaurentUnit T q m M (v, j) : LevelLaurentRing T q m M), ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_mul]
  rw [h2]
  exact Subring.mul_mem _ (inv_mem Q hQ) h1

def toDiamondLaurentRing (r : NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra T (PlaceRankIndex q m) M) : LevelLaurentRing T q m M := r

theorem t_eq (z : PlaceRankIndex q m) : (levelLaurentUnit T q m M z : LevelLaurentRing T q m M) =
    toDiamondLaurentRing (AddMonoidAlgebra.single ((0, Pi.single z 1) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) (1 : T)) := by
  unfold levelLaurentUnit NormFunctor.DiamondLaurentRing.tUnit toDiamondLaurentRing
  simp only [Units.val_mk]
  congr 2
  ext i
  simp [Pi.single_apply]

theorem d_eq (z : PlaceRankIndex q m) : (laurentDeltaUnit T q m M z : LevelLaurentRing T q m M) =
    toDiamondLaurentRing (AddMonoidAlgebra.single ((Pi.single z 1, 0) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) (1 : T)) := by
  unfold laurentDeltaUnit NormFunctor.DiamondLaurentRing.diamondLaurentDeltaUnit toDiamondLaurentRing
  simp only [Units.val_mk]
  congr 2
  ext i
  simp [Pi.single_apply]

theorem inv_eq (u : (LevelLaurentRing T q m M)ˣ) (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) (hu : (u : LevelLaurentRing T q m M) = toDiamondLaurentRing (AddMonoidAlgebra.single p 1)) :
    ((u⁻¹ : (LevelLaurentRing T q m M)ˣ) : LevelLaurentRing T q m M) = toDiamondLaurentRing (AddMonoidAlgebra.single (-p) 1) := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [hu]
  have e : (AddMonoidAlgebra.single p (1 : T) * AddMonoidAlgebra.single (-p) 1 : NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra T (PlaceRankIndex q m) M) = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]; rfl
  exact e

def intertwinedExponents (β : LevelLaurentRing T q m M →+* R) (Ψ : V →+ V₀) : AddSubgroup (NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) where
  carrier := {p | toDiamondLaurentRing (AddMonoidAlgebra.single p (1 : T)) ∈ intertwinedSubring₃ β Ψ ∧ toDiamondLaurentRing (AddMonoidAlgebra.single (-p) (1 : T)) ∈ intertwinedSubring₃ β Ψ}
  add_mem' {a b} ha hb := by
    have e1 : ∀ a b : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M, toDiamondLaurentRing (AddMonoidAlgebra.single (a + b) (1 : T)) =
        toDiamondLaurentRing (AddMonoidAlgebra.single a 1) * toDiamondLaurentRing (AddMonoidAlgebra.single b 1) := fun a b => by
      have e : (AddMonoidAlgebra.single (a + b) (1 : T) : NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra T (PlaceRankIndex q m) M) =
          (AddMonoidAlgebra.single a 1 * AddMonoidAlgebra.single b 1 : NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra T (PlaceRankIndex q m) M) := by
        rw [AddMonoidAlgebra.single_mul_single, one_mul]
      exact e
    refine ⟨?_, ?_⟩
    · rw [e1]; exact Subring.mul_mem _ ha.1 hb.1
    · rw [neg_add, e1]; exact Subring.mul_mem _ ha.2 hb.2
  zero_mem' := by
    have e0 : toDiamondLaurentRing (AddMonoidAlgebra.single (0 : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) (1 : T)) = 1 := rfl
    refine ⟨?_, ?_⟩
    · rw [e0]; exact Subring.one_mem _
    · rw [neg_zero, e0]; exact Subring.one_mem _
  neg_mem' {a} ha := ⟨ha.2, by rw [neg_neg]; exact ha.1⟩


theorem allGood [NeZero M] (hc : ∀ c : T, algebraMap T (LevelLaurentRing T q m M) c ∈ intertwinedSubring₃ β Ψ)
    (hd : ∀ z, (laurentDeltaUnit T q m M z : LevelLaurentRing T q m M) ∈ intertwinedSubring₃ β Ψ)
    (hU : ∀ (y : PlaceRankIndex q m), (∏ i ∈ TameTaylorWilesSystems.firstS m (y.2.val + 1), (levelLaurentUnit T q m M (y.1, i) : LevelLaurentRing T q m M)) ∈ intertwinedSubring₃ β Ψ)
    (r : LevelLaurentRing T q m M) : r ∈ intertwinedSubring₃ β Ψ := by
  have hδ : ∀ z : PlaceRankIndex q m, ((Pi.single z 1, 0) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) ∈ intertwinedExponents β Ψ := fun z => by
    refine ⟨d_eq (M := M) (T := T) z ▸ hd z, ?_⟩
    rw [← inv_eq _ _ (d_eq z)]; exact inv_mem _ (hd z)
  have ht : ∀ z : PlaceRankIndex q m, ((0, Pi.single z 1) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) ∈ intertwinedExponents β Ψ := fun z => by
    refine ⟨t_eq (M := M) (T := T) z ▸ t_mem hU z.1 z.2, ?_⟩
    rw [← inv_eq _ _ (t_eq z)]; exact inv_mem _ (t_mem hU z.1 z.2)
  have hδ' : ∀ (z : PlaceRankIndex q m) (a : ZMod M), ((Pi.single z a, 0) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) ∈ intertwinedExponents β Ψ := fun z a => by
    have : ((Pi.single z a, 0) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) = a.val • ((Pi.single z 1, 0) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) := by
      refine Prod.ext ?_ (by simp)
      ext i
      simp only [Prod.smul_fst, Pi.smul_apply, Pi.single_apply]
      split_ifs <;> simp
    rw [this]; exact AddSubgroup.nsmul_mem _ (hδ z) _
  have ht' : ∀ (z : PlaceRankIndex q m) (k : ℤ), ((0, Pi.single z k) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) ∈ intertwinedExponents β Ψ := fun z k => by
    have : ((0, Pi.single z k) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) = k • ((0, Pi.single z 1) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) := by
      refine Prod.ext (by simp) ?_
      ext i
      simp only [Prod.smul_snd, Pi.smul_apply, Pi.single_apply]
      split_ifs <;> simp
    rw [this]; exact AddSubgroup.zsmul_mem _ (ht z) _
  have hall : ∀ p, p ∈ intertwinedExponents β Ψ := fun p => by
    have e : p = ∑ z, (((Pi.single z (p.1 z), 0) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) +
        ((0, Pi.single z (p.2 z)) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M)) := by
      ext y
      · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [e]
    exact AddSubgroup.sum_mem _ fun z _ => add_mem (hδ' z _) (ht' z _)
  have key : ∀ r : NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra T (PlaceRankIndex q m) M, toDiamondLaurentRing r ∈ intertwinedSubring₃ β Ψ := fun r => by
    induction r using AddMonoidAlgebra.induction_linear with
    | zero => exact Subring.zero_mem _
    | add x y hx hy => exact Subring.add_mem _ hx hy
    | single p c =>
      have : toDiamondLaurentRing (AddMonoidAlgebra.single p c) = algebraMap T (LevelLaurentRing T q m M) c * toDiamondLaurentRing (AddMonoidAlgebra.single p (1 : T)) := by
        have e : (AddMonoidAlgebra.single p c : NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra T (PlaceRankIndex q m) M) =
            (AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single p 1 : NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra T (PlaceRankIndex q m) M) := by
          rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
        exact e
      rw [this]; exact Subring.mul_mem _ (hc c) (hall p).1
  exact key r

end NormFunctor.IntertwiningSubring

end
end
section

open Classicality
open scoped Classical

noncomputable section
namespace NormFunctor.IntertwiningRenameMap

section gd
open NormFunctor.IntertwiningSubring
variable {q m M : ℕ} {T R V V₀ : Type} [CommRing T] [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup V₀]
  [Module (LevelLaurentRing T q m M) V₀] {β : LevelLaurentRing T q m M →+* R} {Ψ : V →+ V₀}
theorem mem_intertwining_of_generators (hc : ∀ c : T, algebraMap T (LevelLaurentRing T q m M) c ∈ intertwinedSubring₃ β Ψ)
    (hd : ∀ z, (laurentDeltaUnit T q m M z : LevelLaurentRing T q m M) ∈ intertwinedSubring₃ β Ψ)
    (hU : ∀ (y : PlaceRankIndex q m), (∏ i ∈ TameTaylorWilesSystems.firstS m (y.2.val + 1), (levelLaurentUnit T q m M (y.1, i) : LevelLaurentRing T q m M)) ∈ intertwinedSubring₃ β Ψ)
    (r : LevelLaurentRing T q m M) : r ∈ intertwinedSubring₃ β Ψ := by
  have hδ : ∀ z : PlaceRankIndex q m, ((Pi.single z 1, 0) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) ∈ intertwinedExponents β Ψ := fun z => by
    refine ⟨d_eq (M := M) (T := T) z ▸ hd z, ?_⟩
    rw [← inv_eq _ _ (d_eq z)]; exact inv_mem _ (hd z)
  have ht : ∀ z : PlaceRankIndex q m, ((0, Pi.single z 1) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) ∈ intertwinedExponents β Ψ := fun z => by
    refine ⟨t_eq (M := M) (T := T) z ▸ t_mem hU z.1 z.2, ?_⟩
    rw [← inv_eq _ _ (t_eq z)]; exact inv_mem _ (t_mem hU z.1 z.2)
  have hδ' : ∀ (z : PlaceRankIndex q m) (a : ZMod M), ((Pi.single z a, 0) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) ∈ intertwinedExponents β Ψ := fun z a => by
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
    have : ((Pi.single z (k : ZMod M), 0) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) = k • ((Pi.single z 1, 0) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) := by
      refine Prod.ext ?_ (by simp)
      ext i
      simp only [Prod.smul_fst, Pi.smul_apply, Pi.single_apply]
      split_ifs <;> simp
    rw [this]; exact AddSubgroup.zsmul_mem _ (hδ z) _
  have ht' : ∀ (z : PlaceRankIndex q m) (k : ℤ), ((0, Pi.single z k) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) ∈ intertwinedExponents β Ψ := fun z k => by
    have : ((0, Pi.single z k) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) = k • ((0, Pi.single z 1) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) := by
      refine Prod.ext (by simp) ?_
      ext i
      simp only [Prod.smul_snd, Pi.smul_apply, Pi.single_apply]
      split_ifs <;> simp
    rw [this]; exact AddSubgroup.zsmul_mem _ (ht z) _
  have hall : ∀ p, p ∈ intertwinedExponents β Ψ := fun p => by
    have e : p = ∑ z, (((Pi.single z (p.1 z), 0) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) +
        ((0, Pi.single z (p.2 z)) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M)) := by
      ext y
      · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [e]
    exact AddSubgroup.sum_mem _ fun z _ => add_mem (hδ' z _) (ht' z _)
  have key : ∀ r : NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra T (PlaceRankIndex q m) M, toDiamondLaurentRing r ∈ intertwinedSubring₃ β Ψ := fun r => by
    induction r using AddMonoidAlgebra.induction_linear with
    | zero => exact Subring.zero_mem _
    | add x y hx hy => exact Subring.add_mem _ hx hy
    | single p c =>
      have : toDiamondLaurentRing (AddMonoidAlgebra.single p c) = algebraMap T (LevelLaurentRing T q m M) c * toDiamondLaurentRing (AddMonoidAlgebra.single p (1 : T)) := by
        have e : (AddMonoidAlgebra.single p c : NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra T (PlaceRankIndex q m) M) =
            (AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single p 1 : NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra T (PlaceRankIndex q m) M) := by
          rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
        exact e
      rw [this]; exact Subring.mul_mem _ (hc c) (hall p).1
  exact key r
end gd

section rho
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
  {𝒬 𝒬b : GlobalLevelData Λ m ℋ} (ιb : ∀ n, 𝒬.I n → 𝒬b.I n) {A : Type} [CommRing A] (J : Ideal A) (n : ℕ)

def operatorRenameRingHom : 𝒬.R J n →+* 𝒬b.R J n := NormFunctor.DiamondLaurentRingMaps.diamondLaurentMap (MvPolynomial.rename (ιb n)).toRingHom

theorem operatorRenameRingHom_op (i : 𝒬.I n) : operatorRenameRingHom ιb J n (𝒬.op J n i) = 𝒬b.op J n (ιb n i) := by
  unfold operatorRenameRingHom GlobalLevelData.op; rw [NormFunctor.DiamondLaurentRingMaps.diamondLaurentMap_alg]; simp
theorem operatorRenameRingHom_scalar (a : A) : operatorRenameRingHom ιb J n (𝒬.o J n a) = 𝒬b.o J n a := by
  unfold operatorRenameRingHom GlobalLevelData.o; simp only [RingHom.comp_apply]; rw [NormFunctor.DiamondLaurentRingMaps.diamondLaurentMap_alg]; simp
theorem operatorRenameRingHom_diamond (z : PlaceRankIndex q m) : operatorRenameRingHom ιb J n ((𝒬.δ J n z : (𝒬.R J n)ˣ) : 𝒬.R J n) = ((𝒬b.δ J n z : (𝒬b.R J n)ˣ) : 𝒬b.R J n) :=
  NormFunctor.DiamondLaurentRingMaps.diamondLaurentMap_dlL _ z
theorem operatorRenameRingHom_t (z : PlaceRankIndex q m) : operatorRenameRingHom ιb J n ((𝒬.t J n z : (𝒬.R J n)ˣ) : 𝒬.R J n) = ((𝒬b.t J n z : (𝒬b.R J n)ˣ) : 𝒬b.R J n) :=
  NormFunctor.DiamondLaurentRingMaps.diamondLaurentMap_t _ z
theorem unitsMap_operatorRenameRingHom_t (z : PlaceRankIndex q m) : Units.map (operatorRenameRingHom ιb J n : 𝒬.R J n →* 𝒬b.R J n) (𝒬.t J n z) = 𝒬b.t J n z :=
  Units.ext (operatorRenameRingHom_t ιb J n z)

theorem rhoR_lau_eq_lau {O : Type} [CommRing O] [Algebra O A] (x : LaurentRingAtQ O q m) : operatorRenameRingHom ιb J n (𝒬.laurentToHecke J n x) = 𝒬b.laurentToHecke J n x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | single p b =>
    simp only [GlobalLevelData.laurentToHecke, AddMonoidAlgebra.liftNCRingHom_single, map_mul, RingHom.comp_apply, operatorRenameRingHom_scalar]
    congr 1
    simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk, Units.coeHom_apply]
    exact (Units.coe_map (operatorRenameRingHom ιb J n : 𝒬.R J n →* 𝒬b.R J n) _).symm.trans
      (congrArg Units.val (by rw [map_prod]; simp only [map_zpow, unitsMap_operatorRenameRingHom_t]))

theorem operatorRenameRingHom_P {O : Type} [CommRing O] [Algebra O A] {h : ℕ} (η : Fin h → A) (c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m)
    (z : PlaceRankIndex q m) : operatorRenameRingHom ιb J n (𝒬.P J η c n z) = 𝒬b.P J η c n z := by
  unfold GlobalLevelData.P; rw [map_sum]; simp only [map_mul, operatorRenameRingHom_scalar, rhoR_lau_eq_lau]

theorem operatorRenameRingHom_smul (w : NormFunctor.WQ q m) (r : 𝒬.R J n) : operatorRenameRingHom ιb J n (w • r) = w • operatorRenameRingHom ιb J n r := by
  obtain ⟨r, rfl⟩ : ∃ r' : NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra (𝒬.T J n) (PlaceRankIndex q m) (l ^ n), NormFunctor.IntertwiningSubring.toDiamondLaurentRing r' = r := ⟨r, rfl⟩
  induction r using AddMonoidAlgebra.induction_linear with
  | zero =>
    show operatorRenameRingHom ιb J n (w • (0 : 𝒬.R J n)) = w • operatorRenameRingHom ιb J n 0
    rw [smul_zero, map_zero, smul_zero]
  | add f g hf hg =>
    have e : NormFunctor.IntertwiningSubring.toDiamondLaurentRing (f + g) = NormFunctor.IntertwiningSubring.toDiamondLaurentRing f + NormFunctor.IntertwiningSubring.toDiamondLaurentRing g := rfl
    rw [e, smul_add, map_add, hf, hg, map_add, smul_add]
  | single p b =>
    have e1 : w • NormFunctor.IntertwiningSubring.toDiamondLaurentRing (AddMonoidAlgebra.single p b : NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra (𝒬.T J n) (PlaceRankIndex q m) (l ^ n)) =
        NormFunctor.IntertwiningSubring.toDiamondLaurentRing (AddMonoidAlgebra.single (NormFunctor.DiamondLaurentRing.exponentPermEquiv (NormFunctor.WQ q m) w p) b) := NormFunctor.DiamondLaurentRing.smul_single (NormFunctor.WQ q m) w p b
    have e2 : w • NormFunctor.IntertwiningSubring.toDiamondLaurentRing (AddMonoidAlgebra.single p (MvPolynomial.rename (ιb n) b) : NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra (𝒬b.T J n) (PlaceRankIndex q m) (l ^ n)) =
        NormFunctor.IntertwiningSubring.toDiamondLaurentRing (AddMonoidAlgebra.single (NormFunctor.DiamondLaurentRing.exponentPermEquiv (NormFunctor.WQ q m) w p) (MvPolynomial.rename (ιb n) b)) :=
      NormFunctor.DiamondLaurentRing.smul_single (NormFunctor.WQ q m) w p _
    have e3 : ∀ p' b', operatorRenameRingHom ιb J n (NormFunctor.IntertwiningSubring.toDiamondLaurentRing (AddMonoidAlgebra.single p' b' : NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra (𝒬.T J n) (PlaceRankIndex q m) (l ^ n))) =
        NormFunctor.IntertwiningSubring.toDiamondLaurentRing (AddMonoidAlgebra.single p' (MvPolynomial.rename (ιb n) b')) := fun p' b' => by
      show AddMonoidAlgebra.mapRingHom _ (MvPolynomial.rename (ιb n)).toRingHom (AddMonoidAlgebra.single p' b') = _
      rw [AddMonoidAlgebra.mapRingHom_single]; rfl
    rw [e1, e3, e3, e2]

def rho : 𝒬.WeylInvariantLevelRing J n →+* 𝒬b.WeylInvariantLevelRing J n :=
  ((operatorRenameRingHom ιb J n).comp (InvariantRing.val _ _)).codRestrict (FixedPoints.subring (𝒬b.R J n) (NormFunctor.WQ q m)) fun r w =>
    (operatorRenameRingHom_smul ιb J n w _).symm.trans (congrArg (operatorRenameRingHom ιb J n) (r.2 w))
theorem rho_val (r : 𝒬.WeylInvariantLevelRing J n) : InvariantRing.val _ _ (rho ιb J n r) = operatorRenameRingHom ιb J n (InvariantRing.val _ _ r) := rfl
end rho
end NormFunctor.IntertwiningRenameMap
end
end

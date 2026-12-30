import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.FunctionSpaces
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
section

open ChangeOfWeight Filter
open scoped Classical

noncomputable section
namespace Classicality
namespace TowerKillingTransfer
section
variable {S S' : Type} [CommRing S] [CommRing S']
def KillsCohomologyAt (C : NonnegCochainComplex S) (j : ℕ) (b : S) : Prop := ∀ z, C.d j z = 0 → b • z ∈ C.B j

theorem forall_smul_eq_zero_iff_killsCohomologyAt (C : NonnegCochainComplex S) (j : ℕ) (b : S) : (∀ x : ComplexCohomology C j, b • x = 0) ↔ KillsCohomologyAt C j b := by
  constructor
  · intro h z hz
    have := h (Submodule.Quotient.mk ⟨z, hz⟩)
    exact (Submodule.Quotient.mk_eq_zero _ (x := b • (⟨z, hz⟩ : LinearMap.ker (C.d j)))).1 this
  · intro h x
    induction x using Submodule.Quotient.induction_on with
    | H z =>
      exact (Submodule.Quotient.mk_eq_zero _ (x := b • z)).2 (h z.1 z.2)

structure AdditiveChainMap (C : NonnegCochainComplex S) (C' : NonnegCochainComplex S') : Type where
  f : ∀ j, C.X j →+ C'.X j
  comm : ∀ j v, f (j + 1) (C.d j v) = C'.d j (f j v)

theorem transfer {κ : Type} [Fintype κ] (C : NonnegCochainComplex S) (C' : NonnegCochainComplex S') (F : κ → AdditiveChainMap C C') (G : κ → AdditiveChainMap C' C) (b' : S') (β : S)
    (j : ℕ) (h : ∀ z, ∑ k, (G k).f j (b' • (F k).f j z) = β • z) (hk : KillsCohomologyAt C' j b') : KillsCohomologyAt C j β := by
  intro z hz
  have hc : ∀ k, C'.d j ((F k).f j z) = 0 := fun k => by rw [← (F k).comm, hz, map_zero]
  rw [← h]
  cases j with
  | zero =>
    have : ∀ k, b' • (F k).f 0 z = 0 := fun k => by simpa [NonnegCochainComplex.B] using hk _ (hc k)
    simp [this, NonnegCochainComplex.B]
  | succ j =>
    have : ∀ k, ∃ y, C'.d j y = b' • (F k).f (j + 1) z := fun k => by simpa [NonnegCochainComplex.B] using hk _ (hc k)
    choose y hy using this
    show _ ∈ LinearMap.range (C.d j)
    refine ⟨∑ k, (G k).f j (y k), ?_⟩
    rw [map_sum]; exact Finset.sum_congr rfl fun k _ => by rw [← (G k).comm, hy]
end

section
variable {R R' R'' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)] [∀ n, CommRing (R'' n)]
theorem kills_iff_eventually_killsCohomologyAt (U : Ultrafilter ℕ) (T : ComplexTower₂ R) (j : ℕ) (b : ∀ n, R n) :
    T.KillsCohomology₂ U j b ↔ ∀ i, ∀ᶠ n in (U : Filter ℕ), KillsCohomologyAt (T.X n i) j (b n) := by
  unfold ComplexTower₂.KillsCohomology₂; simp only [forall_smul_eq_zero_iff_killsCohomologyAt]

structure TM (P : ∀ n, R n → R' n → Prop) (T : ComplexTower₂ R) (T' : ComplexTower₂ R') : Type where
  f : ∀ n i j, (T.X n i).X j →+ (T'.X n i).X j
  comm : ∀ n i j v, f n i (j + 1) ((T.X n i).d j v) = (T'.X n i).d j (f n i j v)
  cm : ∀ n i c c', P n c c' → ∀ j v, f n i j (c • v) = c' • f n i j v

variable {P : ∀ n, R n → R' n → Prop} {T : ComplexTower₂ R} {T' : ComplexTower₂ R'}
def TM.additiveChainMapAt (F : TM P T T') (n i : ℕ) : AdditiveChainMap (T.X n i) (T'.X n i) := ⟨F.f n i, F.comm n i⟩

def TM.sh (F : TM P T T') (n i : ℕ) : ∀ j, (T.X n i).shX j →+ (T'.X n i).shX j
  | 0 => 0
  | j + 1 => F.f n i j

def TM.cone (F : TM P T T') (θ : ∀ n, R n) (θ' : ∀ n, R' n) (h : ∀ n, P n (θ n) (θ' n)) :
    TM P (T.cone θ) (T'.cone θ') where
  f n i j := AddMonoidHom.prodMap (F.f n i j) (F.sh n i j)
  comm n i j v := by
    obtain ⟨a, b⟩ := v
    refine Prod.ext (F.comm n i j a) ?_
    cases j with
    | zero =>
      show F.f n i 0 (θ n • a + 0) = θ' n • F.f n i 0 a + 0
      rw [add_zero, add_zero, F.cm n i _ _ (h n)]
    | succ k =>
      show F.f n i (k + 1) (θ n • a + -((T.X n i).d k b)) = θ' n • F.f n i (k + 1) a + -((T'.X n i).d k (F.f n i k b))
      rw [map_add, map_neg, F.cm n i _ _ (h n)]
      exact congrArg (fun x => θ' n • F.f n i (k + 1) a + -x) (F.comm n i k b)
  cm n i c c' hc j v := by
    obtain ⟨a, b⟩ := v
    refine Prod.ext (F.cm n i c c' hc j a) ?_
    cases j with
    | zero => rfl
    | succ k => exact F.cm n i c c' hc k b

theorem TM.cone_f (F : TM P T T') (θ θ' h n i j a b) :
    (F.cone θ θ' h).f n i j (a, b) = (F.f n i j a, F.sh n i j b) := rfl

def TM.kos (F : TM P T T') : ∀ (l : List (∀ n, R n)) (l' : List (∀ n, R' n)),
    List.Forall₂ (fun θ θ' => ∀ n, P n (θ n) (θ' n)) l l' → TM P (T.kos l) (T'.kos l')
  | [], [], _ => F
  | θ :: l, θ' :: l', h => (F.kos l l' (List.forall₂_cons.1 h).2).cone θ θ' (List.forall₂_cons.1 h).1
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)

section
variable {Q : ∀ n, R' n → R n → Prop} {κ : Type} [Fintype κ] {P₂ : κ → ∀ n, R n → R n → Prop}
  {P₃ : ∀ n, R n → R n → Prop}
theorem TM.cone_sum (F : TM P T T') (G : TM Q T' T) (H : ∀ k, TM (P₂ k) T T)
    (hb : ∀ n i j v, G.f n i j (F.f n i j v) = ∑ k, (H k).f n i j v) (θ : ∀ n, R n) (θ' : ∀ n, R' n)
    (hF : ∀ n, P n (θ n) (θ' n)) (hG : ∀ n, Q n (θ' n) (θ n)) (hH : ∀ k n, P₂ k n (θ n) (θ n)) :
    ∀ n i j v, (G.cone θ' θ hG).f n i j ((F.cone θ θ' hF).f n i j v) = ∑ k, ((H k).cone θ θ (hH k)).f n i j v := by
  intro n i j v
  obtain ⟨a, b⟩ := v
  change ((G.f n i j (F.f n i j a), G.sh n i j (F.sh n i j b)) : (T.X n i).X j × (T.X n i).shX j) =
    ∑ k, (((H k).f n i j a, (H k).sh n i j b) : (T.X n i).X j × (T.X n i).shX j)
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]; exact hb n i j a
  · rw [Prod.snd_sum]
    cases j with
    | zero => rfl
    | succ k => exact hb n i k b

theorem TM.kos_sum (F : TM P T T') (G : TM Q T' T) (H : ∀ k, TM (P₂ k) T T)
    (hb : ∀ n i j v, G.f n i j (F.f n i j v) = ∑ k, (H k).f n i j v) :
    ∀ (l : List (∀ n, R n)) (l' : List (∀ n, R' n)) hF hG (hH : ∀ k, List.Forall₂ (fun θ θ' => ∀ n, P₂ k n (θ n) (θ' n)) l l),
    ∀ n i j v, (G.kos l' l hG).f n i j ((F.kos l l' hF).f n i j v) = ∑ k, ((H k).kos l l (hH k)).f n i j v
  | [], [], _, _, _ => hb
  | θ :: l, θ' :: l', hF, hG, hH => TM.cone_sum _ _ _ (TM.kos_sum F G H hb l l' _ _ fun k => (List.forall₂_cons.1 (hH k)).2)
      θ θ' _ _ fun k => (List.forall₂_cons.1 (hH k)).1
  | [], _ :: _, hF, _, _ => absurd hF (by simp)
  | _ :: _, [], hF, _, _ => absurd hF (by simp)

theorem TM.cone_apply_eq_self (F : TM P₃ T T) (hb : ∀ n i j v, F.f n i j v = v) (θ : ∀ n, R n) (hF : ∀ n, P₃ n (θ n) (θ n)) :
    ∀ n i j v, (F.cone θ θ hF).f n i j v = v := by
  intro n i j v
  obtain ⟨a, b⟩ := v
  rw [TM.cone_f]
  refine Prod.ext (hb n i j a) ?_
  cases j with
  | zero => rfl
  | succ k => exact hb n i k b

theorem TM.koszul_apply_eq_self (F : TM P₃ T T) (hb : ∀ n i j v, F.f n i j v = v) :
    ∀ (l : List (∀ n, R n)) hF, ∀ n i j v, (F.kos l l hF).f n i j v = v
  | [], _ => hb
  | θ :: l, _ => TM.cone_apply_eq_self _ (TM.koszul_apply_eq_self F hb l _) θ _
end
end

section
variable {S S' : Type} [CommRing S] [CommRing S'] {C : NonnegCochainComplex S} {C' : NonnegCochainComplex S'}
def AdditiveChainMap.smulSource (F : AdditiveChainMap C C') (c : S) : AdditiveChainMap C C' where
  f j := (F.f j).comp (DistribSMul.toAddMonoidHom _ c)
  comm j v := by
    show F.f (j + 1) (c • C.d j v) = C'.d j (F.f j (c • v))
    rw [← LinearMap.map_smul, F.comm]
def AdditiveChainMap.smulTarget (F : AdditiveChainMap C C') (c' : S') : AdditiveChainMap C C' where
  f j := (DistribSMul.toAddMonoidHom _ c').comp (F.f j)
  comm j v := by
    show c' • F.f (j + 1) (C.d j v) = C'.d j (c' • F.f j v)
    rw [F.comm, LinearMap.map_smul]
theorem AdditiveChainMap.smulSource_apply (F : AdditiveChainMap C C') (c : S) (j v) : (F.smulSource c).f j v = F.f j (c • v) := rfl
theorem AdditiveChainMap.smulTarget_apply (F : AdditiveChainMap C C') (c' : S') (j v) : (F.smulTarget c').f j v = c' • F.f j v := rfl
end
end TowerKillingTransfer
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory MvPolynomial
open scoped Classical

noncomputable section
namespace Classicality
namespace InducedCochainScalarMaps
section
variable {A R₀ R₁ R₂ Γ 𝒢 σ : Type} [CommRing A] [CommRing R₀] [CommRing R₁] [CommRing R₂] [Group Γ] [Group 𝒢]
  (P : HeckeMonoidDatum Γ 𝒢 σ) {F₁ : ModuleCat.{0} A ⥤ Rep.{0} R₁ Γ} {F₂ : ModuleCat.{0} A ⥤ Rep.{0} R₂ Γ}
  (u : ∀ X, (F₁.obj X).V →+ (F₂.obj X).V)
  (hn : ∀ {X Y : ModuleCat.{0} A} (f : X ⟶ Y) v, u Y ((F₁.map f).hom v) = (F₂.map f).hom (u X v))
  (M : FiniteCoefficientModule A P.Δ)

def indP : IndS P F₁ M →+ IndS P F₂ M where
  toFun f := ⟨fun g => u _ (f.1 g), fun k hk g => by
    show (F₂.map _).hom (u _ (f.1 (g * k))) = u _ (f.1 g)
    rw [← hn]; exact congrArg (u _) (f.2 k hk g)⟩
  map_zero' := Subtype.ext (funext fun g => map_zero (u _))
  map_add' f f' := Subtype.ext (funext fun g => map_add (u _) _ _)

theorem inducedAddMap_apply (f : IndS P F₁ M) (g : 𝒢) : (indP P u hn M f).1 g = u _ (f.1 g) := rfl

theorem inducedAddMap_comm_operator (a : σ) (f : IndS P F₁ M) : indP P u hn M (indU P F₁ M a f) = indU P F₂ M a (indP P u hn M f) :=
  Subtype.ext (funext fun g => by
    show u _ (∑ x ∈ P.rep a, fm F₁ (M.act x) (f.1 (g * x))) = ∑ x ∈ P.rep a, fm F₂ (M.act x) (u _ (f.1 (g * x)))
    rw [map_sum]; exact Finset.sum_congr rfl fun x _ => hn _ _)

theorem inducedAddMap_mvPolynomial_map (α : R₀ →+* R₁) (β : R₀ →+* R₂) (hs : ∀ X (r : R₀) v, u X (α r • v) = β r • u X v) (c : MvPolynomial σ R₀) :
    ∀ f, indP P u hn M (indA P F₁ M (map α c) f) = indA P F₂ M (map β c) (indP P u hn M f) := by
  induction c using MvPolynomial.induction_on with
  | C r =>
    intro f
    rw [map_C, map_C, ← algebraMap_eq, ← algebraMap_eq, AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply]
    exact Subtype.ext (funext fun g => hs _ r (f.1 g))
  | add p q hp hq => intro f; rw [map_add, map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hp, hq]
  | mul_X p a hp =>
    intro f
    rw [(MvPolynomial.map α).map_mul, (MvPolynomial.map β).map_mul, map_X, map_X, map_mul (indA P F₁ M),
      map_mul (indA P F₂ M), Module.End.mul_apply, Module.End.mul_apply, hp, indA_X, indA_X, inducedAddMap_comm_operator]

theorem inducedAddMap_equivariant (hr : ∀ X γ v, u X ((F₁.obj X).ρ γ v) = (F₂.obj X).ρ γ (u X v)) (γ : Γ) (f : IndS P F₁ M) : indP P u hn M (inducedLeftTranslation P F₁ M γ f) = inducedLeftTranslation P F₂ M γ (indP P u hn M f) :=
  Subtype.ext (funext fun _ => hr _ γ _)
end

section
variable {T₁ T₂ Γ Z : Type} [CommRing T₁] [CommRing T₂] [Group Γ] [MulAction Γ Z] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Z)
  {N₁ : Rep.{0} T₁ Γ} {N₂ : Rep.{0} T₂ Γ} (u : N₁.V →+ N₂.V) (hr : ∀ γ v, u (N₁.ρ γ v) = N₂.ρ γ (u v))

def cochP (n : ℕ) : IntegralDuality.coch 𝒜 ℬ N₁ n →+ IntegralDuality.coch 𝒜 ℬ N₂ n where
  toFun f := ⟨fun y => u (f.1 y), fun γ y => by
      show u (f.1 (γ • y)) = N₂.ρ γ (u (f.1 y))
      rw [f.2.1, hr],
    fun y h => by
      show u (f.1 y) = 0
      rw [f.2.2 y h, map_zero]⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero u)
  map_add' f f' := Subtype.ext (funext fun _ => map_add u _ _)

theorem cochainPostcomp_apply (n : ℕ) (f : IntegralDuality.coch 𝒜 ℬ N₁ n) (y) : (cochP 𝒜 ℬ u hr n f).1 y = u (f.1 y) := rfl

theorem cochainPostcomp_comm_d (n : ℕ) (f : IntegralDuality.coch 𝒜 ℬ N₁ n) :
    cochP 𝒜 ℬ u hr (n + 1) (IntegralDuality.dCo 𝒜 ℬ N₁ n f) = IntegralDuality.dCo 𝒜 ℬ N₂ n (cochP 𝒜 ℬ u hr n f) :=
  Subtype.ext (funext fun y => by
    show u ((IntegralDuality.dCo 𝒜 ℬ N₁ n f).1 y) = (IntegralDuality.dCo 𝒜 ℬ N₂ n (cochP 𝒜 ℬ u hr n f)).1 y
    rw [IntegralDuality.dCo_val, IntegralDuality.dCo_val]
    split_ifs
    · simp only [IntegralDuality.alternatingFaceSum, map_sum, map_zsmul]; rfl
    · exact map_zero u)

theorem cochainPostcomp_smul (n : ℕ) (c : T₁) (c' : T₂) (h : ∀ v, u (c • v) = c' • u v) (f : IntegralDuality.coch 𝒜 ℬ N₁ n) :
    cochP 𝒜 ℬ u hr n (c • f) = c' • cochP 𝒜 ℬ u hr n f :=
  Subtype.ext (funext fun y => h (f.1 y))
end
end InducedCochainScalarMaps
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory MvPolynomial
open scoped Classical

noncomputable section
namespace Classicality
namespace NaturalMapRelation
open TowerKillingTransfer InducedCochainScalarMaps
section
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ}
  {R₀ R₁ R₂ : ℕ → Type} [∀ n, CommRing (R₀ n)] [∀ n, CommRing (R₁ n)] [∀ n, CommRing (R₂ n)]
  (P : HeckeMonoidDatum Γ 𝒢 σ) (M : ProfiniteCoefficientModule A P.Δ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)

def Rel (σ : Type) (α : ∀ n, R₀ n →+* R₁ n) (β : ∀ n, R₀ n →+* R₂ n) (n : ℕ) (c : MvPolynomial σ (R₁ n))
    (c' : MvPolynomial σ (R₂ n)) : Prop :=
  ∃ c₀, c = MvPolynomial.map (α n) c₀ ∧ c' = MvPolynomial.map (β n) c₀

structure NaturalEquivariantMap (𝒳₁ : PrimeToPFunctor A Γ U R₁) (𝒳₂ : PrimeToPFunctor A Γ U R₂) (α : ∀ n, R₀ n →+* R₁ n) (β : ∀ n, R₀ n →+* R₂ n) : Type 1 where
  u : ∀ n X, ((𝒳₁.F n).obj X).V →+ ((𝒳₂.F n).obj X).V
  nat : ∀ n {X X' : ModuleCat.{0} A} (f : X ⟶ X') v, u n X' (((𝒳₁.F n).map f).hom v) = ((𝒳₂.F n).map f).hom (u n X v)
  rho : ∀ n X γ v, u n X (((𝒳₁.F n).obj X).ρ γ v) = ((𝒳₂.F n).obj X).ρ γ (u n X v)
  sm : ∀ n X (r : R₀ n) v, u n X (α n r • v) = β n r • u n X v

variable {𝒳₁ : PrimeToPFunctor A Γ U R₁} {𝒳₂ : PrimeToPFunctor A Γ U R₂} {α : ∀ n, R₀ n →+* R₁ n} {β : ∀ n, R₀ n →+* R₂ n}
def NaturalEquivariantMap.tm (m : NaturalEquivariantMap 𝒳₁ 𝒳₂ α β) : TM (Rel σ α β) ((𝒳₁.tw P M).cy 𝒜 ℬ) ((𝒳₂.tw P M).cy 𝒜 ℬ) where
  f n i j := cochP 𝒜.fr ℬ.fr (N₁ := indRep P (𝒳₁.F n) (M.q i)) (N₂ := indRep P (𝒳₂.F n) (M.q i))
    (indP P (m.u n) (m.nat n) (M.q i)) (fun γ v => inducedAddMap_equivariant P (m.u n) (m.nat n) (M.q i) (m.rho n) γ v) j
  comm n i j v := cochainPostcomp_comm_d _ _ _ _ j v
  cm n i c c' hc j v := by
    obtain ⟨c₀, rfl, rfl⟩ := hc
    exact cochainPostcomp_smul _ _ _ _ j _ _ (fun w => inducedAddMap_mvPolynomial_map P (m.u n) (m.nat n) (M.q i) (α n) (β n) (m.sm n) c₀ w) v
end

section
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ}
  {R₀ R₀' R₀'' R₁ R₂ : ℕ → Type} [∀ n, CommRing (R₀ n)] [∀ n, CommRing (R₀' n)] [∀ n, CommRing (R₀'' n)]
  [∀ n, CommRing (R₁ n)] [∀ n, CommRing (R₂ n)]
  (P : HeckeMonoidDatum Γ 𝒢 σ) (M : ProfiniteCoefficientModule A P.Δ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) {𝒳₁ : PrimeToPFunctor A Γ U R₁} {𝒳₂ : PrimeToPFunctor A Γ U R₂}
  {α : ∀ n, R₀ n →+* R₁ n} {β : ∀ n, R₀ n →+* R₂ n} {α' : ∀ n, R₀' n →+* R₂ n} {β' : ∀ n, R₀' n →+* R₁ n}
  {κ : Type} [Fintype κ] {α'' β'' : κ → ∀ n, R₀'' n →+* R₁ n}

omit [Fintype κ] in
theorem ev_sum {R' Z : Type} [CommRing R'] [MulAction Γ Z] (𝒜' ℬ' : IntegralDuality.InvariantDownwardFamily Γ Z) (F : ModuleCat.{0} A ⥤ Rep.{0} R' Γ)
    (Mq : FiniteCoefficientModule A P.Δ) (j : ℕ) (x : κ → IntegralDuality.coch 𝒜' ℬ' (indRep P F Mq) j) (y) (g : 𝒢) (s : Finset κ) :
    (((∑ k ∈ s, x k).1 y : IndS P F Mq).1 g) = ∑ k ∈ s, ((x k).1 y : IndS P F Mq).1 g := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

theorem NaturalEquivariantMap.towerMap_comp_eq_sum (mF : NaturalEquivariantMap 𝒳₁ 𝒳₂ α β) (mG : NaturalEquivariantMap 𝒳₂ 𝒳₁ α' β') (mH : ∀ k, NaturalEquivariantMap 𝒳₁ 𝒳₁ (α'' k) (β'' k))
    (h : ∀ n X v, mG.u n X (mF.u n X v) = ∑ k, (mH k).u n X v) :
    ∀ n i j v, (mG.tm P M 𝒜 ℬ).f n i j ((mF.tm P M 𝒜 ℬ).f n i j v) = ∑ k, ((mH k).tm P M 𝒜 ℬ).f n i j v := by
  intro n i j v
  apply Subtype.ext; funext y; apply Subtype.ext; funext g
  show mG.u n _ (mF.u n _ _) = _
  rw [h]
  exact (ev_sum P 𝒜.fr ℬ.fr (𝒳₁.F n) (M.q i) j (fun k => ((mH k).tm P M 𝒜 ℬ).f n i j v) y g Finset.univ).symm
theorem NaturalEquivariantMap.tm_apply_of_u_eq_id {γ₁ γ₂ : ∀ n, R₀ n →+* R₁ n} (m : NaturalEquivariantMap 𝒳₁ 𝒳₁ γ₁ γ₂) (h : ∀ n X v, m.u n X v = v) :
    ∀ n i j v, (m.tm P M 𝒜 ℬ).f n i j v = v := by
  intro n i j v
  apply Subtype.ext; funext y; apply Subtype.ext; funext g
  exact h n _ _
end
end NaturalMapRelation
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace InvariantNormInclusion
open NaturalMapRelation
section
variable {A Γ : Type} [CommRing A] [Group Γ] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
  {W : Type} [Group W] [Fintype W] [∀ n, MulSemiringAction W (R n)] {ℰ : PrimeToPFunctor A Γ U R}
  {𝒟 : PrimeToPFunctor A Γ U fun n => InvariantRing (R n) W} {s : ∀ n, W → ∀ X, ((ℰ.F n).obj X).V →+ ((ℰ.F n).obj X).V}
  {i : ∀ n X, ((𝒟.F n).obj X).V →+ ((ℰ.F n).obj X).V} (hN : IsNorm ℰ 𝒟 s i)

theorem smul_invariant_val (n : ℕ) (r : InvariantRing (R n) W) (w : W) : w • InvariantRing.val (R n) W r = InvariantRing.val (R n) W r := r.2 w

def nmI : NaturalEquivariantMap 𝒟 ℰ (R₀ := fun n => InvariantRing (R n) W) (fun n => RingHom.id _) (fun n => InvariantRing.val (R n) W) where
  u := i
  nat n _ _ f v := hN.nat n f v
  rho := hN.rho
  sm n X r v := hN.lin n X r v

def nmS (w : W) : NaturalEquivariantMap ℰ ℰ (R₀ := R) (fun n => RingHom.id _) (fun n => MulSemiringAction.toRingHom W (R n) w) where
  u n X := s n w X
  nat n _ _ f v := hN.s_nat n w f v
  rho n X γ v := hN.s_rho n w X γ v
  sm n X r v := hN.s_smul n w X r v

def invariantsIdentityMap : NaturalEquivariantMap 𝒟 𝒟 (R₀ := fun n => InvariantRing (R n) W) (fun n => RingHom.id _) (fun n => RingHom.id _) where
  u n X := AddMonoidHom.id _
  nat _ _ _ _ _ := rfl
  rho _ _ _ _ := rfl
  sm _ _ _ _ := rfl

include hN in
theorem exN (n : ℕ) (X) (v : ((ℰ.F n).obj X).V) : ∃ x, i n X x = ∑ w, s n w X v := (hN.rng n X _).2 ⟨v, rfl⟩

def normPreimage (n : ℕ) (X) (v : ((ℰ.F n).obj X).V) : ((𝒟.F n).obj X).V := Classical.choose (exN hN n X v)

theorem normPreimage_spec (n : ℕ) (X) (v) : i n X (normPreimage hN n X v) = ∑ w, s n w X v := Classical.choose_spec (exN hN n X v)

def invariantsNormMap : NaturalEquivariantMap ℰ 𝒟 (R₀ := fun n => InvariantRing (R n) W) (fun n => InvariantRing.val (R n) W) (fun n => RingHom.id _) where
  u n X := { toFun := normPreimage hN n X
             map_zero' := hN.inj n X (by rw [normPreimage_spec, map_zero]; simp)
             map_add' := fun v v' => hN.inj n X (by rw [map_add, normPreimage_spec, normPreimage_spec, normPreimage_spec]; simp [Finset.sum_add_distrib]) }
  nat n _ _ f v := hN.inj n _ (by
    show i n _ (normPreimage hN n _ _) = i n _ (((𝒟.F n).map f).hom (normPreimage hN n _ v))
    rw [hN.nat, normPreimage_spec, normPreimage_spec, map_sum]; exact Finset.sum_congr rfl fun w _ => hN.s_nat n w f v)
  rho n X γ v := hN.inj n X (by
    show i n X (normPreimage hN n X _) = i n X (((𝒟.F n).obj X).ρ γ (normPreimage hN n X v))
    rw [hN.rho, normPreimage_spec, normPreimage_spec, map_sum]; exact Finset.sum_congr rfl fun w _ => hN.s_rho n w X γ v)
  sm n X r v := hN.inj n X (by
    show i n X (normPreimage hN n X _) = i n X (r • normPreimage hN n X v)
    rw [hN.lin, normPreimage_spec, normPreimage_spec, Finset.smul_sum]
    exact Finset.sum_congr rfl fun w _ => by rw [hN.s_smul, smul_invariant_val])

include hN in
theorem s_fix (n : ℕ) (X) (w : W) (x) : s n w X (i n X x) = i n X x := by
  obtain ⟨y, hy⟩ := (hN.rng n X (i n X x)).1 ⟨x, rfl⟩
  rw [← hy, map_sum]
  simp only [hN.s_mul]
  exact Equiv.sum_comp (Equiv.mulLeft w) (fun w' => s n w' X y)

theorem nI (n : ℕ) (X) (v) : (invariantsNormMap hN).u n X ((nmI hN).u n X v) = ∑ _w : W, (invariantsIdentityMap (W := W) (𝒟 := 𝒟)).u n X v :=
  hN.inj n X (by
    show i n X (normPreimage hN n X (i n X v)) = i n X (∑ _w : W, v)
    rw [normPreimage_spec, map_sum]; exact Finset.sum_congr rfl fun w _ => s_fix hN n X w v)

theorem iN (n : ℕ) (X) (v) : (nmI hN).u n X ((invariantsNormMap hN).u n X v) = ∑ w, (nmS hN w).u n X v := normPreimage_spec hN n X v

theorem sS (w w' : W) (n : ℕ) (X) (v) : (nmS hN w).u n X ((nmS hN w').u n X v) = ∑ _k : Unit, (nmS hN (w * w')).u n X v := by
  rw [Fintype.sum_unique]; exact hN.s_mul n w w' X v
end
end InvariantNormInclusion
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace InclusionNormRelations
open TowerKillingTransfer NaturalMapRelation InvariantNormInclusion
section
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)] {W : Type} [Group W] [Fintype W] [∀ n, MulSemiringAction W (R n)] {ℰ : PrimeToPFunctor A Γ U R}
  {𝒟 : PrimeToPFunctor A Γ U fun n => InvariantRing (R n) W} {s : ∀ n, W → ∀ X, ((ℰ.F n).obj X).V →+ ((ℰ.F n).obj X).V}
  {i : ∀ n X, ((𝒟.F n).obj X).V →+ ((ℰ.F n).obj X).V} (hN : IsNorm ℰ 𝒟 s i)
  (P : HeckeMonoidDatum Γ 𝒢 σ) (M : ProfiniteCoefficientModule A P.Δ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (θ : List (∀ n, MvPolynomial σ (InvariantRing (R n) W)))

theorem relI : List.Forall₂ (fun a b => ∀ n, Rel σ (R₀ := fun n => InvariantRing (R n) W) (fun n => RingHom.id _)
    (fun n => InvariantRing.val (R n) W) n (a n) (b n)) θ (θ.map (upW W σ R)) :=
  List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun a _ n => ⟨a n, (map_id _).symm, rfl⟩)

theorem relN : List.Forall₂ (fun a b => ∀ n, Rel σ (R₀ := fun n => InvariantRing (R n) W) (fun n => InvariantRing.val (R n) W)
    (fun n => RingHom.id _) n (a n) (b n)) (θ.map (upW W σ R)) θ :=
  List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun a _ n => ⟨a n, rfl, (map_id _).symm⟩)

theorem relD : List.Forall₂ (fun a b => ∀ n, Rel σ (R₀ := fun n => InvariantRing (R n) W) (fun n => RingHom.id _)
    (fun n => RingHom.id _) n (a n) (b n)) θ θ :=
  List.forall₂_same.2 fun a _ n => ⟨a n, (map_id _).symm, (map_id _).symm⟩

theorem relS (w : W) : List.Forall₂ (fun a b => ∀ n, Rel σ (R₀ := R) (fun n => RingHom.id _)
    (fun n => MulSemiringAction.toRingHom W (R n) w) n (a n) (b n)) (θ.map (upW W σ R)) (θ.map (upW W σ R)) :=
  List.forall₂_same.2 fun a ha n => by
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 ha
    refine ⟨upW W σ R c n, (map_id _).symm, ?_⟩
    show MvPolynomial.map (InvariantRing.val (R n) W) (c n) = MvPolynomial.map (MulSemiringAction.toRingHom W (R n) w)
      (MvPolynomial.map (InvariantRing.val (R n) W) (c n))
    rw [MvPolynomial.map_map, show (MulSemiringAction.toRingHom W (R n) w).comp (InvariantRing.val (R n) W) = InvariantRing.val (R n) W from
      RingHom.ext fun r => smul_invariant_val (R := R) n r w]

def IteratedConeInclusion := ((nmI hN).tm P M 𝒜 ℬ).kos θ (θ.map (upW W σ R)) (relI θ)
def IteratedConeNorm := ((invariantsNormMap hN).tm P M 𝒜 ℬ).kos (θ.map (upW W σ R)) θ (relN θ)
def Sk (w : W) := ((nmS hN w).tm P M 𝒜 ℬ).kos (θ.map (upW W σ R)) (θ.map (upW W σ R)) (relS θ w)

theorem iteratedConeNorm_inclusion_eq_card_smul (n d j v) : (IteratedConeNorm hN P M 𝒜 ℬ θ).f n d j ((IteratedConeInclusion hN P M 𝒜 ℬ θ).f n d j v) = Fintype.card W • v := by
  have h := TM.kos_sum _ _ _ (NaturalEquivariantMap.towerMap_comp_eq_sum P M 𝒜 ℬ (nmI hN) (invariantsNormMap hN) (fun _ : W => invariantsIdentityMap) (nI hN)) θ (θ.map (upW W σ R))
    (relI θ) (relN θ) (fun _ => relD θ) n d j v
  have h1 := TM.koszul_apply_eq_self _ (NaturalEquivariantMap.tm_apply_of_u_eq_id P M 𝒜 ℬ (invariantsIdentityMap (W := W) (𝒟 := 𝒟)) fun _ _ _ => rfl) θ (relD θ) n d j v
  refine h.trans ?_
  rw [Finset.sum_congr rfl fun _ _ => h1, Finset.sum_const, Finset.card_univ]

theorem iteratedConeInclusion_norm_eq_sum (n d j v) : (IteratedConeInclusion hN P M 𝒜 ℬ θ).f n d j ((IteratedConeNorm hN P M 𝒜 ℬ θ).f n d j v) = ∑ w, (Sk hN P M 𝒜 ℬ θ w).f n d j v :=
  TM.kos_sum _ _ _ (NaturalEquivariantMap.towerMap_comp_eq_sum P M 𝒜 ℬ (invariantsNormMap hN) (nmI hN) (fun w => nmS hN w) (iN hN)) (θ.map (upW W σ R)) θ
    (relN θ) (relI θ) (fun w => relS θ w) n d j v

theorem iteratedConeAction_mul (w w' : W) (n d j v) : (Sk hN P M 𝒜 ℬ θ w).f n d j ((Sk hN P M 𝒜 ℬ θ w').f n d j v) =
    (Sk hN P M 𝒜 ℬ θ (w * w')).f n d j v := by
  have h := TM.kos_sum _ _ _ (NaturalEquivariantMap.towerMap_comp_eq_sum P M 𝒜 ℬ (nmS hN w') (nmS hN w) (fun _ : Unit => nmS hN (w * w')) (sS hN w w'))
    (θ.map (upW W σ R)) (θ.map (upW W σ R)) (relS θ w') (relS θ w) (fun _ => relS θ (w * w')) n d j v
  exact h.trans (Fintype.sum_unique _)

theorem S1 (w : W) (hw : w = 1) (n d j v) : (Sk hN P M 𝒜 ℬ θ w).f n d j v = v := by
  subst hw
  exact TM.koszul_apply_eq_self _ (NaturalEquivariantMap.tm_apply_of_u_eq_id P M 𝒜 ℬ (nmS hN 1) fun n X v => hN.s_one n X v) _ (relS θ 1) n d j v
end
end InclusionNormRelations
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace NormTransferAssembly
open TowerKillingTransfer NaturalMapRelation InvariantNormInclusion InclusionNormRelations
section
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)] {W : Type} [Group W] [Fintype W] [∀ n, MulSemiringAction W (R n)] {ℰ : PrimeToPFunctor A Γ U R}
  {𝒟 : PrimeToPFunctor A Γ U fun n => InvariantRing (R n) W} {s : ∀ n, W → ∀ X, ((ℰ.F n).obj X).V →+ ((ℰ.F n).obj X).V}
  {i : ∀ n X, ((𝒟.F n).obj X).V →+ ((ℰ.F n).obj X).V}
  (P : HeckeMonoidDatum Γ 𝒢 σ) (M : ProfiniteCoefficientModule A P.Δ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (θ : List (∀ n, MvPolynomial σ (InvariantRing (R n) W))) (j : ℕ)

theorem part1 (hN : IsNorm ℰ 𝒟 s i) (b : ∀ n, MvPolynomial σ (InvariantRing (R n) W))
    (h : (((ℰ.tw P M).cy 𝒜 ℬ).kos (θ.map (upW W σ R))).KillsCohomology₂ U j (upW W σ R b)) :
    (((𝒟.tw P M).cy 𝒜 ℬ).kos θ).KillsCohomology₂ U j ((Fintype.card W : ∀ n, MvPolynomial σ (InvariantRing (R n) W)) * b) := by
  rw [kills_iff_eventually_killsCohomologyAt] at h ⊢
  intro d
  filter_upwards [h d] with n hn
  refine transfer _ _ (fun _ : Unit => (IteratedConeInclusion hN P M 𝒜 ℬ θ).additiveChainMapAt n d) (fun _ : Unit => (IteratedConeNorm hN P M 𝒜 ℬ θ).additiveChainMapAt n d)
    (upW W σ R b n) _ j (fun z => ?_) hn
  rw [Fintype.sum_unique]
  show (IteratedConeNorm hN P M 𝒜 ℬ θ).f n d j (upW W σ R b n • (IteratedConeInclusion hN P M 𝒜 ℬ θ).f n d j z) = _
  rw [← (IteratedConeInclusion hN P M 𝒜 ℬ θ).cm n d (b n) (upW W σ R b n) ⟨b n, (map_id _).symm, rfl⟩ j z, iteratedConeNorm_inclusion_eq_card_smul, Pi.mul_apply, Pi.natCast_apply, mul_smul,
    Nat.cast_smul_eq_nsmul]

theorem part3 (hN : IsNorm ℰ 𝒟 s i) (b : ∀ n, MvPolynomial σ (R n)) (w : W)
    (h : (((ℰ.tw P M).cy 𝒜 ℬ).kos (θ.map (upW W σ R))).KillsCohomology₂ U j b) :
    (((ℰ.tw P M).cy 𝒜 ℬ).kos (θ.map (upW W σ R))).KillsCohomology₂ U j
      fun n => MvPolynomial.map (MulSemiringAction.toRingHom W (R n) w) (b n) := by
  rw [kills_iff_eventually_killsCohomologyAt] at h ⊢
  intro d
  filter_upwards [h d] with n hn
  refine transfer _ _ (fun _ : Unit => (Sk hN P M 𝒜 ℬ θ w⁻¹).additiveChainMapAt n d) (fun _ : Unit => (Sk hN P M 𝒜 ℬ θ w).additiveChainMapAt n d)
    (b n) _ j (fun z => ?_) hn
  rw [Fintype.sum_unique]
  show (Sk hN P M 𝒜 ℬ θ w).f n d j (b n • (Sk hN P M 𝒜 ℬ θ w⁻¹).f n d j z) = _
  rw [(Sk hN P M 𝒜 ℬ θ w).cm n d (b n) (MvPolynomial.map (MulSemiringAction.toRingHom W (R n) w) (b n))
    ⟨b n, (map_id _).symm, rfl⟩, iteratedConeAction_mul, S1 hN P M 𝒜 ℬ θ _ (mul_inv_cancel w)]
end

section
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)] {W : Type} [Group W] [Fintype W] [∀ n, MulSemiringAction W (R n)] {ℰ : PrimeToPFunctor A Γ U R}
  {𝒟 : PrimeToPFunctor A Γ U fun n => InvariantRing (R n) W} {s : ∀ n, W → ∀ X, ((ℰ.F n).obj X).V →+ ((ℰ.F n).obj X).V}
  {i : ∀ n X, ((𝒟.F n).obj X).V →+ ((ℰ.F n).obj X).V}
  (P : HeckeMonoidDatum Γ 𝒢 σ) (M : ProfiniteCoefficientModule A P.Δ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (θ : List (∀ n, MvPolynomial σ (InvariantRing (R n) W))) (j : ℕ)
theorem part2 (hN : IsNorm ℰ 𝒟 s i) (b : ∀ n, MvPolynomial σ (InvariantRing (R n) W)) (f : ∀ n, R n)
    (hf : ∀ n, ∃ (r : ℕ) (x y : Fin r → R n), ∀ w : W, ∑ k, x k * w • y k = if w = 1 then f n else 0)
    (h : (((𝒟.tw P M).cy 𝒜 ℬ).kos θ).KillsCohomology₂ U j b) :
    (((ℰ.tw P M).cy 𝒜 ℬ).kos (θ.map (upW W σ R))).KillsCohomology₂ U j (cR σ f * upW W σ R b) := by
  rw [kills_iff_eventually_killsCohomologyAt] at h ⊢
  intro d
  filter_upwards [h d] with n hn
  obtain ⟨r, x, y, hxy⟩ := hf n
  refine transfer _ _ (fun k => ((IteratedConeNorm hN P M 𝒜 ℬ θ).additiveChainMapAt n d).smulSource (C (σ := σ) (y k)))
    (fun k => ((IteratedConeInclusion hN P M 𝒜 ℬ θ).additiveChainMapAt n d).smulTarget (C (σ := σ) (x k))) (b n) _ j (fun z => ?_) hn
  change ∑ k, C (σ := σ) (x k) • (IteratedConeInclusion hN P M 𝒜 ℬ θ).f n d j (b n • (IteratedConeNorm hN P M 𝒜 ℬ θ).f n d j (C (σ := σ) (y k) • z)) = _
  have e1 : ∀ k, C (σ := σ) (x k) • (IteratedConeInclusion hN P M 𝒜 ℬ θ).f n d j (b n • (IteratedConeNorm hN P M 𝒜 ℬ θ).f n d j (C (σ := σ) (y k) • z)) =
      ∑ w, (upW W σ R b n * C (σ := σ) (x k * w • y k)) • (Sk hN P M 𝒜 ℬ θ w).f n d j z := by
    intro k
    rw [(IteratedConeInclusion hN P M 𝒜 ℬ θ).cm n d (b n) (upW W σ R b n) ⟨b n, (map_id _).symm, rfl⟩, iteratedConeInclusion_norm_eq_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [(Sk hN P M 𝒜 ℬ θ w).cm n d (C (σ := σ) (y k)) (C (σ := σ) (w • y k)) ⟨C (σ := σ) (y k), (map_id _).symm, (map_C (MulSemiringAction.toRingHom W (R n) w) (y k)).symm⟩, smul_smul,
      smul_smul, C_mul]
    congr 1; ring
  have e2 : ∀ w, ∑ k, (upW W σ R b n * C (σ := σ) (x k * w • y k)) • (Sk hN P M 𝒜 ℬ θ w).f n d j z =
      (upW W σ R b n * C (σ := σ) (if w = 1 then f n else 0)) • (Sk hN P M 𝒜 ℬ θ w).f n d j z := by
    intro w; rw [← Finset.sum_smul, ← Finset.mul_sum, ← map_sum, hxy w]
  rw [Finset.sum_congr rfl fun k _ => e1 k, Finset.sum_comm, Finset.sum_congr rfl fun w _ => e2 w,
    Finset.sum_eq_single (1 : W) (fun w _ hw => by rw [if_neg hw, C_0, mul_zero, zero_smul])
      (fun h1 => absurd (Finset.mem_univ _) h1), if_pos rfl, S1 hN P M 𝒜 ℬ θ 1 rfl, Pi.mul_apply, mul_comm]
  rfl
end
end NormTransferAssembly

theorem normK_holds : T.NormsTransferKilling := by
  intro A Γ 𝒢 σ Y _ _ _ _ U R _ ℰ P 𝒜 ℬ W _ _ _ 𝒟 s i M θ j hN
  exact ⟨fun b h => NormTransferAssembly.part1 P M 𝒜 ℬ θ j hN b h, fun b f hf h => NormTransferAssembly.part2 P M 𝒜 ℬ θ j hN b f hf h,
    fun b w h => NormTransferAssembly.part3 P M 𝒜 ℬ θ j hN b w h⟩
end Classicality

end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace IdealPowerExactSequence
variable {A : Type} [CommRing A]

def constFiltration {Δ : Type} [Monoid Δ] (M : ProfiniteCoefficientModule A Δ) (i : ℕ) : ProfiniteCoefficientModule A Δ where
  X := M.X
  act := M.act
  F _ := M.F i
  anti _ _ _ := le_rfl
  stab _ := M.stab i
  fin _ := M.fin i

theorem constFiltration_quotient {Δ : Type} [Monoid Δ] (M : ProfiniteCoefficientModule A Δ) (i k : ℕ) : (constFiltration M i).q k = M.q i := rfl

theorem powStab {Δ : Type} [Monoid Δ] (M : ProfiniteCoefficientModule A Δ) (J : Ideal A) (δ : Δ) :
    ∀ v ∈ (J • ⊤ : Submodule A M.X), M.act δ v ∈ (J • ⊤ : Submodule A M.X) := by
  intro v hv
  refine Submodule.smul_induction_on hv (fun r hr w _ => ?_) (fun x y hx hy => ?_)
  · rw [map_smul]; exact Submodule.smul_mem_smul hr trivial
  · rw [map_add]; exact add_mem hx hy

theorem ses_ideal_smul_top_quotient {Δ : Type} [Monoid Δ] (M : ProfiniteCoefficientModule A Δ) (J : Ideal A) :
    FilteredShortExact (filteredSubmodule₂ M (J • ⊤) (powStab M J)) M (filteredQuotient₂ M (J • ⊤) (powStab M J)) := by
  refine ⟨(J • ⊤ : Submodule A M.X).subtype, (J • ⊤ : Submodule A M.X).mkQ, fun δ v => rfl, fun δ v => rfl,
    Subtype.val_injective, Submodule.mkQ_surjective _, LinearMap.exact_subtype_mkQ _, fun i => ⟨rfl, rfl⟩⟩

end IdealPowerExactSequence
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace BoundsForIdealPowers
open IdealPowerExactSequence

theorem killStep {A Δ : Type} [CommRing A] [Monoid Δ] (J : Ideal A) (N : ProfiniteCoefficientModule A Δ) (j : ℕ)
    (h : ∀ x ∈ J ^ (j + 1), ∀ (v : N.X) i, x • v ∈ N.F i) :
    (∀ x ∈ J, ∀ (v : (filteredSubmodule₂ N (J ^ j • ⊤) (powStab N _)).X) i, x • v ∈ (filteredSubmodule₂ N (J ^ j • ⊤) (powStab N _)).F i) ∧
      ∀ x ∈ J ^ j, ∀ (v : (filteredQuotient₂ N (J ^ j • ⊤) (powStab N _)).X) i, x • v ∈ (filteredQuotient₂ N (J ^ j • ⊤) (powStab N _)).F i := by
  constructor
  · intro x hx v i
    have hle : (J ^ (j + 1) • ⊤ : Submodule A N.X) ≤ N.F i := Submodule.smul_le.mpr fun r hr w _ => h r hr w i
    let w : ↥(J ^ j • ⊤ : Submodule A N.X) := v
    have hv : (w : N.X) ∈ (J ^ j • ⊤ : Submodule A N.X) := w.2
    have hm : x • (w : N.X) ∈ (J ^ (j + 1) • ⊤ : Submodule A N.X) := by
      rw [pow_succ', Submodule.mul_smul]; exact Submodule.smul_mem_smul hx hv
    exact hle hm
  · intro x hx v i
    induction v using Submodule.Quotient.induction_on with
    | H w =>
      show x • (Submodule.Quotient.mk w : N.X ⧸ (J ^ j • ⊤ : Submodule A N.X)) ∈ (N.F i).map (J ^ j • ⊤ : Submodule A N.X).mkQ
      rw [← Submodule.Quotient.mk_smul, (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul hx Submodule.mem_top)]
      exact zero_mem _

section
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)]

def TowerBoundedVanishing (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (D : ℕ) (N : ProfiniteCoefficientModule A P.bare.Δ) : Prop :=
  ((𝒳.tw P.bare N).cy 𝒜 ℬ).Bdd U ∧ ((𝒳.tw P.bare N).cy 𝒜 ℬ).Top U D

theorem bound_of_ideal_pow_kills (hC : T.Coef) (hK : T.Calc) (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (D : ℕ)
    (hb : ∀ N : ProfiniteCoefficientModule A P.bare.Δ, (∀ x ∈ 𝒳.I, ∀ (v : N.X) i, x • v ∈ N.F i) → TowerBoundedVanishing 𝒳 P 𝒜 ℬ D N) :
    ∀ (j : ℕ) (N : ProfiniteCoefficientModule A P.bare.Δ), (∀ x ∈ 𝒳.I ^ j, ∀ (v : N.X) i, x • v ∈ N.F i) → TowerBoundedVanishing 𝒳 P 𝒜 ℬ D N := by
  intro j
  induction j with
  | zero =>
    intro N hN
    refine hb N fun x _ v i => ?_
    have h1 := hN 1 (by simp) v i
    rw [one_smul] at h1
    exact (N.F i).smul_mem x h1
  | succ j ih =>
    intro N hN
    obtain ⟨h₁, h₃⟩ := killStep 𝒳.I N j hN
    have hS : 𝒳.Sees N := fun i => ⟨j + 1, fun x hx v => hN x hx v i⟩
    obtain ⟨-, -, hs⟩ := (hC A Γ 𝒢 PEmpty Y U R 𝒳 P.bare 𝒜 ℬ).1 _ N _ hS (ses_ideal_smul_top_quotient N (𝒳.I ^ j))
    have hc := (hK (fun n => MvPolynomial PEmpty (R n)) U 0 0).1 _ _ _ hs
    have b₁ := hb _ h₁
    have b₃ := ih _ h₃
    exact ⟨hc.1 b₁.1 b₃.1, hc.2.2.2.1 D b₁.2 b₃.2⟩
end
end BoundsForIdealPowers
end Classicality
end
end

import Gln.Results.AllFields.ProperCorrespondences.FamiliesOnModifications

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits DirectSum ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (bcMap)
open CharactersWithLocalConditions (Qb)

namespace MainClauses.ArithmeticGeometry.ProperChow

open Chow (H adicCupProduct Hyper pull Total pullTotal)
open Proper (IsSmoothProper)

namespace Motive

attribute [local irreducible] EtaleCohomologyTheory.W pullTotal pushTotal Chow.totalPushPull form bcMap

section bar

variable {ℓ : ℕ} [Fact ℓ.Prime] {h : Hyper ℓ Qb} {X Y Z : Scheme.{0}} {d d' : ℕ} (c : InverseDirectImageCalculus h)

include c

theorem push_comp' {x : X ⟶ Spec (.of Qb)} {y : Y ⟶ Spec (.of Qb)} {a : Z ⟶ Y} {b : Y ⟶ X} {s : Z ⟶ X} (hs : a ≫ b = s) (w : b ≫ x = y) (hx : IsSmoothProper d x)
    (hy : IsSmoothProper d' y) (dd : d' = d) (v) :
    pullTotal ℓ s (pushTotal h d d x s v) = pullTotal ℓ a (pullTotal ℓ b (pushTotal h d' d x b (pushTotal h d' d' y a v))) := by
  subst dd
  rw [push_comp c hs w hx hy, pull_comp c hs, LinearMap.comp_apply, LinearMap.comp_apply]

theorem push_pull' (geo : St_Geo) {x : X ⟶ Spec (.of Qb)} {y : Y ⟶ Spec (.of Qb)} {π : Y ⟶ X} (w : π ≫ x = y) (hx : IsSmoothProper d x) (hy : IsSmoothProper d' y)
    (dd : d' = d) (hπ : IsModification π) : pushTotal h d' d x π ∘ₗ pullTotal ℓ π = .id := by
  subst dd
  exact push_pull c geo w hx hy rfl hπ

theorem blowUp' (geo : St_Geo) (square : St_Square) (linear : St_Linear) (blow : St_Blow) {X X' : Scheme.{0}} {f : X ⟶ Spec (.of Qb)} {f' : X' ⟶ Spec (.of Qb)} {β}
    {n : ℕ} {Z E : Fin n → Scheme.{0}} {e z y} {i : ∀ a, Z a ⟶ X} {j : ∀ a, E a ⟶ X'} {ρ : ∀ a, E a ⟶ Z a} (S : IsStep d f f' β e z y i j ρ)
    (e' : Fin n → ℕ) (ee : ∀ a, e' a = d - 1) (dd : d' = d)
    (u : Total ℓ X' →ₗ[ℚ_[ℓ]] Total ℓ X') (hu : u = ∑ a, ∑ m ∈ Finset.range (d - 1 - e a), pushTotal h (e' a) d' f' (j a) ∘ₗ
      ((pullTotal ℓ (j a) ∘ₗ pushTotal h (e' a) d' f' (j a) : Module.End ℚ_[ℓ] _) ^ m) ∘ₗ pullTotal ℓ (ρ a) ∘ₗ pushTotal h (e' a) (e a) (z a) (ρ a) ∘ₗ
      ((pullTotal ℓ (j a) ∘ₗ pushTotal h (e' a) d' f' (j a) : Module.End ℚ_[ℓ] _) ^ (d - 1 - e a - 1 - m)) ∘ₗ pullTotal ℓ (j a)) :
    u ∘ₗ pullTotal ℓ β = 0 ∧ pushTotal h d' d f β ∘ₗ u = 0 ∧ ∀ x, pushTotal h d' d f β x = 0 → u x = 0 → x = 0 := by
  obtain rfl : e' = fun _ => d - 1 := funext ee
  subst dd
  exact blowUp c geo square linear blow S u hu

end bar

variable {k : CharactersWithLocalConditions.Fld} {X X' : Variety k}

def U {n : ℕ} (Z E : Fin n → Variety k) (j : ∀ a, (E a).X ⟶ X'.X) (hj : ∀ a, j a ≫ X'.f = (E a).f) (ρ : ∀ a, (E a).X ⟶ (Z a).X) (hρ : ∀ a, ρ a ≫ (Z a).f = (E a).f) (d : ℕ) :
    Family X' X' := fun ℓ _ h => ∑ a, ∑ m ∈ Finset.range (d - 1 - (Z a).d), Q X' (E a) (j a) (hj a) ℓ h ∘ₗ
      ((P X' (E a) (j a) (hj a) ℓ h ∘ₗ Q X' (E a) (j a) (hj a) ℓ h : Module.End ℚ_[ℓ] _) ^ m) ∘ₗ P (Z a) (E a) (ρ a) (hρ a) ℓ h ∘ₗ Q (Z a) (E a) (ρ a) (hρ a) ℓ h ∘ₗ
      ((P X' (E a) (j a) (hj a) ℓ h ∘ₗ Q X' (E a) (j a) (hj a) ℓ h : Module.End ℚ_[ℓ] _) ^ (d - 1 - (Z a).d - 1 - m)) ∘ₗ P X' (E a) (j a) (hj a) ℓ h

variable (geo : St_Geo) (multi : St_Multi) (cal : St_Calc) (alg : Alg k)

include geo cal

theorem blowUp_bar (square : St_Square) (linear : St_Linear) (blow : St_Blow) {β : X'.X ⟶ X.X} {n : ℕ} {Z E : Fin n → Variety k}
    {i : ∀ a, (Z a).X ⟶ X.X} {j : ∀ a, (E a).X ⟶ X'.X} {ρ : ∀ a, (E a).X ⟶ (Z a).X}
    (S : IsStep X.d X.f X'.f β (Z := fun a => (Z a).X) (E := fun a => (E a).X) (fun a => (Z a).d) (fun a => (Z a).f) (fun a => (E a).f) i j ρ)
    (ee : ∀ a, (E a).d = X.d - 1) (dd : X'.d = X.d) (ℓ : ℕ) [Fact ℓ.Prime] (h : Hyper ℓ Qb) :
    U Z E j S.hj ρ S.hρ X.d ℓ h ∘ₗ P X X' β S.hβ ℓ h = 0 ∧ Q X X' β S.hβ ℓ h ∘ₗ U Z E j S.hj ρ S.hρ X.d ℓ h = 0 ∧
      ∀ x, Q X X' β S.hβ ℓ h x = 0 → U Z E j S.hj ρ S.hρ X.d ℓ h x = 0 → x = 0 :=
  blowUp' (X := X.bar) (X' := X'.bar) (Z := fun a => (Z a).bar) (E := fun a => (E a).bar) (cal ℓ h) geo square linear blow (geo.bcStep S) (fun a => (E a).d) ee dd
    (U Z E j S.hj ρ S.hρ X.d ℓ h) (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => rfl)

theorem composite (C' : Chart X') (β : X'.X ⟶ X.X) (hβ : β ≫ X.f = X'.f) (dd : X'.d = X.d) (mod : IsModification β)
    (a : Through C' C' 0 fun ℓ _ h => P X X' β hβ ℓ h ∘ₗ Q X X' β hβ ℓ h) : ∃ C : Chart X, Good C := by
  have w : (C'.π ≫ β) ≫ X.f = C'.Y.f := by rw [CategoryTheory.Category.assoc, hβ, C'.w]
  refine ⟨⟨C'.Y, C'.π ≫ β, w, C'.dim.trans dd, geo.comp _ _ C'.modification mod⟩, congr (Y := C'.Y) (Y' := C'.Y) a rfl fun ℓ _ h x => ?_⟩
  exact push_comp' (X := X.bar) (Y := X'.bar) (Z := C'.Y.bar) (cal ℓ h) (UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_comp C'.π β C'.w hβ w) (UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_snd β hβ)
    ((geo.bc _ _).2 X.smooth) ((geo.bc _ _).2 X'.smooth) dd x

include alg

theorem projectorAlg {C' : Chart X'} (good : Good C') {u : Family X' X'} (a : Through C' C' 0 @u) (b : Family X X') (b' : Family X' X)
    (hb : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (h), b' ℓ h ∘ₗ b ℓ h = .id)
    (hu : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (h), u ℓ h ∘ₗ b ℓ h = 0 ∧ b' ℓ h ∘ₗ u ℓ h = 0 ∧ ∀ x, b' ℓ h x = 0 → u ℓ h x = 0 → x = 0) :
    Through C' C' 0 fun ℓ _ h => b ℓ h ∘ₗ b' ℓ h := by
  obtain ⟨V, hV, N, hN⟩ := alg.drazin a
  refine congr (alg.add (-1) (alg.comp hV a rfl) good) rfl fun ℓ _ h x => ?_
  have e := projector (β := b ℓ h) (β' := b' ℓ h) (up := C'.up ℓ) (down := C'.down h) (u := u ℓ h) (V := V ℓ h) (hb ℓ h) (down_up geo cal C' ℓ h) (hu ℓ h) (hN ℓ h).2.2 x
  simp only [Rat.cast_neg, Rat.cast_one, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
  exact e

include multi

variable [NumberField k]

theorem UAlg {C' : Chart X'} (good : Good C') {n : ℕ} (Z E : Fin n → Variety k) (j : ∀ a, (E a).X ⟶ X'.X) (hj : ∀ a, j a ≫ X'.f = (E a).f) (ρ : ∀ a, (E a).X ⟶ (Z a).X)
    (hρ : ∀ a, ρ a ≫ (Z a).f = (E a).f) (d : ℕ) (ih : ∀ V : Variety k, V.d < d → ∃ A : Chart V, Good A) (lt : ∀ a, (Z a).d < d) (ee : ∀ a, (E a).d = d - 1)
    (dd : X'.d = d) : Through C' C' 0 (@U k X' n Z E j hj ρ hρ d) := by
  choose A hA using fun a => ih (Z a) (lt a)
  choose B hB using fun a => ih (E a) (by have := lt a; have := ee a; omega)
  have := sum alg Finset.univ _ fun a _ => sum alg (Finset.range (d - 1 - (Z a).d)) _ fun m hm =>
    summand geo multi cal alg good (hA a) (hB a) (j a) (hj a) (ρ a) (hρ a) m (d - 1 - (Z a).d - 1 - m) (by have := lt a; have := ee a; omega)
      (by have := Finset.mem_range.1 hm; have := ee a; omega)
  exact this

theorem step' (square : St_Square) (linear : St_Linear) (blow : St_Blow) (ih : ∀ V : Variety k, V.d < X.d → ∃ A : Chart V, Good A) {β : X'.X ⟶ X.X} {n : ℕ}
    {Z E : Fin n → Variety k} {i : ∀ a, (Z a).X ⟶ X.X} {j : ∀ a, (E a).X ⟶ X'.X} {ρ : ∀ a, (E a).X ⟶ (Z a).X}
    (S : IsStep X.d X.f X'.f β (Z := fun a => (Z a).X) (E := fun a => (E a).X) (fun a => (Z a).d) (fun a => (Z a).f) (fun a => (E a).f) i j ρ)
    (ee : ∀ a, (E a).d = X.d - 1) (dd : X'.d = X.d) (C' : Chart X') (good : Good C') : ∃ C : Chart X, Good C :=
  composite geo cal C' β S.hβ dd (modification S) (projectorAlg geo cal alg good
    (UAlg geo multi cal alg good Z E j S.hj ρ S.hρ X.d ih (fun a => (S.centre a).2.1) ee dd) (@P k X X' β S.hβ) (@Q k X X' β S.hβ)
    (fun ℓ _ h => push_pull' (X := X.bar) (Y := X'.bar) (cal ℓ h) geo (UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_snd β S.hβ) ((geo.bc _ _).2 X.smooth) ((geo.bc _ _).2 X'.smooth) dd
      (geo.baseChangeModification β S.hβ (modification S))) fun ℓ _ h => blowUp_bar geo cal square linear blow S ee dd ℓ h)

theorem step (square : St_Square) (linear : St_Linear) (blow : St_Blow) {d : ℕ} (ih : ∀ V : Variety k, V.d < d → ∃ A : Chart V, Good A)
    {X X' : Scheme.{0}} {f : X ⟶ Spec (.of k)} {f' : X' ⟶ Spec (.of k)} {β} {n : ℕ} {Z E : Fin n → Scheme.{0}} {e z y}
    {i : ∀ a, Z a ⟶ X} {j : ∀ a, E a ⟶ X'} {ρ : ∀ a, E a ⟶ Z a} (S : IsStep d f f' β e z y i j ρ) (C' : Chart ⟨X', f', d, S.top⟩) (good : Good C') :
    ∃ C : Chart ⟨X, f, d, S.base⟩, Good C :=
  step' (X := ⟨X, f, d, S.base⟩) (X' := ⟨X', f', d, S.top⟩) geo multi cal alg square linear blow ih (Z := fun a => ⟨Z a, z a, e a, (S.centre a).1⟩)
    (E := fun a => ⟨E a, y a, d - 1, (S.divisor a).1⟩) S (fun _ => rfl) rfl C' good

theorem reach (square : St_Square) (linear : St_Linear) (blow : St_Blow) {d : ℕ} (ih : ∀ V : Variety k, V.d < d → ∃ A : Chart V, Good A)
    {X : Scheme.{0}} {f : X ⟶ Spec (.of k)} (R : Reach d f) : ∀ hf : IsSmoothProper d f, ∃ C : Chart ⟨X, f, d, hf⟩, Good C := by
  induction R with
  | base f hf =>
    intro hs
    exact ⟨⟨⟨_, f, d, hf⟩, 𝟙 _, CategoryTheory.Category.id_comp _, rfl, geo.id _⟩, congr (alg.id _) rfl fun ℓ _ h x =>
      pull_push_id (X := UnitarySimilitudeShimura.bc f (algebraMap k Qb)) (cal ℓ h) (UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_id _) ((geo.bc _ _).2 hs) x⟩
  | step f f' β e z y i j ρ S _ next =>
    intro _
    obtain ⟨C', good⟩ := next S.top
    exact step geo multi cal alg square linear blow ih S C' good

theorem exists_good (tower : St_Tower) (square : St_Square) (linear : St_Linear) (blow : St_Blow) (d : ℕ) : ∀ V : Variety k, V.d < d → ∃ A : Chart V, Good A := by
  induction d with
  | zero => exact fun V hV => absurd hV (Nat.not_lt_zero _)
  | succ d ih => exact fun V hV => reach geo multi cal alg square linear blow (fun W hW => ih W (by omega)) (tower k V.X V.f V.d V.smooth) V.smooth

end Motive

theorem motive : St_Geo → St_Tower → St_Multi → St_Square → St_Calc → St_Linear → St_Blow → St_Alg → St_Motive := by
  intro geo tower multi square cal linear blow alg k _ X C T t w
  obtain ⟨A, hA⟩ := Motive.exists_good geo multi cal (alg k) tower square linear blow (X.d + 1) X (Nat.lt_succ_self _)
  exact Motive.of_good geo multi (alg k) (Motive.all geo multi cal (alg k) hA C) T t w

end MainClauses.ArithmeticGeometry.ProperChow

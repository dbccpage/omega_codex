import Gln.Results.AllFields.ProperCorrespondences.Steps
import Gln.Results.Clauses.Motives.Chow.DegreeZeroCorrespondences

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits DirectSum ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (bcMap)
open CharactersWithLocalConditions (Qb)

namespace MainClauses.ArithmeticGeometry.ProperChow

open Chow (H adicCupProduct Hyper pull Total pullTotal)
open Proper (IsSmoothProper)

namespace Motive

section linear

variable {K A A' Y : Type} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup A'] [Module K A'] [AddCommGroup Y] [Module K Y]

theorem inverse {u v : Y →ₗ[K] Y} {N : ℕ} (inj : Function.Injective u) (comm : u ∘ₗ v = v ∘ₗ u)
    (pow : (u ^ (N + 1) : Module.End K Y) ∘ₗ v = (u ^ N : Module.End K Y)) (y : Y) : v (u y) = y := by
  refine (LinearMap.congr_fun comm y).symm.trans (Module.End.iterate_injective inj N ?_)
  have := LinearMap.congr_fun pow y
  rwa [pow_succ] at this

theorem projector {β : A →ₗ[K] A'} {β' : A' →ₗ[K] A} {up : A' →ₗ[K] Y} {down : Y →ₗ[K] A'} {u : A' →ₗ[K] A'} {V : Y →ₗ[K] Y} {N : ℕ}
    (hβ : β' ∘ₗ β = .id) (hπ : down ∘ₗ up = .id) (hu : u ∘ₗ β = 0 ∧ β' ∘ₗ u = 0 ∧ ∀ x, β' x = 0 → u x = 0 → x = 0)
    (pow : ((up ∘ₗ u ∘ₗ down) ^ (N + 1) : Module.End K Y) ∘ₗ V = ((up ∘ₗ u ∘ₗ down) ^ N : Module.End K Y)) (y : Y) :
    up (β (β' (down y))) = (-1 : K) • up (u (down (V y))) + up (down y) := by
  obtain ⟨U, hU⟩ : ∃ U : Module.End K Y, U = up ∘ₗ u ∘ₗ down := ⟨_, rfl⟩
  rw [← hU] at pow
  have b (x) : β' (β x) = x := LinearMap.congr_fun hβ x
  have p (x) : down (up x) = x := LinearMap.congr_fun hπ x
  have u₁ (x) : u (β x) = 0 := LinearMap.congr_fun hu.1 x
  have u₂ (x) : β' (u x) = 0 := LinearMap.congr_fun hu.2.1 x
  have val (y) : U y = up (u (down y)) := by rw [hU]; rfl
  have zero : ∀ (n : ℕ) (z : A'), β' z = 0 → (U ^ n) (up z) = 0 → z = 0 := by
    intro n
    induction n with
    | zero =>
      intro z _ e
      rw [pow_zero, Module.End.one_apply] at e
      rw [← p z, e, map_zero]
    | succ n ih =>
      intro z hz e
      rw [pow_succ, Module.End.mul_apply, val, p] at e
      exact hu.2.2 z hz (ih _ (u₂ z) e)
  have e₁ : (U ^ (N + 1)) (up (u (down (V y)))) = (U ^ (N + 1)) y := by
    have : (U ^ (N + 1)) (V y) = (U ^ N) y := LinearMap.congr_fun pow y
    rw [← val, ← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, this, ← Module.End.mul_apply, ← pow_succ']
  have e₂ : (U ^ (N + 1)) (up (down y - β (β' (down y)))) = (U ^ (N + 1)) y := by
    rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, val, val, p, map_sub, u₁, sub_zero]
  have e₃ := zero (N + 1) (down y - β (β' (down y)) - u (down (V y))) (by rw [map_sub, map_sub, b, u₂, sub_self, sub_self])
    (by rw [map_sub up, map_sub, e₁, e₂, sub_self])
  rw [← sub_eq_zero.1 e₃, map_sub, neg_one_smul]
  abel

theorem cancel {M : Type} [AddCommMonoid M] [Module K M] {t : K} (ht : t ≠ 0) {a b : M} {m n : ℕ} (c : ℕ) (e : m = n + c) (w : t ^ m • a = t ^ n • b) : t ^ c • a = b := by
  subst e
  have := congrArg ((t ^ n)⁻¹ • ·) w
  simp only [pow_add, mul_smul, inv_smul_smul₀ (pow_ne_zero n ht)] at this
  exact this

theorem eq_top {V : ℕ → Type} [∀ i, AddCommMonoid (V i)] [∀ i, Module K (V i)] (S : Submodule K (⨁ i, V i)) (mem : ∀ i x, lof K ℕ V i x ∈ S) : S = ⊤ :=
  Submodule.eq_top_iff'.2 fun x => DirectSum.induction_on (motive := fun x => x ∈ S) x S.zero_mem (fun i x => mem i x) fun _ _ a b => S.add_mem a b

end linear

attribute [local irreducible] EtaleCohomologyTheory.W

section bar

variable {ℓ : ℕ} [Fact ℓ.Prime] {h : Hyper ℓ Qb} {T X Y Z : Scheme.{0}} {d d' e : ℕ}

theorem roof_comp_pullTotal (y : Y ⟶ Spec (.of Qb)) (a : Z ⟶ X) (b : Z ⟶ Y) (π : X ⟶ T) : Chow.totalPushPull h e d y a b ∘ₗ pullTotal ℓ π = Chow.totalPushPull h e d y (a ≫ π) b := by
  refine Chow.Category.total_ext fun i x => ?_
  rw [LinearMap.comp_apply, Chow.Category.pullTotal_lof, Chow.totalPushPull, Chow.totalPushPull, toModule_lof, toModule_lof]
  split_ifs
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, Chow.Category.pull_comp]
  · rw [LinearMap.zero_apply, LinearMap.zero_apply]

theorem theta_lof (i : ℕ) (x : H ℓ X i) : theta ℓ X (lof ℚ_[ℓ] ℕ (H ℓ X) i x) = (2 : ℚ_[ℓ]) ^ i • lof ℚ_[ℓ] ℕ (H ℓ X) i x := by
  rw [theta, toModule_lof, LinearMap.smul_apply]

attribute [local irreducible] pullTotal pushTotal Chow.totalPushPull form theta mul

theorem theta_top : (⨆ m : ℕ, (theta ℓ X).eigenspace (2 ^ m)) = ⊤ :=
  eq_top _ fun i x => Submodule.mem_iSup_of_mem i (Module.End.mem_eigenspace_iff.2 (theta_lof i x))

variable (c : InverseDirectImageCalculus h)

include c

theorem adjoint {y : Y ⟶ Spec (.of Qb)} {z : Z ⟶ Spec (.of Qb)} {b : Z ⟶ Y} (w : b ≫ y = z) (hy : IsSmoothProper d y) {e' : ℕ} (ee : e' = e) (x v) :
    form h d y (pushTotal h e d y b x) v = form h e' z x (pullTotal ℓ b v) ∧ form h d y v (pushTotal h e d y b x) = form h e' z (pullTotal ℓ b v) x := by
  subst w ee
  exact c.adjoint _ b hy x v

theorem push_comp {x : X ⟶ Spec (.of Qb)} {y : Y ⟶ Spec (.of Qb)} {a : Z ⟶ Y} {b : Y ⟶ X} {s : Z ⟶ X} (hs : a ≫ b = s) (w : b ≫ x = y) (hx : IsSmoothProper d x)
    (hy : IsSmoothProper d' y) : pushTotal h e d x s = pushTotal h d' d x b ∘ₗ pushTotal h e d' y a := by
  subst w hs
  exact c.push_comp e a b hx hy

theorem pull_comp {a : X ⟶ Y} {b : Y ⟶ Z} {s : X ⟶ Z} (hs : a ≫ b = s) : pullTotal ℓ s = pullTotal ℓ a ∘ₗ pullTotal ℓ b := by
  subst hs
  exact c.pull_comp a b

theorem pull_push_id {x : X ⟶ Spec (.of Qb)} {s : X ⟶ X} (hs : s = 𝟙 X) (hx : IsSmoothProper d x) (v) : pullTotal ℓ s (pushTotal h d d x s v) = v := by
  subst hs
  rw [c.pull_id, c.push_id hx, LinearMap.id_apply, LinearMap.id_apply]

theorem push_pull (geo : St_Geo) {x : X ⟶ Spec (.of Qb)} {y : Y ⟶ Spec (.of Qb)} {π : Y ⟶ X} (w : π ≫ x = y) (hx : IsSmoothProper d x) (hy : IsSmoothProper d' y)
    (dd : d' = d) (hπ : IsModification π) : pushTotal h d d x π ∘ₗ pullTotal ℓ π = .id := by
  subst w dd
  have := c.modification (e := d') π (𝟙 X) hx (by rw [CategoryTheory.Category.id_comp]; exact (geo.pure x _).2 hx)
    (by rw [CategoryTheory.Category.id_comp]; exact (geo.pure _ _).2 hy) hπ
  rwa [CategoryTheory.Category.comp_id, c.push_id hx] at this

omit c in
theorem modification {K : Type} [Field K] {X X' : Scheme.{0}} {f : X ⟶ Spec (.of K)} {f' : X' ⟶ Spec (.of K)} {β} {n : ℕ} {Z E : Fin n → Scheme.{0}} {e z y}
    {i : ∀ a, Z a ⟶ X} {j : ∀ a, E a ⟶ X'} {ρ : ∀ a, E a ⟶ Z a} (S : IsStep d f f' β e z y i j ρ) : IsModification β :=
  S.iso.imp fun _ hW => hW.2

theorem blowUp (geo : St_Geo) (square : St_Square) (linear : St_Linear) (blow : St_Blow) {X X' : Scheme.{0}} {f : X ⟶ Spec (.of Qb)} {f' : X' ⟶ Spec (.of Qb)} {β}
    {n : ℕ} {Z E : Fin n → Scheme.{0}} {e z y} {i : ∀ a, Z a ⟶ X} {j : ∀ a, E a ⟶ X'} {ρ : ∀ a, E a ⟶ Z a} (S : IsStep d f f' β e z y i j ρ)
    (u : Total ℓ X' →ₗ[ℚ_[ℓ]] Total ℓ X') (hu : u = ∑ a, ∑ m ∈ Finset.range (d - 1 - e a), pushTotal h (d - 1) d f' (j a) ∘ₗ
      ((pullTotal ℓ (j a) ∘ₗ pushTotal h (d - 1) d f' (j a) : Module.End ℚ_[ℓ] _) ^ m) ∘ₗ pullTotal ℓ (ρ a) ∘ₗ pushTotal h (d - 1) (e a) (z a) (ρ a) ∘ₗ
      ((pullTotal ℓ (j a) ∘ₗ pushTotal h (d - 1) d f' (j a) : Module.End ℚ_[ℓ] _) ^ (d - 1 - e a - 1 - m)) ∘ₗ pullTotal ℓ (j a)) :
    u ∘ₗ pullTotal ℓ β = 0 ∧ pushTotal h d d f β ∘ₗ u = 0 ∧ ∀ x, pushTotal h d d f β x = 0 → u x = 0 → x = 0 := by
  have left := push_pull c geo S.hβ S.base S.top rfl (modification S)
  have smooth (a) : IsSmoothProper (d - 1) (j a ≫ f') := by rw [S.hj]; exact (S.divisor a).1
  have four : (4 : ℚ_[ℓ]) ≠ 0 := by norm_num
  refine blow ℚ_[ℓ] n (Total ℓ X) (Total ℓ X') (fun a => Total ℓ (Z a)) (fun a => Total ℓ (E a)) (form h d f) (form h d f') (fun a => form h (e a) (z a))
    (fun a => form h (d - 1) (y a)) (pullTotal ℓ β) (pushTotal h d d f β) (fun a => pullTotal ℓ (i a)) (fun a => pullTotal ℓ (j a)) (fun a => pushTotal h (d - 1) d f' (j a))
    (fun a => pullTotal ℓ (ρ a)) (fun a => pushTotal h (d - 1) (e a) (z a) (ρ a)) (fun a => d - 1 - e a) (fun a => theta ℓ (Z a)) (fun a => theta ℓ (E a))
    (fun a => lof ℚ_[ℓ] ℕ (H ℓ (Z a)) 0 (Chow.one ℓ (Z a))) (c.perfect S.base) (c.perfect S.top) (fun a => ⟨c.perfect (S.centre a).1, c.perfect (S.divisor a).1⟩)
    (fun x w => (adjoint c S.hβ S.base rfl x w).1) (fun a x w => (adjoint c (S.hj a) S.top rfl x w).1) (fun a x w => (adjoint c (S.hρ a) (S.centre a).1 rfl x w).1)
    left (fun a => (pull_comp c (S.w a)).symm.trans (c.pull_comp _ _)) (square ℓ S).1
    ((square ℓ S).2 (Function.LeftInverse.injective (g := pushTotal h d d f β) fun x => LinearMap.congr_fun left x)) (fun a b ab => ?_)
    (fun a => ⟨c.theta_pull _, cancel four _ (by have := (S.centre a).2.1; omega) (c.theta_push (e a) (d - 1) (z a) (ρ a)), ?_, ?_, theta_top, theta_top, ?_⟩) u hu
  · refine (linear ℓ h d (d - 1) X' (E b) f' (j b) S.top (smooth b)).2 (E a) (j a) (smooth a) ?_
    rw [(S.divisor a).2.2, (S.divisor b).2.2]
    exact (S.disjoint b a ab.symm).preimage _
  · have e₁ := cancel four 1 (by have := (S.centre a).2.1; omega) (c.theta_push d (d - 1) f' (j a)).symm
    show theta ℓ (E a) ∘ₗ pullTotal ℓ (j a) ∘ₗ pushTotal h (d - 1) d f' (j a) = (4 : ℚ_[ℓ]) • (pullTotal ℓ (j a) ∘ₗ pushTotal h (d - 1) d f' (j a)) ∘ₗ theta ℓ (E a)
    rw [← LinearMap.comp_assoc, c.theta_pull, LinearMap.comp_assoc, ← e₁, pow_one, LinearMap.comp_smul, LinearMap.comp_assoc]
  · exact (theta_lof 0 _).trans (by rw [pow_zero, one_smul])
  · exact eq_top _ fun m w => Submodule.subset_span ⟨mul w, mul (pull (ρ a) m w), c.mul_one w, c.mul_pull (ρ a) w, c.mul_push (d - 1) (ρ a) w (S.centre a).1,
      (linear ℓ h d (d - 1) X' (E a) f' (j a) S.top (smooth a)).1 (S.divisor a).2.1 m _⟩

end bar

attribute [local irreducible] pullTotal pushTotal Chow.totalPushPull form bcMap

variable {k : CharactersWithLocalConditions.Fld}

theorem congr {Y Y' : Chow.Variety k} {r s : ℤ} {u u' : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Hyper ℓ Qb → Total ℓ Y.bar →ₗ[ℚ_[ℓ]] Total ℓ Y'.bar} (a : IsAlgebraic Y Y' r @u)
    (rs : s = r) (e : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (h) x, u' ℓ h x = u ℓ h x) : IsAlgebraic Y Y' s @u' := by
  subst rs
  obtain ⟨p, hp⟩ := a
  exact ⟨p, fun ℓ _ h => (LinearMap.ext (e ℓ h)).trans (hp ℓ h)⟩

theorem smooth (Y : Chow.Variety k) : IsSmoothProper Y.d Y.f := ⟨Y.variety.1, Y.variety.isProper⟩

abbrev Family (X X' : Variety k) : Type := ∀ (ℓ : ℕ) [Fact ℓ.Prime], Hyper ℓ Qb → Total ℓ X.bar →ₗ[ℚ_[ℓ]] Total ℓ X'.bar

variable {X X' X'' : Variety k}

def Through (C : Chart X) (C' : Chart X') (r : ℤ) (u : Family X X') : Prop := IsAlgebraic C.Y C'.Y r fun ℓ _ h => C'.up ℓ ∘ₗ u ℓ h ∘ₗ C.down h

def Good (C : Chart X) : Prop := Through C C 0 fun _ _ _ => .id

def P (X X' : Variety k) (a : X'.X ⟶ X.X) (w : a ≫ X.f = X'.f) : Family X X' := fun ℓ _ _ => pullTotal (X := X.bar) (Z := X'.bar) ℓ (bcMap _ a w)

def Q (X X' : Variety k) (a : X'.X ⟶ X.X) (w : a ≫ X.f = X'.f) : Family X' X :=
  fun _ _ h => pushTotal (Y := X.bar) (Z := X'.bar) h X'.d X.d (pullback.snd X.f _) (bcMap _ a w)

variable {C : Chart X} {C' : Chart X'} {C'' : Chart X''} {r s : ℤ}

theorem Through.congr {u u' : Family X X'} (a : Through C C' r @u) (rs : s = r) (e : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (h) x, u' ℓ h x = u ℓ h x) : Through C C' s @u' :=
  Motive.congr a rs fun ℓ _ h x => congrArg (C'.up ℓ) (e ℓ h (C.down h x))

theorem sum (alg : Alg k) {ι : Type} (t : Finset ι) (u : ι → Family X X') (a : ∀ i ∈ t, Through C C' r (@u i)) : Through C C' r fun ℓ _ h => ∑ i ∈ t, u i ℓ h := by
  induction t using Finset.cons_induction with
  | empty =>
    exact congr (alg.zero C.Y C'.Y r) rfl fun ℓ _ h x => by
      beta_reduce
      rw [Finset.sum_empty, LinearMap.zero_comp, LinearMap.comp_zero]
  | cons i t hi ih =>
    exact congr (alg.add 1 (a i (Finset.mem_cons_self _ _)) (ih fun j hj => a j (Finset.mem_cons_of_mem hj))) rfl fun ℓ _ h x => by
      beta_reduce
      rw [Finset.sum_cons, LinearMap.add_comp, LinearMap.comp_add, Rat.cast_one, one_smul]

variable (geo : St_Geo) (multi : St_Multi) (cal : St_Calc) (alg : Alg k)

include geo cal in
theorem down_up (C : Chart X) (ℓ : ℕ) [Fact ℓ.Prime] (h : Hyper ℓ Qb) : C.down h ∘ₗ C.up ℓ = .id :=
  push_pull (X := X.bar) (Y := C.Y.bar) (cal ℓ h) geo (UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_snd C.π C.w) ((geo.bc _ _).2 X.smooth) ((geo.bc _ _).2 (smooth C.Y)) C.dim
    (geo.baseChangeModification C.π C.w C.modification)

include geo cal alg

theorem comp {u : Family X X'} {u' : Family X' X''} (a' : Through C' C'' s @u') (a : Through C C' r @u) : Through C C'' (r + s) fun ℓ _ h => u' ℓ h ∘ₗ u ℓ h :=
  congr (alg.comp a a' rfl) rfl fun ℓ _ h x => congrArg (fun v => C''.up ℓ (u' ℓ h v)) (LinearMap.congr_fun (down_up geo cal C' ℓ h) (u ℓ h (C.down h x))).symm

theorem pow (good : Good C) {u : Family X X} (a : Through C C 1 @u) (m : ℕ) : Through C C m fun ℓ _ h => (u ℓ h ^ m : Module.End ℚ_[ℓ] _) := by
  induction m with
  | zero => exact Through.congr good rfl fun ℓ _ h x => by rw [pow_zero]; rfl
  | succ m ih => exact (comp geo cal alg ih a).congr (by push_cast; ring) fun ℓ _ h x => by rw [pow_succ]; rfl

include multi

omit cal in
theorem of_good [NumberField k] (good : Good C) (T : Chow.Variety k) (t : T.X ⟶ X.X) (w : t ≫ X.f = T.f) :
    IsAlgebraic C.Y T 0 fun ℓ _ h => pullTotal (X := X.bar) (Z := T.bar) ℓ (bcMap _ t w) ∘ₗ C.down h := by
  have := X.smooth.2
  have : IsProper (C.π ≫ X.f) := by rw [C.w]; exact (smooth C.Y).2
  obtain ⟨c, hc, bij⟩ := multi k T C.Y X.X X.f t C.π X.smooth.2 w C.w (geo.surjective C.π (IsProper.of_comp C.π X.f) C.modification)
  obtain ⟨v, hv, N, hN⟩ := alg.drazin (alg.roof (Y := T) (Y' := T) ⟨c.Z, c.g, c.b, c.b, c.hb, c.hb, c.e, c.pure, c.degree⟩)
  refine congr (alg.comp (alg.comp good (alg.roof c) rfl) hv rfl) rfl fun ℓ _ h x => ?_
  have sq : bcMap (algebraMap k Qb) c.b c.hb ≫ bcMap _ t w = bcMap _ c.a c.ha ≫ bcMap _ C.π C.w :=
    (UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_comp _ _ _ _ (by rw [CategoryTheory.Category.assoc, w, c.hb])).trans ((UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_congr hc.symm _ _).trans
      (UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_comp _ _ _ _ (by rw [CategoryTheory.Category.assoc, C.w, c.ha])).symm)
  have e₁ := roof_comp_pullTotal (h := h) (e := c.e) (d := T.d) (T := X.bar) (X := T.bar) (Y := T.bar) (Z := UnitarySimilitudeShimura.bc c.g (algebraMap k Qb)) (pullback.snd T.f _)
    (bcMap _ c.b c.hb) (bcMap _ c.b c.hb) (bcMap _ t w)
  have e₂ := roof_comp_pullTotal (h := h) (e := c.e) (d := T.d) (T := X.bar) (X := C.Y.bar) (Y := T.bar) (Z := UnitarySimilitudeShimura.bc c.g (algebraMap k Qb)) (pullback.snd T.f _)
    (bcMap _ c.a c.ha) (bcMap _ c.b c.hb) (bcMap _ C.π C.w)
  rw [sq, ← e₂] at e₁
  exact (inverse (bij ℓ h).1 (hN ℓ h).1 (hN ℓ h).2.2 _).symm.trans (congrArg (v ℓ h) (LinearMap.congr_fun e₁ (C.down h x)))

variable [NumberField k]

theorem pullAlg (good : Good C) (C' : Chart X') (a : X'.X ⟶ X.X) (w : a ≫ X.f = X'.f) : Through C C' 0 (@P k X X' a w) :=
  congr (of_good geo multi alg good C'.Y (C'.π ≫ a) (by rw [CategoryTheory.Category.assoc, w, C'.w])) rfl fun ℓ _ h x =>
    (LinearMap.congr_fun (pull_comp (X := C'.Y.bar) (Y := X'.bar) (Z := X.bar) (cal ℓ h) (UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_comp C'.π a C'.w w _)) (C.down h x)).symm

theorem pushAlg (good : Good C) (C' : Chart X') (a : X'.X ⟶ X.X) (w : a ≫ X.f = X'.f) (s : ℤ) (hs : s + X'.d = X.d) : Through C' C s (@Q k X X' a w) := by
  refine alg.transpose (pullAlg geo multi cal alg good C' a w) (by rw [C.dim, C'.dim, hs, zero_add]) fun ℓ _ h x v => ?_
  have e₁ := (adjoint (Y := X'.bar) (Z := C'.Y.bar) (cal ℓ h) (UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_snd C'.π C'.w) ((geo.bc _ _).2 X'.smooth) C'.dim v (P X X' a w ℓ h (C.down h x))).2
  have e₂ := (adjoint (Y := X.bar) (Z := X'.bar) (cal ℓ h) (UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_snd a w) ((geo.bc _ _).2 X.smooth) (rfl : X'.d = X'.d) (C'.down h v) (C.down h x)).2
  have e₃ := (adjoint (Y := X.bar) (Z := C.Y.bar) (cal ℓ h) (UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_snd C.π C.w) ((geo.bc _ _).2 X.smooth) C.dim x (Q X X' a w ℓ h (C'.down h v))).1
  exact e₁.symm.trans (e₂.symm.trans e₃)

theorem all (good : Good C) (D : Chart X) : Good D :=
  (comp geo cal alg (pullAlg geo multi cal alg good D (𝟙 _) (CategoryTheory.Category.id_comp _))
    (pushAlg geo multi cal alg good D (𝟙 _) (CategoryTheory.Category.id_comp _) 0 (zero_add _))).congr rfl fun ℓ _ h x =>
      (pull_push_id (X := X.bar) (cal ℓ h) (UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_id _) ((geo.bc _ _).2 X.smooth) x).symm

theorem summand {Z E : Variety k} (good : Good C) {A : Chart Z} (gZ : Good A) {B : Chart E} (gE : Good B) (j : E.X ⟶ X.X) (hj : j ≫ X.f = E.f) (ρ : E.X ⟶ Z.X)
    (hρ : ρ ≫ Z.f = E.f) (m m' : ℕ) (dim : 1 + E.d = X.d) (deg : m + m' + 1 + Z.d = E.d) :
    Through C C 0 fun ℓ _ h => Q X E j hj ℓ h ∘ₗ ((P X E j hj ℓ h ∘ₗ Q X E j hj ℓ h : Module.End ℚ_[ℓ] _) ^ m) ∘ₗ P Z E ρ hρ ℓ h ∘ₗ Q Z E ρ hρ ℓ h ∘ₗ
      ((P X E j hj ℓ h ∘ₗ Q X E j hj ℓ h : Module.End ℚ_[ℓ] _) ^ m') ∘ₗ P X E j hj ℓ h := by
  have a₁ := pullAlg geo multi cal alg good B j hj
  have a₂ := pushAlg geo multi cal alg good B j hj 1 (by omega)
  have a₃ := pow geo cal alg gE (comp geo cal alg a₁ a₂)
  exact (comp geo cal alg a₂ (comp geo cal alg (a₃ m) (comp geo cal alg (pullAlg geo multi cal alg gZ B ρ hρ)
    (comp geo cal alg (pushAlg geo multi cal alg gZ B ρ hρ (Z.d - E.d) (by omega)) (comp geo cal alg (a₃ m') a₁))))).congr (by omega) fun _ _ _ _ => rfl

end Motive

end MainClauses.ArithmeticGeometry.ProperChow

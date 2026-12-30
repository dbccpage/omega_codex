import Gln.Reciprocity.RegularWeight.Statements.WeightChange.EulerLengths
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.EquivariantCochains.Defs
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
structure ComplexTower₂ (R : ℕ → Type) [∀ n, CommRing (R n)] : Type 1 where
  X : ∀ n, ℕ → NonnegCochainComplex (R n)
  tr : ∀ n {i i' : ℕ}, i ≤ i' → NonnegCochainMap (X n i') (X n i)
  tr_id : ∀ n i j v, (tr n (le_refl i)).f j v = v
  tr_tr : ∀ n {i i' i'' : ℕ} (h : i ≤ i') (h' : i' ≤ i'') j v, (tr n h).f j ((tr n h').f j v) = (tr n (h.trans h')).f j v

section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] (U : Ultrafilter ℕ)
def ComplexCohomology {S : Type} [CommRing S] (C : NonnegCochainComplex S) (j : ℕ) : Type := C.H j
instance {S : Type} [CommRing S] (C : NonnegCochainComplex S) (j : ℕ) : AddCommGroup (ComplexCohomology C j) := Submodule.Quotient.addCommGroup _
instance {S : Type} [CommRing S] (C : NonnegCochainComplex S) (j : ℕ) : Module S (ComplexCohomology C j) := Submodule.Quotient.module _
def hm {S : Type} [CommRing S] {C C' : NonnegCochainComplex S} (f : NonnegCochainMap C C') (j : ℕ) : ComplexCohomology C j →ₗ[S] ComplexCohomology C' j := f.hmap j
def ComplexTower₂.UltraproductCohomology₂ (T : ComplexTower₂ R) (j i : ℕ) : Type := UPr U R fun n => ComplexCohomology (T.X n i) j
instance (T : ComplexTower₂ R) (j i : ℕ) : AddCommGroup (T.UltraproductCohomology₂ U j i) := Submodule.Quotient.addCommGroup _
instance (T : ComplexTower₂ R) (j i : ℕ) : Module (∀ n, R n) (T.UltraproductCohomology₂ U j i) := Submodule.Quotient.module _
def upH {T T' : ComplexTower₂ R} {i i' : ℕ} (f : ∀ n, NonnegCochainMap (T.X n i) (T'.X n i')) (j : ℕ) : T.UltraproductCohomology₂ U j i →ₗ[∀ n, R n] T'.UltraproductCohomology₂ U j i' :=
  ChangeOfWeight.Pk.upMap U fun n => hm (f n) j
def ComplexTower₂.LimitCohomologySubmodule (T : ComplexTower₂ R) (j : ℕ) : Submodule (∀ n, R n) (∀ i, T.UltraproductCohomology₂ U j i) where
  carrier := {x | ∀ i i' (h : i ≤ i'), upH U (fun n => T.tr n h) j (x i') = x i}
  add_mem' := fun {x y} hx hy i i' h => by rw [Pi.add_apply, map_add, hx i i' h, hy i i' h]; rfl
  zero_mem' := fun i i' h => map_zero _
  smul_mem' := fun c x hx i i' h => by rw [Pi.smul_apply, map_smul, hx i i' h]; rfl
def ComplexTower₂.L (T : ComplexTower₂ R) (j : ℕ) : Type := T.LimitCohomologySubmodule U j
instance (T : ComplexTower₂ R) (j : ℕ) : AddCommGroup (T.L U j) := Submodule.addCommGroup _
instance (T : ComplexTower₂ R) (j : ℕ) : Module (∀ n, R n) (T.L U j) := Submodule.module _
def ComplexTower₂.Bdd (T : ComplexTower₂ R) : Prop := ∀ i j, ∃ c : ℕ, ∀ᶠ n in (U : Filter ℕ), Finite (ComplexCohomology (T.X n i) j) ∧ Nat.card (ComplexCohomology (T.X n i) j) ≤ c
def ComplexTower₂.Top (T : ComplexTower₂ R) (D : ℕ) : Prop := ∀ i j, D < j → ∀ᶠ n in (U : Filter ℕ), Subsingleton (ComplexCohomology (T.X n i) j)
def ComplexTower₂.KillsCohomology₂ (T : ComplexTower₂ R) (j : ℕ) (b : ∀ n, R n) : Prop := ∀ i, ∀ᶠ n in (U : Filter ℕ), ∀ x : ComplexCohomology (T.X n i) j, b n • x = 0
def ComplexTower₂.Nil (T : ComplexTower₂ R) (x : ∀ n, R n) : Prop := ∀ i, ∃ e : ℕ, ∀ᶠ n in (U : Filter ℕ), ∀ j (v : (T.X n i).X j), x n ^ e • v = 0
def ComplexTower₂.OccursInCohomology (T : ComplexTower₂ R) (z : Ideal (∀ n, R n)) : Prop := ∀ b, (∀ j, T.KillsCohomology₂ U j b) → b ∈ z
structure ComplexTower₂.Hom (T T' : ComplexTower₂ R) : Type where
  σ : ℕ → ℕ
  mono : Monotone σ
  f : ∀ n i, NonnegCochainMap (T.X n (σ i)) (T'.X n i)
  comm : ∀ n {i i' : ℕ} (h : i ≤ i') j v, (f n i).f j ((T.tr n (mono h)).f j v) = (T'.tr n h).f j ((f n i').f j v)
variable {U}
theorem cohomologyMap_comp₅ {S : Type} [CommRing S] {C C' C'' : NonnegCochainComplex S} (f : NonnegCochainMap C C') (g : NonnegCochainMap C' C'') (j : ℕ) (x : ComplexCohomology C j) :
    hm g j (hm f j x) = hm (g.comp f) j x := by
  induction x using Submodule.Quotient.induction_on; rfl
theorem cohomologyMap_congr₃ {S : Type} [CommRing S] {C C' : NonnegCochainComplex S} (f g : NonnegCochainMap C C') (j : ℕ) (h : ∀ v, f.f j v = g.f j v) (x : ComplexCohomology C j) :
    hm f j x = hm g j x := by
  induction x using Submodule.Quotient.induction_on with
  | H v => exact congrArg Submodule.Quotient.mk (Subtype.ext (h v))
variable (U)
def ComplexTower₂.Hom.lm {T T' : ComplexTower₂ R} (φ : T.Hom T') (j : ℕ) : T.L U j →ₗ[∀ n, R n] T'.L U j where
  toFun x := ⟨fun i => upH U (fun n => φ.f n i) j (x.1 (φ.σ i)), fun i i' h => by
    beta_reduce
    rw [← x.2 (φ.σ i) (φ.σ i') (φ.mono h)]
    induction x.1 (φ.σ i') using Submodule.Quotient.induction_on with
    | H v =>
      refine congrArg Submodule.Quotient.mk (funext fun n => ?_)
      show hm (T'.tr n h) j (hm (φ.f n i') j (v n)) = hm (φ.f n i) j (hm (T.tr n (φ.mono h)) j (v n))
      rw [cohomologyMap_comp₅, cohomologyMap_comp₅]
      exact cohomologyMap_congr₃ _ _ j (fun w => (φ.comm n h j w).symm) _⟩
  map_add' x y := Subtype.ext (funext fun i => map_add _ _ _)
  map_smul' c x := Subtype.ext (funext fun i => (upH U (fun n => φ.f n i) j).map_smul c (x.1 (φ.σ i)))
def mulC {S : Type} [CommRing S] (C : NonnegCochainComplex S) (b : S) : NonnegCochainMap C C where
  f j := b • LinearMap.id
  comm j v := by simp only [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.map_smul]
def ComplexTower₂.cone (T : ComplexTower₂ R) (θ : ∀ n, R n) : ComplexTower₂ R where
  X n i := (T.X n i).cone (mulC _ (θ n))
  tr n _ _ h := NonnegCochainMap.coneMap (T.tr n h) fun j v => by simp [mulC]
  tr_id n i j v := by
    obtain ⟨a, b⟩ := v
    refine Prod.ext (T.tr_id n i j a) ?_
    cases j with
    | zero => rfl
    | succ k => exact T.tr_id n i k b
  tr_tr n _ _ _ h h' j v := by
    obtain ⟨a, b⟩ := v
    refine Prod.ext (T.tr_tr n h h' j a) ?_
    cases j with
    | zero => rfl
    | succ k => exact T.tr_tr n h h' k b
def ComplexTower₂.Hom.cone {T T' : ComplexTower₂ R} (φ : T.Hom T') (θ : ∀ n, R n) : (T.cone θ).Hom (T'.cone θ) where
  σ := φ.σ
  mono := φ.mono
  f n i := NonnegCochainMap.coneMap (φ.f n i) fun j v => by simp [mulC]
  comm n _ _ h j v := by
    obtain ⟨a, b⟩ := v
    refine Prod.ext (φ.comm n h j a) ?_
    cases j with
    | zero => rfl
    | succ k => exact φ.comm n h k b
def complexRestrictScalars {S S' : Type} [CommRing S] [CommRing S'] (ρ : S' →+* S) (C : NonnegCochainComplex S) : NonnegCochainComplex S' where
  X := C.X
  md j := Module.compHom (C.X j) ρ
  d j := letI := Module.compHom (C.X j) ρ; letI := Module.compHom (C.X (j + 1)) ρ
    { toFun := C.d j, map_add' := map_add _, map_smul' := fun c v => (C.d j).map_smul (ρ c) v }
  dd := C.dd
def cochainMapRestrictScalars {S S' : Type} [CommRing S] [CommRing S'] (ρ : S' →+* S) {C C' : NonnegCochainComplex S} (f : NonnegCochainMap C C') :
    NonnegCochainMap (complexRestrictScalars ρ C) (complexRestrictScalars ρ C') where
  f j := { toFun := f.f j, map_add' := map_add _, map_smul' := fun c v => (f.f j).map_smul (ρ c) v }
  comm := f.comm
def ComplexTower₂.res {R' : ℕ → Type} [∀ n, CommRing (R' n)] (ρ : ∀ n, R' n →+* R n) (T : ComplexTower₂ R) : ComplexTower₂ R' where
  X n i := complexRestrictScalars (ρ n) (T.X n i)
  tr n _ _ h := cochainMapRestrictScalars (ρ n) (T.tr n h)
  tr_id := T.tr_id
  tr_tr := T.tr_tr
structure ComplexTower₂.Ses {T₁ T₂ T₃ : ComplexTower₂ R} (f : T₁.Hom T₂) (g : T₂.Hom T₃) : Prop where
  cf : Tendsto f.σ atTop atTop
  cg : Tendsto g.σ atTop atTop
  zero : ∀ i, ∀ᶠ n in (U : Filter ℕ), ∀ j v, (g.f n i).f j ((f.f n (g.σ i)).f j v) = 0
  surj : ∀ i, ∀ᶠ n in (U : Filter ℕ), ∀ j, Function.Surjective ((g.f n i).f j)
  mid : ∀ i, ∃ (i' : ℕ) (h : i ≤ g.σ i'), ∀ᶠ n in (U : Filter ℕ), ∀ j v, (g.f n i').f j v = 0 →
    ∃ w, (f.f n i).f j w = (T₂.tr n h).f j v
  inj : ∀ i, ∃ (i' : ℕ) (h : i ≤ f.σ i'), ∀ᶠ n in (U : Filter ℕ), ∀ j v, (f.f n i').f j v = 0 → (T₁.tr n h).f j v = 0
def ComplexTower₂.Onto (T : ComplexTower₂ R) : Prop := ∀ i i' (h : i ≤ i'), ∀ᶠ n in (U : Filter ℕ), ∀ j, Function.Surjective ((T.tr n h).f j)
def ComplexTower₂.Hom.IsEventualQuasiIso {T T' : ComplexTower₂ R} (φ : T.Hom T') : Prop :=
  φ.σ = id ∧ ∀ i, ∀ᶠ n in (U : Filter ℕ), ∀ j, Function.Bijective (hm (φ.f n i) j)
end

section
variable {T : Type} [CommRing T]
def ZeroAt (z : Ideal T) (M : Type) [AddCommGroup M] [Module T M] : Prop := ∀ x : M, ∃ b ∉ z, b • x = 0
def TorsAt (z : Ideal T) (s : T) (M : Type) [AddCommGroup M] [Module T M] : Prop := ∀ x : M, ∃ b ∉ z, ∃ e : ℕ, (b * s ^ e) • x = 0
def RegAt (z : Ideal T) (s : T) (M : Type) [AddCommGroup M] [Module T M] : Prop :=
  ∀ x : M, s • x = 0 → ∃ b ∉ z, b • x = 0
def IsFiniteUpToPower {A : Type} [CommRing A] (α : A →+* T) (p : ℕ) (M : Type) [AddCommGroup M] [Module T M] : Prop :=
  ∃ (c r : ℕ) (y : Fin r → M), ∀ x : M, ∃ a : Fin r → A, (p : T) ^ c • x = ∑ k, α (a k) • y k
end
end Classicality
end
end
section

open ChangeOfWeight Filter

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
def ForallRingSeqUltrafilter (P : ∀ (R : ℕ → Type) [∀ n, CommRing (R n)], Ultrafilter ℕ → Prop) : Prop :=
  ∀ (R : ℕ → Type) [∀ n, CommRing (R n)] (U : Ultrafilter ℕ), P R U
structure Wang {T : Type} [CommRing T] (N N' : ℕ → Type) [∀ q, AddCommGroup (N q)] [∀ q, Module T (N q)]
    [∀ q, AddCommGroup (N' q)] [∀ q, Module T (N' q)] (x : T) : Prop where
  ex : ∃ (a : ∀ q, N' q →ₗ[T] N q) (d : ∀ q, N q →ₗ[T] N' (q + 1)), Function.Injective (a 0) ∧ ∀ q,
    (∀ v, v ∈ LinearMap.range (a q) ↔ x • v = 0) ∧ (∀ v, d q v = 0 ↔ ∃ w, v = x • w) ∧
    LinearMap.range (d q) = LinearMap.ker (a (q + 1))
def ComplexTower₂.IsClosedInLimit {R : ℕ → Type} [∀ n, CommRing (R n)] (U : Ultrafilter ℕ) (T : ComplexTower₂ R) (j : ℕ) (S : Set (T.L U j)) : Prop :=
  ∀ x : T.L U j, (∀ i, ∃ y ∈ S, y.1 i = x.1 i) → x ∈ S
namespace T
def TowerLongExactSequence : Prop := ForallRingSeqUltrafilter fun R _ U => ∀ (T₁ T₂ T₃ : ComplexTower₂ R) (f : T₁.Hom T₂) (g : T₂.Hom T₃), ComplexTower₂.Ses U f g →
  T₁.Bdd U → T₂.Bdd U → T₃.Bdd U → T₁.Onto U → T₂.Onto U → T₃.Onto U →
  ∃ δ : ∀ j, T₃.L U j →ₗ[∀ n, R n] T₁.L U (j + 1), Function.Injective (f.lm U 0) ∧ ∀ j,
    LinearMap.range (f.lm U j) = LinearMap.ker (g.lm U j) ∧ LinearMap.range (g.lm U j) = LinearMap.ker (δ j) ∧
    LinearMap.range (δ j) = LinearMap.ker (f.lm U (j + 1))
def TwLaw : Prop := ForallRingSeqUltrafilter fun R _ U =>
  (∀ (T₁ T₂ T₃ : ComplexTower₂ R) (f : T₁.Hom T₂) (g : T₂.Hom T₃) (h : T₁.Hom T₃),
    (∀ i, ∃ (i' : ℕ) (h₁ : f.σ (g.σ i) ≤ i') (h₂ : h.σ i ≤ i'), ∀ᶠ n in (U : Filter ℕ), ∀ j v,
      hm (g.f n i) j (hm (f.f n (g.σ i)) j (hm (T₁.tr n h₁) j v)) = hm (h.f n i) j (hm (T₁.tr n h₂) j v)) →
    ∀ j x, g.lm U j (f.lm U j x) = h.lm U j x) ∧
  (∀ (T : ComplexTower₂ R) (f : T.Hom T) (b : ∀ n, R n), (∀ i, ∃ h : i ≤ f.σ i, ∀ᶠ n in (U : Filter ℕ), ∀ j v,
      hm (f.f n i) j v = b n • hm (T.tr n h) j v) → ∀ j x, f.lm U j x = b • x) ∧
  (∀ (T T' : ComplexTower₂ R) (f : T.Hom T'), f.IsEventualQuasiIso U → (∀ j, Function.Bijective (f.lm U j)) ∧ (T.Bdd U ↔ T'.Bdd U) ∧
    (∀ D, T.Top U D ↔ T'.Top U D) ∧ (∀ j b, T.KillsCohomology₂ U j b ↔ T'.KillsCohomology₂ U j b) ∧ ∀ θ, (f.cone θ).IsEventualQuasiIso U) ∧
  (∀ (T : ComplexTower₂ R) j b, T.KillsCohomology₂ U j b → ∀ x : T.L U j, b • x = 0) ∧
  (∀ (T : ComplexTower₂ R) θ, (T.Bdd U → (T.cone θ).Bdd U) ∧ (T.Onto U → (T.cone θ).Onto U) ∧ (∀ D, T.Top U D → (T.cone θ).Top U (D + 1)) ∧
    (∀ x, T.Nil U x → (T.cone θ).Nil U x) ∧ (∀ j, (T.cone θ).KillsCohomology₂ U j θ) ∧ (∀ b, T.KillsCohomology₂ U 0 b → (T.cone θ).KillsCohomology₂ U 0 b) ∧
    (∀ j b b', T.KillsCohomology₂ U j b → T.KillsCohomology₂ U (j + 1) b' → (T.cone θ).KillsCohomology₂ U (j + 1) (b * b')) ∧
    (T.Bdd U → Wang (fun q => T.L U q) (fun q => (T.cone θ).L U q) θ)) ∧
  (∀ (T₁ T₂ T₃ : ComplexTower₂ R) (f : T₁.Hom T₂) (g : T₂.Hom T₃) θ, ComplexTower₂.Ses U f g → ComplexTower₂.Ses U (f.cone θ) (g.cone θ)) ∧
  ∀ (R' : ℕ → Type) [∀ n, CommRing (R' n)] (ρ : ∀ n, R' n →+* R n) (T : ComplexTower₂ R),
    (T.Bdd U ↔ (T.res ρ).Bdd U) ∧ (∀ D, T.Top U D ↔ (T.res ρ).Top U D) ∧ (∀ j b, (T.res ρ).KillsCohomology₂ U j b ↔ T.KillsCohomology₂ U j fun n => ρ n (b n)) ∧
    (∀ j, ∃ e : (T.res ρ).L U j ≃+ T.L U j, ∀ (b : ∀ n, R' n) x, e (b • x) = (fun n => ρ n (b n) : ∀ n, R n) • e x) ∧
    ∀ θ j, ∃ e : ((T.res ρ).cone θ).L U j ≃+ (T.cone fun n => ρ n (θ n)).L U j,
      ∀ (b : ∀ n, R' n) x, e (b • x) = (fun n => ρ n (b n) : ∀ n, R n) • e x
def TowerSmallSlope : Prop := ForallRingSeqUltrafilter fun R _ U => ∀ (T : ComplexTower₂ R) (t ϖ v v' : ∀ n, R n) (a h : ℕ) (ψ : T.Hom T), h < a → v * v' = 1 →
  T.Nil U ϖ → T.Onto U → T.Bdd U → (∀ i, ∃ hi : i ≤ ψ.σ i, ∀ᶠ n in (U : Filter ℕ), ∀ j x,
    t n • (T.tr n hi).f j x = ϖ n ^ a • (ψ.f n i).f j x) →
  ∀ j (x : (T.cone (t - ϖ ^ h * v)).L U j), ϖ ^ h • x = 0
def TwFin : Prop := ForallRingSeqUltrafilter fun R _ U => ∀ (A : Type) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] (α : A →+* ∀ n, R n) (T₁ T T₀ : ComplexTower₂ R) (f : T₁.Hom T) (g : T.Hom T₀)
  (ψ : T₁.Hom T) (t : ∀ n, R n) (ϖ : A) (v : Aˣ) (a h e p : ℕ) (w : Aˣ), h < a → (p : A) = ϖ ^ e * w → 0 < e →
  ϖ ∈ IsLocalRing.maximalIdeal A → ComplexTower₂.Ses U f g → T₁.Bdd U → T.Bdd U → T₀.Bdd U → T₁.Onto U → T.Onto U → T₀.Onto U →
  (∀ x ∈ IsLocalRing.maximalIdeal A, T.Nil U (α x)) →
  (∀ i, ∃ (i' : ℕ) (h₁ : f.σ i ≤ i') (h₂ : ψ.σ i ≤ i'), ∀ᶠ n in (U : Filter ℕ), ∀ j x,
    t n • (f.f n i).f j ((T₁.tr n h₁).f j x) = α ϖ n ^ a • (ψ.f n i).f j ((T₁.tr n h₂).f j x)) →
  (∀ j, IsFiniteUpToPower α 1 ((T₀.cone (t - α (ϖ ^ h * v))).L U j)) → ∀ j, IsFiniteUpToPower α p ((T.cone (t - α (ϖ ^ h * v))).L U j)
def TowerNakayama : Prop := ForallRingSeqUltrafilter fun R _ U => ∀ (A : Type) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] (α : A →+* ∀ n, R n) (T : ComplexTower₂ R) (x : A) (j : ℕ),
  x ∈ IsLocalRing.maximalIdeal A → T.Bdd U → (∀ y ∈ IsLocalRing.maximalIdeal A, T.Nil U (α y)) →
  (∃ (r : ℕ) (y : Fin r → T.L U j), ∀ z : T.L U j, ∃ (a : Fin r → A) (z' : T.L U j), z = ∑ k, α (a k) • y k + α x • z') →
  IsFiniteUpToPower α 1 (T.L U j)
def TwDep : Prop := ForallRingSeqUltrafilter fun R _ U => ∀ (T : ComplexTower₂ R) (j : ℕ), T.Bdd U →
  (∀ i, ∃ (i' : ℕ) (h : i ≤ i'), ∀ y : T.UltraproductCohomology₂ U j i', ∃ x : T.L U j, x.1 i = upH U (fun n => T.tr n h) j y) ∧
  (∀ S : AddSubgroup (T.L U j), T.IsClosedInLimit U j S → S.FiniteIndex → ∃ i, ∀ x : T.L U j, x.1 i = 0 → x ∈ S) ∧
  (∀ (T' : ComplexTower₂ R) (f : T'.Hom T), T'.Bdd U → Tendsto f.σ atTop atTop → T.IsClosedInLimit U j (Set.range (f.lm U j))) ∧
  (∀ (b : ∀ n, R n) (S : AddSubgroup (T.L U j)), T.IsClosedInLimit U j S → T.IsClosedInLimit U j ((b • ·) '' S) ∧ T.IsClosedInLimit U j ((b • ·) ⁻¹' S) ∧
    ∀ S' : AddSubgroup (T.L U j), T.IsClosedInLimit U j S' → T.IsClosedInLimit U j (S ⊔ S' : AddSubgroup _)) ∧
  ∀ (A : Type) [CommRing A] [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    (α : A →+* ∀ n, R n) (r : ℕ) (y : Fin r → T.L U j), (∀ x ∈ IsLocalRing.maximalIdeal A, T.Nil U (α x)) →
    T.IsClosedInLimit U j {x | ∃ a : Fin r → A, x = ∑ k, α (a k) • y k}
def ConsecutiveDegreesOfWangSequences : Prop := ∀ (T : Type) [CommRing T] (I z : Ideal T) [z.IsPrime] (r d : ℕ) (N : ℕ → ℕ → Type)
  [∀ j q, AddCommGroup (N j q)] [∀ j q, Module T (N j q)] (x : ℕ → T) (D : ℕ), IsNoetherianRing (T ⧸ I) → I ≤ z →
  (∀ j q, Module.Finite T (N j q) ∧ ∀ a ∈ I, ∀ v : N j q, a • v = 0) → (∀ q, D < q → Subsingleton (N 0 q)) →
  (z.map (Ideal.Quotient.mk I)).height ≤ d → (∀ j < r, x j ∈ z ∧ Wang (N j) (N (j + 1)) (x j)) →
  (∃ q, ¬ ZeroAt z (N r q)) → ∃ c, ∀ q, c ≤ q → q + d ≤ c + r → ¬ ZeroAt z (N r q)
def DichotomySecondBranch : Prop := ∀ (T : Type) [CommRing T] (I z : Ideal T) [z.IsPrime] (s : T) (Nc N' N Pc P Nc' : Type)
  [AddCommGroup Nc] [Module T Nc] [AddCommGroup N'] [Module T N'] [AddCommGroup N] [Module T N] [AddCommGroup Pc] [Module T Pc]
  [AddCommGroup P] [Module T P] [AddCommGroup Nc'] [Module T Nc'] (i : Nc →ₗ[T] N') (j : N' →ₗ[T] N) (π : N' →ₗ[T] Pc)
  (δ : Pc →ₗ[T] Nc') (ρ : N →ₗ[T] P) (κ : Pc →ₗ[T] P) (P₀ : Submodule T Pc), IsNoetherianRing (T ⧸ I) → I ≤ z → s ∈ z →
  Module.Finite T N → (∀ a ∈ I, ∀ v : N, a • v = 0) → LinearMap.range i = LinearMap.ker π → LinearMap.range π = LinearMap.ker δ →
  (∀ v, ρ (j v) = κ (π v)) → ZeroAt z Nc' → RegAt z s N → TorsAt z s P₀ → ¬ ZeroAt z (P₀.map κ) →
  ∃ 𝔮 : Ideal T, 𝔮.IsPrime ∧ 𝔮 ≤ z ∧ s ∉ 𝔮 ∧ ¬ ZeroAt 𝔮 (LinearMap.range (j ∘ₗ i))
def NotTors : Prop := ∀ (T : Type) [CommRing T] (I z : Ideal T) [z.IsPrime] (s : T) (N : Type) [AddCommGroup N] [Module T N],
  IsNoetherianRing (T ⧸ I) → I ≤ z → Module.Finite T N → (∀ a ∈ I, ∀ v : N, a • v = 0) → ¬ TorsAt z s N →
  ∃ 𝔮 : Ideal T, 𝔮.IsPrime ∧ 𝔮 ≤ z ∧ s ∉ 𝔮 ∧ ¬ ZeroAt 𝔮 N
def FibreNonvanishing : Prop := ∀ (T : Type) [CommRing T] (I : Ideal T) (s p : T) (N : Type) [AddCommGroup N] [Module T N] (H : Submodule T N),
  IsNoetherianRing (T ⧸ I) → Module.Finite T N → (∀ a ∈ I, ∀ v : N, a • v = 0) → IsUnit p → (∀ k > 0, IsUnit (p ^ k - 1)) →
  ∀ᶠ k in atTop, ∀ y : Ideal T, y.IsPrime → s - p ^ k ∈ y → ¬ ZeroAt y H →
    ¬ ZeroAt y (H.map (Ideal.span {s - p ^ k} • ⊤ : Submodule T N).mkQ)
end T
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
structure HeckeMonoidDatum (Γ 𝒢 σ : Type) [Group Γ] [Group 𝒢] : Type where
  ι : Γ →* 𝒢
  K : Subgroup 𝒢
  Δ : Submonoid 𝒢
  le : ∀ k ∈ K, k ∈ Δ
  t : σ → Δ
  rep : σ → Finset Δ
  dc : ∀ a, ∀ x ∈ rep a, ∃ k ∈ K, ∃ k' ∈ K, (x : 𝒢) = k * t a * k'
  uniq : ∀ a, ∀ k ∈ K, ∃! x, x ∈ rep a ∧ (x : 𝒢)⁻¹ * (k * t a) ∈ K
  comm : ∀ a b, ∃ e : rep a × rep b ≃ rep b × rep a, ∀ z, ((z.1 : Δ) * z.2 : 𝒢)⁻¹ * (((e z).1 : Δ) * ((e z).2 : Δ) : 𝒢) ∈ K

def evC {R E σ : Type} [CommRing R] [Ring E] [Algebra R E] (u : σ → E) (h : ∀ a b, Commute (u a) (u b)) : MvPolynomial σ R →ₐ[R] E :=
  letI : CommRing (Algebra.adjoin R (Set.range u)) :=
    Algebra.adjoinCommRingOfComm R (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ -; exact h a b)
  (Subalgebra.val _).comp (MvPolynomial.aeval fun a => (⟨u a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ : Algebra.adjoin R (Set.range u)))
theorem evalCommuting_X {R E σ : Type} [CommRing R] [Ring E] [Algebra R E] (u : σ → E) (h : ∀ a b, Commute (u a) (u b)) (a : σ) :
    evC (R := R) u h (MvPolynomial.X a) = u a := by simp [evC]

section
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ)
def fm {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (φ : M →ₗ[A] N) :
    (F.obj (ModuleCat.of A M)).V →ₗ[R] (F.obj (ModuleCat.of A N)).V := (F.map (ModuleCat.ofHom φ)).hom.toLinearMap
theorem functorMap_comp₂ {M N L : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup L] [Module A L]
    (φ : M →ₗ[A] N) (ψ : N →ₗ[A] L) (v) : fm F ψ (fm F φ v) = fm F (ψ ∘ₗ φ) v := by
  unfold fm; rw [ModuleCat.ofHom_comp, F.map_comp]; rfl
theorem functorMap_rho {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (φ : M →ₗ[A] N) (γ : Γ) (v) :
    fm F φ ((F.obj (ModuleCat.of A M)).ρ γ v) = (F.obj (ModuleCat.of A N)).ρ γ (fm F φ v) :=
  Rep.hom_comm_apply (F.map (ModuleCat.ofHom φ)) γ v
variable (M : FiniteCoefficientModule A P.Δ)
abbrev FX : Type := (F.obj (ModuleCat.of A M.X)).V
def IndS : Submodule R (𝒢 → FX P F M) where
  carrier := {f | ∀ k (hk : k ∈ P.K) g, fm F (M.act ⟨k, P.le k hk⟩) (f (g * k)) = f g}
  add_mem' := fun {a b} ha hb k hk g => by rw [Pi.add_apply, map_add, ha k hk, hb k hk]; rfl
  zero_mem' := fun k hk g => map_zero _
  smul_mem' := fun c f hf k hk g => by rw [Pi.smul_apply, map_smul, hf k hk]; rfl
theorem induced_act_eq_of_coset (f : IndS P F M) (g : 𝒢) (x y : P.Δ) (h : (x : 𝒢)⁻¹ * y ∈ P.K) :
    fm F (M.act y) (f.1 (g * y)) = fm F (M.act x) (f.1 (g * x)) := by
  have e : y = x * ⟨_, P.le _ h⟩ := Subtype.ext (by simp)
  rw [← f.2 _ h (g * x), functorMap_comp₂, ← Module.End.mul_eq_comp, ← map_mul, ← e]; congr 2; group
def indU (a : σ) : IndS P F M →ₗ[R] IndS P F M where
  toFun f := ⟨fun g => ∑ x ∈ P.rep a, fm F (M.act x) (f.1 (g * x)), fun k hk g => by
    have key : ∀ x ∈ P.rep a, ∃! y, y ∈ P.rep a ∧ (y : 𝒢)⁻¹ * (k * x) ∈ P.K := fun x hx => by
      obtain ⟨k₁, h₁, k₂, h₂, e⟩ := P.dc a x hx
      have := P.uniq a (k * k₁) (mul_mem hk h₁)
      refine (existsUnique_congr fun y => and_congr_right fun _ => ?_).1 this
      rw [e, show (y : 𝒢)⁻¹ * (k * (k₁ * P.t a * k₂)) = (y : 𝒢)⁻¹ * (k * k₁ * P.t a) * k₂ by group]
      exact (Subgroup.mul_mem_cancel_right _ h₂).symm
    choose! s hs using fun x hx => (key x hx).exists
    have inj : ∀ x ∈ P.rep a, ∀ x' ∈ P.rep a, s x = s x' → x = x' := fun x hx x' hx' e => by
      obtain ⟨k₁, h₁, k₂, h₂, e₁⟩ := P.dc a x hx
      refine (P.uniq a k₁ h₁).unique ⟨hx, ?_⟩ ⟨hx', ?_⟩
      · rw [e₁, show (k₁ * P.t a * k₂ : 𝒢)⁻¹ * (k₁ * P.t a) = k₂⁻¹ by group]; exact inv_mem h₂
      · have h := mul_mem (inv_mem (hs x' hx').2) (hs x hx).2
        rw [e, show ((s x' : 𝒢)⁻¹ * (k * x'))⁻¹ * ((s x' : 𝒢)⁻¹ * (k * x)) = (x' : 𝒢)⁻¹ * x by group, e₁] at h
        rw [show (x' : 𝒢)⁻¹ * (k₁ * P.t a) = (x' : 𝒢)⁻¹ * (k₁ * P.t a * k₂) * k₂⁻¹ by group]
        exact mul_mem h (inv_mem h₂)
    rw [map_sum]
    refine Finset.sum_bij (fun x _ => s x) (fun x hx => (hs x hx).1) inj
      (fun y hy => Finset.surj_on_of_inj_on_of_card_le (fun x _ => s x) (fun x hx => (hs x hx).1)
        (fun x x' hx hx' e => inj x hx x' hx' e) le_rfl y hy |>.imp fun x ⟨hx, e⟩ => ⟨hx, e.symm⟩) fun x hx => ?_
    rw [functorMap_comp₂, ← Module.End.mul_eq_comp, ← map_mul, ← induced_act_eq_of_coset P F M f g (s x) (⟨k, P.le k hk⟩ * x) (hs x hx).2, mul_assoc]
    rfl⟩
  map_add' f f' := Subtype.ext (funext fun g => by simp [Finset.sum_add_distrib])
  map_smul' c f := Subtype.ext (funext fun g => by simp [Finset.smul_sum])
theorem inducedHeckeOperator_commute (a b : σ) : Commute (indU P F M a : Module.End R _) (indU P F M b) := by
  have h : ∀ a b (f : IndS P F M) g, (indU P F M a (indU P F M b f)).1 g =
      ∑ z : P.rep a × P.rep b, fm F (M.act ((z.1 : P.Δ) * z.2)) (f.1 (g * ((z.1 : P.Δ) * z.2 : P.Δ))) := fun a b f g => by
    show ∑ x ∈ P.rep a, fm F (M.act x) (∑ y ∈ P.rep b, fm F (M.act y) (f.1 (g * x * y))) = _
    rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_sum, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [functorMap_comp₂, ← Module.End.mul_eq_comp, ← map_mul, mul_assoc]; rfl
  obtain ⟨e, he⟩ := P.comm a b
  refine LinearMap.ext fun f => Subtype.ext (funext fun g => ?_)
  show (indU P F M a (indU P F M b f)).1 g = (indU P F M b (indU P F M a f)).1 g
  rw [h, h]
  exact Fintype.sum_equiv e _ _ fun z => (induced_act_eq_of_coset P F M f g _ _ (he z)).symm
def indA : MvPolynomial σ R →ₐ[R] Module.End R (IndS P F M) := evC (fun a => indU P F M a) (inducedHeckeOperator_commute P F M)
theorem indA_X (a : σ) : indA P F M (MvPolynomial.X a) = indU P F M a := evalCommuting_X _ _ a
def Ind : Type := IndS P F M
instance : AddCommGroup (Ind P F M) := Submodule.addCommGroup _
instance : Module (MvPolynomial σ R) (Ind P F M) := Module.compHom (IndS P F M) (indA P F M).toRingHom
variable {P F M} in
def indLin {M' : FiniteCoefficientModule A P.Δ} (φ : IndS P F M →ₗ[R] IndS P F M') (h : ∀ a f, φ (indU P F M a f) = indU P F M' a (φ f)) :
    Ind P F M →ₗ[MvPolynomial σ R] Ind P F M' where
  toFun := φ
  map_add' := φ.map_add
  map_smul' c f := by
    suffices H : ∀ f : IndS P F M, φ (indA P F M c f) = indA P F M' c (φ f) from H f
    intro f
    induction c using MvPolynomial.induction_on generalizing f with
    | C r => simp [← MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp [hp, hq]
    | mul_X p a hp => simp [indA_X, hp, h]
def inducedLeftTranslation (γ : Γ) : IndS P F M →ₗ[R] IndS P F M where
  toFun f := ⟨fun g => (F.obj (ModuleCat.of A M.X)).ρ γ (f.1 (P.ι γ⁻¹ * g)), fun k hk g => by
    rw [functorMap_rho, ← mul_assoc, f.2 k hk]⟩
  map_add' f f' := Subtype.ext (funext fun g => map_add _ _ _)
  map_smul' c f := Subtype.ext (funext fun g => ((F.obj (ModuleCat.of A M.X)).ρ γ).map_smul c _)
def indRep : Rep.{0} (MvPolynomial σ R) Γ := Rep.of (X := Ind P F M)
  { toFun := fun γ => indLin (inducedLeftTranslation P F M γ) fun a f => Subtype.ext (funext fun g => by
      show (F.obj _).ρ γ (∑ x ∈ P.rep a, _) = ∑ x ∈ P.rep a, fm F (M.act x) ((F.obj _).ρ γ (f.1 (P.ι γ⁻¹ * (g * x))))
      rw [map_sum]; exact Finset.sum_congr rfl fun x _ => by rw [functorMap_rho, mul_assoc])
    map_one' := LinearMap.ext fun f => Subtype.ext (funext fun g => by
      show (F.obj _).ρ 1 (f.1 (P.ι 1⁻¹ * g)) = f.1 g
      simp)
    map_mul' := fun x y => LinearMap.ext fun f => Subtype.ext (funext fun g => by
      show (F.obj _).ρ (x * y) (f.1 (P.ι (x * y)⁻¹ * g)) = (F.obj _).ρ x ((F.obj _).ρ y (f.1 (P.ι y⁻¹ * (P.ι x⁻¹ * g))))
      simp [mul_assoc]) }
variable {M} in
def indMap {M' : FiniteCoefficientModule A P.Δ} (φ : FiniteCoefficientModule.Hom M M') : indRep P F M ⟶ indRep P F M' := Rep.ofHom
  ⟨indLin { toFun := fun f => ⟨fun g => fm F φ.1 (f.1 g), fun k hk g => by
              beta_reduce
              rw [← f.2 k hk g, functorMap_comp₂, functorMap_comp₂]; congr 2; exact LinearMap.ext fun v => (φ.2 _ v).symm⟩
            map_add' := fun f f' => Subtype.ext (funext fun g => map_add _ _ _)
            map_smul' := fun c f => Subtype.ext (funext fun g => (fm F φ.1).map_smul c _) }
      fun a f => Subtype.ext (funext fun g => by
        show fm F φ.1 (∑ x ∈ P.rep a, _) = ∑ x ∈ P.rep a, fm F (M'.act x) (fm F φ.1 (f.1 (g * x)))
        rw [map_sum]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [functorMap_comp₂, functorMap_comp₂]; congr 2; exact LinearMap.ext fun v => φ.2 _ v),
    fun γ => LinearMap.ext fun f => Subtype.ext (funext fun g => functorMap_rho F φ.1 γ _)⟩
end

section
variable {T Γ Y : Type} [CommRing T] [Group Γ] [MulAction Γ Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)
def cyC (N : Rep.{0} T Γ) : NonnegCochainComplex T where
  X j := IntegralDuality.coch 𝒜.fr ℬ.fr N j
  d j := IntegralDuality.dCo 𝒜.fr ℬ.fr N j
  dd j v := IntegralDuality.dCo_dCo 𝒜.fr ℬ.fr N j v
variable {𝒜 ℬ} in
def cyM {Γ' Y' : Type} [Group Γ'] [MulAction Γ' Y'] {𝒜' ℬ' : IntegralDuality.InvariantDownwardFamily Γ' Y'} {N : Rep.{0} T Γ} {N' : Rep.{0} T Γ'}
    (m : IntegralDuality.Mor 𝒜' ℬ' 𝒜 ℬ) (u : Rep.res m.φ N ⟶ N') : NonnegCochainMap (cyC 𝒜 ℬ N) (cyC 𝒜' ℬ' N') where
  f j := m.fr.pull u j
  comm j v := (m.fr.pull_d u j v).symm
def coefficientChangeMap {N N' : Rep.{0} T Γ} (u : N ⟶ N') : NonnegCochainMap (cyC 𝒜 ℬ N) (cyC 𝒜 ℬ N') :=
  cyM (IntegralDuality.Mor.ofLe (fun _ h => h) fun _ _ h => h) u
end

structure RepTower (R : ℕ → Type) [∀ n, CommRing (R n)] (Γ : Type) [Group Γ] : Type 1 where
  N : ∀ n, ℕ → Rep.{0} (R n) Γ
  tr : ∀ n {i i' : ℕ}, i ≤ i' → (N n i' ⟶ N n i)
  tr_id : ∀ n i v, (tr n (le_refl i)).hom v = v
  tr_tr : ∀ n {i i' i'' : ℕ} (h : i ≤ i') (h' : i' ≤ i'') v, (tr n h).hom ((tr n h').hom v) = (tr n (h.trans h')).hom v
def RepTower.cy {R : ℕ → Type} [∀ n, CommRing (R n)] {Γ Y : Type} [Group Γ] [MulAction Γ Y] (𝒩 : RepTower R Γ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) : ComplexTower₂ R where
  X n i := cyC 𝒜 ℬ (𝒩.N n i)
  tr n _ _ h := coefficientChangeMap 𝒜 ℬ (𝒩.tr n h)
  tr_id n i j v := Subtype.ext (funext fun y => by
    show (if 𝒜.fr.mem (Set.range y) then (𝒩.tr n (le_refl i)).hom (v.1 y) else 0) = v.1 y
    split_ifs with h
    · exact 𝒩.tr_id n i _
    · exact (v.2.2 y (Or.inl h)).symm)
  tr_tr n _ _ _ h h' j v := Subtype.ext (funext fun y => by
    show (if 𝒜.fr.mem (Set.range y) then (𝒩.tr n h).hom (if 𝒜.fr.mem (Set.range y) then (𝒩.tr n h').hom (v.1 y) else 0) else 0) =
      if 𝒜.fr.mem (Set.range y) then (𝒩.tr n (h.trans h')).hom (v.1 y) else 0
    split_ifs
    · exact 𝒩.tr_tr n h h' _
    · rfl)

structure PrimeToPFunctor (A Γ : Type) [CommRing A] [Group Γ] (U : Ultrafilter ℕ) (R : ℕ → Type) [∀ n, CommRing (R n)] : Type 1 where
  s : ∀ n, A →+* R n
  I : Ideal A
  κ : ℕ → ℕ
  lim : Tendsto κ (U : Filter ℕ) atTop
  F : ∀ n, ModuleCat.{0} A ⥤ Rep.{0} (R n) Γ
  add : ∀ n, (F n).Additive
  smul : ∀ n (M : Type) [AddCommGroup M] [Module A M] (a : A) v, fm (F n) (a • LinearMap.id : M →ₗ[A] M) v = s n a • v
  exact : ∀ n (M N L : Type) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup L] [Module A L]
    (φ : M →ₗ[A] N) (ψ : N →ₗ[A] L), Finite N → (I ^ κ n • ⊤ : Submodule A N) = ⊥ → Function.Injective φ → Function.Surjective ψ →
    Function.Exact φ ψ → Function.Injective (fm (F n) φ) ∧ Function.Surjective (fm (F n) ψ) ∧ Function.Exact (fm (F n) φ) (fm (F n) ψ)
def quotientTransition {A Δ : Type} [CommRing A] [Monoid Δ] (M : ProfiniteCoefficientModule A Δ) {i i' : ℕ} (h : i ≤ i') : FiniteCoefficientModule.Hom (M.q i') (M.q i) :=
  ⟨Submodule.factor (M.anti h), fun δ v => by induction v using Submodule.Quotient.induction_on; rfl⟩
def PrimeToPFunctor.tw {A Γ 𝒢 σ : Type} [CommRing A] [Group Γ] [Group 𝒢] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
    (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (M : ProfiniteCoefficientModule A P.Δ) : RepTower (fun n => MvPolynomial σ (R n)) Γ where
  N n i := indRep P (𝒳.F n) (M.q i)
  tr n _ _ h := indMap P (𝒳.F n) (quotientTransition M h)
  tr_id n i v := Subtype.ext (funext fun g => by
    show fm (𝒳.F n) (quotientTransition M (le_refl i)).1 (v.1 g) = v.1 g
    have : (quotientTransition M (le_refl i)).1 = LinearMap.id := Submodule.linearMap_qext _ rfl
    rw [this]; unfold fm; rw [ModuleCat.ofHom_id, CategoryTheory.Functor.map_id]; rfl)
  tr_tr n _ _ _ h h' v := Subtype.ext (funext fun g => by
    show fm (𝒳.F n) (quotientTransition M h).1 (fm (𝒳.F n) (quotientTransition M h').1 (v.1 g)) = fm (𝒳.F n) (quotientTransition M (h.trans h')).1 (v.1 g)
    rw [functorMap_comp₂]; congr 2; exact Submodule.linearMap_qext _ rfl)
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
def RepTower.sub {R : ℕ → Type} [∀ n, CommRing (R n)] {Γ : Type} [Group Γ] (𝒩 : RepTower R Γ) (H : Subgroup Γ) : RepTower R H where
  N n i := Rep.res H.subtype (𝒩.N n i)
  tr n _ _ h := (Rep.resFunctor H.subtype).map (𝒩.tr n h)
  tr_id := 𝒩.tr_id
  tr_tr := 𝒩.tr_tr
structure ComplexTower₂.AdditiveTowerHom {R : ℕ → Type} [∀ n, CommRing (R n)] (R₀ : ∀ n, Subring (R n)) (T T' : ComplexTower₂ R) : Type where
  h : (T.res fun n => (R₀ n).subtype).Hom (T'.res fun n => (R₀ n).subtype)
  cf : Tendsto h.σ atTop atTop
structure ComplexTower₂.Pow {R : ℕ → Type} [∀ n, CommRing (R n)] (U : Ultrafilter ℕ) (R₀ : ∀ n, Subring (R n)) (T T₀ : ComplexTower₂ R)
    (Y : ∀ n, R n) : Type where
  e : ℕ → ComplexTower₂.AdditiveTowerHom R₀ T T₀
  ι : ComplexTower₂.AdditiveTowerHom R₀ T₀ T
  e0 : T.Hom T₀
  he0 : e0.σ = (e 0).h.σ ∧ ∀ n i j (v : (T.X n (e0.σ i)).X j) (v' : (T.X n ((e 0).h.σ i)).X j), HEq v v' →
    (e0.f n i).f j v = ((e 0).h.f n i).f j v'
  zero : ∀ i, ∀ᶠ n in (U : Filter ℕ), ∀ j (v : (T₀.X n i).X j), Y n • v = 0
  sh : ∀ l i, ∃ (i' : ℕ) (h₁ : (e (l + 1)).h.σ i ≤ i') (h₂ : (e l).h.σ i ≤ i'), ∀ᶠ n in (U : Filter ℕ), ∀ j (v : (T.X n i').X j),
    ((e (l + 1)).h.f n i).f j ((T.tr n h₁).f j (Y n • v)) = ((e l).h.f n i).f j ((T.tr n h₂).f j v)
  con : ∀ l i, ∃ (i' : ℕ) (h₁ : ι.h.σ ((e l).h.σ i) ≤ i') (h₂ : i ≤ i'), ∀ᶠ n in (U : Filter ℕ), ∀ j (v : (T₀.X n i').X j),
    ((e l).h.f n i).f j ((ι.h.f n _).f j ((T₀.tr n h₁).f j v)) = if l = 0 then (T₀.tr n h₂).f j v else 0
  sum : ∀ i, ∃ (k i' : ℕ) (h : i ≤ i') (hl : ∀ l < k, (e l).h.σ (ι.h.σ i) ≤ i'), ∀ᶠ n in (U : Filter ℕ), ∀ j (v : (T.X n i').X j),
    (∀ x : (T.X n i).X j, Y n ^ k • x = 0) ∧ (T.tr n h).f j v = ∑ l : Fin k, Y n ^ (l : ℕ) •
      (show (T.X n i).X j from (ι.h.f n i).f j (((e l).h.f n _).f j ((T.tr n (hl l l.2)).f j v)))
def ForallNoetherianPrimeData (P : ∀ (A T : Type) [CommRing A] [CommRing T] (_α : A →+* T) (_p : ℕ) (z : Ideal T) [z.IsPrime], Prop) : Prop :=
  ∀ (A T : Type) [CommRing A] [IsNoetherianRing A] [CommRing T] (α : A →+* T) (p : ℕ) (z : Ideal T) [z.IsPrime],
    (p : T) ∉ z → P A T α p z
namespace T
def IntervalPropertyUniform : Prop := ForallNoetherianPrimeData fun A T _ _ α p z _ => ∀ (r d : ℕ) (N : ℕ → ℕ → Type) [∀ j q, AddCommGroup (N j q)]
  [∀ j q, Module T (N j q)] (x : ℕ → T) (D : ℕ), (∀ q, IsFiniteUpToPower α p (N 0 q)) → (∀ q, D < q → Subsingleton (N 0 q)) →
  (z.comap α).height ≤ d → (∀ j < r, x j ∈ z ∧ Wang (N j) (N (j + 1)) (x j)) →
  (∃ q, ¬ ZeroAt z (N r q)) → ∃ c, ∀ q, c ≤ q → q + d ≤ c + r → ¬ ZeroAt z (N r q)
def DichotomyUniform : Prop := ForallNoetherianPrimeData fun A T _ _ α p z _ => ∀ (s : T) (Nc N' N Pc P Nc' : Type)
  [AddCommGroup Nc] [Module T Nc] [AddCommGroup N'] [Module T N'] [AddCommGroup N] [Module T N] [AddCommGroup Pc] [Module T Pc]
  [AddCommGroup P] [Module T P] [AddCommGroup Nc'] [Module T Nc'] (i : Nc →ₗ[T] N') (j : N' →ₗ[T] N) (π : N' →ₗ[T] Pc)
  (δ : Pc →ₗ[T] Nc') (ρ : N →ₗ[T] P) (κ : Pc →ₗ[T] P), s ∈ z → IsFiniteUpToPower α p N → LinearMap.range i = LinearMap.ker π →
  LinearMap.range π = LinearMap.ker δ → (∀ v, ρ (j v) = κ (π v)) → ZeroAt z Nc' → RegAt z s N → TorsAt z s Pc →
  ¬ ZeroAt z (LinearMap.range κ) → ∃ 𝔮 : Ideal T, 𝔮.IsPrime ∧ 𝔮 ≤ z ∧ s ∉ 𝔮 ∧ ¬ ZeroAt 𝔮 (LinearMap.range (j ∘ₗ i))
def NotTorsU : Prop := ForallNoetherianPrimeData fun A T _ _ α p z _ => ∀ (s : T) (N : Type) [AddCommGroup N] [Module T N], IsFiniteUpToPower α p N →
  ¬ TorsAt z s N → ∃ 𝔮 : Ideal T, 𝔮.IsPrime ∧ 𝔮 ≤ z ∧ s ∉ 𝔮 ∧ ¬ ZeroAt 𝔮 N
def FibreSupportUniform : Prop := ForallNoetherianPrimeData fun A T _ _ α p z _ => ∀ (s : T) (N : Type) [AddCommGroup N] [Module T N] (H : Submodule T N),
  IsFiniteUpToPower α p N → (∀ k > 0, IsUnit ((p : T) ^ k - 1)) → ∀ᶠ k in atTop, ∀ y : Ideal T, y.IsPrime → (p : T) ∉ y → s - (p : T) ^ k ∈ y →
    ¬ ZeroAt y H → ¬ ZeroAt y (H.map (Ideal.span {s - (p : T) ^ k} • ⊤ : Submodule T N).mkQ)
def NakayamaUniform : Prop := ForallNoetherianPrimeData fun A T _ _ α p z _ => ∀ (N : Type) [AddCommGroup N] [Module T N], IsFiniteUpToPower α p N →
  (ZeroAt z N → ∃ b ∉ z, ∀ x : N, b • x = 0) ∧ (∀ s ∈ z, ZeroAt z (N ⧸ (Ideal.span {s} • ⊤ : Submodule T N)) → ZeroAt z N) ∧
  (∀ S : Submodule T N, IsFiniteUpToPower α p S ∧ IsFiniteUpToPower α p (N ⧸ S)) ∧
  ∀ s ∈ z, ∀ h : ℕ → N, s • h 0 = 0 → (∀ l, s • h (l + 1) = h l) → ∃ b ∉ z, ∀ l, b • h l = 0
def UniformLocalisationProperties : Prop := ConsecutiveDegreesOfWangSequences → DichotomySecondBranch → NotTors → FibreNonvanishing → IntervalPropertyUniform ∧ DichotomyUniform ∧ NotTorsU ∧ FibreSupportUniform ∧ NakayamaUniform
def IntTw : Prop := TowerLongExactSequence → TwLaw → IntervalPropertyUniform → ForallRingSeqUltrafilter fun R _ U => ∀ (Γ Y A : Type) [Group Γ] [MulAction Γ Y] [Nonempty Y] [CommRing A]
  [IsNoetherianRing A] (r d D p : ℕ) (ν : Γ →* Multiplicative (Fin r → ℤ)) (𝒩 : RepTower R Γ) (θ : ∀ n, R n) (α : A →+* ∀ n, R n)
  (z : Ideal (∀ n, R n)) [z.IsPrime], Function.Surjective ν → (p : ∀ n, R n) ∉ z → (z.comap α).height ≤ d →
  (∀ i i' (h : i ≤ i'), ∀ᶠ n in (U : Filter ℕ), Function.Surjective (𝒩.tr n h).hom) →
  ((𝒩.sub ν.ker).cy (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp).Bdd U → ((𝒩.sub ν.ker).cy (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp).Top U D →
  (∀ q, IsFiniteUpToPower α p ((((𝒩.sub ν.ker).cy (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp).cone θ).L U q)) →
  (∃ q, ¬ ZeroAt z (((𝒩.cy (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp).cone θ).L U q)) →
  ∃ c, ∀ q, c ≤ q → q + d ≤ c + r → ¬ ZeroAt z (((𝒩.cy (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp).cone θ).L U q)
def NoInfiniteJordanChain : Prop := ∀ (O L : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [AddCommGroup L] [Module O L] (ϖ : O) (v : Oˣ) (a h g : ℕ) (t : L →ₗ[O] L)
  (y : Fin g → L) (m : ℕ → L), Irreducible ϖ → h < a → (∀ x : L, ϖ • x = 0 → x = 0) → (∀ x : L, (∀ k : ℕ, ∃ x', x = ϖ ^ k • x') → x = 0) →
  (∀ x, ∃ (c : Fin g → O) (x' : L), t x = ∑ k, c k • y k + ϖ ^ a • x') → t (m 0) = (ϖ ^ h * v) • m 0 →
  (∀ l, t (m (l + 1)) = (ϖ ^ h * v) • (m (l + 1) + m l)) → m 0 = 0
def RegTw : Prop := NoInfiniteJordanChain → TwLaw → TwDep → ForallRingSeqUltrafilter fun R _ U => ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] (α : O →+* ∀ n, R n) (R₀ : ∀ n, Subring (R n)) (T T₀ : ComplexTower₂ R) (Y t g : ∀ n, R n)
  (ϖ : O) (v : Oˣ) (a h q : ℕ), Nonempty (ComplexTower₂.Pow U R₀ T T₀ Y) → Irreducible ϖ → h < a → T.Bdd U → T₀.Bdd U → T₀.Nil U (α ϖ) →
  (∀ n, t n ∈ R₀ n ∧ g n ∈ R₀ n ∧ ∀ o, α o n ∈ R₀ n) → (∀ (x : T₀.L U q) (k : ℕ), α ϖ ^ k • x = 0 → g • x = 0) →
  (∃ (r : ℕ) (y : Fin r → T₀.L U q), ∀ x, ∃ (c : Fin r → O) (x' : T₀.L U q), t • x = ∑ k, α (c k) • y k + α ϖ ^ a • x') →
  ∀ x : T.L U q, (t - α (ϖ ^ h * v) * (1 + Y)) • x = 0 → g • x = 0
def PowerSeriesConeNonvanishing : Prop := TwLaw → TwDep → NakayamaUniform → ForallRingSeqUltrafilter fun R _ U => ∀ (A : Type) [CommRing A] [IsNoetherianRing A] (α : A →+* ∀ n, R n)
  (R₀ : ∀ n, Subring (R n)) (T T₀ : ComplexTower₂ R) (Y ν u u' θ : ∀ n, R n) (p e q : ℕ) (z : Ideal (∀ n, R n)) [z.IsPrime],
  Nonempty (ComplexTower₂.Pow U R₀ T T₀ Y) → T.Bdd U → T₀.Bdd U → (∀ n, ν n ∈ R₀ n) → (p : ∀ n, R n) ∉ z → Y ∈ z → ν ∈ z →
  u * u' = (p : ∀ n, R n) ^ e → (∀ b : ∀ n, R n, ∃ b₀ b₁ : ∀ n, R n, (∀ n, b₀ n ∈ R₀ n) ∧ b = b₀ + Y * b₁) →
  (∀ j, T.KillsCohomology₂ U j (θ - u * (Y - ν))) → (∀ j, IsFiniteUpToPower α p (T₀.L U j)) →
  ZeroAt z ((T.cone θ).L U 0) ∧ (ZeroAt z ((T.cone θ).L U (q + 1)) ↔ ZeroAt z (T₀.L U q))
def ConesCommute : Prop := ForallRingSeqUltrafilter fun R _ U => (∀ (T : ComplexTower₂ R) (θ θ' : ∀ n, R n) j,
    Nonempty (((T.cone θ).cone θ').L U j ≃ₗ[∀ n, R n] ((T.cone θ').cone θ).L U j)) ∧
  ∀ (R₀ : ∀ n, Subring (R n)) (T T₀ : ComplexTower₂ R) (Y θ : ∀ n, R n), (∀ n, θ n ∈ R₀ n) → Nonempty (ComplexTower₂.Pow U R₀ T T₀ Y) →
    Nonempty (ComplexTower₂.Pow U R₀ (T.cone θ) (T₀.cone θ) Y)
end T
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
section pm
variable {A Δ : Type} [CommRing A] [Monoid Δ]
def filteredSubmodule₂ (M : ProfiniteCoefficientModule A Δ) (S : Submodule A M.X) (h : ∀ δ, ∀ v ∈ S, M.act δ v ∈ S) : ProfiniteCoefficientModule A Δ where
  X := S
  act := { toFun := fun δ => (M.act δ).restrict (h δ), map_one' := by ext; simp, map_mul' := fun d d' => by ext; simp }
  F i := (M.F i).comap S.subtype
  anti i j hij := Submodule.comap_mono (M.anti hij)
  stab i δ v hv := M.stab i δ v hv
  fin i := by
    haveI := M.fin i
    refine Finite.of_injective (Submodule.mapQ ((M.F i).comap S.subtype) (M.F i) S.subtype le_rfl) ?_
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, Submodule.mkQ_map_self]
def filteredQuotient₂ (M : ProfiniteCoefficientModule A Δ) (S : Submodule A M.X) (h : ∀ δ, ∀ v ∈ S, M.act δ v ∈ S) : ProfiniteCoefficientModule A Δ where
  X := M.X ⧸ S
  act := { toFun := fun δ => Submodule.mapQ _ _ (M.act δ) (h δ), map_one' := by ext; simp, map_mul' := fun d d' => by ext; simp }
  F i := (M.F i).map S.mkQ
  anti i j hij := Submodule.map_mono (M.anti hij)
  stab i δ := by rintro _ ⟨v, hv, rfl⟩; exact ⟨M.act δ v, M.stab i δ v hv, rfl⟩
  fin i := by
    haveI := M.fin i
    refine Finite.of_surjective (Submodule.mapQ (M.F i) ((M.F i).map S.mkQ) S.mkQ (Submodule.le_comap_map _ _)) fun y => ?_
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨Submodule.Quotient.mk y, rfl⟩
def filteredQuotientSMul (M : ProfiniteCoefficientModule A Δ) (x : A) : ProfiniteCoefficientModule A Δ := filteredQuotient₂ M (LinearMap.range (LinearMap.lsmul A M.X x)) (by
  rintro δ _ ⟨v, rfl⟩; exact ⟨M.act δ v, by simp⟩)
def IsContinuouslyRegular (M : ProfiniteCoefficientModule A Δ) (x : A) : Prop := ∀ i, ∃ k, ∀ v, x • v ∈ M.F k → v ∈ M.F i
def IsRegularSeqFiniteQuotient : List A → ProfiniteCoefficientModule A Δ → Prop
  | [], M => ∃ i, M.F i = ⊥
  | x :: l, M => (∀ v : M.X, x • v = 0 → v = 0) ∧ IsContinuouslyRegular M x ∧ IsRegularSeqFiniteQuotient l (filteredQuotientSMul M x)
def IsTopologicallyNilpotentOn (I : Ideal A) (M : ProfiniteCoefficientModule A Δ) : Prop := ∀ i, ∃ k, (I ^ k • ⊤ : Submodule A M.X) ≤ M.F i
end pm
section
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
def CompactnessFiltrationData (P : HeckeMonoidDatum Γ 𝒢 σ) (a : σ) (ϖ : A) (k : ℕ) (l : List A) (M : ProfiniteCoefficientModule A P.Δ) : Prop :=
  (∀ v : M.X, ϖ • v = 0 → v = 0) ∧ IsContinuouslyRegular M ϖ ∧ ∃ (S : Submodule A M.X) (h : ∀ δ, ∀ v ∈ S, M.act δ v ∈ S),
    (∀ v ∈ S, ∃ w, M.act (P.t a) v = ϖ ^ k • w) ∧ IsRegularSeqFiniteQuotient l (filteredQuotient₂ M S h)
def PrimeToPFunctor.HasBoundedCohomology (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (D : ℕ) : Prop := ∀ a : FiniteCoefficientModule A P.Δ,
  (∃ k, (𝒳.I ^ k • ⊤ : Submodule A a.X) = ⊥) → ∀ j, ∃ c : ℕ, ∀ᶠ n in (U : Filter ℕ),
    Finite (ComplexCohomology (cyC 𝒜 ℬ (indRep P (𝒳.F n) a)) j) ∧ Nat.card (ComplexCohomology (cyC 𝒜 ℬ (indRep P (𝒳.F n) a)) j) ≤ c ∧
    (D < j → Subsingleton (ComplexCohomology (cyC 𝒜 ℬ (indRep P (𝒳.F n) a)) j))
def PrimeToPFunctor.Van (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (j : ℕ) (g : ∀ n, MvPolynomial σ (R n)) : Prop := ∀ a : FiniteCoefficientModule A P.Δ,
  (∃ k, (𝒳.I ^ k • ⊤ : Submodule A a.X) = ⊥) → ∀ᶠ n in (U : Filter ℕ), ∀ x : ComplexCohomology (cyC 𝒜 ℬ (indRep P (𝒳.F n) a)) j, g n • x = 0
def PrimeToPFunctor.al (𝒳 : PrimeToPFunctor A Γ U R) (σ : Type) : A →+* ∀ n, MvPolynomial σ (R n) := RingHom.pi fun n => MvPolynomial.C.comp (𝒳.s n)
def PrimeToPFunctor.th (𝒳 : PrimeToPFunctor A Γ U R) (a : σ) (u : A) : ∀ n, MvPolynomial σ (R n) := (fun _ => MvPolynomial.X a) - 𝒳.al σ u
abbrev PrimeToPFunctor.cy (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (M : ProfiniteCoefficientModule A P.Δ) := (𝒳.tw P M).cy 𝒜 ℬ
def PrimeToPFunctor.hom (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) {M N : ProfiniteCoefficientModule A P.Δ} (f : M.X →ₗ[A] N.X)
    (hf : ∀ δ v, f (M.act δ v) = N.act δ (f v)) (τ : ℕ → ℕ) (hτ : Monotone τ) (h : ∀ i, M.F (τ i) ≤ (N.F i).comap f) :
    (𝒳.cy P 𝒜 ℬ M).Hom (𝒳.cy P 𝒜 ℬ N) where
  σ := τ
  mono := hτ
  f n i := coefficientChangeMap 𝒜 ℬ (indMap P (𝒳.F n) (M := M.q (τ i)) (M' := N.q i) ⟨Submodule.mapQ _ _ f (h i), fun δ v => by
    induction v using Submodule.Quotient.induction_on with
    | H v => exact congrArg Submodule.Quotient.mk (hf δ v)⟩)
  comm n i i' hi j v := Subtype.ext (funext fun y => by
    by_cases hy : 𝒜.fr.mem (Set.range y)
    · refine (if_pos hy).trans (Eq.trans ?_ (if_pos hy).symm)
      refine (congrArg _ (if_pos hy)).trans (Eq.trans ?_ (congrArg _ (if_pos hy)).symm)
      refine Subtype.ext (funext fun g => (functorMap_comp₂ _ _ _ _).trans (Eq.trans ?_ (functorMap_comp₂ _ _ _ _).symm))
      congr 2
      exact Submodule.linearMap_qext _ rfl
    · exact (if_neg hy).trans (if_neg hy).symm)
def RepTower.rel (𝒩 : RepTower R Γ) {𝒜 ℬ 𝒜' ℬ' : IntegralDuality.InvariantDownwardFamily Γ Y} (hA : ∀ A, 𝒜'.mem A → 𝒜.mem A) (hB : ∀ A, 𝒜'.mem A → ℬ'.mem A → ℬ.mem A) :
    (𝒩.cy 𝒜 ℬ).Hom (𝒩.cy 𝒜' ℬ') where
  σ := id
  mono := monotone_id
  f n i := cyM (IntegralDuality.Mor.ofLe hA hB) (𝟙 _)
  comm n i i' hi j v := Subtype.ext (funext fun y => by
    by_cases hy : 𝒜'.fr.mem (Set.range y)
    · have hy' : 𝒜.fr.mem (Set.range y) := hA _ hy
      refine (if_pos hy).trans (Eq.trans ?_ (if_pos hy).symm)
      exact (if_pos hy').trans (congrArg _ (if_pos hy)).symm
    · exact (if_neg hy).trans (if_neg hy).symm)
end
def ForallPatchedHeckeData (Φ : ∀ (A Γ 𝒢 σ Y : Type) [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] (U : Ultrafilter ℕ) (R : ℕ → Type)
    [∀ n, CommRing (R n)], PrimeToPFunctor A Γ U R → HeckeMonoidDatum Γ 𝒢 σ → IntegralDuality.InvariantDownwardFamily Γ Y → IntegralDuality.InvariantDownwardFamily Γ Y → ℕ → Prop) : Prop :=
  ∀ (A Γ 𝒢 σ Y : Type) [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] (U : Ultrafilter ℕ) (R : ℕ → Type) [∀ n, CommRing (R n)]
    (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (D : ℕ), 𝒳.HasBoundedCohomology P 𝒜 ℬ D → Φ A Γ 𝒢 σ Y U R 𝒳 P 𝒜 ℬ D
namespace T
def TwOf : Prop := ForallPatchedHeckeData fun A _ _ σ _ _ _ _ _ U _ _ 𝒳 P 𝒜 ℬ D =>
  (∀ M : ProfiniteCoefficientModule A P.Δ, IsTopologicallyNilpotentOn 𝒳.I M → (𝒳.cy P 𝒜 ℬ M).Bdd U ∧ (𝒳.cy P 𝒜 ℬ M).Top U D ∧ (𝒳.cy P 𝒜 ℬ M).Onto U ∧
    (∀ i i' (h : i ≤ i'), ∀ᶠ n in (U : Filter ℕ), Function.Surjective ((𝒳.tw P M).tr n h).hom) ∧
    (∀ x : A, IsTopologicallyNilpotentOn (Ideal.span {x}) M → (𝒳.cy P 𝒜 ℬ M).Nil U (𝒳.al σ x)) ∧
    ∀ j g, 𝒳.Van P 𝒜 ℬ j g → (𝒳.cy P 𝒜 ℬ M).KillsCohomology₂ U j g) ∧
  (∀ (M N L : ProfiniteCoefficientModule A P.Δ) (f : M.X →ₗ[A] N.X) hf τ hτ h (g : N.X →ₗ[A] L.X) hg τ' hτ' h', IsTopologicallyNilpotentOn 𝒳.I M → IsTopologicallyNilpotentOn 𝒳.I N →
    Tendsto τ atTop atTop → Tendsto τ' atTop atTop → Function.Surjective g → Function.Exact f g →
    (∀ i, ∃ k, (N.F k).comap f ≤ M.F i) → (∀ i, ∃ k, L.F k ≤ (N.F i).map g) →
    ComplexTower₂.Ses U (𝒳.hom P 𝒜 ℬ (M := M) (N := N) f hf τ hτ h) (𝒳.hom P 𝒜 ℬ (M := N) (N := L) g hg τ' hτ' h')) ∧
  ∀ (M : ProfiniteCoefficientModule A P.Δ) (x : A) θ, IsTopologicallyNilpotentOn 𝒳.I M → IsContinuouslyRegular M x → ∀ h,
    ∃ δ : ∀ j, ((𝒳.cy P 𝒜 ℬ (filteredQuotientSMul M x)).cone θ).L U j →ₗ[_] ((𝒳.cy P 𝒜 ℬ M).cone θ).L U (j + 1), ∀ j,
    (∀ v, ((𝒳.hom P 𝒜 ℬ (M := M) (N := filteredQuotientSMul M x) (Submodule.mkQ _) (fun _ _ => rfl) id monotone_id h).cone θ).lm U j v = 0 ↔
      ∃ w, v = 𝒳.al σ x • w) ∧
    LinearMap.range (((𝒳.hom P 𝒜 ℬ (M := M) (N := filteredQuotientSMul M x) (Submodule.mkQ _) (fun _ _ => rfl) id monotone_id h).cone θ).lm U j) =
      LinearMap.ker (δ j) ∧ ∀ v, v ∈ LinearMap.range (δ j) ↔ 𝒳.al σ x • v = 0
def FinitenessAndCompactness : Prop := TwOf → TowerLongExactSequence → TwLaw → TwFin → TowerNakayama → TwDep → ForallPatchedHeckeData fun A _ _ σ _ _ _ _ _ U R _ 𝒳 P 𝒜 ℬ D =>
  ∀ [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A] (M : ProfiniteCoefficientModule A P.Δ) (a : σ) (ϖ : A) (v w : Aˣ)
    (k h e p : ℕ) (l : List A), h < k → (p : A) = ϖ ^ e * w → 0 < e → ϖ ∈ IsLocalRing.maximalIdeal A →
    (∀ x ∈ l, x ∈ IsLocalRing.maximalIdeal A) → 𝒳.I ≤ IsLocalRing.maximalIdeal A → IsTopologicallyNilpotentOn (IsLocalRing.maximalIdeal A) M →
    CompactnessFiltrationData P a ϖ k l M → (∀ j, IsFiniteUpToPower (𝒳.al σ) p (((𝒳.cy P 𝒜 ℬ M).cone (𝒳.th a (ϖ ^ h * v))).L U j)) ∧
    (l = [] → ∀ j, ∃ (r : ℕ) (y : Fin r → (𝒳.cy P 𝒜 ℬ M).L U j), ∀ x, ∃ (c : Fin r → ℕ) (x' : (𝒳.cy P 𝒜 ℬ M).L U j),
      (fun _ => MvPolynomial.X a : ∀ n, MvPolynomial σ (R n)) • x = ∑ b, c b • y b + 𝒳.al σ ϖ ^ k • x')
def RegularityInDegreeSucc : Prop := TwOf → TowerLongExactSequence → TwLaw → FinitenessAndCompactness → RegTw → NoInfiniteJordanChain → TwDep → TwFin → TowerNakayama → ForallPatchedHeckeData fun A _ _ σ _ _ _ _ _ U R _ 𝒳 P 𝒜 ℬ D =>
  ∀ [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A] (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Algebra O A] (M : ProfiniteCoefficientModule A P.Δ) (a : σ) (ϖ : O) (v : Oˣ)
    (s Y : A) (k h e p D₀ : ℕ) (w : Oˣ) (g : ∀ n, MvPolynomial σ (R n)) (R₀ : ∀ n, Subring (MvPolynomial σ (R n))), Irreducible ϖ →
    h < k → (p : O) = ϖ ^ e * w → 0 < e → algebraMap O A ϖ ∈ IsLocalRing.maximalIdeal A → IsUnit (1 + Y) →
    𝒳.I ≤ IsLocalRing.maximalIdeal A → IsTopologicallyNilpotentOn (IsLocalRing.maximalIdeal A) M → IsContinuouslyRegular M s →
    CompactnessFiltrationData P a (algebraMap O A ϖ) k [] (filteredQuotientSMul (filteredQuotientSMul M s) Y) →
    Nonempty (ComplexTower₂.Pow U R₀ (𝒳.cy P 𝒜 ℬ (filteredQuotientSMul M s)) (𝒳.cy P 𝒜 ℬ (filteredQuotientSMul (filteredQuotientSMul M s) Y)) (𝒳.al σ Y)) →
    (∀ n, MvPolynomial.X a ∈ R₀ n ∧ g n ∈ R₀ n ∧ ∀ o, 𝒳.al σ (algebraMap O A o) n ∈ R₀ n) → (∀ j < D₀, 𝒳.Van P 𝒜 ℬ j g) →
    ∀ x : ((𝒳.cy P 𝒜 ℬ M).cone (𝒳.th a (algebraMap O A (ϖ ^ h * v) * (1 + Y)))).L U (D₀ + 1), 𝒳.al σ s • x = 0 → g ^ 2 • x = 0
def DichotomyThreeRings : Prop := DichotomyUniform → ForallNoetherianPrimeData fun A T _ _ α p z _ => ∀ (S : Type) [CommRing S] (ρ₀ : T →+* S) (z₂ : Ideal S) [z₂.IsPrime] (s : T)
  (Nc N' N Pc P Nc' : Type) [AddCommGroup Nc] [Module T Nc] [AddCommGroup N'] [Module T N'] [AddCommGroup N] [Module T N]
  [AddCommGroup Pc] [Module T Pc] [Module S Pc] [AddCommGroup P] [Module T P] [Module S P] [AddCommGroup Nc'] [Module T Nc']
  (i : Nc →ₗ[T] N') (j : N' →ₗ[T] N) (π : N' →ₗ[T] Pc) (δ : Pc →ₗ[T] Nc') (ρ : N →ₗ[T] P) (κ : Pc →ₗ[S] P),
  ρ₀.IsIntegral → z₂.comap ρ₀ = z → (∀ b (x : Pc), b • x = ρ₀ b • x) → (∀ b (x : P), b • x = ρ₀ b • x) → s ∈ z → IsFiniteUpToPower α p N →
  LinearMap.range i = LinearMap.ker π → LinearMap.range π = LinearMap.ker δ → (∀ v, ρ (j v) = κ (π v)) → ZeroAt z Nc' → RegAt z s N →
  (∀ z' : Ideal S, z'.IsPrime → z'.comap ρ₀ = z → ¬ ZeroAt z' Pc → z' = z₂) → TorsAt z₂ (ρ₀ s) Pc → ¬ ZeroAt z₂ P →
  ZeroAt z₂ (P ⧸ LinearMap.range κ) → ∃ 𝔮 : Ideal T, 𝔮.IsPrime ∧ 𝔮 ≤ z ∧ s ∉ 𝔮 ∧ ¬ ZeroAt 𝔮 (LinearMap.range (j ∘ₗ i))
end T
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
section
variable {A Γ 𝒢 σ : Type} [CommRing A] [Group Γ] [Group 𝒢] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
def HeckeMonoidDatum.sub (P : HeckeMonoidDatum Γ 𝒢 σ) (H : Subgroup Γ) : HeckeMonoidDatum H 𝒢 σ := { P with ι := P.ι.comp H.subtype }
def PrimeToPFunctor.sub (𝒳 : PrimeToPFunctor A Γ U R) (H : Subgroup Γ) : PrimeToPFunctor A H U R where
  s := 𝒳.s
  I := 𝒳.I
  κ := 𝒳.κ
  lim := 𝒳.lim
  F n := 𝒳.F n ⋙ Rep.resFunctor H.subtype
  add n := by haveI := 𝒳.add n; exact ⟨fun {X Y f g} => by ext v; simp; rfl⟩
  smul := 𝒳.smul
  exact := 𝒳.exact
end
def Spl {R : ℕ → Type} [∀ n, CommRing (R n)] (R₀ : ∀ n, Subring (R n)) (Y : ∀ n, R n) : Prop :=
  ∀ b : ∀ n, R n, ∃ b₀ b₁ : ∀ n, R n, (∀ n, b₀ n ∈ R₀ n) ∧ b = b₀ + Y * b₁
namespace T
def TwoConeDegreeWindow : Prop := TwOf → TowerLongExactSequence → TwLaw → TwDep → TwFin → TowerNakayama → FinitenessAndCompactness → IntTw → IntervalPropertyUniform → NakayamaUniform → PowerSeriesConeNonvanishing → ConesCommute →
  ∀ (A Γ 𝒢 σ Y₀ : Type) [CommRing A] [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    [Group Γ] [Group 𝒢] [MulAction Γ Y₀] [Nonempty Y₀] (U : Ultrafilter ℕ) (R : ℕ → Type) [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R)
    (P : HeckeMonoidDatum Γ 𝒢 σ) (r d D k h e p : ℕ) (ν : Γ →* Multiplicative (Fin r → ℤ)) (M : ProfiniteCoefficientModule A P.Δ) (a : σ) (ϖ s Y Y' : A) (v w : Aˣ)
    (l l' : List A) (R₀ R₀' : ∀ n, Subring (MvPolynomial σ (R n))) (z : Ideal (∀ n, MvPolynomial σ (R n))) [z.IsPrime],
    Function.Surjective ν → 𝒳.HasBoundedCohomology (Y := Y₀) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D → (𝒳.sub ν.ker).HasBoundedCohomology (Y := Y₀) (P.sub ν.ker) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D →
    h < k → (p : A) = ϖ ^ e * w → 0 < e → (∀ x ∈ ϖ :: s :: Y :: Y' :: (l ++ l'), x ∈ IsLocalRing.maximalIdeal A) →
    𝒳.I ≤ IsLocalRing.maximalIdeal A → IsTopologicallyNilpotentOn (IsLocalRing.maximalIdeal A) M → CompactnessFiltrationData P a ϖ k l (filteredQuotientSMul M Y') →
    IsContinuouslyRegular (filteredQuotientSMul M Y') Y → IsContinuouslyRegular (filteredQuotientSMul (filteredQuotientSMul M Y') Y) s → (p : ∀ n, MvPolynomial σ (R n)) ∉ z → (z.comap (𝒳.al σ)).height ≤ d →
    𝒳.al σ s ∈ z → 𝒳.al σ Y ∈ z → 𝒳.al σ Y' ∈ z →
    Nonempty (ComplexTower₂.Pow U R₀ (𝒳.cy (Y := Y₀) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M) (𝒳.cy (Y := Y₀) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (filteredQuotientSMul M Y)) (𝒳.al σ Y)) →
    Nonempty (ComplexTower₂.Pow U R₀' (𝒳.cy (Y := Y₀) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M) (𝒳.cy (Y := Y₀) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (filteredQuotientSMul M Y')) (𝒳.al σ Y')) →
    Spl R₀ (𝒳.al σ Y) → Spl R₀' (𝒳.al σ Y') → (∀ n, MvPolynomial.X a ∈ R₀ n ⊓ R₀' n ∧ 𝒳.al σ Y' n ∈ R₀ n ∧ 𝒳.al σ Y n ∈ R₀' n ∧
      𝒳.al σ ϖ n ∈ R₀ n ⊓ R₀' n ∧ 𝒳.al σ v n ∈ R₀ n ⊓ R₀' n ∧ 𝒳.al σ (v⁻¹ : Aˣ) n ∈ R₀ n ⊓ R₀' n) →
    (∃ q, ¬ ZeroAt z (((𝒳.cy (Y := Y₀) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (filteredQuotientSMul (filteredQuotientSMul (filteredQuotientSMul M Y') Y) s)).cone
      (𝒳.th a (ϖ ^ h * v * (1 + Y)))).L U q)) →
    ∃ c, c + r ≤ D + 1 + d ∧ ∀ q, c ≤ q → q + d ≤ c + r → ∀ (C C' : ∀ n, MvPolynomial σ (R n)) (c₀ ε : Aˣ),
      (∀ n, C n ∈ R₀ n ⊓ R₀' n ∧ C' n ∈ R₀ n ⊓ R₀' n ∧ 𝒳.al σ c₀ n ∈ R₀ n ⊓ R₀' n ∧ 𝒳.al σ (c₀⁻¹ : Aˣ) n ∈ R₀ n ⊓ R₀' n) →
      C - 𝒳.al σ c₀ ∈ z → (∀ n i j (x : ((𝒳.cy (Y := Y₀) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M).X n i).X j), (C * C') n • x = x) →
      (∀ j, IsFiniteUpToPower (𝒳.al σ) p (((𝒳.cy (Y := Y₀) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (filteredQuotientSMul M Y)).cone
        ((fun _ => MvPolynomial.X a) * C - 𝒳.al σ (ϖ ^ h * v * c₀ * (1 + Y')))).L U j)) →
      ¬ ZeroAt z (((𝒳.cy (Y := Y₀) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (filteredQuotientSMul M Y)).cone
        (𝒳.al σ ε * ((fun _ => MvPolynomial.X a) * C - 𝒳.al σ (ϖ ^ h * v * c₀ * (1 + Y'))))).L U q)
def SiegelStratumModuleData {T S : Type} [CommRing T] [CommRing S] (ρ₀ : T →+* S) {Nc N Nc' Pc P : Type} [AddCommGroup Nc] [Module T Nc] [AddCommGroup N]
    [Module T N] [AddCommGroup Nc'] [Module T Nc'] [AddCommGroup Pc] [Module S Pc] [AddCommGroup P] [Module S P]
    (f : Nc →ₗ[T] N) (κ : Pc →ₗ[S] P) : Prop :=
  ∃ (N' : Type) (_ : AddCommGroup N') (_ : Module T N') (i : Nc →ₗ[T] N') (j : N' →ₗ[T] N) (π : N' →ₛₗ[ρ₀] Pc) (δ : Pc →+ Nc')
    (ρ : N →ₛₗ[ρ₀] P), (∀ x, j (i x) = f x) ∧ (∀ b x, δ (ρ₀ b • x) = b • δ x) ∧ Function.Exact i π ∧ Function.Exact π δ ∧
    ∀ x, ρ (j x) = κ (π x)
def InteriorPrimeAndFibrePoints : Prop := TwOf → TowerLongExactSequence → TwLaw → TwDep → TwFin → TowerNakayama → FinitenessAndCompactness → RegularityInDegreeSucc → RegTw → NoInfiniteJordanChain → DichotomyUniform → FibreSupportUniform → NakayamaUniform →
  ∀ (A Γ 𝒢 σ Y₀ O : Type) [CommRing A] [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    [Group Γ] [Group 𝒢] [MulAction Γ Y₀] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Algebra O A] (U : Ultrafilter ℕ) (R : ℕ → Type) [∀ n, CommRing (R n)]
    (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y₀) (D D₀ k h e p : ℕ) (M : ProfiniteCoefficientModule A P.Δ) (a : σ) (ϖ : O) (v w : Oˣ) (s Y : A)
    (l : List A) (g : ∀ n, MvPolynomial σ (R n)) (R₀ : ∀ n, Subring (MvPolynomial σ (R n))) (z : Ideal (∀ n, MvPolynomial σ (R n)))
    [z.IsPrime] (S Pc Pw : Type) [CommRing S] [AddCommGroup Pc] [Module S Pc] [AddCommGroup Pw] [Module S Pw]
    (ρ₀ : (∀ n, MvPolynomial σ (R n)) →+* S) (z₂ : Ideal S) [z₂.IsPrime] (κ : Pc →ₗ[S] Pw),
    let θ := 𝒳.th a (algebraMap O A (ϖ ^ h * v) * (1 + Y))
    let int := fun M' : ProfiniteCoefficientModule A P.Δ => (((𝒳.tw P M').rel (𝒜 := IntegralDuality.InvariantDownwardFamily.all) (ℬ := 𝒮) (𝒜' := IntegralDuality.InvariantDownwardFamily.all) (ℬ' := IntegralDuality.InvariantDownwardFamily.emp)
      (fun _ x => x) fun _ _ x => False.elim x).cone θ).lm U (D₀ + 1)
    𝒳.HasBoundedCohomology (Y := Y₀) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D → 𝒳.HasBoundedCohomology P IntegralDuality.InvariantDownwardFamily.all 𝒮 D → Irreducible ϖ → h < k → (p : O) = ϖ ^ e * w → 0 < e →
    (∀ x ∈ algebraMap O A ϖ :: s :: Y :: l, x ∈ IsLocalRing.maximalIdeal A) → 𝒳.I ≤ IsLocalRing.maximalIdeal A →
    IsTopologicallyNilpotentOn (IsLocalRing.maximalIdeal A) M → IsContinuouslyRegular M s → (∀ j : ℕ, IsContinuouslyRegular M (s - (p : A) ^ j)) → CompactnessFiltrationData P a (algebraMap O A ϖ) k l M →
    CompactnessFiltrationData P a (algebraMap O A ϖ) k [] (filteredQuotientSMul (filteredQuotientSMul M s) Y) →
    Nonempty (ComplexTower₂.Pow U R₀ (𝒳.cy (Y := Y₀) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (filteredQuotientSMul M s)) (𝒳.cy (Y := Y₀) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (filteredQuotientSMul (filteredQuotientSMul M s) Y)) (𝒳.al σ Y)) →
    (∀ n, MvPolynomial.X a ∈ R₀ n ∧ g n ∈ R₀ n ∧ ∀ o, 𝒳.al σ (algebraMap O A o) n ∈ R₀ n) →
    (∀ j < D₀, 𝒳.Van (Y := Y₀) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp j g) → (∀ j > D₀, 𝒳.Van P IntegralDuality.InvariantDownwardFamily.all 𝒮 j g) → g ∉ z → (p : ∀ n, MvPolynomial σ (R n)) ∉ z →
    𝒳.al σ s ∈ z → z₂.comap ρ₀ = z →
    SiegelStratumModuleData (Nc' := ((𝒳.cy P IntegralDuality.InvariantDownwardFamily.all 𝒮 M).cone θ).L U (D₀ + 2)) ρ₀ (int M) κ →
    (∀ x : Pc, ∃ b ∉ z, ∃ i : ℕ, ρ₀ (b * 𝒳.al σ s ^ i) • x = 0) → ¬ ZeroAt z₂ Pw →
    ZeroAt z₂ (Pw ⧸ LinearMap.range κ) →
    IsFiniteUpToPower (𝒳.al σ) p (((𝒳.cy (Y := Y₀) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M).cone θ).L U (D₀ + 1)) ∧
    ∃ 𝔮 : Ideal (∀ n, MvPolynomial σ (R n)), 𝔮.IsPrime ∧ 𝔮 ≤ z ∧ 𝒳.al σ s ∉ 𝔮 ∧ ¬ ZeroAt 𝔮 (LinearMap.range (int M)) ∧
      ∀ᶠ j in atTop, ∀ y : Ideal (∀ n, MvPolynomial σ (R n)), y.IsPrime → 𝔮 ≤ y → (p : ∀ n, MvPolynomial σ (R n)) ∉ y →
        𝒳.al σ (s - (p : A) ^ j) ∈ y → ¬ ZeroAt y (LinearMap.range (int (filteredQuotientSMul M (s - (p : A) ^ j))))
end T
end Classicality
end
end

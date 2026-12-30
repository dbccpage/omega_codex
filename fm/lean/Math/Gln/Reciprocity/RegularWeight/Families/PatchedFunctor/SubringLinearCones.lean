import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace SubringLinearCones
section
variable {S S₀ : Type} [CommRing S] [CommRing S₀] (ρ : S₀ →+* S) {C C' : NonnegCochainComplex S}

def gSh (g : NonnegCochainMap (complexRestrictScalars ρ C) (complexRestrictScalars ρ C')) : ∀ j, C.shX j →+ C'.shX j
  | 0 => 0
  | k + 1 => (g.f k).toAddMonoidHom

def gA (g : NonnegCochainMap (complexRestrictScalars ρ C) (complexRestrictScalars ρ C')) (j : ℕ) : C.X j →+ C'.X j := (g.f j).toAddMonoidHom

theorem gA_map_smul (g : NonnegCochainMap (complexRestrictScalars ρ C) (complexRestrictScalars ρ C')) (j : ℕ) (c : S₀) (w : C.X j) :
    gA ρ g j (ρ c • w) = ρ c • gA ρ g j w := (g.f j).map_smul c w

theorem gA_comm_d (g : NonnegCochainMap (complexRestrictScalars ρ C) (complexRestrictScalars ρ C')) (j : ℕ) (w : C.X j) : gA ρ g (j + 1) (C.d j w) = C'.d j (gA ρ g j w) :=
  g.comm j w

def restrictedMulConeMap (g : NonnegCochainMap (complexRestrictScalars ρ C) (complexRestrictScalars ρ C')) (θ₀ : S₀) :
    NonnegCochainMap (complexRestrictScalars ρ (C.cone (mulC C (ρ θ₀)))) (complexRestrictScalars ρ (C'.cone (mulC C' (ρ θ₀)))) where
  f j :=
    { toFun := fun v => (g.f j v.1, gSh ρ g j v.2)
      map_add' := fun v w => Prod.ext (map_add (g.f j) v.1 w.1) (map_add (gSh ρ g j) v.2 w.2)
      map_smul' := fun c v => by
        refine Prod.ext ((g.f j).map_smul c v.1) ?_
        cases j with
        | zero => rfl
        | succ k => exact (g.f k).map_smul c v.2 }
  comm j v := by
    refine Prod.ext (g.comm j v.1) ?_
    cases j with
    | zero =>
      show gA ρ g 0 (ρ θ₀ • v.1 + (show C.X 0 from C.shD 0 v.2)) =
        ρ θ₀ • gA ρ g 0 v.1 + (show C'.X 0 from C'.shD 0 (gSh ρ g 0 v.2))
      rw [map_add, gA_map_smul]
      exact congrArg (ρ θ₀ • gA ρ g 0 v.1 + ·) (map_zero (gA ρ g 0))
    | succ k =>
      show gA ρ g (k + 1) (ρ θ₀ • v.1 + -(C.d k v.2)) = ρ θ₀ • gA ρ g (k + 1) v.1 + -(C'.d k (gA ρ g k v.2))
      rw [map_add, gA_map_smul, map_neg]
      exact congrArg (fun w => ρ θ₀ • gA ρ g (k + 1) v.1 + -w) (gA_comm_d ρ g k v.2)
end

section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {R₀ : ∀ n, Subring (R n)} {T T' : ComplexTower₂ R}
def subringLinearTowerConeMap (g : ComplexTower₂.AdditiveTowerHom R₀ T T') (θ : ∀ n, R n) (hθ : ∀ n, θ n ∈ R₀ n) : ComplexTower₂.AdditiveTowerHom R₀ (T.cone θ) (T'.cone θ) where
  h :=
    { σ := g.h.σ
      mono := g.h.mono
      f := fun n i => restrictedMulConeMap (R₀ n).subtype (g.h.f n i) ⟨θ n, hθ n⟩
      comm := fun n i i' h j v => by
        refine Prod.ext (g.h.comm n h j v.1) ?_
        cases j with
        | zero => rfl
        | succ k => exact g.h.comm n h k v.2 }
  cf := g.cf
end
end SubringLinearCones
end Classicality
end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace ConePowerSeriesStructure
open SubringLinearCones
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ} {R₀ : ∀ n, Subring (R n)} {T T₀ : ComplexTower₂ R}
  {Y : ∀ n, R n}

theorem hcomp (θ : ∀ n, R n) (n j : ℕ) {k k' : ℕ} (hk : k = k') (v : ((T.cone θ).X n k).X j)
    (v' : ((T.cone θ).X n k').X j) (h : HEq v v') : HEq v.1 v'.1 ∧ HEq v.2 v'.2 := by
  subst hk
  obtain rfl := eq_of_heq h
  exact ⟨HEq.rfl, HEq.rfl⟩

theorem sumFst {S : Type} [CommRing S] (C : NonnegCochainComplex S) (φ : NonnegCochainMap C C) (j : ℕ) {ι : Type} (s : Finset ι)
    (f : ι → (C.cone φ).X j) : (∑ l ∈ s, f l).1 = ∑ l ∈ s, (f l).1 := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl

theorem sumSnd {S : Type} [CommRing S] (C : NonnegCochainComplex S) (φ : NonnegCochainMap C C) (j : ℕ) {ι : Type} (s : Finset ι)
    (f : ι → (C.cone φ).X j) : (∑ l ∈ s, f l).2 = ∑ l ∈ s, (f l).2 := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl

def conePow (P : ComplexTower₂.Pow U R₀ T T₀ Y) (θ : ∀ n, R n) (hθ : ∀ n, θ n ∈ R₀ n) :
    ComplexTower₂.Pow U R₀ (T.cone θ) (T₀.cone θ) Y where
  e l := subringLinearTowerConeMap (P.e l) θ hθ
  ι := subringLinearTowerConeMap P.ι θ hθ
  e0 := P.e0.cone θ
  he0 := ⟨P.he0.1, fun n i j v v' h => by
    have hc := hcomp θ n j (congrFun P.he0.1 i) v v' h
    refine Prod.ext (P.he0.2 n i j v.1 v'.1 hc.1) ?_
    cases j with
    | zero => rfl
    | succ k => exact P.he0.2 n i k v.2 v'.2 hc.2⟩
  zero i := (P.zero i).mono fun n hn j v => by
    refine Prod.ext (hn j v.1) ?_
    cases j with
    | zero => rfl
    | succ k => exact hn k v.2
  sh l i := by
    obtain ⟨i', h₁, h₂, hev⟩ := P.sh l i
    refine ⟨i', h₁, h₂, hev.mono fun n hn j v => Prod.ext (hn j v.1) ?_⟩
    cases j with
    | zero => rfl
    | succ k => exact hn k v.2
  con l i := by
    obtain ⟨i', h₁, h₂, hev⟩ := P.con l i
    refine ⟨i', h₁, h₂, hev.mono fun n hn j v => ?_⟩
    by_cases hl : l = 0
    · subst hl
      have hn' := fun j v => (hn j v).trans (if_pos rfl)
      rw [if_pos rfl]
      refine Prod.ext (hn' j v.1) ?_
      cases j with
      | zero => rfl
      | succ k => exact hn' k v.2
    · have hn' := fun j v => (hn j v).trans (if_neg hl)
      rw [if_neg hl]
      refine Prod.ext (hn' j v.1) ?_
      cases j with
      | zero => rfl
      | succ k => exact hn' k v.2
  sum i := by
    obtain ⟨k, i', h, hl, hev⟩ := P.sum i
    refine ⟨k, i', h, hl, hev.mono fun n hn j v => ⟨fun x => ?_, ?_⟩⟩
    · refine Prod.ext ((hn j v.1).1 x.1) ?_
      cases j with
      | zero => rfl
      | succ m => exact (hn m v.2).1 x.2
    · refine Prod.ext ?_ ?_
      · refine Eq.trans ?_ (sumFst (T.X n i) (mulC _ (θ n)) j Finset.univ _).symm
        exact (hn j v.1).2
      · cases j with
        | zero => rfl
        | succ m =>
          refine Eq.trans ?_ (sumSnd (T.X n i) (mulC _ (θ n)) (m + 1) Finset.univ _).symm
          exact (hn m v.2).2
end ConePowerSeriesStructure
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace KernelOperatorConvolution
section quot
variable {𝒢 : Type} [Group 𝒢] (K : Subgroup 𝒢) {W : Type} [AddCommMonoid W]

omit [AddCommMonoid W] in
theorem out_val {V : Type} (T : 𝒢 → V) (hT : ∀ x k, k ∈ K → T (x * k) = T x) (x : 𝒢) :
    T x = T (QuotientGroup.mk x : 𝒢 ⧸ K).out := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K x
  rw [hk, hT x k k.2]

theorem fs_left (T : 𝒢 → W) (hT : ∀ x k, k ∈ K → T (x * k) = T x) (h : 𝒢) :
    ∑ᶠ c : 𝒢 ⧸ K, T (h * c.out) = ∑ᶠ c : 𝒢 ⧸ K, T c.out := by
  have e : ∀ c : 𝒢 ⧸ K, T (h * c.out) = T (MulAction.toPerm h c).out := fun c => by
    rw [out_val K T hT (h * c.out)]
    congr 2
    show (QuotientGroup.mk (h * c.out) : 𝒢 ⧸ K) = h • c
    rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, QuotientGroup.out_eq']
  simp_rw [e]
  exact finsum_comp_equiv (f := fun c : 𝒢 ⧸ K => T c.out) (MulAction.toPerm h : Equiv.Perm (𝒢 ⧸ K))
end quot
section kern
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) [F.Additive]

theorem functorMap_zero_apply {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (v) :
    fm F (0 : M →ₗ[A] N) v = 0 := by
  unfold fm; rw [show ModuleCat.ofHom (0 : M →ₗ[A] N) = 0 from rfl, F.map_zero]; rfl
theorem functorMap_add_apply {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (φ ψ : M →ₗ[A] N) (v) :
    fm F (φ + ψ) v = fm F φ v + fm F ψ v := by
  unfold fm; rw [show ModuleCat.ofHom (φ + ψ) = ModuleCat.ofHom φ + ModuleCat.ofHom ψ from rfl, F.map_add]; rfl

variable {a b : FiniteCoefficientModule A P.Δ}
structure BiKern (ψ : 𝒢 → (a.X →ₗ[A] b.X)) : Prop where
  left : ∀ k (hk : k ∈ P.K) g, ψ (k * g) = (b.act ⟨k, P.le k hk⟩).comp (ψ g)
  right : ∀ k (hk : k ∈ P.K) g, ψ (g * k) = (ψ g).comp (a.act ⟨k, P.le k hk⟩)
  fin : {x : 𝒢 ⧸ P.K | ψ x.out ≠ 0}.Finite

def kTerm (ψ : 𝒢 → (a.X →ₗ[A] b.X)) (f : IndS P F a) (g x : 𝒢) : FX P F b := fm F (ψ x) (f.1 (g * x))

variable {P F}
omit [F.Additive] in
theorem kTerm_right {ψ : 𝒢 → (a.X →ₗ[A] b.X)} (h : BiKern P ψ) (f : IndS P F a) (g x k : 𝒢) (hk : k ∈ P.K) :
    kTerm P F ψ f g (x * k) = kTerm P F ψ f g x := by
  unfold kTerm
  rw [h.right k hk x, ← functorMap_comp₂, ← mul_assoc, f.2 k hk (g * x)]

theorem kTerm_supp {ψ : 𝒢 → (a.X →ₗ[A] b.X)} (h : BiKern P ψ) (f : IndS P F a) (g : 𝒢) :
    (Function.support fun c : 𝒢 ⧸ P.K => kTerm P F ψ f g c.out).Finite :=
  h.fin.subset fun c hc h0 => hc (by show fm F (ψ c.out) _ = 0; rw [h0, functorMap_zero_apply])

def kerOpF (ψ : 𝒢 → (a.X →ₗ[A] b.X)) (f : IndS P F a) (g : 𝒢) : FX P F b := ∑ᶠ c : 𝒢 ⧸ P.K, kTerm P F ψ f g c.out

theorem kerOpF_mem {ψ : 𝒢 → (a.X →ₗ[A] b.X)} (h : BiKern P ψ) (f : IndS P F a) : kerOpF ψ f ∈ IndS P F b := fun k hk g => by
  unfold kerOpF
  rw [map_finsum _ (kTerm_supp h f (g * k))]
  have e : ∀ c : 𝒢 ⧸ P.K, fm F (b.act ⟨k, P.le k hk⟩) (kTerm P F ψ f (g * k) c.out) = kTerm P F ψ f g (k * c.out) :=
    fun c => by unfold kTerm; rw [functorMap_comp₂, ← h.left k hk, mul_assoc]
  simp_rw [e]
  exact fs_left P.K (kTerm P F ψ f g) (fun x k' hk' => kTerm_right h f g x k' hk') k

def kerOp {ψ : 𝒢 → (a.X →ₗ[A] b.X)} (h : BiKern P ψ) : IndS P F a →ₗ[R] IndS P F b where
  toFun f := ⟨kerOpF ψ f, kerOpF_mem h f⟩
  map_add' f f' := Subtype.ext (funext fun g => by
    show kerOpF ψ (f + f') g = kerOpF ψ f g + kerOpF ψ f' g
    unfold kerOpF
    rw [← finsum_add_distrib (kTerm_supp h f g) (kTerm_supp h f' g)]
    exact finsum_congr fun c => by unfold kTerm; exact map_add _ _ _)
  map_smul' r f := Subtype.ext (funext fun g => by
    show kerOpF ψ (r • f) g = r • kerOpF ψ f g
    unfold kerOpF
    have e := map_finsum (DistribSMul.toAddMonoidHom (FX P F b) r) (kTerm_supp h f g)
    simp only [DistribSMul.toAddMonoidHom_apply] at e
    rw [e]
    exact finsum_congr fun c => by unfold kTerm; exact map_smul _ _ _)

theorem kerOp_val {ψ : 𝒢 → (a.X →ₗ[A] b.X)} (h : BiKern P ψ) (f : IndS P F a) (g : 𝒢) :
    (kerOp h f).1 g = ∑ᶠ c : 𝒢 ⧸ P.K, fm F (ψ c.out) (f.1 (g * c.out)) := rfl

theorem kerOp_rho {ψ : 𝒢 → (a.X →ₗ[A] b.X)} (h : BiKern P ψ) (γ : Γ) (f : IndS P F a) :
    kerOp h (inducedLeftTranslation P F a γ f) = inducedLeftTranslation P F b γ (kerOp h f) := Subtype.ext (funext fun g => by
  show ∑ᶠ c : 𝒢 ⧸ P.K, kTerm P F ψ (inducedLeftTranslation P F a γ f) g c.out =
    (F.obj _).ρ γ (∑ᶠ c : 𝒢 ⧸ P.K, kTerm P F ψ f (P.ι γ⁻¹ * g) c.out)
  rw [map_finsum _ (kTerm_supp h f _)]
  exact finsum_congr fun c => by
    show fm F (ψ c.out) ((F.obj _).ρ γ (f.1 (P.ι γ⁻¹ * (g * c.out)))) =
      (F.obj _).ρ γ (fm F (ψ c.out) (f.1 (P.ι γ⁻¹ * g * c.out)))
    rw [functorMap_rho, mul_assoc])
end kern
section
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] {P : HeckeMonoidDatum Γ 𝒢 σ}
  {F : ModuleCat.{0} A ⥤ Rep.{0} R Γ} [F.Additive] {a b : FiniteCoefficientModule A P.Δ}

theorem kerOp_add {ψ ψ' : 𝒢 → (a.X →ₗ[A] b.X)} (h : BiKern P ψ) (h' : BiKern P ψ') (h'' : BiKern P (ψ + ψ')) (f : IndS P F a) (g : 𝒢) :
    (kerOp h'' f).1 g = (kerOp h f).1 g + (kerOp h' f).1 g := by
  show ∑ᶠ c : 𝒢 ⧸ P.K, kTerm P F (ψ + ψ') f g c.out = ∑ᶠ c : 𝒢 ⧸ P.K, kTerm P F ψ f g c.out + ∑ᶠ c : 𝒢 ⧸ P.K, kTerm P F ψ' f g c.out
  rw [← finsum_add_distrib (kTerm_supp h f g) (kTerm_supp h' f g)]
  exact finsum_congr fun c => functorMap_add_apply F _ _ _

theorem kerOp_smul {ψ : 𝒢 → (a.X →ₗ[A] b.X)} (h : BiKern P ψ) (c : A) (r : R)
    (hs : ∀ v : FX P F b, fm F (c • LinearMap.id : b.X →ₗ[A] b.X) v = r • v) (h' : BiKern P (c • ψ)) (f : IndS P F a) (g : 𝒢) :
    (kerOp h' f).1 g = r • (kerOp h f).1 g := by
  show ∑ᶠ x : 𝒢 ⧸ P.K, kTerm P F (c • ψ) f g x.out = r • ∑ᶠ x : 𝒢 ⧸ P.K, kTerm P F ψ f g x.out
  have e := map_finsum (DistribSMul.toAddMonoidHom (FX P F b) r) (kTerm_supp h f g)
  simp only [DistribSMul.toAddMonoidHom_apply] at e
  rw [e]
  exact finsum_congr fun x => by
    show fm F (c • ψ x.out) _ = r • fm F (ψ x.out) _
    rw [show c • ψ x.out = (c • LinearMap.id) ∘ₗ ψ x.out from LinearMap.ext fun _ => rfl, ← functorMap_comp₂, hs]

theorem kernelOperator_postcomp_apply {c' : FiniteCoefficientModule A P.Δ} (φ : FiniteCoefficientModule.Hom b c') {ψ : 𝒢 → (a.X →ₗ[A] b.X)} (h : BiKern P ψ)
    (h' : BiKern P (fun x => φ.1.comp (ψ x))) (f : IndS P F a) (g : 𝒢) :
    (kerOp h' f).1 g = fm F φ.1 ((kerOp h f).1 g) := by
  show ∑ᶠ x : 𝒢 ⧸ P.K, kTerm P F (fun x => φ.1.comp (ψ x)) f g x.out = fm F φ.1 (∑ᶠ x : 𝒢 ⧸ P.K, kTerm P F ψ f g x.out)
  rw [map_finsum _ (kTerm_supp h f g)]
  exact finsum_congr fun x => (functorMap_comp₂ F _ _ _).symm

theorem kernelOperator_precomp_apply {a₀ : FiniteCoefficientModule A P.Δ} (φ : FiniteCoefficientModule.Hom a₀ a) {ψ : 𝒢 → (a.X →ₗ[A] b.X)} (h : BiKern P ψ)
    (h' : BiKern P (fun x => (ψ x).comp φ.1)) (f : IndS P F a₀) (g : 𝒢) :
    (kerOp h' f).1 g = (kerOp h ((indMap P F φ).hom f)).1 g := by
  show ∑ᶠ x : 𝒢 ⧸ P.K, kTerm P F (fun x => (ψ x).comp φ.1) f g x.out =
    ∑ᶠ x : 𝒢 ⧸ P.K, kTerm P F ψ ((indMap P F φ).hom f) g x.out
  exact finsum_congr fun x => (functorMap_comp₂ F _ _ _).symm

omit [F.Additive] in
theorem rep_inj (t : σ) (x x' : P.Δ) (hx : x ∈ P.rep t) (hx' : x' ∈ P.rep t)
    (e : (QuotientGroup.mk (x : 𝒢) : 𝒢 ⧸ P.K) = QuotientGroup.mk (x' : 𝒢)) : x = x' := by
  obtain ⟨k₁, h₁, k₂, h₂, e₁⟩ := P.dc t x hx
  have hq : (x' : 𝒢)⁻¹ * x ∈ P.K := QuotientGroup.eq.1 e.symm
  refine (P.uniq t k₁ h₁).unique ⟨hx, ?_⟩ ⟨hx', ?_⟩
  · rw [e₁, show (k₁ * P.t t * k₂ : 𝒢)⁻¹ * (k₁ * P.t t) = k₂⁻¹ by group]; exact inv_mem h₂
  · rw [show (x' : 𝒢)⁻¹ * (k₁ * P.t t) = (x' : 𝒢)⁻¹ * x * ((x : 𝒢)⁻¹ * (k₁ * P.t t)) by group]
    refine mul_mem hq ?_
    rw [e₁, show (k₁ * P.t t * k₂ : 𝒢)⁻¹ * (k₁ * P.t t) = k₂⁻¹ by group]; exact inv_mem h₂

theorem kerOp_act (t : σ) {ψ : 𝒢 → (a.X →ₗ[A] a.X)} (h : BiKern P ψ)
    (hs : ∀ x, ψ x ≠ 0 → ∃ k ∈ P.K, ∃ k' ∈ P.K, x = k * P.t t * k') (hv : ∀ x ∈ P.rep t, ψ x = a.act x)
    (f : IndS P F a) : kerOp h f = indU P F a t f := Subtype.ext (funext fun g => by
  show ∑ᶠ c : 𝒢 ⧸ P.K, kTerm P F ψ f g c.out = ∑ x ∈ P.rep t, fm F (a.act x) (f.1 (g * x))
  have hsub : (Function.support fun c : 𝒢 ⧸ P.K => kTerm P F ψ f g c.out) ⊆
      ((P.rep t).image fun x : P.Δ => (QuotientGroup.mk (x : 𝒢) : 𝒢 ⧸ P.K) : Set _) := fun c hc => by
    have h0 : ψ c.out ≠ 0 := fun h0 => hc (by show fm F (ψ c.out) _ = 0; rw [h0, functorMap_zero_apply])
    obtain ⟨k, hk, k', hk', e⟩ := hs _ h0
    obtain ⟨x, ⟨hx, hx'⟩, -⟩ := P.uniq t k hk
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨x, hx, ?_⟩)
    rw [← QuotientGroup.out_eq' c, QuotientGroup.eq, e,
      show (x : 𝒢)⁻¹ * (k * P.t t * k') = (x : 𝒢)⁻¹ * (k * P.t t) * k' by group]
    exact mul_mem hx' hk'
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_image fun x hx x' hx' e => rep_inj t x x' hx hx' e]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← out_val P.K (kTerm P F ψ f g) (fun y k hk => kTerm_right h f g y k hk) x]
  show fm F (ψ x) _ = _
  rw [hv x hx])
end
section
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] {P : HeckeMonoidDatum Γ 𝒢 σ}
  {F : ModuleCat.{0} A ⥤ Rep.{0} R Γ} [F.Additive] {a b c : FiniteCoefficientModule A P.Δ}

def functorMapEvalHom (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) [F.Additive] {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (v : (F.obj (ModuleCat.of A M)).V) : (M →ₗ[A] N) →+ (F.obj (ModuleCat.of A N)).V where
  toFun φ := fm F φ v
  map_zero' := functorMap_zero_apply F v
  map_add' φ ψ := functorMap_add_apply F φ ψ v

omit [F.Additive] in
theorem nz_out {ψ : 𝒢 → (a.X →ₗ[A] b.X)} (h : BiKern P ψ) (y : 𝒢) (hy : ψ y ≠ 0) :
    ψ (QuotientGroup.mk y : 𝒢 ⧸ P.K).out ≠ 0 := fun h0 => hy (by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul P.K y
  rw [hk] at h0
  have e := h.right _ (inv_mem k.2) (y * k)
  rw [mul_inv_cancel_right, h0, LinearMap.zero_comp] at e
  exact e)

def kTerm2 (ψ₁ : 𝒢 → (b.X →ₗ[A] c.X)) (ψ₂ : 𝒢 → (a.X →ₗ[A] b.X)) (f : IndS P F a) (g : 𝒢) (x : 𝒢 ⧸ P.K) (y : 𝒢) : FX P F c :=
  fm F ((ψ₁ x.out).comp (ψ₂ (x.out⁻¹ * y))) (f.1 (g * y))

omit [F.Additive] in
theorem kernelTerm_mul_right_of_mem {ψ₁ : 𝒢 → (b.X →ₗ[A] c.X)} {ψ₂ : 𝒢 → (a.X →ₗ[A] b.X)} (h₂ : BiKern P ψ₂) (f : IndS P F a) (g : 𝒢)
    (x : 𝒢 ⧸ P.K) (y k : 𝒢) (hk : k ∈ P.K) : kTerm2 ψ₁ ψ₂ f g x (y * k) = kTerm2 ψ₁ ψ₂ f g x y := by
  unfold kTerm2
  rw [show x.out⁻¹ * (y * k) = x.out⁻¹ * y * k by group, show g * (y * k) = g * y * k by group, h₂.right k hk,
    ← LinearMap.comp_assoc, ← functorMap_comp₂, f.2 k hk]

def sThree {ψ₁ : 𝒢 → (b.X →ₗ[A] c.X)} {ψ₂ : 𝒢 → (a.X →ₗ[A] b.X)} (h₁ : BiKern P ψ₁) (h₂ : BiKern P ψ₂) : Finset (𝒢 ⧸ P.K) :=
  h₁.fin.toFinset.biUnion fun x => h₂.fin.toFinset.image fun d => x.out • d

omit [F.Additive] in
theorem mem_sThree {ψ₁ : 𝒢 → (b.X →ₗ[A] c.X)} {ψ₂ : 𝒢 → (a.X →ₗ[A] b.X)} (h₁ : BiKern P ψ₁) (h₂ : BiKern P ψ₂)
    (x d : 𝒢 ⧸ P.K) (h0 : (ψ₁ x.out).comp (ψ₂ (x.out⁻¹ * d.out)) ≠ 0) : d ∈ sThree h₁ h₂ := by
  have n1 : ψ₁ x.out ≠ 0 := fun e => h0 (by rw [e, LinearMap.zero_comp])
  have n2 : ψ₂ (x.out⁻¹ * d.out) ≠ 0 := fun e => h0 (by rw [e, LinearMap.comp_zero])
  refine Finset.mem_biUnion.2 ⟨x, h₁.fin.mem_toFinset.2 n1, Finset.mem_image.2 ⟨_, h₂.fin.mem_toFinset.2 (nz_out h₂ _ n2), ?_⟩⟩
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_inv_cancel_left, QuotientGroup.out_eq']

theorem kerOp_conv {ψ₁ : 𝒢 → (b.X →ₗ[A] c.X)} {ψ₂ : 𝒢 → (a.X →ₗ[A] b.X)} {χ : 𝒢 → (a.X →ₗ[A] c.X)}
    (h₁ : BiKern P ψ₁) (h₂ : BiKern P ψ₂) (h₃ : BiKern P χ)
    (hχ : ∀ g, χ g = ∑ᶠ x : 𝒢 ⧸ P.K, (ψ₁ x.out).comp (ψ₂ (x.out⁻¹ * g))) (f : IndS P F a) (g : 𝒢) :
    (kerOp h₃ f).1 g = (kerOp h₁ (kerOp h₂ f)).1 g := by
  have lhs : (kerOp h₃ f).1 g = ∑ d ∈ sThree h₁ h₂, ∑ x ∈ h₁.fin.toFinset, kTerm2 ψ₁ ψ₂ f g x d.out := by
    rw [kerOp_val]
    have e : ∀ d : 𝒢 ⧸ P.K, fm F (χ d.out) (f.1 (g * d.out)) = ∑ x ∈ h₁.fin.toFinset, kTerm2 ψ₁ ψ₂ f g x d.out := fun d => by
      have hs : (Function.support fun x : 𝒢 ⧸ P.K => (ψ₁ x.out).comp (ψ₂ (x.out⁻¹ * d.out))) ⊆ h₁.fin.toFinset :=
        fun x hx => h₁.fin.mem_toFinset.2 fun e => hx (by show (ψ₁ x.out).comp _ = 0; rw [e, LinearMap.zero_comp])
      rw [hχ, finsum_eq_sum_of_support_subset _ hs]
      exact map_sum (functorMapEvalHom F (f.1 (g * d.out))) _ _
    simp_rw [e]
    refine finsum_eq_sum_of_support_subset _ fun d hd => ?_
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    exact mem_sThree h₁ h₂ x d fun h0 => hx (by unfold kTerm2; rw [h0, functorMap_zero_apply])
  have rhs : (kerOp h₁ (kerOp h₂ f)).1 g = ∑ x ∈ h₁.fin.toFinset, ∑ d ∈ sThree h₁ h₂, kTerm2 ψ₁ ψ₂ f g x d.out := by
    rw [kerOp_val]
    have e : ∀ x : 𝒢 ⧸ P.K, fm F (ψ₁ x.out) ((kerOp h₂ f).1 (g * x.out)) =
        ∑ d ∈ sThree h₁ h₂, kTerm2 ψ₁ ψ₂ f g x d.out := fun x => by
      rw [kerOp_val, map_finsum (fm F (ψ₁ x.out)) (f := fun d : 𝒢 ⧸ P.K => fm F (ψ₂ d.out) (f.1 (g * x.out * d.out)))
        (kTerm_supp h₂ f (g * x.out))]
      have e2 : ∀ d : 𝒢 ⧸ P.K, fm F (ψ₁ x.out) (fm F (ψ₂ d.out) (f.1 (g * x.out * d.out))) = kTerm2 ψ₁ ψ₂ f g x (x.out * d.out) :=
        fun d => by unfold kTerm2; rw [inv_mul_cancel_left, ← mul_assoc, functorMap_comp₂]
      simp_rw [e2]
      rw [fs_left P.K (kTerm2 ψ₁ ψ₂ f g x) (fun y k hk => kernelTerm_mul_right_of_mem h₂ f g x y k hk) x.out]
      exact finsum_eq_sum_of_support_subset _ fun d hd =>
        mem_sThree h₁ h₂ x d fun h0 => hd (by show fm F _ _ = 0; rw [h0, functorMap_zero_apply])
    simp_rw [e]
    exact finsum_eq_sum_of_support_subset _ fun x hx =>
      h₁.fin.mem_toFinset.2 fun h0 => hx (Finset.sum_eq_zero fun d _ => by unfold kTerm2; rw [h0, LinearMap.zero_comp, functorMap_zero_apply])
  rw [lhs, rhs, Finset.sum_comm]
end
end KernelOperatorConvolution
end Classicality
end
end

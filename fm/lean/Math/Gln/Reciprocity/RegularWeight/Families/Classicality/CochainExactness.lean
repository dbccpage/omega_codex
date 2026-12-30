import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CochainTermwiseExactness
variable {T Γ Y : Type} [CommRing T] [Group Γ] [MulAction Γ Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)
theorem coefficientChangeMap_val₂ {N N' : Rep.{0} T Γ} (u : N ⟶ N') (k : ℕ) (v : (cyC 𝒜 ℬ N).X k) (y) :
    ((coefficientChangeMap 𝒜 ℬ u).f k v).1 y = if 𝒜.fr.mem (Set.range y) then u.hom (v.1 y) else 0 := rfl
theorem coch_zero {N : Rep.{0} T Γ} {k : ℕ} (v : (cyC 𝒜 ℬ N).X k) (y) (h : ¬ 𝒜.fr.mem (Set.range y)) : v.1 y = 0 :=
  v.2.2 y (Or.inl h)
variable {N₁ N₂ N₃ : Rep.{0} T Γ} (f : N₁ ⟶ N₂) (g : N₂ ⟶ N₃)
theorem coefficientChangeMap_injective₂ (hf : Function.Injective f.hom) (k : ℕ) : Function.Injective ((coefficientChangeMap 𝒜 ℬ f).f k) := fun v v' e =>
  Subtype.ext (funext fun y => by
    have := congrArg (fun x => x.1 y) e
    simp only [coefficientChangeMap_val₂] at this
    by_cases hy : 𝒜.fr.mem (Set.range y)
    · rw [if_pos hy, if_pos hy] at this; exact hf this
    · rw [coch_zero 𝒜 ℬ v y hy, coch_zero 𝒜 ℬ v' y hy])
def CochainSupportCondition {n : ℕ} (y : Fin n → Γ × Y) : Prop := 𝒜.fr.mem (Set.range y) ∧ ¬ ℬ.fr.mem (Set.range y)
theorem support_smul_iff {n : ℕ} (γ : Γ) (y : Fin n → Γ × Y) : CochainSupportCondition 𝒜 ℬ (γ • y) ↔ CochainSupportCondition 𝒜 ℬ y := by
  unfold CochainSupportCondition; rw [𝒜.fr.smul_iff, ℬ.fr.smul_iff]
theorem coch_zero' {N : Rep.{0} T Γ} {k : ℕ} (v : (cyC 𝒜 ℬ N).X k) (y) (h : ¬ CochainSupportCondition 𝒜 ℬ y) : v.1 y = 0 :=
  v.2.2 y (by unfold CochainSupportCondition at h; tauto)
def lift (s : N₃ → N₂) (k : ℕ) (w : (cyC 𝒜 ℬ N₃).X k) : (cyC 𝒜 ℬ N₂).X k :=
  ⟨fun y => if CochainSupportCondition 𝒜 ℬ y then N₂.ρ (y 0).1 (s (w.1 ((y 0).1⁻¹ • y))) else 0, fun γ y => by
    simp only [support_smul_iff]
    split_ifs
    · have e : ((γ • y) 0).1 = γ * (y 0).1 := rfl
      rw [e, map_mul, Module.End.mul_apply, smul_smul, mul_inv_rev, inv_mul_cancel_right]
    · exact (map_zero _).symm,
    fun y h => if_neg fun h' => by unfold CochainSupportCondition at h'; tauto⟩
theorem coefficientChangeMap_surjective (hg : Function.Surjective g.hom) (k : ℕ) : Function.Surjective ((coefficientChangeMap 𝒜 ℬ g).f k) := fun w => by
  refine ⟨lift 𝒜 ℬ (Function.surjInv hg) k w, Subtype.ext (funext fun y => ?_)⟩
  rw [coefficientChangeMap_val₂]
  by_cases hs : CochainSupportCondition 𝒜 ℬ y
  · rw [if_pos hs.1]
    show g.hom (if CochainSupportCondition 𝒜 ℬ y then _ else 0) = _
    rw [if_pos hs, Rep.hom_comm_apply, Function.surjInv_eq hg, ← w.2.1, smul_inv_smul]
  · rw [coch_zero' 𝒜 ℬ w y hs]
    split_ifs
    · show g.hom (if CochainSupportCondition 𝒜 ℬ y then _ else 0) = 0
      rw [if_neg hs, map_zero]
    · rfl
theorem range_eq_ker_coefficientChangeMap (hf : Function.Injective f.hom) (hfg : ∀ v, g.hom v = 0 ↔ ∃ u, f.hom u = v) (k : ℕ) :
    LinearMap.range ((coefficientChangeMap 𝒜 ℬ f).f k) = LinearMap.ker ((coefficientChangeMap 𝒜 ℬ g).f k) := by
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    refine Subtype.ext (funext fun y => ?_)
    rw [coefficientChangeMap_val₂]
    split_ifs with h
    · rw [coefficientChangeMap_val₂, if_pos h]; exact (hfg _).2 ⟨_, rfl⟩
    · rfl
  · intro hv
    have ex : ∀ y, ∃ u, f.hom u = v.1 y := fun y => by
      by_cases h : 𝒜.fr.mem (Set.range y)
      · have := congrArg (fun x => x.1 y) (LinearMap.mem_ker.1 hv)
        simp only [coefficientChangeMap_val₂, if_pos h] at this
        exact (hfg _).1 this
      · exact ⟨0, by rw [map_zero, coch_zero 𝒜 ℬ v y h]⟩
    choose u hu using ex
    refine ⟨⟨u, fun γ y => hf (by rw [hu, v.2.1, Rep.hom_comm_apply, hu]), fun y h => hf (by rw [hu, v.2.2 y h, map_zero])⟩,
      Subtype.ext (funext fun y => ?_)⟩
    show (if 𝒜.fr.mem (Set.range y) then f.hom (u y) else 0) = v.1 y
    split_ifs with h
    · exact hu y
    · exact (coch_zero 𝒜 ℬ v y h).symm
end CochainTermwiseExactness
end Classicality
end
end
section

open ChangeOfWeight Filter
open scoped Classical

noncomputable section
namespace Classicality
namespace UltrafilterKillingExtension
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ}

theorem ultra_kill (T : ComplexTower₂ R) (j i : ℕ) (b : ∀ n, R n) (h : ∀ x : T.UltraproductCohomology₂ U j i, b • x = 0) :
    ∀ᶠ n in (U : Filter ℕ), ∀ x : ComplexCohomology (T.X n i) j, b n • x = 0 := by
  by_contra hc
  have hS : ∀ᶠ n in (U : Filter ℕ), ∃ x : ComplexCohomology (T.X n i) j, b n • x ≠ 0 := by
    rw [← Ultrafilter.eventually_not] at hc
    filter_upwards [hc] with n hn
    exact not_forall.mp hn
  let x : ∀ n, ComplexCohomology (T.X n i) j := fun n => if hn : ∃ x : ComplexCohomology (T.X n i) j, b n • x ≠ 0 then hn.choose else 0
  have hx : Submodule.Quotient.mk (p := UPz U R fun n => ComplexCohomology (T.X n i) j) (b • x) = 0 := h (Submodule.Quotient.mk x)
  rw [Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨n, hn1, hn2⟩ := (hS.and hx).exists
  have e : (b • x) n = b n • hn1.choose := by
    show b n • x n = _
    simp only [x, dif_pos hn1]
  exact hn1.choose_spec (e ▸ hn2)

theorem kill_mid (hL : T.TowerLongExactSequence) {T₁ T₂ T₃ : ComplexTower₂ R} (f : T₁.Hom T₂) (g : T₂.Hom T₃) (hs : ComplexTower₂.Ses U f g)
    (b₁ : T₁.Bdd U) (b₂ : T₂.Bdd U) (b₃ : T₃.Bdd U) (o₁ : T₁.Onto U) (o₂ : T₂.Onto U) (o₃ : T₃.Onto U)
    (b c : ∀ n, R n) (h₁ : ∀ j (x : T₁.L U j), b • x = 0) (h₃ : ∀ j (x : T₃.L U j), c • x = 0) :
    ∀ j (x : T₂.L U j), (b * c) • x = 0 := by
  obtain ⟨δ, -, hex⟩ := hL R U T₁ T₂ T₃ f g hs b₁ b₂ b₃ o₁ o₂ o₃
  intro j x
  have hk : c • x ∈ LinearMap.ker (g.lm U j) := by rw [LinearMap.mem_ker, map_smul, h₃]
  rw [← (hex j).1] at hk
  obtain ⟨y, hy⟩ := hk
  rw [mul_smul, ← hy, ← map_smul, h₁, map_zero]

theorem kill_quo (hL : T.TowerLongExactSequence) {T₁ T₂ T₃ : ComplexTower₂ R} (f : T₁.Hom T₂) (g : T₂.Hom T₃) (hs : ComplexTower₂.Ses U f g)
    (b₁ : T₁.Bdd U) (b₂ : T₂.Bdd U) (b₃ : T₃.Bdd U) (o₁ : T₁.Onto U) (o₂ : T₂.Onto U) (o₃ : T₃.Onto U)
    (b c : ∀ n, R n) (h₂ : ∀ j (x : T₂.L U j), b • x = 0) (h₁ : ∀ j (x : T₁.L U j), c • x = 0) :
    ∀ j (x : T₃.L U j), (b * c) • x = 0 := by
  obtain ⟨δ, -, hex⟩ := hL R U T₁ T₂ T₃ f g hs b₁ b₂ b₃ o₁ o₂ o₃
  intro j x
  have hk : c • x ∈ LinearMap.ker (δ j) := by rw [LinearMap.mem_ker, map_smul, h₁]
  rw [← (hex j).2.1] at hk
  obtain ⟨y, hy⟩ := hk
  rw [mul_smul, ← hy, ← map_smul, h₂, map_zero]
end UltrafilterKillingExtension
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace InducedSupportFiltration
section
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (M : FiniteCoefficientModule A P.Δ) {r : ℕ} (ℓ : 𝒢 → Fin r)
def ev (f : Ind P F M) (g : 𝒢) : FX P F M := (f : IndS P F M).1 g
def SR (c : ℕ) : Submodule R (IndS P F M) where
  carrier := {f | ∀ g, (ℓ g).val < c → f.1 g = 0}
  add_mem' := fun ha hb g h => by rw [Submodule.coe_add, Pi.add_apply, ha g h, hb g h, add_zero]
  zero_mem' := fun g h => rfl
  smul_mem' := fun a f hf g h => by rw [Submodule.coe_smul, Pi.smul_apply, hf g h, smul_zero]
variable {ℓ} (hd : ∀ g, ∀ x ∈ P.Δ, ℓ (g * x) ≤ ℓ g)
include hd in
theorem sr_U (c : ℕ) (a : σ) (f : IndS P F M) (hf : f ∈ SR P F M ℓ c) : indU P F M a f ∈ SR P F M ℓ c := fun g h => by
  show ∑ x ∈ P.rep a, fm F (M.act x) (f.1 (g * x)) = 0
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [hf _ (lt_of_le_of_lt (Fin.le_def.1 (hd g x x.2)) h), map_zero]
include hd in
theorem sr_A (c : ℕ) (p : MvPolynomial σ R) (f : IndS P F M) (hf : f ∈ SR P F M ℓ c) : indA P F M p f ∈ SR P F M ℓ c := by
  induction p using MvPolynomial.induction_on generalizing f with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply]
    exact (SR P F M ℓ c).smul_mem a hf
  | add p q hp hq => rw [map_add, LinearMap.add_apply]; exact (SR P F M ℓ c).add_mem (hp f hf) (hq f hf)
  | mul_X p a hp => rw [map_mul, indA_X, Module.End.mul_apply]; exact hp _ (sr_U P F M hd c a f hf)
def S (c : ℕ) : Submodule (MvPolynomial σ R) (Ind P F M) where
  carrier := {f | ∀ g, (ℓ g).val < c → ev P F M f g = 0}
  add_mem' := fun ha hb => (SR P F M ℓ c).add_mem ha hb
  zero_mem' := (SR P F M ℓ c).zero_mem
  smul_mem' := fun p f hf => sr_A P F M hd c p f hf
variable (hl : ∀ γ g, ℓ (P.ι γ * g) = ℓ g)
def act (γ : Γ) : Ind P F M →ₗ[MvPolynomial σ R] Ind P F M := (indRep P F M).ρ γ
theorem act_one (f : Ind P F M) : act P F M 1 f = f := by
  unfold act; rw [map_one]; rfl
theorem act_mul (x y : Γ) (f : Ind P F M) : act P F M (x * y) f = act P F M x (act P F M y f) := by
  unfold act; rw [map_mul]; rfl
include hl in
theorem s_G (c : ℕ) (γ : Γ) (f : Ind P F M) (hf : f ∈ S P F M hd c) : act P F M γ f ∈ S P F M hd c := fun g h => by
  show (F.obj (ModuleCat.of A M.X)).ρ γ (ev P F M f (P.ι γ⁻¹ * g)) = 0
  rw [hf _ (by rw [hl]; exact h), map_zero]
def rep (c : ℕ) : Rep.{0} (MvPolynomial σ R) Γ := Rep.of (X := S P F M hd c)
  { toFun := fun γ =>
      { toFun := fun f => ⟨act P F M γ f.1, s_G P F M hd hl c γ f.1 f.2⟩
        map_add' := fun f f' => Subtype.ext ((act P F M γ).map_add f.1 f'.1)
        map_smul' := fun p f => Subtype.ext ((act P F M γ).map_smul p f.1) }
    map_one' := LinearMap.ext fun f => Subtype.ext (act_one P F M f.1)
    map_mul' := fun x y => LinearMap.ext fun f => Subtype.ext (act_mul P F M x y f.1) }
def incl {c c' : ℕ} (h : c ≤ c') : rep P F M hd hl c' ⟶ rep P F M hd hl c := Rep.ofHom
  ⟨Submodule.inclusion fun f hf g hg => hf g (lt_of_lt_of_le hg h), fun γ => LinearMap.ext fun f => rfl⟩
def toInd (c : ℕ) : rep P F M hd hl c ⟶ indRep P F M := Rep.ofHom ⟨(S P F M hd c).subtype, fun γ => LinearMap.ext fun f => rfl⟩
def ofInd : indRep P F M ⟶ rep P F M hd hl 0 := Rep.ofHom
  ⟨LinearMap.codRestrict (S P F M hd 0) LinearMap.id fun f g hg => absurd hg (Nat.not_lt_zero _),
    fun γ => LinearMap.ext fun f => rfl⟩
end
end InducedSupportFiltration
end Classicality
end
end

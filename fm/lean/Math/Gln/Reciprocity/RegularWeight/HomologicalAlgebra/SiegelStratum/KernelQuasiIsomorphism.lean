import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.SiegelStratum.CocyclesAndCoboundaries
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.EquivariantCochains.BijectivityViaCocycles
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.Statements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.FunctionSpaces
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GlobalData
section

open CategoryTheory ChangeOfWeight
open scoped Classical
set_option linter.unusedSectionVars false

noncomputable section
namespace IntegralDuality
namespace RestrictionKernelQuasiIso
open CocycleCohomologyTransfer CocyclePullbackComparison Classicality

abbrev allFreeFamily (Γ Y : Type) [Group Γ] [MulAction Γ Y] : InvariantDownwardFamily Γ (Γ × Y) := (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr

theorem fr_mem {Γ Y : Type} [Group Γ] [MulAction Γ Y] (𝒜 : InvariantDownwardFamily Γ Y) {j : ℕ} (y : Fin (j + 1) → Γ × Y) :
    𝒜.fr.mem (Set.range y) ↔ 𝒜.mem (Set.range fun i => (y i).2) := by
  show 𝒜.mem (Prod.snd '' Set.range y) ↔ _
  rw [← Set.range_comp]; rfl

theorem fr_mem_range_tmap_iff {Γ Γ' Y Y' : Type} [Group Γ] [Group Γ'] [MulAction Γ Y] [MulAction Γ' Y'] (φ : Γ' →* Γ) (ψ : Y' → Y)
    (𝒜 : InvariantDownwardFamily Γ Y) {j : ℕ} (y : Fin (j + 1) → Γ' × Y') :
    𝒜.fr.mem (Set.range (tupleMap φ ψ y)) ↔ 𝒜.mem (ψ '' Set.range fun i => (y i).2) := by
  rw [fr_mem, ← Set.range_comp]; rfl

theorem pull_val' {Γ Γ' Y Y' T : Type} [Group Γ] [Group Γ'] [MulAction Γ Y] [MulAction Γ' Y'] [CommRing T]
    {𝒜 ℬ : InvariantDownwardFamily Γ Y} {𝒜' ℬ' : InvariantDownwardFamily Γ' Y'} (m : Mor 𝒜' ℬ' 𝒜 ℬ) {N : Rep.{0} T Γ} (j : ℕ) (f : coch 𝒜.fr ℬ.fr N j) (y) :
    (m.fr.pull (𝟙 (Rep.res m.φ N)) j f).1 y = if 𝒜'.fr.mem (Set.range y) then f.1 (tupleMap m.φ m.ψ y) else 0 := rfl

section
variable {Γ Γ' Y Y' T : Type} [Group Γ] [Group Γ'] [MulAction Γ Y] [MulAction Γ' Y'] [CommRing T]
  {𝒮 ℬ : InvariantDownwardFamily Γ Y} {ℬ' : InvariantDownwardFamily Γ' Y'} (m : Mor InvariantDownwardFamily.all ℬ' 𝒮 ℬ) (N : Rep.{0} T Γ)

def morA : Mor (InvariantDownwardFamily.all : InvariantDownwardFamily Γ' Y') ℬ' InvariantDownwardFamily.all ℬ := ⟨m.φ, m.ψ, m.eqv, fun _ _ => trivial, m.hB⟩

def stratumRestriction (j : ℕ) : coch (allFreeFamily Γ Y) ℬ.fr N j →ₗ[T] coch (allFreeFamily Γ' Y') ℬ'.fr (Rep.res m.φ N) j :=
  (morA m).fr.pull (𝟙 (Rep.res m.φ N)) j

theorem stratumRestriction_val (j : ℕ) (c : coch (allFreeFamily Γ Y) ℬ.fr N j) (y) : (stratumRestriction m N j c).1 y = c.1 (tupleMap m.φ m.ψ y) := by
  show (if (allFreeFamily Γ' Y').mem (Set.range y) then c.1 (tupleMap m.φ m.ψ y) else 0) = _
  exact if_pos (show (allFreeFamily Γ' Y').mem (Set.range y) from trivial)

theorem stratumRestriction_d (j : ℕ) (c : coch (allFreeFamily Γ Y) ℬ.fr N j) :
    stratumRestriction m N (j + 1) (dCo _ _ N j c) = dCo _ _ _ j (stratumRestriction m N j c) := (Mor.pull_d _ _ _ _).symm

def kSub (j : ℕ) : Submodule T (coch (allFreeFamily Γ Y) ℬ.fr N j) := LinearMap.ker (stratumRestriction m N j)

def kernelComplex : NonnegCochainComplex T where
  X j := kSub m N j
  d j := (dCo _ _ N j).restrict fun c hc => by
    simp only [kSub, LinearMap.mem_ker] at hc ⊢; rw [stratumRestriction_d, hc, map_zero]
  dd j v := Subtype.ext (dCo_dCo _ _ _ j v.1)

theorem kCx_d (j : ℕ) (v : (kernelComplex m N).X j) : ((kernelComplex m N).d j v).1 = dCo _ _ N j v.1 := rfl

variable (hle : ℬ.FamilyLe 𝒮)

def relativeCochainMap : NonnegCochainMap (cyC InvariantDownwardFamily.all 𝒮 N) (cyC InvariantDownwardFamily.all ℬ N) :=
  cyM (Mor.ofLe (𝒜 := InvariantDownwardFamily.all) (ℬ := 𝒮) (𝒜' := InvariantDownwardFamily.all) (ℬ' := ℬ) (fun _ h => h) fun A _ h => hle A h) (𝟙 N)

theorem relativeCochainMap_val (j : ℕ) (c : (cyC InvariantDownwardFamily.all 𝒮 N).X j) : ((relativeCochainMap N hle).f j c).1 = c.1 := funext fun y => by
  show (if (allFreeFamily Γ Y).mem (Set.range y) then c.1 (fun i => Prod.map (MonoidHom.id Γ) id (y i)) else 0) = c.1 y
  exact if_pos (show (allFreeFamily Γ Y).mem (Set.range y) from trivial)

theorem mem_S (j : ℕ) (y' : Fin (j + 1) → Γ' × Y') : 𝒮.fr.mem (Set.range (tupleMap m.φ m.ψ y')) := by
  rw [fr_mem_range_tmap_iff]; exact m.hA _ trivial

theorem relativeCochainMap_mem_kSub (j : ℕ) (c : (cyC InvariantDownwardFamily.all 𝒮 N).X j) : (relativeCochainMap N hle).f j c ∈ kSub m N j := by
  show stratumRestriction m N j _ = 0
  refine Subtype.ext (funext fun y' => (stratumRestriction_val m N j _ y').trans ?_)
  rw [relativeCochainMap_val]
  exact c.2.2 _ (Or.inr (mem_S m j y'))

def toKernelComplex : NonnegCochainMap (cyC InvariantDownwardFamily.all 𝒮 N) (kernelComplex m N) where
  f j := ((relativeCochainMap N hle).f j).codRestrict (kSub m N j) (relativeCochainMap_mem_kSub m N hle j)
  comm j v := Subtype.ext ((relativeCochainMap N hle).comm j v)

theorem toKernelComplex_val (j : ℕ) (c : (cyC InvariantDownwardFamily.all 𝒮 N).X j) : ((toKernelComplex m N hle).f j c).1.1 = c.1 := relativeCochainMap_val N hle j c

variable (𝒮) in
def restrictToSubfamily (j : ℕ) : coch (allFreeFamily Γ Y) ℬ.fr N j →ₗ[T] coch 𝒮.fr ℬ.fr N j :=
  (Mor.ofLe (𝒜 := InvariantDownwardFamily.all) (ℬ := ℬ) (𝒜' := 𝒮) (ℬ' := ℬ) (fun _ _ => trivial) fun _ _ h => h).fr.pull (𝟙 N) j

variable (𝒮) in
theorem restrictToSubfamily_val (j : ℕ) (c : coch (allFreeFamily Γ Y) ℬ.fr N j) (y) :
    (restrictToSubfamily 𝒮 N j c).1 y = if 𝒮.fr.mem (Set.range y) then c.1 y else 0 := by
  rfl

variable (𝒮) in
theorem restrictToSubfamily_d (j : ℕ) (c : coch (allFreeFamily Γ Y) ℬ.fr N j) : restrictToSubfamily 𝒮 N (j + 1) (dCo _ _ N j c) = dCo _ _ _ j (restrictToSubfamily 𝒮 N j c) :=
  (Mor.pull_d _ _ _ _).symm

variable (𝒮) in
def extendFromSubfamily (j : ℕ) (w : coch 𝒮.fr ℬ.fr N j) : coch (allFreeFamily Γ Y) ℬ.fr N j :=
  ⟨w.1, w.2.1, fun y h => w.2.2 y (Or.inr (h.resolve_left fun h' => h' trivial))⟩

variable (𝒮) in
theorem restrictToSubfamily_extendFromSubfamily (j : ℕ) (w : coch 𝒮.fr ℬ.fr N j) : restrictToSubfamily 𝒮 N j (extendFromSubfamily 𝒮 N j w) = w := Subtype.ext (funext fun y => by
  rw [restrictToSubfamily_val]; split_ifs with h
  · rfl
  · exact (w.2.2 y (Or.inl h)).symm)

abbrev pQ (j : ℕ) : coch 𝒮.fr ℬ.fr N j →ₗ[T] coch (allFreeFamily Γ' Y') ℬ'.fr (Rep.res m.φ N) j := m.fr.pull (𝟙 (Rep.res m.φ N)) j

theorem pQ_resQ_eq_pullB (j : ℕ) (c : coch (allFreeFamily Γ Y) ℬ.fr N j) : pQ m N j (restrictToSubfamily 𝒮 N j c) = stratumRestriction m N j c :=
  Subtype.ext (funext fun y' => by
    rw [pull_val', if_pos (show (allFreeFamily Γ' Y').mem (Set.range y') from trivial), restrictToSubfamily_val, if_pos (mem_S m j y')]
    exact (stratumRestriction_val m N j c y').symm)

theorem pQ_dCo_comm (j : ℕ) (w : coch 𝒮.fr ℬ.fr N j) : pQ m N (j + 1) (dCo _ _ N j w) = dCo _ _ _ j (pQ m N j w) :=
  (Mor.pull_d _ _ _ _).symm

variable (𝒮) in
theorem exists_of_restrictToSubfamily_eq_zero (j : ℕ) (c : coch (allFreeFamily Γ Y) ℬ.fr N j) (h : restrictToSubfamily 𝒮 N j c = 0) :
    ∃ c₀ : coch (allFreeFamily Γ Y) 𝒮.fr N j, c₀.1 = c.1 := by
  refine ⟨⟨c.1, c.2.1, fun y hy => ?_⟩, rfl⟩
  rcases hy with hy | hy
  · exact absurd (show (allFreeFamily Γ Y).mem (Set.range y) from trivial) hy
  · have := congrArg (fun v => v.1 y) h
    simp only [restrictToSubfamily_val, if_pos hy] at this
    exact this
end

section
variable {Γ Γ' Y Y' T : Type} [Group Γ] [Group Γ'] [MulAction Γ Y] [MulAction Γ' Y'] [CommRing T]
  {𝒮 ℬ : InvariantDownwardFamily Γ Y} {ℬ' : InvariantDownwardFamily Γ' Y'} (m : Mor InvariantDownwardFamily.all ℬ' 𝒮 ℬ) (N : Rep.{0} T Γ) (hle : ℬ.FamilyLe 𝒮)

theorem dCo_congr {𝒞 𝒟 𝒟' : InvariantDownwardFamily Γ (Γ × Y)} {n : ℕ} (f : coch 𝒞 𝒟 N n) (g : coch 𝒞 𝒟' N n) (h : f.1 = g.1) :
    (dCo 𝒞 𝒟 N n f).1 = (dCo 𝒞 𝒟' N n g).1 := funext fun y => by rw [dCo_val, dCo_val, h]

theorem pQ_surjective (hms : m.Strat) (j : ℕ) (e : coch (allFreeFamily Γ' Y') ℬ'.fr (Rep.res m.φ N) j) : ∃ w, pQ m N j w = e := by
  obtain ⟨c, hc⟩ := ext_coch m.φ m.ψ m.eqv hms.injG hms.injY 𝒮.fr ℬ.fr (allFreeFamily Γ' Y') ℬ'.fr N j e (fun y' _ hB =>
    ⟨mem_S m j y', fun h => hB ((fr_mem ℬ' y').2 (hms.iffB _ ((fr_mem_range_tmap_iff m.φ m.ψ ℬ y').1 h)))⟩)
  refine ⟨c, Subtype.ext (funext fun y' => ?_)⟩
  rw [pull_val', if_pos (show (allFreeFamily Γ' Y').mem (Set.range y') from trivial)]
  have := hc 1 y'
  rw [one_smul, map_one] at this
  exact this

theorem kernelComplex_ext {j : ℕ} {a b : (kernelComplex m N).X j} (h : a.1.1 = b.1.1) : a = b := Subtype.ext (Subtype.ext h)

theorem eq_zero_of_mem_bdy_zero {𝒞 𝒟 : InvariantDownwardFamily Γ (Γ × Y)} (w : coch 𝒞 𝒟 N 0) (h : w ∈ boundary₂ 𝒞 𝒟 N 0) : w = 0 := (Submodule.mem_bot T).1 h

theorem hm_inclK_bijective (hE : Elem) (hS : StratumRestrictionSurjective) (hI : StrataRestrictionInjective) (hms : m.Strat)
    (hcov : ∀ A : Set Y, A.Finite → A.Nonempty → 𝒮.mem A → ¬ ℬ.mem A → ∃ γ : Γ, (γ • ·) '' A ⊆ Set.range m.ψ) (j : ℕ) :
    Function.Bijective (hm (toKernelComplex m N hle) j) := by
  have hI' := fun n u hu hp => mem_bdy_of_cocycle_of_pull_mem_bdy hE hI m hms hcov N n u hu hp
  have hS' := fun n e he => exists_cocycle_pull_sub_mem_bdy hE hS m hms N n e he
  have van : ∀ n (c : coch (allFreeFamily Γ Y) ℬ.fr N n) (z : coch (allFreeFamily Γ Y) 𝒮.fr N n), c.1 = z.1 → restrictToSubfamily 𝒮 N n c = 0 :=
    fun n c z h => Subtype.ext (funext fun y => by
      rw [restrictToSubfamily_val]; split_ifs with hy
      · rw [h]; exact z.2.2 y (Or.inr hy)
      · rfl)
  refine ⟨hm_injective_of_cocycles _ j fun z hz hB => ?_, hm_surjective_of_cocycles _ j fun z' hz' => ?_⟩
  · cases j with
    | zero =>
      have h1 : (toKernelComplex m N hle).f 0 z = 0 := (Submodule.mem_bot T).1 hB
      refine (Submodule.mem_bot T).2 (Subtype.ext ?_)
      rw [← toKernelComplex_val m N hle 0 z, h1]; rfl
    | succ k =>
      obtain ⟨κ, hκ⟩ := LinearMap.mem_range.1 hB
      have hκv : (dCo _ _ N k κ.1).1 = z.1 := by
        rw [← toKernelComplex_val m N hle (k + 1) z, ← hκ]; rfl
      have hu : dCo _ _ N k (restrictToSubfamily 𝒮 N k κ.1) = 0 := by
        rw [← restrictToSubfamily_d]; exact van _ _ z hκv
      have hp : pQ m N k (restrictToSubfamily 𝒮 N k κ.1) ∈ boundary₂ _ _ _ k := by
        rw [pQ_resQ_eq_pullB]; rw [show stratumRestriction m N k κ.1 = 0 from κ.2]; exact Submodule.zero_mem _
      have hb := hI' k _ hu hp
      cases k with
      | zero =>
        obtain ⟨c₀, hc₀⟩ := exists_of_restrictToSubfamily_eq_zero 𝒮 N 0 κ.1 (eq_zero_of_mem_bdy_zero N _ hb)
        refine LinearMap.mem_range.2 ⟨c₀, Subtype.ext ?_⟩
        rw [← hκv]; exact dCo_congr N c₀ κ.1 hc₀
      | succ l =>
        obtain ⟨w, hw⟩ := LinearMap.mem_range.1 hb
        have h0 : restrictToSubfamily 𝒮 N (l + 1) (κ.1 - dCo _ _ N l (extendFromSubfamily 𝒮 N l w)) = 0 := by
          rw [map_sub, restrictToSubfamily_d, restrictToSubfamily_extendFromSubfamily, hw, sub_self]
        obtain ⟨c₀, hc₀⟩ := exists_of_restrictToSubfamily_eq_zero 𝒮 N _ _ h0
        refine LinearMap.mem_range.2 ⟨c₀, Subtype.ext ((dCo_congr N c₀ _ hc₀).trans ?_)⟩
        rw [map_sub, dCo_dCo, sub_zero]; exact hκv
  · have hz1 : dCo _ _ N j z'.1 = 0 := congrArg Subtype.val hz'
    have hu : dCo _ _ N j (restrictToSubfamily 𝒮 N j z'.1) = 0 := by rw [← restrictToSubfamily_d, hz1, map_zero]
    have hp : pQ m N j (restrictToSubfamily 𝒮 N j z'.1) ∈ boundary₂ _ _ _ j := by
      rw [pQ_resQ_eq_pullB]; rw [show stratumRestriction m N j z'.1 = 0 from z'.2]; exact Submodule.zero_mem _
    have hb := hI' j _ hu hp
    cases j with
    | zero =>
      obtain ⟨c₀, hc₀⟩ := exists_of_restrictToSubfamily_eq_zero 𝒮 N 0 z'.1 (eq_zero_of_mem_bdy_zero N _ hb)
      refine ⟨c₀, Subtype.ext ((dCo_congr N c₀ z'.1 hc₀).trans ?_), ?_⟩
      · rw [hz1]; rfl
      · rw [show (toKernelComplex m N hle).f 0 c₀ - z' = 0 from kernelComplex_ext m N (by
          show ((toKernelComplex m N hle).f 0 c₀).1.1 - z'.1.1 = 0
          rw [show ((toKernelComplex m N hle).f 0 c₀).1.1 = c₀.1 from toKernelComplex_val m N hle 0 c₀, hc₀, sub_self])]
        exact Submodule.zero_mem _
    | succ k =>
      obtain ⟨w, hw⟩ := LinearMap.mem_range.1 hb
      have he : dCo _ _ _ k (pQ m N k w) = 0 := by rw [← pQ_dCo_comm, hw, pQ_resQ_eq_pullB]; exact z'.2
      obtain ⟨w', hw'p, hw'd⟩ : ∃ w' : coch 𝒮.fr ℬ.fr N k, pQ m N k w' = 0 ∧ dCo _ _ N k w' = dCo _ _ N k w := by
        obtain ⟨v, hv, hvb⟩ := hS' k _ he
        cases k with
        | zero =>
          refine ⟨w - v, ?_, by rw [map_sub, hv, sub_zero]⟩
          rw [map_sub, ← neg_sub, eq_zero_of_mem_bdy_zero _ _ hvb, neg_zero]
        | succ l =>
          obtain ⟨e', he'⟩ := LinearMap.mem_range.1 hvb
          obtain ⟨et, het⟩ := pQ_surjective m N hms l e'
          refine ⟨w - v + dCo _ _ N l et, ?_, by rw [map_add, map_sub, hv, dCo_dCo, sub_zero, add_zero]⟩
          rw [map_add, map_sub, pQ_dCo_comm, het, he']; abel
      have hκ : extendFromSubfamily 𝒮 N k w' ∈ kSub m N k := by
        show stratumRestriction m N k _ = 0
        rw [← pQ_resQ_eq_pullB, restrictToSubfamily_extendFromSubfamily, hw'p]
      have h0 : restrictToSubfamily 𝒮 N (k + 1) (z'.1 - dCo _ _ N k (extendFromSubfamily 𝒮 N k w')) = 0 := by
        rw [map_sub, restrictToSubfamily_d, restrictToSubfamily_extendFromSubfamily, hw'd, hw, sub_self]
      obtain ⟨c₀, hc₀⟩ := exists_of_restrictToSubfamily_eq_zero 𝒮 N _ _ h0
      refine ⟨c₀, Subtype.ext ((dCo_congr N c₀ _ hc₀).trans ?_), LinearMap.mem_range.2 ⟨-⟨_, hκ⟩, kernelComplex_ext m N ?_⟩⟩
      · rw [map_sub, dCo_dCo, sub_zero, hz1]; rfl
      · have e1 : ((kernelComplex m N).d k (-⟨_, hκ⟩)).1.1 = -(dCo _ _ N k (extendFromSubfamily 𝒮 N k w')).1 := by
          rw [show (kernelComplex m N).d k (-⟨_, hκ⟩) = -((kernelComplex m N).d k ⟨_, hκ⟩) from map_neg _ _]; rfl
        have e2 : ((toKernelComplex m N hle).f (k + 1) c₀ - z').1.1 = c₀.1 - z'.1.1 := by
          rw [show ((toKernelComplex m N hle).f (k + 1) c₀ - z').1.1 = ((toKernelComplex m N hle).f (k + 1) c₀).1.1 - z'.1.1 from rfl]
          rw [show ((toKernelComplex m N hle).f (k + 1) c₀).1.1 = c₀.1 from toKernelComplex_val m N hle (k + 1) c₀]
        rw [e1, e2, hc₀, Submodule.coe_sub]; abel
end

end RestrictionKernelQuasiIso
end IntegralDuality

end
end
section

open CategoryTheory ChangeOfWeight
open scoped Classical

noncomputable section
namespace IntegralDuality
namespace InducedRestrictionMaps
open Classicality

section
variable {A 𝒢 σ Γ₁ Γ₂ R R' : Type} [CommRing A] [Group 𝒢] [Group Γ₁] [Group Γ₂] [CommRing R] [CommRing R']

theorem indA_comm {P₁ : HeckeMonoidDatum Γ₁ 𝒢 σ} {P₂ : HeckeMonoidDatum Γ₂ 𝒢 σ} {F₁ : ModuleCat.{0} A ⥤ Rep.{0} R Γ₁}
    {F₂ : ModuleCat.{0} A ⥤ Rep.{0} R' Γ₂} {M₁ : FiniteCoefficientModule A P₁.Δ} {M₂ : FiniteCoefficientModule A P₂.Δ} (ρ : R →+* R')
    (φ : IndS P₁ F₁ M₁ →+ IndS P₂ F₂ M₂) (hr : ∀ (r : R) f, φ (r • f) = ρ r • φ f)
    (hu : ∀ a f, φ (indU P₁ F₁ M₁ a f) = indU P₂ F₂ M₂ a (φ f)) (c : MvPolynomial σ R) (f : IndS P₁ F₁ M₁) :
    φ (indA P₁ F₁ M₁ c f) = indA P₂ F₂ M₂ (MvPolynomial.map ρ c) (φ f) := by
  induction c using MvPolynomial.induction_on generalizing f with
  | C r =>
    rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      AlgHom.commutes]
    exact hr r f
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | mul_X p a hp => simp only [map_mul, MvPolynomial.map_X, indA_X, Module.End.mul_apply, hu, hp]

variable (P : HeckeMonoidDatum Γ₁ 𝒢 σ) (M : FiniteCoefficientModule A P.Δ)

section same
variable {F₁ : ModuleCat.{0} A ⥤ Rep.{0} R Γ₁} {F₂ : ModuleCat.{0} A ⥤ Rep.{0} R' Γ₁}
  (τ : ∀ X, (F₁.obj X).V →+ (F₂.obj X).V)
  (nat : ∀ {X Y : ModuleCat.{0} A} (f : X ⟶ Y) v, τ Y ((F₁.map f).hom v) = (F₂.map f).hom (τ X v))

def inducedCoeffMap : IndS P F₁ M →+ IndS P F₂ M where
  toFun f := ⟨fun g => τ _ (f.1 g), fun k hk g => by
    show (F₂.map (ModuleCat.ofHom (M.act ⟨k, P.le k hk⟩))).hom (τ _ (f.1 (g * k))) = τ _ (f.1 g)
    rw [← nat]; exact congrArg (τ _) (f.2 k hk g)⟩
  map_zero' := Subtype.ext (funext fun g => map_zero (τ _))
  map_add' f f' := Subtype.ext (funext fun g => map_add (τ _) _ _)

theorem inducedCoeffMap_val (f : IndS P F₁ M) (g : 𝒢) : (inducedCoeffMap P M τ nat f).1 g = τ _ (f.1 g) := rfl

theorem inducedCoeffMap_indU (a : σ) (f : IndS P F₁ M) : inducedCoeffMap P M τ nat (indU P F₁ M a f) = indU P F₂ M a (inducedCoeffMap P M τ nat f) :=
  Subtype.ext (funext fun g => by
    show τ _ (∑ x ∈ P.rep a, fm F₁ (M.act x) (f.1 (g * x))) = ∑ x ∈ P.rep a, fm F₂ (M.act x) (τ _ (f.1 (g * x)))
    rw [map_sum]; exact Finset.sum_congr rfl fun x _ => nat _ _)

theorem inducedCoeffMap_smul (ρ : R →+* R') (lin : ∀ X (r : R) v, τ X (r • v) = ρ r • τ X v) (r : R) (f : IndS P F₁ M) :
    inducedCoeffMap P M τ nat (r • f) = ρ r • inducedCoeffMap P M τ nat f := Subtype.ext (funext fun g => lin _ r (f.1 g))

theorem inducedCoeffMap_indG (rho : ∀ X γ v, τ X ((F₁.obj X).ρ γ v) = (F₂.obj X).ρ γ (τ X v)) (γ : Γ₁) (f : IndS P F₁ M) :
    inducedCoeffMap P M τ nat (inducedLeftTranslation P F₁ M γ f) = inducedLeftTranslation P F₂ M γ (inducedCoeffMap P M τ nat f) := Subtype.ext (funext fun g => rho _ γ _)

theorem inducedCoeffMap_indA (ρ : R →+* R') (lin : ∀ X (r : R) v, τ X (r • v) = ρ r • τ X v) (c : MvPolynomial σ R)
    (f : IndS P F₁ M) : inducedCoeffMap P M τ nat (indA P F₁ M c f) = indA P F₂ M (MvPolynomial.map ρ c) (inducedCoeffMap P M τ nat f) :=
  indA_comm ρ (inducedCoeffMap P M τ nat) (inducedCoeffMap_smul P M τ nat ρ lin) (inducedCoeffMap_indU P M τ nat) c f
end same

section lin
variable {F₁ F₂ : ModuleCat.{0} A ⥤ Rep.{0} R Γ₁} (τ : ∀ X, (F₁.obj X).V →+ (F₂.obj X).V)
  (nat : ∀ {X Y : ModuleCat.{0} A} (f : X ⟶ Y) v, τ Y ((F₁.map f).hom v) = (F₂.map f).hom (τ X v))
  (rho : ∀ X γ v, τ X ((F₁.obj X).ρ γ v) = (F₂.obj X).ρ γ (τ X v)) (lin : ∀ X (r : R) v, τ X (r • v) = r • τ X v)

def mapTR : indRep P F₁ M ⟶ indRep P F₂ M :=
  Rep.ofHom ⟨{ toFun := inducedCoeffMap P M τ nat, map_add' := map_add _
               map_smul' := fun c f => by
                 have := inducedCoeffMap_indA P M τ nat (RingHom.id R) lin c f
                 rw [MvPolynomial.map_id] at this
                 exact this }, fun γ => LinearMap.ext fun f => inducedCoeffMap_indG P M τ nat rho γ f⟩

theorem mapTR_val (f : Ind P F₁ M) (g : 𝒢) : ((mapTR P M τ nat rho lin).hom f).1 g = τ _ (f.1 g) := rfl
end lin

section down
variable (ζ : Γ₂ →* Γ₁) {F₁ : ModuleCat.{0} A ⥤ Rep.{0} R Γ₁} {F₂ : ModuleCat.{0} A ⥤ Rep.{0} R Γ₂}
  (τ : ∀ X, (F₁.obj X).V →+ (F₂.obj X).V)
  (nat : ∀ {X Y : ModuleCat.{0} A} (f : X ⟶ Y) v, τ Y ((F₁.map f).hom v) = (F₂.map f).hom (τ X v))
  (rho : ∀ X γ v, τ X ((F₁.obj X).ρ (ζ γ) v) = (F₂.obj X).ρ γ (τ X v)) (lin : ∀ X (r : R) v, τ X (r • v) = r • τ X v)

def inducedMapToRes : IndS P F₁ M →ₗ[R] IndS (P.comapGlobalGroup ζ) F₂ M where
  toFun f := ⟨fun g => τ _ (f.1 g), fun k hk g => by
    show (F₂.map (ModuleCat.ofHom (M.act ⟨k, P.le k hk⟩))).hom (τ _ (f.1 (g * k))) = τ _ (f.1 g)
    rw [← nat]; exact congrArg (τ _) (f.2 k hk g)⟩
  map_add' f f' := Subtype.ext (funext fun g => map_add (τ _) _ _)
  map_smul' r f := Subtype.ext (funext fun g => lin _ r (f.1 g))

theorem inducedMapToRes_val (f : IndS P F₁ M) (g : 𝒢) : (inducedMapToRes P M ζ τ nat lin f).1 g = τ _ (f.1 g) := rfl

def resToInducedLinear : (Rep.res ζ (indRep P F₁ M)).V →ₗ[MvPolynomial σ R] (indRep (P.comapGlobalGroup ζ) F₂ M).V where
  toFun := inducedMapToRes P M ζ τ nat lin
  map_add' := map_add _
  map_smul' := fun c f => by
                 have := indA_comm (P₂ := P.comapGlobalGroup ζ) (M₂ := M) (RingHom.id R) (inducedMapToRes P M ζ τ nat lin).toAddMonoidHom
                   (fun r f => (inducedMapToRes P M ζ τ nat lin).map_smul r f)
                   (fun a f => Subtype.ext (funext fun g => by
                     show τ _ (∑ x ∈ P.rep a, fm F₁ (M.act x) (f.1 (g * x))) =
                       ∑ x ∈ P.rep a, fm F₂ (M.act x) (τ _ (f.1 (g * x)))
                     rw [map_sum]; exact Finset.sum_congr rfl fun x _ => nat _ _)) c f
                 rw [MvPolynomial.map_id] at this
                 exact this

def resToInducedRepHom : Rep.res ζ (indRep P F₁ M) ⟶ indRep (P.comapGlobalGroup ζ) F₂ M :=
  ConcreteCategory.ofHom (C := Rep (MvPolynomial σ R) Γ₂) ⟨resToInducedLinear P M ζ τ nat lin,
    fun γ => LinearMap.ext fun f => Subtype.ext (funext fun g => by
      show τ _ ((F₁.obj _).ρ (ζ γ) (f.1 (P.ι (ζ γ)⁻¹ * g))) = (F₂.obj _).ρ γ (τ _ (f.1 (P.ι (ζ γ⁻¹) * g)))
      rw [rho, map_inv ζ])⟩

theorem resToInducedRepHom_val (f : (Rep.res ζ (indRep P F₁ M)).V) (g : 𝒢) : ((resToInducedRepHom P M ζ τ nat rho lin).hom f).1 g = τ _ (f.1 g) := rfl

def inducedMapOfRes (τ' : ∀ X, (F₂.obj X).V →+ (F₁.obj X).V)
    (nat' : ∀ {X Y : ModuleCat.{0} A} (f : X ⟶ Y) v, τ' Y ((F₂.map f).hom v) = (F₁.map f).hom (τ' X v))
    (lin' : ∀ X (r : R) v, τ' X (r • v) = r • τ' X v) : IndS (P.comapGlobalGroup ζ) F₂ M →ₗ[R] IndS P F₁ M where
  toFun f := ⟨fun g => τ' _ (f.1 g), fun k hk g => by
    show (F₁.map (ModuleCat.ofHom (M.act ⟨k, P.le k hk⟩))).hom (τ' _ (f.1 (g * k))) = τ' _ (f.1 g)
    rw [← nat']; exact congrArg (τ' _) (f.2 k hk g)⟩
  map_add' f f' := Subtype.ext (funext fun g => map_add (τ' _) _ _)
  map_smul' r f := Subtype.ext (funext fun g => lin' _ r (f.1 g))

def inducedToResLinear (τ' : ∀ X, (F₂.obj X).V →+ (F₁.obj X).V)
    (nat' : ∀ {X Y : ModuleCat.{0} A} (f : X ⟶ Y) v, τ' Y ((F₂.map f).hom v) = (F₁.map f).hom (τ' X v))
    (lin' : ∀ X (r : R) v, τ' X (r • v) = r • τ' X v) :
    (indRep (P.comapGlobalGroup ζ) F₂ M).V →ₗ[MvPolynomial σ R] (Rep.res ζ (indRep P F₁ M)).V where
  toFun := inducedMapOfRes P M ζ τ' nat' lin'
  map_add' := map_add _
  map_smul' := fun c f => by
                 have := indA_comm (P₁ := P.comapGlobalGroup ζ) (M₁ := M) (RingHom.id R) (inducedMapOfRes P M ζ τ' nat' lin').toAddMonoidHom
                   (fun r f => (inducedMapOfRes P M ζ τ' nat' lin').map_smul r f)
                   (fun a f => Subtype.ext (funext fun g => by
                     show τ' _ (∑ x ∈ P.rep a, fm F₂ (M.act x) (f.1 (g * x))) =
                       ∑ x ∈ P.rep a, fm F₁ (M.act x) (τ' _ (f.1 (g * x)))
                     rw [map_sum]; exact Finset.sum_congr rfl fun x _ => nat' _ _)) c f
                 rw [MvPolynomial.map_id] at this
                 exact this

def inducedToResRepHom (τ' : ∀ X, (F₂.obj X).V →+ (F₁.obj X).V)
    (nat' : ∀ {X Y : ModuleCat.{0} A} (f : X ⟶ Y) v, τ' Y ((F₂.map f).hom v) = (F₁.map f).hom (τ' X v))
    (rho' : ∀ X γ v, τ' X ((F₂.obj X).ρ γ v) = (F₁.obj X).ρ (ζ γ) (τ' X v))
    (lin' : ∀ X (r : R) v, τ' X (r • v) = r • τ' X v) : indRep (P.comapGlobalGroup ζ) F₂ M ⟶ Rep.res ζ (indRep P F₁ M) :=
  ConcreteCategory.ofHom (C := Rep (MvPolynomial σ R) Γ₂) ⟨inducedToResLinear P M ζ τ' nat' lin',
    fun γ => LinearMap.ext fun f => Subtype.ext (funext fun g => by
      show τ' _ ((F₂.obj _).ρ γ (f.1 (P.ι (ζ γ⁻¹) * g))) = (F₁.obj _).ρ (ζ γ) (τ' _ (f.1 (P.ι (ζ γ)⁻¹ * g)))
      rw [rho', map_inv ζ])⟩

theorem inducedToResRepHom_val (τ' : ∀ X, (F₂.obj X).V →+ (F₁.obj X).V)
    (nat' : ∀ {X Y : ModuleCat.{0} A} (f : X ⟶ Y) v, τ' Y ((F₂.map f).hom v) = (F₁.map f).hom (τ' X v))
    (rho' : ∀ X γ v, τ' X ((F₂.obj X).ρ γ v) = (F₁.obj X).ρ (ζ γ) (τ' X v))
    (lin' : ∀ X (r : R) v, τ' X (r • v) = r • τ' X v) (f : (indRep (P.comapGlobalGroup ζ) F₂ M).V) (g : 𝒢) :
    ((inducedToResRepHom P M ζ τ' nat' rho' lin').hom f).1 g = τ' _ (f.1 g) := rfl
end down
end

end InducedRestrictionMaps
end IntegralDuality

end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace IntegralDuality
namespace SubTowerExactness
open Classicality

section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] (U : Ultrafilter ℕ)

def subTw (T : ComplexTower₂ R) (S : ∀ n i j, Submodule (R n) ((T.X n i).X j))
    (hd : ∀ n i j v, v ∈ S n i j → (T.X n i).d j v ∈ S n i (j + 1))
    (ht : ∀ n {i i' : ℕ} (h : i ≤ i') j v, v ∈ S n i' j → (T.tr n h).f j v ∈ S n i j) : ComplexTower₂ R where
  X n i := { X := fun j => S n i j
             d := fun j => ((T.X n i).d j).restrict (hd n i j)
             dd := fun j v => Subtype.ext ((T.X n i).dd j v.1) }
  tr n _ _ h := { f := fun j => ((T.tr n h).f j).restrict (ht n h j)
                  comm := fun j v => Subtype.ext ((T.tr n h).comm j v.1) }
  tr_id n i j v := Subtype.ext (T.tr_id n i j v.1)
  tr_tr n _ _ _ h h' j v := Subtype.ext (T.tr_tr n h h' j v.1)

variable {T : ComplexTower₂ R} {S : ∀ n i j, Submodule (R n) ((T.X n i).X j)} {hd : ∀ n i j v, v ∈ S n i j → (T.X n i).d j v ∈ S n i (j + 1)}
  {ht : ∀ n {i i' : ℕ} (h : i ≤ i') j v, v ∈ S n i' j → (T.tr n h).f j v ∈ S n i j}

def subTowerIncl : (subTw T S hd ht).Hom T where
  σ := id
  mono := monotone_id
  f n i := { f := fun j => (S n i j).subtype, comm := fun j v => rfl }
  comm n _ _ h j v := rfl

def subTowerCodRestrict {T' : ComplexTower₂ R} (φ : T'.Hom T) (hφ : ∀ n i j v, (φ.f n i).f j v ∈ S n i j) : T'.Hom (subTw T S hd ht) where
  σ := φ.σ
  mono := φ.mono
  f n i := { f := fun j => ((φ.f n i).f j).codRestrict _ (hφ n i j)
             comm := fun j v => Subtype.ext ((φ.f n i).comm j v) }
  comm n _ _ h j v := Subtype.ext (φ.comm n h j v)

def subTowerRestrict {T' : ComplexTower₂ R} (φ : T.Hom T') : (subTw T S hd ht).Hom T' where
  σ := φ.σ
  mono := φ.mono
  f n i := { f := fun j => ((φ.f n i).f j).comp (S n (φ.σ i) j).subtype
             comm := fun j v => (φ.f n i).comm j v.1 }
  comm n _ _ h j v := φ.comm n h j v.1
end

section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] (U : Ultrafilter ℕ) {T₁ T₂ T₃ : ComplexTower₂ R}

theorem shortExact_of_termwise_exact (f : ∀ n i, NonnegCochainMap (T₁.X n i) (T₂.X n i))
    (hf : ∀ n {i i' : ℕ} (h : i ≤ i') j v, (f n i).f j ((T₁.tr n (monotone_id h)).f j v) = (T₂.tr n h).f j ((f n i').f j v))
    (g : ∀ n i, NonnegCochainMap (T₂.X n i) (T₃.X n i))
    (hg : ∀ n {i i' : ℕ} (h : i ≤ i') j v, (g n i).f j ((T₂.tr n (monotone_id h)).f j v) = (T₃.tr n h).f j ((g n i').f j v))
    (hz : ∀ n i j v, (g n i).f j ((f n i).f j v) = 0) (hs : ∀ n i j, Function.Surjective ((g n i).f j))
    (hm : ∀ n i j v, (g n i).f j v = 0 → ∃ w, (f n i).f j w = v) (hi : ∀ n i j, Function.Injective ((f n i).f j)) :
    ComplexTower₂.Ses U (⟨id, monotone_id, f, hf⟩ : T₁.Hom T₂) (⟨id, monotone_id, g, hg⟩ : T₂.Hom T₃) where
  cf := tendsto_id
  cg := tendsto_id
  zero i := Eventually.of_forall fun n j v => hz n i j v
  surj i := Eventually.of_forall fun n j => hs n i j
  mid i := ⟨i, le_refl i, Eventually.of_forall fun n j v hv => by
    obtain ⟨w, hw⟩ := hm n i j v hv
    exact ⟨w, by rw [hw, T₂.tr_id]⟩⟩
  inj i := ⟨i, le_refl i, Eventually.of_forall fun n j v hv => by
    rw [T₁.tr_id]; exact hi n i j (hv.trans (map_zero _).symm)⟩

theorem onto_mid (f : ∀ n i, NonnegCochainMap (T₁.X n i) (T₂.X n i))
    (hf : ∀ n {i i' : ℕ} (h : i ≤ i') j v, (f n i).f j ((T₁.tr n h).f j v) = (T₂.tr n h).f j ((f n i').f j v))
    (g : ∀ n i, NonnegCochainMap (T₂.X n i) (T₃.X n i))
    (hg : ∀ n {i i' : ℕ} (h : i ≤ i') j v, (g n i).f j ((T₂.tr n h).f j v) = (T₃.tr n h).f j ((g n i').f j v))
    (hs : ∀ n i j, Function.Surjective ((g n i).f j)) (hm : ∀ n i j v, (g n i).f j v = 0 → ∃ w, (f n i).f j w = v)
    (h₁ : T₁.Onto U) (h₃ : T₃.Onto U) : T₂.Onto U := by
  intro i i' h
  filter_upwards [h₁ i i' h, h₃ i i' h] with n hn₁ hn₃
  intro j c
  obtain ⟨e', he'⟩ := hn₃ j ((g n i).f j c)
  obtain ⟨c₁, rfl⟩ := hs n i' j e'
  have h0 : (g n i).f j (c - (T₂.tr n h).f j c₁) = 0 := by rw [map_sub, hg, he', sub_self]
  obtain ⟨k, hk⟩ := hm n i j _ h0
  obtain ⟨k', rfl⟩ := hn₁ j k
  refine ⟨c₁ + (f n i').f j k', ?_⟩
  rw [map_add, ← hf, hk, add_sub_cancel]
end

end SubTowerExactness
end IntegralDuality

end

open CategoryTheory ChangeOfWeight Filter
open scoped Classical
set_option linter.unusedSectionVars false

noncomputable section
namespace IntegralDuality
namespace TowerPullback
open Classicality CocyclePullbackComparison RestrictionKernelQuasiIso InducedRestrictionMaps SubTowerExactness

section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {Γ Γ' Y Y' : Type} [Group Γ] [Group Γ'] [MulAction Γ Y] [MulAction Γ' Y']
  {𝒜 ℬ : InvariantDownwardFamily Γ Y} {𝒜' ℬ' : InvariantDownwardFamily Γ' Y'}

theorem cyM_val {T : Type} [CommRing T] (m : Mor 𝒜' ℬ' 𝒜 ℬ) {N : Rep.{0} T Γ} {N' : Rep.{0} T Γ'} (u : Rep.res m.φ N ⟶ N') (j : ℕ)
    (c : (cyC 𝒜 ℬ N).X j) (y) :
    ((cyM m u).f j c).1 y = if 𝒜'.fr.mem (Set.range y) then u.hom (c.1 (tupleMap m.φ m.ψ y)) else 0 := rfl

def towerPullback₂ (m : Mor 𝒜' ℬ' 𝒜 ℬ) (𝒩 : RepTower R Γ) (𝒩' : RepTower R Γ') (u : ∀ n i, Rep.res m.φ (𝒩.N n i) ⟶ 𝒩'.N n i)
    (hu : ∀ n {i i' : ℕ} (h : i ≤ i') v, (u n i).hom ((𝒩.tr n h).hom v) = (𝒩'.tr n h).hom ((u n i').hom v)) :
    (𝒩.cy 𝒜 ℬ).Hom (𝒩'.cy 𝒜' ℬ') where
  σ := id
  mono := monotone_id
  f n i := cyM m (u n i)
  comm n _ _ h j v := Subtype.ext (funext fun y => by
    show (if 𝒜'.fr.mem (Set.range y) then (u n _).hom (if 𝒜.fr.mem (Set.range (tupleMap m.φ m.ψ y)) then
        (𝒩.tr n h).hom (v.1 (tupleMap m.φ m.ψ y)) else 0) else 0) =
      if 𝒜'.fr.mem (Set.range y) then (𝒩'.tr n h).hom (if 𝒜'.fr.mem (Set.range y) then
        (u n _).hom (v.1 (tupleMap m.φ m.ψ y)) else 0) else 0
    by_cases h' : 𝒜'.fr.mem (Set.range y)
    · have := m.fr.hA _ h'
      rw [← Set.range_comp] at this
      rw [if_pos h', if_pos h', if_pos h', if_pos (show 𝒜.fr.mem (Set.range (tupleMap m.φ m.ψ y)) from this)]
      exact hu n h _
    · rw [if_neg h', if_neg h'])

theorem coefficientChangeMap_val₂ {T : Type} [CommRing T] {N N' : Rep.{0} T Γ} (u : N ⟶ N') (j : ℕ) (c : (cyC InvariantDownwardFamily.all ℬ N).X j) (y) :
    ((coefficientChangeMap InvariantDownwardFamily.all ℬ u).f j c).1 y = u.hom (c.1 y) := by
  show (if (allFreeFamily Γ Y).mem (Set.range y) then u.hom (c.1 (fun i => Prod.map (MonoidHom.id Γ) id (y i))) else 0) = _
  exact if_pos (show (allFreeFamily Γ Y).mem (Set.range y) from trivial)
end

section
variable {A Γ Γ' 𝒢 σ Y Y' : Type} [CommRing A] [Group Γ] [Group Γ'] [Group 𝒢] [MulAction Γ Y] [MulAction Γ' Y']
  {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (𝒳₀ : PrimeToPFunctor A Γ' U R) (P : HeckeMonoidDatum Γ 𝒢 σ)
  (M : ProfiniteCoefficientModule A P.Δ) {𝒮 ℬ : InvariantDownwardFamily Γ Y} {ℬ' : InvariantDownwardFamily Γ' Y'} (m : Mor InvariantDownwardFamily.all ℬ' 𝒮 ℬ)
  {τ : ∀ n X, (((𝒳.inf m.φ).F n).obj X).V →+ ((𝒳₀.F n).obj X).V} (hτ : SemilinearNatMap (𝒳.inf m.φ) 𝒳₀ (fun _ => Eq) τ)
  {τ' : ∀ n X, ((𝒳₀.F n).obj X).V →+ (((𝒳.inf m.φ).F n).obj X).V} (hτ' : SemilinearNatMap 𝒳₀ (𝒳.inf m.φ) (fun _ => Eq) τ')

def towerResToInduced (n i : ℕ) : Rep.res m.φ ((𝒳.tw P M).N n i) ⟶ (𝒳₀.tw (P.comapGlobalGroup m.φ) M).N n i :=
  resToInducedRepHom P (M.q i) m.φ (F₁ := 𝒳.F n) (F₂ := 𝒳₀.F n) (τ n) (fun f v => hτ.nat n f v) (fun X γ v => hτ.rho n X γ v)
    (fun X r v => hτ.lin n X r r v rfl)

theorem towerResToInduced_val (n i : ℕ) (f : (Rep.res m.φ ((𝒳.tw P M).N n i)).V) (g : 𝒢) :
    ((towerResToInduced 𝒳 𝒳₀ P M m hτ n i).hom f).1 g = τ n _ (f.1 g) := rfl

theorem towerResToInduced_tr (n : ℕ) {i i' : ℕ} (h : i ≤ i') (v) : (towerResToInduced 𝒳 𝒳₀ P M m hτ n i).hom (((𝒳.tw P M).tr n h).hom v) =
    ((𝒳₀.tw (P.comapGlobalGroup m.φ) M).tr n h).hom ((towerResToInduced 𝒳 𝒳₀ P M m hτ n i').hom v) :=
  Subtype.ext (funext fun g => hτ.nat n _ _)

def towerInducedToRes (n i : ℕ) : (𝒳₀.tw (P.comapGlobalGroup m.φ) M).N n i ⟶ Rep.res m.φ ((𝒳.tw P M).N n i) :=
  inducedToResRepHom P (M.q i) m.φ (F₁ := 𝒳.F n) (F₂ := 𝒳₀.F n) (τ' n) (fun f v => hτ'.nat n f v) (fun X γ v => hτ'.rho n X γ v)
    (fun X r v => hτ'.lin n X r r v rfl)

theorem tauR'_val (n i : ℕ) (f : ((𝒳₀.tw (P.comapGlobalGroup m.φ) M).N n i).V) (g : 𝒢) :
    ((towerInducedToRes 𝒳 𝒳₀ P M m hτ' n i).hom f).1 g = τ' n _ (f.1 g) := rfl

theorem tauR'_tr (n : ℕ) {i i' : ℕ} (h : i ≤ i') (v) :
    (towerInducedToRes 𝒳 𝒳₀ P M m hτ' n i).hom (((𝒳₀.tw (P.comapGlobalGroup m.φ) M).tr n h).hom v) =
    ((Rep.resFunctor m.φ).map ((𝒳.tw P M).tr n h)).hom ((towerInducedToRes 𝒳 𝒳₀ P M m hτ' n i').hom v) :=
  Subtype.ext (funext fun g => hτ'.nat n _ _)
end

end TowerPullback
end IntegralDuality

end
end
section

open CategoryTheory ChangeOfWeight Filter
open scoped Classical
set_option linter.unusedSectionVars false

noncomputable section
namespace IntegralDuality
namespace TowerInclusionQuasiIso
open Classicality CocycleCohomologyTransfer CocyclePullbackComparison RestrictionKernelQuasiIso InducedRestrictionMaps TowerPullback

section
variable {Γ Y T T' : Type} [Group Γ] [MulAction Γ Y] [CommRing T] [CommRing T'] {𝒜 ℬ : InvariantDownwardFamily Γ Y}

def cochainCoeffEquiv {N₁ : Rep.{0} T Γ} {N₂ : Rep.{0} T' Γ} (u : N₁.V ≃+ N₂.V) (hu : ∀ γ v, u (N₁.ρ γ v) = N₂.ρ γ (u v)) (j : ℕ) :
    coch 𝒜 ℬ N₁ j ≃+ coch 𝒜 ℬ N₂ j where
  toFun c := ⟨fun y => u (c.1 y), fun γ y => by show u (c.1 (γ • y)) = _; rw [c.2.1, hu],
    fun y h => by show u (c.1 y) = 0; rw [c.2.2 y h, map_zero]⟩
  invFun c := ⟨fun y => u.symm (c.1 y), fun γ y => by
      show u.symm (c.1 (γ • y)) = N₁.ρ γ (u.symm (c.1 y))
      rw [c.2.1]; apply u.injective; rw [hu, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply],
    fun y h => by show u.symm (c.1 y) = 0; rw [c.2.2 y h, map_zero]⟩
  left_inv c := Subtype.ext (funext fun y => u.symm_apply_apply _)
  right_inv c := Subtype.ext (funext fun y => u.apply_symm_apply _)
  map_add' c c' := Subtype.ext (funext fun y => map_add u _ _)

theorem cochainCoeffEquiv_d {N₁ : Rep.{0} T Γ} {N₂ : Rep.{0} T' Γ} (u : N₁.V ≃+ N₂.V) (hu : ∀ γ v, u (N₁.ρ γ v) = N₂.ρ γ (u v))
    (j : ℕ) (c : coch 𝒜 ℬ N₁ j) : cochainCoeffEquiv u hu (j + 1) (dCo 𝒜 ℬ N₁ j c) = dCo 𝒜 ℬ N₂ j (cochainCoeffEquiv u hu j c) :=
  Subtype.ext (funext fun y => by
    show u ((dCo 𝒜 ℬ N₁ j c).1 y) = (dCo 𝒜 ℬ N₂ j (cochainCoeffEquiv u hu j c)).1 y
    rw [dCo_val, dCo_val]
    split_ifs
    · simp only [alternatingFaceSum, map_sum, map_zsmul]; rfl
    · exact map_zero u)
end

section
variable {A 𝒢 σ Γ R : Type} [CommRing A] [Group 𝒢] [Group Γ] [CommRing R] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (M : FiniteCoefficientModule A P.Δ)

def bareModule : FiniteCoefficientModule A P.bare.Δ where
  X := M.X
  fin := M.fin
  act := M.act.comp (Submonoid.inclusion fun k hk => P.le k hk)

def bareInducedEquiv : (indRep P.bare F (bareModule P M)).V ≃+ (indRep P F M).V where
  toFun f := ⟨f.1, f.2⟩
  invFun f := ⟨f.1, f.2⟩
  left_inv f := rfl
  right_inv f := rfl
  map_add' f f' := rfl

theorem bareInducedEquiv_rho (γ : Γ) (f) : bareInducedEquiv P F M ((indRep P.bare F (bareModule P M)).ρ γ f) = (indRep P F M).ρ γ (bareInducedEquiv P F M f) := rfl
end

theorem kill_q {A Δ : Type} [CommRing A] [Monoid Δ] (I : Ideal A) (M : ProfiniteCoefficientModule A Δ) (hM : IsTopologicallyNilpotentOn I M) (i : ℕ) :
    ∃ k, ∀ e, k ≤ e → (I ^ e • ⊤ : Submodule A (M.q i).X) = ⊥ := by
  obtain ⟨k, hk⟩ := hM i
  refine ⟨k, fun e he => eq_bot_iff.mpr (Submodule.smul_le.mpr fun r hr v _ => ?_)⟩
  induction v using Submodule.Quotient.induction_on with
  | H w =>
    show r • (Submodule.Quotient.mk w : M.X ⧸ M.F i) ∈ (⊥ : Submodule A (M.X ⧸ M.F i))
    rw [← Submodule.Quotient.mk_smul, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    exact hk (Submodule.smul_mem_smul (Ideal.pow_le_pow_right he hr) trivial)

section
variable {A Γ' 𝒢 σ Y' : Type} [CommRing A] [Group Γ'] [Group 𝒢] [MulAction Γ' Y'] {U : Ultrafilter ℕ}
  {R : ℕ → Type} [∀ n, CommRing (R n)] (𝒳₁ 𝒳₀ : PrimeToPFunctor A Γ' U R) (P' : HeckeMonoidDatum Γ' 𝒢 σ) (M : ProfiniteCoefficientModule A P'.Δ)
  {ι : ∀ n X, ((𝒳₁.F n).obj X).V →+ ((𝒳₀.F n).obj X).V} (hι : SemilinearNatMap 𝒳₁ 𝒳₀ (fun _ => Eq) ι)

def iotaInduced (P₀ : HeckeMonoidDatum Γ' 𝒢 σ) (n : ℕ) (a : FiniteCoefficientModule A P₀.Δ) : indRep P₀ (𝒳₁.F n) a ⟶ indRep P₀ (𝒳₀.F n) a :=
  mapTR P₀ a (ι n) (fun f v => hι.nat n f v) (fun X γ v => hι.rho n X γ v) (fun X r v => hι.lin n X r r v rfl)

def iotaTower (𝒜 ℬ : InvariantDownwardFamily Γ' Y') : ((𝒳₁.tw P' M).cy 𝒜 ℬ).Hom ((𝒳₀.tw P' M).cy 𝒜 ℬ) :=
  towerPullback₂ (Mor.ofLe (fun _ h => h) fun _ _ h => h) (𝒳₁.tw P' M) (𝒳₀.tw P' M) (fun n i => iotaInduced 𝒳₁ 𝒳₀ hι P' n (M.q i))
    fun n _ _ h v => Subtype.ext (funext fun g => hι.nat n _ _)

theorem iotaTower_comm (𝒜 ℬ : InvariantDownwardFamily Γ' Y') (n i j : ℕ) (v) :
    cochainCoeffEquiv (bareInducedEquiv P' (𝒳₀.F n) (M.q i)) (bareInducedEquiv_rho P' (𝒳₀.F n) (M.q i)) j
      ((coefficientChangeMap 𝒜 ℬ (iotaInduced 𝒳₁ 𝒳₀ hι P'.bare n (bareModule P' (M.q i)))).f j v) =
    ((iotaTower 𝒳₁ 𝒳₀ P' M hι 𝒜 ℬ).f n i).f j (cochainCoeffEquiv (bareInducedEquiv P' (𝒳₁.F n) (M.q i)) (bareInducedEquiv_rho P' (𝒳₁.F n) (M.q i)) j v) := by
  refine Subtype.ext (funext fun y => ?_)
  show bareInducedEquiv P' (𝒳₀.F n) (M.q i) (if 𝒜.fr.mem (Set.range y) then _ else 0) = if 𝒜.fr.mem (Set.range y) then _ else 0
  by_cases h : 𝒜.fr.mem (Set.range y)
  · rw [if_pos h]; refine Eq.trans ?_ (if_pos h).symm; rfl
  · rw [if_neg h]; exact (map_zero _).trans (if_neg h).symm

theorem iotaTower_quasiIso (𝒜 ℬ : InvariantDownwardFamily Γ' Y') (hq : IsQuasiIsoOnFiniteModules ι P' 𝒜 ℬ) (hM : IsTopologicallyNilpotentOn 𝒳₁.I M) : (iotaTower 𝒳₁ 𝒳₀ P' M hι 𝒜 ℬ).IsEventualQuasiIso U := by
  refine ⟨rfl, fun i => ?_⟩
  obtain ⟨k, hk⟩ := kill_q 𝒳₁.I M hM i
  filter_upwards [𝒳₁.lim.eventually (eventually_ge_atTop k)] with n hn j
  have hb := hq n (bareModule P' (M.q i)) (iotaInduced 𝒳₁ 𝒳₀ hι P'.bare n (bareModule P' (M.q i))) (hk _ hn) (fun v g => rfl) j
  exact bij_transfer (fun j => cochainCoeffEquiv (bareInducedEquiv P' (𝒳₁.F n) (M.q i)) (bareInducedEquiv_rho P' (𝒳₁.F n) (M.q i)) j)
    (fun j v => cochainCoeffEquiv_d _ _ j v) (fun j => cochainCoeffEquiv (bareInducedEquiv P' (𝒳₀.F n) (M.q i)) (bareInducedEquiv_rho P' (𝒳₀.F n) (M.q i)) j)
    (fun j v => cochainCoeffEquiv_d _ _ j v) (coefficientChangeMap 𝒜 ℬ (iotaInduced 𝒳₁ 𝒳₀ hι P'.bare n (bareModule P' (M.q i))))
    ((iotaTower 𝒳₁ 𝒳₀ P' M hι 𝒜 ℬ).f n i) (iotaTower_comm 𝒳₁ 𝒳₀ P' M hι 𝒜 ℬ n i) j hb
end

end TowerInclusionQuasiIso
end IntegralDuality

end
end
section

open CategoryTheory ChangeOfWeight Filter
open scoped Classical
set_option linter.unusedSectionVars false

noncomputable section
namespace IntegralDuality
namespace TowerRestrictionQuasiIso
open Classicality CocycleCohomologyTransfer CocyclePullbackComparison RestrictionKernelQuasiIso InducedRestrictionMaps TowerPullback TowerInclusionQuasiIso

section
variable {A Γ' 𝒢 σ Y' : Type} [CommRing A] [Group Γ'] [Group 𝒢] [MulAction Γ' Y'] {U : Ultrafilter ℕ}
  {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)] (𝒳₁ : PrimeToPFunctor A Γ' U R) (𝒴 : PrimeToPFunctor A Γ' U R')
  (P' : HeckeMonoidDatum Γ' 𝒢 σ) (M : ProfiniteCoefficientModule A P'.Δ) (ρ : ∀ n, R n →+* R' n)
  {r : ∀ n X, ((𝒳₁.F n).obj X).V →+ ((𝒴.F n).obj X).V} (hr : SemilinearNatMap 𝒳₁ 𝒴 (fun n x y => y = ρ n x) r)
  (𝒜 ℬ : InvariantDownwardFamily Γ' Y')

abbrev mvPolynomialRingChange (n : ℕ) : MvPolynomial σ (R n) →+* MvPolynomial σ (R' n) := MvPolynomial.map (ρ n)

abbrev rInd (n : ℕ) (a : FiniteCoefficientModule A P'.Δ) : (indRep P' (𝒳₁.F n) a).V →+ (indRep P' (𝒴.F n) a).V :=
  inducedCoeffMap P' a (r n) (fun f v => hr.nat n f v)

theorem rInd_rho (n : ℕ) (a : FiniteCoefficientModule A P'.Δ) (γ : Γ') (f : (indRep P' (𝒳₁.F n) a).V) :
    rInd 𝒳₁ 𝒴 P' ρ hr n a ((indRep P' (𝒳₁.F n) a).ρ γ f) = (indRep P' (𝒴.F n) a).ρ γ (rInd 𝒳₁ 𝒴 P' ρ hr n a f) :=
  inducedCoeffMap_indG P' a (r n) (fun f v => hr.nat n f v) (fun X γ v => hr.rho n X γ v) γ f

def rCf (n : ℕ) (a : FiniteCoefficientModule A P'.Δ) (j : ℕ) :
    (cyC 𝒜 ℬ (indRep P' (𝒳₁.F n) a)).X j →ₗ[MvPolynomial σ (R n)] (complexRestrictScalars (mvPolynomialRingChange ρ n) (cyC 𝒜 ℬ (indRep P' (𝒴.F n) a))).X j where
  toFun c := ⟨fun y => rInd 𝒳₁ 𝒴 P' ρ hr n a (c.1 y), fun γ y => by
      show rInd 𝒳₁ 𝒴 P' ρ hr n a (c.1 (γ • y)) = _
      rw [c.2.1]; exact rInd_rho 𝒳₁ 𝒴 P' ρ hr n a γ _,
    fun y h => by
      show rInd 𝒳₁ 𝒴 P' ρ hr n a (c.1 y) = 0
      exact (congrArg _ (c.2.2 y h)).trans (map_zero _)⟩
  map_add' c c' := Subtype.ext (funext fun y => map_add (rInd 𝒳₁ 𝒴 P' ρ hr n a) _ _)
  map_smul' b c := Subtype.ext (funext fun y =>
    inducedCoeffMap_indA P' a (r n) (fun f v => hr.nat n f v) (ρ n) (fun X x v => hr.lin n X x (ρ n x) v rfl) b (c.1 y))

theorem rCf_val (n : ℕ) (a : FiniteCoefficientModule A P'.Δ) (j : ℕ) (c : (cyC 𝒜 ℬ (indRep P' (𝒳₁.F n) a)).X j) (y) :
    (rCf 𝒳₁ 𝒴 P' ρ hr 𝒜 ℬ n a j c).1 y = rInd 𝒳₁ 𝒴 P' ρ hr n a (c.1 y) := rfl

def restrictScalarsCochainHom (n : ℕ) (a : FiniteCoefficientModule A P'.Δ) :
    NonnegCochainMap (cyC 𝒜 ℬ (indRep P' (𝒳₁.F n) a)) (complexRestrictScalars (mvPolynomialRingChange ρ n) (cyC 𝒜 ℬ (indRep P' (𝒴.F n) a))) where
  f j := rCf 𝒳₁ 𝒴 P' ρ hr 𝒜 ℬ n a j
  comm j c := Subtype.ext (funext fun y => by
    change rInd 𝒳₁ 𝒴 P' ρ hr n a ((dCo 𝒜.fr ℬ.fr (indRep P' (𝒳₁.F n) a) j c).1 y) =
      (dCo 𝒜.fr ℬ.fr (indRep P' (𝒴.F n) a) j (rCf 𝒳₁ 𝒴 P' ρ hr 𝒜 ℬ n a j c)).1 y
    refine (congrArg (rInd 𝒳₁ 𝒴 P' ρ hr n a) (dCo_val 𝒜.fr ℬ.fr (indRep P' (𝒳₁.F n) a) j c y)).trans
      (Eq.trans ?_ (dCo_val 𝒜.fr ℬ.fr (indRep P' (𝒴.F n) a) j (rCf 𝒳₁ 𝒴 P' ρ hr 𝒜 ℬ n a j c) y).symm)
    by_cases h : 𝒜.fr.mem (Set.range y)
    · simp only [if_pos h, alternatingFaceSum, map_sum, map_zsmul]; rfl
    · simp only [if_neg h, map_zero])

theorem ite_hom {α β : Type} [AddCommGroup α] [AddCommGroup β] (f : α →+ β) (p : Prop) [Decidable p] (a : α) :
    f (if p then a else 0) = if p then f a else 0 := by
  split_ifs
  · rfl
  · exact map_zero f

theorem coefficientChangeMap_val' {T : Type} [CommRing T] {N N' : Rep.{0} T Γ'} (u : N ⟶ N') (j : ℕ) (c : (cyC 𝒜 ℬ N).X j) (y) :
    ((coefficientChangeMap 𝒜 ℬ u).f j c).1 y = if 𝒜.fr.mem (Set.range y) then u.hom (c.1 y) else 0 := rfl

def rHom : ((𝒳₁.tw P' M).cy 𝒜 ℬ).Hom (((𝒴.tw P' M).cy 𝒜 ℬ).res (mvPolynomialRingChange ρ)) where
  σ := id
  mono := monotone_id
  f n i := restrictScalarsCochainHom 𝒳₁ 𝒴 P' ρ hr 𝒜 ℬ n (M.q i)
  comm n i i' h j v := Subtype.ext (funext fun y => by
    refine (congrArg (rInd 𝒳₁ 𝒴 P' ρ hr n (M.q i)) (coefficientChangeMap_val' 𝒜 ℬ ((𝒳₁.tw P' M).tr n h) j v y)).trans
      ((ite_hom _ _ _).trans (Eq.trans ?_ (coefficientChangeMap_val' 𝒜 ℬ ((𝒴.tw P' M).tr n h) j _ y).symm))
    exact if_congr Iff.rfl (Subtype.ext (funext fun g => hr.nat n _ _)) rfl)

theorem rInd_bij (n : ℕ) (a : FiniteCoefficientModule A P'.Δ) (hb : Function.Bijective (r n (ModuleCat.of A a.X))) :
    Function.Bijective (rInd 𝒳₁ 𝒴 P' ρ hr n a) := by
  refine ⟨fun f f' h => Subtype.ext (funext fun g => hb.1 (congrArg (fun x => x.1 g) h)), fun f' => ?_⟩
  let e := Equiv.ofBijective _ hb
  refine ⟨⟨fun g => e.symm (f'.1 g), fun k hk g => hb.1 ?_⟩, Subtype.ext (funext fun g => e.apply_symm_apply _)⟩
  show r n _ (((𝒳₁.F n).map (ModuleCat.ofHom (a.act ⟨k, P'.le k hk⟩))).hom (e.symm (f'.1 (g * k)))) = r n _ (e.symm (f'.1 g))
  rw [hr.nat]
  show ((𝒴.F n).map _).hom (e (e.symm (f'.1 (g * k)))) = e (e.symm (f'.1 g))
  rw [e.apply_symm_apply, e.apply_symm_apply]
  exact f'.2 k hk g

theorem rC_bij (n : ℕ) (a : FiniteCoefficientModule A P'.Δ) (hb : Function.Bijective (r n (ModuleCat.of A a.X))) (j : ℕ) :
    Function.Bijective ((restrictScalarsCochainHom 𝒳₁ 𝒴 P' ρ hr 𝒜 ℬ n a).f j) := by
  let u : (indRep P' (𝒳₁.F n) a).V ≃+ (indRep P' (𝒴.F n) a).V :=
    AddEquiv.ofBijective (rInd 𝒳₁ 𝒴 P' ρ hr n a) (rInd_bij 𝒳₁ 𝒴 P' ρ hr n a hb)
  let E := cochainCoeffEquiv (𝒜 := 𝒜.fr) (ℬ := ℬ.fr) u (rInd_rho 𝒳₁ 𝒴 P' ρ hr n a) j
  have key : ∀ c, ((restrictScalarsCochainHom 𝒳₁ 𝒴 P' ρ hr 𝒜 ℬ n a).f j c).1 = (E c).1 := fun c => rfl
  constructor
  · intro c c' h
    apply E.injective
    exact Subtype.ext ((key c).symm.trans ((congrArg (fun x => x.1) h).trans (key c')))
  · intro c'
    obtain ⟨c, hc⟩ := E.surjective c'
    exact ⟨c, Subtype.ext ((key c).trans (congrArg (fun x => x.1) hc))⟩

theorem rHom_quasiIso (hb : IsBijectiveOnFiniteModules r) (hM : IsTopologicallyNilpotentOn 𝒳₁.I M) : (rHom 𝒳₁ 𝒴 P' M ρ hr 𝒜 ℬ).IsEventualQuasiIso U := by
  refine ⟨rfl, fun i => ?_⟩
  obtain ⟨k, hk⟩ := kill_q 𝒳₁.I M hM i
  filter_upwards [𝒳₁.lim.eventually (eventually_ge_atTop k)] with n hn j
  exact bij_of_bij _ (rC_bij 𝒳₁ 𝒴 P' ρ hr 𝒜 ℬ n (M.q i) (hb n _ (M.fin i) (hk _ hn))) j
end

end TowerRestrictionQuasiIso
end IntegralDuality

end
end

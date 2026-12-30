import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LinearPaths.DiagonalBlocks
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.LpCsSt

structure Coc (p : ℕ) (K : Fld) (c : G → G → Qb) : Prop where
  pw : ∀ g ∈ Gal K, ∀ h ∈ Gal K, c g h ^ p = 1
  fix : ∀ x ∈ Gal K, ∀ g ∈ Gal K, ∀ h ∈ Gal K, x (c g h) = c g h
  left : ∀ g ∈ Gal K, c 1 g = 1
  right : ∀ g ∈ Gal K, c g 1 = 1
  twoCocycle₂ : ∀ g ∈ Gal K, ∀ h ∈ Gal K, ∀ k ∈ Gal K, c g h * c (g * h) k = c h k * c g (h * k)
  inv : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal K, ∀ h ∈ Gal K, ∀ n ∈ Gal K ⊓ Gal N,
    c (g * n) h = c g h ∧ c (n * g) h = c g h ∧ c g (h * n) = c g h ∧ c g (n * h) = c g h

def IsCocycleSplitting (c : G → G → Qb) (H : Subgroup G) (β : G → Qb) : Prop :=
  (∀ g ∈ H, β g ≠ 0) ∧ Sm H β ∧ ∀ g ∈ H, ∀ h ∈ H, β (g * h) = β g * g (β h) * c g h
def Split (c : G → G → Qb) (H : Subgroup G) : Prop := ∃ β : G → Qb, IsCocycleSplitting c H β
def SplitsAtRealPlaces (c : G → G → Qb) (H : Subgroup G) : Prop :=
  ∀ c', GreenbergWilesCohomology.Conj c' → c' ∈ H → ∃ x : Qb, x ≠ 0 ∧ x * c' x * c c' c' = 1
def NormalisesSplitting (c : G → G → Qb) (H : Subgroup G) (β : G → Qb) (s : G) (σ : Qb) : Prop :=
  σ ≠ 0 ∧ ∀ h ∈ H, σ * s (β h) * c s h = β (s * h * s⁻¹) * (s * h * s⁻¹) σ * c (s * h * s⁻¹) s
def pwz (c : G → G → Qb) (s : G) (σ : Qb) : ℕ → Qb
  | 0 => 1
  | j + 1 => pwz c s σ j * (s ^ j) σ * c (s ^ j) s

def sec {Γ' Γ : Type} [Group Γ'] [Group Γ] (π : Γ' →* Γ) (γ : Γ) : Γ' :=
  if γ = 1 then 1 else Function.invFun π γ
def iota (p : ℕ) {Γ' Γ : Type} [Group Γ'] [Group Γ] (π : Γ' →* Γ) (u : Γ') : Qb :=
  if h : Nonempty (π.ker ≃* rootsOfUnity p Qb) then
    (if hu : u ∈ π.ker then (((h.some ⟨u, hu⟩ : rootsOfUnity p Qb) : Qbˣ) : Qb) else 1) else 1
def obstructionCocycle₂ (p : ℕ) {Γ' Γ : Type} [Group Γ'] [Group Γ] (π : Γ' →* Γ) (ψ : G → Γ) (g h : G) : Qb :=
  iota p π (sec π (ψ g) * sec π (ψ h) * (sec π (ψ (g * h)))⁻¹)

def psiHom {Γ : Type} [Group Γ] (K : Fld) (ψ : G → Γ) (h : IsHom (Gal K) ψ) : Gal K →* Γ where
  toFun g := ψ g
  map_one' := by
    have e := h 1 (one_mem _) 1 (one_mem _)
    simp only [mul_one] at e
    simpa using e.symm
  map_mul' a b := h a a.2 b b.2

def ObstructionCocycleExists₂ : Prop := ∀ (p : ℕ) (K : Fld) (Γ' Γ : Type) [Group Γ'] [Group Γ] [Finite Γ'] (π : Γ' →* Γ)
  (ψ : G → Γ), p.Prime → FiniteDimensional ℚ K → AutomorphyLiftingStatement.cyc p ≤ K → Function.Surjective π →
  π.ker ≤ Subgroup.center Γ' → Nat.card π.ker = p → FramedDeformation.LinearPaths.IsSmoothHomOn (Gal K) ψ →
  (∀ P : Ideal Zb, P.IsMaximal → ∃ ψ' : G → Γ', FramedDeformation.LinearPaths.IsSmoothHomOn (AutomorphyLiftingStatement.loc K P) ψ' ∧ ∀ g ∈ AutomorphyLiftingStatement.loc K P, π (ψ' g) = ψ g) →
  (∀ c, GreenbergWilesCohomology.Conj c → c ∈ Gal K → ∃ γ, π γ = ψ c ∧ γ * γ = 1) →
  Coc p K (obstructionCocycle₂ p π ψ) ∧ (∀ P : Ideal Zb, P.IsMaximal → Split (obstructionCocycle₂ p π ψ) (AutomorphyLiftingStatement.loc K P)) ∧
    SplitsAtRealPlaces (obstructionCocycle₂ p π ψ) (Gal K) ∧ ∀ H : Subgroup G, H ≤ Gal K → (∀ h ∈ H, ψ h = 1) → Split (obstructionCocycle₂ p π ψ) H
def LiftOfRootOfUnitySplitting : Prop := ∀ (p : ℕ) (K : Fld) (Γ' Γ : Type) [Group Γ'] [Group Γ] [Finite Γ'] (π : Γ' →* Γ)
  (ψ : G → Γ), p.Prime → FiniteDimensional ℚ K → AutomorphyLiftingStatement.cyc p ≤ K → Function.Surjective π →
  π.ker ≤ Subgroup.center Γ' → Nat.card π.ker = p → FramedDeformation.LinearPaths.IsSmoothHomOn (Gal K) ψ →
  ∀ β : G → Qb, (∀ g ∈ Gal K, β g ^ p = 1) → Sm (Gal K) β →
  (∀ g ∈ Gal K, ∀ h ∈ Gal K, β (g * h) = β g * β h * obstructionCocycle₂ p π ψ g h) →
  ∃ ψ' : G → Γ', FramedDeformation.LinearPaths.IsSmoothHomOn (Gal K) ψ' ∧ ∀ g ∈ Gal K, π (ψ' g) = ψ g
def KummerRootOfUnitySplitting : Prop := ∀ (p : ℕ) (K : Fld) (c : G → G → Qb), p.Prime → AutomorphyLiftingStatement.cyc p ≤ K → Coc p K c →
  FramedDeformation.LinearPaths.SmoothHilbert90 → Split c (Gal K) →
  ∃ β : G → Qb, (∀ g ∈ Gal K, β g ^ p = 1) ∧ Sm (Gal K) β ∧ ∀ g ∈ Gal K, ∀ h ∈ Gal K, β (g * h) = β g * β h * c g h
def NormalSeriesInduction : Prop := ∀ (p : ℕ) (Γ : Type) [Group Γ] [Finite Γ] (A : Subgroup G) (φ : A →* Γ)
  (Q : Subgroup G → Prop), p.Prime → IsPGroup p Γ → Q (φ.ker.map A.subtype) →
  (∀ X Y : Subgroup G, φ.ker.map A.subtype ≤ Y → Y ≤ X → X ≤ A → (∀ x ∈ X, ∀ y ∈ Y, x * y * x⁻¹ ∈ Y) →
    Y.relIndex X = p → Q Y → Q X) → Q A

structure IsPrimeDegreeGaloisStep₃ (p : ℕ) (K K0 K1 : Fld) (c : G → G → Qb) : Prop where
  prime : p.Prime
  mu : AutomorphyLiftingStatement.cyc p ≤ K
  isTwoCocycle₂ : Coc p K c
  fd : FiniteDimensional ℚ K1
  gal : GalOver K0 K1
  le : K ≤ K0
  idx : (Gal K1).relIndex (Gal K0) = p

def StA : Prop := ∀ (p : ℕ) (K K0 K1 : Fld) (c : G → G → Qb) (β : G → Qb) (s : G), IsPrimeDegreeGaloisStep₃ p K K0 K1 c →
  FramedDeformation.LinearPaths.SmoothHilbert90 → IsCocycleSplitting c (Gal K1) β → s ∈ Gal K0 → ∃ β' σ, IsCocycleSplitting c (Gal K1) β' ∧ NormalisesSplitting c (Gal K1) β' s σ
def PowerQuotientMemBase : Prop := ∀ (p : ℕ) (K K0 K1 : Fld) (c : G → G → Qb) (β : G → Qb) (s : G) (σ : Qb), IsPrimeDegreeGaloisStep₃ p K K0 K1 c →
  IsCocycleSplitting c (Gal K1) β → s ∈ Gal K0 → s ∉ Gal K1 → NormalisesSplitting c (Gal K1) β s σ →
  pwz c s σ p ≠ 0 ∧ s ^ p ∈ Gal K1 ∧ ∀ g ∈ Gal K0, g (β (s ^ p) / pwz c s σ p) = β (s ^ p) / pwz c s σ p
def StL : Prop := ∀ (p : ℕ) (K K0 K1 : Fld) (c : G → G → Qb) (β : G → Qb) (s : G) (σ : Qb), IsPrimeDegreeGaloisStep₃ p K K0 K1 c →
  FramedDeformation.LinearPaths.SmoothHilbert90 → IsCocycleSplitting c (Gal K1) β → s ∈ Gal K0 → s ∉ Gal K1 → NormalisesSplitting c (Gal K1) β s σ →
  (∀ P : Ideal Zb, P.IsMaximal → Split c (AutomorphyLiftingStatement.loc K0 P)) → SplitsAtRealPlaces c (Gal K0) →
  (∀ P : Ideal Zb, P.IsMaximal → ∀ s' ∈ AutomorphyLiftingStatement.loc K0 P, s' ∉ Gal K1 → ∃ b : Qb, (∀ g ∈ AutomorphyLiftingStatement.loc K1 P, g b = b) ∧
      ∏ i ∈ Finset.range p, (s' ^ i) b = β (s ^ p) / pwz c s σ p) ∧
    ∀ c', GreenbergWilesCohomology.Conj c' → c' ∈ Gal K0 → c' ∉ Gal K1 → ∃ b : Qb, b * c' b = β (s ^ p) / pwz c s σ p
def StC : Prop := ∀ (p : ℕ) (K K0 K1 : Fld) (c : G → G → Qb) (β : G → Qb) (s : G) (σ : Qb), IsPrimeDegreeGaloisStep₃ p K K0 K1 c →
  IsCocycleSplitting c (Gal K1) β → s ∈ Gal K0 → s ∉ Gal K1 → NormalisesSplitting c (Gal K1) β s σ → pwz c s σ p = β (s ^ p) →
  Split c (Gal K0)

end FramedDeformation.LpCsSt
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation.LpCsSt

noncomputable section
namespace FramedDeformation.LpCsAs

lemma memFix {K : Fld} {z : Qb} (h : ∀ g ∈ Gal K, g z = z) : z ∈ K := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup K]
  exact fun g => h g.1 g.2

lemma galFix {H : Subgroup G} {N : Fld} [FiniteDimensional ℚ N] (h : Gal N ≤ H) :
    Gal (IntermediateField.fixedField H) = H := by
  have ho : IsOpen (H : Set G) := Subgroup.isOpen_mono h (IntermediateField.fixingSubgroup_isOpen N)
  exact InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen ho⟩

lemma fixOf {K : Fld} {g : G} (hg : g ∈ Gal K) {x : Qb} (hx : x ∈ K) : g x = x :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x hx

lemma cocyclePow_mul (c : G → G → Qb) (s : G) (b σ : Qb) (j : ℕ) :
    pwz c s (b * σ) j = (∏ i ∈ Finset.range j, (s ^ i) b) * pwz c s σ j := by
  induction j with
  | zero => simp [pwz]
  | succ j ih => simp only [pwz, Finset.prod_range_succ, map_mul, ih]; ring

lemma smoothCochain_mono {H H' : Subgroup G} (h : H' ≤ H) {β : G → Qb} (hs : Sm H β) : Sm H' β := by
  obtain ⟨N, hN, e⟩ := hs
  exact ⟨N, hN, fun g hg hg' => e g (h hg) hg'⟩

lemma splitMono {c : G → G → Qb} {H H' : Subgroup G} (h : H' ≤ H) (hs : Split c H) : Split c H' := by
  obtain ⟨β, h1, h2, h3⟩ := hs
  exact ⟨β, fun g hg => h1 g (h hg), smoothCochain_mono h h2, fun g hg k hk => h3 g (h hg) k (h hk)⟩

theorem stepOf (hA : StA) (hB : PowerQuotientMemBase) (hL : StL) (hC : StC) (h1 : FramedDeformation.LinearPaths.HasseNormTheorem) (h2 : FramedDeformation.LinearPaths.SmoothHilbert90)
    {p : ℕ} {K K0 K1 : Fld} {c : G → G → Qb} (S : IsPrimeDegreeGaloisStep₃ p K K0 K1 c)
    (hloc : ∀ P : Ideal Zb, P.IsMaximal → Split c (AutomorphyLiftingStatement.loc K0 P)) (hre : SplitsAtRealPlaces c (Gal K0))
    (hs : Split c (Gal K1)) : Split c (Gal K0) := by
  obtain ⟨β, hβ⟩ := hs
  obtain ⟨s, hs0, hs1⟩ : ∃ s ∈ Gal K0, s ∉ Gal K1 := by
    by_contra h
    push Not at h
    have e := Subgroup.relIndex_eq_one.2 (fun x hx => h x hx)
    rw [S.idx] at e
    exact S.prime.one_lt.ne' e
  obtain ⟨β', σ, hβ', hN⟩ := hA p K K0 K1 c β s S h2 hβ hs0
  obtain ⟨hpz, hsp, hfix⟩ := hB p K K0 K1 c β' s σ S hβ' hs0 hs1 hN
  obtain ⟨hLf, hLr⟩ := hL p K K0 K1 c β' s σ S h2 hβ' hs0 hs1 hN hloc hre
  have haK : β' (s ^ p) / pwz c s σ p ∈ K0 := memFix hfix
  have ha0 : β' (s ^ p) / pwz c s σ p ≠ 0 := div_ne_zero (hβ'.1 _ hsp) hpz
  obtain ⟨b, hbK1, hb⟩ := h1 p K0 K1 s _ S.prime S.fd S.gal S.idx hs0 hs1 haK ha0 hLf hLr
  have hb0 : b ≠ 0 := by
    rintro rfl
    apply ha0
    rw [← hb]
    exact Finset.prod_eq_zero (Finset.mem_range.2 S.prime.pos) (by simp)
  refine hC p K K0 K1 c β' s (b * σ) S hβ' hs0 hs1 ⟨mul_ne_zero hb0 hN.1, fun h hh => ?_⟩ ?_
  · have e := hN.2 h hh
    have hf : (s * h * s⁻¹) b = b := fixOf (S.gal.2 s hs0 h hh) hbK1
    rw [map_mul, hf]
    linear_combination b * e
  · rw [cocyclePow_mul, hb]
    exact div_mul_cancel₀ _ hpz

theorem centralExtensionSplit_of_parts (gA : ObstructionCocycleExists₂) (gB : LiftOfRootOfUnitySplitting) (fP : KummerRootOfUnitySplitting) (iP : NormalSeriesInduction) (hA : StA) (hB : PowerQuotientMemBase) (hL : StL)
    (hC : StC) (h1 : FramedDeformation.LinearPaths.HasseNormTheorem) (h2 : FramedDeformation.LinearPaths.SmoothHilbert90) : FramedDeformation.LinearPaths.CSplit := by
  intro p K Γ' Γ _ _ _ π ψ hp hK hmu hsurj hpg descentField1 hcard hψ hloc hre
  obtain ⟨hc, hlocS, hreS, hker⟩ := gA p K Γ' Γ π ψ hp hK hmu hsurj descentField1 hcard hψ hloc hre
  suffices hS : Split (obstructionCocycle₂ p π ψ) (Gal K) by
    obtain ⟨β, e1, e2, e3⟩ := fP p K _ hp hmu hc h2 hS
    exact gB p K Γ' Γ π ψ hp hK hmu hsurj descentField1 hcard hψ β e1 e2 e3
  have : Finite Γ := Finite.of_surjective π hsurj
  obtain ⟨N, hNf, hN⟩ := hψ.2
  set φ := psiHom K ψ hψ.1
  set M : Fld := K ⊔ N
  have hMK : Gal M ≤ Gal K := fun g hg => (IntermediateField.mem_fixingSubgroup_iff _ _).2
    fun x hx => fixOf hg (le_sup_left (a := K) (b := N) hx)
  have hMB : Gal M ≤ φ.ker.map (Gal K).subtype := by
    intro g hg
    refine ⟨⟨g, hMK hg⟩, ?_, rfl⟩
    show ψ g = 1
    exact hN g (hMK hg) ((IntermediateField.mem_fixingSubgroup_iff _ _).2
      fun x hx => fixOf hg (le_sup_right (a := K) (b := N) hx))
  refine iP p Γ (Gal K) φ (fun Y => Split (obstructionCocycle₂ p π ψ) Y) hp hpg ?_ ?_
  · refine hker _ (Subgroup.map_subtype_le _) ?_
    rintro h ⟨x, hx, rfl⟩
    exact hx
  · intro X Y hBY hYX hXA hnor hidx hY
    have hX0 : Gal (IntermediateField.fixedField X) = X := galFix (hMB.trans (hBY.trans hYX))
    have hY1 : Gal (IntermediateField.fixedField Y) = Y := galFix (hMB.trans hBY)
    have hK1M : IntermediateField.fixedField Y ≤ M := fun x hx => memFix fun g hg => hx ⟨g, hMB.trans hBY hg⟩
    have S : IsPrimeDegreeGaloisStep₃ p K (IntermediateField.fixedField X) (IntermediateField.fixedField Y) (obstructionCocycle₂ p π ψ) :=
      { prime := hp, mu := hmu, isTwoCocycle₂ := hc
        fd := Module.Finite.of_injective (IntermediateField.inclusion hK1M).toLinearMap
          (IntermediateField.inclusion_injective hK1M)
        gal := ⟨fun x hx => memFix fun g hg => hx ⟨g, hYX (hY1 ▸ hg)⟩, by
          rw [hX0, hY1]; exact hnor⟩
        le := fun x hx => memFix fun g hg => fixOf (hXA (hX0 ▸ hg)) hx
        idx := by rw [hX0, hY1]; exact hidx }
    have hX0K : Gal (IntermediateField.fixedField X) ≤ Gal K := by rw [hX0]; exact hXA
    have hYs : Split (obstructionCocycle₂ p π ψ) (Gal (IntermediateField.fixedField Y)) := by rw [hY1]; exact hY
    have key := stepOf hA hB hL hC h1 h2 S
      (fun P hP => splitMono (show Dec P ⊓ Gal _ ≤ Dec P ⊓ Gal K from inf_le_inf_left _ hX0K) (hlocS P hP))
      (fun c' hc' hcX => hreS c' hc' (hX0K hcX)) hYs
    rwa [hX0] at key

end FramedDeformation.LpCsAs
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation.LpCsSt

noncomputable section
namespace FramedDeformation.RootsOfUnityCochainGluing

lemma cardMu {p : ℕ} (hp : p.Prime) : Nat.card (rootsOfUnity p Qb) = p := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb p
  exact hζ.card_rootsOfUnity

lemma isoNe {p : ℕ} (hp : p.Prime) {Γ' Γ : Type} [Group Γ'] [Group Γ] (π : Γ' →* Γ)
    (hcard : Nat.card π.ker = p) : Nonempty (π.ker ≃* rootsOfUnity p Qb) := by
  haveI : Fact p.Prime := ⟨hp⟩
  exact ⟨mulEquivOfPrimeCardEq hcard (cardMu hp)⟩

lemma iotaEq {p : ℕ} {Γ' Γ : Type} [Group Γ'] [Group Γ] (π : Γ' →* Γ)
    (h : Nonempty (π.ker ≃* rootsOfUnity p Qb)) (u : π.ker) :
    iota p π u = (((h.some u : rootsOfUnity p Qb) : Qbˣ) : Qb) := by
  unfold iota
  rw [dif_pos h, dif_pos u.2]

lemma secSec {Γ' Γ : Type} [Group Γ'] [Group Γ] {π : Γ' →* Γ} (hs : Function.Surjective π) (γ : Γ) :
    π (sec π γ) = γ := by
  unfold sec
  split_ifs with h
  · rw [h, map_one]
  · exact Function.invFun_eq (hs γ)

lemma secOne {Γ' Γ : Type} [Group Γ'] [Group Γ] (π : Γ' →* Γ) : sec π 1 = 1 := by
  unfold sec; rw [if_pos rfl]

lemma fixOf {K : Fld} {g : G} (hg : g ∈ Gal K) {x : Qb} (hx : x ∈ K) : g x = x :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x hx

lemma galSup {K N : Fld} {g : G} (hg : g ∈ Gal (K ⊔ N)) : g ∈ Gal K ∧ g ∈ Gal N :=
  ⟨(IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => fixOf hg (le_sup_left (a := K) (b := N) hx),
   (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => fixOf hg (le_sup_right (a := K) (b := N) hx)⟩

lemma fKer {Γ' Γ : Type} [Group Γ'] [Group Γ] {π : Γ' →* Γ} (hs : Function.Surjective π) {K : Fld}
    {ψ : G → Γ} (hψ : IsHom (Gal K) ψ) {g h : G} (hg : g ∈ Gal K) (hh : h ∈ Gal K) :
    sec π (ψ g) * sec π (ψ h) * (sec π (ψ (g * h)))⁻¹ ∈ π.ker := by
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, secSec hs, secSec hs, secSec hs, hψ g hg h hh]
  group

theorem liftOfRootOfUnitySplitting_holds : LiftOfRootOfUnitySplitting := by
  intro p K Γ' Γ _ _ _ π ψ hp hK hmu hsurj descentField1 hcard hψ β hβp hsm hco
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hne := isoNe hp π hcard
  let u : G → Γ' := fun g => if hg : β g ^ p = 1 then
    ((hne.some.symm (rootsOfUnity.mkOfPowEq (β g) hg) : π.ker) : Γ') else 1
  have hu : ∀ g ∈ Gal K, ∃ v : π.ker, u g = v ∧ (((hne.some v : rootsOfUnity p Qb) : Qbˣ) : Qb) = β g := by
    intro g hg
    refine ⟨hne.some.symm (rootsOfUnity.mkOfPowEq _ (hβp g hg)), by simp only [u, dif_pos (hβp g hg)], ?_⟩
    rw [MulEquiv.apply_symm_apply, rootsOfUnity.coe_mkOfPowEq]
  have key : ∀ g ∈ Gal K, ∀ h ∈ Gal K,
      u (g * h) = u g * u h * (sec π (ψ g) * sec π (ψ h) * (sec π (ψ (g * h)))⁻¹) := by
    intro g hg h hh
    obtain ⟨a, ha, ha'⟩ := hu g hg
    obtain ⟨b, hb, hb'⟩ := hu h hh
    obtain ⟨d, hd, hd'⟩ := hu (g * h) (mul_mem hg hh)
    let f : π.ker := ⟨_, fKer hsurj hψ.1 hg hh⟩
    have hdf : d = a * b * f := by
      apply hne.some.injective
      apply Subtype.ext
      apply Units.ext
      simp only [map_mul, Subgroup.coe_mul, Units.val_mul]
      rw [hd', ha', hb', hco g hg h hh, show obstructionCocycle₂ p π ψ g h = iota p π (f : Γ') from rfl, iotaEq π hne f]
    rw [hd, ha, hb, hdf]
    rfl
  refine ⟨fun g => u g * sec π (ψ g), ⟨fun g hg h hh => ?_, ?_⟩, fun g hg => ?_⟩
  · show u (g * h) * sec π (ψ (g * h)) = u g * sec π (ψ g) * (u h * sec π (ψ h))
    obtain ⟨b, hb, -⟩ := hu h hh
    have hc : u h * sec π (ψ g) = sec π (ψ g) * u h := by
      rw [hb]
      exact ((Subgroup.mem_center_iff.1 (descentField1 b.2)) (sec π (ψ g))).symm
    calc u (g * h) * sec π (ψ (g * h))
        = u g * u h * (sec π (ψ g) * sec π (ψ h) * (sec π (ψ (g * h)))⁻¹) * sec π (ψ (g * h)) := by
          rw [key g hg h hh]
      _ = u g * (u h * sec π (ψ g)) * sec π (ψ h) := by group
      _ = u g * (sec π (ψ g) * u h) * sec π (ψ h) := by rw [hc]
      _ = _ := by group
  · obtain ⟨N, hN, e⟩ := hsm
    obtain ⟨N2, hN2, e2⟩ := hψ.2
    refine ⟨N ⊔ N2, inferInstance, fun g hg hgN => ?_⟩
    obtain ⟨h1, h2⟩ := galSup hgN
    have hb1 : β g = 1 := e g hg h1
    have hp1 : ψ g = 1 := e2 g hg h2
    obtain ⟨v, hv, hv'⟩ := hu g hg
    have hv1 : v = 1 := by
      apply hne.some.injective
      apply Subtype.ext
      apply Units.ext
      rw [hv', hb1, map_one]
      rfl
    show u g * sec π (ψ g) = 1
    rw [hv, hv1, hp1, secOne]
    simp
  · show π (u g * sec π (ψ g)) = ψ g
    obtain ⟨v, hv, -⟩ := hu g hg
    rw [map_mul, hv, secSec hsurj, MonoidHom.mem_ker.1 v.2, one_mul]

end FramedDeformation.RootsOfUnityCochainGluing
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation.LpCsSt FramedDeformation.RootsOfUnityCochainGluing

noncomputable section
namespace FramedDeformation.CentralCochainGluing

section
variable {p : ℕ} {Γ' Γ : Type} [Group Γ'] [Group Γ] (π : Γ' →* Γ)

lemma iotaPow (u : Γ') : iota p π u ^ p = 1 := by
  unfold iota
  split_ifs with h hu
  · rw [← Units.val_pow_eq_pow_val]
    have := (h.some ⟨u, hu⟩).2
    rw [mem_rootsOfUnity] at this
    rw [this, Units.val_one]
  · exact one_pow _
  · exact one_pow _

lemma iotaNe (hp : p.Prime) (u : Γ') : iota p π u ≠ 0 := by
  intro h
  have := iotaPow (p := p) π u
  rw [h, zero_pow hp.ne_zero] at this
  exact zero_ne_one this

lemma iotaOne : iota p π 1 = 1 := by
  unfold iota
  split_ifs with h hu
  · have e : (⟨1, hu⟩ : π.ker) = 1 := rfl
    rw [e, map_one]
    rfl
  · rfl
  · rfl

lemma iotaMul (hne : Nonempty (π.ker ≃* rootsOfUnity p Qb)) {u v : Γ'} (hu : u ∈ π.ker)
    (hv : v ∈ π.ker) : iota p π (u * v) = iota p π u * iota p π v := by
  have e1 := iotaEq π hne ⟨u * v, mul_mem hu hv⟩
  have e2 := iotaEq π hne ⟨u, hu⟩
  have e3 := iotaEq π hne ⟨v, hv⟩
  simp only at e1 e2 e3
  rw [e1, e2, e3]
  have e : (⟨u * v, mul_mem hu hv⟩ : π.ker) = ⟨u, hu⟩ * ⟨v, hv⟩ := rfl
  rw [e, map_mul]
  rfl

lemma iotaFix {K : Fld} (hmu : AutomorphyLiftingStatement.cyc p ≤ K) {x : G} (hx : x ∈ Gal K) (u : Γ') :
    x (iota p π u) = iota p π u :=
  fixOf hx (hmu (IntermediateField.subset_adjoin ℚ _ (iotaPow π u)))

lemma psiOne {K : Fld} {ψ : G → Γ} (hψ : IsHom (Gal K) ψ) : ψ 1 = 1 := by
  have e := hψ 1 (one_mem _) 1 (one_mem _)
  simp only [mul_one] at e
  simpa using e.symm

lemma cocycle_eq_section_product {K : Fld} {ψ : G → Γ} (hψ : IsHom (Gal K) ψ) {g h : G} (hg : g ∈ Gal K) (hh : h ∈ Gal K) :
    obstructionCocycle₂ p π ψ g h = iota p π (sec π (ψ g) * sec π (ψ h) * (sec π (ψ g * ψ h))⁻¹) := by
  unfold obstructionCocycle₂
  rw [hψ g hg h hh]

lemma conjSq {c : G} (hc : GreenbergWilesCohomology.Conj c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := hc
  ext x
  apply φ.injective
  rw [AlgEquiv.mul_apply, hφ, hφ, Complex.conj_conj]
  rfl

end

lemma fK' {Γ' Γ : Type} [Group Γ'] [Group Γ] {π : Γ' →* Γ} (hs : Function.Surjective π) (a b : Γ) :
    sec π a * sec π b * (sec π (a * b))⁻¹ ∈ π.ker := by
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, secSec hs, secSec hs, secSec hs]
  group

theorem obstructionCocycleExists_holds : ObstructionCocycleExists₂ := by
  intro p K Γ' Γ _ _ _ π ψ hp hK hmu hsurj descentField1 hcard hψ hloc hre
  have hne := isoNe hp π hcard
  have h1 := psiOne hψ.1
  have hcentral : ∀ u ∈ π.ker, ∀ x : Γ', x * u = u * x := fun u hu x =>
    Subgroup.mem_center_iff.1 (descentField1 hu) x
  refine ⟨⟨fun g _ h _ => iotaPow π _, fun x hx g _ h _ => iotaFix π hmu hx _, fun g hg => ?_,
    fun g hg => ?_, fun g hg h hh k hk => ?_, ?_⟩, fun P hP => ?_, fun c' hc' hcK => ?_,
    fun H hH hH1 => ?_⟩
  · rw [cocycle_eq_section_product π hψ.1 (one_mem _) hg, h1, secOne]
    simp [iotaOne]
  · rw [cocycle_eq_section_product π hψ.1 hg (one_mem _), h1, secOne]
    simp [iotaOne]
  · rw [cocycle_eq_section_product π hψ.1 hg hh, cocycle_eq_section_product π hψ.1 (mul_mem hg hh) hk, cocycle_eq_section_product π hψ.1 hh hk,
      cocycle_eq_section_product π hψ.1 hg (mul_mem hh hk), hψ.1 g hg h hh, hψ.1 h hh k hk,
      ← iotaMul π hne (fK' hsurj _ _) (fK' hsurj _ _), ← iotaMul π hne (fK' hsurj _ _) (fK' hsurj _ _),
      mul_assoc (ψ g) (ψ h) (ψ k)]
    congr 1
    have hF := hcentral _ (fK' hsurj (ψ h) (ψ k)) (sec π (ψ g))
    calc sec π (ψ g) * sec π (ψ h) * (sec π (ψ g * ψ h))⁻¹ *
          (sec π (ψ g * ψ h) * sec π (ψ k) * (sec π (ψ g * (ψ h * ψ k)))⁻¹)
        = sec π (ψ g) * (sec π (ψ h) * sec π (ψ k) * (sec π (ψ h * ψ k))⁻¹) * sec π (ψ h * ψ k) *
          (sec π (ψ g * (ψ h * ψ k)))⁻¹ := by group
      _ = sec π (ψ h) * sec π (ψ k) * (sec π (ψ h * ψ k))⁻¹ * sec π (ψ g) * sec π (ψ h * ψ k) *
          (sec π (ψ g * (ψ h * ψ k)))⁻¹ := by rw [hF]
      _ = _ := by group
  · obtain ⟨N, hN, e⟩ := hψ.2
    refine ⟨N, hN, fun g hg h hh n hn => ?_⟩
    obtain ⟨hnK, hnN⟩ := Subgroup.mem_inf.1 hn
    have hn1 : ψ n = 1 := e n hnK hnN
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [cocycle_eq_section_product π hψ.1 (mul_mem hg hnK) hh, cocycle_eq_section_product π hψ.1 hg hh, hψ.1 g hg n hnK, hn1, mul_one]
    · rw [cocycle_eq_section_product π hψ.1 (mul_mem hnK hg) hh, cocycle_eq_section_product π hψ.1 hg hh, hψ.1 n hnK g hg, hn1, one_mul]
    · rw [cocycle_eq_section_product π hψ.1 hg (mul_mem hh hnK), cocycle_eq_section_product π hψ.1 hg hh, hψ.1 h hh n hnK, hn1, mul_one]
    · rw [cocycle_eq_section_product π hψ.1 hg (mul_mem hnK hh), cocycle_eq_section_product π hψ.1 hg hh, hψ.1 n hnK h hh, hn1, one_mul]
  · obtain ⟨ψP, hψP, hπ⟩ := hloc P hP
    have hlK : AutomorphyLiftingStatement.loc K P ≤ Gal K := inf_le_right
    have hx : ∀ g ∈ AutomorphyLiftingStatement.loc K P, ψP g * (sec π (ψ g))⁻¹ ∈ π.ker := by
      intro g hg
      rw [MonoidHom.mem_ker, map_mul, map_inv, hπ g hg, secSec hsurj, mul_inv_cancel]
    refine ⟨fun g => iota p π (ψP g * (sec π (ψ g))⁻¹), fun g _ => iotaNe π hp _, ?_, ?_⟩
    · obtain ⟨N1, hN1, e1⟩ := hψP.2
      obtain ⟨N2, hN2, e2⟩ := hψ.2
      refine ⟨N1 ⊔ N2, inferInstance, fun g hg hgN => ?_⟩
      obtain ⟨a, b⟩ := galSup hgN
      show iota p π (ψP g * (sec π (ψ g))⁻¹) = 1
      rw [e1 g hg a, e2 g (hlK hg) b, secOne, inv_one, mul_one, iotaOne]
    · intro g hg h hh
      show iota p π (ψP (g * h) * (sec π (ψ (g * h)))⁻¹) =
        iota p π (ψP g * (sec π (ψ g))⁻¹) * g (iota p π (ψP h * (sec π (ψ h))⁻¹)) * obstructionCocycle₂ p π ψ g h
      rw [iotaFix π hmu (hlK hg), obstructionCocycle₂, ← iotaMul π hne (hx g hg) (hx h hh),
        ← iotaMul π hne (mul_mem (hx g hg) (hx h hh)) (fKer hsurj hψ.1 (hlK hg) (hlK hh))]
      congr 1
      have hc := hcentral _ (hx h hh) (sec π (ψ g))⁻¹
      rw [hψP.1 g hg h hh]
      calc ψP g * ψP h * (sec π (ψ (g * h)))⁻¹
          = ψP g * ((ψP h * (sec π (ψ h))⁻¹) * (sec π (ψ g))⁻¹) * sec π (ψ g) * sec π (ψ h) *
            (sec π (ψ (g * h)))⁻¹ := by group
        _ = ψP g * ((sec π (ψ g))⁻¹ * (ψP h * (sec π (ψ h))⁻¹)) * sec π (ψ g) * sec π (ψ h) *
            (sec π (ψ (g * h)))⁻¹ := by rw [hc]
        _ = _ := by group
  · obtain ⟨γ, hγ, hγ2⟩ := hre c' hc' hcK
    have hy : γ * (sec π (ψ c'))⁻¹ ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hγ, secSec hsurj, mul_inv_cancel]
    have htt : sec π (ψ c') * sec π (ψ c') ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, secSec hsurj, ← hψ.1 c' hcK c' hcK, conjSq hc', h1]
    refine ⟨iota p π (γ * (sec π (ψ c'))⁻¹), iotaNe π hp _, ?_⟩
    rw [iotaFix π hmu hcK, obstructionCocycle₂, conjSq hc', h1, secOne, inv_one, mul_one,
      ← iotaMul π hne hy hy, ← iotaMul π hne (mul_mem hy hy) htt]
    have hc := hcentral _ hy γ
    have e : γ * (sec π (ψ c'))⁻¹ * (γ * (sec π (ψ c'))⁻¹) * (sec π (ψ c') * sec π (ψ c')) = 1 := by
      calc γ * (sec π (ψ c'))⁻¹ * (γ * (sec π (ψ c'))⁻¹) * (sec π (ψ c') * sec π (ψ c'))
          = (γ * (sec π (ψ c'))⁻¹ * γ) * sec π (ψ c') := by group
        _ = (γ * (γ * (sec π (ψ c'))⁻¹)) * sec π (ψ c') := by rw [hc]
        _ = γ * γ := by group
        _ = 1 := hγ2
    rw [e, iotaOne]
  · refine ⟨fun _ => 1, fun _ _ => one_ne_zero, ⟨K, hK, fun _ _ _ => rfl⟩, fun g hg h hh => ?_⟩
    show (1 : Qb) = 1 * g 1 * obstructionCocycle₂ p π ψ g h
    rw [map_one, obstructionCocycle₂, hH1 g hg, hH1 h hh, hH1 _ (mul_mem hg hh), secOne]
    simp [iotaOne]

end FramedDeformation.CentralCochainGluing
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation.LpCsSt

noncomputable section
namespace FramedDeformation.LpCsFin

lemma fixOf {K : Fld} {g : G} (hg : g ∈ Gal K) {x : Qb} (hx : x ∈ K) : g x = x :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x hx

lemma galSup {K N : Fld} {g : G} (hg : g ∈ Gal (K ⊔ N)) : g ∈ Gal K ∧ g ∈ Gal N :=
  ⟨(IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => fixOf hg (le_sup_left (a := K) (b := N) hx),
   (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => fixOf hg (le_sup_right (a := K) (b := N) hx)⟩

lemma rootFix {p : ℕ} {K : Fld} (hmu : AutomorphyLiftingStatement.cyc p ≤ K) {g : G} (hg : g ∈ Gal K) {x : Qb} (hx : x ^ p = 1) :
    g x = x :=
  fixOf hg (hmu (IntermediateField.subset_adjoin ℚ _ hx))

theorem kummerRootOfUnitySplitting_holds : KummerRootOfUnitySplitting := by
  intro p K c hp hmu hc h2 hS
  obtain ⟨β, hne, hsm, hco⟩ := hS
  obtain ⟨b, hb0, hb⟩ := h2 (Gal K) (fun g => β g ^ p) (fun g hg => pow_ne_zero _ (hne g hg))
    (fun g hg h hh => by
      show β (g * h) ^ p = β g ^ p * g (β h ^ p)
      rw [hco g hg h hh, mul_pow, mul_pow, hc.pw g hg h hh, mul_one, map_pow])
    (by
      obtain ⟨N, hN, e⟩ := hsm
      exact ⟨N, hN, fun g hg hgN => by simp only [e g hg hgN, one_pow]⟩)
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq b hp.pos
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero] at hd
    exact hb0 hd.symm
  have hgd : ∀ g : G, g d ≠ 0 := fun g => (map_ne_zero g).2 hd0
  have hpw : ∀ g ∈ Gal K, (β g * d / g d) ^ p = 1 := by
    intro g hg
    rw [div_pow, mul_pow, ← map_pow, hd, hb g hg]
    exact div_self (by rw [← hb g hg]; exact mul_ne_zero (pow_ne_zero _ (hne g hg)) hb0)
  refine ⟨fun g => β g * d / g d, hpw, ?_, ?_⟩
  · obtain ⟨N, hN, e⟩ := hsm
    have hfd : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {d}) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral d)
    refine ⟨N ⊔ IntermediateField.adjoin ℚ {d}, inferInstance, fun g hg hgN => ?_⟩
    obtain ⟨h1, h3⟩ := galSup hgN
    simp only
    rw [e g hg h1, fixOf h3 (IntermediateField.mem_adjoin_simple_self ℚ d), one_mul, div_self hd0]
  · intro g hg h hh
    have e1 : β (g * h) * d / (g * h) d = β g * d / g d * g (β h * d / h d) * c g h := by
      rw [hco g hg h hh, map_div₀, map_mul, AlgEquiv.mul_apply]
      have := hgd g
      have := hgd (g * h)
      rw [AlgEquiv.mul_apply] at this
      field_simp
    show β (g * h) * d / (g * h) d = β g * d / g d * (β h * d / h d) * c g h
    rw [e1, rootFix hmu hg (hpw h hh)]

end FramedDeformation.LpCsFin
end
end
section

open CharactersWithLocalConditions

noncomputable section
namespace FramedDeformation.LpCsInd

lemma minFacPow {p n : ℕ} (hp : p.Prime) : (p ^ (n + 1)).minFac = p := by
  have h1 : p ^ (n + 1) ≠ 1 := by
    exact (Nat.one_lt_pow (Nat.succ_ne_zero n) hp.one_lt).ne'
  exact (Nat.prime_dvd_prime_iff_eq (Nat.minFac_prime h1) hp).1
    ((Nat.minFac_prime h1).dvd_of_dvd_pow (Nat.minFac_dvd _))

def toG {Γ : Type} [Group Γ] (A : Subgroup G) (φ : A →* Γ) (S : Subgroup Γ) : Subgroup G :=
  (S.comap φ).map A.subtype

lemma nextStep {Γ : Type} [Group Γ] [Finite Γ] {p : ℕ} (hp : p.Prime) (hpg : IsPGroup p Γ)
    (S : Subgroup Γ) (hS : S ≠ ⊤) :
    ∃ S' : Subgroup Γ, S ≤ S' ∧ (S.subgroupOf S').Normal ∧ S.relIndex S' = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 (hpg.to_subgroup S)
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.1 hpg
  have hlt : k < m := by
    by_contra h
    apply hS
    apply Subgroup.eq_top_of_card_eq
    rw [hk, hm]
    have h1 : p ^ m ∣ p ^ k := Nat.pow_dvd_pow p (by omega)
    have h2 : Nat.card S ∣ Nat.card Γ := Subgroup.card_subgroup_dvd_card S
    rw [hk, hm] at h2
    exact Nat.dvd_antisymm h2 h1
  obtain ⟨S', hc, hle⟩ := Sylow.exists_subgroup_card_pow_succ (p := p) (n := k)
    (by rw [hm]; exact Nat.pow_dvd_pow p hlt) hk
  have hidx : S.relIndex S' = p := by
    have e1 := Subgroup.relIndex_mul_index hle
    have e2 := S.card_mul_index
    have e3 := S'.card_mul_index
    rw [← e1, hk] at e2
    rw [hc] at e3
    have hi : S'.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have hpk : 0 < p ^ k := pow_pos hp.pos k
    have : p ^ k * S.relIndex S' * S'.index = p ^ k * p * S'.index := by
      rw [mul_assoc, e2, pow_succ] at *
      rw [e3]
    have h4 := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hi) this
    exact Nat.eq_of_mul_eq_mul_left hpk h4
  refine ⟨S', hle, ?_, hidx⟩
  apply Subgroup.normal_of_index_eq_minFac_card
  show S.relIndex S' = _
  rw [hidx, hc, minFacPow hp]

theorem normalSeriesInduction_holds : FramedDeformation.LpCsSt.NormalSeriesInduction := by
  intro p Γ _ _ A φ Q hp hpg hB hstep
  set ψ := φ.rangeRestrict
  have hsurj : Function.Surjective ψ := φ.rangeRestrict_surjective
  have hker : ψ.ker = φ.ker := φ.ker_rangeRestrict
  have hpg' : IsPGroup p φ.range := hpg.to_subgroup _
  have key : ∀ i, ∀ S : Subgroup φ.range, S.index = i → Q (toG A ψ S) → Q A := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
    intro S hi hQ
    by_cases hS : S = ⊤
    · subst hS
      have e : toG A ψ ⊤ = A := by ext x; simp [toG]
      rwa [e] at hQ
    · obtain ⟨S', hle, hnor, hidx⟩ := nextStep hp hpg' S hS
      have hQ' : Q (toG A ψ S') := by
        refine hstep _ _ ?_ (Subgroup.map_mono (Subgroup.comap_mono hle)) (Subgroup.map_subtype_le _) ?_ ?_ hQ
        · refine Subgroup.map_mono fun x hx => ?_
          have e : ψ x = 1 := by rw [← MonoidHom.mem_ker, hker]; exact hx
          rw [Subgroup.mem_comap, e]
          exact one_mem _
        · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
          refine ⟨a * b * a⁻¹, ?_, by simp⟩
          have ha : ψ a ∈ S' := ha
          have hb : ψ b ∈ S := hb
          show ψ (a * b * a⁻¹) ∈ S
          rw [map_mul, map_mul, map_inv]
          have := hnor.conj_mem ⟨ψ b, hle hb⟩ (Subgroup.mem_subgroupOf.2 hb) ⟨ψ a, ha⟩
          simpa [Subgroup.mem_subgroupOf] using this
        · unfold toG
          rw [Subgroup.relIndex_map_map_of_injective _ _ A.subtype_injective, Subgroup.relIndex_comap,
            Subgroup.map_comap_eq_self_of_surjective hsurj, hidx]
      refine ih S'.index ?_ S' rfl hQ'
      have e := Subgroup.relIndex_mul_index hle
      rw [hidx] at e
      have h0 : S'.index ≠ 0 := Subgroup.index_ne_zero_of_finite
      rw [← hi, ← e]
      have := hp.two_le
      have : 0 < S'.index := Nat.pos_of_ne_zero h0
      nlinarith
  apply key _ ⊥ rfl
  have e : toG A ψ ⊥ = φ.ker.map A.subtype := by
    unfold toG
    rw [MonoidHom.comap_bot, hker]
  rwa [e]

end FramedDeformation.LpCsInd
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation.LpCsSt

noncomputable section
namespace FramedDeformation.LpCsA

lemma fixOf {K : Fld} {g : G} (hg : g ∈ Gal K) {x : Qb} (hx : x ∈ K) : g x = x :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x hx

lemma galLe {K L : Fld} (h : K ≤ L) : Gal L ≤ Gal K := fun g hg =>
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => fixOf hg (h hx)

lemma galSup {K N : Fld} {g : G} (hg : g ∈ Gal (K ⊔ N)) : g ∈ Gal K ∧ g ∈ Gal N :=
  ⟨galLe le_sup_left hg, galLe le_sup_right hg⟩

lemma mul_identity_of_three_relations {F : Type} [Field F] {a1 a2 b1 b2 b3 d1 d2 d3 e1 e2 : F}
    (A : a1 * a2 = d1 * b2) (B : b1 * b2 = d2 * b3) (C : e1 * e2 = d3 * b3) :
    a1 * a2 * b1 * d3 = e2 * e1 * d1 * d2 := by
  linear_combination (b1 * d3) * A + (d1 * d3) * B - (d1 * d2) * C

lemma cNe {p : ℕ} {K : Fld} {c : G → G → Qb} (hp : p.Prime) (hc : FramedDeformation.LpCsSt.Coc p K c) {g h : G}
    (hg : g ∈ Gal K) (hh : h ∈ Gal K) : c g h ≠ 0 := by
  intro e
  have := hc.pw g hg h hh
  rw [e, zero_pow hp.ne_zero] at this
  exact zero_ne_one this

lemma conjMap (s k : G) (x : Qb) : s ((s⁻¹ * k * s) x) = k (s x) := by
  rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, show s * (s⁻¹ * k * s) = k * s by group]

theorem stA_holds : StA := by
  intro p K K0 K1 c β s S h2 hβ hs
  obtain ⟨hne, hsm, hco⟩ := hβ
  have hc := S.isTwoCocycle₂
  have h10 : Gal K1 ≤ Gal K0 := galLe S.gal.1
  have h0K : Gal K0 ≤ Gal K := galLe S.le
  have h1K : Gal K1 ≤ Gal K := h10.trans h0K
  have hsK : s ∈ Gal K := h0K hs
  have hcj : ∀ k ∈ Gal K1, s⁻¹ * k * s ∈ Gal K1 := fun k hk => by
    have := S.gal.2 s⁻¹ (inv_mem hs) k hk
    rwa [inv_inv] at this
  have cn : ∀ {g h : G}, g ∈ Gal K → h ∈ Gal K → c g h ≠ 0 := fun hg hh => cNe S.prime hc hg hh
  set r : G → Qb := fun k => s (β (s⁻¹ * k * s)) * c s (s⁻¹ * k * s) / (c k s * β k) with hr
  have hr0 : ∀ k ∈ Gal K1, r k ≠ 0 := fun k hk =>
    div_ne_zero (mul_ne_zero ((map_ne_zero s).2 (hne _ (hcj k hk))) (cn hsK (h1K (hcj k hk))))
      (mul_ne_zero (cn (h1K hk) hsK) (hne k hk))
  have hrc : ∀ k ∈ Gal K1, ∀ l ∈ Gal K1, r (k * l) = r k * k (r l) := by
    intro k hk l hl
    have hk' := hcj k hk
    have hl' := hcj l hl
    have e1 : s⁻¹ * (k * l) * s = (s⁻¹ * k * s) * (s⁻¹ * l * s) := by group
    have f1 : s (c (s⁻¹ * k * s) (s⁻¹ * l * s)) = c (s⁻¹ * k * s) (s⁻¹ * l * s) :=
      hc.fix s hsK _ (h1K hk') _ (h1K hl')
    have f2 : k (c s (s⁻¹ * l * s)) = c s (s⁻¹ * l * s) := hc.fix k (h1K hk) _ hsK _ (h1K hl')
    have f3 : k (c l s) = c l s := hc.fix k (h1K hk) _ (h1K hl) _ hsK
    simp only [hr]
    rw [e1, hco _ hk' _ hl', hco k hk l hl]
    simp only [map_mul, map_div₀, conjMap, f1, f2, f3]
    have A := hc.twoCocycle₂ s hsK _ (h1K hk') _ (h1K hl')
    have B := hc.twoCocycle₂ k (h1K hk) s hsK _ (h1K hl')
    have C := hc.twoCocycle₂ k (h1K hk) l (h1K hl) s hsK
    rw [show s * (s⁻¹ * k * s) = k * s by group] at A
    rw [show s * (s⁻¹ * l * s) = l * s by group] at B
    have key := mul_identity_of_three_relations A.symm B C
    have n1 : c (k * l) s * (β k * k (β l) * c k l) ≠ 0 :=
      mul_ne_zero (cn (h1K (mul_mem hk hl)) hsK)
        (mul_ne_zero (mul_ne_zero (hne k hk) ((map_ne_zero k).2 (hne l hl))) (cn (h1K hk) (h1K hl)))
    have n2 : c k s * β k * (c l s * k (β l)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (cn (h1K hk) hsK) (hne k hk))
        (mul_ne_zero (cn (h1K hl) hsK) ((map_ne_zero k).2 (hne l hl)))
    rw [div_mul_div_comm, div_eq_div_iff n1 n2]
    linear_combination (s (β (s⁻¹ * k * s)) * k (s (β (s⁻¹ * l * s))) * β k * k (β l)) * key
  have hsmr : Sm (Gal K1) r := by
    obtain ⟨Nb, hNb, eb⟩ := id hsm
    obtain ⟨Nc, hNc, ec⟩ := hc.inv
    have hM2 : FiniteDimensional ℚ ((Nb ⊔ Nc).map (s : Qb →ₐ[ℚ] Qb)) :=
      LinearEquiv.finiteDimensional (IntermediateField.equivMap (Nb ⊔ Nc) (s : Qb →ₐ[ℚ] Qb)).toLinearEquiv
    refine ⟨(Nb ⊔ Nc) ⊔ (Nb ⊔ Nc).map (s : Qb →ₐ[ℚ] Qb), inferInstance, fun k hk hkN => ?_⟩
    obtain ⟨hkM, hkM2⟩ := galSup hkN
    obtain ⟨hkb, hkc⟩ := galSup hkM
    have hk'M : s⁻¹ * k * s ∈ Gal (Nb ⊔ Nc) := (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => by
      have hsx : s x ∈ (Nb ⊔ Nc).map (s : Qb →ₐ[ℚ] Qb) := ⟨x, hx, rfl⟩
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, fixOf hkM2 hsx]
      simp
    obtain ⟨hk'b, hk'c⟩ := galSup hk'M
    have hk' := hcj k hk
    have c1 := (ec s hsK 1 (one_mem _) (s⁻¹ * k * s) (Subgroup.mem_inf.2 ⟨h1K hk', hk'c⟩)).2.2.1
    rw [one_mul, hc.right s hsK] at c1
    have c2 := (ec 1 (one_mem _) s hsK k (Subgroup.mem_inf.2 ⟨h1K hk, hkc⟩)).2.1
    rw [mul_one, hc.left s hsK] at c2
    simp only [hr]
    rw [eb _ hk' hk'b, eb k hk hkb, map_one, c1, c2]
    simp
  obtain ⟨b, hb0, hb⟩ := h2 (Gal K1) r hr0 hrc hsmr
  refine ⟨β, b, ⟨hne, hsm, hco⟩, hb0, fun h hh => ?_⟩
  have hk := S.gal.2 s hs h hh
  have e := hb _ hk
  simp only [hr, show s⁻¹ * (s * h * s⁻¹) * s = h by group] at e
  rw [← e]
  have n3 : c (s * h * s⁻¹) s ≠ 0 := cn (h1K hk) hsK
  have n4 := hne _ hk
  field_simp

end FramedDeformation.LpCsA
end
end
section

open CharactersWithLocalConditions

noncomputable section
namespace FramedDeformation.LpCsC1

section
variable {p : ℕ} {H₀ H₁ : Subgroup G} {s : G}

abbrev SubgroupOfQuotient (H₀ H₁ : Subgroup G) : Type := H₀ ⧸ H₁.subgroupOf H₀

lemma normal_subgroupOf_of_conj_mem (hnor : ∀ x ∈ H₀, ∀ y ∈ H₁, x * y * x⁻¹ ∈ H₁) : (H₁.subgroupOf H₀).Normal :=
  ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    simpa using hnor g g.2 n hn⟩

lemma memIff (hs0 : s ∈ H₀) {g : G} (hg : g ∈ H₀) (j : ℕ) :
    (s ^ j)⁻¹ * g ∈ H₁ ↔ (QuotientGroup.mk (⟨s, hs0⟩ ^ j) : SubgroupOfQuotient H₀ H₁) = QuotientGroup.mk ⟨g, hg⟩ := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  simp

lemma card_subgroupOfQuotient_eq_relIndex (hidx : H₁.relIndex H₀ = p) : Nat.card (SubgroupOfQuotient H₀ H₁) = p := hidx

lemma orderOf_mk_eq_prime_of_notMem [(H₁.subgroupOf H₀).Normal] (hp : p.Prime) (hidx : H₁.relIndex H₀ = p) (hs0 : s ∈ H₀) (hs1 : s ∉ H₁) :
    orderOf (QuotientGroup.mk ⟨s, hs0⟩ : SubgroupOfQuotient H₀ H₁) = p := by
  have hd : orderOf (QuotientGroup.mk ⟨s, hs0⟩ : SubgroupOfQuotient H₀ H₁) ∣ p := by
    have h1 := orderOf_dvd_natCard (QuotientGroup.mk ⟨s, hs0⟩ : SubgroupOfQuotient H₀ H₁)
    rwa [card_subgroupOfQuotient_eq_relIndex hidx] at h1
  rcases hp.eq_one_or_self_of_dvd _ hd with h | h
  · exfalso
    rw [orderOf_eq_one_iff, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at h
    exact hs1 h
  · exact h

lemma mk_pow_subgroupOfQuotient [(H₁.subgroupOf H₀).Normal] (hs0 : s ∈ H₀) (k : ℕ) :
    (QuotientGroup.mk ⟨s, hs0⟩ : SubgroupOfQuotient H₀ H₁) ^ k = QuotientGroup.mk (⟨s, hs0⟩ ^ k) := rfl

lemma grpId {M : Type} [Group M] (A B C D a b : M) (h : A * B = C * D) :
    D * (B⁻¹ * (A⁻¹ * a) * B * (B⁻¹ * b)) = C⁻¹ * (a * b) := by
  rw [show D = C⁻¹ * (A * B) by rw [h]; group]
  group

lemma pow_mem_of_relIndex_prime (hp : p.Prime) (hnor : ∀ x ∈ H₀, ∀ y ∈ H₁, x * y * x⁻¹ ∈ H₁) (hidx : H₁.relIndex H₀ = p)
    (hs0 : s ∈ H₀) (hs1 : s ∉ H₁) : s ^ p ∈ H₁ := by
  haveI := normal_subgroupOf_of_conj_mem hnor
  have hox := orderOf_mk_eq_prime_of_notMem hp hidx hs0 hs1
  have e : (QuotientGroup.mk ⟨s ^ p, pow_mem hs0 p⟩ : SubgroupOfQuotient H₀ H₁) = 1 := by
    rw [← hox, ← pow_orderOf_eq_one (QuotientGroup.mk ⟨s, hs0⟩ : SubgroupOfQuotient H₀ H₁), mk_pow_subgroupOfQuotient, hox]
    congr 1
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at e
  exact e

end

theorem extHom {Q : Type} [Group Q] {p : ℕ} {H₀ H₁ : Subgroup G} {s : G} (hp : p.Prime) (hle : H₁ ≤ H₀)
    (hnor : ∀ x ∈ H₀, ∀ y ∈ H₁, x * y * x⁻¹ ∈ H₁) (hidx : H₁.relIndex H₀ = p) (hs0 : s ∈ H₀)
    (hs1 : s ∉ H₁) (T : G → Q) (hT : ∀ a ∈ H₁, ∀ b ∈ H₁, T (a * b) = T a * T b) (S : Q)
    (hST : ∀ h ∈ H₁, S * T h = T (s * h * s⁻¹) * S) (hSp : S ^ p = T (s ^ p)) :
    ∃ T' : G → Q, (∀ a ∈ H₀, ∀ b ∈ H₀, T' (a * b) = T' a * T' b) ∧ (∀ h ∈ H₁, T' h = T h) ∧
      ∀ g ∈ H₀, ∃ j : ℕ, ∃ h ∈ H₁, g = s ^ j * h ∧ T' g = S ^ j * T h := by
  classical
  haveI := normal_subgroupOf_of_conj_mem hnor
  have hox := orderOf_mk_eq_prime_of_notMem hp hidx hs0 hs1
  have hmem : ∀ g (hg : g ∈ H₀) (j : ℕ), (s ^ j)⁻¹ * g ∈ H₁ ↔
      (QuotientGroup.mk ⟨s, hs0⟩ : SubgroupOfQuotient H₀ H₁) ^ j = QuotientGroup.mk ⟨g, hg⟩ := fun g hg j => by
    rw [mk_pow_subgroupOfQuotient]; exact memIff hs0 hg j
  have hex : ∀ g ∈ H₀, ∃ j, j < p ∧ (s ^ j)⁻¹ * g ∈ H₁ := by
    intro g hg
    have hfin : Finite (SubgroupOfQuotient H₀ H₁) := Nat.finite_of_card_ne_zero (by rw [card_subgroupOfQuotient_eq_relIndex hidx]; exact hp.ne_zero)
    have htop : Subgroup.zpowers (QuotientGroup.mk ⟨s, hs0⟩ : SubgroupOfQuotient H₀ H₁) = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_zpowers, hox, card_subgroupOfQuotient_eq_relIndex hidx]
    have hz : (QuotientGroup.mk ⟨g, hg⟩ : SubgroupOfQuotient H₀ H₁) ∈ Subgroup.zpowers (QuotientGroup.mk ⟨s, hs0⟩) := by
      rw [htop]; exact Subgroup.mem_top _
    obtain ⟨n, hn⟩ := (mem_powers_iff_mem_zpowers).2 hz
    refine ⟨n % p, Nat.mod_lt _ hp.pos, (hmem g hg _).2 ?_⟩
    rw [← hox, pow_mod_orderOf]
    exact hn
  have hone : T 1 = 1 := by
    have e := hT 1 (one_mem _) 1 (one_mem _)
    simp only [mul_one] at e
    simpa using e.symm
  have hcj : ∀ (n : ℕ), ∀ y ∈ H₁, (s ^ n)⁻¹ * y * s ^ n ∈ H₁ := fun n y hy => by
    have := hnor _ (inv_mem (pow_mem hs0 n)) y hy
    rwa [inv_inv] at this
  have L1 : ∀ n : ℕ, ∀ y ∈ H₁, T y * S ^ n = S ^ n * T ((s ^ n)⁻¹ * y * s ^ n) := by
    intro n
    induction n with
    | zero => intro y hy; simp
    | succ n ih =>
      intro y hy
      have hy' := hcj n y hy
      have e := hST (s⁻¹ * ((s ^ n)⁻¹ * y * s ^ n) * s) (by simpa using hcj 1 _ hy')
      rw [show s * (s⁻¹ * ((s ^ n)⁻¹ * y * s ^ n) * s) * s⁻¹ = (s ^ n)⁻¹ * y * s ^ n by group] at e
      rw [pow_succ, ← mul_assoc, ih y hy, mul_assoc, ← e, ← mul_assoc]
      congr 2
  have hspm : ∀ m : ℕ, s ^ (p * m) ∈ H₁ := by
    have h1 : s ^ p ∈ H₁ := by
      have e : (QuotientGroup.mk ⟨s ^ p, pow_mem hs0 p⟩ : SubgroupOfQuotient H₀ H₁) = 1 := by
        rw [← hox, ← pow_orderOf_eq_one (QuotientGroup.mk ⟨s, hs0⟩ : SubgroupOfQuotient H₀ H₁), mk_pow_subgroupOfQuotient, hox]
        congr 1
      have := (hmem (s ^ p) (pow_mem hs0 p) 0).2 (by rw [pow_zero, e])
      simpa using this
    intro m
    rw [pow_mul]
    exact pow_mem h1 m
  have L2 : ∀ m : ℕ, S ^ (p * m) = T (s ^ (p * m)) := by
    intro m
    induction m with
    | zero => simp [hone]
    | succ m ih =>
      rw [Nat.mul_succ, pow_add, pow_add, ih, hSp, hT _ (hspm m) _ (by simpa using hspm 1)]
  let J : G → ℕ := fun g => if hg : g ∈ H₀ then Nat.find (hex g hg) else 0
  have hJ : ∀ g (hg : g ∈ H₀), J g < p ∧ (s ^ J g)⁻¹ * g ∈ H₁ := by
    intro g hg
    simp only [J, dif_pos hg]
    exact Nat.find_spec (hex g hg)
  have hJ1 : ∀ h ∈ H₁, J h = 0 := by
    intro h hh
    simp only [J, dif_pos (hle hh)]
    exact (Nat.find_eq_zero _).2 ⟨hp.pos, by simpa using hh⟩
  refine ⟨fun g => S ^ J g * T ((s ^ J g)⁻¹ * g), fun a ha b hb => ?_, fun h hh => ?_,
    fun g hg => ⟨J g, (s ^ J g)⁻¹ * g, (hJ g hg).2, by group, rfl⟩⟩
  · obtain ⟨hja, hua⟩ := hJ a ha
    obtain ⟨hjb, hub⟩ := hJ b hb
    obtain ⟨hjab, huab⟩ := hJ (a * b) (mul_mem ha hb)
    have hq : (QuotientGroup.mk ⟨s, hs0⟩ : SubgroupOfQuotient H₀ H₁) ^ J (a * b) =
        (QuotientGroup.mk ⟨s, hs0⟩ : SubgroupOfQuotient H₀ H₁) ^ (J a + J b) := by
      rw [(hmem _ (mul_mem ha hb) _).1 huab, pow_add, (hmem a ha _).1 hua, (hmem b hb _).1 hub]
      rfl
    have hmod := (pow_eq_pow_iff_modEq).1 hq
    rw [hox] at hmod
    have hmod' : (J a + J b) % p = J (a * b) := by
      rw [← Nat.mod_eq_of_lt hjab]
      exact hmod.symm
    have hm : J a + J b = J (a * b) + p * ((J a + J b) / p) := by
      have := Nat.mod_add_div (J a + J b) p
      rw [hmod'] at this
      omega
    have hu' := hcj (J b) _ hua
    have hjk : s ^ J a * s ^ J b = s ^ J (a * b) * s ^ (p * ((J a + J b) / p)) := by
      rw [← pow_add, ← pow_add, ← hm]
    show S ^ J (a * b) * T ((s ^ J (a * b))⁻¹ * (a * b)) =
      S ^ J a * T ((s ^ J a)⁻¹ * a) * (S ^ J b * T ((s ^ J b)⁻¹ * b))
    symm
    calc S ^ J a * T ((s ^ J a)⁻¹ * a) * (S ^ J b * T ((s ^ J b)⁻¹ * b))
        = S ^ J a * (T ((s ^ J a)⁻¹ * a) * S ^ J b) * T ((s ^ J b)⁻¹ * b) := by simp only [mul_assoc]
      _ = S ^ J a * (S ^ J b * T ((s ^ J b)⁻¹ * ((s ^ J a)⁻¹ * a) * s ^ J b)) * T ((s ^ J b)⁻¹ * b) := by
          rw [L1 _ _ hua]
      _ = S ^ (J a + J b) * T ((s ^ J b)⁻¹ * ((s ^ J a)⁻¹ * a) * s ^ J b * ((s ^ J b)⁻¹ * b)) := by
          rw [hT _ hu' _ hub, pow_add]; simp only [mul_assoc]
      _ = S ^ J (a * b) * S ^ (p * ((J a + J b) / p)) *
          T ((s ^ J b)⁻¹ * ((s ^ J a)⁻¹ * a) * s ^ J b * ((s ^ J b)⁻¹ * b)) := by
          rw [← pow_add, ← hm]
      _ = S ^ J (a * b) * T (s ^ (p * ((J a + J b) / p)) *
          ((s ^ J b)⁻¹ * ((s ^ J a)⁻¹ * a) * s ^ J b * ((s ^ J b)⁻¹ * b))) := by
          rw [L2, mul_assoc, ← hT _ (hspm _) _ (mul_mem hu' hub)]
      _ = S ^ J (a * b) * T ((s ^ J (a * b))⁻¹ * (a * b)) := by
          rw [grpId _ _ _ _ a b hjk]
  · simp only [hJ1 h hh, pow_zero, inv_one, one_mul]

end FramedDeformation.LpCsC1
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.LpCsC2

structure CocycleExtension₃ (K : Fld) (c : G → G → Qb) : Type where
  z : Qbˣ
  g : Gal K

section
variable {K : Fld} {c : G → G → Qb}

def cu (c : G → G → Qb) (g h : G) : Qbˣ := if hh : c g h = 0 then 1 else Units.mk0 (c g h) hh
def act (g : G) (u : Qbˣ) : Qbˣ := Units.map (g : Qb →+* Qb).toMonoidHom u

lemma actCoe (g : G) (u : Qbˣ) : ((act g u : Qbˣ) : Qb) = g (u : Qb) := rfl

lemma coe_cocycleUnit {g h : G} (hh : c g h ≠ 0) : ((cu c g h : Qbˣ) : Qb) = c g h := by
  unfold cu; rw [dif_neg hh]; rfl

lemma cocyclePair_ext {x y : CocycleExtension₃ K c} (h1 : x.z = y.z) (h2 : x.g = y.g) : x = y := by
  cases x; cases y; simp only at h1 h2; rw [h1, h2]

instance : Mul (CocycleExtension₃ K c) := ⟨fun x y => ⟨x.z * act (x.g : G) y.z * cu c x.g y.g, x.g * y.g⟩⟩
instance : One (CocycleExtension₃ K c) := ⟨⟨1, 1⟩⟩
instance : Inv (CocycleExtension₃ K c) := ⟨fun x => ⟨(act ((x.g : G)⁻¹) x.z * cu c ((x.g : G)⁻¹) x.g)⁻¹, x.g⁻¹⟩⟩

lemma mulFst (x y : CocycleExtension₃ K c) : (x * y).z = x.z * act (x.g : G) y.z * cu c x.g y.g := rfl
lemma mulSnd (x y : CocycleExtension₃ K c) : (x * y).g = x.g * y.g := rfl
lemma oneFst : (1 : CocycleExtension₃ K c).z = 1 := rfl
lemma oneSnd : (1 : CocycleExtension₃ K c).g = 1 := rfl

def grp {p : ℕ} (hp : p.Prime) (hc : FramedDeformation.LpCsSt.Coc p K c) : Group (CocycleExtension₃ K c) := by
  have cne : ∀ g ∈ Gal K, ∀ h ∈ Gal K, c g h ≠ 0 := fun g hg h hh e => by
    have := hc.pw g hg h hh
    rw [e, zero_pow hp.ne_zero] at this
    exact zero_ne_one this
  refine Group.ofLeftAxioms (fun x y z => ?_) (fun x => ?_) (fun x => ?_)
  · apply cocyclePair_ext
    · apply Units.ext
      simp only [mulFst, mulSnd, Units.val_mul, actCoe, Subgroup.coe_mul, map_mul]
      rw [coe_cocycleUnit (cne _ x.g.2 _ y.g.2), coe_cocycleUnit (cne _ (mul_mem x.g.2 y.g.2) _ z.g.2),
        coe_cocycleUnit (cne _ y.g.2 _ z.g.2), coe_cocycleUnit (cne _ x.g.2 _ (mul_mem y.g.2 z.g.2)),
        hc.fix _ x.g.2 _ y.g.2 _ z.g.2, AlgEquiv.mul_apply]
      have e := hc.twoCocycle₂ _ x.g.2 _ y.g.2 _ z.g.2
      linear_combination ((x.z : Qb) * (x.g : G) (y.z : Qb) * (x.g : G) ((y.g : G) (z.z : Qb))) * e
    · simp only [mulSnd, mul_assoc]
  · apply cocyclePair_ext
    · apply Units.ext
      simp only [mulFst, oneFst, oneSnd, Units.val_mul, actCoe, OneMemClass.coe_one, one_mul]
      rw [coe_cocycleUnit (cne _ (one_mem _) _ x.g.2), hc.left _ x.g.2]
      simp
    · simp only [mulSnd, oneSnd, one_mul]
  · apply cocyclePair_ext
    · show (act ((x.g : G)⁻¹) x.z * cu c ((x.g : G)⁻¹) x.g)⁻¹ * act ((x.g⁻¹ : Gal K) : G) x.z *
        cu c ((x.g⁻¹ : Gal K) : G) x.g = 1
      simp only [InvMemClass.coe_inv, mul_assoc, inv_mul_cancel]
    · show x.g⁻¹ * x.g = 1
      exact inv_mul_cancel _

end

end FramedDeformation.LpCsC2
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation.LpCsSt FramedDeformation.LpCsC1 FramedDeformation.LpCsC2

noncomputable section
namespace FramedDeformation.LpCsC3

lemma fixOf {K : Fld} {g : G} (hg : g ∈ Gal K) {x : Qb} (hx : x ∈ K) : g x = x :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x hx

lemma galLe {K L : Fld} (h : K ≤ L) : Gal L ≤ Gal K := fun g hg =>
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => fixOf hg (h hx)

lemma galSup {K N : Fld} {g : G} (hg : g ∈ Gal (K ⊔ N)) : g ∈ Gal K ∧ g ∈ Gal N :=
  ⟨galLe le_sup_left hg, galLe le_sup_right hg⟩

theorem stC_holds : StC := by
  classical
  intro p K K0 K1 c β s σ S hβ hs0 hs1 hN hpw
  obtain ⟨hne, hsm, hco⟩ := hβ
  have hc := S.isTwoCocycle₂
  letI := grp S.prime hc
  have cne : ∀ g ∈ Gal K, ∀ h ∈ Gal K, c g h ≠ 0 := fun g hg h hh e => by
    have := hc.pw g hg h hh
    rw [e, zero_pow S.prime.ne_zero] at this
    exact zero_ne_one this
  have h10 : Gal K1 ≤ Gal K0 := galLe S.gal.1
  have h0K : Gal K0 ≤ Gal K := galLe S.le
  have h1K : Gal K1 ≤ Gal K := h10.trans h0K
  have hsK : s ∈ Gal K := h0K hs0
  let mkP : Qbˣ → Gal K → CocycleExtension₃ K c := fun z g => ⟨z, g⟩
  have mk1 : ∀ z g, (mkP z g).z = z := fun _ _ => rfl
  have mk2 : ∀ z g, (mkP z g).g = g := fun _ _ => rfl
  have mF : ∀ x y : CocycleExtension₃ K c, (x * y).z = x.z * FramedDeformation.LpCsC2.act (x.g : G) y.z * FramedDeformation.LpCsC2.cu c x.g y.g :=
    fun _ _ => rfl
  have mS : ∀ x y : CocycleExtension₃ K c, (x * y).g = x.g * y.g := fun _ _ => rfl
  have pF : ∀ x y : CocycleExtension₃ K c, x.z = y.z → x.g = y.g → x = y := fun x y h1 h2 => cocyclePair_ext h1 h2
  let T : G → CocycleExtension₃ K c := fun g =>
    if hg : g ∈ Gal K ∧ β g ≠ 0 then mkP (Units.mk0 (β g) hg.2) ⟨g, hg.1⟩ else 1
  have hTv : ∀ g (hg : g ∈ Gal K1), T g = mkP (Units.mk0 (β g) (hne g hg)) ⟨g, h1K hg⟩ := by
    intro g hg
    simp only [T]
    rw [dif_pos (And.intro (h1K hg) (hne g hg))]
  have hT : ∀ a ∈ Gal K1, ∀ b ∈ Gal K1, T (a * b) = T a * T b := by
    intro a ha b hb
    rw [hTv _ (mul_mem ha hb), hTv a ha, hTv b hb]
    apply pF
    · apply Units.ext
      rw [mF]
      simp only [mk1, mk2, Units.val_mul, Units.val_mk0, actCoe]
      rw [coe_cocycleUnit (cne _ (h1K ha) _ (h1K hb))]
      exact hco a ha b hb
    · rfl
  let Sx : CocycleExtension₃ K c := mkP (Units.mk0 σ hN.1) ⟨s, hsK⟩
  have hST : ∀ h ∈ Gal K1, Sx * T h = T (s * h * s⁻¹) * Sx := by
    intro h hh
    have hk := S.gal.2 s hs0 h hh
    rw [hTv h hh, hTv _ hk]
    apply pF
    · apply Units.ext
      simp only [mF, mk1, mk2, Sx, Units.val_mul, Units.val_mk0, actCoe]
      rw [coe_cocycleUnit (cne _ hsK _ (h1K hh)), coe_cocycleUnit (cne _ (h1K hk) _ hsK)]
      exact hN.2 h hh
    · apply Subtype.ext
      simp only [mS, mk2, Sx, Subgroup.coe_mul]
      group
  have hpow : ∀ j : ℕ, ((Sx ^ j).z : Qb) = pwz c s σ j ∧ ((Sx ^ j).g : G) = s ^ j := by
    intro j
    induction j with
    | zero => rw [pow_zero]; exact ⟨rfl, rfl⟩
    | succ j ih =>
      rw [pow_succ]
      constructor
      · show (((Sx ^ j).z * FramedDeformation.LpCsC2.act ((Sx ^ j).g : G) Sx.z * FramedDeformation.LpCsC2.cu c (Sx ^ j).g Sx.g : Qbˣ) : Qb) = _
        simp only [Units.val_mul, actCoe]
        rw [ih.1, ih.2, coe_cocycleUnit (cne _ (pow_mem hsK j) _ hsK)]
        rfl
      · show (((Sx ^ j).g * Sx.g : Gal K) : G) = _
        rw [Subgroup.coe_mul, ih.2, pow_succ]
  have hsp1 : s ^ p ∈ Gal K1 := pow_mem_of_relIndex_prime S.prime S.gal.2 S.idx hs0 hs1
  have hSp : Sx ^ p = T (s ^ p) := by
    rw [hTv _ hsp1]
    apply pF
    · apply Units.ext
      rw [(hpow p).1, hpw, mk1, Units.val_mk0]
    · apply Subtype.ext
      rw [(hpow p).2, mk2]
  obtain ⟨T', hT'h, hT'1, hT'f⟩ := extHom S.prime h10 S.gal.2 S.idx hs0 hs1 T hT Sx hST hSp
  have hsnd : ∀ g ∈ Gal K0, ((T' g).g : G) = g := by
    intro g hg
    obtain ⟨j, h, hh, hgj, e⟩ := hT'f g hg
    rw [e]
    show (((Sx ^ j).g * (T h).g : Gal K) : G) = g
    rw [Subgroup.coe_mul, (hpow j).2, hTv h hh, mk2, hgj]
  refine ⟨fun g => ((T' g).z : Qb), fun g _ => Units.ne_zero _, ?_, fun g hg h hh => ?_⟩
  · obtain ⟨N, hN', e⟩ := hsm
    have := S.fd
    refine ⟨N ⊔ K1, inferInstance, fun g hg hgN => ?_⟩
    obtain ⟨h1, h2⟩ := galSup hgN
    show ((T' g).z : Qb) = 1
    rw [hT'1 g h2, hTv g h2, mk1, Units.val_mk0]
    exact e g h2 h1
  · show ((T' (g * h)).z : Qb) = (T' g).z * g ((T' h).z : Qb) * c g h
    rw [hT'h g hg h hh]
    show (((T' g).z * FramedDeformation.LpCsC2.act ((T' g).g : G) (T' h).z * FramedDeformation.LpCsC2.cu c (T' g).g (T' h).g : Qbˣ) : Qb) = _
    rw [Units.val_mul, Units.val_mul, actCoe, hsnd g hg, hsnd h hh,
      coe_cocycleUnit (cne _ (h0K hg) _ (h0K hh))]

end FramedDeformation.LpCsC3
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation.LpCsSt

noncomputable section
namespace FramedDeformation.CocycleExtensionGroup

abbrev GaloisPairs (K : Fld) : Type := {x : Qb × G // x.2 ∈ Gal K}

variable {p : ℕ} {K : Fld} {c : G → G → Qb}

def crossedProductMul (c : G → G → Qb) (x y : GaloisPairs K) : GaloisPairs K :=
  ⟨(x.1.1 * x.1.2 y.1.1 * c x.1.2 y.1.2, x.1.2 * y.1.2), mul_mem x.2 y.2⟩

lemma crossedProductMul_assoc (hc : FramedDeformation.LpCsSt.Coc p K c) (x y z : GaloisPairs K) :
    crossedProductMul c (crossedProductMul c x y) z = crossedProductMul c x (crossedProductMul c y z) := by
  obtain ⟨⟨a, g⟩, hg⟩ := x
  obtain ⟨⟨b, h⟩, hh⟩ := y
  obtain ⟨⟨e, k⟩, hk⟩ := z
  simp only [crossedProductMul, Subtype.mk.injEq, Prod.mk.injEq]
  refine ⟨?_, mul_assoc _ _ _⟩
  have h1 := hc.twoCocycle₂ _ hg _ hh _ hk
  have h2 := hc.fix _ hg _ hh _ hk
  simp only [map_mul, AlgEquiv.mul_apply, h2]
  calc a * g b * c g h * g (h e) * c (g * h) k
      = a * g b * g (h e) * (c g h * c (g * h) k) := by ring
    _ = _ := by rw [h1]; ring

def mon (hc : FramedDeformation.LpCsSt.Coc p K c) : Monoid (GaloisPairs K) where
  mul := crossedProductMul c
  one := ⟨(1, 1), one_mem _⟩
  mul_assoc := crossedProductMul_assoc hc
  one_mul x := by
    obtain ⟨⟨a, g⟩, hg⟩ := x
    show crossedProductMul c ⟨(1, 1), one_mem _⟩ _ = _
    simp [crossedProductMul, hc.left _ hg]
  mul_one x := by
    obtain ⟨⟨a, g⟩, hg⟩ := x
    show crossedProductMul c _ ⟨(1, 1), one_mem _⟩ = _
    simp [crossedProductMul, hc.right _ hg]

def mk (K : Fld) (z : Qb) (g : G) : GaloisPairs K := if hg : g ∈ Gal K then ⟨(z, g), hg⟩ else ⟨(1, 1), one_mem _⟩

lemma mk_val {z : Qb} {g : G} (hg : g ∈ Gal K) : (mk K z g).1 = (z, g) := by
  simp [mk, hg]

lemma ext_mk (x : GaloisPairs K) : x = mk K x.1.1 x.1.2 := by
  apply Subtype.ext; rw [mk_val x.2]

lemma mk_mul (hc : FramedDeformation.LpCsSt.Coc p K c) {z w : Qb} {g h : G} (hg : g ∈ Gal K) (hh : h ∈ Gal K) :
    letI := mon hc; mk K z g * mk K w h =
      mk K (z * g w * c g h) (g * h) := by
  apply Subtype.ext
  rw [mk_val (mul_mem hg hh)]
  show (_, _) = _
  rw [mk_val hg, mk_val hh]

lemma mk_one (hc : FramedDeformation.LpCsSt.Coc p K c) : letI := mon hc; (1 : GaloisPairs K) = mk K 1 1 := by
  apply Subtype.ext; rw [mk_val (one_mem _)]; rfl

lemma mk_inj {z w : Qb} {g h : G} (hg : g ∈ Gal K) (hh : h ∈ Gal K) (e : mk K z g = mk K w h) :
    z = w ∧ g = h := by
  have := congrArg Subtype.val e
  rw [mk_val hg, mk_val hh] at this
  exact Prod.mk.inj this

lemma mk_pow (hc : FramedDeformation.LpCsSt.Coc p K c) {z : Qb} {g : G} (hg : g ∈ Gal K) (j : ℕ) :
    letI := mon hc; mk K z g ^ j = mk K (pwz c g z j) (g ^ j) := by
  letI := mon hc
  induction j with
  | zero => rw [pow_zero, mk_one hc]; rfl
  | succ j ih =>
    rw [pow_succ, ih, mk_mul hc (pow_mem hg j) hg, pow_succ]; rfl

end FramedDeformation.CocycleExtensionGroup
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation.LpCsSt FramedDeformation.CocycleExtensionGroup

noncomputable section
namespace FramedDeformation.CocycleExtensionScalars

variable {p : ℕ} {K : Fld} {c : G → G → Qb}

lemma scal_comm (hc : FramedDeformation.LpCsSt.Coc p K c) {z w : Qb} {g : G} (hg : g ∈ Gal K) :
    letI := mon hc; mk K z g * mk K w 1 = mk K (g w) 1 * mk K z g := by
  letI := mon hc
  rw [mk_mul hc hg (one_mem _), mk_mul hc (one_mem _) hg, hc.right _ hg, hc.left _ hg]
  simp [mul_comm]

lemma scal_mul (hc : FramedDeformation.LpCsSt.Coc p K c) {z w : Qb} {g : G} (hg : g ∈ Gal K) :
    letI := mon hc; mk K w 1 * mk K z g = mk K (w * z) g := by
  letI := mon hc
  rw [mk_mul hc (one_mem _) hg, hc.left _ hg]
  simp

lemma scal_pow (hc : FramedDeformation.LpCsSt.Coc p K c) {z w : Qb} {g : G} (hg : g ∈ Gal K) (j : ℕ) :
    letI := mon hc; (mk K w 1 * mk K z g) ^ j = mk K (∏ i ∈ Finset.range j, (g ^ i) w) 1 * mk K z g ^ j := by
  letI := mon hc
  induction j with
  | zero => rw [pow_zero, pow_zero, Finset.prod_range_zero, ← mk_one hc, one_mul]
  | succ j ih =>
    rw [pow_succ, ih, pow_succ, mk_pow hc hg, mul_assoc, ← mul_assoc (mk K _ (g ^ j)),
      scal_comm hc (pow_mem hg j), ← mul_assoc, ← mul_assoc, scal_mul hc (one_mem _),
      Finset.prod_range_succ, mul_assoc]

variable {H : Subgroup G} {β : G → Qb}

lemma t_mul (hc : FramedDeformation.LpCsSt.Coc p K c) (hH : H ≤ Gal K) (hβ : IsCocycleSplitting c H β) {g h : G} (hg : g ∈ H)
    (hh : h ∈ H) : letI := mon hc; mk K (β g) g * mk K (β h) h = mk K (β (g * h)) (g * h) := by
  rw [mk_mul hc (hH hg) (hH hh), hβ.2.2 g hg h hh]

lemma t_pow (hc : FramedDeformation.LpCsSt.Coc p K c) (hH : H ≤ Gal K) (hβ : IsCocycleSplitting c H β) {g : G} (hg : g ∈ H)
    (j : ℕ) : letI := mon hc; mk K (β g) g ^ j = mk K (β (g ^ j)) (g ^ j) := by
  letI := mon hc
  induction j with
  | zero =>
    have e := hβ.2.2 1 (one_mem _) 1 (one_mem _)
    rw [hc.left _ (one_mem _)] at e
    simp only [mul_one, map_one] at e
    have h1 : β 1 = 1 := by
      have hne := hβ.1 1 (one_mem _)
      have : β 1 * β 1 = β 1 * 1 := by rw [mul_one]; exact e.symm
      exact mul_left_cancel₀ hne this
    rw [pow_zero, pow_zero, h1, mk_one hc]
  | succ j ih => rw [pow_succ, ih, t_mul hc hH hβ (pow_mem hg j) hg, pow_succ]

lemma nz_mul (hc : FramedDeformation.LpCsSt.Coc p K c) (hH : H ≤ Gal K) {s : G} {σ : Qb} (hs : s ∈ Gal K)
    (hz : NormalisesSplitting c H β s σ) {h : G} (hh : h ∈ H) :
    letI := mon hc; mk K σ s * mk K (β h) h = mk K (β (s * h * s⁻¹)) (s * h * s⁻¹) * mk K σ s := by
  have hu : s * h * s⁻¹ ∈ Gal K := mul_mem (mul_mem hs (hH hh)) (inv_mem hs)
  rw [mk_mul hc hs (hH hh), mk_mul hc hu hs, hz.2 h hh]
  congr 1; group

lemma conj_mem {s : G} (hN : ∀ g ∈ H, s⁻¹ * g * s ∈ H) {h : G} (hh : h ∈ H) (m : ℕ) :
    (s ^ m)⁻¹ * h * s ^ m ∈ H := by
  induction m with
  | zero => simpa using hh
  | succ m ih =>
    have e : (s ^ (m + 1))⁻¹ * h * s ^ (m + 1) = s⁻¹ * ((s ^ m)⁻¹ * h * s ^ m) * s := by
      rw [pow_succ]; group
    rw [e]; exact hN _ ih

lemma t_pow_of_coc_of_nz (hc : FramedDeformation.LpCsSt.Coc p K c) (hH : H ≤ Gal K) {s : G} {σ : Qb} (hs : s ∈ Gal K)
    (hz : NormalisesSplitting c H β s σ) (hN : ∀ g ∈ H, s⁻¹ * g * s ∈ H) {h : G} (hh : h ∈ H) (m : ℕ) :
    letI := mon hc; mk K (β h) h * mk K σ s ^ m =
      mk K σ s ^ m * mk K (β ((s ^ m)⁻¹ * h * s ^ m)) ((s ^ m)⁻¹ * h * s ^ m) := by
  letI := mon hc
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := conj_mem hN hh m
    have h2 := hN _ h1
    have e := nz_mul hc hH hs hz h2
    have e2 : s * (s⁻¹ * ((s ^ m)⁻¹ * h * s ^ m) * s) * s⁻¹ = (s ^ m)⁻¹ * h * s ^ m := by group
    have e3 : s⁻¹ * ((s ^ m)⁻¹ * h * s ^ m) * s = (s ^ (m + 1))⁻¹ * h * s ^ (m + 1) := by
      rw [pow_succ]; group
    rw [e2, e3] at e
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, ← e, ← mul_assoc]

lemma key_pow (hc : FramedDeformation.LpCsSt.Coc p K c) (hH : H ≤ Gal K) (hβ : IsCocycleSplitting c H β) {s : G} {σ : Qb}
    (hs : s ∈ Gal K) (hz : NormalisesSplitting c H β s σ) (hN : ∀ g ∈ H, s⁻¹ * g * s ∈ H) {h : G} (hh : h ∈ H)
    (n q : ℕ) : ∃ u ∈ H, letI := mon hc; (mk K σ s ^ n * mk K (β h) h) ^ q =
      mk K σ s ^ (n * q) * mk K (β u) u := by
  letI := mon hc
  induction q with
  | zero => exact ⟨1, one_mem _, by
    have e := t_pow hc hH hβ (one_mem H) 0
    simp only [pow_zero] at e
    rw [pow_zero, mul_zero, pow_zero, one_mul, ← e]⟩
  | succ q ih =>
    obtain ⟨u, hu, e⟩ := ih
    refine ⟨(s ^ n)⁻¹ * u * s ^ n * h, mul_mem (conj_mem hN hu n) hh, ?_⟩
    rw [pow_succ, e, mul_assoc, ← mul_assoc (mk K (β u) u), t_pow_of_coc_of_nz hc hH hs hz hN hu n,
      mul_assoc, t_mul hc hH hβ (conj_mem hN hu n) hh, ← mul_assoc, ← pow_add, mul_add, mul_one]

end FramedDeformation.CocycleExtensionScalars
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation.LpCsSt FramedDeformation.CocycleExtensionGroup FramedDeformation.CocycleExtensionScalars

noncomputable section
namespace FramedDeformation.CocycleExtensionNorm

variable {p : ℕ} {K : Fld} {c : G → G → Qb} {H : Subgroup G} {β : G → Qb}

lemma fix_pow {g : G} {a : Qb} (h : g a = a) (i : ℕ) : (g ^ i) a = a := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, AlgEquiv.mul_apply, h, ih]

lemma core (hc : FramedDeformation.LpCsSt.Coc p K c) (hH : H ≤ Gal K) (hβ : IsCocycleSplitting c H β) {s : G} {σ : Qb}
    (hs : s ∈ Gal K) (hz : NormalisesSplitting c H β s σ) (hN : ∀ g ∈ H, s⁻¹ * g * s ∈ H) (hsp : s ^ p ∈ H)
    (hfix : (s ^ p) (pwz c s σ p / β (s ^ p)) = pwz c s σ p / β (s ^ p)) {h : G} (hh : h ∈ H) (n : ℕ) :
    pwz c (s ^ n * h) (pwz c s σ n * (s ^ n) (β h) * c (s ^ n) h) p =
      (pwz c s σ p / β (s ^ p)) ^ n * β ((s ^ n * h) ^ p) := by
  letI := mon hc
  set A := pwz c s σ p / β (s ^ p) with hA
  have hsn : s ^ n * h ∈ Gal K := mul_mem (pow_mem hs n) (hH hh)
  have hx0 : mk K σ s ^ n * mk K (β h) h = mk K (pwz c s σ n * (s ^ n) (β h) * c (s ^ n) h) (s ^ n * h) := by
    rw [mk_pow hc hs, mk_mul hc (pow_mem hs n) (hH hh)]
  obtain ⟨u, hu, e⟩ := key_pow hc hH hβ hs hz hN hh n p
  have hSp : mk K σ s ^ p = mk K A 1 * mk K (β (s ^ p)) (s ^ p) := by
    rw [mk_pow hc hs, scal_mul hc (hH hsp), hA, div_mul_cancel₀ _ (hβ.1 _ hsp)]
  have hprod : ∏ i ∈ Finset.range n, ((s ^ p) ^ i) A = A ^ n := by
    rw [Finset.prod_congr rfl (fun i _ => fix_pow hfix i), Finset.prod_const, Finset.card_range]
  rw [hx0, mul_comm n p, pow_mul, hSp, scal_pow hc (hH hsp), hprod, t_pow hc hH hβ hsp, mul_assoc (mk K (A ^ n) 1),
    t_mul hc hH hβ (pow_mem hsp n) hu, scal_mul hc (hH (mul_mem (pow_mem hsp n) hu)),
    mk_pow hc hsn] at e
  obtain ⟨e1, e2⟩ := mk_inj (pow_mem hsn p) (hH (mul_mem (pow_mem hsp n) hu)) e
  rw [e1, e2]

lemma core_norm (hc : FramedDeformation.LpCsSt.Coc p K c) (hH : H ≤ Gal K) (hβ : IsCocycleSplitting c H β) {s : G} {σ : Qb}
    (hs : s ∈ Gal K) (hz : NormalisesSplitting c H β s σ) (hN : ∀ g ∈ H, s⁻¹ * g * s ∈ H) (hsp : s ^ p ∈ H)
    (hfix : (s ^ p) (pwz c s σ p / β (s ^ p)) = pwz c s σ p / β (s ^ p)) {h : G} (hh : h ∈ H) (n : ℕ)
    {z : Qb} (hz0 : z ≠ 0) (hzp : pwz c (s ^ n * h) z p = β ((s ^ n * h) ^ p))
    (hb : β ((s ^ n * h) ^ p) ≠ 0) :
    ∏ i ∈ Finset.range p, ((s ^ n * h) ^ i) ((pwz c s σ n * (s ^ n) (β h) * c (s ^ n) h) / z) =
      (pwz c s σ p / β (s ^ p)) ^ n := by
  letI := mon hc
  have hsn : s ^ n * h ∈ Gal K := mul_mem (pow_mem hs n) (hH hh)
  set z0 := pwz c s σ n * (s ^ n) (β h) * c (s ^ n) h
  have e0 : mk K (z0 / z) 1 * mk K z (s ^ n * h) = mk K z0 (s ^ n * h) := by
    rw [scal_mul hc hsn, div_mul_cancel₀ _ hz0]
  have e := scal_pow hc hsn (z := z) (w := z0 / z) p
  rw [e0, mk_pow hc hsn, mk_pow hc hsn, scal_mul hc (pow_mem hsn p), core hc hH hβ hs hz hN hsp hfix hh n,
    hzp] at e
  have := (mk_inj (pow_mem hsn p) (pow_mem hsn p) e).1
  exact (mul_right_cancel₀ hb this).symm

end FramedDeformation.CocycleExtensionNorm
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation.LpCsSt FramedDeformation.CocycleExtensionGroup FramedDeformation.CocycleExtensionScalars FramedDeformation.CocycleExtensionNorm

noncomputable section
namespace FramedDeformation.CocyclePowerNonvanishing

variable {p : ℕ} {K K0 K1 : Fld} {c : G → G → Qb}

lemma gal_le {k k' : Fld} (h : k ≤ k') : Gal k' ≤ Gal k := IntermediateField.fixingSubgroup_le h

lemma k0_le (hS : IsPrimeDegreeGaloisStep₃ p K K0 K1 c) : Gal K0 ≤ Gal K := gal_le hS.le
lemma k1_le (hS : IsPrimeDegreeGaloisStep₃ p K K0 K1 c) : Gal K1 ≤ Gal K0 := gal_le hS.gal.1

abbrev galoisSubgroupOf (K0 K1 : Fld) : Subgroup (Gal K0) := (Gal K1).subgroupOf (Gal K0)

lemma normal_nsub_of_sit (hS : IsPrimeDegreeGaloisStep₃ p K K0 K1 c) : (galoisSubgroupOf K0 K1).Normal :=
  ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    simpa using hS.gal.2 g g.2 n hn⟩

lemma card_q (hS : IsPrimeDegreeGaloisStep₃ p K K0 K1 c) :
    letI := normal_nsub_of_sit hS; Nat.card (Gal K0 ⧸ galoisSubgroupOf K0 K1) = p := hS.idx

lemma pow_p_mem (hS : IsPrimeDegreeGaloisStep₃ p K K0 K1 c) {g : G} (hg : g ∈ Gal K0) : g ^ p ∈ Gal K1 := by
  letI := normal_nsub_of_sit hS
  have e : ((⟨g, hg⟩ : Gal K0) : Gal K0 ⧸ galoisSubgroupOf K0 K1) ^ p = 1 := by
    have := pow_card_eq_one' (x := ((⟨g, hg⟩ : Gal K0) : Gal K0 ⧸ galoisSubgroupOf K0 K1))
    rwa [card_q hS] at this
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at e
  simpa using e

lemma decomp (hS : IsPrimeDegreeGaloisStep₃ p K K0 K1 c) {s g : G} (hs : s ∈ Gal K0) (hs1 : s ∉ Gal K1) (hg : g ∈ Gal K0) :
    ∃ n : ℕ, ∃ h ∈ Gal K1, g = s ^ n * h := by
  letI := normal_nsub_of_sit hS
  haveI : Fact p.Prime := ⟨hS.prime⟩
  have hc := card_q hS
  haveI : Finite (Gal K0 ⧸ galoisSubgroupOf K0 K1) := Nat.finite_of_card_ne_zero (by rw [hc]; exact hS.prime.ne_zero)
  have hne : ((⟨s, hs⟩ : Gal K0) : Gal K0 ⧸ galoisSubgroupOf K0 K1) ≠ 1 := by
    rw [Ne, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]; exact hs1
  have htop := zpowers_eq_top_of_prime_card hc hne
  have hm : ((⟨g, hg⟩ : Gal K0) : Gal K0 ⧸ galoisSubgroupOf K0 K1) ∈ Subgroup.zpowers
      ((⟨s, hs⟩ : Gal K0) : Gal K0 ⧸ galoisSubgroupOf K0 K1) := by rw [htop]; exact Subgroup.mem_top _
  obtain ⟨n, hn0⟩ := mem_powers_iff_mem_zpowers.mpr hm
  have hn : ((⟨s, hs⟩ : Gal K0) : Gal K0 ⧸ galoisSubgroupOf K0 K1) ^ n = ((⟨g, hg⟩ : Gal K0) : Gal K0 ⧸ galoisSubgroupOf K0 K1) := hn0
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq, Subgroup.mem_subgroupOf] at hn
  refine ⟨n, (s ^ n)⁻¹ * g, by simpa using hn, by group⟩

lemma c_ne (hp : p ≠ 0) (hc : FramedDeformation.LpCsSt.Coc p K c) {g h : G} (hg : g ∈ Gal K) (hh : h ∈ Gal K) :
    c g h ≠ 0 := by
  intro e
  have := hc.pw g hg h hh
  rw [e, zero_pow hp] at this
  exact zero_ne_one this

lemma twistedPow_ne_zero (hp : p ≠ 0) (hc : FramedDeformation.LpCsSt.Coc p K c) {s : G} {σ : Qb} (hs : s ∈ Gal K) (hσ : σ ≠ 0)
    (j : ℕ) : pwz c s σ j ≠ 0 := by
  induction j with
  | zero => exact one_ne_zero
  | succ j ih =>
    refine mul_ne_zero (mul_ne_zero ih ?_) (c_ne hp hc (pow_mem hs j) hs)
    exact (map_ne_zero (s ^ j)).mpr hσ

end FramedDeformation.CocyclePowerNonvanishing
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.NormalSubgroupQuotient

theorem norm_sub (F M₀ : Fld) (hgo : GalOver F M₀) : ((Gal M₀).subgroupOf (Gal F)).Normal :=
  ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    exact hgo.2 g.1 g.2 n.1 hn⟩

theorem exists_quot (F M₀ : Fld) (hgo : GalOver F M₀) (hfd : FiniteDimensional ℚ M₀) :
    ∃ (Γ₀ : Type) (_ : Group Γ₀) (_ : Finite Γ₀) (σ : G → Γ₀), IsHom (Gal F) σ ∧
      (∀ g ∈ Gal F, σ g = 1 ↔ g ∈ Gal M₀) ∧ ∀ γ, ∃ g ∈ Gal F, σ g = γ := by
  have := norm_sub F M₀ hgo
  let K := (Gal M₀).subgroupOf (Gal F)
  let f : Gal F ⧸ K → (M₀ →ₐ[ℚ] Qb) := fun q => Quotient.liftOn' q
    (fun g => ((g : G) : Qb →ₐ[ℚ] Qb).comp M₀.val) (fun g h hgh => by
      have h1 : g⁻¹ * h ∈ K := QuotientGroup.leftRel_apply.1 hgh
      rw [Subgroup.mem_subgroupOf] at h1
      ext y
      have h2 := (IntermediateField.mem_fixingSubgroup_iff _ _).1 h1 y y.2
      change (g : G) y = (h : G) y
      have h3 : ((g : G)⁻¹ * (h : G)) y = y := h2
      calc (g : G) y = (g : G) (((g : G)⁻¹ * (h : G)) y) := by rw [h3]
        _ = (h : G) y := by simp [AlgEquiv.mul_apply])
  have hinj : Function.Injective f := by
    intro q q' hqq
    induction q using QuotientGroup.induction_on with | H g => ?_
    induction q' using QuotientGroup.induction_on with | H h => ?_
    refine QuotientGroup.eq.2 ?_
    rw [Subgroup.mem_subgroupOf]
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy => ?_
    have h1 := DFunLike.congr_fun hqq ⟨y, hy⟩
    change (g : G) y = (h : G) y at h1
    change ((g : G)⁻¹ * (h : G)) y = y
    rw [AlgEquiv.mul_apply, ← h1]
    simp
  have hfin : Finite (Gal F ⧸ K) := Finite.of_injective f hinj
  refine ⟨Gal F ⧸ K, inferInstance, hfin, fun g => if h : g ∈ Gal F then (QuotientGroup.mk ⟨g, h⟩ : Gal F ⧸ K)
    else 1, fun g hg k hk => ?_, fun g hg => ?_, fun γ => ?_⟩
  · simp only [dif_pos hg, dif_pos hk, dif_pos ((Gal F).mul_mem hg hk)]
    rfl
  · simp only [dif_pos hg]
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective γ
    exact ⟨g.1, g.2, by simp only [dif_pos g.2]⟩

end FramedDeformation.NormalSubgroupQuotient
end
end

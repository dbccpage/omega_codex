import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.FormalProperties
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Annihilators.TorsionCoefficients
section

open CategoryTheory ChangeOfWeight
open scoped Classical

noncomputable section
namespace IntegralDuality
namespace CocycleBijectivityCriterion
section cpx
variable {S : Type} [CommRing S] {C D : NonnegCochainComplex S}

theorem mkz {C : NonnegCochainComplex S} {j : ℕ} (x : LinearMap.ker (C.d j)) :
    (Submodule.Quotient.mk x : C.H j) = 0 ↔ (x : C.X j) ∈ C.B j := by
  rw [Submodule.Quotient.mk_eq_zero]; rfl

theorem bij_iff (f : NonnegCochainMap C D) (j : ℕ) : Function.Bijective (f.hmap j) ↔
    (∀ c, C.d j c = 0 → f.f j c ∈ D.B j → c ∈ C.B j) ∧ ∀ c', D.d j c' = 0 → ∃ c, C.d j c = 0 ∧ c' - f.f j c ∈ D.B j := by
  constructor
  · rintro ⟨hi, hs⟩
    refine ⟨fun c hc hf => ?_, fun c' hc' => ?_⟩
    · have h0 : f.hmap j (Submodule.Quotient.mk ⟨c, hc⟩) = 0 := (mkz (f.cocycleMap₃ j ⟨c, hc⟩)).2 hf
      exact (mkz _).1 ((injective_iff_map_eq_zero _).1 hi _ h0)
    · obtain ⟨q, hq⟩ := hs (Submodule.Quotient.mk ⟨c', hc'⟩)
      induction q using Submodule.Quotient.induction_on with
      | H c =>
        refine ⟨c.1, c.2, ?_⟩
        have := (Submodule.Quotient.eq _).1 hq.symm
        exact this
  · rintro ⟨hi, hs⟩
    refine ⟨(injective_iff_map_eq_zero _).2 fun q hq => ?_, fun q => ?_⟩
    · induction q using Submodule.Quotient.induction_on with
      | H c => exact (mkz _).2 (hi c.1 c.2 ((mkz (f.cocycleMap₃ j c)).1 hq))
    · induction q using Submodule.Quotient.induction_on with
      | H c' =>
        obtain ⟨c, hc, hb⟩ := hs c'.1 c'.2
        refine ⟨Submodule.Quotient.mk ⟨c, hc⟩, ?_⟩
        show Submodule.Quotient.mk (f.cocycleMap₃ j ⟨c, hc⟩) = Submodule.Quotient.mk c'
        rw [Submodule.Quotient.eq]
        show f.f j c - c'.1 ∈ D.B j
        rw [← neg_sub]; exact Submodule.neg_mem _ hb

theorem hm_apply_eq_self_of_forall_eq (g : NonnegCochainMap C C) (j : ℕ) (h : ∀ v, g.f j v = v) (x : Classicality.ComplexCohomology C j) : Classicality.hm g j x = x := by
  induction x using Submodule.Quotient.induction_on with
  | H v => exact congrArg Submodule.Quotient.mk (Subtype.ext (h v))

theorem transfer {C' D' : NonnegCochainComplex S} (f : NonnegCochainMap C D) (f' : NonnegCochainMap C' D') (a : NonnegCochainMap C C') (a' : NonnegCochainMap C' C) (b : NonnegCochainMap D D')
    (b' : NonnegCochainMap D' D) (j : ℕ) (ha : ∀ v, a'.f j (a.f j v) = v) (ha' : ∀ v, a.f j (a'.f j v) = v) (hb : ∀ v, b'.f j (b.f j v) = v)
    (hb' : ∀ v, b.f j (b'.f j v) = v) (hc : ∀ v, f'.f j (a.f j v) = b.f j (f.f j v)) :
    Function.Bijective (Classicality.hm f j) ↔ Function.Bijective (Classicality.hm f' j) := by
  have inv : ∀ {E E' : NonnegCochainComplex S} (p : NonnegCochainMap E E') (p' : NonnegCochainMap E' E), (∀ v, p'.f j (p.f j v) = v) → (∀ v, p.f j (p'.f j v) = v) →
      Function.Bijective (Classicality.hm p j) := fun p p' h h' =>
    ⟨Function.LeftInverse.injective (g := Classicality.hm p' j) fun x => (Classicality.cohomologyMap_comp₅ _ _ j x).trans (hm_apply_eq_self_of_forall_eq _ j h x),
     Function.RightInverse.surjective (g := Classicality.hm p' j) fun x => (Classicality.cohomologyMap_comp₅ _ _ j x).trans (hm_apply_eq_self_of_forall_eq _ j h' x)⟩
  have e1 : ∀ x, Classicality.hm f j x = Classicality.hm b' j (Classicality.hm f' j (Classicality.hm a j x)) := fun x => by
    rw [Classicality.cohomologyMap_comp₅, Classicality.cohomologyMap_comp₅]
    exact Classicality.cohomologyMap_congr₃ _ _ j (fun v => by show _ = b'.f j (f'.f j (a.f j v)); rw [hc, hb]) x
  have e2 : ∀ x, Classicality.hm f' j x = Classicality.hm b j (Classicality.hm f j (Classicality.hm a' j x)) := fun x => by
    rw [Classicality.cohomologyMap_comp₅, Classicality.cohomologyMap_comp₅]
    exact Classicality.cohomologyMap_congr₃ _ _ j (fun v => by
      show _ = b.f j (f.f j (a'.f j v))
      rw [← hc, ha']) x
  have IA := inv a a' ha ha'
  have IA' := inv a' a ha' ha
  have IB := inv b b' hb hb'
  have IB' := inv b' b hb' hb
  constructor
  · intro h
    have : Classicality.hm f' j = Classicality.hm b j ∘ Classicality.hm f j ∘ Classicality.hm a' j := funext e2
    rw [this]; exact IB.comp (h.comp IA')
  · intro h
    have : Classicality.hm f j = Classicality.hm b' j ∘ Classicality.hm f' j ∘ Classicality.hm a j := funext e1
    rw [this]; exact IB'.comp (h.comp IA)
end cpx

section hy
variable {Γ Γ' Y Y' T : Type} [Group Γ] [Group Γ'] [MulAction Γ Y] [MulAction Γ' Y'] [CommRing T] {𝒜 ℬ : InvariantDownwardFamily Γ Y}
  {𝒜' ℬ' : InvariantDownwardFamily Γ' Y'} {M : Rep.{0} T Γ} {M' : Rep.{0} T Γ'}

theorem cls_zero (hE : Elem) {n : ℕ} (f : coch 𝒜 ℬ M n) (x : Hy 𝒜 ℬ M n) (h : IsCls f x) : x = 0 ↔ f ∈ boundary₂ 𝒜 ℬ M n := by
  obtain ⟨f₀, h₀⟩ := (hE.1 Γ Y T 𝒜 ℬ M n).2.1 0
  have h00 : IsCls (0 : coch 𝒜 ℬ M n) 0 := by
    have := ((hE.1 Γ Y T 𝒜 ℬ M n).2.2.1 f₀ f₀ 0 0 h₀ h₀).2.2 0
    simpa using this
  have := ((hE.1 Γ Y T 𝒜 ℬ M n).2.2.1 f 0 x 0 h h00).1
  simpa using this

theorem bijective_iff_cocycles (hE : Elem) (m : Mor 𝒜' ℬ' 𝒜 ℬ) (u : Rep.res m.φ M ⟶ M') (n : ℕ) : Function.Bijective (m.map u n) ↔
    (∀ c, dCo 𝒜 ℬ M n c = 0 → m.pull u n c ∈ boundary₂ 𝒜' ℬ' M' n → c ∈ boundary₂ 𝒜 ℬ M n) ∧
    ∀ c', dCo 𝒜' ℬ' M' n c' = 0 → ∃ c, dCo 𝒜 ℬ M n c = 0 ∧ c' - m.pull u n c ∈ boundary₂ 𝒜' ℬ' M' n := by
  have E1 := fun c => (hE.1 Γ Y T 𝒜 ℬ M n).1 c
  have E1' := fun c => (hE.1 Γ' Y' T 𝒜' ℬ' M' n).1 c
  have E2 := (hE.1 Γ Y T 𝒜 ℬ M n).2.1
  have E2' := (hE.1 Γ' Y' T 𝒜' ℬ' M' n).2.1
  have E3' := (hE.1 Γ' Y' T 𝒜' ℬ' M' n).2.2.1
  have E5 := hE.2 Γ Γ' Y Y' T 𝒜 ℬ 𝒜' ℬ' M M' m u n
  constructor
  · rintro ⟨hi, hs⟩
    refine ⟨fun c hc hb => ?_, fun c' hc' => ?_⟩
    · obtain ⟨x, hx⟩ := (E1 c).1 hc
      have h1 : m.map u n x = 0 := (cls_zero hE _ _ (E5 c x hx)).2 hb
      exact (cls_zero hE c x hx).1 ((injective_iff_map_eq_zero _).1 hi x h1)
    · obtain ⟨x', hx'⟩ := (E1' c').1 hc'
      obtain ⟨x, rfl⟩ := hs x'
      obtain ⟨c, hc⟩ := E2 x
      exact ⟨c, (E1 c).2 ⟨x, hc⟩, ((E3' c' _ _ _ hx' (E5 c x hc)).1).1 rfl⟩
  · rintro ⟨hi, hs⟩
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun x' => ?_⟩
    · obtain ⟨c, hc⟩ := E2 x
      exact (cls_zero hE c x hc).2 (hi c ((E1 c).2 ⟨x, hc⟩) ((cls_zero hE _ _ (E5 c x hc)).1 hx))
    · obtain ⟨c', hc'⟩ := E2' x'
      obtain ⟨c, hc, hb⟩ := hs c' ((E1' c').2 ⟨x', hc'⟩)
      obtain ⟨x, hx⟩ := (E1 c).1 hc
      exact ⟨x, (((E3' c' _ _ _ hc' (E5 c x hx)).1).2 hb).symm⟩
end hy

section cy
variable {Γ Y T : Type} [Group Γ] [MulAction Γ Y] [CommRing T] (𝒜 ℬ : InvariantDownwardFamily Γ Y)
theorem B_eq (N : Rep.{0} T Γ) (j : ℕ) : (Classicality.cyC 𝒜 ℬ N).B j = boundary₂ 𝒜.fr ℬ.fr N j := by
  cases j <;> rfl
theorem bijective_coefficientChangeMap_iff_coefMap (hE : Elem) {N N' : Rep.{0} T Γ} (u : N ⟶ N') (j : ℕ) :
    Function.Bijective (Classicality.hm (Classicality.coefficientChangeMap 𝒜 ℬ u) j) ↔ Function.Bijective (coefMap 𝒜 ℬ u j) := by
  refine (bij_iff (Classicality.coefficientChangeMap 𝒜 ℬ u) j).trans (Iff.trans ?_ (bijective_iff_cocycles hE
    (Mor.ofLe (𝒜 := 𝒜) (ℬ := ℬ) (𝒜' := 𝒜) (ℬ' := ℬ) (fun _ h => h) (fun _ _ h => h)).fr u j).symm)
  simp only [B_eq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun c hc hb => h1 c hc hb, fun c' hc' => h2 c' hc'⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun c hc hb => h1 c hc hb, fun c' hc' => h2 c' hc'⟩
end cy
end CocycleBijectivityCriterion
end IntegralDuality
end
end
section

open CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false

noncomputable section
namespace IntegralDuality
namespace CocyclePullbackComparison

section
variable {Γ Y T : Type} [Group Γ] [MulAction Γ Y] [CommRing T]

theorem inv_smul_tuple {j : ℕ} (γ : Γ) (y : Fin (j + 1) → Γ × Y) :
    (((γ • y) 0).1)⁻¹ • (γ • y) = ((y 0).1)⁻¹ • y := by
  show (γ * (y 0).1)⁻¹ • (γ • y) = _
  rw [smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]

theorem lift_coch (𝒜 ℬ : InvariantDownwardFamily Γ (Γ × Y)) {N N' : Rep.{0} T Γ} (u : N' ⟶ N) (hu : Function.Surjective u.hom) (j : ℕ)
    (c : coch 𝒜 ℬ N j) : ∃ c' : coch 𝒜 ℬ N' j, (∀ y, u.hom (c'.1 y) = c.1 y) ∧ ∀ y, c.1 y = 0 → c'.1 y = 0 := by
  choose s hs using hu
  let s0 : N.V → N'.V := fun v => if v = 0 then 0 else s v
  have hs0 : ∀ v, u.hom (s0 v) = v := fun v => by
    by_cases h : v = 0
    · rw [h]; simp [s0]
    · simp only [s0, if_neg h]; exact hs v
  have hz : ∀ y, c.1 y = 0 → c.1 (((y 0).1)⁻¹ • y) = 0 := fun y h => by rw [c.2.1, h, map_zero]
  let F : (Fin (j + 1) → Γ × Y) → N'.V := fun y => N'.ρ (y 0).1 (s0 (c.1 (((y 0).1)⁻¹ • y)))
  have hF0 : ∀ y, c.1 y = 0 → F y = 0 := fun y h => by
    show N'.ρ (y 0).1 (s0 (c.1 (((y 0).1)⁻¹ • y))) = 0
    rw [hz y h]; simp [s0]
  refine ⟨⟨F, fun γ y => ?_, fun y h => hF0 y (c.2.2 y h)⟩, fun y => ?_, hF0⟩
  · show N'.ρ ((γ • y) 0).1 (s0 (c.1 ((((γ • y) 0).1)⁻¹ • (γ • y)))) = N'.ρ γ (N'.ρ (y 0).1 (s0 (c.1 (((y 0).1)⁻¹ • y))))
    rw [inv_smul_tuple, show ((γ • y) 0).1 = γ * (y 0).1 from rfl, map_mul]; rfl
  · show u.hom (N'.ρ (y 0).1 (s0 (c.1 (((y 0).1)⁻¹ • y)))) = c.1 y
    rw [Rep.hom_comm_apply, hs0, c.2.1, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
end

section
variable {Γ Γ' Y Y' T : Type} [Group Γ] [Group Γ'] [MulAction Γ Y] [MulAction Γ' Y'] [CommRing T]
variable (φ : Γ' →* Γ) (ψ : Y' → Y) (eqv : ∀ γ y, ψ (γ • y) = φ γ • ψ y)

def tupleMap {j : ℕ} (y : Fin (j + 1) → Γ' × Y') : Fin (j + 1) → Γ × Y := fun i => Prod.map φ ψ (y i)

include eqv in
theorem tupleMap_smul {j : ℕ} (δ : Γ') (y : Fin (j + 1) → Γ' × Y') : tupleMap φ ψ (δ • y) = φ δ • tupleMap φ ψ y :=
  funext fun i => Prod.ext (map_mul φ δ (y i).1) (eqv δ (y i).2)

theorem tupleMap_inj (hφ : Function.Injective φ) (hψ : Function.Injective ψ) {j : ℕ} {y y' : Fin (j + 1) → Γ' × Y'}
    (h : tupleMap φ ψ y = tupleMap φ ψ y') : y = y' :=
  funext fun i => Prod.ext (hφ (congrArg Prod.fst (congrFun h i))) (hψ (congrArg Prod.snd (congrFun h i)))

include eqv in
theorem exists_smul_eq_of_smul_tmap_eq (hφ : Function.Injective φ) (hψ : Function.Injective ψ) {j : ℕ} (γ₁ γ₂ : Γ) (y₁ y₂ : Fin (j + 1) → Γ' × Y')
    (h : γ₁ • tupleMap φ ψ y₁ = γ₂ • tupleMap φ ψ y₂) : ∃ δ : Γ', y₂ = δ • y₁ ∧ γ₁ = γ₂ * φ δ := by
  have h0 : γ₁ * φ (y₁ 0).1 = γ₂ * φ (y₂ 0).1 := congrArg Prod.fst (congrFun h 0)
  refine ⟨(y₂ 0).1 * ((y₁ 0).1)⁻¹, tupleMap_inj φ ψ hφ hψ ?_, ?_⟩
  · have h1 : γ₂⁻¹ • γ₁ • tupleMap φ ψ y₁ = tupleMap φ ψ y₂ := by rw [h, inv_smul_smul]
    have h2 : γ₂⁻¹ * γ₁ = φ (y₂ 0).1 * (φ (y₁ 0).1)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h0, mul_inv_cancel_right]
    rw [tupleMap_smul φ ψ eqv, map_mul, map_inv, ← h1, smul_smul, h2]
  · rw [map_mul, map_inv, ← mul_assoc, ← h0, mul_inv_cancel_right]

include eqv in
theorem ext_coch (hφ : Function.Injective φ) (hψ : Function.Injective ψ) (𝒞 𝒟 : InvariantDownwardFamily Γ (Γ × Y)) (𝒜' ℬ' : InvariantDownwardFamily Γ' (Γ' × Y'))
    (N : Rep.{0} T Γ) (j : ℕ) (g : coch 𝒜' ℬ' (Rep.res φ N) j)
    (hC : ∀ y : Fin (j + 1) → Γ' × Y', 𝒜'.mem (Set.range y) → ¬ ℬ'.mem (Set.range y) →
      𝒞.mem (Set.range (tupleMap φ ψ y)) ∧ ¬ 𝒟.mem (Set.range (tupleMap φ ψ y))) :
    ∃ c : coch 𝒞 𝒟 N j, ∀ (γ : Γ) y, c.1 (γ • tupleMap φ ψ y) = N.ρ γ (g.1 y) := by
  have wd : ∀ (γ₁ γ₂ : Γ) (y₁ y₂ : Fin (j + 1) → Γ' × Y'), γ₁ • tupleMap φ ψ y₁ = γ₂ • tupleMap φ ψ y₂ →
      N.ρ γ₁ (g.1 y₁) = N.ρ γ₂ (g.1 y₂) := fun γ₁ γ₂ y₁ y₂ h => by
    obtain ⟨δ, rfl, e⟩ := exists_smul_eq_of_smul_tmap_eq φ ψ eqv hφ hψ γ₁ γ₂ y₁ y₂ h
    rw [g.2.1, e, map_mul]; rfl
  let F : (Fin (j + 1) → Γ × Y) → N.V := fun y =>
    if h : ∃ p : Γ × (Fin (j + 1) → Γ' × Y'), y = p.1 • tupleMap φ ψ p.2 then N.ρ h.choose.1 (g.1 h.choose.2) else 0
  have hF : ∀ (γ : Γ) y, F (γ • tupleMap φ ψ y) = N.ρ γ (g.1 y) := fun γ y => by
    have h : ∃ p : Γ × (Fin (j + 1) → Γ' × Y'), γ • tupleMap φ ψ y = p.1 • tupleMap φ ψ p.2 := ⟨(γ, y), rfl⟩
    simp only [F, dif_pos h]
    exact (wd _ _ _ _ h.choose_spec).symm
  have hF0 : ∀ y, (¬ ∃ p : Γ × (Fin (j + 1) → Γ' × Y'), y = p.1 • tupleMap φ ψ p.2) → F y = 0 := fun y h => by
    simp only [F, dif_neg h]
  refine ⟨⟨F, fun γ y => ?_, fun y hy => ?_⟩, hF⟩
  · by_cases h : ∃ p : Γ × (Fin (j + 1) → Γ' × Y'), y = p.1 • tupleMap φ ψ p.2
    · obtain ⟨⟨γ', y'⟩, rfl⟩ := h
      rw [smul_smul, hF, hF, map_mul]; rfl
    · have h' : ¬ ∃ p : Γ × (Fin (j + 1) → Γ' × Y'), γ • y = p.1 • tupleMap φ ψ p.2 := fun ⟨p, hp⟩ =>
        h ⟨(γ⁻¹ * p.1, p.2), by rw [← smul_smul, ← hp, inv_smul_smul]⟩
      rw [hF0 _ h', hF0 _ h, map_zero]
  · by_cases h : ∃ p : Γ × (Fin (j + 1) → Γ' × Y'), y = p.1 • tupleMap φ ψ p.2
    · obtain ⟨⟨γ', y'⟩, rfl⟩ := h
      rw [hF]
      by_cases hg : g.1 y' = 0
      · rw [hg, map_zero]
      · exfalso
        have hA : 𝒜'.mem (Set.range y') := by
          by_contra hA; exact hg (g.2.2 y' (Or.inl hA))
        have hB : ¬ ℬ'.mem (Set.range y') := fun hB => hg (g.2.2 y' (Or.inr hB))
        obtain ⟨h1, h2⟩ := hC y' hA hB
        rcases hy with hy | hy
        · exact hy ((𝒞.smul_iff γ' _).2 h1)
        · exact h2 ((𝒟.smul_iff γ' _).1 hy)
    · exact hF0 y h
end

section
variable {Γ Γ' Y Y' T : Type} [Group Γ] [Group Γ'] [MulAction Γ Y] [MulAction Γ' Y'] [CommRing T]
  {𝒜 ℬ : InvariantDownwardFamily Γ Y} {𝒜' ℬ' : InvariantDownwardFamily Γ' Y'}

theorem cls_zero (hE : Elem) {𝒞 𝒟 : InvariantDownwardFamily Γ Y} {M : Rep.{0} T Γ} {n : ℕ} {f : coch 𝒞 𝒟 M n} {x : Hy 𝒞 𝒟 M n}
    (h : IsCls f x) : IsCls (0 : coch 𝒞 𝒟 M n) 0 := by
  have := ((hE.1 Γ Y T 𝒞 𝒟 M n).2.2.1 f f x x h h).2.2 0
  rwa [zero_smul, zero_smul] at this

theorem exists_cocycle_pull_sub_mem_bdy (hE : Elem) (hS : StratumRestrictionSurjective) (m : Mor 𝒜' ℬ' 𝒜 ℬ) (hm : m.Strat) (N : Rep.{0} T Γ) (n : ℕ)
    (e : coch 𝒜'.fr ℬ'.fr (Rep.res m.φ N) n) (he : dCo _ _ _ n e = 0) :
    ∃ u : coch 𝒜.fr ℬ.fr N n, dCo _ _ _ n u = 0 ∧ m.fr.pull (𝟙 (Rep.res m.φ N)) n u - e ∈ boundary₂ _ _ _ n := by
  obtain ⟨y, hy⟩ := ((hE.1 Γ' (Γ' × Y') T 𝒜'.fr ℬ'.fr (Rep.res m.φ N) n).1 e).1 he
  obtain ⟨x, rfl⟩ := hS Γ Y T 𝒜 ℬ N Γ' Y' 𝒜' ℬ' m hm n y
  obtain ⟨u, hu⟩ := (hE.1 Γ (Γ × Y) T 𝒜.fr ℬ.fr N n).2.1 x
  refine ⟨u, ((hE.1 Γ (Γ × Y) T 𝒜.fr ℬ.fr N n).1 u).2 ⟨x, hu⟩, ?_⟩
  have hp := hE.2 Γ Γ' (Γ × Y) (Γ' × Y') T 𝒜.fr ℬ.fr 𝒜'.fr ℬ'.fr N (Rep.res m.φ N) m.fr (𝟙 _) n u x hu
  exact (((hE.1 Γ' (Γ' × Y') T 𝒜'.fr ℬ'.fr (Rep.res m.φ N) n).2.2.1 _ _ _ _ hp hy).1).1 rfl

theorem mem_bdy_of_cocycle_of_pull_mem_bdy (hE : Elem) (hI : StrataRestrictionInjective) (m : Mor 𝒜' ℬ' 𝒜 ℬ) (hm : m.Strat)
    (hcov : ∀ A : Set Y, A.Finite → A.Nonempty → 𝒜.mem A → ¬ ℬ.mem A → ∃ γ : Γ, (γ • ·) '' A ⊆ Set.range m.ψ)
    (N : Rep.{0} T Γ) (n : ℕ) (u : coch 𝒜.fr ℬ.fr N n) (hu : dCo _ _ _ n u = 0)
    (hp : m.fr.pull (𝟙 (Rep.res m.φ N)) n u ∈ boundary₂ _ _ _ n) : u ∈ boundary₂ _ _ _ n := by
  obtain ⟨x, hx⟩ := ((hE.1 Γ (Γ × Y) T 𝒜.fr ℬ.fr N n).1 u).1 hu
  have hq := hE.2 Γ Γ' (Γ × Y) (Γ' × Y') T 𝒜.fr ℬ.fr 𝒜'.fr ℬ'.fr N (Rep.res m.φ N) m.fr (𝟙 _) n u x hx
  have h0 : m.fr.map (𝟙 (Rep.res m.φ N)) n x = 0 :=
    (((hE.1 Γ' (Γ' × Y') T 𝒜'.fr ℬ'.fr (Rep.res m.φ N) n).2.2.1 _ _ _ _ hq (cls_zero hE hq)).1).2 (by rwa [sub_zero])
  have hx0 : x = 0 := hI Γ Y T 𝒜 ℬ N Unit (fun _ => Γ') (fun _ => Y') (fun _ => 𝒜') (fun _ => ℬ') (fun _ => m)
    (fun _ => hm) (fun A h1 h2 h3 h4 => (hcov A h1 h2 h3 h4).elim fun γ hγ => ⟨(), γ, hγ⟩) n x (fun _ => h0)
  have := (((hE.1 Γ (Γ × Y) T 𝒜.fr ℬ.fr N n).2.2.1 _ _ _ _ hx (cls_zero hE hx)).1).1 hx0
  rwa [sub_zero] at this
end

end CocyclePullbackComparison
end IntegralDuality

end
end
section

open CategoryTheory ChangeOfWeight
open scoped Classical

noncomputable section
namespace IntegralDuality
namespace CocycleClassComparison
variable {T Γ Y : Type} [CommRing T] [Group Γ] [MulAction Γ Y] (𝒜 ℬ : InvariantDownwardFamily Γ Y)

def cl (N : Rep.{0} T Γ) (j : ℕ) (c : LinearMap.ker ((Classicality.cyC 𝒜 ℬ N).d j)) : Hrel 𝒜 ℬ N j :=
  Classical.choose (((elem.1 Γ _ T 𝒜.fr ℬ.fr N j).1 c.1).1 (LinearMap.mem_ker.1 c.2))

theorem cl_spec (N : Rep.{0} T Γ) (j : ℕ) (c : LinearMap.ker ((Classicality.cyC 𝒜 ℬ N).d j)) : IsCls c.1 (cl 𝒜 ℬ N j c) :=
  Classical.choose_spec (((elem.1 Γ _ T 𝒜.fr ℬ.fr N j).1 c.1).1 (LinearMap.mem_ker.1 c.2))

theorem cl_eq (N : Rep.{0} T Γ) (j : ℕ) (c : LinearMap.ker ((Classicality.cyC 𝒜 ℬ N).d j)) (x : Hrel 𝒜 ℬ N j)
    (h : IsCls c.1 x) : cl 𝒜 ℬ N j c = x :=
  (((elem.1 Γ _ T 𝒜.fr ℬ.fr N j).2.2.1 _ _ _ _ (cl_spec 𝒜 ℬ N j c) h).1).2 (by convert (boundary₂ 𝒜.fr ℬ.fr N j).zero_mem; exact sub_self (c.1 : coch 𝒜.fr ℬ.fr N j))

def clL (N : Rep.{0} T Γ) (j : ℕ) : LinearMap.ker ((Classicality.cyC 𝒜 ℬ N).d j) →ₗ[T] Hrel 𝒜 ℬ N j where
  toFun := cl 𝒜 ℬ N j
  map_add' c c' := cl_eq 𝒜 ℬ N j _ _
    (((elem.1 Γ _ T 𝒜.fr ℬ.fr N j).2.2.1 _ _ _ _ (cl_spec 𝒜 ℬ N j c) (cl_spec 𝒜 ℬ N j c')).2.1)
  map_smul' t c := cl_eq 𝒜 ℬ N j _ _
    (((elem.1 Γ _ T 𝒜.fr ℬ.fr N j).2.2.1 _ _ _ _ (cl_spec 𝒜 ℬ N j c) (cl_spec 𝒜 ℬ N j c)).2.2 t)

theorem cl_zero (N : Rep.{0} T Γ) (j : ℕ) (c : LinearMap.ker ((Classicality.cyC 𝒜 ℬ N).d j)) :
    cl 𝒜 ℬ N j c = 0 ↔ c.1 ∈ (Classicality.cyC 𝒜 ℬ N).B j := by
  rw [CocycleBijectivityCriterion.B_eq]; exact CocycleBijectivityCriterion.cls_zero elem _ _ (cl_spec 𝒜 ℬ N j c)

def hcB (N : Rep.{0} T Γ) (j : ℕ) : Classicality.ComplexCohomology (Classicality.cyC 𝒜 ℬ N) j →ₗ[T] Hrel 𝒜 ℬ N j :=
  Submodule.liftQ _ (clL 𝒜 ℬ N j) fun c hc => by rw [LinearMap.mem_ker]; exact (cl_zero 𝒜 ℬ N j c).2 hc

theorem cohomologyComparison_mk (N : Rep.{0} T Γ) (j : ℕ) (c : LinearMap.ker ((Classicality.cyC 𝒜 ℬ N).d j)) :
    hcB 𝒜 ℬ N j (Submodule.Quotient.mk c) = cl 𝒜 ℬ N j c := rfl

theorem cohomologyComparison_bijective (N : Rep.{0} T Γ) (j : ℕ) : Function.Bijective (hcB 𝒜 ℬ N j) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun x => ?_⟩
  · induction y using Submodule.Quotient.induction_on with
    | H c => exact (CocycleBijectivityCriterion.mkz c).2 ((cl_zero 𝒜 ℬ N j c).1 hy)
  · obtain ⟨f, hf⟩ := (elem.1 Γ _ T 𝒜.fr ℬ.fr N j).2.1 x
    have hd := ((elem.1 Γ _ T 𝒜.fr ℬ.fr N j).1 f).2 ⟨x, hf⟩
    exact ⟨Submodule.Quotient.mk ⟨f, LinearMap.mem_ker.2 hd⟩, cl_eq 𝒜 ℬ N j _ x hf⟩

theorem cohomologyComparison_naturality {N N' : Rep.{0} T Γ} (u : N ⟶ N') (j : ℕ) (y : Classicality.ComplexCohomology (Classicality.cyC 𝒜 ℬ N) j) :
    hcB 𝒜 ℬ N' j (Classicality.hm (Classicality.coefficientChangeMap 𝒜 ℬ u) j y) = coefMap 𝒜 ℬ u j (hcB 𝒜 ℬ N j y) := by
  induction y using Submodule.Quotient.induction_on with
  | H c =>
    exact cl_eq 𝒜 ℬ N' j _ _ (elem.2 Γ Γ _ _ T 𝒜.fr ℬ.fr 𝒜.fr ℬ.fr N N'
      (Mor.ofLe (𝒜 := 𝒜) (ℬ := ℬ) (𝒜' := 𝒜) (ℬ' := ℬ) (fun _ h => h) (fun _ _ h => h)).fr u j _ _ (cl_spec 𝒜 ℬ N j c))

end CocycleClassComparison
end IntegralDuality
end
end

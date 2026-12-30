import Gln.Results.AllFields.LHomomorphisms.RankOneTwists

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix

noncomputable section
namespace SectionsAndComplements.Close.Gq.Twist
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model FunctorialLifts LiftsAlongModels
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentation (Fam)
open AutomorphicRepresentationsGL (Hecke)
open LocalLanglandsTheory (isobaricOfHecke)
open AutomorphicTensorProduct (Isob twI)

variable {k : Fld} [NumberField k] {ι : Type} [Fintype ι]

variable (k) in
def characters : Subgroup (AutomorphicRepresentationsGL.IdeleGroup₃ k →* ℂˣ) where
  carrier := {χ | Continuous χ ∧ ∀ a, χ (AutomorphicRepresentationsGL.principalIdele₂ k a) = 1}
  one_mem' := ⟨continuous_const, fun _ => rfl⟩
  mul_mem' p q := ⟨p.1.mul q.1, fun a => (congrArg₂ (· * ·) (p.2 a) (q.2 a)).trans (one_mul 1)⟩
  inv_mem' p := ⟨p.1.inv, fun a => inv_eq_one.2 (p.2 a)⟩

theorem exists_prod (ξ : ι → Hecke k) (d : ι → ℤ) : ∃ ζ : Hecke k, ζ.χ = ∏ i, (ξ i).χ ^ d i :=
  have m : ∏ i, (ξ i).χ ^ d i ∈ characters k := prod_mem fun i _ => zpow_mem (show _ ∈ characters k from ⟨(ξ i).cont, (ξ i).triv⟩) _
  ⟨⟨_, m.1, m.2⟩, rfl⟩

theorem hom {T : Type} {R : T → Hecke k → Prop} {a : T → ℂ} (ex : ∀ ξ, ∃ t, R t ξ) (ne : ∀ t, a t ≠ 0)
    (mul : ∀ t t' s ξ ξ', R t ξ → R t' ξ' → R s (ξ.mul ξ') → a s = a t' * a t)
    {t : ι → T} {ξ : ι → Hecke k} {d : ι → ℤ} {s ζ} (p : ∀ i, R (t i) (ξ i)) (q : R s ζ) (e : ζ.χ = ∏ i, (ξ i).χ ^ d i) : a s = ∏ i, a (t i) ^ d i := by
  choose f h using ex
  let φ : characters k →* ℂˣ := .mk' (fun χ => .mk0 (a (f ⟨χ, χ.2.1, χ.2.2⟩)) (ne _)) fun χ χ' =>
    Units.ext ((mul _ _ _ _ _ (h ⟨χ, χ.2.1, χ.2.2⟩) (h ⟨χ', χ'.2.1, χ'.2.2⟩) (h _)).trans (mul_comm ..))
  have val {t ξ} (r : R t ξ) : a t = φ ⟨ξ.χ, ξ.cont, ξ.triv⟩ :=
    have o : ξ = ξ.mul (.one k) := Hecke.ext' fun _ => (mul_one _).symm
    (mul _ _ _ _ _ (h ξ) (h _) (o ▸ r)).trans (mul _ _ _ _ _ (h ξ) (h _) (o ▸ h ξ)).symm
  have e' : (⟨ζ.χ, ζ.cont, ζ.triv⟩ : characters k) = ∏ i, (⟨(ξ i).χ, (ξ i).cont, (ξ i).triv⟩ : characters k) ^ d i := Subtype.ext (e.trans (by simp))
  rw [val q, e', map_prod, Units.coe_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [map_zpow, Units.val_zpow_eq_zpow_val, val (p i)]

theorem rank_one1 (ξ : Hecke k) : AutomorphicTensorProduct.rank (isobaricOfHecke ξ) = 1 := (congrArg Multiset.sum (Multiset.map_singleton _ _)).trans (Multiset.sum_singleton _)

theorem tw_one1 (ξ ξ' : Hecke k) : twI ξ' (isobaricOfHecke ξ) = isobaricOfHecke (ξ.mul ξ') :=
  (Multiset.map_singleton _ _).trans (congrArg (fun π => ({AutomorphicTensorProduct.cf π one_pos} : Isob k)) (LocalLanglandsTheory.Chars.cusp_tw ξ' ξ))

variable {F : Type} [Field F] [NumberField F] {n : ℕ} {σ : k ≃+* F} {ψ : Fam F n} {A : Isob k} {x ε rec} (L : LocalCorrespondence.IsLocalLanglandsData x ε rec)
include L

variable (σ) in
theorem exists_hecke {η : Fam F 1} {u} (i : Isobaric rec η u) : ∃ ξ, Has σ η (isobaricOfHecke ξ) := by
  obtain ⟨_, p, -⟩ := has_of L σ i
  obtain ⟨ξ, rfl⟩ := FunctorialOperations.exists_hecke (has_rank L p)
  exact ⟨ξ, p⟩

theorem one_iff (h : Has σ ψ A) {η : Fam F 1} {ξ} (p : Has σ η (isobaricOfHecke ξ)) (χ) : IsTwisted ![η] 1 ψ χ ↔ Has σ χ (twI ξ A) := by
  have s {Z : Fam F (n * 1)} (z : Has σ Z (twI ξ A)) : IsSum (fun _ : Unit => Z) χ ↔ Has σ χ (twI ξ A) := by
    rw [sum_iff (B := fun _ => twI ξ A) fun _ => z, Fintype.sum_unique]
  have t := tensor_has L h p ((products k A).2.1 ξ)
  obtain ⟨Z, z⟩ := exists_has L σ (((LawsOfLifts.Tw.rank_tw ξ A).trans (has_rank L h)).trans (mul_one n).symm)
  exact (tensor η ψ χ).trans ⟨fun ⟨Z, a, b⟩ => (s ((t Z).1 a)).1 b, fun c => ⟨Z, (t Z).2 z, (s z).2 c⟩⟩

theorem has_iff (h : Has σ ψ A) {η : ι → Fam F 1} {d : ι → ℤ} {ξ : ι → Hecke k} {ζ : Hecke k} (p : ∀ i, Has σ (η i) (isobaricOfHecke (ξ i))) (e : ζ.χ = ∏ i, (ξ i).χ ^ d i) (χ) :
    IsTwisted η d ψ χ ↔ Has σ χ (twI ζ A) := by
  have ex (ξ : Hecke k) := exists_has L σ (rank_one1 ξ)
  have mul {t t' s : Fam F 1} {ξ ξ'} (a : Has σ t (isobaricOfHecke ξ)) (b : Has σ t' (isobaricOfHecke ξ')) (c : Has σ s (isobaricOfHecke (ξ.mul ξ'))) := twisted_one.1 ((one_iff L a b s).2 (tw_one1 ξ ξ' ▸ c))
  obtain ⟨s, q⟩ := ex ζ
  rw [← one_iff L h q, twisted_one, twisted_iff]
  congr! with v w τ w
  · exact (hom (a := fun t => (t.fin v).tr w) ex (fun t => one_ne ((t.fin v).ρ.toHomUnits w)) (fun _ _ _ _ _ a b c => ((mul a b c).1 v).elim fun _ r => trace_eq (r.2 w)) p q e).symm
  · refine (hom (a := fun t => LinearMap.det (t.inf τ w)) ex (fun t => (det_eq _ w).trans_ne (one_ne _)) (fun t _ s _ _ a b c => ((mul a b c).2 τ).elim fun _ r => ?_) p q e).symm
    rw [det_eq (s.inf τ), det_eq (t.inf τ)]
    exact trace_eq (r w)

end SectionsAndComplements.Close.Gq.Twist

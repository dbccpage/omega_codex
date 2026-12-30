import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.TorsionPointsShort

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj NeronModelInfra GoodReductionJacobian
open MainClauses.AbelianCuspForms (AbelianScheme IsBaseChange Ample law homAsPoint specAlong)

namespace LTypeAux

theorem points {S k : Type} [CommRing S] [Field k] {𝒳 : AbelianScheme S} {φ : S →+* k} (F : Fibre 𝒳 φ) :
    ∃ e : F.B.Pt → SchemeHomOver (sp φ) 𝒳.X.hom, Function.Surjective e ∧ ∀ x, (e x).1 = F.pt x ∧
      ∀ n : ℕ, (law 𝒳.X).nsmul (sp φ) n (e x) = (law 𝒳.X).one (sp φ) ↔ x ^ n = 1 := by
  obtain ⟨e, he⟩ := F.isBase.points (specAlong (algebraMap k k)) (sp φ) (by
    change _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp]; rfl)
  refine ⟨fun x => homAsPoint (e x), MainClauses.AbelianCuspForms.toPt_surjective.comp e.surjective, fun x => ⟨he x, fun n => ?_⟩⟩
  have h1 := MainClauses.AbelianCuspForms.toPt_pow (e x) n
  rw [← e.map_eq_one_iff, map_pow, ← MainClauses.AbelianCuspForms.toPt_injective.eq_iff, h1]
  rfl

theorem eq_of_card {M : Type} {p q : M → Prop} {n : ℕ} (hn : n ≠ 0) (hp : Nat.card {x // p x} = n) (hq : Nat.card {x // q x} = n)
    (h : ∀ x, p x → q x) (x : M) (hx : q x) : p x := by
  have : Finite {x // q x} := Nat.finite_of_card_ne_zero (hq ▸ hn)
  have hi : Function.Injective (Subtype.map id h : {x // p x} → {x // q x}) := Subtype.map_injective h Function.injective_id
  obtain ⟨⟨y, hy⟩, e⟩ := (hi.bijective_of_nat_card_le (hq.trans hp.symm).le).2 ⟨x, hx⟩
  obtain rfl : y = x := congrArg Subtype.val e
  exact hy

end LTypeAux

theorem type (h₁ : AbelianSchemeFibreProperties) (h₂ : LKernelCard) : LType := by
  intro g N d S k _ _ _ X φ hN hd
  obtain ⟨-, hl, h₃⟩ := h₁ g N S X
  obtain ⟨⟨F₀⟩, h₄⟩ := h₃ k φ
  have hd0 : d ^ (2 * g) ≠ 0 := pow_ne_zero _ fun h => hd (by rw [h, Nat.cast_zero])
  have key : ∀ F : Fibre (toAbelianScheme X) φ, GoodAt (d ^ (2 * g)) X φ ∧ (GoodAt d X φ ↔ OfType F.B (F.pull X.pol) g d) ∧
      (GoodAt d X φ ↔ ∀ y : SchemeHomOver (sp φ) X.f, X.L.nsmul (sp φ) d y = X.L.one (sp φ) → Polarisation.MemKernel X.f X.L X.pol (sp φ) y) := by
    intro F
    obtain ⟨hs, ha, hv, h₅⟩ := h₄ F
    obtain ⟨h0, hker⟩ := h₅ inferInstance
    replace h0 := h0.trans hN
    obtain ⟨K, hK, hmem⟩ := h₂ k F.B (F.pull X.pol) ha (((congrArg (Nat.cast : ℕ → k) h0).trans (Nat.cast_pow d g)).trans_ne (pow_ne_zero _ hd))
    replace hK : Nat.card K = d ^ (2 * g) := hK.trans ((congrArg (· ^ 2) h0).trans (pow_mul' d 2 g).symm)
    obtain ⟨e, he, hx⟩ := LTypeAux.points F
    rw [hl] at hx
    have hM : ∀ x, Polarisation.MemKernel X.f X.L X.pol (sp φ) (e x) ↔ x ∈ K := fun x => (hker x (e x) (hx x).1).trans (hmem x).symm
    have hG : ∀ n : ℕ, GoodAt n X φ ↔ ∀ x ∈ K, x ^ n = 1 := fun n =>
      ⟨fun h x hxK => ((hx x).2 n).1 (h (e x) ((hM x).2 hxK)), fun h y hy => by
        obtain ⟨x, rfl⟩ := he y
        exact ((hx x).2 n).2 (h x ((hM x).1 hy))⟩
    have hT := MainClauses.AbelianCuspForms.count k k (algebraMap k k) F.B g d hs hd
    refine ⟨(hG _).2 fun x hxK => ?_, ⟨fun h => ⟨hs, ha, hv, h0, fun x => (hmem x).symm.trans
      ⟨(hG d).1 h x, LTypeAux.eq_of_card hd0 hK hT ((hG d).1 h) x⟩⟩, fun h => (hG d).2 fun x hxK => (h.kernel x).1 ((hmem x).1 hxK)⟩,
      fun h y hy => ?_, fun h => (hG d).2 (LTypeAux.eq_of_card hd0 hT hK fun x hxd => (hM x).1 (h (e x) (((hx x).2 d).2 hxd)))⟩
    · rw [← hK]
      exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨x, hxK⟩ : K)))
    · obtain ⟨x, rfl⟩ := he y
      exact (hM x).2 (LTypeAux.eq_of_card hd0 hK hT ((hG d).1 h) x (((hx x).2 d).1 hy))
  exact ⟨(key F₀).1, fun F => (key F).2.1, (key F₀).2.2⟩

end AbelianMotives.ClassicalResults₂.VersalFamily

import Gln.GaussianModel.RankTwo.Automorphic.Covers.Characters
import Gln.GaussianModel.RankTwo.BaseField.RayClass.LargerCovers
import Gln.GaussianModel.RankTwo.BaseField.RayClass.Existence
import Gln.GaussianModel.Foundations.Hecke.Characters

noncomputable section
namespace Automorphic.Tower
open GaussianFoundations GaussianFoundations.Integers Filter Topology RayClassTheory
open GaussianFoundations.Ideles (DegOne primeClass)
open Maass.Legs hiding Splits
variable {L : Lin} [World L] [Sheaves L] [Places L] {F : Type} [Field F] [NumberField F] {Θ : Integers.Theta L} {Y Z A : Flow} {div : Place F → L.Div}
  {X : Type} {K : Cover Θ Y} {N : Cover Θ Z}

variable (div K) in
def Values {G : Subgroup Y} (φ : G → X) (c : Place F → X) : Prop := ∀ᶠ x in likely Θ.primes, ∀ 𝔭, Selects Θ.primes div x.1 x.2 𝔭 →
  ∀ u ∈ K.act.periods x.2, Y.pos u = Real.log (pnorm 𝔭) → ∃ h : u ∈ G, φ ⟨u, h⟩ = c 𝔭

def restrict (f : Y →ₜ* Z) (S : Subgroup Z) : S.comap f.1 →ₜ* S := ⟨f.1.subgroupComap S, ((map_continuous f).comp continuous_subtype_val).subtype_mk _⟩

theorem Values.comap {S : Subgroup Z} {φ : S → X} {c f} (h : Values div N φ c) (r : Restricts K N f) : Values div K (φ ∘ restrict f S) c :=
  Eventually.mono h fun _ h 𝔭 s u per p => h 𝔭 s _ (r.periods per) ((r.pos_eq u).trans p)

theorem exists_level (ψ : Hecke F) : ∃ n ≠ 0, ∀ (A : Flow) (q : Ideles.Onto F A), (∀ c, q.map c = 1 → c ∈ Ideles.U F n) →
    ∃ χ : A → ℂ, IsChar 1 χ ∧ ∀ᶠ 𝔭 in cofinite, χ (q.map (primeClass 𝔭)) = ψ.χ 𝔭.asIdeal := by
  obtain ⟨χ, triv, fin, -⟩ := HeckeCharacters₂.exists_idelic ψ
  let χ' : Ideles.Class F →ₜ* Circle := ⟨QuotientGroup.lift _ χ.1 (by rintro _ ⟨a, rfl⟩; exact triv a), continuous_quot_lift _ χ.2⟩
  obtain ⟨n, ne, ker⟩ := Ideles.Facts.exists_U_le_ker χ'
  refine ⟨n, ne, fun A q le => ?_⟩
  have e c : χ' (Function.surjInv q.surjective (q.map c)) = χ' c := χ'.1.eq_iff.2 (ker _ (le _ (by simp [Function.surjInv_eq])))
  refine ⟨fun a => χ' (Function.surjInv q.surjective a), isChar_one_iff.2 ⟨?_, by simp, q.surjective.forall₂.2 fun a b => ?_⟩, ?_⟩
  · rw [((q.map.1.isOpenMap_of_sigmaCompact q.surjective q.map.2).isQuotientMap q.map.2 q.surjective).continuous_iff]
    exact (continuous_subtype_val.comp χ'.2).congr fun c => congrArg Subtype.val (e c).symm
  · rw [← map_mul, e, e, e, map_mul, Circle.coe_mul]
  filter_upwards [(Ideal.finite_factors ψ.ne_bot).eventually_cofinite_notMem] with 𝔭 h
  rw [e]
  refine (fin 𝔭 _ (HeckeCharacters₂.coprime_iff.2 h)).trans ?_
  rw [HeckeCharacters₂.ord, Units.val_mk0, HeckeCharacters₂.valued_algebraMap, 𝔭.valuation_of_algebraMap, Ideles.intValuation_uniformiser]; simp

variable [HasCopies L] (fields : HasNumberFields Θ) (P : RayClassTheory.Part div N) {n : ℕ} (C : IdeleCode div n)
include fields C

theorem exists_artin : ∃ (Z' : Flow) (N' : Cover Θ Z') (f : _) (_ : Restricts N' N f) (A : Flow) (q : Ideles.Onto F A) (a : P.S.comap f.1 →ₜ* A),
    Z'.Lie ∧ A.Lie ∧ (∀ c, q.map c = 1 → c ∈ Ideles.U F n) ∧ Values div N' a fun 𝔭 => q.map (primeClass 𝔭) := by
  obtain ⟨A, q, B, code, e⟩ := C.exists_lieCode
  obtain ⟨Z', N', lie, le, m⟩ := code.exists_cover P.factors N P.lie
  obtain ⟨f, r⟩ := exists_restricts N' N le
  obtain ⟨P', mem, -⟩ := P.exists_lift r lie
  obtain ⟨Q, eq, -⟩ := code.exists_part P.factors fields N' m lie
  obtain ⟨a, act⟩ := exists_hom N' m code.uniformContinuous.continuous code.faithful
  have frob := code.frobenius P.factors N' m
  have le : P'.S ≤ Q.S := P'.le_of_most Q.isOpen <| (frob.filter_mono most_le_likely).mono fun x h 𝔭 s u per p => by
    rw [← pnorm_eq s.mem] at p; exact eq ▸ ⟨_, by simp [p], h 𝔭 s u per p⟩
  have := finiteIndex P'.isOpen
  refine ⟨Z', N', f, r, A, q, ?_⟩
  rw [← show P'.S = P.S.comap f.1 from Subgroup.ext mem, le.eq_of_not_lt fun l => (Subgroup.index_strictAnti l).ne (Q.index.trans P'.index.symm), eq]
  refine ⟨a, lie, code.lie, fun c h => C.faithful c fun z => by simp [← e, h], frob.mono fun x h 𝔭 s u per p => ⟨⟨_, by simp [p], h 𝔭 s u per p⟩, ?_⟩⟩
  exact (inv_mul_eq_one.1 <| code.faithful _ (by simp [(act _).1, p]) fun y => by rw [← mul_assoc, ← (act _).2, h 𝔭 s u per p, inv_mul_cancel_right]).symm

variable (div K) in
def Sees (G : Subgroup Y) (n : ℕ) : Prop := ∃ (A : Flow) (q : Ideles.Onto F A) (a : G →ₜ* A),
  A.Lie ∧ (∀ c, q.map c = 1 → c ∈ Ideles.U F n) ∧ Values div K a fun 𝔭 => q.map (primeClass 𝔭)

omit [HasCopies L] fields C in
theorem Sees.comap {S : Subgroup Z} {f} (h : Sees div N S n) (r : Restricts K N f) : Sees div K (S.comap f.1) n :=
  let ⟨A, q, a, lie, ker, val⟩ := h; ⟨A, q, a.comp (restrict f S), lie, ker, val.comap r⟩

theorem eventually_sees : ∀ᶠ K in covers Θ, ∀ f, Restricts K.2 N f → Sees div K.2 (P.S.comap f.1) n := by
  obtain ⟨Z', N', g, r, A, q, a, -, lie, ker, val⟩ := exists_artin fields P C
  filter_upwards [eventually_le_covers N'] with ⟨Y, K⟩ le f (s : Restricts K N f)
  obtain ⟨k, t⟩ := exists_restricts K N' le
  obtain rfl : f = g.comp k := DFunLike.ext _ _ fun u => eq_of_act_eq N (by simp [s.pos_eq, r.pos_eq, t.pos_eq]) fun _ _ _ m =>
    (s.act_eq u m).trans ((r.act_eq _ m).trans (t.act_eq u (r.le m))).symm
  exact Sees.comap (S := P.S.comap g.1) (f := k) ⟨A, q, a, lie, ker, val⟩ t

end Automorphic.Tower

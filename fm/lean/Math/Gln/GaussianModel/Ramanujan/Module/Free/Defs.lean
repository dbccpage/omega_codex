import Gln.GaussianModel.Ramanujan.Module.Free.FlatComplexes
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.SerreTheorems
import Mathlib.CategoryTheory.Triangulated.Adjunction

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits Filter RamanujanBound.Free

class SameChar (B R : Type) [Ring B] [Ring R] : Prop where
  out : ∃ p : ℕ, p.Prime ∧ (p : B) = 0 ∧ (p : R) = 0

namespace Axes
variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {r : ℕ} (𝔸 : Axes 𝒜 r)

def Regular : Prop := ∀ᶠ n : ℤ in atTop, ∀ i, ((ray 𝔸 Nat.cast_zero 0).V.H (i + 1)).deg n = ⊥

section
variable (R : Type) [Ring R] [BigLength R] [SameChar B R]

instance : (𝔸.toSpace.push R).IsRightAdjoint := by
  obtain ⟨p, hp, hB, hR⟩ := SameChar.out (B := B) (R := R)
  have := Fact.mk hp
  have := @ZMod.algebra' R _ _ _ (ringChar.charP R) (ringChar.dvd hR)
  obtain ⟨_, _⟩ := exists_under p 𝔸 hB
  exact (exists_free R 𝔸 hB).1

def free : (space r).Large R ⥤ 𝔸.Large R := (𝔸.toSpace.push R).leftAdjoint

def freeAdj : 𝔸.free R ⊣ 𝔸.toSpace.push R := .ofIsRightAdjoint _

instance : (𝔸.free R).CommShift ℤ := (𝔸.freeAdj R).leftAdjointCommShift ℤ
instance : (𝔸.freeAdj R).CommShift ℤ := (𝔸.freeAdj R).commShift_of_rightAdjoint ℤ
instance : (𝔸.free R).IsTriangulated := (𝔸.freeAdj R).isTriangulated_leftAdjoint

end

variable {𝔸}

theorem Regular.generated (h : 𝔸.Regular) : ∃ M : ℕ, ∀ (R : Type) [Ring R] [BigLength R] [SameChar B R] (E : (space r).Large R),
    Generated (fun F => ∃ n : ℤ, |n| ≤ M ∧ F = ((space r).twist R n).obj E) ((𝔸.toSpace.push R).obj ((𝔸.free R).obj E)) := by
  have key (p : ℕ) (hp : p.Prime) (hB : (p : B) = 0) : ∃ D : Set ℤ, D.Finite ∧ Reach (X := Sp p r) D (ray 𝔸 hB 0).V :=
    have := Fact.mk hp
    reach_finite _ (Eventually.mono h fun _ h i => Ray.H_eq_bot _ _ (h i))
  obtain ⟨D, fin, hD⟩ : ∃ D : Set ℤ, D.Finite ∧ ∀ p : ℕ, p.Prime → ∀ hB : (p : B) = 0, Reach (X := Sp p r) D (ray 𝔸 hB 0).V := by
    obtain _ | _ := subsingleton_or_nontrivial B
    · exact ⟨∅, Set.finite_empty, fun p _ hB P c u => c.retract ⟨0, 0, Variety.Mod.hom_ext' fun n v m =>
        ((ray 𝔸 hB 0).bijOn n).injOn (zero_mem _) m (Subsingleton.elim ..)⟩ (u Empty nofun nofun)⟩
    · choose! D fin hD using key
      by_cases c : (ringChar B).Prime
      · exact ⟨_, fin _ c (ringChar.Nat.cast_ringChar), fun p hp hB => (CharP.ringChar_of_prime_eq_zero hp hB).symm ▸ hD p hp hB⟩
      · exact ⟨∅, Set.finite_empty, fun p hp hB => (c ((CharP.ringChar_of_prime_eq_zero hp hB).symm ▸ hp)).elim⟩
  obtain ⟨M, hM⟩ := (fin.image Int.natAbs).bddAbove
  refine ⟨M, fun R _ _ _ E => ?_⟩
  obtain ⟨p, hp, hB, hR⟩ := SameChar.out (B := B) (R := R)
  have := Fact.mk hp
  have := @ZMod.algebra' R _ _ _ (ringChar.charP R) (ringChar.dvd hR)
  obtain ⟨_, _⟩ := exists_under p 𝔸 hB
  obtain ⟨K, rfl⟩ := Large.exists_Q E
  obtain ⟨P, s, hP, _⟩ := exists_flat p K
  have e := asIso (((space r).LargeLocalisation R).map s)
  obtain ⟨i⟩ := (exists_free R 𝔸 hB).2 _ (𝔸.freeAdj R) P hP
  refine (hP.generated (hD p hp hB) fun n m => .iso (.of ⟨n, ?_, rfl⟩) (((space r).twist R n).mapIso e.symm)).iso
    ((pushFree P.as _).symm ≪≫ (𝔸.toSpace.push R).mapIso ((𝔸.twistZero R).app _ ≪≫ i.symm ≪≫ (𝔸.free R).mapIso e))
  rw [Int.abs_eq_natAbs]; exact Int.ofNat_le.2 (hM ⟨n, m, rfl⟩)

variable {k : Type} [CommRing k] {X : Variety k}

structure Over (𝔸 : Axes 𝒜 r) (S : X.System (Fin (r + 1))) (M : X.Mod) where
  e : B ≃+ M
  mem (n : ℤ) (b : B) : e b ∈ M.deg (n • S.deg) ↔ b ∈ 𝒜 (n • 𝔸.h)
  mul (i) (b : B) : e (𝔸.x i * b) = S.val i • e b

variable {S : X.System (Fin (r + 1))} {M : X.Mod}

theorem Over.regular (o : 𝔸.Over S M) (hS : X.Polarises S.deg) (h : ∀ᶠ n : ℕ in atTop, ∀ i, (M.H (i + 1)).deg (n • S.deg) = ⊥) :
    𝔸.Regular := by
  rw [Regular, ← Nat.map_cast_int_atTop]
  refine h.mono fun n h i => (Ray.H_eq_bot_iff _ S (fun i => hS.irrelevant one_pos (by rw [one_smul]; exact S.mem i)) (M := M) (fun _ => o.e)
    (fun n => o.e.toEquiv.bijOn fun b => by rw [add_zero]; exact o.mem n b) (fun _ => o.mul) _ _).2 ?_
  rw [natCast_zsmul]; exact h i

theorem Over.regular_of_resolved [X.Projective] (o : 𝔸.Over S M) (hS : X.Polarises S.deg)
    (h : ∀ n : ℕ, ∃ l : List X.G, l.length = n ∧ M.Resolved l) : 𝔸.Regular := by
  obtain ⟨c, hc⟩ := X.exists_H_eq_zero
  obtain ⟨l, e, h⟩ := h c
  suffices ∀ᶠ n : ℕ in atTop, ∀ i, c ≤ i + l.length → (M.H (i + 1)).deg (n • S.deg) = ⊥ from o.regular hS (this.mono fun n h i => h i (by omega))
  clear * - hc h hS
  induction l generalizing M with
  | nil => exact .of_forall fun n i l => (Submodule.eq_bot_iff _).2 fun x _ => hc M _ (Nat.le_succ_of_le l) x
  | cons b l ih =>
    obtain ⟨ι, f, null, h⟩ := h
    filter_upwards [ih h, hS.eventually_good X.O (-b)] with n h g i le
    exact Variety.ShortExact.bot₃ (f := Variety.Mod.incl _ f.hom.ker) (g := f) (.ker null)
      (Variety.Mod.H_free_eq_bot.2 fun _ => add_comm (-b) _ ▸ g.higher i) (h _ (by rw [List.length_cons] at le; omega))

end Axes
end RamanujanBound

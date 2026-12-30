import Gln.GaussianModel.Foundations.LargeExtensions.Splitting.Completion
import Gln.GaussianModel.Foundations.LargeExtensions.Splitting.AlgebraicSubspaces
import Gln.GaussianModel.Foundations.LargeExtensions.Splitting.Twist
import Gln.GaussianModel.Foundations.LargeExtensions.Roots.Main

namespace GaussianFoundations.Splitting
open Galois Roots
variable {L Ω : Lin} [World L] [Tensor Ω] [Complete Ω] [Theory] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] {j : SitedFieldEmbedding L Ω} {N : SubField Ω} (E : GalExt ((neutralSubfield L).image j) N G) (s : (Neutral : Class L).HasSwaps)
include E s

theorem C4.exists_extension_galois_neutral (c4 : C4 L) : ∃ (L' : Lin) (_ : World L') (φ : Ext L L') (τ : PartialFieldEmb N L'), (C4 L' ∧ KeepsSlopes φ ∧ φ.Keeps) ∧
    (Neutral : Class L').HasSwaps ∧ (∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, N X → Neutral (τ X)) ∧
      ∀ {ι : Type} [Finite ι] (X : L.Sub ι), τ (j X) = φ X := by
  refine exists_extension_of_compositum_degrees E s (fun x => (E.fixed_iff.1 ⟨_, c4.neutral_of_algebraic E s x, rfl⟩).2) (fun M _ _ φ => C4 M ∧ KeepsSlopes φ ∧ φ.Keeps)
    fun {M _ _ _ _ ρ u T i N} o n f c m gen h => ?_
  obtain ⟨_, inv, φ, q, -, div, l, same⟩ := Roots.exists_degrees o n f c gen h
  let a : Leg ⟨i, ρ, N, f, fun x => φ.neutral_iff.1 (q ▸ l x)⟩ := ⟨u, T, c, o, n, m⟩
  have gives g : (a.copy g).Gives φ := by
    have k {ι : Type} [Finite ι] {Y : M.Sub ι} (y : On (g '' T)ᶜ Y) :
        (Bdl (φ ((a.copy g).av Y)) ↔ Bdl Y) ∧ (Bdl Y → ∀ D, deg D (φ ((a.copy g).av Y)) = deg D Y) := by
      rw [show ∀ X : L.Sub ι, φ X = i X from fun _ => q ▸ rfl, ← ((a.copy g).hasIntegral y).eq]; exact same g y
    exact ⟨fun y => φ.bdl_iff.symm.trans (k y).1, fun D y b => (φ.deg_eq D (φ.bdl_iff.1 ((k y).1.2 b))).symm.trans ((k y).2 b _)⟩
  have new := Leg.Gives.c4 gives c4 div
  have keeps := Leg.Gives.keepsSlopes gives q
  refine ⟨_, inv, φ, q, ⟨new, keeps, keeps.keeps⟩, l, fun D E _ _ _ _ _ x' x y' y p r => ?_⟩
  let w := new.world fun ι _ _ => let ⟨Φ, p, k⟩ := World.exists_packing (L := L) ι; ⟨φ Φ, p.hom φ.toHom, φ.neutral_iff.2 k⟩
  have k := w.slopes_tens D E x' x y' y p.1 p.2 r.1 r.2 p.le r.le
  exact ⟨w.deg_tens D E x y p.2 r.2, k.1, k.2⟩

theorem exists_extension_neutral_of_infinite_primes (π : PrimeDivisors L ℕ) : ∃ (L' : Lin) (_ : World L') (φ : Ext L L') (τ : PartialFieldEmb N L'), φ.Keeps ∧ (Neutral : Class L').HasSwaps ∧
    (∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, N X → Neutral (τ X)) ∧ ∀ {ι : Type} [Finite ι] (X : L.Sub ι), τ (j X) = φ X :=
  let ⟨L', w, φ, τ, k, h⟩ := (c4_of_primes π).exists_extension_galois_neutral E s; ⟨L', w, φ, τ, k.2.2, h⟩

end GaussianFoundations.Splitting

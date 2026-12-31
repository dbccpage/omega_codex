import Gln.Motives.AbelianVarieties.ClassicalResults.Families.Properties.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.Properties.HilbertIrreducibility

noncomputable section
namespace AbelianMotives.ClassicalResults₂
open MvPolynomial ShtukaTheory.Abelian

variable {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ} {X : Family ℓ g}

theorem Family.Level.irreducible (L : Family.Level X) : Family.Irreducible X := by
  obtain ⟨k, Y, -, prime, e, -⟩ := L 0
  rw [Family.Irreducible, ← e]
  exact Ideal.IsPrime.comap _

theorem Family.Level.monodromy (L : Family.Level X) : Family.Monodromy X := by
  intro K _ j f hf
  obtain ⟨k, Y, pt, prime, e, int, h⟩ := L j
  have mem (G : MvPolynomial (Fin X.m) ℚ) : rename Sum.inl (map (algebraMap ℚ Qbar) G) ∈ Y ↔ G ∈ X.base :=
    (SetLike.ext_iff.1 e _).trans (SetLike.ext_iff.1 (comap_map_Qbar X.base) G)
  obtain ⟨x, on, ne, tr⟩ := exists_transitive_fibre Y int K.fixingSubgroup_isOpen (mt (mem f).1 hf)
  replace on : X.IsPointOfBase x := fun G z => (aeval_map_algebraMap Qbar x G).symm.trans (on _ ((mem G).2 z))
  refine ⟨x, on, aeval_map_algebraMap Qbar x f ▸ ne, fun s hs => ?_⟩
  obtain ⟨τ, n, fix, move⟩ := tr _ _ (h x on 1 (one_mem _)).1 (h x on s hs).1
  exact ⟨τ, n, fix, (h x on s hs).2 τ fix move⟩

theorem lMonodromy (ℓ : ℕ) [Fact ℓ.Prime] : LMonodromy ℓ := fun _ _ L => ⟨L.irreducible, L.monodromy⟩

end AbelianMotives.ClassicalResults₂

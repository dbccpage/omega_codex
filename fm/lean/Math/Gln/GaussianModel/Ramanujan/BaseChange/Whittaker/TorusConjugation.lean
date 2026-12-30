import Gln.GaussianModel.Ramanujan.BaseChange.PoincareSeries.UnipotentGroup
import Gln.GaussianModel.Ramanujan.Automorphic.Generic.WhittakerLatticeSupport

noncomputable section
namespace RamanujanBound.Change.Whittaker
open RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Lat Matrix
variable {n : ℕ} {R K : Type} [CommRing R] [Field K]

theorem torus_upper (t : Fin n → Kˣ) (y) : torus t * upper y = upper (fun p => t p.1.1 / t p.1.2 * y p : Above n → K) * torus t := by
  ext i j
  simp only [Units.val_mul, torus_val, diagonal_mul, mul_diagonal, upper_apply]
  split_ifs <;> simp [*, field]

theorem upper_unipotent (k) (x : Fin n → Fin n → R) : upper (entries (unipotent k x).1) = unipotent k x :=
  upper_entries (fun i j l => by rw [unipotent_apply]; grind) fun i => by rw [unipotent_apply]; grind

theorem simple_unipotent {i j : Fin n} (e : i.1 + 1 = j) (x : Fin n → Fin n → R) : simple (entries (unipotent j x).1) = x i j := by
  rw [simple, Finset.sum_eq_single_of_mem ⟨(i, j), by grind⟩ (by simpa)]
  · rw [entries, unipotent_apply]; grind
  · rintro ⟨⟨a, b⟩, l⟩ m ne
    simp only [Finset.mem_filter, ne_eq, Subtype.mk.injEq, Prod.mk.injEq] at m ne
    rw [entries, unipotent_apply]; grind

end RamanujanBound.Change.Whittaker

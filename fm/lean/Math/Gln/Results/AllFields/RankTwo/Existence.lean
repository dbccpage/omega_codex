import Gln.Results.AllFields.RankTwo.Main
import Gln.Results.AllFields.RankTwo.DihedralRepresentation

set_option autoImplicit false

theorem SectionsAndComplements.Close.Two.existence : SectionsAndComplements.Close.Two.Existence := fun k _ => by
  have : Infinite (RamanujanSelberg.Pl k) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  obtain ⟨P, Q, ne⟩ := exists_pair_ne (RamanujanSelberg.Pl k)
  obtain ⟨r, i⟩ := exists_irreducible ne
  obtain ⟨f, -, a, -⟩ := (cusp_forms_are_eigenforms k).2.converse r i
  exact ⟨f, a⟩

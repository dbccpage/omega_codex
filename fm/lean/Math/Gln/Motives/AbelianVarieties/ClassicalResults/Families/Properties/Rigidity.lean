import Gln.Motives.AbelianVarieties.ClassicalResults.Families.Properties.Basic
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.Properties.HomomorphismNorm

namespace AbelianMotives.ClassicalResults₂
open ShtukaTheory.Abelian

theorem lRigid (ℓ : ℕ) [Fact ℓ.Prime] : LRigid ℓ := by
  rintro X B ⟨k, -, P⟩ R g g' x y c u e e' hg hg' hx hy h
  have key {n : ℕ} {z : Fin (X n).m → Qbar} (hn : 0 < n) (hz : (X n).IsPointOfBase z) (e : Qbar →+* ℂ) :
      PairedAt (X n) z e (k e) := by
    obtain ⟨ψ, d, hψ⟩ := (B n hn).principal (hz.map e)
    exact ⟨ψ, d, hψ, P e hn hz hψ⟩
  obtain ⟨c', h'⟩ := R e e' hg hg' hx hy h
  exact isHomAt_of_pairedAt ((B g hg).isUnit_betti hx e) ((B g hg).isUnit_betti hx e') (key hg hx e) (key hg' hy e)
    (key hg hx e') (key hg' hy e') h h'

end AbelianMotives.ClassicalResults₂

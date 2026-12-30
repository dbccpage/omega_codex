import Gln.GaussianModel.SteinbergRankThree.Shimura.SpecialPoints.MatchingPairs

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Motives Special

variable [Datum] {Z : Flow} {W : Weil Z} {φ ψ : Z × Addrˣ} {y y' y'' : CMPoint} {g g' : Gt} {x : Special}

theorem Special.smul_point_eq_iff : g • x.point = x.point ↔ ∃ δ : Dˣ, δ.1 ∈ x.pt.field ∧ toGt δ = g := by
  simpa [x.smul_eq_iff, and_comm, eq_comm (a := g)] using CMPoint.eq_iff (g := g) (h := 1) (x := x) (y := x)

theorem Special.point_smul (δ : Dˣ) : (δ • x).point = toGt δ • x.point :=
  ((CMPoint.eq_iff.2 ⟨δ, (one_mul _).symm, rfl⟩).trans (one_smul ..)).symm

namespace Weil

theorem moves_iff : W.Moves φ (g • x.point) y' ↔
    ∃ (g' : Gt) (t : Ideles.Idele x.F), g' • x.point = y' ∧ (φ.1, (t : Ideles.Class x.F)) ∈ (W.artin x.emb).rel ∧ φ.2 * g' = g * x.idele t := by
  refine ⟨?_, fun ⟨g', t, h⟩ => ⟨x, g, g', t, rfl, h⟩⟩
  rintro ⟨x', a, b, t, e, rfl, r, k⟩
  obtain ⟨γ, rfl, rfl⟩ := CMPoint.eq_iff.1 e.symm
  have r := W.norm (x.conj γ : x.F →+* (γ • x).F) r
  rw [classNorm_mk, show (γ • x).emb.comp (x.conj γ : x.F →+* (γ • x).F) = x.emb from RingHom.ext (x.emb_conj γ)] at r
  exact ⟨b * toGt γ, _, by rw [point_smul, mul_smul], r, by simp [← mul_assoc, k, idele_smul]⟩

theorem moves_one (g : Gt) (y) : W.Moves (1, g) (g • y) y := by
  obtain ⟨a, x, rfl⟩ := y.exists_eq
  exact ⟨x, g * a, a, 1, mul_smul .., rfl, one_mem _, by simp⟩

theorem idele_mem_pairs {z} {t : Ideles.Idele x.F} (r : (z, (t : Ideles.Class x.F)) ∈ (W.artin x.emb).rel) : (z, x.idele t) ∈ W.pairs :=
  W.mem_pairs.2 ⟨ideleNorm (algebraMap E x.F) t, by simpa [emb_comp] using W.norm (algebraMap E x.F) r, (x.reducedNorm_away_eq_adeleNorm t).symm⟩

theorem Moves.mem_pairs (m : W.Moves φ y y') : φ ∈ W.pairs := by
  obtain ⟨x, a, b, t, -, -, r, k⟩ := m
  simpa [← k] using div_mem (mul_mem (W.one_mem_pairs.2 a.2) (idele_mem_pairs r)) (one_mem_pairs.2 b.2)

theorem Moves.mul (m : W.Moves φ y y') (n : W.Moves ψ y' y'') : W.Moves (φ * ψ) y y'' := by
  obtain ⟨x, a, b, t, e, rfl, r, k⟩ := m
  obtain ⟨c, u, f, s, l⟩ := moves_iff.1 n
  exact ⟨x, a, c, t * u, e, f, mul_mem r s, by rw [Prod.snd_mul, mul_assoc, l, ← mul_assoc, k, map_mul, mul_assoc]⟩

theorem Moves.inv (m : W.Moves φ y y') : W.Moves φ⁻¹ y' y := by
  obtain ⟨x, a, b, t, e, f, r, k⟩ := m
  exact ⟨x, b, a, t⁻¹, f, e, inv_mem r, by simp [inv_mul_eq_iff_eq_mul, ← mul_assoc, k]⟩

theorem Moves.unique (m : W.Moves φ y y') (n : W.Moves φ y y'') : y' = y'' := by
  have k := m.inv.mul n
  rw [inv_mul_cancel] at k
  obtain ⟨x, a, b, t, rfl, rfl, r, k⟩ := k
  obtain ⟨c, rfl⟩ : ∃ c, Ideles.diag c = t := (QuotientGroup.eq_one_iff _).1 ((W.artin x.emb).eq_one r)
  rw [idele_diag, Prod.snd_one, one_mul, ← val_toGt, ← Subgroup.coe_mul] at k
  exact (CMPoint.eq_iff.2 ⟨_, Subtype.ext k, x.smul_eq_iff.2 (by simp)⟩).symm

theorem Moves.smul (m : W.Moves φ y y') (e : g.1 * φ.2 = φ.2 * g') : W.Moves φ (g • y) (g' • y') := by
  obtain ⟨x, a, b, t, rfl, rfl, r, k⟩ := m
  exact ⟨x, g * a, g' * b, t, mul_smul .., mul_smul .., r, by rw [Subgroup.coe_mul, ← mul_assoc, ← e, mul_assoc, k, ← mul_assoc]; rfl⟩

theorem exists_moves (m : φ ∈ W.pairs) (f : φ.1 ∈ (W.artin x.emb).group) (g : Gt) : ∃ y', W.Moves φ (g • x.point) y' := by
  obtain ⟨t, r⟩ := exists_idele.1 f
  have := mul_mem (inv_mem m) (mul_mem (one_mem_pairs.2 g.2) (idele_mem_pairs r))
  exact ⟨_, x, g, ⟨φ.2⁻¹ * (g * x.idele t), by simpa [Prod.mul_def] using this⟩, t, rfl, rfl, r, mul_inv_cancel_left ..⟩

end Weil
end SteinbergRankThree

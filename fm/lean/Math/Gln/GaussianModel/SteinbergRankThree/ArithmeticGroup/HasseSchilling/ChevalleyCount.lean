import Gln.GaussianModel.Foundations.ArtinReciprocity.HerbrandQuotient

namespace SteinbergRankThree.Hasse
open Subgroup GaussianFoundations.Artin

variable {G M P : Type*} [Group G] [Fintype G] [CommGroup M] [CommGroup P]
  [MulDistribMulAction G M] [MulDistribMulAction G P] (σ : G)

theorem genus {d : M →* P} (hd : ∀ (g : G) x, d (g • x) = g • d x) {W : Subgroup M} {D : Subgroup P} (sW : Stable G W) (sD : Stable G D)
    (le : W.map d ≤ D) (fin : (W.map d).relIndex D ≠ 0)
    (h90 : W ⊓ (nrm G).ker ≤ W.map (dif σ)) (hE : h1 σ (W ⊓ d.ker) = h0 σ (W ⊓ d.ker) ∧ h0 σ (W ⊓ d.ker) ≠ 0)
    (eq : (W.map (nrm G) ⊓ d.ker).relIndex (W ⊓ d.ker ⊓ (dif σ).ker) =
      ((W ⊓ (dif σ).ker).map d ⊔ D.map (nrm G)).relIndex (D ⊓ (dif σ).ker)) :
    ((W ⊓ (dif σ).ker).map d).comap (nrm G) ⊓ D ≤ W.map d ⊔ D.map (dif σ) := by
  have snake (f : M →* M) (f' : P →* P) (c : ∀ x, d (f x) = f' (d x)) :
      ((W ⊓ f.ker).map d).relIndex (W.map d ⊓ f'.ker) = ((W ⊓ d.ker).map f).relIndex (W.map f ⊓ d.ker) := by
    have a : W.map d ⊓ f'.ker = (W ⊓ (d.comp f).ker).map d := by ext; simp; grind
    have b : W.map f ⊓ d.ker = (W ⊓ (d.comp f).ker).map f := by ext; simp; grind
    rw [a, b, ← relIndex_comap, ← relIndex_comap, comap_map_eq, comap_map_eq, ← inf_relIndex_right, ← inf_assoc,
      sup_inf_assoc_of_le _ inf_le_left, ← inf_relIndex_right (_ ⊔ _), ← inf_assoc (_ ⊔ _),
      sup_inf_assoc_of_le (z := W) _ inf_le_left, sup_comm, inf_comm d.ker, inf_comm f.ker]
  have sQ : Stable G (W.map d) := by rintro g _ ⟨x, m, rfl⟩; exact ⟨_, sW g x m, hd g x⟩
  have e90 := h90.antisymm (sW.dif_le σ)
  set Q := W.map d
  set R := (W ⊓ (dif σ).ker).map d
  have RQ : R ≤ Q ⊓ (dif σ).ker := by
    rintro _ ⟨x, ⟨m, k : _ = _⟩, rfl⟩; exact ⟨⟨x, m, rfl⟩, by simp [← map_dif σ hd, k]⟩
  have QD := inf_le_inf_right (dif σ).ker le
  have s1 : R.relIndex (Q ⊓ (dif σ).ker) = h1 σ (W ⊓ d.ker) := by
    rw [snake _ _ (map_dif σ hd), ← e90, h1, inf_right_comm]
  have s2 : h1 σ Q * (W.map (nrm G) ⊓ d.ker).relIndex (W ⊓ d.ker ⊓ (dif σ).ker) = h0 σ (W ⊓ d.ker) := by
    have : Q.map (dif σ) = (W ⊓ (nrm G).ker).map d := by
      rw [e90, map_map, map_map]; congr 1; ext; simp [map_dif σ hd]
    rw [h1, this, snake _ _ (map_nrm hd)]
    refine relIndex_mul_relIndex _ _ _ ?_ ((inf_le_inf_right _ (sW.nrm_le σ)).trans (inf_right_comm ..).le)
    rintro _ ⟨x, ⟨m, k : _ = _⟩, rfl⟩; exact ⟨⟨x, m, rfl⟩, by simp [map_nrm hd, k]⟩
  have dD : D.map (dif σ) ≤ D := (sD.dif_le σ).trans inf_le_left
  have l1 : Q.map (dif σ) ≤ Q ⊓ D.map (dif σ) := le_inf ((sQ.dif_le σ).trans inf_le_left) (map_mono le)
  have split := relIndex_split (dif σ) le
  set a := (Q ⊓ (dif σ).ker).relIndex (D ⊓ (dif σ).ker)
  have co : (Q ⊔ D.map (dif σ)).relIndex D ∣ a * h1 σ Q := by
    have x := relIndex_mul_relIndex Q _ D le_sup_left (sup_le le dD)
    rw [relIndex_sup_left] at x
    rw [← relIndex_mul_relIndex _ _ _ l1 inf_le_right, inf_relIndex_right] at split
    rw [h1, ← relIndex_mul_relIndex _ _ _ l1 (inf_le_inf_left _ ((sD.dif_le σ).trans inf_le_right)), ← mul_assoc]
    exact (dvd_of_eq (mul_left_cancel₀ (left_ne_zero_of_mul (x ▸ fin)) (by linarith))).mul_right _
  have a0 : a * h1 σ Q ≠ 0 := mul_ne_zero (left_ne_zero_of_mul (split ▸ fin)) (left_ne_zero_of_mul (s2 ▸ hE.2))
  have nr : R.relIndex (R ⊔ D.map (nrm G)) = a * h1 σ Q := by
    refine mul_right_cancel₀ (right_ne_zero_of_mul (s2 ▸ hE.2)) ?_
    rw [mul_assoc, s2, eq, ← hE.1, ← s1, mul_comm a, relIndex_mul_relIndex _ _ _ RQ QD,
      relIndex_mul_relIndex R _ _ le_sup_left (sup_le (RQ.trans QD) (sD.nrm_le σ))]
  rw [relIndex_sup_left, ← relIndex_comap, ← inf_relIndex_right] at nr
  have l2 : Q ⊔ D.map (dif σ) ≤ R.comap (nrm G) ⊓ D := by
    refine le_inf (sup_le ?_ ?_) (sup_le le dD)
    · rintro _ ⟨x, m, rfl⟩; exact ⟨_, sW.nrm_le σ ⟨x, m, rfl⟩, map_nrm hd x⟩
    · rintro _ ⟨x, m, rfl⟩; simp
  rw [← relIndex_mul_relIndex _ _ _ l2 inf_le_right, nr] at co
  exact relIndex_eq_one.1 (Nat.dvd_one.1 ((mul_dvd_mul_iff_right a0).1 (by rwa [one_mul])))

theorem exists_zpow {H K : Subgroup M} {g x : M} (z : H.relIndex K ≠ 0) (hg : g ∈ K) (h : ∀ n : ℕ, g ^ n ∈ H → H.relIndex K ∣ n)
    (hx : x ∈ K) : ∃ k : ℤ, x / g ^ k ∈ H := by
  have c : H.relIndex K = Nat.card (K.map (QuotientGroup.mk' H)) := by rw [← relIndex_ker, QuotientGroup.ker_mk']
  rw [c] at z h
  have := Nat.finite_of_card_ne_zero z
  have le : zpowers (g : M ⧸ H) ≤ K.map (QuotientGroup.mk' H) := zpowers_le.2 ⟨g, hg, rfl⟩
  have e := eq_of_le_of_card_ge le (Nat.dvd_antisymm (h _ ((QuotientGroup.eq_one_iff _).1 (by simp))) (card_dvd_of_le le)).le
  obtain ⟨k, e⟩ := e.ge ⟨x, hx, rfl⟩
  exact ⟨k, QuotientGroup.eq_iff_div_mem.1 e.symm⟩

end SteinbergRankThree.Hasse

import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.TorsionAndRegularity
import Gln.ForMathlib.Compatibility.Lemmas

noncomputable section
namespace Classicality
namespace DichotomyOverBaseChange

theorem notMemMul {S : Type} [CommRing S] (z : Ideal S) [z.IsPrime] {a b : S} (ha : a ∉ z) (hb : b ∉ z) :
    a * b ∉ z := fun h => ((inferInstance : z.IsPrime).mem_or_mem h).elim ha hb

def mulSet {T : Type} [CommRing T] (z : Ideal T) [z.IsPrime] (s : T) : Submonoid T where
  carrier := {c | ∃ b ∉ z, ∃ e : ℕ, c = b * s ^ e}
  one_mem' := ⟨1, fun h => (inferInstance : z.IsPrime).ne_top ((Ideal.eq_top_iff_one z).mpr h), 0, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨b, hb, e, rfl⟩ ⟨b', hb', e', rfl⟩
    exact ⟨b * b', notMemMul z hb hb', e + e', by ring⟩

theorem torsLift {T S : Type} [CommRing T] [CommRing S] (ρ₀ : T →+* S) (z : Ideal T) [z.IsPrime]
    (z₂ : Ideal S) [z₂.IsPrime] (s : T) (Pc : Type) [AddCommGroup Pc] [Module T Pc] [Module S Pc]
    (hint : ρ₀.IsIntegral) (hc : ∀ b (x : Pc), b • x = ρ₀ b • x)
    (huniq : ∀ z' : Ideal S, z'.IsPrime → z'.comap ρ₀ = z → ¬ ZeroAt z' Pc → z' = z₂)
    (ht : TorsAt z₂ (ρ₀ s) Pc) : TorsAt z s Pc := by
  by_contra h
  simp only [TorsAt] at h
  push Not at h
  obtain ⟨x, hx⟩ := h
  let J : Ideal T := LinearMap.ker (LinearMap.toSpanSingleton T Pc x)
  have hJ : ∀ a, a ∈ J ↔ a • x = 0 := fun a => by simp [J]
  have hd : Disjoint (J : Set T) (mulSet z s) := by
    rw [Set.disjoint_left]
    rintro c hc' ⟨b, hb, e, rfl⟩
    exact hx b hb e ((hJ _).mp hc')
  obtain ⟨q, hq, hJq, hqd⟩ := Ideal.exists_le_prime_disjoint J (mulSet z s) hd
  have hqz : q ≤ z := by
    intro a ha
    by_contra haz
    exact Set.disjoint_left.mp hqd ha ⟨a, haz, 0, by simp⟩
  have hsq : s ∉ q := by
    intro hs
    exact Set.disjoint_left.mp hqd hs ⟨1, fun h1 => (inferInstance : z.IsPrime).ne_top ((Ideal.eq_top_iff_one z).mpr h1), 1, by simp⟩
  let _ : Algebra T S := ρ₀.toAlgebra
  have : Algebra.IsIntegral T S := ⟨fun y => hint y⟩
  let JS : Ideal S := LinearMap.ker (LinearMap.toSpanSingleton S Pc x)
  have hJS : ∀ a, a ∈ JS ↔ a • x = 0 := fun a => by simp [JS]
  have h1 : JS.comap (algebraMap T S) ≤ q := by
    intro b hb
    apply hJq
    rw [hJ, hc]
    exact (hJS _).mp hb
  obtain ⟨q', hq'1, hq'2, hq'3⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral q JS h1
  have h2 : q'.comap (algebraMap T S) ≤ z := by rw [hq'3]; exact hqz
  obtain ⟨z', hz'1, hz'2, hz'3⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral z q' h2
  have hnz : ¬ ZeroAt z' Pc := by
    intro h0
    obtain ⟨c, hcz, hcx⟩ := h0 x
    exact hcz (hz'1 (hq'1 ((hJS c).mpr hcx)))
  have hzz : z' = z₂ := huniq z' hz'2 hz'3 hnz
  obtain ⟨c, hcz, e, hce⟩ := ht x
  have hm : c * ρ₀ s ^ e ∈ q' := hq'1 ((hJS _).mpr hce)
  rcases hq'2.mem_or_mem hm with h3 | h3
  · exact hcz (hzz ▸ hz'1 h3)
  · apply hsq
    have h4 : ρ₀ s ∈ q' := hq'2.mem_of_pow_mem e h3
    rw [← hq'3]
    exact h4

theorem rangeNonzero {T S : Type} [CommRing T] [CommRing S] (ρ₀ : T →+* S) (z : Ideal T) [z.IsPrime]
    (z₂ : Ideal S) [z₂.IsPrime] (Pc P : Type) [AddCommGroup Pc] [Module T Pc] [Module S Pc]
    [AddCommGroup P] [Module T P] [Module S P] (κ : Pc →ₗ[S] P) (κT : Pc →ₗ[T] P) (hk : ∀ y, κT y = κ y)
    (hz : z₂.comap ρ₀ = z) (hc : ∀ b (x : P), b • x = ρ₀ b • x) (hnz : ¬ ZeroAt z₂ P)
    (hq : ZeroAt z₂ (P ⧸ LinearMap.range κ)) : ¬ ZeroAt z (LinearMap.range κT) := by
  intro h
  apply hnz
  intro x
  obtain ⟨c, hcz, hcx⟩ := hq (Submodule.Quotient.mk x)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hcx
  obtain ⟨y, hy⟩ := hcx
  obtain ⟨b, hbz, hby⟩ := h ⟨c • x, y, by rw [hk, hy]⟩
  have hby' : b • (c • x) = 0 := congrArg Subtype.val hby
  refine ⟨ρ₀ b * c, ?_, ?_⟩
  · intro hm
    rcases (inferInstance : z₂.IsPrime).mem_or_mem hm with h1 | h1
    · exact hbz (by rw [← hz]; exact h1)
    · exact hcz h1
  · rw [mul_smul, ← hc, hby']

end DichotomyOverBaseChange

theorem dichotomyThreeRings_holds : Classicality.T.DichotomyThreeRings := by
  intro hD A T _ _ _ α p z _ hp S _ ρ₀ z₂ _ s Nc N' N Pc P Nc' _ _ _ _ _ _ _ _ _ _ _ _ _ _ i j π δ ρ κ
    hint hz hcP hcPP hs hfin hij hpd hjk hNc hreg huniq htors hnz hq
  let κT : Pc →ₗ[T] P :=
    { toFun := κ, map_add' := κ.map_add,
      map_smul' := fun b x => by simp only [RingHom.id_apply]; rw [hcP, κ.map_smul, hcPP] }
  exact hD A T α p z hp s Nc N' N Pc P Nc' i j π δ ρ κT hs hfin hij hpd hjk hNc hreg
    (DichotomyOverBaseChange.torsLift ρ₀ z z₂ s Pc hint hcP huniq htors)
    (DichotomyOverBaseChange.rangeNonzero ρ₀ z z₂ Pc P κ κT (fun _ => rfl) hz hcPP hnz hq)

theorem regM_holds : Classicality.T.RegularityInDegreeSucc := ScalarTowerMapTorsion.regularityInDegreeSucc_of_homScalar ScalarTowerMapTorsion.homScal

end Classicality

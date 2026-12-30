import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.LocalStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.PurityAndConjugation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.BlockWeights
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.CharacterWeights
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.FrobeniusFlagSummand
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.CrystallineTensorProducts
section

open scoped Classical

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace WeightSumSeparation

theorem exists_eq_add_of_mem_sumset {s t : Multiset ℤ} {x : ℤ} (h : x ∈ PolarisedDeformation.multisetSumset s t) : ∃ a ∈ s, ∃ z ∈ t, x = a + z := by
  unfold PolarisedDeformation.multisetSumset at h
  simp only [Multiset.mem_bind, Multiset.mem_map] at h
  obtain ⟨a, ha, z, hz, rfl⟩ := h
  exact ⟨a, ha, z, hz, rfl⟩

theorem sumset_map_add_left₅ (f T : Multiset ℤ) (s : ℤ) :
    PolarisedDeformation.multisetSumset (f.map (· + s)) T = (PolarisedDeformation.multisetSumset f T).map (· + s) := by
  unfold PolarisedDeformation.multisetSumset
  rw [Multiset.bind_map, Multiset.map_bind]
  refine congrArg (Multiset.bind f) (funext fun a => ?_)
  rw [Multiset.map_map]
  refine congrArg (fun g => Multiset.map g T) (funext fun z => ?_)
  simp only [Function.comp]
  ring

theorem sumM_finset_sum_left {ι : Type} (F : ι → Multiset ℤ) (T : Multiset ℤ) (S : Finset ι) :
    PolarisedDeformation.multisetSumset (∑ k ∈ S, F k) T = ∑ k ∈ S, PolarisedDeformation.multisetSumset (F k) T := by
  refine Finset.induction_on S ?_ ?_
  · simp [PolarisedDeformation.multisetSumset]
  · intro a S ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    unfold PolarisedDeformation.multisetSumset
    rw [Multiset.add_bind]

theorem nodup_finsetSum_of_disjoint {ι : Type} (G : ι → Multiset ℤ) (S : Finset ι) (h1 : ∀ k ∈ S, (G k).Nodup)
    (h2 : ∀ k ∈ S, ∀ k' ∈ S, k ≠ k' → ∀ x ∈ G k, x ∉ G k') : (∑ k ∈ S, G k).Nodup := by
  revert h1 h2
  refine Finset.induction_on S ?_ ?_
  · intro _ _
    simp
  · intro a S ha ih h1 h2
    rw [Finset.sum_insert ha, Multiset.nodup_add]
    refine ⟨h1 a (Finset.mem_insert_self _ _), ih (fun k hk => h1 k (Finset.mem_insert_of_mem hk))
      (fun k hk k' hk' hne => h2 k (Finset.mem_insert_of_mem hk) k' (Finset.mem_insert_of_mem hk') hne),
      Multiset.disjoint_left.2 fun {x} hx hx' => ?_⟩
    obtain ⟨k, hk, hxk⟩ := Multiset.mem_sum.1 hx'
    exact h2 a (Finset.mem_insert_self _ _) k (Finset.mem_insert_of_mem hk) (fun h => ha (h ▸ hk)) x hx hxk

theorem nodup_sum_shifted_blocks {ι : Type} [Fintype ι] (f : ι → Multiset ℤ) (T : Multiset ℤ) (s : ι → ℤ) (C : ℤ)
    (h1 : ∀ k, (PolarisedDeformation.multisetSumset (f k) T).Nodup) (hf : ∀ k, ∀ x ∈ f k, |x| ≤ C) (hT : ∀ z ∈ T, |z| ≤ C)
    (hs : ∀ k k', k ≠ k' → 4 * C < |s k - s k'|) :
    (PolarisedDeformation.multisetSumset (∑ k, (f k).map (· + s k)) T).Nodup := by
  rw [sumM_finset_sum_left]
  refine nodup_finsetSum_of_disjoint _ _ (fun k _ => ?_) (fun k _ k' _ hne x hx hx' => ?_)
  · rw [sumset_map_add_left₅]
    exact (h1 k).map (add_left_injective _)
  · rw [sumset_map_add_left₅] at hx hx'
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨y', hy', hyy⟩ := Multiset.mem_map.1 hx'
    obtain ⟨a, ha, z, hz, rfl⟩ := exists_eq_add_of_mem_sumset hy
    obtain ⟨a', ha', z', hz', rfl⟩ := exists_eq_add_of_mem_sumset hy'
    have hss := hs k k' hne
    have e1 := abs_le.1 (hf k a ha)
    have e2 := abs_le.1 (hf k' a' ha')
    have e3 := abs_le.1 (hT z hz)
    have e4 := abs_le.1 (hT z' hz')
    rcases lt_abs.1 hss with h | h <;> linarith

theorem sep (D K m a b e u u' g g' d d' : ℤ) (hK : 0 ≤ K) (hD : 0 ≤ D) (ha0 : 0 ≤ a) (hu : |u - u'| ≤ K)
    (hgg : |g - g'| ≤ 2 * m) (hd : d = 1 ∨ d = -1) (hd' : d' = 1 ∨ d' = -1) (hne : u ≠ u' ∨ g ≠ g' ∨ d ≠ d')
    (ha : D < a) (hb : K * a + D < b) (he : b * (2 * m) + K * a + D < e) :
    D < |a * u + b * g + e * d - (a * u' + b * g' + e * d')| := by
  have hKa : 0 ≤ K * a := mul_nonneg hK ha0
  have hb0 : 0 ≤ b := by linarith
  have hX : |a * (u - u')| ≤ K * a := by
    rw [abs_mul, abs_of_nonneg ha0, mul_comm K a]
    exact mul_le_mul_of_nonneg_left hu ha0
  have hY : |b * (g - g')| ≤ b * (2 * m) := by
    rw [abs_mul, abs_of_nonneg hb0]
    exact mul_le_mul_of_nonneg_left hgg hb0
  obtain ⟨hX1, hX2⟩ := abs_le.1 hX
  obtain ⟨hY1, hY2⟩ := abs_le.1 hY
  have eq : a * u + b * g + e * d - (a * u' + b * g' + e * d') = a * (u - u') + b * (g - g') + e * (d - d') := by ring
  rw [eq]
  by_cases hdd : d = d'
  · subst hdd
    have h0 : e * (d - d) = 0 := by ring
    rw [h0, add_zero]
    by_cases hg : g = g'
    · subst hg
      have h1 : b * (g - g) = 0 := by ring
      rw [h1, add_zero]
      have hu1 : u ≠ u' := by
        rcases hne with h | h | h
        · exact h
        · exact absurd rfl h
        · exact absurd rfl h
      have hl : a ≤ |a * (u - u')| := by
        rw [abs_mul, abs_of_nonneg ha0]
        exact le_mul_of_one_le_right ha0 (Int.one_le_abs (sub_ne_zero.2 hu1))
      linarith
    · have hl : b ≤ |b * (g - g')| := by
        rw [abs_mul, abs_of_nonneg hb0]
        exact le_mul_of_one_le_right hb0 (Int.one_le_abs (sub_ne_zero.2 hg))
      rcases le_abs.1 hl with h | h
      · rw [lt_abs]; left; linarith
      · rw [lt_abs]; right; linarith
  · rcases hd with rfl | rfl <;> rcases hd' with rfl | rfl
    · exact absurd rfl hdd
    · rw [lt_abs]; left; linarith
    · rw [lt_abs]; right; linarith
    · exact absurd rfl hdd

theorem sep_mul (D W t : ℤ) (ht : 1 ≤ t) (h : D < |W|) : D < |t * W| := by
  rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℤ) ≤ t)]
  exact lt_of_lt_of_le h (le_mul_of_one_le_left (abs_nonneg W) ht)

end WeightSumSeparation
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace DistinctWeightsAtEmbedding
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N

theorem distinct_weight_sums_of_bounds {p c c₂ : ℕ} [Fact p.Prime] (σ₁ : Fin c → G) (σ₂ : Fin c₂ → G) (bu bg bd : (Qb →+* Ql p) → ℤ)
    (t a b e m : ℕ) (C K : ℤ) (ν νA : HodgeTateWeightFamily p) (j : Qb →+* Ql p) (u : Fin c → ℤ) (hu : Function.Injective u)
    (hK : ∀ i i', |u i - u i'| ≤ K) (hK0 : 0 ≤ K) (hC : 0 ≤ C)
    (hbu : ∀ i y, bu (j.comp (prG σ₁ σ₂ (i, y) : Qb →+* Qb)) = u i)
    (hbg : ∀ i y, ∃ l : ℕ, l < m ∧ bg (j.comp (prG σ₁ σ₂ (i, y) : Qb →+* Qb)) = 2 * (l : ℤ) - (m - 1))
    (hbd : ∀ i y, bd (j.comp (prG σ₁ σ₂ (i, y) : Qb →+* Qb)) = 1 ∨ bd (j.comp (prG σ₁ σ₂ (i, y) : Qb →+* Qb)) = -1)
    (hinj : ∀ i y y', bg (j.comp (prG σ₁ σ₂ (i, y) : Qb →+* Qb)) = bg (j.comp (prG σ₁ σ₂ (i, y') : Qb →+* Qb)) →
      bd (j.comp (prG σ₁ σ₂ (i, y) : Qb →+* Qb)) = bd (j.comp (prG σ₁ σ₂ (i, y') : Qb →+* Qb)) → y = y')
    (hν : ∀ j', ∀ x ∈ ν j', |x| ≤ C) (hA : ∀ z ∈ νA j, |z| ≤ C) (hnd : ∀ j', (multisetSumset (ν j') (νA j)).Nodup)
    (ht : 1 ≤ t) (ha : 4 * C < a) (hb : K * a + 4 * C < b) (he : (b : ℤ) * (2 * m) + K * a + 4 * C < e) :
    (multisetSumset (inducedWeights (prG σ₁ σ₂) (fun j => (ν j).map (· + (((t * a : ℕ) : ℤ) * bu j + (t * b : ℕ) * bg j +
      (t * e : ℕ) * bd j))) j) (νA j)).Nodup := by
  refine WeightSumSeparation.nodup_sum_shifted_blocks (fun k => ν (j.comp (prG σ₁ σ₂ k : Qb →+* Qb))) (νA j)
    (fun k => ((t * a : ℕ) : ℤ) * bu (j.comp (prG σ₁ σ₂ k : Qb →+* Qb)) +
      (t * b : ℕ) * bg (j.comp (prG σ₁ σ₂ k : Qb →+* Qb)) + (t * e : ℕ) * bd (j.comp (prG σ₁ σ₂ k : Qb →+* Qb)))
    C (fun k => hnd _) (fun k => hν _) hA ?_
  rintro ⟨i, y⟩ ⟨i', y'⟩ hne
  obtain ⟨l, hl, hg⟩ := hbg i y
  obtain ⟨l', hl', hg'⟩ := hbg i' y'
  rw [hbu i y, hbu i' y']
  have key : ((t * a : ℕ) : ℤ) * u i + (t * b : ℕ) * bg (j.comp (prG σ₁ σ₂ (i, y) : Qb →+* Qb)) +
      (t * e : ℕ) * bd (j.comp (prG σ₁ σ₂ (i, y) : Qb →+* Qb)) - (((t * a : ℕ) : ℤ) * u i' +
      (t * b : ℕ) * bg (j.comp (prG σ₁ σ₂ (i', y') : Qb →+* Qb)) + (t * e : ℕ) * bd (j.comp (prG σ₁ σ₂ (i', y') : Qb →+* Qb)))
      = (t : ℤ) * ((a : ℤ) * u i + (b : ℤ) * bg (j.comp (prG σ₁ σ₂ (i, y) : Qb →+* Qb)) +
        (e : ℤ) * bd (j.comp (prG σ₁ σ₂ (i, y) : Qb →+* Qb)) - ((a : ℤ) * u i' +
        (b : ℤ) * bg (j.comp (prG σ₁ σ₂ (i', y') : Qb →+* Qb)) + (e : ℤ) * bd (j.comp (prG σ₁ σ₂ (i', y') : Qb →+* Qb)))) := by
    push_cast
    ring
  rw [key]
  refine WeightSumSeparation.sep_mul _ _ _ (by exact_mod_cast ht) (WeightSumSeparation.sep (4 * C) K m a b e _ _ _ _ _ _ hK0 (by linarith)
    (by positivity) (hK i i') ?_ (hbd i y) (hbd i' y') ?_ ha hb he)
  · rw [hg, hg']
    exact abs_le.2 ⟨by omega, by omega⟩
  · by_cases hii : i = i'
    · subst hii
      have hyy : y ≠ y' := fun h => hne (h ▸ rfl)
      by_cases hgg : bg (j.comp (prG σ₁ σ₂ (i, y) : Qb →+* Qb)) = bg (j.comp (prG σ₁ σ₂ (i, y') : Qb →+* Qb))
      · exact Or.inr (Or.inr fun hd => hyy (hinj i y y' hgg hd))
      · exact Or.inr (Or.inl hgg)
    · exact Or.inl (hu.ne hii)

end DistinctWeightsAtEmbedding
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace WeightGridNodup
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW)

theorem exists_bound_deRham_weights {p m : ℕ} [Fact p.Prime] {M : Fld} (fd : FiniteDimensional ℚ M) {r : Rep m (Ol p)} {μ : HodgeTateWeightFamily p}
    (hr : IsRep (Gal M) r) (hW : DrW M μ r) : ∃ C : ℤ, 0 ≤ C ∧ ∀ j, ∀ x ∈ μ j, |x| ≤ C :=
  WeightBoundRestriction.bd_of_res M fd μ fun j j' h => by
    rw [DeRhamBoundProof.mu_eq fd hr hW j, DeRhamBoundProof.mu_eq fd hr hW j']
    congr 1
    ext a
    exact h a a.2

theorem nodup_grid (m : ℕ) :
    (((Multiset.range m).map fun l : ℕ => 2 * (l : ℤ) - (m - 1)) ×ˢ ({-1, 1} : Multiset ℤ)).Nodup := by
  refine Multiset.Nodup.product ((Multiset.nodup_range m).map fun l l' h => ?_) (by decide)
  omega

theorem shape {c₂ m : ℕ} (f : Fin c₂ → ℤ × ℤ)
    (hf : (Finset.univ.val.map f) = ((Multiset.range m).map fun l : ℕ => 2 * (l : ℤ) - (m - 1)) ×ˢ ({-1, 1} : Multiset ℤ)) :
    (∀ y, ∃ l : ℕ, l < m ∧ (f y).1 = 2 * (l : ℤ) - (m - 1)) ∧ (∀ y, (f y).2 = 1 ∨ (f y).2 = -1) ∧
      ∀ y y', (f y).1 = (f y').1 → (f y).2 = (f y').2 → y = y' := by
  have hm : ∀ y, f y ∈ ((Multiset.range m).map fun l : ℕ => 2 * (l : ℤ) - (m - 1)) ×ˢ ({-1, 1} : Multiset ℤ) :=
    fun y => hf ▸ Multiset.mem_map_of_mem f (Finset.mem_univ y)
  refine ⟨fun y => ?_, fun y => ?_, fun y y' h1 h2 => ?_⟩
  · obtain ⟨l, hl, e⟩ := Multiset.mem_map.1 (Multiset.mem_product.1 (hm y)).1
    exact ⟨l, Multiset.mem_range.1 hl, e.symm⟩
  · have h2 := (Multiset.mem_product.1 (hm y)).2
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h2
    exact h2.symm
  · exact Multiset.inj_on_of_nodup_map (hf ▸ nodup_grid m) y (Finset.mem_univ y) y' (Finset.mem_univ y')
      (Prod.ext h1 h2)

end WeightGridNodup

theorem inducedWeightsEventuallyNodup_of (_ : DrL) : DeRhamWeightShiftStatements.InducedWeightsEventuallyNodup := by
  intro p c N m _ ι L M₁ M _ σ₁ σ₂ B₀ bu bg bd t θ X X' A ν ν' νA h
  obtain ⟨C1, hC1, b1⟩ := WeightGridNodup.exists_bound_deRham_weights h.fl₁.fdM.1.fd h.rX h.dX
  obtain ⟨C2, hC2, b2⟩ := WeightGridNodup.exists_bound_deRham_weights h.fl₁.fdM.1.fd h.rX' h.dX'
  obtain ⟨C3, hC3, b3⟩ := WeightGridNodup.exists_bound_deRham_weights h.fl₁.fdL.1.fd h.rA fun P hP hp => (h.pA P hP hp).2
  obtain ⟨Bc, hBc⟩ := DeRhamReciprocity.F.WeightBoundCore.mu_bd h.fl.fdM h.wt.wu
  have hbu : ∀ j, |bu j| ≤ (Bc : ℤ) := fun j => hBc j (bu j) (Multiset.mem_singleton_self _)
  obtain ⟨C, hCd⟩ : ∃ C : ℤ, C = C1 + C2 + C3 := ⟨_, rfl⟩
  have hC : 0 ≤ C := by linarith
  have ht : 1 ≤ t := h.ch.pos
  have hy0 : 0 < 2 * (c * N) := Nat.mul_pos two_pos (Nat.mul_pos h.c0 h.n0)
  refine ⟨(4 * C + 1).toNat, fun a ha => ⟨(2 * (Bc : ℤ) * a + 4 * C + 1).toNat, fun b hb _ =>
    ⟨((b : ℤ) * (2 * ((c * N : ℕ) : ℤ)) + 2 * (Bc : ℤ) * a + 4 * C + 1).toNat, fun e he j => ?_⟩⟩⟩
  have ha' : 4 * C < a := by
    have h1 := Int.self_le_toNat (4 * C + 1)
    have h2 : (((4 * C + 1).toNat : ℕ) : ℤ) ≤ a := by exact_mod_cast ha
    linarith
  have hb' : 2 * (Bc : ℤ) * a + 4 * C < b := by
    have h1 := Int.self_le_toNat (2 * (Bc : ℤ) * a + 4 * C + 1)
    have h2 : (((2 * (Bc : ℤ) * a + 4 * C + 1).toNat : ℕ) : ℤ) ≤ b := by exact_mod_cast hb
    linarith
  have he' : (b : ℤ) * (2 * ((c * N : ℕ) : ℤ)) + 2 * (Bc : ℤ) * a + 4 * C < e := by
    have h1 := Int.self_le_toNat ((b : ℤ) * (2 * ((c * N : ℕ) : ℤ)) + 2 * (Bc : ℤ) * a + 4 * C + 1)
    have h2 : ((((b : ℤ) * (2 * ((c * N : ℕ) : ℤ)) + 2 * (Bc : ℤ) * a + 4 * C + 1).toNat : ℕ) : ℤ) ≤ e := by
      exact_mod_cast he
    linarith
  obtain ⟨P, hP, hp, hj⟩ := (PadicHodge.trans p).ind j
  obtain ⟨u, hu, hloc, -⟩ := h.wt.loc P hP hp
  have hK : ∀ i i', |u i - u i'| ≤ 2 * (Bc : ℤ) := fun i i' => by
    rw [← (hloc j hj i).1 ⟨0, hy0⟩, ← (hloc j hj i').1 ⟨0, hy0⟩]
    have := abs_sub (bu (j.comp (prG σ₁ σ₂ (i, ⟨0, hy0⟩) : Qb →+* Qb))) (bu (j.comp (prG σ₁ σ₂ (i', ⟨0, hy0⟩) : Qb →+* Qb)))
    linarith [hbu (j.comp (prG σ₁ σ₂ (i, ⟨0, hy0⟩) : Qb →+* Qb)), hbu (j.comp (prG σ₁ σ₂ (i', ⟨0, hy0⟩) : Qb →+* Qb))]
  have hsh := fun i => WeightGridNodup.shape _ (hloc j hj i).2
  have hA : ∀ z ∈ νA j, |z| ≤ C := fun z hz => by linarith [b3 j z hz]
  exact ⟨DistinctWeightsAtEmbedding.distinct_weight_sums_of_bounds σ₁ σ₂ bu bg bd t a b e (c * N) C (2 * (Bc : ℤ)) ν νA j u hu hK (by positivity) hC
      (fun i y => (hloc j hj i).1 y) (fun i => (hsh i).1) (fun i => (hsh i).2.1) (fun i => (hsh i).2.2)
      (fun j' x hx => by linarith [b1 j' x hx]) hA (fun j' => (h.nd j' j).1) ht ha' hb' he',
    DistinctWeightsAtEmbedding.distinct_weight_sums_of_bounds σ₁ σ₂ bu bg bd t a b e (c * N) C (2 * (Bc : ℤ)) ν' νA j u hu hK (by positivity) hC
      (fun i y => (hloc j hj i).1 y) (fun i => (hsh i).1) (fun i => (hsh i).2.1) (fun i => (hsh i).2.2)
      (fun j' x hx => by linarith [b2 j' x hx]) hA (fun j' => (h.nd j' j).2) ht ha' hb' he'⟩

end DeRhamReciprocity.DeRhamPotentialAutomorphy

end
end
section

open scoped Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace LocalTypeRestriction

variable {p : ℕ} [Fact p.Prime]

theorem isWeilDeligne_mono₂ {n : ℕ} {H H' : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p n}
    {r : PadicHodge.Γ p → Matrix (Fin n) (Fin n) (PadicHodge.Qp p)} {N : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)}
    (h : PadicHodge.IsWeilDeligneRepOf H ρ r N) (hle : H' ≤ H) (ho : IsOpen (H' : Set (PadicHodge.Γ p))) : PadicHodge.IsWeilDeligneRepOf H' ρ r N := by
  obtain ⟨⟨_, hm, hc⟩, K, W, hK, hKH, ha, hN, hr⟩ := h
  refine ⟨⟨ho, fun a ha' b hb => hm a (hle ha') b (hle hb), hc.mono hle⟩, K ⊓ H', W, ?_, inf_le_right,
    fun g hg => ha g (Subgroup.mem_inf.1 hg).1, hN, fun g hg => hr g (hle hg)⟩
  rw [Subgroup.coe_inf]
  exact hK.inter ho

theorem localType_mono {n : ℕ} {H H' : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p n} {J : Matrix (Fin n) (Fin n) ℤ}
    (h : SemistableCompatibility.TyL J H ρ) (hle : H' ≤ H) (ho : IsOpen (H' : Set (PadicHodge.Γ p))) : SemistableCompatibility.TyL J H' ρ := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r, isWeilDeligne_mono₂ hr hle ho⟩

theorem zero_kronecker_one {a b : ℕ} :
    SemistableCompatibility.reindexedKronecker₂ (0 : Matrix (Fin a) (Fin a) (Qp p)) (1 : Matrix (Fin b) (Fin b) (Qp p)) = 0 := by
  ext i j; simp [SemistableCompatibility.reindexedKronecker₂]

theorem map_intCast_one_kronecker {a b : ℕ} (J : Matrix (Fin b) (Fin b) ℤ) :
    (SemistableCompatibility.reindexedKronecker₂ (1 : Matrix (Fin a) (Fin a) ℤ) J).map (Int.castRingHom (Qp p)) =
      SemistableCompatibility.reindexedKronecker₂ 1 (J.map (Int.castRingHom (Qp p))) := by
  ext i j
  simp only [SemistableCompatibility.reindexedKronecker₂, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  split_ifs <;> simp

theorem intL_of_isTen {a b : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p a} {ρ' : LRep p b} {τ : LRep p (a * b)}
    (ht : SemistableCompatibility.IsTensorOn Set.univ ρ ρ' τ) (h : IsIntegralRepOn H ρ) (h' : IsIntegralRepOn H ρ') : IsIntegralRepOn H τ := by
  intro g hg i j
  rw [ht g (Set.mem_univ g)]
  simp only [SemistableCompatibility.reindexedKronecker₂, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  rw [norm_mul]
  exact mul_le_one₀ (h g hg _ _) (norm_nonneg _) (h' g hg _ _)

theorem tau_props (hS : SemistableCompatibility.T.SemistableLocalLaws) {n₀ m G : ℕ} {H : Subgroup (Γ p)} {C : LRep p m}
    {J : Matrix (Fin m) (Fin m) ℤ} {χ : Fin n₀ → Γ p → (Qp p)ˣ} {τ : LRep p (n₀ * m)}
    (hC : SemistableCompatibility.IsRealisedByMonodromyDatum H C J G) (hχ : SemistableCompatibility.IsClusteredCrystallineTuple H m G χ) (ht : SemistableCompatibility.IsTensorOn Set.univ (dgL χ) C τ) :
    SSt H τ ∧ SemistableCompatibility.TyL (SemistableCompatibility.reindexedKronecker₂ 1 J) H τ ∧ IsIntegralRepOn H τ := by
  obtain ⟨sC, iC, tC, -⟩ := hC
  obtain ⟨a, ca, iχ, -⟩ := hχ
  have o : IsOpen (H : Set (Γ p)) := sC.1.1
  have cr : Crys H (dgL χ) := ((PadicHodge.local_admissibility_laws p).diag n₀ H χ o).1.mpr fun l => (ca l).1
  obtain ⟨sχ, r0, hr0⟩ := SemistableCompatibility.RestrictedTypeWeight.semistable_and_type_zero_of_crystalline (hS p).1 (PadicHodge.weilDeligne_laws (p := p)) (hS p).2.1 cr
  obtain ⟨r, hr⟩ := tC
  have htH : SemistableCompatibility.IsTensorOn (H : Set (Γ p)) (dgL χ) C τ := fun g _ => ht g (Set.mem_univ g)
  have hw := (hS p).2.1.tens _ _ H _ _ τ _ _ _ _ htH hr0 hr
  rw [Matrix.map_zero _ (map_zero _), zero_kronecker_one, zero_add] at hw
  refine ⟨(hS p).1.tens _ _ H _ _ τ htH sχ sC, ⟨fun g => SemistableCompatibility.reindexedKronecker₂ (r0 g) (r g), ?_⟩, intL_of_isTen ht iχ iC⟩
  rw [map_intCast_one_kronecker]
  exact hw

end LocalTypeRestriction
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace LocalRelationConjugation
open DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamWeightShiftStatements

variable {p : ℕ} [Fact p.Prime]

theorem rel_move (hS : SemistableCompatibility.T.SemistableLocalLaws) {n : ℕ} {L : Fld} [FiniteDimensional ℚ L] {P : Ideal Zb}
    {j : Qb →+* Qp p} (hj : PadicHodge.Ind j P) {R : Rep n (Ol p)} (hR : IsRep (Gal L) R) {s : G} (hs : s ∈ Gal L)
    {K : Matrix (Fin n) (Fin n) ℤ} {τ : LRep p n} {H : Subgroup (Γ p)} (sτ : SSt H τ) (tτ : SemistableCompatibility.TyL K H τ)
    (iτ : IsIntegralRepOn H τ) (hrel : SemistableCompatibility.OrbitConnected K (localPullbackRep j R) τ) : SemistableCompatibility.OrbitConnected K (localPullbackRep (j.comp (s : Qb →+* Qb)) R) τ := by
  have hRL := (hS p).2.2.1
  obtain ⟨H2, -, s2, t2, -, -⟩ := hRL.wt n K τ _ H sτ tτ iτ (hRL.symm n K _ _ hrel)
  have o2 : IsOpen ((H2 ⊓ localGaloisComap j L P : Subgroup (Γ p)) : Set (Γ p)) := by
    rw [Subgroup.coe_inf]; exact s2.1.1.inter (LarsenPink.isOpen_localGaloisSubgroup hj L)
  have s3 : SSt (H2 ⊓ localGaloisComap j L P) (localPullbackRep j R) :=
    ((PadicHodge.local_admissibility_laws p).res n H2 _ _ _ 1 1 o2 (fun γ hγ => by simpa using hγ.1) (fun γ _ => by simp)).2.1 s2
  have t3 : SemistableCompatibility.TyL K (H2 ⊓ localGaloisComap j L P) (localPullbackRep j R) := LocalTypeRestriction.localType_mono t2 inf_le_left o2
  have c : SemistableCompatibility.AreLatticesInSemistableOfType K (localPullbackRep j R) (localPullbackRep (j.comp (s : Qb →+* Qb)) R) :=
    ⟨_, gen R s⁻¹, s3, t3, integral_pullback₅ _ _, integral_pullback₅ _ _, fun γ hγ => by
      have := SemistableCompatibility.RelationConjugationTransport.pull_conj hj hR (Subgroup.inv_mem _ hs) hγ.2
      simpa using this⟩
  exact Relation.ReflTransGen.trans (hRL.symm n K _ _ (Relation.ReflTransGen.single (Or.inl c))) hrel

theorem localBaseConditionAt_comp (hS : SemistableCompatibility.T.SemistableLocalLaws) {n₀ m : ℕ} {L : Fld} [FiniteDimensional ℚ L] {P P' : Ideal Zb}
    {j : Qb →+* Qp p} (hj : PadicHodge.Ind j P) {R' R : Rep (n₀ * m) (Ol p)} (hR : IsRep (Gal L) R)
    (hR' : IsRep (Gal L) R') {s : G} (hs : s ∈ Gal L) (h : LocalBaseConditionAt R' R P j) :
    LocalBaseConditionAt R' R P' (j.comp (s : Qb →+* Qb)) := by
  obtain ⟨H, C, J, Gn, χ, χ', hC, hχ, hχ', hrel⟩ := h
  refine ⟨H, C, J, Gn, χ, χ', hC, hχ, hχ', fun τ τ' ht ht' => ?_⟩
  obtain ⟨r1, r2⟩ := hrel τ τ' ht ht'
  obtain ⟨a1, b1, c1⟩ := LocalTypeRestriction.tau_props hS hC hχ ht
  obtain ⟨a2, b2, c2⟩ := LocalTypeRestriction.tau_props hS hC hχ' ht'
  exact ⟨rel_move hS hj hR hs a1 b1 c1 r1, rel_move hS hj hR' hs a2 b2 c2 r2⟩

theorem isRep_cast {K : Subgroup G} {a b : ℕ} (e : a = b) {R : Rep a (Ol p)} (h : IsRep K R) :
    IsRep K (e ▸ R) := by
  subst e; exact h

theorem stAt_move (hS : SemistableCompatibility.T.SemistableLocalLaws) {c N m : ℕ} {L M : Fld} [FiniteDimensional ℚ L] {σ₁ : Fin c → G}
    {σ₂ : Fin (2 * (c * N)) → G} {θ : ℕ → ℕ → ℕ → G → (Ol p)ˣ} {X X' : Rep N (Ol p)} {A : Rep m (Ol p)}
    (hA : IsRep (Gal L) A) {a b e : ℕ} {P P' : Ideal Zb} {j : Qb →+* Qp p} (hj : PadicHodge.Ind j P) {s : G}
    (hs : s ∈ Gal L) (h : StAt p c N m L M σ₁ σ₂ θ X X' A a b e P j) :
    StAt p c N m L M σ₁ σ₂ θ X X' A a b e P' (j.comp (s : Qb →+* Qb)) := by
  intro N'' eB ρ B hρ hB rρ rB hh
  exact localBaseConditionAt_comp hS hj (isRep_cast hh (PolarisedDeformation.kf.isRep_tensorRep_of_isRep rρ hA)) (isRep_cast hh (PolarisedDeformation.kf.isRep_tensorRep_of_isRep rB hA)) hs
    (h N'' eB ρ B hρ hB rρ rB hh)

end LocalRelationConjugation
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace EmbeddingFiniteCover

variable {p : ℕ} [Fact p.Prime]

def rsL (L : Fld) (j : Qb →+* Qp p) : L →ₐ[ℚ] Qp p := j.toRatAlgHom.comp L.val

theorem exists_gal_comp_of_restrict_eq {L : Fld} {j j' : Qb →+* Qp p} (h : rsL L j = rsL L j') :
    ∃ s ∈ Gal L, j' = j.comp (s : Qb →+* Qb) := by
  obtain ⟨s, rfl⟩ := PadicHodge.exists_comp j j'
  refine ⟨s, ?_, rfl⟩
  rw [Gal, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have e := congrArg (fun f => f ⟨x, hx⟩) h
  apply j.injective
  exact e.symm

def Gd (p : ℕ) [Fact p.Prime] (q : Ideal Zb × (Qb →+* Qp p)) : Prop :=
  q.1.IsMaximal ∧ (p : Zb) ∈ q.1 ∧ PadicHodge.Ind q.2 q.1

def pick (L : Fld) (e : L →ₐ[ℚ] Qp p) : Option (Ideal Zb × (Qb →+* Qp p)) :=
  if h : ∃ q, Gd p q ∧ rsL L q.2 = e then some (Classical.choose h) else none

theorem pick_spec {L : Fld} {e : L →ₐ[ℚ] Qp p} {q : Ideal Zb × (Qb →+* Qp p)} (h : pick L e = some q) :
    Gd p q ∧ rsL L q.2 = e := by
  unfold pick at h
  split_ifs at h with hh
  obtain rfl := Option.some.inj h
  exact Classical.choose_spec hh

theorem finite_cover {L : Fld} [FiniteDimensional ℚ L] :
    ∃ S : List (Ideal Zb × (Qb →+* Qp p)), (∀ x ∈ S, Gd p x) ∧
      ∀ q, Gd p q → ∃ x ∈ S, ∃ s ∈ Gal L, q.2 = x.2.comp (s : Qb →+* Qb) := by
  have : Finite (L →ₐ[ℚ] Qp p) := inferInstance
  have : Fintype (L →ₐ[ℚ] Qp p) := Fintype.ofFinite _
  refine ⟨(Finset.univ : Finset (L →ₐ[ℚ] Qp p)).toList.filterMap (pick L), ?_, ?_⟩
  · intro x hx
    obtain ⟨e, -, he⟩ := List.mem_filterMap.1 hx
    exact (pick_spec he).1
  · intro q hq
    have hh : ∃ q', Gd p q' ∧ rsL L q'.2 = rsL L q.2 := ⟨q, hq, rfl⟩
    have hp : pick L (rsL L q.2) = some (Classical.choose hh) := by unfold pick; rw [dif_pos hh]
    exact ⟨_, List.mem_filterMap.2 ⟨_, Finset.mem_toList.2 (Finset.mem_univ _), hp⟩,
      exists_gal_comp_of_restrict_eq (Classical.choose_spec hh).2⟩

end EmbeddingFiniteCover
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace DeRhamWeightShiftStatements

theorem finitelyManyPlacesSuffice_of (hS : SemistableCompatibility.T.SemistableLocalLaws) : FinitelyManyPlacesSuffice := by
  intro p c N m _ ι L M₁ M _ σ₁ σ₂ B₀ bu bg bd t θ X X' A ν ν' νA hH
  have : FiniteDimensional ℚ L := hH.fl₁.fdL.1.fd
  obtain ⟨S, hS1, hS2⟩ := EmbeddingFiniteCover.finite_cover (p := p) (L := L)
  refine ⟨S, hS1, fun P j hP hp hj => ?_⟩
  obtain ⟨x, hx, s, hs, hjx⟩ := hS2 (P, j) ⟨hP, hp, hj⟩
  refine ⟨x, hx, fun a b e h => ?_⟩
  have hm := LocalRelationConjugation.stAt_move hS hH.rA (hS1 x hx).2.2 (P' := P) hs h
  have hjx' : j = x.2.comp (s : Qb →+* Qb) := hjx
  rw [hjx']
  exact hm

end DeRhamWeightShiftStatements
end DeRhamReciprocity.DeRhamPotentialAutomorphy

end
end
section

namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace TwistedWeightBlockBounds

theorem bind_sum {c : ℕ} (f : Fin c → Multiset ℤ) (g : ℤ → Multiset ℤ) (s : Multiset (Fin c)) :
    (s.map f).sum.bind g = s.bind fun w => (f w).bind g := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Multiset.add_bind, ih]

theorem sumset_map_add_const₂ (M T : Multiset ℤ) (u : ℤ) :
    PolarisedDeformation.multisetSumset (M.map (· + u)) T = (PolarisedDeformation.multisetSumset M T).map (· + u) := by
  unfold PolarisedDeformation.multisetSumset
  rw [Multiset.bind_map, Multiset.map_bind]
  congr 1
  funext a
  rw [Multiset.map_map]
  congr 1
  funext x
  simp only [Function.comp]
  ring

theorem sumset_sum_map_add_eq_bind {c : ℕ} (M : Fin c → Multiset ℤ) (T : Multiset ℤ) (u : Fin c → ℤ) :
    PolarisedDeformation.multisetSumset (∑ w, (M w).map (· + u w)) T = Finset.univ.val.bind fun w => (PolarisedDeformation.multisetSumset (M w) T).map (· + u w) := by
  rw [Finset.sum_eq_multiset_sum]
  have h := bind_sum (fun w => (M w).map (· + u w)) (fun a => T.map (a + ·)) Finset.univ.val
  unfold PolarisedDeformation.multisetSumset at *
  rw [h]
  congr 1
  funext w
  exact sumset_map_add_const₂ (M w) T (u w)

theorem mem_sh {M T : Multiset ℤ} {u z : ℤ} (h : z ∈ (PolarisedDeformation.multisetSumset M T).map (· + u)) :
    ∃ a ∈ M, ∃ y ∈ T, z = a + y + u := by
  simp only [PolarisedDeformation.multisetSumset, Multiset.mem_map, Multiset.mem_bind] at h
  obtain ⟨_, ⟨a, ha, y, hy, rfl⟩, rfl⟩ := h
  exact ⟨a, ha, y, hy, rfl⟩

theorem nodup_tw {c : ℕ} (M : Fin c → Multiset ℤ) (T : Multiset ℤ) (u : Fin c → ℤ) (C : ℤ)
    (hM : ∀ w, ∀ x ∈ M w, |x| ≤ C) (hT : ∀ (_ : Fin c), ∀ x ∈ T, |x| ≤ C) (hn : ∀ w, (PolarisedDeformation.multisetSumset (M w) T).Nodup)
    (hu : ∀ w w', w ≠ w' → 4 * C < |u w - u w'|) : (PolarisedDeformation.multisetSumset (∑ w, (M w).map (· + u w)) T).Nodup := by
  rw [sumset_sum_map_add_eq_bind, Multiset.nodup_bind]
  refine ⟨fun w _ => (hn w).map (add_left_injective (u w)), ?_⟩
  refine Multiset.Nodup.pairwise ?_ Finset.univ.nodup
  intro w _ w' _ hne
  simp only [Function.onFun]
  rw [Multiset.disjoint_left]
  intro z hz hz'
  obtain ⟨a, ha, y, hy, rfl⟩ := mem_sh hz
  obtain ⟨a', ha', y', hy', he⟩ := mem_sh hz'
  have h1 := abs_le.mp (hM w a ha)
  have h2 := abs_le.mp (hT w y hy)
  have h3 := abs_le.mp (hM w' a' ha')
  have h4 := abs_le.mp (hT w' y' hy')
  have e : u w - u w' = a' + y' - a - y := by linarith
  have hb : |u w - u w'| ≤ 4 * C := by
    rw [e]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have := hu w w' hne
  linarith

theorem bound_tw {c : ℕ} (M : Fin c → Multiset ℤ) (T : Multiset ℤ) (u : Fin c → ℤ) (C U : ℤ)
    (hM : ∀ w, ∀ x ∈ M w, |x| ≤ C) (hT : ∀ (_ : Fin c), ∀ x ∈ T, |x| ≤ C) (hU : ∀ w, |u w| ≤ U) :
    ∀ x ∈ PolarisedDeformation.multisetSumset (∑ w, (M w).map (· + u w)) T, -(2 * C + U) ≤ x ∧ x ≤ 2 * C + U := by
  intro x hx
  rw [sumset_sum_map_add_eq_bind, Multiset.mem_bind] at hx
  obtain ⟨w, _, hx⟩ := hx
  obtain ⟨a, ha, y, hy, rfl⟩ := mem_sh hx
  have h1 := abs_le.mp (hM w a ha)
  have h2 := abs_le.mp (hT w y hy)
  have h3 := abs_le.mp (hU w)
  constructor <;> linarith

end TwistedWeightBlockBounds
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end

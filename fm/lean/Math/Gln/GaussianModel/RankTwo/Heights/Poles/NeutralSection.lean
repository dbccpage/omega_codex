import Gln.GaussianModel.MaassForms.Variety.Divisor.GeneralSection

namespace RankTwoForms.Heights.Poles
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Lin.Sub Set Maass Hall Hulls
open Fractions hiding pow_unit exists_automorphism exists_moved exists_section_of_corank exists_section

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k₀ k : SubField Ω} {N A : Ω.Sub Unit} {S : Set Site} {ε : ℝ}

theorem exists_automorphism (h₀ : k₀.Rich) (up : k₀ ≤ k) (s : S.Countable) (n₀ : k₀ N) (oN : On S N) (a : old k₀ A) (e : 0 < ε) :
    ∃ (Q G P : _) (ψ : Emb Ω Ω), k₀ G ∧ rk G = exc N A ∧ IsHall S Q N G ε P ∧ dist N (ψ N) + dist A (ψ A) < ε ∧
      (∀ K : Ω.Sub Unit, k K → k (ψ K) ∧ ∃ K', k K' ∧ ψ K' = K) ∧ (∀ X : Ω.Sub Unit, On (S ∪ Q)ᶜ X → ψ X = X) ∧
        ∀ X : Ω.Sub Unit, On Qᶜ X → P (ψ X) := by
  obtain ⟨σ, d, fix⟩ := exists_exchange s s
  obtain ⟨Θ, θ, -, p, near⟩ := swaps_baseConstants h₀.swaps σ ∅ countable_empty (by simp) ((old k₀).perm_mem σ⁻¹ (Class.prod _ (le_baseConstantPart n₀) a)) ε e
  obtain ⟨φ, same⟩ := exists_emb p
  obtain ⟨T, c, oΘ⟩ := exists_on Θ
  rw [dist_comm] at near
  simp only [same, perm_perm_inv, Lax.map_prod, dist_prod] at near
  obtain ⟨Q, G, P, g, rG, -, dQ, hall, mem⟩ := exists_isHall_of_turn (T := T \ S ∪ σ ⁻¹' S) (N' := perm σ⁻¹ N) (ε := ε) h₀ s
    ((c.mono sdiff_subset).union (s.preimage σ.injective)) (by venn d) s (le_baseConstantPart θ) p (On.mono oΘ (by venn)) n₀ oN
    (On.inr (on_perm.1 (by simpa))) (by rw [same]; exact near.trans_le' (by simp)) (exc_nonneg N A) (excess_le_rk₂ N A)
  have packs (X : Ω.Sub Unit) : φ X = pack Θ X := by rw [← same]; ext; simp [mem_turn, mem_pack, Unique.forall_iff]
  refine ⟨_, G, P, φ.comp (perm σ⁻¹), g, rG, hall, near, fun K m => ⟨?_, perm σ (unpack Θ K), k.perm_mem _ (Class.unpack _ (up θ) m), ?_⟩,
    fun X x => ?_, fun X x => ?_⟩ <;> rw [Emb.comp_apply]
  · exact packs _ ▸ Class.pack _ (up θ) (k.perm_mem _ m)
  · rw [perm_inv_perm, packs, p.packs.pack_unpack]
  · rw [On.fixed x fun y m => Equiv.Perm.inv_eq_iff_eq.2 (fix y (by venn m)).symm, ← same]
    exact p.pack_left (On.indep x oΘ (by venn))
  · refine same (perm σ⁻¹ X) ▸ mem (On.mono (S := σ ⁻¹' (T \ S ∪ σ ⁻¹' S ∪ Q)ᶜ) ?_ fun y => ?_)
    · rwa [← on_image_perm (g := σ), perm_perm_inv, σ.image_preimage]
    have a := fix y; have b := fun h => σ.injective (fix (σ y) h)
    venn a b d dQ

theorem exists_moved (h : k.Rich) (h₀ : k₀.Rich) (up : k₀ ≤ k) (s : S.Countable) (n₀ : k₀ N) (oN : On S N) (a : old k₀ A) (oA : On S A) (e : 0 < ε) :
    ∃ (G N' A' : _) (U : Set Site), U.Countable ∧ k₀ G ∧ G ≤ N ∧ rk G = exc N A ∧ exc G A = exc N A ∧ k N' ∧ dist N N' + dist A A' < ε ∧
      ∀ Y₀ Y₁ B C Λ, On Uᶜ Y₀ → On Uᶜ Y₁ → On Uᶜ B → On Uᶜ C → k Y₀ → k Y₁ → k C → 0 ≤ Λ → ∃ J X,
        IsMinimiser k Λ (Y₁ ⊓ N') (B ⊔ A') J ∧ Λ * exc J (B ⊔ A') ≤ unnormalizedTail k Λ (Y₁ ⊓ N) (B ⊔ A) ∧ k X ∧ On Sᶜ X ∧ X ≤ C ∧
          exc N A * (rk C - rk X) + exc (X ⊓ N) (J ⊔ Y₀ ⊓ N') ≤ exc (C ⊓ (G ⊓ N')) (J ⊔ Y₀ ⊓ N') + 3 * ε * rk C := by
  have n := up n₀
  obtain ⟨Q, G, P, ψ, g, rG, hall, near, const, still, mem⟩ := exists_automorphism h₀ up s n₀ oN a e
  obtain ⟨G', g', le, rG', gen, close⟩ := exists_exact h₀ n₀ a g hall.le
  replace close : exc G (G' ⊓ ψ N) ≤ 2 * ε := by
    have b := hall.near (X := ⊤) (by simp) (mem A (On.compl oA hall.disjoint.symm)) A
    have o := hallSub_off (S := S) (N := N) (r := rk G) (X := ⊤) (J := A) (by simp)
    rw [hallRank] at b; generalize hallSub S N (rk G) ⊤ A = X at b o
    have m := exc_inf_sup_eq_mul_of_indep (Y := X) (B := ⊥) (N := N) (A := A) (by sites) (by sites) (by sites) (by sites)
    simp [pow_unit, rG] at b m
    linarith [excess_inf_le₂ G G' (ψ N), excess_mono₃ hall.le (le_refl (ψ N)), excess_le_dist₂ N (ψ N)]
  obtain ⟨V, v, oV⟩ := exists_on (G' ⊓ ψ N)
  refine ⟨G', ψ N, ψ A, S ∪ Q ∪ V, (s.union hall.countable).union v, g', le, rG', gen, (const _ n).1, near,
    fun Y₀ Y₁ B C Λ o₀ o₁ oB oC y₀ y₁ c l => ?_⟩
  have d := hall.disjoint
  have oG := hall.on_sites
  have j := isMinimiser (k.inf y₁ n) l (B ⊔ A)
  have oJ : On Qᶜ (minimiser k Λ (Y₁ ⊓ N) (B ⊔ A)) := on_minimiser l (by sites) (by sites)
  generalize minimiser k Λ (Y₁ ⊓ N) (B ⊔ A) = J at j oJ
  have eN : Y₁ ⊓ ψ N = ψ (Y₁ ⊓ N) := by rw [Hom.map_inf, still Y₁ (by sites)]
  have eA : B ⊔ ψ A = ψ (B ⊔ A) := by rw [Hom.map_sup, still B (by sites)]
  have eJ : ψ J ⊔ Y₀ ⊓ ψ N = ψ (J ⊔ Y₀ ⊓ N) := by rw [Hom.map_sup, Hom.map_inf, still Y₀ (by sites)]
  refine ⟨ψ J, hallSub S N (rk G) C (ψ (J ⊔ Y₀ ⊓ N)), ?_, by rw [eA, ψ.excess_hom_eq]; exact share_le j,
    hallSub_mem n c (const _ (Class.sup _ j.mem (k.inf y₀ n))).1, hallSub_off (by sites), hallSub_le, ?_⟩
  · rw [eN, eA]
    refine isMinimiser_of_le (const _ j.source).1 l (const _ j.mem).1 (ψ.mono j.le) (le_rawHull fun K m => ?_)
    obtain ⟨K, m', rfl⟩ := (const K m).2
    simpa only [ψ.excess_hom_eq] using j.cost_minimiser_excess_add_le m'
  · have b := hall.hall (X := C) (by sites) (mem (J ⊔ Y₀ ⊓ N) (by sites))
    have t := excess_triangle₄ (C ⊓ G) (C ⊓ (G' ⊓ ψ N)) (ψ (J ⊔ Y₀ ⊓ N))
    have m := exc_inf_pow_eq_rk_mul (X := C) (Q := G) (Q' := G' ⊓ ψ N) (by sites) (On.indep oC oV (by sites))
    simp only [hallRank, pow_unit] at b m
    rw [eJ, ← rG]
    linarith [mul_le_mul_of_nonneg_left close (rk_nonneg C)]

theorem exists_section_of_corank (h : k.Rich) (h₀ : k₀.Rich) (up : k₀ ≤ k) (s : S.Countable) (n₀ : k₀ N) (oN : On S N) (a : old k₀ A) (oA : On S A) (e : 0 < ε) :
    ∃ (G : _) (U : Set Site), U.Countable ∧ S ⊆ U ∧ On U G ∧ k₀ G ∧ G ≤ N ∧ rk G = exc N A ∧ exc G A = exc N A ∧
      ∀ Y₀ Y₁ B Λ, On Uᶜ Y₀ → On Uᶜ Y₁ → On Uᶜ B → k Y₀ → k Y₁ → Y₀ ≤ Y₁ → 0 ≤ Λ → ∃ Y, k Y ∧ On Sᶜ Y ∧ Y₀ ≤ Y ∧ Y ≤ Y₁ ∧
        exc N A * exc Y₁ Y + rawHull k Λ (Y ⊓ N) (B ⊔ A) ≤
          rawHull k Λ (Y₁ ⊓ G ⊔ Y₀ ⊓ N) (B ⊔ A) + unnormalizedTail k Λ (Y₁ ⊓ N) (B ⊔ A) + ε * (3 * exc Y₁ Y₀ + Λ * exc Y₁ B) := by
  have n := up n₀
  obtain ⟨G, N', A', V, v, g, le, rG, gen, n', near, hall⟩ := exists_moved h h₀ up s n₀ oN a oA e
  obtain ⟨D, d, -, -, sD, rD⟩ := h.exists_compl_in (N := N ⊔ N') (le_baseConstantPart (k.inf n n')) (Class.sup _ n n')
  rw [inf_eq_left.2 inf_le_sup] at sD
  rw [excess_of_ge₂ inf_le_sup, ← dist_eq_rk] at rD
  obtain ⟨U, u, sub, oG, oN', oA', oD⟩ := Site.exists_large ((Site.eventually_subset (s.union v)).and ((eventually_on G).and
    ((eventually_on N').and ((eventually_on A').and (eventually_on D)))))
  refine ⟨G, U, u, by sites, oG, g, le, rG, gen, fun Y₀ Y₁ B Λ o₀ o₁ oB y₀ y₁ lY l => ?_⟩
  obtain ⟨C, c, oC, lC, sC, rC⟩ : ∃ C, k C ∧ On Uᶜ C ∧ C ≤ Y₁ ∧ C ⊔ Y₀ = Y₁ ∧ rk C = exc Y₁ Y₀ := by
    obtain ⟨C, c, oC, i⟩ := h.exists_isCompl_off (le_baseConstantPart y₀) u o₀
    have := RankLattice.isModular (α := Ω.Sub Unit)
    have sC : C ⊓ Y₁ ⊔ Y₀ = Y₁ := by rw [sup_comm, ← sup_inf_assoc_of_le _ lY, i.sup_eq_top, top_inf_eq]
    refine ⟨_, k.inf c y₁, Class.inf _ oC o₁, inf_le_right, sC, ?_⟩
    have m := rk_sup_add_inf (C ⊓ Y₁) Y₀
    rw [sC, (i.disjoint.symm.mono_left inf_le_left).eq_bot, rk_bot] at m
    linarith [excess_of_ge₂ lY]
  obtain ⟨J, X, j, tail, x, oX, lX, b⟩ := hall Y₀ Y₁ B C Λ (by sites) (by sites) (by sites) (by sites) y₀ y₁ c l
  clear hall
  refine ⟨X ⊔ Y₀, Class.sup _ x y₀, by sites, le_sup_right, sup_le (lX.trans lC) lY, ?_⟩
  have corank : exc Y₁ (X ⊔ Y₀) ≤ rk C - rk X := by rw [← excess_of_ge₂ lX, ← sC]; exact excess_sup_right_le ..
  have upper := unnormalisedHull_le_of_moved j y₁ d lY sD (On.mono (On.inl oN) sub) oN' (On.mono (On.inl oA) sub) oA' oD o₀ o₁ oB (On.indep_compl oN oX).symm
  have lower := (le_unnormalisedHull_of_moved j (Class.sup _ (k.inf c (k.inf (up g) n')) (k.inf y₀ (k.inf n n')))
    (sup_le (inf_le_inf lC inf_le_right) (inf_le_inf lY inf_le_right)) (On.mono (On.inl oA) sub) oA' o₁ oB).trans
      (unnormalisedHull_mono l le_rfl (sup_le_sup (inf_le_inf lC inf_le_left) (inf_le_inf_left _ inf_le_left)) le_rfl)
  rw [excess_sup_eq_add₅] at lower
  rw [dist_eq_excess_add_excess A, ← rD] at near
  rw [← rC]
  linarith [excess_mono₃ (le_refl (C ⊓ (G ⊓ N'))) (sup_le_sup_left (inf_le_inf_left Y₀ (inf_le_right : N ⊓ N' ≤ N')) J),
    mul_le_mul_of_nonneg_left near.le (mul_nonneg l (exc_nonneg Y₁ B)), mul_le_mul_of_nonneg_left corank (exc_nonneg N A)]

theorem exists_section (h : k.Rich) (h₀ : k₀.Rich) (up : k₀ ≤ k) (s : S.Countable) (n₀ : k₀ N) (oN : On S N) (a : old k₀ A) (oA : On S A) (e : 0 < ε) :
    ∃ (G : _) (U : Set Site), U.Countable ∧ S ⊆ U ∧ On U G ∧ k₀ G ∧ G ≤ N ∧ rk G = exc N A ∧ exc G A = exc N A ∧
      ∀ Y₀ Y₁ B Λ, On Uᶜ Y₀ → On Uᶜ Y₁ → On Uᶜ B → k Y₀ → k Y₁ → Y₀ ≤ Y₁ → 0 ≤ Λ → ∃ Y, k Y ∧ On Sᶜ Y ∧ Y₀ ≤ Y ∧ Y ≤ Y₁ ∧
        exc N A * exc Y₁ Y + rawHull k Λ (Y ⊓ N) (B ⊔ A) ≤ rawHull k Λ (Y₁ ⊓ G ⊔ Y₀ ⊓ N) (B ⊔ A) +
          unnormalizedTail k Λ (Y₁ ⊓ N) (B ⊔ A) + unnormalizedTail k Λ Y₁ B * exc N A + ε * Λ * exc Y₁ B := by
  have n := up n₀
  obtain ⟨G, U, u, sub, oG, g, le, rG, gen, hall⟩ := exists_section_of_corank h h₀ up s n₀ oN a oA (ε := ε / 4) (by positivity)
  refine ⟨G, U, u, sub, oG, g, le, rG, gen, fun Y₀ Y₁ B Λ o₀ o₁ oB y₀ y₁ lY l => ?_⟩
  have j := isMinimiser y₁ l B
  have oJ := on_minimiser (k := k) l o₁ oB
  generalize minimiser k Λ Y₁ B = J at j oJ
  obtain ⟨Y, y, oY, lo, hi, b⟩ := hall (Y₀ ⊔ J) Y₁ B Λ (by sites) o₁ oB (Class.sup _ y₀ j.mem) y₁ (sup_le lY j.le) l
  clear hall
  refine ⟨Y, y, oY, le_sup_left.trans lo, hi, b.trans ?_⟩
  have corank : exc Y₁ (Y₀ ⊔ J) ≤ Λ * exc Y₁ B := (excess_mono₃ le_rfl le_sup_right).trans (j.corank_le_unnormalisedHull.trans (unnormalisedHull_le_mul y₁ l))
  grw [Indep.sup_inf (by sites) (by sites), ← sup_assoc, unnormalisedHull_sup_le l _ (J ⊓ N), unnormalisedHull_le_mul (k.inf j.mem n) l,
    exc_inf_sup_eq_mul_of_indep (by sites) (by sites) (by sites) (by sites), corank]
  linarith [mul_le_mul_of_nonneg_right (share_le j) (exc_nonneg N A)]

end RankTwoForms.Heights.Poles

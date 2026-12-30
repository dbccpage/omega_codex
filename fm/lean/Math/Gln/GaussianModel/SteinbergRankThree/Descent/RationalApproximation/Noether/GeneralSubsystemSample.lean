import Gln.GaussianModel.MaassForms.Variety.Divisor.GeneralSection
import Gln.GaussianModel.MaassForms.Variety.StableHull.Petridis
import Gln.GaussianModel.MaassForms.Variety.Hull.Basic

namespace SteinbergRankThree.Descent.Noether
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Lin.Sub Set Maass Maass.Hall Maass.Hulls Maass.Fractions Maass.Petridis

variable {Ω : Lin} [Tensor Ω] {k₀ k F : SubField Ω} {N A G B J Y Y₀ Y₁ : Ω.Sub Unit} {S U : Set Site} {ε r m t Λ Λ' : ℝ} {M : Sys Ω}

def Samples (k : SubField Ω) (S U : Set Site) (ε r : ℝ) (N A G : Ω.Sub Unit) : Prop :=
  ∀ ⦃Y₀ Y₁ B Λ⦄, On Uᶜ Y₀ → On Uᶜ Y₁ → On Uᶜ B → k Y₀ → k Y₁ → Y₀ ≤ Y₁ → 0 ≤ Λ → ∃ J Y, k J ∧ IsAdmissibleSubspace k S Y₁ Y ∧ Y₀ ≤ Y ∧
    Λ * exc J (B ⊔ A) ≤ rawHull k Λ (Y₁ ⊓ N) (B ⊔ A) + ε * Λ * exc Y₁ B ∧
      r * exc Y₁ Y + exc (Y ⊓ N) J ≤ rawHull k Λ (Y₁ ⊓ G ⊔ Y₀ ⊓ N) (B ⊔ A) + ε * (4 * rk Y₁ + Λ * exc Y₁ B)

structure IsSample (k : SubField Ω) (U : Set Site) (ε m : ℝ) (N A G : Ω.Sub Unit) : Prop where
  countable : U.Countable
  on : On U N ∧ On U A ∧ On U G
  source : k N
  const : k G
  le : G ≤ N
  rk_le : rk G ≤ (m + 1) * exc N A
  excessEqExcess : exc G A = exc N A
  hall : ∃ S ⊆ U, On S N ∧ On S A ∧ Samples k S U ε (m * exc N A) N A G

variable [Complete Ω]

theorem exists_automorphism (h : k₀.Rich) (le : k₀ ≤ k) (s : S.Countable) (n : k₀ N) (oN : On S N) (a : old k₀ A) (e : 0 < ε) (lo : 0 ≤ r) (hi : r ≤ rk N) :
    ∃ (Q G P : _) (ψ : Emb Ω Ω), k₀ G ∧ rk G = r ∧ IsHall S Q N G ε P ∧ dist N (ψ N) + dist A (ψ A) < ε ∧
      (∀ K : Ω.Sub Unit, k K → k (ψ K) ∧ ∃ K', k K' ∧ ψ K' = K) ∧ (∀ X : Ω.Sub Unit, On (S ∪ Q)ᶜ X → ψ X = X) ∧
        ∀ X : Ω.Sub Unit, On Qᶜ X → P (ψ X) := by
  obtain ⟨σ, d, fix⟩ := exists_exchange s countable_empty
  obtain ⟨Θ, θ, off, p, near⟩ := swaps_baseConstants h.swaps σ ∅ countable_empty (by simp) ((old k₀).perm_mem σ⁻¹ (Class.prod _ (le_baseConstantPart n) a)) ε e
  obtain ⟨φ, same⟩ := exists_emb p
  obtain ⟨T, -, c, oΘ⟩ := On.exists_countable off
  rw [dist_comm] at near
  simp only [same, perm_perm_inv, Lax.map_prod, dist_prod] at near
  obtain ⟨Q, G, P, g, rG, -, dQ, hall, mem⟩ := exists_isHall_of_turn (T := T \ S ∪ σ ⁻¹' S) (N' := perm σ⁻¹ N) (ε := ε) h s
    ((c.mono sdiff_subset).union (s.preimage σ.injective)) (by venn d) s (le_baseConstantPart θ) p (On.mono oΘ (by venn)) n oN
    (On.inr (on_perm.1 (by simpa))) (by rw [same]; exact near.trans_le' (by simp)) lo hi
  have packs (X : Ω.Sub Unit) : φ X = pack Θ X := by rw [← same]; ext; simp [mem_turn, mem_pack, Unique.forall_iff]
  refine ⟨_, G, P, φ.comp (perm σ⁻¹), g, rG, hall, near, fun K m => ⟨?_, perm σ (unpack Θ K), k.perm_mem _ (Class.unpack _ (le θ) m), ?_⟩,
    fun X x => ?_, fun X x => ?_⟩ <;> rw [Emb.comp_apply]
  · exact packs _ ▸ Class.pack _ (le θ) (k.perm_mem _ m)
  · rw [perm_inv_perm, packs, p.packs.pack_unpack]
  · rw [On.fixed x fun y m => Equiv.Perm.inv_eq_iff_eq.2 (fix y (by venn m)).symm, ← same]
    exact p.pack_left (On.indep x oΘ (by venn))
  · refine same (perm σ⁻¹ X) ▸ mem (On.mono (S := σ ⁻¹' (T \ S ∪ σ ⁻¹' S ∪ Q)ᶜ) ?_ fun y => ?_)
    · rwa [← on_image_perm (g := σ), perm_perm_inv, σ.image_preimage]
    have a := fix y; have b := fun h => σ.injective (fix (σ y) h)
    venn a b d dQ

theorem samples_self (n : k N) (e : 0 ≤ ε) : Samples k S S ε r N A N := fun Y₀ Y₁ B Λ _ o _ _ y le l => by
  have j := isMinimiser (k.inf y n) l (B ⊔ A)
  have := exc_nonneg Y₁ B; have := rk_nonneg Y₁
  refine ⟨_, Y₁, j.mem, ⟨y, o, le_rfl⟩, le, le_add_of_le_of_nonneg j.mul_share_le (by positivity), le_add_of_le_of_nonneg ?_ (by positivity)⟩
  simpa [sup_eq_left.2 (inf_le_inf_right N le)] using j.corank_le_unnormalisedHull

theorem exists_samples (h : k₀.Rich) (le : k₀ ≤ k) (s : S.Countable) (n : k₀ N) (oN : On S N) (a : old k₀ A) (oA : On S A) (e : 0 < ε) (lo : 0 ≤ r) :
    ∃ (G : _) (U : Set Site), U.Countable ∧ k₀ G ∧ G ≤ N ∧ rk G ≤ r ∧ Samples k S U ε r N A G := by
  obtain hi | hi := le_total (rk N) r
  · exact ⟨N, S, s, n, le_rfl, hi, samples_self (le n) e.le⟩
  obtain ⟨Q, G, P, ψ, g, rfl, hall, near, const, still, mem⟩ := exists_automorphism h le s n oN a e lo hi
  obtain ⟨U, u, sub, oN', oA'⟩ := Site.exists_large ((Site.eventually_subset (s.union hall.countable)).and ((eventually_on (ψ N)).and (eventually_on (ψ A))))
  refine ⟨G, U, u, g, hall.le, le_rfl, fun Y₀ Y₁ B Λ o₀ o₁ oB y₀ y₁ lY l => ?_⟩
  replace n := le n
  have d := hall.disjoint
  have j := isMinimiser (k.inf y₁ n) l (B ⊔ A)
  have oJ : On Qᶜ (minimiser k Λ (Y₁ ⊓ N) (B ⊔ A)) := on_minimiser l (by sites) (by sites)
  generalize minimiser k Λ (Y₁ ⊓ N) (B ⊔ A) = J at j oJ
  have eN : Y₁ ⊓ ψ N = ψ (Y₁ ⊓ N) := by rw [Hom.map_inf, still Y₁ (by sites)]
  have eA : B ⊔ ψ A = ψ (B ⊔ A) := by rw [Hom.map_sup, still B (by sites)]
  have eJ : ψ (J ⊔ Y₀ ⊓ N) = ψ J ⊔ Y₀ ⊓ ψ N := by rw [Hom.map_sup, Hom.map_inf, still Y₀ (by sites)]
  have j' : IsMinimiser k Λ (Y₁ ⊓ ψ N) (B ⊔ ψ A) (ψ J) := by
    rw [eN, eA]
    refine isMinimiser_of_le (const _ j.source).1 l (const _ j.mem).1 (ψ.mono j.le) (le_rawHull fun K m => ?_)
    obtain ⟨K, m', rfl⟩ := (const K m).2
    simpa only [ψ.excess_hom_eq] using j.cost_minimiser_excess_add_le m'
  have b := hall.hall (X := Y₁) (by sites) (mem (J ⊔ Y₀ ⊓ N) (by sites))
  have x : IsAdmissibleSubspace k S Y₁ (hallSub S N (rk G) Y₁ (ψ (J ⊔ Y₀ ⊓ N))) :=
    ⟨hallSub_mem n y₁ (const _ (Class.sup _ j.mem (k.inf y₀ n))).1, hallSub_off (by sites), hallSub_le⟩
  simp only [hallRank, Fractions.pow_unit] at b
  generalize hallSub S N (rk G) Y₁ (ψ (J ⊔ Y₀ ⊓ N)) = X at b x
  obtain ⟨x, oX, lX⟩ := x
  have dN : dist N (ψ N) ≤ ε := by linarith [dist_nonneg (x := A) (y := ψ A)]
  have dA : dist A (ψ A) ≤ ε := by linarith [dist_nonneg (x := N) (y := ψ N)]
  have uA : On U A := by sites
  have uN : On U N := by sites
  have p := exc_nonneg Y₁ B
  refine ⟨ψ J, X ⊔ Y₀, j'.mem, ⟨Class.sup _ x y₀, by sites, sup_le lX lY⟩, le_sup_right, ?_, ?_⟩
  · grw [exc_sup_le_add_mul (j'.le.trans inf_le_left) o₁ oB uA oA', eA, ψ.excess_hom_eq, excess_le_dist₂ (ψ A), dist_comm, dA]
    linarith [j.mul_share_le]
  have move {Y C D : Ω.Sub Unit} (y : On Uᶜ Y) (le : Y ≤ Y₁) (c : On U C) (d : On U D) (near : dist C D ≤ ε) : exc (Y ⊓ C) (Y ⊓ D) ≤ ε * rk Y₁ := by
    have m := exc_inf_pow_eq_rk_mul (On.indep_compl c y).symm (On.indep_compl d y).symm
    simp only [Fractions.pow_unit] at m
    linarith [mul_le_mul ((excess_le_dist₂ C D).trans near) (rk_mono le) (rk_nonneg _) e.le]
  have add (C D E : Ω.Sub Unit) : exc (C ⊔ D) (C ⊔ E) ≤ exc D E := by simpa only [sup_comm] using excess_sup_right_le D E C
  have split : (X ⊔ Y₀) ⊓ N = X ⊓ N ⊔ Y₀ ⊓ N := Indep.sup_inf (by sites) (by sites)
  have lZ : Y₁ ⊓ G ⊔ Y₀ ⊓ N ≤ Y₁ ⊓ N := sup_le (inf_le_inf_left _ hall.le) (inf_le_inf_right _ lY)
  have lower := (le_unnormalisedHull_of_moved j' (k.inf (Class.sup _ (k.inf y₁ (le g)) (k.inf y₀ n)) j'.source) inf_le_right uA oA' o₁ oB).trans
    (unnormalisedHull_mono l le_rfl inf_le_left le_rfl)
  grw [excess_le_dist₂ A, dA] at lower
  rw [eJ, ← excess_of_ge₂ lX] at b
  grw [split, excess_mono₃ (le_refl Y₁) (le_sup_left (a := X) (b := Y₀))]
  linarith [excess_sup_eq_add₅ (X ⊓ N) (ψ J) (Y₀ ⊓ ψ N), excess_sup_eq_add₅ (Y₁ ⊓ G) (ψ J) (Y₀ ⊓ ψ N),
    excess_triangle₄ (X ⊓ N ⊔ Y₀ ⊓ N) (X ⊓ N ⊔ Y₀ ⊓ ψ N) (ψ J), (add (X ⊓ N) ..).trans (move o₀ lY uN oN' dN),
    excess_triangle₄ (Y₁ ⊓ G ⊔ Y₀ ⊓ ψ N) (Y₁ ⊓ G ⊔ Y₀ ⊓ N) (ψ J), (add (Y₁ ⊓ G) ..).trans (move o₀ lY oN' uN (dist_comm N _ ▸ dN)),
    excess_triangle₄ (Y₁ ⊓ G ⊔ Y₀ ⊓ N) ((Y₁ ⊓ G ⊔ Y₀ ⊓ N) ⊓ (Y₁ ⊓ ψ N)) (ψ J), excess_self_inf₃ (Y₁ ⊓ G ⊔ Y₀ ⊓ N) (Y₁ ⊓ ψ N),
    (excess_mono₃ lZ le_rfl).trans (move o₁ le_rfl uN oN' dN)]

theorem exists_isSample (h : k₀.Rich) (le : k₀ ≤ k) (n : k₀ N) (a : old k₀ A) (e : 0 < ε) (lo : 0 ≤ m) : ∃ G U, k₀ G ∧ IsSample k U ε m N A G := by
  obtain ⟨S, s, oN, oA⟩ := Sys.exists_sites N A
  obtain ⟨G, V, v, g, lG, rG, hall⟩ := exists_samples h le s n oN a oA e (mul_nonneg lo (exc_nonneg N A))
  obtain ⟨C, c, lC, rC, gen, -⟩ := exists_exact h n a g lG
  obtain ⟨U, u, sub, oG⟩ := Site.exists_large ((Site.eventually_subset (s.union v)).and (eventually_on (G ⊔ C)))
  refine ⟨G ⊔ C, U, Class.sup _ g c, u, ⟨by sites, by sites, oG⟩, le n, le (Class.sup _ g c), sup_le lG lC,
    by linarith [rk_sup_add_inf G C, rk_nonneg (G ⊓ C)], (excess_mono₃ (sup_le lG lC) le_rfl).antisymm (gen ▸ excess_mono₃ le_sup_right le_rfl),
    S, by sites, oN, oA, fun Y₀ Y₁ B Λ o₀ o₁ oB y₀ y₁ lY l => ?_⟩
  obtain ⟨J, Y, j, y, lo, small, b⟩ := hall (B := B) (by sites) (by sites) (by sites) y₀ y₁ lY l
  exact ⟨J, Y, j, y, lo, small, b.trans (add_le_add_left (unnormalisedHull_mono l le_rfl (sup_le_sup_right (inf_le_inf_left _ le_sup_left) _) le_rfl) _)⟩

theorem exists_slow (h : k.Rich) (s : S.Countable) (n : k N) (j : k J) (oN : On S N) (oA : On S A) (o : On Sᶜ Y₁) (oB : On Sᶜ B) (t : ℝ) :
    ∃ P, k P ∧ P ≤ Y₁ ∧ Tame k (sys N A) (exc J (B ⊔ A)) t (sys P B) ∧ ∀ Y, IsAdmissibleSubspace k S Y₁ Y → t * exc Y P ≤ exc (Y ⊓ N) J := by
  obtain ⟨W, w, wY, wB, wJ⟩ := Site.exists_large ((eventually_on Y₁).and ((eventually_on B).and (eventually_on J)))
  have c : (W ∩ Sᶜ).Countable := w.mono inter_subset_left
  have oJ : On (W ∩ Sᶜ ∪ S) J := On.mono wJ (by venn)
  obtain ⟨P, oP, best⟩ := exists_best k c s (On.inter wY o) oN oJ t
  refine ⟨P, best.mem.1, best.mem.2.2, tame_of_best h c s (by venn) (On.inter wB oB) oN oA oJ n j oP best, fun Y y => ?_⟩
  have := best.le (Y := Y ⊔ P) ⟨Class.sup _ y.1 best.mem.1, Class.sup _ y.2.1 best.mem.2.1, sup_le y.2.2 best.mem.2.2⟩
  rw [scaledRankSubExcess, scaledRankSubExcess, (On.indep_compl oN y.2.1).symm.sup_inf (On.indep_compl oN best.mem.2.1).symm, excess_sup_eq_add₅] at this
  rw [exc]
  linarith [excess_mono₃ (le_refl (Y ⊓ N)) (le_sup_left (a := J) (b := P ⊓ N))]

theorem exists_compl_off (h : k.Rich) (u : U.Countable) (y : k Y) (j : k J) (oY : On Uᶜ Y) (oJ : On Uᶜ J) :
    ∃ C, IsAdmissibleSubspace k U Y C ∧ Y ≤ C ⊔ J ∧ rk C = exc Y J := by
  obtain ⟨C, c, le, -, sup, r⟩ := h.exists_compl_in (le_baseConstantPart j) y
  obtain ⟨g, fix, o⟩ := exists_perm_off_family (X := ![Y, J]) u (by simp [oY, oJ]) fun _ : Unit => C
  simp only [Fin.forall_fin_two, Matrix.cons_val] at fix
  refine ⟨perm g C, ⟨k.perm_mem g c, o (), fix.1 ▸ (perm g).mono le⟩, ?_, by simpa⟩
  simpa only [Hom.map_sup, fix] using (perm g).mono (show Y ≤ C ⊔ J by order)

theorem IsSample.rawHull_general_subsystem_le (g : IsSample k U ε m N A G) (h : k.Rich) (e : 0 ≤ ε) (m0 : 0 ≤ m) (mt : m ≤ t) (l : 0 ≤ Λ) (l' : 0 < Λ')
    (o₀ : On Uᶜ Y₀) (o₁ : On Uᶜ Y₁) (oB : On Uᶜ B) (y₀ : k Y₀) (y₁ : k Y₁) (lY : Y₀ ≤ Y₁) :
    ∃ P z, Sys.IsSub k P (sys Y₁ B) ∧ Tame k (sys N A) z (t * exc N A) P ∧ Λ' * z ≤ rawHull k Λ' (Y₁ ⊓ N) (B ⊔ A) + ε * Λ' * exc Y₁ B ∧
      exc N A * (m * rawHull k Λ Y₁ B + (t - m) * rawHull k Λ Y₀ B) ≤ rawHull k Λ' (Y₁ ⊓ G ⊔ Y₀ ⊓ N) (B ⊔ A) +
        exc N A * (t * Λ * (P.rank + rawHull k Λ' Y₁ B / Λ')) + 9 * ε * Λ' * exc Y₁ B := by
  obtain ⟨S, sub, oN, oA, hall⟩ := g.hall
  have i := isMinimiser y₁ l'.le B
  have oK := on_minimiser (k := k) l'.le o₁ oB
  generalize minimiser k Λ' Y₁ B = K at i oK
  obtain ⟨C₀, ⟨c₀, p₀, l₀⟩, s₀, r₀⟩ := exists_compl_off h g.countable y₀ i.mem o₀ oK
  obtain ⟨C₁, ⟨c₁, p₁, l₁⟩, s₁, r₁⟩ := exists_compl_off h g.countable y₁ i.mem o₁ oK
  have lC : C₀ ⊔ C₁ ≤ Y₁ := by order
  obtain ⟨J, Y, j, y, lo, small, b⟩ := hall p₀ (Class.sup _ p₀ p₁) oB c₀ (Class.sup _ c₀ c₁) le_sup_left l'.le
  obtain ⟨P, p, lP, tame, grow⟩ := exists_slow (Y₁ := C₀ ⊔ C₁) (B := B) h (g.countable.mono sub) g.source j oN oA (by sites) (by sites) (t * exc N A)
  have rank := excess_mono₃ lC (le_refl B)
  have size : rk (C₀ ⊔ C₁) ≤ 2 * (Λ' * exc Y₁ B) := by
    linarith [rk_sup_add_inf C₀ C₁, rk_nonneg (C₀ ⊓ C₁), excess_mono₃ lY (le_refl K), i.corank_le_unnormalisedHull, unnormalisedHull_le_mul (A := B) y₁ l'.le]
  grw [rank, unnormalisedHull_mono l'.le le_rfl (inf_le_inf_right N lC) le_rfl] at small
  grw [rank, size, unnormalisedHull_mono l'.le le_rfl (sup_le_sup (inf_le_inf_right G lC) (inf_le_inf_right N l₀)) le_rfl] at b
  refine ⟨_, _, Sys.isSub_sys p (lP.trans lC) B, tame, small, ?_⟩
  have cost {Y C} (le : Y ≤ C ⊔ K) : rawHull k Λ Y B ≤ exc C P + Λ * (exc P B + rawHull k Λ' Y₁ B / Λ') := by
    grw [rawHull_le l (Class.sup _ p i.mem), excess_mono₃ le le_rfl, excess_sup_right_le, excess_sup_eq_add₅, excess_mono₃ (le_refl P) (le_sup_left (a := B) (b := K)),
      (le_div_iff₀' l').2 i.mul_share_le, add_comm (exc P B)]
  have w := exc_nonneg N A
  have tm := sub_nonneg.2 mt
  grw [cost s₀, cost (Y := Y₁) (C := C₀ ⊔ C₁) (by order), excess_triangle₄ (C₀ ⊔ C₁) Y P, excess_mono₃ lo (le_refl P), Sys.rank_sys]
  linarith [grow Y y]

end SteinbergRankThree.Descent.Noether

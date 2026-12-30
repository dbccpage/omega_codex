import Gln.GaussianModel.SteinbergRankThree.Frames.PolynomialGrowth.Smoothing.MeanSubspace
import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.DirectIntegrals
import Gln.GaussianModel.RankTwo.Planes.Shadows.SupermodularFlags
import Gln.GaussianModel.MaassForms.Variety.Hull.Mixture
import Gln.GaussianModel.MaassForms.RichFields.Cancellation

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {R U : Set Site} {N K A : Ω.Sub Unit} {c t Λ ε : ℝ} (r : k.Rich) (l : 0 ≤ Λ) (n : k N)
include r l n

theorem rawHull_sorted_le {m : ℕ} [NeZero m] {Q : Partition Ω (Fin m)} {Z : ℕ → Ω.Sub Unit} (q : Q.In k.toClass) (e : ∀ i, rk (Q i) = (m : ℝ)⁻¹)
    (oQ : Q.In (On U)) (oN : On Uᶜ N) (uK : On Uᶜ K) (oK : On R K) (o : ∀ j, On (U ∪ R)ᶜ (Z j))
    (h : ∀ j < m, rawHull k Λ N (K ⊔ Z j) + t * rk (Z j) ≤ c) :
    rawHull k Λ N (K ⊔ Q.mix fun i => sorted Z m (i + 1)) + t * rk (Q.mix fun i => sorted Z m (i + 1)) ≤ c := by
  have s i : Q.Off (sorted Z m i) := oQ.off <| sorted_induction (On Uᶜ ·) (Class.top _) (Class.bot _) (Class.sup _) (Class.inf _) (fun j _ => by sites [o j]) i
  have sum := (sum_sorted_le (X := Z) (j := m) (On Rᶜ ·) (fun X => rawHull k Λ N (K ⊔ X) + t * rk X) (Class.sup _) (Class.inf _) (fun {X Y} x y => by
    have a := unnormalisedHull_submodular (k := k) l N (K ⊔ X) N (K ⊔ Y)
    rw [sup_idem, inf_idem, ← sup_sup_distrib_left, show (K ⊔ X) ⊓ (K ⊔ Y) = K ⊔ X ⊓ Y by
      simpa [sup_comm] using (inf_sup_pow (X := X) (X' := Y) (Q := K) (by sites) (by sites)).symm] at a
    linear_combination a + t * rk_sup_add_inf X Y) fun j _ => by sites [o j]).trans (sum_le_sum fun j i => h j (mem_range.1 i))
  have mix := unnormalisedHull_mix (N := fun _ => N) (A := fun i : Fin m => K ⊔ sorted Z m (i + 1)) r l q (fun _ => n) (fun _ => oQ.off oN)
    fun _ => Class.sup _ (oQ.off uK) (s _)
  rw [Q.mix_sup (fun _ => oQ.off uK) fun _ => s _, Q.mix_const (oQ.off oN), Q.mix_const (oQ.off uK)] at mix
  rw [mix, Q.rk_mix fun _ => s _]
  rw [sum_const, card_range, nsmul_eq_mul, ← inv_mul_le_iff₀ (Nat.cast_pos.2 (NeZero.pos m)), sum_range] at sum
  simpa only [e, mul_sum, mul_add, sum_add_distrib, mul_left_comm t] using sum

open GaussianFoundations.Nullstellensatz GaussianFoundations.Flag RankTwoForms.Planes.Shadow in
theorem exists_rawHull_shadow_le {V : Set Site} (u : U.Countable) (oN : On U N) (uK : On U K) (sub : V ⊆ U) (oK : On V K) (oA : On Vᶜ A) (e : 0 < ε) :
    ∃ (w : Label Ω ℝ) (B : _), w.IsUniform ∧ w.In k.toClass ∧ w.HasIntegral (shadow U (ind A)) B ∧ w.In (On Uᶜ) ∧
      rawHull k Λ N (K ⊔ B) ≤ rawHull k Λ N (K ⊔ A) + Λ * ε := by
  obtain ⟨g, fix, -, t⟩ := RankTwoForms.Planes.Shadow.exists_tendsto_shadow u Set.countable_empty (Set.disjoint_empty U) A
  obtain ⟨W, c, s, oZ⟩ := Site.exists_large ((Site.eventually_subset u).and (eventually_countable_forall.2 fun j => eventually_on (perm (g j) A)))
  obtain ⟨w, R, uniform, q, -, d, o⟩ := SteinbergRankThree.IsEnergyMinimisingPair.exists_label r c
  obtain ⟨m, p, near⟩ := ((eventually_gt_atTop 0).and (Metric.tendsto_nhds.1 t ε e)).exists
  have := NeZero.of_pos p
  obtain ⟨f, _, rank, j⟩ := SteinbergRankThree.Smooth.exists_slots uniform m fun j => o.off_of_disjoint d (oZ j)
  have i := w.hasIntegral_flag (y := shadow U (ind A)) fun t => o.off_of_disjoint (d.mono_left s) (shadow_on (Shadow.lawSupportedIn_ind A) U t)
  refine ⟨w, _, uniform, q, i, fun X => by sites [o X], ?_⟩
  have h := rawHull_sorted_le (t := 0) (c := rawHull k Λ N (K ⊔ A)) (Z := fun j => perm (g j) A) r l n q.partition rank o.partition (by sites) (by sites) oK
    (fun j => by sites [oZ j, show On Vᶜ (perm (g j) A) from on_perm.2 (On.mono oA fun x n h => n ((g j).injective (fix j _ (sub h)) ▸ h))])
    fun j _ => by rw [← unnormalisedHull_perm (g j) Λ N (K ⊔ A), Hom.map_sup, On.fixed oN (fix j), On.fixed uK (fix j)]; simp
  rw [show total _ m = SteinbergRankThree.Coordinates.sortedFlag (fun j => perm (g j) A) m from
    DFunLike.ext _ _ fun _ => by rw [total_apply, SteinbergRankThree.Coordinates.sortedFlag_apply], ← uniform.dist_eq_dist j i ?_
      (lawSupportedIn_shadow (Shadow.lawSupportedIn_ind A) U)] at near
  · rw [zero_mul, add_zero] at h
    refine (unnormalisedHull_le_add_kernel l _ _ _).trans (add_le_add h ?_)
    grw [excess_sup_sup, excess_self₃, zero_add, excess_le_dist₂, near]
  · refine Flag.lawSupportedIn_Icc_iff.2 ⟨by simp [Flag.smul_apply, p, SteinbergRankThree.Coordinates.sortedFlag_apply], fun t l => ?_⟩
    have := Nat.lt_ceil.2 (lt_mul_of_one_lt_left (Nat.cast_pos.2 p) l)
    simp only [Flag.smul_apply, inv_pos, Nat.cast_pos, p, SteinbergRankThree.Coordinates.sortedFlag_apply, div_inv_eq_mul]
    exact sorted_eq_bot _ this

omit r in
theorem rawHull_down_le {Q T : Ω.Sub Unit} (c : Cancel R ⊥ Q) (i : c.In k.toClass) (t : k T) (le : Q ≤ T) (oT : On R T) (d : Disjoint (R ∪ c.new) U)
    (oN : On (R ∪ c.new)ᶜ N) (oK : On U K) (oA : On (U ∪ c.new)ᶜ A) : rawHull k Λ N (K ⊔ c.down A) ≤ rawHull k Λ (N ⊓ T) (K ⊔ A) / rk Q := by
  have dc := c.disjoint; have oQ := c.on_top; have := rk_nonneg Q; have := c.pos
  have m := isMinimiser (k.inf n t) l (K ⊔ A)
  have o := on_minimiser (k := k) (S := c.newᶜ) (N := N ⊓ T) (A := K ⊔ A) l (by sites) (by sites)
  generalize minimiser k Λ (N ⊓ T) (K ⊔ A) = Z at *
  have e : K ⊔ c.down A = c.down (Q ⊓ A ⊔ K) := by
    rw [c.down_sup_off (by sites) (by sites) (by simp), sup_comm, inf_comm, ← c.down_inf_source A, pow_unit]
  have f : exc N (c.down Z) = exc (N ⊓ Q) Z / rk Q := by simpa using c.excess_down_right_eq_div oN o
  have g : Q ⊓ (K ⊔ A) ≤ Q ⊓ A ⊔ K := by
    have := inf_sup_pow (X := Q) (X' := A) (Q := K) (by sites) (by sites)
    rw [pow_unit] at this; order
  grw [rawHull_le l (i.down (Class.bot _) m.mem), f, e, c.excess_down o (by sites), m.eq, ← g]
  simp only [pow_unit, sup_bot_eq, rk_bot, sub_zero, Hulls.excess_inf_right_of_le₂ inf_le_right, add_div, mul_div_assoc]
  gcongr; exact inf_le_left

end SteinbergForms

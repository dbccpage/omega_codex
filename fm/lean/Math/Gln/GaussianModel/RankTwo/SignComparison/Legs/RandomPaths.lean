import Gln.GaussianModel.RankTwo.SignComparison.Defs
import Gln.GaussianModel.RankTwo.Arithmetic.Assembly.ResidueFields
import Gln.GaussianModel.RankTwo.Points.Legs.PrimeLaws

noncomputable section
namespace RankTwoForms.Same.Legs
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Points Arithmetic ArithmeticSynthesis Sampling Filter Topology MeasureTheory
open scoped ENNReal

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (Θ : Integers.Theta L)

def Rare (B : LogLeg → Set (PrimePlace L)) : Prop := ∀ ξ, Tendsto (fun σ => window Θ.primes 1 (σ.1 - ξ) (B σ)) remote (𝓝 0)

def Random (P : Arithmetic.Path W) : Prop := ∀ B, Rare Θ B → ∀ᶠ i in P.𝒰, P.x i ∉ B (P.σ i)

variable {Θ} {T bad : Set (PrimePlace L)}

theorem tendsto_sub (ξ : ℝ) : Tendsto (· - ξ) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id

def grid (η : ℝ) {M} (j : Fin M × (Fin datum.d → Fin M)) : LogLeg := (j.1 * η, fun i => j.2 i * η, 0)

theorem sum_grid {η : ℝ} {M : ℕ} (p : 0 < η) (l : M * η ≤ 1) (P) :
    ∑ j : Fin M × _, windowOn Θ (primesAt η (P + grid η j)) T ≤ window Θ.primes 1 P.1 T := by
  classical
  have le {x a : ℝ} {j k : Fin M} (h : x ∈ Set.Ico (a + j * η) (a + j * η + η)) (h' : x ∈ Set.Ico (a + k * η) (a + k * η + η)) : j ≤ k :=
    Nat.le_of_lt_succ (Nat.cast_lt (α := ℝ).1 (by push_cast; nlinarith [h.1, h'.2]))
  simp only [windowOn_apply, window_apply]
  rw [← Finset.sum_biUnion fun j _ k _ n => Finset.disjoint_left.2 fun p a b => n (by
    rw [mem_primesAt] at a b
    exact Prod.ext ((le a.1 b.1).antisymm (le b.1 a.1)) (funext fun i => (le (a.2.1 i) (b.2.1 i)).antisymm (le (b.2.1 i) (a.2.1 i))))]
  refine Finset.sum_le_sum_of_subset (Finset.biUnion_subset.2 fun j _ p m => mem_primesIn.2 (Set.Ico_subset_Ico ?_ ?_ (mem_primesAt.1 m).1))
  · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (le_of_lt ‹_›))
  · dsimp [grid]; nlinarith [show (j.1 + 1 : ℝ) ≤ M from mod_cast j.1.2]

theorem frequently_leg (freq : Frequent Θ T) {w} {ξs : Finset LogLeg} (close : ∀ ξ ∈ ξs, dist w ξ.2 ≤ 8⁻¹) : ∃ δ > 0, ∀ {bad B},
    (∀ᶠ t in atTop, window Θ.primes 1 t bad ≤ δ) → Rare Θ B → ∀ n : ℕ,
      ∃ σ : LogLeg, n ≤ σ.1 ∧ dist σ.2 w ≤ 8⁻¹ ∧ ∀ ξ ∈ ξs, ∃ x ∈ T, x ∉ bad ∪ B σ ∧ dist (σ - x.1.leg.log) ξ ≤ 1 / (n + 1) := by
  obtain ⟨c, pos, h⟩ := freq
  obtain ⟨δ, q, l⟩ := ENNReal.exists_pos_mul_lt (b := .ofReal (c * 8⁻¹ ^ (datum.d + 1))) (ENNReal.natCast_ne_top ξs.card) (by positivity)
  refine ⟨δ, q, fun {bad B} few rare n => ?_⟩
  obtain ⟨η, p, one⟩ : ∃ η > (0 : ℝ), (n + 1) * η = 8⁻¹ := ⟨8⁻¹ / (n + 1), by positivity, by field_simp⟩
  have small (j : Fin (n + 1) × _) : ‖(grid η j).2‖ ≤ 8⁻¹ := (max_le · (norm_zero.trans_le (by norm_num))) <| (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => by
    dsimp only [grid]; grw [Real.norm_of_nonneg (by positivity), (j.2 i).2.le, ← one]; simp
  let σ (j : Fin (n + 1) × _) (s : ℝ) := (s, w) + grid η j
  have t j : Tendsto (fun s => (σ j s).1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  contrapose! l
  have k j : ∀ᶠ s in atTop, .ofReal (c * η ^ (datum.d + 1)) ≤
      ∑ ξ ∈ ξs, (windowOn Θ (primesAt η (σ j s - ξ)) bad + window Θ.primes 1 ((σ j s).1 - ξ.1) (B (σ j s))) := by
    have short : η ≤ 4⁻¹ := by nlinarith [n.cast_nonneg (α := ℝ)]
    filter_upwards [(t j).eventually_ge_atTop n, ξs.eventually_all.2 fun ξ m => ((tendsto_sub ξ.1).comp (t j)).eventually (h η ⟨p, short⟩ (w + (grid η j).2 - ξ.2)
      (by grw [add_sub_right_comm, norm_add_le, ← dist_eq_norm, close ξ m, small]; norm_num))] with s big h
    obtain ⟨ξ, m, l⟩ := l _ big ((dist_self_add_left ..).trans_le (small j))
    refine (h ξ m).trans (le_trans ?_ (Finset.single_le_sum_of_canonicallyOrdered m))
    refine le_trans ?_ ((measure_union_le ..).trans (add_le_add le_rfl ((windowOn_le Θ primesAt_subset _).trans (window_le_one (short.trans (by norm_num)) _))))
    exact windowOn_mono Θ fun x m k => of_not_not fun a => (l x m a).not_ge <| by
      rw [dist_eq_norm, sub_right_comm]; exact (norm_le_of_mem k).trans ((le_div_iff₀' (by positivity)).2 (by linarith))
  refine (ge_of_tendsto (tendsto_finsetSum ξs fun ξ _ => (tendsto_finsetSum .univ fun j _ => (rare ξ.1).comp (tendsto_remote.2 (t j))).const_add δ) ?_).trans
    (by simp [mul_comm])
  filter_upwards [eventually_all.2 k, ξs.eventually_all.2 fun ξ _ => (tendsto_sub ξ.1).eventually few] with s k few
  refine le_trans ?_ ((Finset.sum_le_sum fun j _ => k j).trans (Finset.sum_comm (s := .univ) |>.trans_le (Finset.sum_le_sum fun ξ m => ?_)))
  · rw [Finset.sum_const, ← ENNReal.ofReal_nsmul, ← one, mul_pow, mul_left_comm]; simp [pow_succ']
  refine Finset.sum_add_distrib.trans_le (add_le_add ?_ le_rfl)
  simpa only [σ, add_sub_right_comm] using (sum_grid (M := n + 1) p (by push_cast; linarith) ((s, w) - ξ)).trans (few ξ m)

variable (same : ∀ p, Θ.primes.div p = W.primes.div p)
include same

theorem Random.isFine {P : Arithmetic.Path W} (h : Random Θ P) : P.toFar.IsFine := fun s m => by
  have e (D : PrimeDivisors L RayPrime) (e : ∀ p, D.div p = W.primes.div p) : D = W.primes := by cases D; congr; exact funext e
  rw [← e _ same] at m
  exact (h (fun _ => sᶜ) fun ξ => (most_iff.2 m 1).comp ((tendsto_sub ξ).comp tendsto_comap)).mono fun _ => of_not_not

theorem exists_paths [HasCopies L] (Q : Square Θ) [Q.Crossings] (freq : Frequent Θ T) {s} (typ : s ∈ typicalFar W) {w : LegTurn} {ξs : Finset LogLeg} (main : w.2 = 0)
    (close : ∀ ξ ∈ ξs, dist w ξ.2 ≤ 8⁻¹) : ∃ 𝒰 : Ultrafilter LogLeg, ↑𝒰 ≤ remote ∧ (∃ C, ∀ᶠ σ : LogLeg in 𝒰, ‖σ.2‖ ≤ C) ∧
      (∀ᶠ σ : LogLeg in 𝒰, σ.2.2 = 0) ∧ ∃ c, ∀ ξ ∈ ξs, ∃ P : Arithmetic.Path W,
      P.ξ = ξ ∧ Tendsto P.σ P.𝒰 𝒰 ∧ P.toFar ∈ s ∧ Random Θ P ∧ (∀ᶠ i in P.𝒰, P.x i ∈ T) ∧ ∀ᶠ i in P.𝒰, Sound Q c (P.x i) := by
  obtain ⟨δ, q, h⟩ := frequently_leg freq close
  obtain ⟨c, sound⟩ := exists_sound Q (ENNReal.half_pos q.ne')
  obtain ⟨bad, few, mem⟩ := Points.Legs.exists_bad typ same (ENNReal.half_pos q.ne')
  have (i : ℕ × Finset {B // Rare Θ B}) := h ((few.and sound).mono fun _ h => (measure_union_le ..).trans ((add_le_add h.1 h.2).trans_eq δ.add_halves))
    (B := fun σ => ⋃ B ∈ i.2, B.1 σ) (fun ξ => tendsto_nhds_bot_mono' (by simpa using tendsto_finsetSum i.2 fun B _ => B.2 ξ)
      fun _ => measure_biUnion_finset_le ..) i.1
  choose σ large turn x m good near using this
  obtain ⟨𝒱, v⟩ := Ultrafilter.exists_le (atTop ×ˢ atTop : Filter (ℕ × Finset {B // Rare Θ B}))
  have n := tendsto_fst.mono_left v
  have big := tendsto_remote.2 <| tendsto_atTop_mono large (tendsto_natCast_atTop_atTop.comp n)
  have cls {u} (l : dist u w ≤ 8⁻¹) : u.2 = 0 := by simpa [main] using cls_eq_zero (u := u - w) (by rw [← dist_eq_norm]; linarith)
  refine ⟨𝒱.map σ, big, ⟨_, eventually_map.2 (.of_forall fun i => norm_le_norm_add_const_of_dist_le (turn i))⟩, eventually_map.2 (.of_forall (cls <| turn ·)), c, fun ξ k => ?_⟩
  have position := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (near · ξ k) (tendsto_one_div_add_atTop_nhds_zero_nat.comp n))
  replace sound : ∀ᶠ i in 𝒱, Sound Q c (x i ξ k) := .of_forall fun i => of_not_not fun h => good i ξ k (.inl (.inr h))
  obtain ⟨t, ⟨K⟩⟩ := exists_path same big position sound
  exact ⟨⟨Points.Legs.farOf 𝒱 (x · ξ k) t K, σ, ξ, position, cls ((dist_comm ..).trans_le (close ξ k))⟩, rfl, le_rfl, mem _ (.of_forall fun i h => good i ξ k (.inl (.inl h))),
    fun B r => ((tendsto_snd.mono_left v).eventually_ge_atTop {⟨B, r⟩}).mono fun i l h => good i ξ k (.inr (Set.mem_biUnion (Finset.singleton_subset_iff.1 l) h)),
    .of_forall (m · ξ k), sound⟩

end RankTwoForms.Same.Legs

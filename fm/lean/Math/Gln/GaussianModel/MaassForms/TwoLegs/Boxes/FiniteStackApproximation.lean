import Gln.GaussianModel.MaassForms.TwoLegs.Boxes.ChangingMarks
import Gln.GaussianModel.MaassForms.RichFields.MixtureHeight
import Gln.GaussianModel.MaassForms.RichFields.RichSubfields
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Basic
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Main
import Gln.GaussianModel.Foundations.Sheaves.Main

noncomputable section
namespace Maass.Legs.Box
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Finset MeasureTheory
open scoped Classical BigOperators

variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {𝓜 : Matrices τ F Adic.Admissible L} {X X' : Marked F L}
  {s δ d d' : ℝ} {a : F} {V : L.Div}

theorem red_sup_of_le {A B N N' : L.Sub Unit} (n : Neutral N) (n' : Neutral N') (d : Disjoint N N') (a : A ≤ N) (b : B ≤ N') :
    red V A ⊔ red V B = red V (A ⊔ B) := by
  refine eq_of_le_of_rk_le (sup_le ((red V).mono le_sup_left) ((red V).mono le_sup_right)) ?_
  have h := rk_mono (inf_le_inf ((red V).mono a) ((red V).mono b))
  have e := rk_sup_add_inf (red V A) (red V B)
  rw [← red_inf n n', d.eq_bot] at h
  simp only [(red V).rk_eq, rk_bot] at h e ⊢
  linarith [rk_sup_le A B]

theorem distAt_mix_le {α : Type} [Fintype α] {Q : Partition L α} {A B : α → L.Sub Unit} (p : PosDiv V) (n : Q.In Neutral)
    (a : ∀ i, Q.Off (A i)) (b : ∀ i, Q.Off (B i)) : distAt V (Q.mix A) (Q.mix B) ≤ ∑ i, rk (Q i) * distAt V (A i) (B i) := by
  unfold Partition.mix
  induction (univ : Finset α) using Finset.cons_induction with
  | empty => simp [distAt_self p]
  | cons i S m h =>
    have (A : α → L.Sub Unit) := red_sup_of_le (V := V) (A := A i ⊓ (Q i).pow Unit) (B := S.sup fun i => A i ⊓ (Q i).pow Unit) (n i)
      (Class.finsetSup _ fun i _ => n i) (by simpa using Q.disjoint_sup (disjoint_singleton_left.2 m)) (by simp) (sup_mono_fun (by simp))
    rw [sup_cons, sup_cons, sum_cons, distAt_eq p, ← this, ← this]
    grw [dist_sup_sup, ← distAt_eq p, ← distAt_eq p, h, distAt_inf_pow p (a i i) (b i i), mul_comm]

variable (u : Dial L) (k : ℕ) [NeZero k]

def cells : Partition L (Fin k) := u.partition (fun t => .ofNat k ⌊t * k⌋₊) fun _ =>
  (measurable_from_nat (f := Fin.ofNat k)).comp (measurable_mul_const (k : ℝ)).nat_floor (.singleton _)

theorem rk_cells (i) : rk (cells u k i) ≤ (k : ℝ)⁻¹ := by
  have p : (0 : ℝ) < k := mod_cast NeZero.pos k
  refine (u.rk_eq ((measurable_from_nat (f := Fin.ofNat k)).comp (measurable_mul_const (k : ℝ)).nat_floor (.singleton i))).trans_le ?_
  rw [u.uniform, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, measureReal_restrict_apply' measurableSet_Ioo]
  refine (measureReal_mono (s₂ := .Icc (i / k : ℝ) ((i + 1) / k)) ?_ measure_Icc_lt_top.ne).trans (by simp [add_div])
  rintro t ⟨rfl, t0, t1⟩
  have l : ⌊t * k⌋₊ < k := (Nat.floor_lt (by positivity)).2 (mul_lt_of_lt_one_left p t1)
  simp only [Function.comp, Fin.val_ofNat, Nat.mod_eq_of_lt l, Set.mem_Icc, div_le_iff₀ p, le_div_iff₀ p]
  exact ⟨Nat.floor_le (by positivity), (Nat.lt_floor_add_one _).le⟩

theorem sum_cells (f : ℕ → ℝ) (h : ∀ i, 0 ≤ f i) : ∑ i, rk (cells u k i) * f i ≤ (∑ i ∈ range k, f i) / k := by
  rw [sum_range, div_eq_inv_mul, mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (rk_cells ..) (h i)

theorem off_cells {Y : L.Sub Unit} (o : On u.sitesᶜ Y) : (cells u k).Off Y := Label.off_partition (u.on.off o)

variable {k} (H : ExactLine 𝓜) (p : 0 < s) (big : 1 ≤ δ * k) (m : X a = ⊤) (o : ∀ b, On u.sitesᶜ (X b)) (d0 : 0 ≤ d)
  (l : |s * #X.support - k * d| ≤ δ * (k * d))
include H p big m o d0 l

theorem dist_value_cells : dist (value 𝓜 u X s a) ((cells u k).mix fun i => step 𝓜 X s a (i * d)) ≤ 4 * δ := by
  have k0 : (0 : ℝ) < k := mod_cast NeZero.pos k
  have e : 0 < δ := pos_of_mul_pos_left (one_pos.trans_le big) k0.le
  have mono : Monotone fun t : ℝ => step 𝓜 X s a (⌊t * k⌋₊ * d) := fun _ _ l => monotone_step X s a (by gcongr)
  have off (D) : u.Off (step 𝓜 X s a D) := u.on.off (H.on_step p m o)
  have i := u.hasIntegral_of_monotone mono fun _ => off _
  rw [cells, u.uniform.eq (u.hasIntegral_mix _ _ fun _ => off _) i fun t h => by
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt ((Nat.floor_lt (mul_pos h.1 k0).le).2 (mul_lt_of_lt_one_left k0 h.2))]]
  refine (u.uniform.dist_le_of_shift (ε := 2 * δ) (hasIntegral_step H p m o (by positivity)) i (fun _ _ l => monotone_step X s a (by gcongr)) mono
    (by positivity) fun t t0 t1 => ⟨monotone_step X s a ?_, monotone_step X s a ?_⟩).trans (by simp; linarith)
  · linear_combination t * (abs_le.1 l).2 + d * (Nat.lt_floor_add_one ((t + 2 * δ) * k)).le + d * big + δ * k * d * (by linarith : t ≤ 1)
  · linear_combination (t + 2 * δ) * (abs_le.1 l).1 + d * Nat.floor_le (mul_pos t0 k0).le + δ * k * d * (t1.le.trans one_le_two)

theorem exists_low_value {B : ℕ → L.Sub Unit} (b : ∀ i, Bdl (B i)) : ∃ Y, Bdl Y ∧ ht Y ≤ (∑ i ∈ range k, ht (B i)) / k ∧
    dist Y (value 𝓜 u X s a) ≤ (∑ i ∈ range k, dist (B i) (step 𝓜 X s a (i * d))) / k + 4 * δ := by
  have off (D) : On u.sitesᶜ (step 𝓜 X s a D) := H.on_step p m o
  choose g e f using fun i : ℕ => exists_perm_off u.countable (off (i * d)) (B i)
  have n : (cells u k).In Neutral := u.neutral.partition
  have c (i : Fin k) := Invariant.bdl_perm (g i) (b i)
  refine ⟨_, n.bdl_mixture c, ?_, (dist_triangle_right ..).trans (add_le_add ?_ (dist_value_cells u H p big m o d0 l))⟩
  · rw [n.ht_mix c fun _ => off_cells u k (f _)]
    simpa only [Invariant.ht_perm _ (b _)] using sum_cells u k _ fun i => Degrees.ht_nonneg (b i)
  · rw [Partition.dist_mix _ (fun _ => off_cells u k (f _)) fun _ => off_cells u k (off _)]
    convert sum_cells u k (fun i => dist (B i) (step 𝓜 X s a (i * d))) fun _ => dist_nonneg using 3 with i
    rw [← (perm (g i)).isometry.dist_eq (B i), e]

theorem distAt_value_le (m' : X' a = ⊤) (o' : ∀ b, On u.sitesᶜ (X' b)) (d1 : 0 ≤ d') (l' : |s * #X'.support - k * d'| ≤ δ * (k * d'))
    (v : PosDiv V) : distAt V (value 𝓜 u X s a) (value 𝓜 u X' s a) ≤
      (∑ i ∈ range k, distAt V (step 𝓜 X s a (i * d)) (step 𝓜 X' s a (i * d'))) / k + 8 * δ := by
  have := (distAt_mix_le (Q := cells u k) v u.neutral.partition (fun _ => off_cells u k (H.on_step p m o))
    fun _ => off_cells u k (H.on_step p m' o')).trans
    (sum_cells u k (fun i => distAt V (step 𝓜 X s a (i * d)) (step 𝓜 X' s a (i * d'))) fun _ => distAt_nonneg v ..)
  have := (le_abs_self _).trans <| (abs_distAt_sub_le v ..).trans
    (add_le_add (dist_value_cells u H p big m o d0 l) (dist_value_cells u H p big m' o' d1 l'))
  linarith

end Maass.Legs.Box

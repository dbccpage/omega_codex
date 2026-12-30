import Gln.GaussianModel.TensorProducts.CuspForms.WhittakerDecay
import Gln.GaussianModel.AllRanks.Limit.BoundedSums

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianTensorProducts.Cusp
open Grand Grand.𝔸 Grand.Limit Finset

variable {n N : ℕ} {W : GL (Fin (n + 1)) 𝔸 → ℂ} {h : GL (Fin (n + 1)) 𝔸} {B B' : ℝ} {S : Submonoid ℕ}

structure Low (B : ℝ) (h : GL (Fin (n + 1)) 𝔸) : Prop where
  real : ‖real (last h)‖ ≤ B
  finite : finite (last h) ∈ lattice _ 1
  det : absDet h ≤ B

theorem Low.mono (l : Low B h) (le : B ≤ B') : Low B' h := ⟨l.1.trans le, l.2, l.3.trans le⟩

abbrev Flags (n : ℕ) := GL (Fin n) ℚ ⧸ unipotents n ℚ

def Term (W : GL (Fin (n + 1)) 𝔸 → ℂ) (T : ℝ) (h : GL (Fin (n + 1)) 𝔸) : Prop := W h ≠ 0 ∧ Low T h ∧ depth h ≤ T

theorem exists_den (x : 𝔸f) : ∃ d ∈ nonZeroDivisors ℕ, d * x ∈ Zhat := by simpa using exists_denominator x

namespace IsSmoothWhittaker
variable (w : IsSmoothWhittaker N W)
include w

theorem exists_frame {ι : Type} {T : ι → ℝ} {h : ι → GL (Fin (n + 1)) 𝔸} (s : Saturated S) (m : N ∈ S) (t : ∀ i, Term W (T i) (h i))
    (den : ∀ i, ∃ d ∈ S, d * (h i).1.det.2 ∈ Zhat) :
    ∃ u : ι → _, (∀ i, u i ∈ unipotents _ 𝔸) ∧ Entries T S (fun i => (h i * u i).1) ∧ Entries T S fun i => (h i * u i)⁻¹.1 := by
  obtain ⟨u, m, e⟩ := w.entries m (t · |>.1) (t · |>.2.2) fun j => mem_adeles (Bounded.self.of_le fun i => (PiLp.norm_apply_le _ j).trans (t i).2.1.real) S.one_mem
    fun i => by rw [Nat.cast_one, one_mul]; exact mem_lattice_one.1 (t i).2.1.finite j
  have det (i) : (h i * u i).1.det = (h i).1.det := by rw [Units.val_mul, Matrix.det_mul, Matrix.det_of_isUpperTriangular (m i).1]; simp [(m i).2]
  refine ⟨u, m, e.inv s (Bounded.self.of_nonneg (fun _ => (absDet_pos _).le) fun i => ?_) (by simpa only [det]), e⟩
  exact (congrArg inorm (Units.ext (det i))).trans_le (t i).2.1.det

theorem framed (s : Saturated S) (m : N ∈ S) :
    ∃ C : ℕ, ∀ T h, Term W T h → (∃ d ∈ S, d * h.1.det.2 ∈ Zhat) → ∃ u ∈ unipotents _ 𝔸, Framed S (big T ^ C) (h * u) := by
  obtain ⟨u, m, a, b⟩ := w.exists_frame (ι := {x : ℝ × _ // Term W x.1 x.2 ∧ ∃ d ∈ S, d * x.2.1.det.2 ∈ Zhat}) s m (·.2.1) (·.2.2)
  exact (a.framed b).imp fun _ f T h t d => ⟨_, m _, f ⟨(T, h), t, d⟩⟩

theorem rational : ∃ C : ℕ, ∀ T h, Term W T h → ∃ γ ∈ unipotents _ ℚ, Framed (nonZeroDivisors ℕ) (big T ^ C) (h * ratGL γ) := by
  obtain ⟨u, m, a, b⟩ := w.exists_frame (ι := {x : ℝ × _ // Term W x.1 x.2}) saturated_all (by simpa using w.ne) (·.2) fun _ => exists_den _
  obtain ⟨K, c, ex⟩ := exists_cocompact (n + 1)
  choose γ mem k using fun i => ex _ (m i)
  refine (Entries.framed (T := (·.1.1)) (S := nonZeroDivisors ℕ) (h := fun i => i.1.2 * ratGL (γ i)) ?_ ?_).imp fun _ f T h t => ⟨_, mem _, f ⟨(T, h), t⟩⟩
  · simpa only [← Units.val_mul, mul_assoc, mul_inv_cancel_left] using a.mul (.of_compact c k)
  simpa only [← Units.val_mul, ← mul_inv_rev, mul_assoc, mul_inv_cancel_left] using (Entries.of_compact c.inv fun i => Set.inv_mem_inv.2 (k i)).mul b

theorem count : ∃ (C : ℕ) (M : ℝ), ∀ h (s : Finset (Flags (n + 1))) (T : _ → ℝ), (∀ c ∈ s, Term W (T c) (h * ratGL c.out)) → ∑ c ∈ s, (big (T c) ^ C)⁻¹ ≤ M := by
  classical
  obtain ⟨C, ex⟩ := w.rational
  have : Bounded (fun T : ℝ => T) fun T => big T ^ C := Bounded.self.big.pow C
  obtain ⟨D, le⟩ := (((this.mul this).mul ((Bounded.const 1).add ((Bounded.const ((n + 1 : ℕ) : ℝ)).mul (this.mul this)))).pow ((n + 1) * (n + 1))).exists_le
  refine ⟨D * 4, ∑' t : Fin (n + 1) × Fin (n + 1) → ℚ, (Test.ratHeight t ^ 4)⁻¹, fun h s T t => ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | ne
  · rw [sum_empty]; positivity
  choose! γ mem f using fun c m => ex _ _ (t c m)
  obtain ⟨o, m, least⟩ := s.exists_min_image (big <| T ·) ne
  let δ (c : Flags (n + 1)) := (o.out * γ o)⁻¹ * (c.out * γ c)
  refine le_trans ?_ ((Test.summable_ratHeight _).sum_le_tsum (s.image fun c p => (δ c).1 p.1 p.2) fun _ _ => by positivity)
  rw [sum_image fun c a c' b e => ?_]
  · refine sum_le_sum fun c k => ?_
    have l := pow_le_pow_left₀ (big_pos _).le (least c k) C
    have := ratHeight_le (γ := δ c) ⟨fun i j => ((f o m).real i j).imp (·.trans l) (·.trans l), (f o m).den.imp fun _ d => ⟨d.1, d.2.1.trans l, d.2.2⟩⟩
      (by convert f c k using 1; simp only [δ, map_mul, map_inv]; group)
    rw [pow_mul]
    exact inv_anti₀ (pow_pos (Test.ratHeight_pos _) _) (pow_le_pow_left₀ (Test.ratHeight_pos _).le (this.trans (le _)) _)
  have : c.out * γ c = c'.out * γ c' := mul_left_cancel (Units.ext (Matrix.ext fun i j => congrFun e (i, j)) : δ c = δ c')
  simpa [QuotientGroup.mk_mul_of_mem _ (mem c a), QuotientGroup.mk_mul_of_mem _ (mem c' b)] using congrArg (QuotientGroup.mk (s := unipotents _ ℚ)) this

theorem sum_le : ∃ C : ℕ, ∀ K : ℕ, ∃ M, ∀ B h (s : Finset (Flags (n + 1))), (∀ c ∈ s, Low B (h * ratGL c.out)) →
    ∑ c ∈ s, big (depth (h * ratGL c.out)) ^ K * ‖W (h * ratGL c.out)‖ ≤ M * big B ^ C := by
  obtain ⟨C, M, le⟩ := w.count
  refine ⟨C, fun K => ?_⟩
  obtain ⟨A, bd⟩ := w.negligible (K + C)
  have : 0 ≤ A := le_trans (mul_nonneg (pow_pos (big_pos _) _).le (norm_nonneg _)) (bd 1)
  refine ⟨A * M, fun B h s l => ?_⟩
  have := big_pos B
  have key := le h {c ∈ s | W (h * ratGL c.out) ≠ 0} (fun c => big B * big (depth (h * ratGL c.out))) fun c m => ⟨(mem_filter.1 m).2,
    (l c (mem_filter.1 m).1).mono ((le_big _).trans (le_mul_of_one_le_right this.le (one_le_big _))), (le_big _).trans (le_mul_of_one_le_left (big_pos _).le (one_le_big _))⟩
  grw [mul_right_comm, ← key, mul_sum, ← sum_filter_of_ne (p := fun c : Flags _ => W (h * ratGL c.out) ≠ 0) fun c _ z => by simpa using right_ne_zero_of_mul z]
  refine sum_le_sum fun c _ => ?_
  generalize h * ratGL c.out = g
  have := big_pos (depth g)
  grw [big_eq (r := big B * _) (by nlinarith [two_le_big B, two_le_big (depth g)]), ← bd g]
  exact le_of_eq (by rw [mul_pow, pow_add]; field_simp)

theorem sum_mul_le : ∃ C : ℕ, ∀ K : ℕ, ∃ M, ∀ B h (s : Finset (Flags (n + 1))) (f : _ → ℂ), (∀ g, ‖f g‖ ≤ B) → (∀ g, f g ≠ 0 → Low B g) →
    ∑ c ∈ s, big (depth (h * ratGL c.out)) ^ K * ‖f (h * ratGL c.out) * W (h * ratGL c.out)‖ ≤ M * big B ^ C := by
  obtain ⟨C, le⟩ := w.sum_le
  refine ⟨C + 1, fun K => (le K).imp fun M le B h s f b l => ?_⟩
  have := big_pos B
  grw [pow_succ, ← mul_assoc, ← le B h {c ∈ s | f (h * ratGL c.out) ≠ 0} fun c m => l _ (mem_filter.1 m).2, sum_mul, sum_filter]
  refine sum_le_sum fun c _ => ?_
  generalize h * ratGL c.out = g
  have := big_pos (depth g)
  split_ifs with z
  · grw [norm_mul, (b g).trans (le_big B)]; exact le_of_eq (by ring)
  simp [not_not.1 z]

theorem summable {f : GL (Fin (n + 1)) 𝔸 → ℂ} (b : ∀ g, ‖f g‖ ≤ B) (l : ∀ g, f g ≠ 0 → ‖real (last g)‖ ≤ B' ∧ finite (last g) ∈ lattice _ 1) (h) :
    Summable fun c : Flags (n + 1) => f (h * ratGL c.out) * W (h * ratGL c.out) := by
  obtain ⟨C, le⟩ := w.sum_mul_le
  obtain ⟨M, le⟩ := le 0
  refine .of_norm (summable_of_sum_le (c := M * big (max B (max B' (absDet h))) ^ C) (fun _ => norm_nonneg _) fun s => ?_)
  refine le_trans (by simp) (le _ h s (fun g => if absDet g = absDet h then f g else 0) (fun g => le_max_of_le_left (le_trans ?_ (b g))) fun g z => ?_)
  · split_ifs <;> simp
  obtain ⟨e, z⟩ := ite_ne_right_iff.1 z
  exact ⟨(l g z).1.trans (by simp), (l g z).2, by simp [e]⟩

theorem tail (sat : Saturated S) (m : N ∈ S) {ι : Type} {R B : ι → ℝ} (bd : Bounded R B) {f : ι → GL (Fin (n + 1)) 𝔸 → ℂ} (b : ∀ i g, ‖f i g‖ ≤ B i)
    (l : ∀ i g, f i g ≠ 0 → Low (B i) g ∧ ∃ d ∈ S, d * g.1.det.2 ∈ Zhat) :
    ∃ Q δ : ι → ℝ, Bounded R Q ∧ Negligible R δ ∧ ∀ i h (s : Finset (Flags (n + 1))),
      (∀ γ ∈ s, ∀ u ∈ unipotents _ 𝔸, ¬Framed S (Q i) (h * ratGL γ.out * u)) → ∑ γ ∈ s, ‖f i (h * ratGL γ.out) * W (h * ratGL γ.out)‖ ≤ δ i := by
  obtain ⟨D, fr⟩ := w.framed sat m
  obtain ⟨C, le⟩ := w.sum_mul_le
  let T i := max (B i) (big (R i))
  have two (i) : big (T i) = T i := big_eq (le_max_of_le_right (two_le_big _))
  refine (exists_negligible (R := R) (Q := fun i δ => ∀ h (s : Finset (Flags (n + 1))), (∀ γ ∈ s, ∀ u ∈ unipotents _ 𝔸, ¬Framed S (big (T i) ^ D) (h * ratGL γ.out * u)) →
    ∑ γ ∈ s, ‖f i (h * ratGL γ.out) * W (h * ratGL γ.out)‖ ≤ δ) (fun _ _ _ l k h s z => (k h s z).trans l) fun K => ?_).elim
    fun δ k => ⟨_, δ, (bd.max Bounded.self.big).big.pow D, k.1, k.2.2⟩
  refine (le (K + C)).imp fun M le i h s no => ?_
  have p := big_pos (T i)
  have := big_pos (R i)
  grw [le_div_iff₀' (by positivity), ← mul_le_mul_iff_left₀ (pow_pos p C), show big (R i) ≤ big (T i) from (le_max_right ..).trans (two i).ge,
    ← le (T i) h s (f i) (fun g => le_max_of_le_left (b i g)) fun g z => (l i g z).1.mono (le_max_left ..), mul_right_comm, ← pow_add, mul_sum]
  refine sum_le_sum fun c m => ?_
  specialize no c m
  generalize h * ratGL c.out = g at *
  by_cases z : f i g * W g = 0
  · simp only [z, norm_zero, mul_zero, le_rfl]
  obtain ⟨low, den⟩ := l i g (left_ne_zero_of_mul z)
  gcongr
  refine (two i).trans_le (le_trans (le_of_not_ge fun k => ?_) (le_big _))
  obtain ⟨u, m, k⟩ := fr (T i) g ⟨right_ne_zero_of_mul z, low.mono (le_max_left ..), k⟩ den
  exact no u m k

end IsSmoothWhittaker
end GaussianTensorProducts.Cusp

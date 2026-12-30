import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.JetDualBases
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.TubeFamily
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.AnalyticProblems

noncomputable section
namespace SteinbergForms.Filling.Chow
open SteinbergRankThree SteinbergRankThree.Half Filter Topology Set Cells
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Pt zeta)
open Local.Lengths (ell_gt)
variable [SteinbergRankThree.Datum] {n k : ℕ} {S α ι ν : Type} {κ Θ t : ℝ}

theorem rpow_le {a b : ℝ} (h : a ≤ b := by linarith) : (ℓ : ℝ) ^ a ≤ (ℓ : ℝ) ^ b := Real.rpow_le_rpow_of_exponent_le ell_gt.le h

theorem mul_le_rpow {x y a b c : ℝ} (h : x ≤ (ℓ : ℝ) ^ a) (k : y ≤ (ℓ : ℝ) ^ b) (l : a + b ≤ c := by linarith) (p : 0 ≤ x := by positivity) : x * y ≤ (ℓ : ℝ) ^ c := by
  grw [k, h, ← Real.rpow_add Local.Lengths.ell_pos, rpow_le l]

def above (t : ℝ) : Cl := (ℓ : Cl) ^ ⌈t⌉

theorem above_ne (t) : above t ≠ 0 := zpow_ne_zero _ (mod_cast (Fact.out : ℓ.Prime).ne_zero)
theorem above_mem (t) (𝕜 : Coef) : above t ∈ 𝕜 := zpow_mem (natCast_mem ..) _

theorem norm_above (t) : ‖above t‖ ≤ (ℓ : ℝ) ^ (-t) ∧ ‖(above t)⁻¹‖ ≤ (ℓ : ℝ) ^ (t + 1) := by
  rw [norm_inv, above, norm_zpow, Half.norm_ell, inv_zpow', ← Real.rpow_intCast, ← Real.rpow_neg (by positivity), Int.cast_neg, neg_neg]
  exact ⟨rpow_le (neg_le_neg (Int.le_ceil t)), rpow_le (Int.ceil_lt_add_one t).le⟩

section
variable [Fintype ι] [Fintype ν] {P : Set (Pt n)} (Z : ι → Pt n → Cl) (β : ν → Pt n → Cl) (c : ν → (ι →₀ ℕ) → (Pt n → Cl) →ₗ[Cl] Cl) (u : ι → ℝ) (κ Θ)

def weighted (a : ν) (J : ι →₀ ℕ) : (Pt n → Cl) →ₗ[Cl] Cl := above (κ + max (wt u J - Θ) 0) • c a J

def lowMon (a : ν) (J : ι →₀ ℕ) : Pt n → Cl := if wt u J ≤ Θ then (above κ)⁻¹ • (power Z J * β a) else 0

variable {Z β c u κ Θ} {C : ℝ → ℝ} {f g : Pt n → Cl} {ε : ℝ}

omit [Fintype ν] in
theorem norm_lowMon {z} {M : ℝ} {a} (p : 0 ≤ M) (h : ∀ i, ‖Z i z‖ ≤ (ℓ : ℝ) ^ (M * u i)) (b : ‖β a z‖ ≤ (ℓ : ℝ) ^ M) (J) :
    ‖lowMon κ Θ Z β u a J z‖ ≤ (ℓ : ℝ) ^ (κ + 1 + (M * Θ + M)) := by
  rw [lowMon]; split; swap; · simp only [Pi.zero_apply, norm_zero]; positivity
  simp only [Pi.smul_apply, Pi.mul_apply, norm_smul, norm_mul, power, Finset.prod_apply, norm_prod, Pi.pow_apply, norm_pow]
  refine mul_le_rpow (norm_above κ).2 (mul_le_rpow (a := M * Θ) (le_trans ?_ ((power_rpow (fun i => -(M * u i)) J).trans_le (rpow_le ?_))) b le_rfl)
  · simp only [power, neg_neg]; gcongr; exact h _
  · simp only [wt, neg_mul, Finset.sum_neg_distrib, neg_neg, mul_assoc, ← Finset.mul_sum]; gcongr; assumption

variable (h : Expands P Z k β c C)
include h

theorem lowMon_mem (a J) : lowMon κ Θ Z β u a J ∈ Local.ring (zeta k) := by
  rw [lowMon]; split
  exacts [Subalgebra.smul_mem _ (mul_mem (prod_mem fun i _ => pow_mem (h.Z_mem i) _) (h.β_mem a)) _, zero_mem _]

variable (p : 0 < ε ∧ ε ≤ 1 ∧ C ε ≤ (ℓ : ℝ) ^ κ ∧ ∀ i, (ℓ : ℝ) ^ (-u i) ∈ Icc ε 1)
include p

theorem coeff_le (m : f ∈ ofLevel k P) (v : Val P t f) (a J) : ‖c a J f‖ ≤ (ℓ : ℝ) ^ (κ - t) := by
  have := h.one_le ε
  simpa [power] using (h.le (r := fun _ => 1) m p.1 (fun _ => ⟨p.2.1, le_rfl⟩) (by positivity) (fun z i => v z i.1) a J).trans (mul_le_rpow (c := κ - t) p.2.2.1 le_rfl)

theorem weighted_le (m : f ∈ ofLevel k P) (m' : g ∈ ofLevel k P) (v : Val P t g) (w : Val (depths P Z u) (t + Θ) (f - g)) (a J) :
    ‖weighted κ Θ c u a J f‖ ≤ (ℓ : ℝ) ^ (-t) := by
  have := h.one_le ε; have := le_max_left (wt u J - Θ) 0; have := le_max_right (wt u J - Θ) 0
  have b := (h.le (sub_mem m m') p.1 p.2.2.2 (by positivity) w a J).trans (mul_le_rpow p.2.2.1 le_rfl le_rfl)
  rw [power_rpow, ← le_div_iff₀ (Real.rpow_pos_of_pos Local.Lengths.ell_pos _), ← Real.rpow_sub Local.Lengths.ell_pos] at b
  rw [← add_sub_cancel g f, map_add]
  refine Local.add_le ?_ ?_ <;> rw [weighted, LinearMap.smul_apply, norm_smul]
  exacts [mul_le_rpow (norm_above _).1 (coeff_le h p m' v a J), mul_le_rpow (norm_above _).1 b]

theorem val_lowMon {F : Finset (ι →₀ ℕ)} {K : ℝ} (o : ∀ J ∉ F, Θ + K ≤ wt u J) (m : f ∈ ofLevel k P) (v : Val P (t - K) f)
    (w : ∀ x : ν × F, ‖weighted κ Θ c u x.1 x.2 f‖ ≤ (ℓ : ℝ) ^ (-t)) : let g := ∑ x : ν × F, weighted κ Θ c u x.1 x.2 f • lowMon κ Θ Z β u x.1 x.2
    Val P (t - (κ + 1)) g ∧ Val (depths P Z u) (t - (κ + 1) + Θ) (f - g) := by
  refine ⟨fun z i => ?_, fun z i => le_of_eq_of_le ?_ (h.rest {J ∈ F | wt u J ≤ Θ} m (by positivity) z i.1 fun a J j => ?_)⟩
  · rw [Finset.sum_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x _ => (norm_mul_le ..).trans <|
      mul_le_rpow (w x) (norm_lowMon le_rfl (by simpa using (h.Z_le · z i)) (by simpa using h.β_le _ z i) _)
  · simp only [Pi.sub_apply, Finset.sum_apply, Fintype.sum_prod_type, Finset.sum_filter, ← Finset.sum_coe_sort F, lowMon]
    congr! 4 with a _ J; split
    · simp only [weighted, max_eq_right (sub_nonpos.2 ‹wt u J ≤ Θ›), LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, power, Finset.prod_apply, Pi.pow_apply]
      rw [add_zero]; field_simp [above_ne]
    · simp
  by_cases e : J ∈ F; swap; · exact mul_le_rpow (coeff_le h p m v a J) (power_le i J) (by linarith [o J e])
  replace w := mul_le_rpow (norm_above (κ + max (wt u J - Θ) 0)).2 (w (a, ⟨J, e⟩)) le_rfl
  rw [← norm_mul, weighted, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (above_ne _), max_eq_left (by simp [e] at j; linarith)] at w
  exact mul_le_rpow w (power_le i J)

end

variable [NeZero n] {Y : Set S} {u : α → S → Cl} {𝒜 : Subalgebra Cl (Y → Cl)} {R ε : ℝ}

theorem eventually_size {ρ : S → Pt n → ℝ} (h : IsSize Y u ρ) (s : Local.Saturated Y u) (m : ∀ a, (u a ·.1) ∈ 𝒜) (l : R < 1) (p : 0 < ε) :
    ∀ᶠ y in weak 𝒜, ∀ z : Pt n, ‖z.entry‖ ≤ R → max (ρ y.1 z) ε = max (ρ y.2 z) ε := by
  obtain ⟨g, i, e⟩ := (h R l).exists_mem p
  suffices (∃ B > 0, ∀ x ∈ chartTubePiece n Y R, ‖g x‖ ≤ B) ∧ ∀ ε > 0, ∀ᶠ y in weak 𝒜, ∀ z : Pt n, ‖z.entry‖ ≤ R → ‖g (y.1, z) - g (y.2, z)‖ ≤ ε from
    (this.2 ε p).mono fun y h z b => (e (y.1, z) ⟨y.1.2, b⟩).symm.trans ((Local.max_of_near (h z b)).trans (e (y.2, z) ⟨y.2.2, b⟩))
  clear e
  induction i using Algebra.adjoin_induction with
  | mem g i =>
    obtain ⟨a, rfl⟩ | ⟨f, i, rfl⟩ := i
    · exact ⟨⟨1, one_pos, fun x i => s.le a _ i.1⟩, fun ε p => (eventually_weak (m a) p).mono fun _ h _ _ => h⟩
    · exact ⟨by simpa only [Leaf.norm_toC, Function.comp_apply] using (polyAlg_limits (z := Prod.snd) (family_right (Z := Y) (v := u) l) i).1, fun ε p => by simp [p.le]⟩
  | algebraMap c => exact ⟨⟨‖c‖ + 1, by positivity, by simp⟩, fun ε p => by simp [p.le]⟩
  | add f g _ _ a b =>
    obtain ⟨⟨⟨A, _, a⟩, x⟩, ⟨B, _, b⟩, y⟩ := And.intro a b
    exact ⟨⟨A + B, by positivity, fun x i => norm_add_le_of_le (a x i) (b x i)⟩, fun ε p => ((x ε p).and (y ε p)).mono fun _ h z i => by
      simpa [add_sub_add_comm] using Local.add_le (h.1 z i) (h.2 z i)⟩
  | mul f g _ _ a b =>
    obtain ⟨⟨⟨A, _, a⟩, x⟩, ⟨B, _, b⟩, y⟩ := And.intro a b
    refine ⟨⟨A * B, by positivity, fun x i => norm_mul_le_of_le (a x i) (b x i)⟩, fun ε p => ?_⟩
    filter_upwards [x (ε / B) (by positivity), y (ε / A) (by positivity)] with w x y z i
    rw [show (f * g) (w.1, z) - (f * g) (w.2, z) = (f (w.1, z) - f (w.2, z)) * g (w.1, z) + (g (w.1, z) - g (w.2, z)) * f (w.2, z) by simp; ring]
    exact Local.add_le ((norm_mul_le_of_le (x z i) (b (w.1, z) ⟨w.1.2, i⟩)).trans_eq (by field_simp)) ((norm_mul_le_of_le (y z i) (a (w.2, z) ⟨w.2.2, i⟩)).trans_eq (by field_simp))

theorem eventually_pieces [Finite ι] {P : S → Set (Pt n)} {ρ : S → ι → _} {r : ι → ℝ} (h : Pieces Y u P ρ) (m : ∀ a, (u a ·.1) ∈ 𝒜) (p : ∀ i, 0 < r i) :
    ∀ᶠ y in weak 𝒜, P y.1 ⊆ P y.2 ∧ Cells.inner (P y.1) (ρ y.1) r ⊆ Cells.inner (P y.2) (ρ y.2) r := by
  obtain ⟨⟨R, l, b⟩, J, _, φ, s, e⟩ := And.intro h.bdd h.select
  filter_upwards [eventually_all.2 fun j => eventually_size (s j) h.saturated m l one_pos, eventually_all.2 fun i => eventually_size (h.size i) h.saturated m l one_pos,
    eventually_all.2 fun i => eventually_size (h.size i) h.saturated m l (p i)] with y x x' x''
  have le {a b c : ℝ} (h : max a c = max b c) (l : a ≤ c) : b ≤ c := by grind
  have : P y.1 ⊆ P y.2 := fun z i => have k := (e _ y.1.2).1.le i
    (e _ y.2.2).1.ge ⟨fun j => le (x j z (b _ y.1.2 z i)) (k.1 j), fun j => le (x' j z (b _ y.1.2 z i)) (k.2 j)⟩
  exact ⟨this, fun z i => ⟨this i.1, fun j => le (x'' j z (b _ y.1.2 z i.1)) (i.2 j)⟩⟩

end SteinbergForms.Filling.Chow

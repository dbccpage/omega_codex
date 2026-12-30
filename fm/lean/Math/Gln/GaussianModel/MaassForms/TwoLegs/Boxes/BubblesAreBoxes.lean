import Gln.GaussianModel.MaassForms.TwoLegs.Boxes.ChangingMarks
import Gln.GaussianModel.Foundations.Theta.Boxes

noncomputable section
namespace Maass.Legs.Box
open GaussianFoundations Filter Topology Finset NumberField NumberField.mixedEmbedding
open GaussianFoundations.Ideles hiding Class fine
open GaussianFoundations.Theta (radius density radiusSize density_pos isRadius tendsto_log_pnorm)
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {h : ℝ} {t x : Idele F} {z : Adele F} {p : Place F} {j : ℕ} {a : F}

def Close (p : Place F) (θ : ℤ) (a b : F) : Prop := p.valuation F (b - a) ≤ .exp θ

structure Bubbling (A : Finset F) (ρ : Fˣ) (p : Place F) (θ : ℤ) (n h : ℝ) : Prop where
  n_pos : 0 < n
  h_pos : 0 < h
  one_le : 1 ≤ h * n
  valuation_le : p.valuation F ρ ≤ .exp θ
  le_card : ∀ a ∈ A, n ≤ #(A.filter (Close p θ a))
  radius : ∀ a ∈ A, ∃ ρ' : Fˣ, p.valuation F ρ' = p.valuation F ρ ∧ IsRadius (A.filter (Close p θ a)) ρ' (h ^ 2 * n * Real.log (pnorm p))

theorem filter_close (m : a ∈ box (x * primeIdele p ^ j) z) : (box (x * primeIdele p ^ j) z).filter (Close p (ord p x) a) =
    (box x (site (x * primeIdele p ^ j) z a)).map (Equiv.addLeft a).toEmbedding := by
  rw [← bubble_eq m]; ext; simp [Close]

variable (F) in
theorem exists_fits (pos : 0 < h) : ∃ S ∈ (cofinite : Filter (Place F)), ∀ᶠ x in Ideles.fine F, ∀ p ∈ S, ∀ (j : ℕ) (z),
    Bubbling (box (x * primeIdele p ^ j) z) (radius (x * primeIdele p ^ j)) p (ord p x) (density F / inorm x) h := by
  have d := density_pos F
  refine ⟨_, (exists_radii F).choose_spec.2.choose.eventually_cofinite_notMem.and
    ((tendsto_log_pnorm.const_mul_atTop (by positivity : 0 < h ^ 2 * density F)).eventually_ge_atTop (radiusSize F)), ?_⟩
  filter_upwards [tendsto_inorm.eventually_le_const one_pos, tendsto_inorm.eventually_le_const (mul_pos pos d), card_box_bounds F]
    with x l l' B p ⟨S, big⟩ j z
  obtain ⟨-, v, e⟩ := (exists_radii F).choose_spec.2.choose_spec.choose_spec x l
  have x0 := inorm_pos x
  refine ⟨by positivity, pos, by rwa [← mul_div_assoc, one_le_div x0], (e p S j).trans_le (v p), fun a m => ?_,
    fun a m => ⟨radius x, (e p S j).symm, ?_⟩⟩
  · rw [filter_close m, card_map, div_le_iff₀' x0]; exact (B _).1
  rw [filter_close m]
  simp only [IsRadius, forall_mem_map, Equiv.coe_toEmbedding, Equiv.coe_addLeft, add_sub_add_left_eq_sub, add_ne_add_right]
  refine fun b m c n e => (isRadius l _ b m c n e).imp_right fun H w => (H w).trans ?_
  grw [big]; ring_nf; rfl

theorem keep_close (P : Pattern L (mixedSpace F)) (i : ‖ev p (site (x * primeIdele p ^ j) z a)‖ ≤ 1) (b) :
    P.line x (site (x * primeIdele p ^ j) z a) b = keep (P.line (x * primeIdele p ^ j) z) (Close p (ord p x) a) (a + 1 * b) := by
  rw [keep_toFun, Pattern.line_toFun, Pattern.line_toFun, one_mul, ← site_site]
  generalize site (x * primeIdele p ^ j) z a = z at *
  have k (x : Idele F) : ‖ev p (site x z b)‖ ≤ 1 ↔ ‖ev p (x.1 * algebraMap F _ b)‖ ≤ 1 := by
    simp only [← mem_integers] at i ⊢; rw [site, map_add, add_mem_cancel_left i]
  split_ifs with c <;> rw [Close, add_sub_cancel_left, ← integral_at_iff] at c
  · refine P.mark_congr (by simp [site]) (forall_congr' fun v => ?_)
    obtain rfl | n := eq_or_ne v p
    · refine iff_of_true ((k _).2 c) ((k _).2 ?_)
      rw [Units.val_mul, mul_right_comm, map_mul, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (by simpa using Nat.cast_inv_le_one (α := ℝ) (pnorm v ^ j))).trans c
    · simp [site, ev_primeIdele_ne n]
  · exact ite_eq_right fun h => c ((k _).1 (h p))

def points (t x : Idele F) (z : Adele F) : Finset F := box (t * x) (t.1 * z)

theorem site_mul (t x : Idele F) (z a) : site (t * x) (t.1 * z) a = t.1 * site x z a := by simp only [site, Units.val_mul]; ring

theorem mem_points : a ∈ points t x z ↔ t.1 * site x z a ∈ cube F 1 := by rw [points, mem_box, site_mul]

theorem tendsto_mul (t : Idele F) : Tendsto (t * ·) (Ideles.fine F) (Ideles.fine F) :=
  tendsto_comap_iff.2 (by simpa [Function.comp_def] using (tendsto_inorm (K := F)).const_mul (inorm t))

theorem card_close (m : a ∈ points t (x * primeIdele p ^ j) z) :
    #((points t (x * primeIdele p ^ j) z).filter (Close p (ord p (t * x)) a)) = #(points t x (site (x * primeIdele p ^ j) z a)) := by
  simp only [points, ← site_mul, ← mul_assoc] at m ⊢; rw [filter_close m, card_map]

theorem keep_points (P : Pattern L (mixedSpace F)) (u : ‖ev p t.1‖ = 1) (m : a ∈ points t (x * primeIdele p ^ j) z) (b) :
    P.line x (site (x * primeIdele p ^ j) z a) b = keep (P.line (x * primeIdele p ^ j) z) (Close p (ord p (t * x)) a) (a + 1 * b) := by
  rw [show ord p (t * x) = ord p x by rw [ord_eq_iff, ← norm_ev]; simp [u]]
  exact keep_close P (by simpa [u] using (mem_points.1 m).2 p) b

theorem exists_shrink (P : Pattern L (mixedSpace F)) (z : Adele F) :
    ∃ t : Idele F, (∀ w, P.mark w ≠ ⊤ → t.1 * w ∈ cube F 1) ∧ ∀ w ∈ cube F 1, t.1 * (z + w) ∈ cube F 1 := by
  obtain ⟨r, c⟩ := P.exists_cube
  obtain ⟨N, n, i⟩ := exists_nat_mul_integral z
  obtain ⟨R, pos, b⟩ := (((isCompact_cube (r := r)).union ((isCompact_cube (r := 1)).image (continuous_const_add z))).image
    (f := fun w : Adele F => arch ((N : Adele F) * w)) (by fun_prop)).isBounded.exists_pos_norm_le
  have d : (Module.finrank ℚ F : ℝ) ≠ 0 := mod_cast Module.finrank_pos.ne'
  have k (w) (m : w ∈ cube F r ∪ (z + ·) '' cube F 1) (i : N * w ∈ Ideles.integral F) :
      (realIdele F (Real.log R * Module.finrank ℚ F) * Ideles.diag (.mk0 (N : F) (mod_cast n))).1 * w ∈ cube F 1 := by
    rw [Units.val_mul, show (Ideles.diag (.mk0 (N : F) _)).1 = N from map_natCast (algebraMap F (Adele F)) N, mul_assoc]
    refine ⟨?_, fun v => by simpa using i v⟩
    rw [map_mul, arch_realIdele, ← Algebra.smul_def, _root_.norm_smul, neg_div, mul_div_cancel_right₀ _ d, Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.exp_neg, Real.exp_log pos, inv_mul_le_one₀ pos]
    exact b _ ⟨w, m, rfl⟩
  exact ⟨_, fun w h => k w (.inl (c w h)) (mul_mem (natCast_mem ..) (c w h).2),
    fun w h => k _ (.inr ⟨w, h, rfl⟩) (mul_add _ z w ▸ add_mem i (mul_mem (natCast_mem ..) h.2))⟩

end Maass.Legs.Box

import Gln.GaussianModel.SteinbergRankThree.Line.BalancedPatterns.Existence
import Gln.GaussianModel.MaassForms.TwoLegs.Patterns.Main
import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.Interleaving

noncomputable section
namespace SteinbergRankThree.Line.Patterns
open GaussianFoundations Maass Finset Filter Topology MeasureTheory NumberField NumberField.mixedEmbedding Maass.Legs.Box
open Maass.Legs hiding HasPatterns Unstable
open Maass.Legs.Patterns hiding exists_shape Tilts exists_progression exists_size
open GaussianFoundations.Ideles hiding Class fine
open GaussianFoundations.Theta (radius density radiusSize density_pos isRadius)
open scoped Classical
variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {c r : ℝ} {t : Idele F} {d : ℕ}

variable (L) in
theorem exists_shape (g : mixedSpace F ≃L[ℝ] Fin d → ℝ) : ∃ r > 0, ∃ t, ∀ {P : Pattern L _} {δ}, Balanced P δ → Shaped (P.comap g) r t := by
  obtain ⟨B, pB, up⟩ := g.toContinuousLinearMap.bound
  obtain ⟨μ, pμ, low⟩ := g.symm.toContinuousLinearMap.bound
  refine ⟨4⁻¹ / B, by positivity, realIdele F (Real.log μ * Module.finrank ℚ F), fun {P δ} h => ⟨?_, fun w k => ?_, by simp⟩⟩
  · obtain ⟨z, e, i⟩ : ∃ z : Adele F, arch z = g.symm (fun _ => 2⁻¹) ∧ z ∈ Ideles.integral F := ⟨_, arch_withArch _ 0, fun v => by simp⟩
    refine ⟨z, fun w k => (Pattern.mark_ne_top _).2 ⟨fun top => ?_, add_mem i k.2⟩⟩
    have l : ‖g (arch w)‖ ≤ 4⁻¹ := (up _).trans ((le_div_iff₀' pB).1 k.1)
    have := h.rk_eq (g (arch (z + w))) fun i _ => by
      have := abs_le.1 ((norm_le_pi_norm _ i).trans l)
      simp [e]; constructor <;> linarith
    rw [show P _ = ⊤ from top] at this; norm_num at this
  · obtain ⟨n, i⟩ := (Pattern.mark_ne_top _).1 k
    have s : g (arch w) ∈ unitCube d := not_imp_comm.1 (h.eq_top _) n
    have l : ‖g (arch w)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (abs_of_nonneg (s i trivial).1).trans_le (s i trivial).2.le
    refine ⟨?_, fun v => by simpa using i v⟩
    rw [map_mul, arch_realIdele, ← Algebra.smul_def, _root_.norm_smul, neg_div, mul_div_cancel_right₀ _ (mod_cast Module.finrank_pos.ne'), Real.exp_neg,
      Real.exp_log pμ, norm_inv, Real.norm_of_nonneg pμ.le, inv_mul_le_iff₀ pμ]
    grw [← l]; simpa using low (g (arch w))

def Tilts (P : Pattern L (mixedSpace F)) (R : ℕ) (c : ℝ) : Prop := ∀ u₀ (u : Fin (Module.finrank ℚ F) → _), ∃ Y,
  ∀ m : _ → ℤ, (∀ i, |m i| ≤ R) → rk Y / 2 + c ≤ rk (Y ⊓ P (u₀ + ∑ i, m i • u i))

variable (L c r t) in
theorem exists_progression {a : ℝ} (p : 0 < a) (b : ℝ) : ∃ R : ℕ, ∀ x, inorm x ∈ Set.Icc a b →
    ∀ {P : Pattern L _}, Shaped P r t → Tilts P R c → ∀ z, P.mark z ≠ ⊤ → Tilted (P.line x z) (P.line x z).support c := by
  have q := inorm_pos t
  obtain ⟨W, S, -, red, fin⟩ := Theta.Marks.exists_moderate (1 : Idele F) (mul_pos q p) (inorm t * b)
  obtain ⟨w, -, R, h⟩ := Theta.Marks.exists_lattice S
  refine ⟨R, fun x ⟨_, _⟩ P sh tilt z o => ?_⟩
  obtain ⟨y, m, k, e⟩ := red (t * x) (by rw [map_mul]; constructor <;> gcongr)
  refine (tilt (arch z) fun j => arch (x.1 * algebraMap F _ (w j / k))).imp fun Y tilt c i => ?_
  replace o : 0 ∈ points t x z := mem_points.2 (by simpa using sh.outer z o)
  obtain ⟨l, small, eq⟩ := h (k * c) (fin y m _ (.inl (by simpa [← e, mul_assoc] using sub_mem_of_box (sh.subset x z i) o)))
  rw [Pattern.line_toFun, Pattern.mark, ite_eq_left (P.mark_ne_top.1 (Marked.mem_support.1 i)).2]
  refine (tilt l fun j => by rify; exact (single_le_sum (fun j _ => norm_nonneg (l j)) (mem_univ j)).trans small).trans_eq ?_
  rw [show c = ∑ j, l j • (w j / k) by simp only [← smul_div_assoc, ← sum_div, eq]; simp]
  simp only [site, map_add, map_sum, map_zsmul, mul_sum, mul_smul_comm]

theorem exists_size (𝓦 : Wide τ F L) (pc : 0 < c) (pr : 0 < r) (t) : ∃ R : ℕ, ∀ᶠ x in Ideles.fine F,
    ∀ P, Shaped P r t → Tilts P R c → ∀ z, ∀ s > 0,
      c / 2 * (s * #(P.line x z).support) ≤ count 𝓦.toMatrices (P.line x z) s (s * #(P.line x z).support / 2) := by
  obtain ⟨C, pC, sum⟩ := exists_sum_le 𝓦
  obtain ⟨h, ph, e⟩ : ∃ h > 0, C * h = c / 8 := ⟨c / 8 / C, by positivity, by field_simp⟩
  obtain ⟨κ, k, share⟩ := exists_share L t pr
  obtain ⟨A, cof, fits⟩ := exists_fits F (mul_pos k.1 ph)
  obtain ⟨b, pb, small⟩ := eventually_fine.1 (share.and ((Legs.Box.tendsto_mul t).eventually fits))
  obtain ⟨a, pa, primes⟩ := exists_primes pb (C * radiusSize F / (h * κ * density F * (c / 8))) cof
  obtain ⟨R, prog⟩ := exists_progression L c r t pa b
  use R
  filter_upwards [primes, share, (tendsto_inorm.comp (Legs.Box.tendsto_mul t)).eventually_le_const one_pos] with x ⟨S, heavy, mem⟩ share one P sh tilt z s ps
  have := density_pos F; have := Theta.radiusSize_pos F; have := k.1; have := inorm_pos (t * x)
  have N : (0 : ℝ) < #(P.line x z).support := (share sh z).trans_lt' (by positivity)
  have key p (m : p ∈ S) : Bubbling (P.line x z).support (radius (t * x)) p (ord p (t * (x / primeIdele p))) (κ * (density F / inorm (t * (x / primeIdele p)))) h ∧
      ∀ a ∈ (P.line x z).support, Tilted (P.line x z) ((P.line x z).support.filter (Close p (ord p (t * (x / primeIdele p))) a)) c := by
    obtain ⟨i, m⟩ := mem p m
    obtain ⟨y, rfl⟩ : ∃ y, x = y * primeIdele p ^ 1 := ⟨x / primeIdele p, by simp⟩
    rw [show y * primeIdele p ^ 1 / primeIdele p = y by simp] at m ⊢
    obtain ⟨many, fits⟩ := small y m.2
    replace fits := fits p i 1 (t.1 * z)
    simp only [mul_assoc] at fits
    refine ⟨bubbling_subset fits k (sh.subset _ z) fun a i => (many sh _).trans (Nat.cast_le.2 (sh.card_le i)),
      fun a i => sh.tilted i (prog y m sh tilt (site (y * primeIdele p ^ 1) z a) ?_)⟩
    rwa [Marked.mem_support, Pattern.line_toFun] at i
  have main := sum (card_pos.1 (mod_cast N)) (fun a i b j => isRadius one _ a (sh.subset x z i) b (sh.subset x z j)) (by positivity) ps
    (fun p m => (key p m).1) fun p m => (key p m).2
  rw [sum_congr rfl (g := fun p => h * κ * density F / inorm (t * x) * (Real.log (pnorm p) / pnorm p)) fun p _ => by simp; ring, ← mul_sum, e] at main
  rw [← le_div_iff₀ (by positivity)]
  by_contra! l
  grw [← heavy] at main
  · refine main.not_gt (lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left (b := c / 8) (by linarith) (by positivity))); field_simp
  · linarith

instance unstable : Unstable := ⟨fun {_ F _ _ L _} 𝓦 d g pat C move => by
  obtain ⟨c, p, h⟩ := pat d (by simpa [g.toLinearEquiv.finrank_eq] using Module.finrank_pos (R := ℝ) (M := mixedSpace F)) (Module.finrank ℚ F)
    (1 / 2) (by norm_num) 4⁻¹ (by simp)
  obtain ⟨r, pr, t, shape⟩ := exists_shape L g
  obtain ⟨R, main⟩ := exists_size 𝓦 (div_pos p four_pos) pr t
  refine ⟨c / 4 / 2, by positivity, fun δ q => ?_⟩
  obtain ⟨P, bal, h⟩ := h δ q R
  obtain ⟨φ, n, mem⟩ := move _ P.finite
  obtain ⟨Q, bal, e⟩ := bal.exists_image φ n
  refine ⟨Q, bal, fun u => e u ▸ mem _ ⟨u, rfl⟩, main.mono fun x k => k _ (shape bal) fun u v => (h (g u) (g <| v ·)).elim fun Y h => ⟨φ Y, fun m l => ?_⟩⟩
  simp only [Pattern.comap_toFun, map_add, map_sum, map_zsmul, e, ← φ.map_inf, φ.rk_eq]
  linarith [h.2.1, (excess_eq_rank_sub_rank_inf₂ ..).ge.trans (h.2.2 m l)]⟩

end SteinbergRankThree.Line.Patterns

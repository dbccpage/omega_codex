import Gln.GaussianModel.MaassForms.TwoLegs.Patterns.SolutionCount
import Gln.GaussianModel.MaassForms.TwoLegs.Patterns.Existence
import Gln.GaussianModel.MaassForms.TwoLegs.Boxes.Basic
import Gln.GaussianModel.Foundations.Theta.Marks.AdditiveCharactersLattices
import Gln.GaussianModel.Foundations.Hecke.Equidistribution

noncomputable section
namespace Maass.Legs.Patterns
open GaussianFoundations Finset Filter Topology MeasureTheory Box NumberField NumberField.mixedEmbedding
open GaussianFoundations.Ideles hiding Class fine
open GaussianFoundations.Theta (radius density radiusSize density_pos isRadius)
open scoped Classical
variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {c r : ℝ} {t : Idele F} {P : Pattern L (mixedSpace F)}

structure Shaped (P : Pattern L (mixedSpace F)) (r : ℝ) (t : Idele F) : Prop where
  inner : ∃ z, ∀ w ∈ cube F r, P.mark (z + w) ≠ ⊤
  outer (w) : P.mark w ≠ ⊤ → t.1 * w ∈ cube F 1
  unit (p) : ‖ev p t.1‖ = 1

theorem Shaped.subset (h : Shaped P r t) (x z) : (P.line x z).support ⊆ points t x z := fun _ m => mem_points.2 (h.outer _ (Marked.mem_support.1 m))

section
variable {x : Idele F} {z : Adele F} {p : Place F} {j : ℕ} {a b : F} (h : Shaped P r t) (m : a ∈ (P.line (x * primeIdele p ^ j) z).support)
include h m

theorem Shaped.mem_iff : b ∈ (P.line x (site (x * primeIdele p ^ j) z a)).support ↔
    a + b ∈ (P.line (x * primeIdele p ^ j) z).support.filter (Close p (ord p (t * x)) a) := by
  rw [← support_keep, Marked.mem_support, Marked.mem_support, keep_points P (h.unit p) (h.subset _ _ m), one_mul]

theorem Shaped.card_le : #(P.line x (site (x * primeIdele p ^ j) z a)).support ≤
    #((P.line (x * primeIdele p ^ j) z).support.filter (Close p (ord p (t * x)) a)) := (card_equiv (.addLeft a) fun _ => h.mem_iff m).le

theorem Shaped.tilted (k : Tilted (P.line x (site (x * primeIdele p ^ j) z a)) (P.line x (site (x * primeIdele p ^ j) z a)).support c) :
    Tilted (P.line (x * primeIdele p ^ j) z) ((P.line (x * primeIdele p ^ j) z).support.filter (Close p (ord p (t * x)) a)) c := by
  refine k.imp fun Y k => (add_left_surjective a).forall.2 fun b i => (k b ((h.mem_iff m).2 i)).trans_eq ?_
  rw [keep_points P (h.unit p) (h.subset _ _ m), one_mul, keep_toFun, ite_eq_left (mem_filter.1 i).2]

end

variable (L) in
theorem exists_shape {G : Set (mixedSpace F →L[ℝ] Fin 2 → ℝ)} (c : IsCompact G) (b : ∀ g ∈ G, Function.Bijective g) :
    ∃ r > 0, ∃ t, ∀ {P : Pattern L _} {δ}, P.Balanced δ → ∀ g : mixedSpace F ≃L[ℝ] _, ↑g ∈ G → Shaped (P.comap g) r t := by
  obtain ⟨B, pB, up⟩ := c.isBounded.exists_pos_norm_le
  obtain ⟨μ, pμ, low⟩ := (c.prod (isCompact_sphere (0 : mixedSpace F) 1)).exists_forall_le' (f := fun p => ‖p.1 p.2‖) (a := 0) (by fun_prop)
    fun p m => norm_pos_iff.2 ((map_ne_zero_iff _ (b _ m.1).1).2 (Metric.ne_of_mem_sphere m.2 one_ne_zero))
  refine ⟨4⁻¹ / B, by positivity, realIdele F (-Real.log μ * Module.finrank ℚ F), fun {P δ} h g m => ⟨?_, fun w k => ?_, by simp⟩⟩
  · obtain ⟨z, e, i⟩ : ∃ z : Adele F, arch z = g.symm (fun _ => 2⁻¹) ∧ z ∈ Ideles.integral F := ⟨_, arch_withArch _ 0, fun v => by simp⟩
    refine ⟨z, fun w k => (Pattern.mark_ne_top _).2 ⟨fun top => ?_, add_mem i k.2⟩⟩
    have l : ‖g (arch w)‖ ≤ 4⁻¹ := ((g : mixedSpace F →L[ℝ] _).le_of_opNorm_le_of_le (up _ m) k.1).trans_eq (by field_simp)
    have := h.rk_eq (g (arch (z + w))) fun i _ => by
      have := abs_le.1 ((norm_le_pi_norm _ i).trans l)
      simp [e]; constructor <;> linarith
    rw [show P _ = ⊤ from top] at this; norm_num at this
  · obtain ⟨n, i⟩ := (Pattern.mark_ne_top _).1 k
    have s : g (arch w) ∈ square := not_imp_comm.1 (h.eq_top _) n
    have l : ‖g (arch w)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (abs_of_nonneg (s i trivial).1).trans_le (s i trivial).2.le
    refine ⟨?_, fun v => by simpa using i v⟩
    rw [map_mul, arch_realIdele, ← Algebra.smul_def, _root_.norm_smul, neg_div, mul_div_cancel_right₀ _ (mod_cast Module.finrank_pos.ne'), neg_neg,
      Real.exp_log pμ, Real.norm_of_nonneg pμ.le]
    rcases (norm_nonneg (arch w)).eq_or_lt' with z | p
    · simp [z]
    have := low (g, ‖arch w‖⁻¹ • arch w) ⟨m, by simp [_root_.norm_smul, p.ne']⟩
    simp only [ContinuousLinearEquiv.coe_coe, map_smul, _root_.norm_smul, norm_inv, norm_norm, le_inv_mul_iff₀ p] at this; linarith

variable (L t) in
theorem exists_share (p : 0 < r) : ∃ κ ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ x in Ideles.fine F, ∀ {P : Pattern L _}, Shaped P r t → ∀ z,
    κ * (density F / inorm (t * x)) ≤ #(P.line x z).support := by
  have v : 0 < volume.real (interior (cube F r)) := ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ (interior_mem_nhds.2 (cube_mem_nhds p))).ne'
    (measure_ne_top_of_subset interior_subset isCompact_cube.measure_ne_top)
  obtain ⟨κ, p, l, one⟩ := ((((continuous_mul_const (density F / inorm t)).tendsto' 0 0 (by simp)).eventually_lt_const v).and
    (eventually_le_nhds one_pos)).exists_gt
  refine ⟨κ, ⟨p, one⟩, (lt_sites isCompact_cube le_rfl l).mono fun x h P s z => ?_⟩
  obtain ⟨o, i⟩ := s.inner
  rw [map_mul, ← div_div, ← mul_div_assoc, div_le_iff₀' (inorm_pos x), ← Set.ncard_coe_finset]
  exact (h (z - o)).le.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Set.ncard_le_ncard fun a m => by
    simpa [site, ← add_assoc] using i _ m)) (inorm_pos x).le)

theorem bubbling_subset {A B : Finset F} {ρ p θ n h κ} (b : Bubbling A ρ p θ n (κ * h)) (k : κ ∈ Set.Ioc 0 1) (l : B ⊆ A)
    (c : ∀ a ∈ B, κ * n ≤ #(B.filter (Close p θ a))) : Bubbling B ρ p θ (κ * n) h := by
  refine ⟨mul_pos k.1 b.n_pos, pos_of_mul_pos_right b.h_pos k.1.le, by linarith [b.one_le], b.valuation_le, c, fun a m =>
    (b.radius a (l m)).imp fun ρ e => ⟨e.1, fun x i y j n => (e.2 x (filter_subset_filter _ l i) y (filter_subset_filter _ l j) n).imp_right
      fun e w => (e w).trans ?_⟩⟩
  have := b.n_pos; obtain ⟨_, _⟩ := k
  rw [mul_pow, mul_comm (κ ^ 2), ← mul_assoc]; gcongr; nlinarith

def Tilts (P : Pattern L (mixedSpace F)) (R : ℕ) (c : ℝ) : Prop :=
  ∀ u₀ u₁ u₂, ∃ Y, ∀ i j : ℤ, |i| ≤ R → |j| ≤ R → rk Y / 2 + c ≤ rk (Y ⊓ P (u₀ + i • u₁ + j • u₂))

variable (L c r t) in
theorem exists_progression (two : Module.finrank ℚ F = 2) {a : ℝ} (p : 0 < a) (b : ℝ) : ∃ R : ℕ, ∀ x, inorm x ∈ Set.Icc a b → 
    ∀ {P : Pattern L _}, Shaped P r t → Tilts P R c → ∀ z, P.mark z ≠ ⊤ → Tilted (P.line x z) (P.line x z).support c := by
  have q := inorm_pos t
  obtain ⟨W, S, -, red, fin⟩ := Theta.Marks.exists_moderate (1 : Idele F) (mul_pos q p) (inorm t * b)
  have h := Theta.Marks.exists_lattice S
  rw [two] at h; obtain ⟨w, -, R, h⟩ := h
  refine ⟨R, fun x ⟨_, _⟩ P sh tilt z o => ?_⟩
  obtain ⟨y, m, k, e⟩ := red (t * x) (by rw [map_mul]; constructor <;> gcongr)
  refine (tilt (arch z) (arch (x.1 * algebraMap F _ (w 0 / k))) (arch (x.1 * algebraMap F _ (w 1 / k)))).imp fun Y tilt c i => ?_
  replace o : 0 ∈ points t x z := mem_points.2 (by simpa using sh.outer z o)
  obtain ⟨l, small, eq⟩ := h (k * c) (fin y m _ (.inl (by simpa [← e, mul_assoc] using sub_mem_of_box (sh.subset x z i) o)))
  simp only [Fin.sum_univ_two, Int.norm_eq_abs] at small eq
  rw [Pattern.line_toFun, Pattern.mark, ite_eq_left (P.mark_ne_top.1 (Marked.mem_support.1 i)).2]
  refine (tilt (l 0) (l 1) (by rify; linarith [abs_nonneg (l 1 : ℝ)]) (by rify; linarith [abs_nonneg (l 0 : ℝ)])).trans_eq ?_
  rw [show c = l 0 • (w 0 / k) + l 1 • (w 1 / k) by rw [← smul_div_assoc, ← smul_div_assoc, ← add_div, eq]; simp]
  simp only [site, map_add, map_zsmul, mul_add, mul_smul_comm, add_assoc]

theorem exists_primes {b : ℝ} (p : 0 < b) (W : ℝ) {A : Set (Place F)} (h : A ∈ cofinite) : ∃ a > 0, ∀ᶠ x in Ideles.fine F, ∃ S : Finset (Place F),
    W ≤ ∑ p ∈ S, Real.log (pnorm p) / pnorm p ∧ ∀ p ∈ S, p ∈ A ∧ inorm (x / primeIdele p) ∈ Set.Icc a b := by
  obtain ⟨w, p, l⟩ := exists_ge_ge 0 (2 * W + 1)
  have big : Tendsto (fun x => Real.log b - w + -Real.log (inorm x)) (Ideles.fine F) atTop := tendsto_atTop_add_const_left _ _ (tendsto_neg_atBot_atTop.comp
    (Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_inorm, .of_forall inorm_pos⟩)))
  refine ⟨Real.exp (Real.log b - w), by positivity, ?_⟩
  filter_upwards [big.eventually (PrimeFacts.mertens (K := F) 2⁻¹ (by simp)),
    (mem_cofinite.1 h).eventually_all.2 fun v _ => big.eventually_ge_atTop (Real.log (pnorm v))] with x h out
  set a := Real.log b - w + -Real.log (inorm x) with e
  have f : {v : DegOne F | Real.log (pnorm v.1) ∈ Set.Ioc a (a + w)}.Finite := 
    (GaussianFoundations.finite_pnorm_le F (Real.exp (a + w))).subset fun v m => Real.le_exp_of_log_le m.2
  have k := (abs_le.1 (h (a + w) (by linarith))).1
  rw [primeMass, finsum_mem_eq_finite_toFinset_sum _ f] at k
  refine ⟨f.toFinset.map ⟨_, Subtype.val_injective⟩, by rw [sum_map]; dsimp only [Function.Embedding.coeFn_mk]; linarith, forall_mem_map.2 fun v m => ?_⟩
  obtain ⟨lo, hi⟩ := f.mem_toFinset.1 m
  have : Real.log (inorm (x / primeIdele v.1)) = Real.log (inorm x) + Real.log (pnorm v.1) := by simp [Real.log_mul (inorm_pos x).ne' (pnorm_pos v.1).ne']
  exact ⟨by_contra fun n => (out _ n).not_gt lo, (Real.le_log_iff_exp_le (inorm_pos _)).1 (by erw [this]; linarith),
    (Real.log_le_log_iff (inorm_pos _) ‹_›).1 (by erw [this]; linarith)⟩

theorem exists_size [HasBlocks] (𝓦 : Wide τ F L) (two : Module.finrank ℚ F = 2) (pc : 0 < c) (pr : 0 < r) (t) : ∃ R : ℕ, ∀ᶠ x in Ideles.fine F,
    ∀ P, Shaped P r t → Tilts P R c → ∀ z, ∀ s > 0,
      c / 2 * (s * #(P.line x z).support) ≤ count 𝓦.toMatrices (P.line x z) s (s * #(P.line x z).support / 2) := by
  obtain ⟨C, pC, sum⟩ := exists_sum_le 𝓦
  obtain ⟨h, ph, e⟩ : ∃ h > 0, C * h = c / 8 := ⟨c / 8 / C, by positivity, by field_simp⟩
  obtain ⟨κ, k, share⟩ := exists_share L t pr
  obtain ⟨A, cof, fits⟩ := exists_fits F (mul_pos k.1 ph)
  obtain ⟨b, pb, small⟩ := eventually_fine.1 (share.and ((Box.tendsto_mul t).eventually fits))
  obtain ⟨a, pa, primes⟩ := exists_primes pb (C * radiusSize F / (h * κ * density F * (c / 8))) cof
  obtain ⟨R, prog⟩ := exists_progression L c r t two pa b
  use R
  filter_upwards [primes, share, (tendsto_inorm.comp (Box.tendsto_mul t)).eventually_le_const one_pos] with x ⟨S, heavy, mem⟩ share one P sh tilt z s ps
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

instance [HasBlocks] : Unstable := ⟨fun {_ F _ _ L _} 𝓦 two ⟨c, p, h⟩ => ⟨c / 2, half_pos p, fun δ q G cp b => by
  obtain ⟨r, pr, t, shape⟩ := exists_shape L cp b
  obtain ⟨R, main⟩ := exists_size 𝓦 two p pr t
  obtain ⟨P, bal, h⟩ := h δ q R
  exact ⟨P, bal, fun g m => main.mono fun x k => k _ (shape bal g m) fun u v w => (h (g u) (g v) (g w)).imp fun _ h => by
    simpa only [Pattern.comap_toFun, map_add, map_zsmul] using h.2⟩⟩⟩

end Maass.Legs.Patterns

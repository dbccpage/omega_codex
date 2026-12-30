import Gln.GaussianModel.RationalPoints.Elliptic.ExactnessCriterion
import Gln.GaussianModel.RationalPoints.Construction.Poincare.LinearBound
import Mathlib.Order.Filter.Germ.OrderedMonoid

noncomputable section
namespace GaussianFoundations.Points.Construction.Poincare.Pair
open Lin.Sub Zeros MeasureTheory Filter Topology Herm
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] [Ground k] [Uncountable k] {ι κ E Ω : Type} [Finite ι] [Finite κ] [MeasurableSpace Ω]
  [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E] {K : Lin} [Ranked K] [Module k K.M] [Linear k K]
  {W : FlatSheaf k (Fin 2 → E) K} {e : S.N} (P : Pair W e Ω) {B B' : Set Ω} {H : ℕ+} {s : Fin 2 → ℝ} {N : Herm Four} {a c t A : ℝ} {d : Four → ℤ}
  {F : (Four → M k) → Submodule k (ι → k)} {V : QuotientVectorBundle (Four → M k)} {n : ℕ}

def defect (pos : 0 < A) (a : ℝ) (Y : K.Sub ι) : ℝ :=
  a * W.ht (P.axis 1) Y - A * (P.sections.on A pos).sheaf.ht (P.axis 1, 0) ((P.sections.on A pos).sec a Y)

abbrev defectAt (n : ℕ) (Y : K.Sub ι) : ℝ := P.defect (A := n + (n + 1)) (by positivity) n Y

def product (B : Set Ω) (H : ℕ+) (N : Herm Four) : ℝ := ∫ ω in B, slope 0 (P.gram ω) N / H ^ 2 * (slope 1 (P.gram ω) N / H ^ 2) ∂P.Λ.law

section
omit [Uncountable k]
variable {P} (G : W.Untwisted (P.axis 0) P.N A) {Y : K.Sub ι}

theorem fin_sec {v} (h : W.Fin v Y) (φ a) : G.sheaf.Fin (v, φ) (G.sec a Y) := Class.inf _ (G.fin_Φ φ h) (Class.pow _ (G.fin_T ..))

theorem sec_eq (h : W.Safe (P.axis 0) A a 0 Y) : G.sec a Y = G.Ψ a Y := (G.Ψ_eq h.fin (by simpa using h.le') (by simpa using h.h0)).symm

theorem rk_sec (h : W.Safe (P.axis 0) A a 0 Y) : A * rk (G.sec a Y) = a * rk Y - W.ht (P.axis 0) Y :=
  sec_eq G h ▸ G.rk_Ψ_eq h.fin (by simpa using h.le') (by simpa using h.h1)

theorem sec_inter (f : Matrix κ ι k) (Y : K.Sub ι) (X : K.Sub κ) : G.sec a (Y ⊓ X.scalarComap f) = G.sec a Y ⊓ (G.sec a X).scalarComap f := by
  have := G.Ψ_inf_kcomap (a := a) f ⊤ ⊤
  simp only [scalarComap_top, inf_idem, G.Ψ_top, left_eq_inf] at this
  simp only [FlatSheaf.Values.sec, Hom.map_inf, Hom.map_kcomap, scalarComap_inf]; order

end

theorem sec_image (G : W.Untwisted (P.axis 0) P.N A) (f : Matrix κ ι k) {F'} (b : Subbundle F) (b' : Subbundle F') (e : ∀ p, (F p).map (actₗ k f) = F' p)
    (h₀ : W.Safe (P.axis 0) A a 0 (P.on B H fun p => F p ⊓ LinearMap.ker (actₗ k f))) (h₁ : W.Safe (P.axis 0) A a 0 (P.on B H F))
    (h₂ : W.Safe (P.axis 0) A a 0 (P.on B H F')) : G.sec a (P.on B H F') = (G.sec a (P.on B H F)).scalarMap₂ f := by
  have im := (P.on B H).image f b b' e
  rw [LPoint.ker_eq _ f b (b.ker b' f e) fun _ _ => .rfl] at h₀
  refine (eq_of_le_of_rk_le (by rw [sec_eq G h₁, sec_eq G h₂, im]; exact G.scalarMap_Psi_le f) (le_of_mul_le_mul_left ?_ G.pos)).symm
  have r := rk_sec G h₀
  rw [sec_inter, show G.sec a (⊥ : K.Sub κ) = ⊥ by simp [FlatSheaf.Values.sec]] at r
  linear_combination rk_sec G h₂ - rk_sec G h₁ + r - A * rk_kexact f (G.sec a (P.on B H F)) + a * rk_kexact f (P.on B H F) + a * congrArg rk im +
    (P.exact B H (P.axis 0)).ht_eq f b b' e

variable {P} [Complete K]

namespace Bounded
variable (h : P.Bounded B s)
include h

theorem eventually_safe (b : Subbundle F) (H) : ∀ᶠ n : ℕ in atTop, W.Safe (P.axis 0) (n + (n + 1)) n 0 (P.on B H F) :=
  (tendsto_natCast_atTop_atTop.eventually (h.eventually b H)).mono fun n k => ⟨k.2.fin, by simp, by linarith [n.cast_nonneg (α := ℝ)], by simpa using k.1, k.2.eq (by simp)⟩

omit [Uncountable k] [Complete K] in
theorem eventually_nonneg (N) (H : ℕ+) (i) : ∀ᶠ c in atTop, ∀ᵐ ω ∂P.Λ.law.restrict B, 0 ≤ slope i (P.gram ω) N / H ^ 2 + c := by
  obtain ⟨C, k, m⟩ := h.exists_compact
  obtain ⟨r, l⟩ := k.exists_bound_of_continuousOn (f := fun m => slope i m N / H ^ 2) (by fun_prop)
  exact (eventually_ge_atTop r).mono fun c p => (ae_restrict_iff' h.event).2 (m.mono fun _ h x => by linarith [neg_le_of_abs_le (l _ (h x))])

theorem defect_le (p : ∀ i, P.Predicts i H N) (e : V.cls = n * Vect.L k N) (pos : 0 < A) (bot : W.Safe (P.axis 0) A a 0 (P.on B H V.bot))
    (top : W.Safe (P.axis 0) A a 0 (P.on B H V.top)) (l₀ : ∀ᵐ ω ∂P.Λ.law.restrict B, 0 ≤ slope 0 (P.gram ω) N / H ^ 2 + a)
    (l₁ : ∀ᵐ ω ∂P.Λ.law.restrict B, 0 ≤ slope 1 (P.gram ω) N / H ^ 2 + t) : let G := P.sections.on A pos
    A * G.sheaf.h1 (P.axis 1, 0) (G.sec a (P.on B H V.bot)) (G.sec a (P.on B H V.top)) t ∈
      Set.Icc 0 (n * P.product B H N - (P.defect pos a (P.on B H V.top) - P.defect pos a (P.on B H V.bot))) := by
  intro G
  have q : G.sheaf.IsBundleQuotientAlong (P.axis 1, 0) (G.sec a (P.on B H V.bot)) (G.sec a (P.on B H V.top)) :=
    ⟨fin_sec _ (P.fin_on ..) _ _, fin_sec _ (P.fin_on ..) _ _, inf_le_inf_right _ (G.Φ.mono ((P.exact B H 0).subquotient_pullback_vectorBundle V).le)⟩
  refine ⟨mul_nonneg pos.le (G.sheaf.h1_nonneg q t), ?_⟩
  have le := h.h0_sec_le p e G.toUntwisted (a := a) ⟨top.fin, by simpa using top.h0.le⟩ (by simpa using top.le') t
  let f i (m : Gram) := slope i m N / H ^ 2
  have : ∫ ω in B, max (f 1 (P.gram ω) + t) 0 * max (f 0 (P.gram ω) + a) 0 ∂P.Λ.law =
      ∫ ω in B, f 0 (P.gram ω) * f 1 (P.gram ω) + a * f 1 (P.gram ω) + (t * f 0 (P.gram ω) + a * t) ∂P.Λ.law :=
    integral_congr_ae (by filter_upwards [l₀, l₁] with ω x y; rw [max_eq_left x, max_eq_left y]; ring)
  have i₀ := h.integrable fun m => f 0 m * f 1 m
  have i₁ i c := h.integrable fun m => c * f i m
  rw [this, integral_add (by exact i₀.add (i₁ 1 a)) (by exact (i₁ 0 t).add (integrable_const _)), integral_add i₀ (i₁ 1 a), integral_add (i₁ 0 t) (integrable_const _),
    integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul] at le
  have r := P.rk_on (H := H) h.event V
  simp only [e, map_mul, map_natCast, Vect.rank_L, mul_one, Nat.cast_id] at r
  unfold defect product
  linear_combination le - A * G.sheaf.h0_sub_h1 q t - a * P.deg_axis h.event e H 1 - t * P.deg_axis h.event e H 0 - a * t * r -
    t * rk_sec G.toUntwisted top + t * rk_sec G.toUntwisted bot

theorem eventually_le (p : ∀ i, P.Predicts i H N) (e : V.cls = Vect.L k N) :
    ∀ᶠ n in atTop, P.defectAt n (P.on B H V.top) - P.defectAt n (P.on B H V.bot) ≤ P.product B H N := by
  obtain ⟨t, l₁⟩ := (h.eventually_nonneg N H 1).exists
  filter_upwards [h.eventually_safe V.bot_bundle H, h.eventually_safe V.top_bundle H, tendsto_natCast_atTop_atTop.eventually (h.eventually_nonneg N H 0)] with n a b l₀
  have := h.defect_le p (n := 1) (by simpa) (by positivity) a b l₀ l₁
  simpa using this.1.trans this.2

theorem eventually_exact (H) (f : Matrix κ ι k) {F₀ F'} (b₀ : Subbundle F₀) (b : Subbundle F) (b' : Subbundle F') (e : ∀ p, (F p).map (actₗ k f) = F' p)
    (z : ∀ p v, v ∈ F₀ p ↔ v ∈ F p ∧ act f v = 0) :
    ∀ᶠ n in atTop, P.defectAt n (P.on B H F) = P.defectAt n (P.on B H F₀) + P.defectAt n (P.on B H F') := by
  let G (n : ℕ) := (P.sections.on (n + (n + 1)) (by positivity)).toUntwisted
  have fin n {ι : Type} [Finite ι] (F : _ → Submodule k (ι → k)) := fin_sec (G n) (P.fin_on B H (P.axis 1) F) 0 n
  have base n : (G n).sheaf.Neutral (P.axis 1, 0) ((G n).sec n (P.Λ B)) :=
    Class.inf _ ((G n).neutral_Φ _ ((P.invariant B).neutral _)) (Class.pow _ ((G n).neutral_T ..))
  have point : EventualPoint atTop (fun n => (G n).sheaf.ev (P.axis 1, 0) ((G n).sec n (P.Λ B)))
      fun n _ _ F => (G n).sheaf.ev (P.axis 1, 0) ((G n).sec n (P.on B H F)) :=
    { bdl n _ _ _ _ := (G n).sheaf.bundle_eval_of_fin (fin ..)
      top n _ _ := by rw [← PHom.map_pow _ ((G n).sheaf.fin_of_neutral (base n))]; congr 1; ext; simp [FlatSheaf.Values.sec, forall_and]
      bot n _ _ := by simp [FlatSheaf.Values.sec]
      inter n _ _ _ _ f _ _ _ a b c e := by
        rw [LPoint.inter _ f a b c e, sec_inter, PHom.map_inf _ (fin ..) (Class.kcomap _ (fin ..)), PHom.map_kcomap _ _ (fin ..)]
      image f _ _ a b e := by
        filter_upwards [h.eventually_safe (a.ker b f e) H, h.eventually_safe a H, h.eventually_safe b H] with n x y z
        rw [P.sec_image (G n) f a b e x y z, PHom.map_scalarMap_of_class _ _ (fin ..)] }
  let g (n : ℕ) d (m : Gram) := slope 0 m (diag d) / H ^ 2 * (slope 1 m (diag d) / H ^ 2) + n * (slope 1 m (diag d) / H ^ 2)
  refine ((point.loss_eq_zero (fun n d => (∫ ω in B, g n d (P.gram ω) ∂P.Λ.law) / (n + (n + 1))) (fun n d j => ?_)
    (.of_forall fun n => ((G n).sheaf.ht_of_neutral (base n)).trans (by simp [g])) (fun V d e => ?_) f b b' e).and
      (point.image f b b' e)).mono fun n ⟨l, im⟩ => ?_
  · rw [← add_div, ← integral_add (h.integrable (g n _)) (h.integrable (g n _)), ← mul_div_assoc, ← integral_const_mul]
    congr 2 with ω
    simp only [g, slope_diag]; fin_cases j <;> simp <;> ring
  · filter_upwards [h.eventually_le (P.predicts_diag · H d) e] with n l
    rw [le_div_iff₀ (by positivity), integral_add (h.integrable fun m => slope 0 m (diag d) / H ^ 2 * (slope 1 m (diag d) / H ^ 2))
      (h.integrable fun m => n * (slope 1 m (diag d) / H ^ 2)), integral_const_mul]
    have := P.deg_axis h.event (n := 1) (by simpa using e) H 1
    simp only [defect, product, FlatSheaf.ht, Nat.cast_one] at l this
    linear_combination l + n * this
  · have := point.inter n f b (.const ⊥) b₀ z
    rw [point.bot] at this; rw [loss, scalarKer, ← this, ← im] at l
    have x := (P.exact B H (P.axis 1)).ht_eq f b b' e
    rw [← LPoint.ker_eq _ f b b₀ z] at x
    simp only [defect, FlatSheaf.ht] at x ⊢
    linear_combination n * x - (n + (n + 1)) * l

theorem eventually_eq {α : Type} [Fintype α] (x : α → Fin 2) (r : α → Fin 2 → GaussianInt) {N : (α → ℤ) → Herm Four}
    (sum : ∀ d, N d = ∑ j, d j • square (onAxis (x j) (r j))) (p : ∀ d i, P.Predicts i H (N d)) {d} (e : V.cls = n * Vect.L k (N d)) :
    ∀ᶠ m in atTop, P.defectAt m (P.on B H V.top) - P.defectAt m (P.on B H V.bot) = n * P.product B H (N d) := by
  classical
  obtain ⟨χ, adds, eq, -⟩ := Vect.exists_adds (G := Germ (atTop : Filter ℕ) ℝ) (fun F => ((P.defectAt · (P.on B H F)) : ℕ → ℝ))
    fun f _ _ _ a b c e z => Germ.coe_eq.2 (h.eventually_exact H f a b c e z)
  let δ d : Germ (atTop : Filter ℕ) ℝ := (P.product B H (N d) : ℝ) - χ (Vect.L k (N d))
  have le d : 0 ≤ δ d := sub_nonneg.2 (by rw [← Vect.cls_out (Vect.L k _), eq]; exact h.eventually_le (p d) (Vect.cls_out _))
  have step d j (z : δ d = 0) : δ (d + Pi.single j 1) = 0 ∧ δ (d - Pi.single j 1) = 0 := by
    have a : N (d + Pi.single j 1) = N d + square (onAxis (x j) (r j)) := by simp [sum, add_smul, Finset.sum_add_distrib, Pi.single_apply]
    have b : N (d - Pi.single j 1) = N d - square (onAxis (x j) (r j)) := by simp [sum, sub_smul, Pi.single_apply]
    have i N := h.integrable fun m => slope 0 m N / H ^ 2 * (slope 1 m N / H ^ 2)
    have : P.product B H (N d + square (onAxis (x j) (r j))) + P.product B H (N d - square (onAxis (x j) (r j))) = 2 • P.product B H (N d) := by
      rw [product, product, product, ← integral_add (i _) (i _), nsmul_eq_mul, ← integral_const_mul]
      congr with ω; generalize x j = y; fin_cases y <;> simp [slope_square] <;> ring
    refine (add_eq_zero_iff_of_nonneg (le _) (le _)).1 ?_
    simp only [δ, a, b]
    rw [sub_add_sub_comm, adds.determinantal, sub_eq_zero]; dsimp only; rw [← sub_eq_zero.1 z]
    exact congrArg Germ.const this
  have all d' : ∀ d, δ d = 0 → δ (d + d') = 0 := by
    induction d' using Pi.single_induction with intro d z
    | zero => simpa
    | add _ _ a b => exact add_assoc d .. ▸ b _ (a _ z)
    | single j m =>
      induction m with
      | zero => simpa
      | succ m ih => rw [Pi.single_add, ← add_assoc]; exact (step _ j ih).1
      | pred m ih => rw [Pi.single_sub, ← add_sub_assoc]; exact (step _ j ih).2
  have z := all d 0 (by
    have (m : ℕ) : P.defectAt m ((P.Λ B).pow Unit) = 0 ∧ P.defectAt m (⊥ : K.Sub Unit) = 0 := by
      refine ⟨?_, by simp [defect, FlatSheaf.Values.sec]⟩
      rw [defectAt, defect, W.ht_of_neutral (P.neutral ..), FlatSheaf.ht_of_neutral]; · simp
      exact Class.inf _ (FlatSheaf.Untwisted.neutral_Φ _ _ (P.neutral ..)) (Class.pow _ (FlatSheaf.Untwisted.neutral_T ..))
    simp at this; simp [δ, sum, product, Vect.one_def, eq, this]; rfl)
  refine Germ.coe_eq.1 ((eq V).symm.trans ?_)
  rw [zero_add] at z; rw [e, adds.natCast_mul, ← sub_eq_zero.1 z, ← nsmul_eq_mul]; rfl

theorem eventually_diag (e : V.cls = n * Vect.L k (diag d)) :
    ∀ᶠ m in atTop, P.defectAt m (P.on B H V.top) - P.defectAt m (P.on B H V.bot) = n * P.product B H (diag d) :=
  h.eventually_eq Prod.fst (fun j : Four => Pi.single j.2 1) (N := diag) (fun d => by simp only [diag_eq, onAxis_single]) (fun d i => P.predicts_diag i H d) e

omit [Uncountable k] [Complete K] in
theorem slope_nonneg (f : Fits s H d c) (i) : ∀ᵐ ω ∂P.Λ.law.restrict B, 0 ≤ slope i (P.gram ω) (diag d) / H ^ 2 + c :=
  (h.abs_slope_le f i).mono fun _ l => by linarith [neg_le_of_abs_le l]

theorem eventually_const (f : Fits s H d a) (b : Subbundle F) (cov : Covered F (diag d)) (pos : 0 < A) (safe : W.Safe (P.axis 0) A a 0 (P.on B H F)) :
    ∀ᶠ n in atTop, P.defectAt n (P.on B H F) = P.defect pos a (P.on B H F) := by
  obtain ⟨_, _, C, g, r, b', e, m⟩ := cov
  have low := h.h1_eq f b' (.of_eq b' e) 0
  rw [Vect.of_eq b', ← map_neg] at e
  have le : a ≤ A := by simpa using safe.le'
  filter_upwards [h.eventually_safe b H, h.eventually_safe b' H, h.eventually_diag (H := H) e, tendsto_natCast_atTop_atTop.eventually_ge_atTop A] with n sF sC eq l
  have pos' : (0 : ℝ) < n + (n + 1) := by positivity
  have u : (n : ℝ) ≤ n + (n + 1) := by linarith
  let G := (P.sections.on _ pos').toUntwisted
  have lower {ι : Type} [Finite ι] {Y : K.Sub ι} (s : W.Safe (P.axis 0) (n + (n + 1)) n 0 Y) (z : W.h1 (P.axis 0) ⊥ Y a = 0) : W.Safe (P.axis 0) (n + (n + 1)) a 0 Y :=
    ⟨s.fin, safe.le, by linarith, by simpa, W.h0_eq_zero (W.isBundleQuotientAlong_top s.fin) s.h0 (by linarith)⟩
  have fin := sec_eq G sC ▸ fin_sec G (P.fin_on B H (P.axis 1) C) 0 n
  have onto : G.Onto (P.axis 1) a n (P.on B H C) := by
    refine ⟨safe.le, le.trans l, u, P.fin_on .., fin, G.Ψ_sup_eq safe.le (le.trans l) u sC.fin low,
      (G.le_ht_Ψ sC.fin (P.fin_on ..) fin low safe.le (le.trans l) u).antisymm' ?_⟩
    have := h.defect_le (P.predicts_diag · H _) e pos' (FlatSheaf.safe_of_neutral (by simp) safe.le (by linarith)) (lower sC low) (h.slope_nonneg f.neg 0)
      (h.slope_nonneg f.neg 1)
    replace := this.1.trans this.2
    rw [← eq] at this
    simp only [defect, LPoint.bot, sec_eq _ sC, sec_eq _ (lower sC low)] at this
    simp only [FlatSheaf.Values.sec, Lax.map_bot, bot_inf_eq, FlatSheaf.ht_bot] at this
    linarith
  have im := (P.on B H).image g b' b m
  have := (im ▸ onto.onto_scalarMap g (im ▸ ((P.exact B H _).ht_eq g b' b m).le) (im ▸ sec_eq G sF ▸ fin_sec G (P.fin_on ..) 0 n)).ht_eq
  simp only [defect, sec_eq _ sF, sec_eq _ safe]
  linarith [P.sections.ht_eq pos pos' safe.fin (P.fin_on B H (P.axis 1) F) le (l.trans u) (by simpa using safe.h0)]

theorem exists_safe (f : Fits s H d a) (p : 0 ≤ a) (b : Subbundle F) (cov : Covered F (diag d)) : ∃ A > 0, W.Safe (P.axis 0) A a 0 (P.on B H F) :=
  let ⟨c, q, k⟩ := ((eventually_gt_atTop 0).and (h.eventually b H)).exists
  ⟨a + c, by positivity, k.2.fin, p, by linarith, by simpa using h.h1_eq f b cov 0, k.2.eq (by simp)⟩

theorem exists_const (b : Subbundle F) (H) : ∃ c, ∀ᶠ n in atTop, P.defectAt n (P.on B H F) = c := by
  obtain ⟨m, cov⟩ := b.exists_covered
  rw [nsmul_one_eq] at cov
  obtain ⟨a, p, f⟩ := ((eventually_ge_atTop 0).and (eventually_fits s H fun _ => m)).exists
  obtain ⟨A, pos, safe⟩ := h.exists_safe f p b cov
  exact ⟨_, h.eventually_const f b cov pos safe⟩

end Bounded

variable (P) in
def χ (B : Set Ω) (H : ℕ+) (w : Vect (Four → M k)) : ℝ := limUnder atTop fun n => P.defectAt n (P.on B H w.out.top) - P.defectAt n (P.on B H w.out.bot)

namespace Bounded
variable (h : P.Bounded B s)
include h

theorem eventually_χ (V : QuotientVectorBundle (Four → M k)) (H) : ∀ᶠ n in atTop, P.defectAt n (P.on B H V.top) - P.defectAt n (P.on B H V.bot) = P.χ B H V.cls := by
  obtain ⟨f, -, eq, -⟩ := Vect.exists_adds (G := Germ (atTop : Filter ℕ) ℝ) (fun F => ((P.defectAt · (P.on B H F)) : ℕ → ℝ))
    fun f _ _ _ a b c e z => Germ.coe_eq.2 (h.eventually_exact H f a b c e z)
  obtain ⟨a, p⟩ := h.exists_const V.cls.out.top_bundle H
  obtain ⟨b, q⟩ := h.exists_const V.cls.out.bot_bundle H
  have := EventuallyEq.sub p q
  rw [show P.χ B H V.cls = a - b from (tendsto_const_nhds.congr' this.symm).limUnder_eq]
  exact (Germ.coe_eq.1 ((eq V).symm.trans (.trans (by simp) (eq V.cls.out)))).trans this

theorem χ_eq (e : ∀ᶠ n in atTop, P.defectAt n (P.on B H V.top) - P.defectAt n (P.on B H V.bot) = c) : P.χ B H V.cls = c :=
  let ⟨_, a, b⟩ := ((h.eventually_χ V H).and e).exists; a.symm.trans b

theorem adds (H) : Vect.Adds (P.χ B H) := by
  rintro _ _ _ ⟨a, b, c, l, l'⟩
  refine h.χ_eq ?_
  filter_upwards [h.eventually_χ ⟨b, a, l⟩ H, h.eventually_χ ⟨c, b, l'⟩ H] with n x y
  linarith

theorem defect_eq (f : Fits s H d a) (b : Subbundle F) (cov : Covered F (diag d)) (pos : 0 < A) (safe : W.Safe (P.axis 0) A a 0 (P.on B H F)) :
    P.defect pos a (P.on B H F) = P.χ B H (.of F) := by
  rw [Vect.of_eq b, h.χ_eq]
  filter_upwards [h.eventually_const f b cov pos safe] with n e
  rw [e, sub_eq_self]; simp [defect, FlatSheaf.Values.sec]

theorem χ_le (f : Fits s H d a) (p : 0 ≤ a) (e : Effective N) (e' : Effective (diag d - N)) : P.χ B H (Vect.L k (-N)) ≤ a ^ 2 * P.Λ.law.real B := by
  obtain ⟨_, _, F, b, cls⟩ := Vect.exists_sub k e
  have cov := (Covered.of_eq b (n := 1) (by simpa)).mono e'
  obtain ⟨A, pos, safe⟩ := h.exists_safe f p b cov
  have r := P.rk_on (H := H) h.event (.sub b)
  have l := (W.le_h1 (W.isBundleQuotientAlong_bot (P.fin_on ..)) (Class.bot _) le_rfl bot_le a).trans_eq (h.h1_eq f b cov 1)
  simp [← Vect.of_eq b, cls] at r l
  rw [← cls, ← h.defect_eq f b cov pos safe, defect, ← r]
  nlinarith [mul_nonneg pos.le (FlatSheaf.ht_nonneg _ (fin_sec (P.sections.on A pos).toUntwisted (P.fin_on B H (P.axis 1) F) 0 a))]

theorem χ_diag (H d) : P.χ B H (Vect.L k (diag d)) = P.product B H (diag d) := by
  simpa using h.χ_eq (h.eventually_diag (H := H) (V := (Vect.L k (diag d)).out) (n := 1) (d := d) (by simp))

theorem χ_squares (a b) : P.χ B 1 (Vect.L k (square (onAxis 0 a) + square (onAxis 1 b))) = ∫ ω in B, rowHeight a (P.gram ω) * rowHeight b (P.gram ω) ∂P.Λ.law := by
  simpa [product, slope_square] using h.χ_eq (h.eventually_eq id ![a, b] (fun _ => rfl) (fun d i => P.predicts_squares i 1 ![a, b] d) (d := 1) (n := 1)
    (V := (Vect.L k (square (onAxis 0 a) + square (onAxis 1 b))).out) (by simp))

theorem χ_scale (H n : ℕ+) (N) : P.χ B (H * n) (Vect.L k ((n : ℕ) ^ 2 • N)) = P.χ B H (Vect.L k N) := by
  rw [← pull_nsmul]
  induction Vect.L k N with | cls V =>
  rw [Vect.pull_cls]
  exact h.χ_eq (by simpa only [P.on_scale (H := H) n V.top_bundle, P.on_scale (H := H) n V.bot_bundle] using h.eventually_χ V H)

end Bounded

theorem Bounded.χ_union (h : P.Bounded (B ∪ B') s) (b : MeasurableSet B) (b' : MeasurableSet B') (d : Disjoint B B') (H w) :
    P.χ (B ∪ B') H w = P.χ B H w + P.χ B' H w := by
  have h₁ := h.mono b (by simp); have h₂ := h.mono b' (by simp)
  have key {ι : Type} [Finite ι] {F : _ → Submodule k (ι → k)} (f : Subbundle F) :
      ∀ᶠ n in atTop, P.defectAt n (P.on (B ∪ B') H F) = P.defectAt n (P.on B H F) + P.defectAt n (P.on B' H F) := by
    filter_upwards [h.eventually_safe f H, h₁.eventually_safe f H, h₂.eventually_safe f H] with n s s₁ s₂
    let G := (P.sections.on (n + (n + 1)) (by positivity)).toUntwisted
    have u := P.on_union (H := H) F b b' d
    have ht x := u ▸ W.ht_direct_sum (P.neutral B x) (P.neutral ..) (P.disjoint_pow b d) (P.fin_on ..) (P.fin_on ..) (P.on_le (H := H) F) (P.on_le (H := H) F)
    have dis : Disjoint (G.Φ ((P.Λ B).pow ι)) (G.Φ ((P.Λ B').pow ι)) := by rw [disjoint_iff, ← Hom.map_inf, (P.disjoint_pow b d).eq_bot]; simp
    have sup : G.sec n (P.on B H F) ⊔ G.sec n (P.on B' H F) = G.sec n (P.on (B ∪ B') H F) := by
      refine eq_of_le_of_rk_le (sup_le (inf_le_inf_right _ (G.Φ.mono (u ▸ le_sup_left))) (inf_le_inf_right _ (G.Φ.mono (u ▸ le_sup_right))))
        (le_of_mul_le_mul_left ?_ G.pos)
      have := rk_sup_add_inf (G.sec n (P.on B H F)) (G.sec n (P.on B' H F))
      rw [(dis.mono (inf_le_of_left_le (G.Φ.mono (P.on_le F))) (inf_le_of_left_le (G.Φ.mono (P.on_le F))) :
        Disjoint (G.sec n (P.on B H F)) (G.sec n (P.on B' H F))).eq_bot (a := G.sec n _) (b := G.sec n _), rk_bot] at this
      linear_combination rk_sec G s - rk_sec G s₁ - rk_sec G s₂ - (n + (n + 1)) * this - ht (P.axis 0) + (n : ℝ) * (congrArg rk u).trans_le (rk_sup_le ..)
    have := sup ▸ G.sheaf.ht_direct_sum (G.neutral_Φ 0 (P.neutral B (P.axis 1))) (G.neutral_Φ 0 (P.neutral ..)) dis (fin_sec G (P.fin_on B H _ F) 0 n)
      (fin_sec G (P.fin_on B' H _ F) 0 n) (inf_le_of_left_le (G.Φ.mono (P.on_le F))) (inf_le_of_left_le (G.Φ.mono (P.on_le F)))
    simp only [defect]; linear_combination n * ht (P.axis 1) - (n + (n + 1)) * this
  induction w with | cls V =>
  refine h.χ_eq ?_
  filter_upwards [h₁.eventually_χ V H, h₂.eventually_χ V H, key V.top_bundle, key V.bot_bundle] with n _ _ _ _
  linarith

end GaussianFoundations.Points.Construction.Poincare.Pair

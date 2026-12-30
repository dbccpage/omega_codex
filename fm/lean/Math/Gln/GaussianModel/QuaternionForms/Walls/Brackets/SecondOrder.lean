import Gln.GaussianModel.QuaternionForms.Walls.Brackets.ConcaveDifferences

noncomputable section
namespace QuaternionForms.Walls.Brackets
open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff
set_option linter.unusedSectionVars false

variable {κ E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {Φ Ψ : E → ℝ} {v w y : E}

def dd (v : E) (Φ : E → ℝ) (y : E) : ℝ := fderiv ℝ Φ y v

def jet (Φ : E → ℝ) (y v : E) : ℝ × ℝ := (dd v Φ y, dd v (dd v Φ) y)

theorem contDiff_directionalDeriv (a : ContDiff ℝ ∞ Φ) : ContDiff ℝ ∞ (dd v Φ) := (contDiff_infty_iff_fderiv.1 a).2.clm_apply contDiff_const
theorem hasFDeriv {Φ : E → F} (a : ContDiff ℝ ∞ Φ) (y) : HasFDerivAt Φ (fderiv ℝ Φ y) y := ((contDiff_infty_iff_fderiv.1 a).1 y).hasFDerivAt

theorem directionalDeriv_add (a : ContDiff ℝ ∞ Φ) (b : ContDiff ℝ ∞ Ψ) : dd v (Φ + Ψ) = dd v Φ + dd v Ψ := by
  ext y; simp [dd, ((hasFDeriv a y).add (hasFDeriv b y)).fderiv]

theorem directionalDeriv_mul (a : ContDiff ℝ ∞ Φ) (b : ContDiff ℝ ∞ Ψ) : dd v (Φ * Ψ) = Φ * dd v Ψ + Ψ * dd v Φ := by
  ext y; simp [dd, ((hasFDeriv a y).mul (hasFDeriv b y)).fderiv]

theorem directionalDeriv_smul (r : ℝ) : dd v (r • Φ) = r • dd v Φ := by ext y; simp [dd, fderiv_const_smul_field]

theorem directionalDeriv_directionalDeriv₂ (a : ContDiff ℝ ∞ Φ) : dd v (dd w Φ) y = fderiv ℝ (fderiv ℝ Φ) y v w := by
  unfold dd; simp [((hasFDeriv (contDiff_infty_iff_fderiv.1 a).2 y).clm_apply (hasFDerivAt_const w y)).fderiv]

theorem directionalDeriv_comp (a : ContDiff ℝ ∞ Φ) (l : F →L[ℝ] E) (v y) : dd v (fun y => Φ (l y)) y = dd (l v) Φ (l y) :=
  congr($(((hasFDeriv a _).comp y l.hasFDerivAt).fderiv) v)

theorem directionalDeriv_clm (l : E →L[ℝ] ℝ) (v y) : dd v l y = l v := by simp [dd]

theorem jet_mul (a : ContDiff ℝ ∞ Φ) (b : ContDiff ℝ ∞ Ψ) :
    jet (Φ * Ψ) y v = Φ y • jet Ψ y v + Ψ y • jet Φ y v + (0, 2 * dd v Φ y * dd v Ψ y) := by
  rw [jet, directionalDeriv_mul a b, directionalDeriv_add (Φ := Φ * _) (Ψ := Ψ * _) (a.mul (contDiff_directionalDeriv b)) (b.mul (contDiff_directionalDeriv a)), directionalDeriv_mul a (contDiff_directionalDeriv b), directionalDeriv_mul b (contDiff_directionalDeriv a)]
  simp [jet]; ring

theorem flat_comp (a : ContDiff ℝ ∞ Φ) {Ψ : F → E} (b : ContDiff ℝ ∞ Ψ) {y} (e : jet Φ (Ψ y) = 0) : fderiv ℝ (fderiv ℝ (Φ ∘ Ψ)) y = 0 := by
  have e₁ : fderiv ℝ Φ (Ψ y) = 0 := by ext v; exact congr(($e v).1)
  have e₂ : fderiv ℝ (fderiv ℝ Φ) (Ψ y) = 0 := by
    have z v : fderiv ℝ (fderiv ℝ Φ) (Ψ y) v v = 0 := (directionalDeriv_directionalDeriv₂ a).symm.trans congr(($e v).2)
    ext v w
    simpa [z v, z w, second_derivative_symmetric (hasFDeriv a) (hasFDeriv (contDiff_infty_iff_fderiv.1 a).2 (Ψ y)) w v] using z (v + w)
  rw [show fderiv ℝ (Φ ∘ Ψ) = _ from funext fun y => ((hasFDeriv a _).comp y (hasFDeriv b y)).fderiv]
  exact (((hasFDeriv (contDiff_infty_iff_fderiv.1 a).2 _).comp y (hasFDeriv b y)).clm_comp
    (hasFDeriv (contDiff_infty_iff_fderiv.1 b).2 y)).fderiv.trans (by simp [e₁, e₂])

theorem clm_pi [Fintype κ] [DecidableEq κ] (l : (κ → ℝ) →L[ℝ] ℝ) (v) : l v = ∑ a, l (Pi.single a 1) * v a := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp [mul_comm]

theorem directionalDeriv_eq_sum_partialDeriv [Fintype κ] [DecidableEq κ] (Φ : (κ → ℝ) → ℝ) (v y) : dd v Φ y = ∑ a, pd a Φ y * v a := clm_pi _ v

theorem directionalDeriv_second_eq_sum [Fintype κ] [DecidableEq κ] {Φ : (κ → ℝ) → ℝ} (d : ContDiff ℝ ∞ Φ) (v y) :
    dd v (dd v Φ) y = ∑ a, ∑ b, pd a (pd b Φ) y * v a * v b := by
  refine (directionalDeriv_eq_sum_partialDeriv ..).trans (Fintype.sum_congr _ _ fun a => ?_)
  rw [show pd a (dd v Φ) y = _ from directionalDeriv_directionalDeriv₂ d, clm_pi, Finset.sum_mul]
  exact Fintype.sum_congr _ _ fun b => by rw [← directionalDeriv_directionalDeriv₂ d, mul_right_comm]; rfl

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] (H : Set (X → ℝ≥0∞)) [Boxed H]
  (μ : Multiset (X → ℝ) → Measure X)

def form : Form X → Fn X
  | .hess f => slot H μ f
  | .mul f g => fun φ m => 2⁻¹ * (slot H μ (f * g) φ m - slot H μ g (φ * f) m - slot H μ f (φ * g) m)

def Symbol (m : Multiset (X → ℝ)) (S : Set X) (u : X → E) (L : (X → ℝ) → ℝ) (p : X → E → ℝ × ℝ) : Prop := IsMeasureOn L S ∧
  ∃ P : X → E → ℝ, (∀ x, ContDiff ℝ ∞ (P x)) ∧ (∀ x v, jet (P x) (u x) v = p x v) ∧ Negligible S fun x φ => L φ - slot H μ (P x ∘ u) φ m

variable {H μ} {S : Set X} {φ f g : X → ℝ} {d : ℕ} {m : Multiset (X → ℝ)} {u : X → E} {L L' : (X → ℝ) → ℝ} {p p' : X → E → ℝ × ℝ}

theorem Symbol.congr (a : Symbol H μ m S u L p) (e : ∀ φ, TestOn S φ → L' φ = L φ) (q : ∀ x v, p x v = p' x v) : Symbol H μ m S u L' p' :=
  ⟨measure_of_compact fun _ s _ => ⟨L, a.1.mono s, fun φ t => e φ (t.mono s)⟩,
    a.2.imp fun _ ⟨d, j, n⟩ => ⟨d, fun x v => (j x v).trans (q x v), n.congr fun _ _ φ t => by rw [e φ t]⟩⟩

theorem diffAt_comp (U : SmoothOn H u S) (a : ContDiff ℝ ∞ Φ) : ∀ x ∈ S, DiffAt H (Φ ∘ u) x := fun x h => diffAt ((U x h).comp a)
theorem continuousOn_comp (U : SmoothOn H u S) (a : ContDiff ℝ ∞ Φ) : ContinuousOn (Φ ∘ u) S := continuousOn fun x h => (U x h).comp a

section
variable (W : IsWalls H d μ) (s : S ⊆ concaveSet H m) (U : SmoothOn H u S)
include W s U

theorem Symbol.add (a : Symbol H μ m S u L p) (b : Symbol H μ m S u L' p') : Symbol H μ m S u (fun φ => L φ + L' φ) fun x v => p x v + p' x v := by
  obtain ⟨⟨a, P, d, j, n⟩, b, Q, d', j', n'⟩ := And.intro a b
  refine ⟨a.add b, fun x => P x + Q x, fun x => (d x).add (d' x), fun x v => ?_, (n.add n').congr fun x _ φ t => ?_⟩
  · simp [← j, ← j', jet, directionalDeriv_add, d, d', contDiff_directionalDeriv]
  · rw [Pi.add_comp, slot_add W s t (diffAt_comp U (d x)) (diffAt_comp U (d' x))]; ring

theorem Symbol.sum [Fintype κ] {L : κ → (X → ℝ) → ℝ} {p : κ → X → E → ℝ × ℝ} (a : ∀ i, Symbol H μ m S u (L i) (p i)) :
    Symbol H μ m S u (fun φ => ∑ i, L i φ) fun x v => ∑ i, p i x v := by
  induction (Finset.univ : Finset κ) using Finset.cons_induction with
  | empty => exact ⟨.zero, 0, fun _ => contDiff_const, by unfold jet dd; simp, Negligible.zero.congr fun x _ φ t => by simp [slot_zero W s t]⟩
  | cons i _ _ h => simpa only [Finset.sum_cons] using (a i).add W s U h

theorem symbol_hess (k : IsCompact S) (a : ContDiff ℝ ∞ Φ) (c : ContinuousOn f S) :
    Symbol H μ m S u (fun φ => slot H μ (Φ ∘ u) (φ * f) m) fun x v => f x • jet Φ (u x) v :=
  have M := slot_measure W s (diffAt_comp U a)
  ⟨M.mul_continuousOn c, fun x => f x • Φ, fun x => a.const_smul (f x), fun x v => by simp [jet, directionalDeriv_smul],
    (negligible_freeze M k c).congr fun x _ φ t => by rw [← slot_smul W s t (diffAt_comp U a)]; rfl⟩

theorem symbol_mul (k : IsCompact S) (a : ContDiff ℝ ∞ Φ) (b : ContDiff ℝ ∞ Ψ) (c : ContinuousOn f S) :
    Symbol H μ m S u (fun φ => form H μ (.mul (Φ ∘ u) (Ψ ∘ u)) (φ * f) m) fun x v => (0, f x * dd v Φ (u x) * dd v Ψ (u x)) := by
  have A {Φ : E → ℝ} {f} (a : ContDiff ℝ ∞ Φ) (c : ContinuousOn f S) (r : ℝ) :
      Symbol H μ m S u (fun φ => r * slot H μ (Φ ∘ u) (φ * f) m) fun x v => (r * f x) • jet Φ (u x) v :=
    (symbol_hess W s U k a (f := r • f) (c.const_smul r)).congr
      (fun φ t => by rw [mul_smul_comm, apply_smul (slot_measure W s (diffAt_comp U a)) (t.mul c)]) fun _ _ => rfl
  refine (((A (Φ := Φ * Ψ) (a.mul b) c 2⁻¹).add W s U (A b (c.mul (continuousOn_comp U a)) (-2⁻¹))).add W s U
    (A a (c.mul (continuousOn_comp U b)) (-2⁻¹))).congr (fun φ _ => by simp only [form, mul_assoc, Pi.mul_comp]; ring) fun x v => ?_
  rw [jet_mul a b]; ext <;> simp <;> ring

theorem Symbol.unique (a : Symbol H μ m S u L p) (b : Symbol H μ m S u L' p') (t : TestOn S φ) (e : ∀ x v, p x v = p' x v) : L φ = L' φ := by
  suffices h : ∀ {L L'}, Symbol H μ m S u L p → Symbol H μ m S u L' p → ∀ φ, TestOn S φ → 0 ≤ φ → L φ ≤ L' φ by
    obtain rfl : p = p' := funext₂ e
    exact eq_of_nonneg a.1 b.1 t fun φ t n => (h a b φ t n).antisymm (h b a φ t n)
  rintro L L' ⟨a, P, dP, jP, N, n, hN⟩ ⟨b, Q, dQ, jQ, N', n', hN'⟩ φ t φ₀
  refine le_of_local a b t φ₀ fun x hx => ?_
  obtain ⟨_, h, Ψ, dΨ, K, box, k, aff, eq⟩ := exists_chart (U x hx)
  refine small_intro (boxes_nhds box) fun φ t box φ₀ => sub_nonneg.1 ?_
  obtain ⟨M, o, hM⟩ := slot_flat W (t.2.trans s) k aff box
  refine nonneg_of_density ((measure_sub b a).mono t.2) (((n.add n').mono t.2).add o) (testOn_self t.1) φ₀ fun x hx ε ε₀ => ?_
  have D : ContDiff ℝ ∞ (P x - Q x) := (dP x).sub (dQ x)
  have J : jet (P x - Q x) (u x) = 0 := funext fun v => by
    have := (jP x v).trans (jQ x v).symm
    rw [← sub_add_cancel (P x) (Q x), jet, directionalDeriv_add D (dQ x), directionalDeriv_add (contDiff_directionalDeriv D) (contDiff_directionalDeriv (dQ x))] at this
    simpa [jet] using this
  filter_upwards [hM x hx _ (D.comp dΨ) (flat_comp D dΨ (eq x (mem_of_mem_boxes (box hx)) ▸ J)) ε ε₀, small_testOn _ x,
    small_mono t.2 (hN x (t.2 hx) ε ε₀), small_mono t.2 (hN' x (t.2 hx) ε ε₀)] with ψ h₀ r h₁ h₂ ψ₀
  have e₁ := slot_add W s (r.mono t.2) (diffAt_comp U D) (diffAt_comp U (dQ x))
  rw [← Pi.add_comp, sub_add_cancel] at e₁
  rw [slot_congr W (t.2.trans s) r (fun y i => diffAt_comp U D y (t.2 i)) fun y i => eventually_of_mem (box i) fun z i => by simp [eq z i]] at h₀
  linarith [h₀ ψ₀, abs_le.1 (h₁ ψ₀), abs_le.1 (h₂ ψ₀)]

end

variable [Fintype κ] [DecidableEq κ] {h : κ → X → ℝ} {Φ : (κ → ℝ) → ℝ} (W : IsWalls H d μ) (t : TestOn (concaveSet H m) φ) (i : tsupport φ ⊆ S)
  (a : ∀ a, SmoothOn H (h a) S) (D : ContDiff ℝ ∞ Φ) (e : ∀ x ∈ S, f =ᶠ[boxes H x] fun y => Φ (h · y))
include W t i a D e

theorem chain_hess : form H μ (.hess f) φ m = ∑ a, form H μ (.hess (h a)) (φ * fun x => pd a Φ (h · x)) m +
    ∑ a, ∑ b, form H μ (.mul (h a) (h b)) (φ * fun x => pd a (pd b Φ) (h · x)) m := by
  have U : SmoothOn H (fun x a => h a x) (tsupport φ) := fun x j => smoothAt_pi.2 (a · x (i j))
  have c := contDiff_apply ℝ ℝ (n := ∞) (ι := κ)
  have := (symbol_hess W t.2 U t.1.compact D (f := 1) continuousOn_const).unique W t.2 U
    (.add W t.2 U (.sum W t.2 U fun a => symbol_hess W t.2 U t.1.compact (c a) (continuousOn_comp U (Φ := pd a Φ) (contDiff_directionalDeriv D)))
      (.sum W t.2 U fun a => .sum W t.2 U fun b => symbol_mul W t.2 U t.1.compact (c a) (c b)
        (continuousOn_comp U (Φ := pd a (pd b Φ)) (contDiff_directionalDeriv (contDiff_directionalDeriv D))))) (testOn_self t.1) fun x v => by
      have l a : dd v (fun y : κ → ℝ => y a) = fun _ => v a := funext (directionalDeriv_clm (.proj a) v)
      have z r y : dd v (fun _ => r) y = 0 := by simp [dd]
      ext <;> simp [jet, Prod.fst_sum, Prod.snd_sum, l, z, directionalDeriv_second_eq_sum D, directionalDeriv_eq_sum_partialDeriv Φ]
  rw [mul_one] at this
  exact (slot_congr W t.2 (testOn_self t.1) (diffAt_comp U D) fun x j => e x (i j)).trans this

theorem chain_mul (b : SmoothOn H g S) : form H μ (.mul f g) φ m = ∑ a, form H μ (.mul (h a) g) (φ * fun x => pd a Φ (h · x)) m := by
  have V : SmoothOn H (fun x a => h a x) (tsupport φ) := fun x j => smoothAt_pi.2 (a · x (i j))
  have U : SmoothOn H (fun x => ((h · x), g x)) (tsupport φ) := fun x j => (V x j).prodMk (b x (i j))
  have r := testOn_self t.1
  have := (symbol_mul W t.2 U t.1.compact D.fst' contDiff_snd (f := 1) continuousOn_const).unique W t.2 U
    (.sum W t.2 U fun a => symbol_mul W t.2 U t.1.compact (contDiff_apply ℝ ℝ a).fst' contDiff_snd
      (continuousOn_comp V (Φ := pd a Φ) (contDiff_directionalDeriv D))) r fun x v => by
      have l a y : dd v (fun y => y.1 a) y = v.1 a := directionalDeriv_clm ((ContinuousLinearMap.proj a).comp (.fst ℝ (κ → ℝ) ℝ)) v y
      have z y : dd v (fun y => Φ y.1) y = dd v.1 Φ y.1 := directionalDeriv_comp D (.fst ℝ _ ℝ) v y
      ext <;> simp [Prod.fst_sum, Prod.snd_sum, l, z, directionalDeriv_eq_sum_partialDeriv Φ, Finset.sum_mul]
  have q : φ * f = φ * fun y => Φ (h · y) := funext fun x => mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun n =>
    (mem_of_mem_boxes (e x (i (subset_closure n))) :))
  rw [mul_one] at this
  refine .trans ?_ this
  simp only [form]
  rw [q, slot_congr W t.2 (r.mul ((continuousOn b).mono i)) (diffAt_comp V D) fun x j => e x (i j),
    slot_congr W t.2 r (g := f * g) (diffAt_comp U (D.fst'.mul contDiff_snd)) fun x j => (e x (i j)).mul .rfl]
  rfl

end QuaternionForms.Walls.Brackets

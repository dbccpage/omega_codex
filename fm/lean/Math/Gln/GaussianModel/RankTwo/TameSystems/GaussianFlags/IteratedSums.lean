import Gln.GaussianModel.RankTwo.TameSystems.GaussianFlags.Defs
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.TensorFactors

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub MeasureTheory Set

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {x y y' z : GaussianFoundations.Flag (Ω.Sub Unit)} {X Y G : Ω.Sub Unit} {d : ℕ} {a b ρ : ℝ} {S T : Set Site}

namespace Gauss

noncomputable abbrev copy (g : Equiv.Perm Site) (x : GaussianFoundations.Flag (Ω.Sub Unit)) : GaussianFoundations.Flag (Ω.Sub Unit) := x.map (.ofEmb (perm g))

@[simp] theorem law_copy (g) : (copy g x).law = x.law := Flag.law_eq _ (by simp)
@[simp] theorem mean_copy (g) : (copy g x).mean = x.mean := by simp [Flag.mean]
@[simp] theorem lawSupportedIn_copy_iff (g) {s} : (copy g x).LawSupportedIn s ↔ x.LawSupportedIn s := by simp [Flag.LawSupportedIn]
@[simp] theorem copy_copy (g h) : copy g (copy h x) = copy (g * h) x := GaussianFoundations.Flag.ext (by simp [perm_mul])
@[simp] theorem copy_one : copy 1 x = x := GaussianFoundations.Flag.ext (by simp)
@[simp] theorem copy_zero (g) : copy (Ω := Ω) g 0 = 0 := GaussianFoundations.Flag.ext fun t => by by_cases h : t ≤ 0 <;> simp [Flag.zero_apply, h]

theorem exists_sites (x : GaussianFoundations.Flag (Ω.Sub Unit)) : ∃ S : Set Site, S.Countable ∧ ∀ t, On S (x t) := by
  choose S c o using fun q : ℚ => Site.exists_large (eventually_on (x q))
  exact ⟨⋃ q, S q, countable_iUnion c, x.in_of_dense (Flag.factors_on disjoint_compl_right).closed_left
    (Rat.denseRange_cast.mono (range_subset_iff.2 fun q => On.mono (o q) (subset_iUnion S q)))⟩

theorem lawSupportedIn_ind₂ (Y : Ω.Sub Unit) : (Flag.ind Y).LawSupportedIn (Icc 0 1) := Flag.lawSupportedIn_Icc_iff.2 (by simp only [Flag.ind_apply]; grind)

theorem meanOn_eq (h : y.LawSupportedIn (Icc 0 b)) (p : 0 ≤ b) (Z) : y.meanOn Z = ∫ t in (0)..b, rk (y t ⊓ Z) := by
  rw [Flag.lawSupportedIn_Icc_iff] at h
  rw [intervalIntegral.integral_of_le p, ((y.integrates_meanOn Z).on measurableSet_Ioc fun t => ?_).2]
  by_cases l : t ≤ 0
  · simp [l, l.not_gt, top_unique (h.1 ▸ y.antitone l : ⊤ ≤ y t)]
  obtain r | r := le_or_gt t b
  exacts [by simp [l, not_le.1 l, r], by simp [l, r.not_ge, h.2 t r]]

theorem staircase {P : Class Ω} {f : Ω.Sub Unit → ℝ} (sub : ∀ {X Y}, P X → P Y → f (X ⊔ Y) + f (X ⊓ Y) ≤ f X + f Y) {A A' B Z : Ω.Sub Unit}
    (a : P A) (a' : P A') (b : P B) (z : P Z) (l : A ≤ A') (lo : A ⊓ B ≤ Z) (hi : Z ≤ A) (e : f A + f B ≤ f (A ⊔ B) + f (A ⊓ B)) :
    f (Z ⊔ A' ⊓ B) = f Z + f (A' ⊓ B) - f (A ⊓ B) := by
  have p := sub z (P.inf a' b)
  have q := sub (P.sup z (P.inf a' b)) a
  have r := sub (P.sup (P.inf a' b) a) b
  rw [show Z ⊓ (A' ⊓ B) = A ⊓ B by order] at p
  rw [sup_inf_assoc_of_le _ hi, show Z ⊔ A' ⊓ B ⊓ A = Z by order, show Z ⊔ A' ⊓ B ⊔ A = A' ⊓ B ⊔ A by order] at q
  rw [sup_inf_assoc_of_le _ inf_le_right, show A' ⊓ B ⊔ A ⊓ B = A' ⊓ B by order, show A' ⊓ B ⊔ A ⊔ B = A ⊔ B by order] at r
  linarith

variable [Complete Ω]

@[simp] theorem copy_add (g) : copy g (x + y) = copy g x + copy g y := (Flag.Map.isEmb_ofEmb _).map_add ..

end Gauss

variable [Complete Ω]
open Gauss

namespace IsCopySum

protected theorem copy (c : IsCopySum x d y) (h) : IsCopySum x d (copy h y) := by
  induction c with
  | zero => simpa using .zero
  | succ g S _ s t c => simpa using c.succ (h * g) (h '' S) (fun r => On.image (s r) h) fun r => by rw [perm_mul, ← h.image_compl]; exact On.image (t r) h

theorem exists_copy (c : IsCopySum x d y) (c' : IsCopySum x d y') : ∃ g, copy g y = y' := by
  induction c generalizing y' with
  | zero => cases c'; simp
  | @succ d y g S _ s t ih =>
    obtain _ | ⟨g', S', c', s', t'⟩ := c'
    obtain ⟨h, rfl⟩ := ih c'
    obtain ⟨h', rfl⟩ : ∃ h', g' = h' * g := ⟨g' * g⁻¹, by simp⟩
    obtain ⟨R, r, o⟩ := exists_sites y
    obtain ⟨R', r', o'⟩ := exists_sites (copy g x)
    obtain ⟨u, p, q⟩ := Site.exists_glue₂ (S := R ∩ S ∩ h ⁻¹' S') (T := R' ∩ Sᶜ ∩ h' ⁻¹' S'ᶜ) (r.mono (by grind)) (r'.mono (by grind)) h h' (by grind) (by grind)
    refine ⟨u, ?_⟩
    rw [copy_add]
    congr 1 <;> refine GaussianFoundations.Flag.ext fun v => ?_
    · exact On.congr (On.inter (On.inter (o v) (s v)) (by simpa [on_perm] using s' v)) p
    · simpa [perm_mul] using On.congr (On.inter (On.inter (o' v) (t v)) (by rw [← on_perm]; simpa [perm_mul] using t' v)) q

theorem exists_of_sites {P : ℕ → GaussianFoundations.Flag (Ω.Sub Unit) → Set Site → Prop} (zero : P 0 0 ∅)
    (succ : ∀ d y S T g, Disjoint S T → (∀ t, On S (y t)) → (∀ t, On T (copy g x t)) → P d y S → P (d + 1) (y + copy g x) (S ∪ T)) (d) :
    ∃ y S, IsCopySum x d y ∧ S.Countable ∧ (∀ t, On S (y t)) ∧ P d y S := by
  induction d with
  | zero => exact ⟨0, ∅, .zero, by simp, (Flag.isLat_class _).zero, zero⟩
  | succ d h =>
    obtain ⟨y, S, c, s, o, p⟩ := h
    obtain ⟨T, t, o'⟩ := exists_sites x
    obtain ⟨g, n⟩ := Site.exists_disjoint t s
    exact ⟨_, _, c.succ g S o fun r => On.compl (On.image (o' r) g) n, s.union (t.image g),
      Flag.In.add (fun r => On.inl (o r)) (fun r => On.inr (On.image (o' r) g)) (Flag.isLat_class _) (Flag.factors_on disjoint_compl_right).closed_left,
      succ d y S _ g n o (fun r => On.image (o' r) g) p⟩

theorem _root_.Maass.exists_isCopySum (x : GaussianFoundations.Flag (Ω.Sub Unit)) (d) : ∃ y, IsCopySum x d y :=
  (exists_of_sites (P := fun _ _ _ => True) trivial (by simp) d).imp fun _ ⟨_, h, _⟩ => h

theorem mean (c : IsCopySum x d y) : y.mean = d * x.mean := by induction c <;> simp [*, add_mul]

theorem mem (c : IsCopySum x d y) (f : ∀ t, k (x t)) : ∀ t, k (y t) := by
  induction c with
  | zero => exact (Flag.isLat_class k.toClass).zero
  | succ g _ _ _ _ h => exact Flag.In.add h (fun t => k.perm_mem g (f t)) (Flag.isLat_class k.toClass) (k.closed _)

theorem lawSupportedIn_of_isCopySum (c : IsCopySum x d y) (b : x.LawSupportedIn (Icc 0 1)) : y.LawSupportedIn (Icc 0 d) := by
  induction c with
  | zero => exact Flag.lawSupportedIn_Icc_iff.2 (by simp +contextual [Flag.zero_apply, not_le_of_gt])
  | @succ d y g _ _ _ _ h =>
    rw [Flag.LawSupportedIn, Flag.law_add, ae_map_iff (by fun_prop) (by exact measurableSet_Icc)]
    filter_upwards [Flag.ae_fst _ _ h, Flag.ae_snd y _ ((lawSupportedIn_copy_iff g).2 b)] with p u v
    exact ⟨add_nonneg u.1 v.1, by simpa using add_le_add u.2 v.2⟩

theorem integral_exp (c : IsCopySum x d y) (l : ℝ) :
    ∫ t, Real.exp (l * (t - d * x.mean)) ∂y.law = (∫ t, Real.exp (l * (t - x.mean)) ∂x.law) ^ d := by
  induction c with
  | zero => rw [Flag.law_eq 0 (μ := .dirac 0) fun t => by by_cases h : t ≤ 0 <;> simp [Flag.zero_apply, h, Measure.real]]; simp
  | @succ d y g S _ s t h =>
    rw [Flag.integral_law_add _ _ _, (Flag.factors_on disjoint_compl_right).joint_eq (y' := copy g x) s t, pow_succ, ← h, ← integral_prod_mul, law_copy]
    congr 1 with p; rw [← Real.exp_add]; push_cast; ring_nf

theorem hoeffding (c : IsCopySum x d y) (b : x.LawSupportedIn (Icc 0 1)) (p : 0 < d) (w : ℝ) :
    (0 ≤ w → Real.exp |w| * rk (y (d * x.mean + w * √d)) ≤ 3) ∧ (w ≤ 0 → Real.exp |w| * (1 - rk (y (d * x.mean + w * √d))) ≤ 3) := by
  have r : 1 ≤ √d := Real.one_le_sqrt.2 (mod_cast p)
  have m : x.mean ∈ Icc 0 1 := by simpa using b.mean_mem
  have key (l : ℝ) (e : |l| = (√d)⁻¹) (U : Set ℝ) (u : ∀ t ∈ U, |w| ≤ l * (t - d * x.mean)) : Real.exp |w| * y.law.real U ≤ 3 := by
    have one : ∫ t, Real.exp (l * (t - x.mean)) ∂x.law ≤ 1 + (d : ℝ)⁻¹ := by
      refine (integral_mono_ae (g := fun t => l * t + (1 + l ^ 2 - l * x.mean)) (b.integrable (by fun_prop)) (b.integrable (by fun_prop)) ?_).trans ?_
      · filter_upwards [b] with t h
        have a : |t - x.mean| ≤ 1 := by grind
        have := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (x := l * (t - x.mean)) (by grw [abs_mul, a, e, ← r]; simp))
        nlinarith [(sq_le_one_iff_abs_le_one _).2 a, sq_nonneg l]
      · rw [integral_add (by fun_prop) (by fun_prop), integral_const_mul, ← sq_abs, e]; simp [Flag.mean]
    calc _ ≤ Real.exp |w| * y.law.real {t | Real.exp |w| ≤ Real.exp (l * (t - d * x.mean))} := mul_le_mul_of_nonneg_left (measureReal_mono fun t h => by simpa using u t h) (by positivity)
      _ ≤ _ := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => by positivity) ((c.lawSupportedIn_of_isCopySum b).integrable (by fun_prop)) _
      _ ≤ (1 + (d : ℝ)⁻¹) ^ d := by rw [c.integral_exp]; gcongr
      _ ≤ 3 := Real.one_add_inv_pow_le_exp.trans Real.exp_one_lt_three.le
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← Flag.law_Ici]
    exact key (√d)⁻¹ (by simp) _ fun t m => by rw [abs_of_nonneg h, le_inv_mul_iff₀ (by positivity)]; linarith [mem_Ici.1 m]
  · rw [show 1 - rk (y _) = y.law.real (Iio (d * x.mean + w * √d)) by simp]
    exact key (-(√d)⁻¹) (by simp) _ fun t m => by rw [abs_of_nonpos h, neg_mul_comm, le_inv_mul_iff₀ (by positivity)]; linarith [mem_Iio.1 m]

end IsCopySum

theorem Gauss.antitone_window (x : GaussianFoundations.Flag (Ω.Sub Unit)) (l : a ≤ b) : Antitone fun t => x (a + (b - a) * t) :=
  fun _ _ _ => x.antitone (by nlinarith)

theorem exists_isStack (p : k.HasPackings) (x : GaussianFoundations.Flag (Ω.Sub Unit)) (l : a ≤ b) : ∃ G, IsStack k x a b G := by
  obtain ⟨S, c, o⟩ := exists_sites x
  obtain ⟨u, T, w, m, -, n, t⟩ := p.exists_isUniform c
  exact ⟨_, u, w, m, Label.hasIntegral_of_antitone (antitone_window x l) fun _ => t.off_of_disjoint n (o _)⟩

theorem exists_isGauss (p : k.HasPackings) (x : GaussianFoundations.Flag (Ω.Sub Unit)) (d) (r : 0 ≤ ρ) : ∃ G, IsGauss k x d ρ G :=
  let ⟨y, c⟩ := exists_isCopySum x d
  (exists_isStack p y (by linarith [show 0 ≤ ρ * √d by positivity])).imp fun _ h => ⟨y, c, h⟩

theorem isStack_ind (p : k.HasPackings) (Y : Ω.Sub Unit) : IsStack k (.ind Y) 0 1 Y := by
  obtain ⟨G, u, w, m, h⟩ := exists_isStack p (.ind Y) zero_le_one
  obtain rfl : G = Y := w.eq h (Label.hasIntegral_const fun V => by simpa [Flag.ind_apply, zero_lt_one.not_ge] using h.apart 1 V) fun t m => by
    simp [Flag.ind_apply, m.1.not_ge, m.2.le]
  exact ⟨u, w, m, h⟩

theorem IsStack.rk_eq (s : IsStack k x a b G) : (b - a) * rk G = ∫ t in a..b, rk (x t) := by
  obtain ⟨u, w, -, h⟩ := s
  simpa [w.rk_eq h] using intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) (fun t => rk (x t)) (b - a) a

theorem IsGauss.abs_rk_sub_le {ε : ℝ} (g : IsGauss k x d ρ G) (b : x.LawSupportedIn (Icc 0 1)) (p : 0 < d) (e : 0 < ε) (e' : ε ≤ 1 / 2) (r : 2 ≤ ρ * ε ^ 2) :
    |rk G - 1 / 2| ≤ 2 * ε := by
  obtain ⟨y, c, u, w, -, h⟩ := g
  have q : 0 ≤ ρ := by nlinarith [sq_nonneg ε]
  replace h := h.congr (B := fun t => y (d * x.mean + ρ * (2 * t - 1) * √d)) fun t => by ring_nf
  have small {w z : ℝ} (l : 2 * ρ * ε ≤ |w|) (h : Real.exp |w| * z ≤ 3) : z ≤ ε :=
    le_of_mul_le_mul_left (h.trans (by grw [← Real.add_one_le_exp, ← l]; linarith)) (Real.exp_pos _)
  have lo := w.mul_le_excess (s := 0) (t := 1 / 2 - ε) (δ := 1 - ε) h .bot le_rfl (by linarith) (by linarith) fun t m => by
    rw [excess_bot₂]
    exact sub_le_comm.1 (small (by grw [← neg_le_abs]; nlinarith [m.2]) ((c.hoeffding b p _).2 (by nlinarith [m.2])))
  have hi := w.mul_le_excess (s := 1 / 2 + ε) (t := 1) (δ := 1 - ε) .top h (by linarith) (by linarith) le_rfl fun t m => by
    rw [show ∀ Z : Ω.Sub Unit, exc ⊤ Z = 1 - rk Z by simp [exc]]
    exact sub_le_sub_left (small (by grw [← le_abs_self]; nlinarith [m.1]) ((c.hoeffding b p _).1 (by nlinarith [m.1]))) 1
  simp [exc] at lo hi
  rw [abs_le]; constructor <;> nlinarith

end Maass

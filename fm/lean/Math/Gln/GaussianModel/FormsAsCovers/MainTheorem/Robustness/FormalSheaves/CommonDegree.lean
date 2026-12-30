import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.LargeScale
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.LinkedSheafTests

noncomputable section

namespace FormsAsCovers.Summit.Robustness

open GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply lin_left lin_right unshared HasConsts moveConsts)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal
open GaussianFoundations.Galois Grand

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Setup L n} {ν : ℝ} {τ : ℚ} {𝓢 : Graded (ℚ × ℚ) c.square.R}
  {Φ Φ' : ℚ × ℚ → ℚ × ℚ → c.square.R → c.R}
  {Λ : Type} [Ring Λ] {k : ℕ}

set_option maxHeartbeats 600000

structure IsSlim {K : Type} [OpField K] {d : ℕ} [NeZero d] {X : Polarised K Unit d} (M : Presentation X.Lim Λ k) (G : Gauge Λ) (μ : ScaledLengthModel X) (T τ : ℚ) (m B : ℝ) (I P : Formal X.Lim k) : Prop where
  thick : (P.presentationModule M μ.π).Thick μ.𝓡 G X.geometry.toSpace {0} (μ.ν * m).toNNReal
  rest (A : Submodule Λ M.W) : (∀ x, ∀ ξ ∈ A, M.const x ξ ∈ A) → ∀ t ≤ τ, P.rest M G A μ.π t ≤ .ofReal B * I.rest M G A μ.π T
  core : P.HasCore M G μ.π τ fun A => .ofReal B * I.rest M G A μ.π T

theorem formula_letters {R : Type} [Sections R] (𝓡 : Graded ℚ R) (𝓓 𝓤 : Finset ℚ) (f : ℚ → ℚ → Formula R) {Z : Set ℚ} (sub : ∀ T ∈ 𝓤, T ∈ Z)
    (h : ∀ t ∈ 𝓓, ∀ T ∈ 𝓤, (f t T).Over 𝓡 T ∧ (f t T).src ∈ Z ∧ (f t T).tgt ∈ Z) : ∃ F : Set (Letter R), F.Finite ∧ (∀ p ∈ F, p ∈ 𝓡.letters ∧ p.src ∈ Z ∧ p.tgt ∈ Z) ∧
      ∀ t ∈ 𝓓, ∀ T ∈ 𝓤, ⟨T, (f t T).tgt, (f t T).L⟩ ∈ F ∧ ⟨(f t T).src, (f t T).tgt, (f t T).E⟩ ∈ F := by
  let g (z : 𝓓 × 𝓤 × Bool) : Letter R := let φ := f z.1 z.2.1; cond z.2.2 ⟨z.2.1, φ.tgt, φ.L⟩ ⟨φ.src, φ.tgt, φ.E⟩
  refine ⟨range g, finite_range g, ?_, fun t a T b => ⟨⟨(⟨t, a⟩, ⟨T, b⟩, true), rfl⟩, (⟨t, a⟩, ⟨T, b⟩, false), rfl⟩⟩
  rintro _ ⟨⟨⟨t, a⟩, ⟨T, b⟩, j⟩, rfl⟩
  have ⟨o, x, y⟩ := h t a T b
  cases j; exacts [⟨o.2, x, y⟩, ⟨o.1, sub T b, y⟩]

theorem Grades.scaled (h : Grades c) (thick : c.IsThick) : ∃ A : ℕ, 1 ≤ A ∧ ∀ ε > (0 : ℝ), ∃ k₀ : ℚ, ∀ k₁ ≥ (0 : ℚ), ∃ e > (0 : ℝ), ∃ w > (0 : ℚ), ∀ β ∈ 𝓝 (1 : c.𝔾), ∃ C : ℚ, ∃ m > (0 : ℝ),
    ∀ᶠ b : ℚ in atTop, ∀ v ≥ C, A * v ≤ b / 2 → ∀ 𝓓 : Finset ℚ, 𝓓.Nonempty → (∀ t ∈ 𝓓, t ∈ Icc (k₀ * b) (k₁ * b)) → ∀ S > (0 : ℝ), ∀ τ : ℚ, (∀ t ∈ 𝓓, t ∈ Ioc 0 τ) →
    ∀ δ > (0 : ℝ), ∃ F ⊆ (sections c.R).letters, F.Finite ∧ (∀ p ∈ F, p.src ∈ Ioc 0 (7 * b) ∧ p.tgt ∈ Ioc 0 (7 * b)) ∧ ∃ 𝓤 : Finset ℚ, ↑𝓤 ⊆ Icc (5 * b) (6 * b) ∧
    ∃ ν > (0 : ℚ), ∃ r > (0 : ℝ), ∀ m₀ k, ∃ η > 0, ∀ a ∈ Icc 0 v, ∀ {Λ : Type} [Ring Λ] (G) (J : Joint c.R Λ (k + 1)), (∀ j, IsSlow c G (b / 2) m₀ η (J.side j)) →
    (∀ j, IsCapped c G (J.side j) a (A * v) (w * b) ((k₁ + 7) * b) e S) → ∃ T ∈ 𝓤, ∃ P : Bool → Formal c.R (k + 1), (∀ j, IsBlur c G (J.side j) β 𝓓 a b r ε S (P j)) ∧
      (J.Links G (withScalar F a (c.Θ a)) ν (r * δ) → ∀ u ≥ 0, ∀ σ, IsTaut (J.side true) G 𝓓 u σ → |σ (P true) - σ (P false)| ≤ 𝓓.card * (12 * (6 * (r * δ)))) ∧
      ∀ᶠ μ in scaledLengthModels c.M.X, ∀ j, IsSlim (J.side j) G μ T τ (r * m * S / c.M.X.tower.v) (r * m * τ ^ (2 * frank n - 2)) (interior c (J.side j) a) (P j) := by
  obtain ⟨A, one, h⟩ := h.blurs
  refine ⟨A, one, fun ε pε => (h ε pε).imp fun k₀ h k₁ pk => (h k₁ pk).imp fun e => .imp_right fun ⟨w, pw, h⟩ => ⟨min w 1, by positivity, fun β near => ?_⟩⟩
  have := thick.neBot
  obtain ⟨κ, h⟩ := (h β near).exists
  have pρ := κ.ρ_pos; have pV := c.square.vol_pos; have pv := c.M.X.tower.v_pos
  refine ⟨2 * κ.C, c.square.vol / κ.ρ, by positivity, (h.and (eventually_gt_atTop 0)).mono fun b ⟨h, pb⟩ v large narrow 𝓓 ne range S pS τ low δ pδ => ?_⟩
  have pτ : 0 < τ := ne.elim fun t m => (low t m).1.trans_le (low t m).2
  obtain ⟨ζ, pζ, tiny⟩ := exists_pos_mul_lt pδ (Fintype.card (𝓓 × Bool) * (c.square.vol / κ.ρ) * S)
  obtain ⟨𝓤, some, window, forms⟩ := formulas κ pb τ pζ
  obtain ⟨φ, ⟨h, forms, top, top'⟩, count, pφ, small, ν, rat⟩ := exists_countable_direct <| (𝓤.eventually_all.2 fun T m => h v large narrow 𝓓 ne range S pS T (window m)).and <|
    forms.and <| (Setup.directs_top τ).and (Setup.directs_top (7 * b + v))
  have : Nonempty (Formula c.R) := ⟨0, 0, 0, 0⟩
  choose! f letters forms using forms count
  have pν := φ.is.comes.pos
  obtain ⟨𝓕, finite, all, mem⟩ := formula_letters (sections c.R) 𝓓 𝓤 f (Z := Ioc 0 (7 * b)) (fun T m => by constructor <;> linarith only [(window m).1, (window m).2, pb])
    fun t m => letters t (low t m)
  refine ⟨𝓕, fun q m => (all q m).1, finite, fun q m => (all q m).2, 𝓤, window, ν, Rat.cast_pos.1 (pν.trans_eq rat.symm), κ.ρ * φ.ν / c.square.vol, by positivity,
    fun m₀ k => (𝓤.eventually_all.2 fun T m => h T m count small m₀ k).exists_gt.imp fun η => .imp_right fun h a ma Λ _ G J slow cap => ?_⟩
  have bound (j) {t} (m : t ∈ Icc (4 * b) (6 * b)) := (cap j).len t (by constructor <;> nlinarith only [m.1, m.2, pb, pk, min_le_right w 1])
  have fits (j) := (slow j).fitting ma.1 le_rfl
  choose err pos sum near using fun z : 𝓓 × Bool => forms _ (low _ z.1.2) (slow z.2).fin (fits z.2)
  obtain ⟨T, mT, le⟩ := Finset.exists_le_of_sum_le some (f := fun T => ∑ z, err z T) (g := fun _ => Fintype.card (𝓓 × Bool) * (ζ * φ.ν * S)) <| by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul _ _ (𝓤.card * (ζ * φ.ν * S)) fun z _ => (sum z).trans (by grw [bound z.2 ⟨le_rfl, by linarith only [pb]⟩])).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_left_comm]; rfl
  replace near (z) := near z T mT (κ.ρ * φ.ν / c.square.vol * δ) <| ((Finset.single_le_sum (f := (err · T)) (fun z _ => pos z T) (Finset.mem_univ z)).trans le).trans_lt <|
    lt_of_eq_of_lt (by field_simp) (mul_lt_mul_of_pos_left tiny (by positivity))
  have wide : Icc (w * b) ((k₁ + 7) * b) ⊆ _ := Icc_subset_Icc_left (mul_le_mul_of_nonneg_right (min_le_left w 1) pb.le)
  obtain ⟨l, h, near⟩ := ((eventually_all.2 fun j => h T mT a ma (slow j) ⟨fun t m => (cap j).1 t (wide m), fun t m => (cap j).2 t (wide m)⟩).and (eventually_all.2 near)).exists
  obtain ⟨F, h, near⟩ := ((eventually_all.2 h).and (eventually_all.2 near)).exists
  obtain ⟨Z, sub, cZ, h⟩ := Graded.eventually_large.1 <| (eventually_all.2 h).and <| (eventually_all.2 fun j => eventually_hasRows (J.side j) ma.1).and
    (Graded.eventually_subset (Graded.le_iff.1 φ.is.le) count)
  obtain ⟨Φ, is⟩ := exists_direct (Q := c.Q) (mem := c.mem) false pν pφ small sub cZ
  replace is := is.mono (Graded.closure_mono subset_union_left)
  obtain ⟨h, has, le⟩ := h _ Graded.subset_closure
  choose blur sees using fun j => h j Φ is
  have good (i) : ∀ p ∈ finiteEquations (eqns φ (κ.𝓒.coset l i)) F, p ∈ φ.𝓢.all ∧ Lies (Set.range Layer.spare)ᶜ p.2 := fun p m => ⟨m.1.1.1.2, m.1.1.1.1.1⟩
  rw [rat]
  refine ⟨T, mT, _, blur, fun links u pu σ taut => (links.taut (τ := 7 * b) (T := T) is (Graded.countable_closure cZ) le has small taut (slow true).fin pu (by positivity) ma.1
    (by constructor <;> linarith only [(window mT).1, (window mT).2, pb]) (by linarith only [ma.2, top']) (fun t m => (low t m).2.trans top) good (fun j => (blur j).fits u pu) finite
    (fun p m => (all p m).2.imp And.right And.right) (f · T) (fun t m => mem t m T mT) fun t m j => near (⟨t, m⟩, j) :), eventually_all.2 fun j => ?_⟩
  filter_upwards [sees j, (rows_union.2 ⟨((blur j).fits 0 le_rfl).gen, ((blur j).fits 0 le_rfl).rel⟩).eventually, (rows_union.2 ⟨(fits j).gen, (fits j).rel⟩).eventually,
    scaledLengthModels_top τ, scaledLengthModels_top (T - -a)] with μ ⟨_, sees⟩ mem mem' high high'
  have s := sees.low φ.is pτ.le top
  rw [show κ.ρ * φ.ν / c.square.vol * (c.square.vol / κ.ρ) = φ.ν by field_simp]
  refine ⟨s.thick (slow j).fin mem pτ high ?_, fun A stable t l => s.rest_le good (slow j).fin l stable, s.core (slow j).fin⟩
  have := μ.pos
  rw [← image_mdl_eq_inside, Formal.mdl_length_eq (slow j).fin (fits j).finite.countable μ mem' high', ← ENNReal.ofReal, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  grw [bound j ⟨by linarith only [(window mT).1, pb], (window mT).2⟩]; exact (congrArg _ (by field_simp)).le

end FormsAsCovers.Summit.Robustness

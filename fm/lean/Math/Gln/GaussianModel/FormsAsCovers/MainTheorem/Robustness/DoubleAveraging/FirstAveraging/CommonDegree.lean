import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.FirstAveraging.LargeScale
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.FirstAveraging.ExactAverages

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Second

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply unshared HasConsts moveConsts berth relationSites spare)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup L n} {Λ : Type} [Ring Λ] {k : ℕ} {G : Gauge Λ}

set_option maxHeartbeats 800000

theorem directs_small {ν : ℝ} (pos : 0 < ν) : ∀ᶠ φ in c.directs, φ.ν * (φ.τ : ℝ) ^ (2 * frank n - 2) < 1 → φ.ν ≤ ν := by
  obtain ⟨τ, l⟩ := exists_rat_gt (max 1 ν⁻¹)
  filter_upwards [Blur.ModuleRanks.Setup.directs_top τ] with φ top small
  replace l := max_le_iff.1 (l.le.trans (Rat.cast_le.2 top))
  exact (div_le_one pos).1 ((mul_le_mul_of_nonneg_left (l.2.trans (le_self_pow₀ l.1 (NeZero.ne _))) φ.is.comes.pos.le).trans small.le)

theorem spell_letters {φ : c.Direct} {T p} {f : Formula c.R} {Z : Set ℚ} (m : onY c (Letter.val p) ∈ φ.𝓢.sec ((p.tgt, T) - (p.src, T))) (mT : T ∈ Z)
    (h : f.Over (sections _) T ∧ f.src ∈ Z ∧ f.tgt ∈ Z) : ∀ q ∈ spell c φ.Φ T f p, q ∈ (sections c.R).letters ∧ q.src ∈ Z ∧ q.tgt ∈ Z := by
  have x := φ.is.mem_sec m; have y := φ.is.mem_sec (φ.𝓢.one_mem' (p.tgt, T))
  revert x y h; generalize sections c.R = 𝓡
  rintro h x y _ (rfl | rfl | rfl | rfl)
  exacts [⟨x, mT, mT⟩, ⟨y, mT, mT⟩, ⟨h.1.1, mT, h.2.2⟩, ⟨h.1.2, h.2⟩]

variable (c) in
theorem first_scaled (thick : c.IsThick) : ∀ᶠ A : ℕ in atTop, ∀ ε > (0 : ℝ), ∃ k₀ : ℚ, ∀ k₁ ≥ (0 : ℚ), ∃ e > (0 : ℝ), ∃ w > (0 : ℚ), ∀ β ∈ 𝓝 (1 : c.𝔾), ∃ C : ℚ, ∃ m > (0 : ℝ),
    ∀ᶠ b : ℚ in atTop, ∀ v ≥ C, A * v ≤ b / 2 → ∀ 𝓓 : Finset ℚ, 𝓓.Nonempty → (∀ t ∈ 𝓓, t ∈ Icc (k₀ * b) (k₁ * b)) → ∀ S > (0 : ℝ), ∀ F₂ ⊆ (sections c.R).letters, F₂.Finite →
    (∀ p ∈ F₂, 0 < p.tgt) → ∀ δ > (0 : ℝ), ∀ ν₀ > (0 : ℝ), ∃ F ⊆ (sections c.R).letters, F.Finite ∧ (∀ p ∈ F, p.src ∈ Ioc 0 (7 * b) ∧ p.tgt ∈ Ioc 0 (7 * b)) ∧
    ∃ 𝓤 : Finset ℚ, ↑𝓤 ⊆ Icc (5 * b) (6 * b) ∧ ∃ ν > (0 : ℚ), ν ≤ ν₀ ∧ ∃ r > (0 : ℝ), ∀ m₀ k, ∃ η > 0, ∀ a ∈ Icc 0 v, ∀ {Λ : Type} [Ring Λ] (G) (J : Joint c.R Λ (k + 1)),
    (∀ j, IsSlow c G (b / 2) m₀ η (J.side j)) → (∀ j, IsCapped c G (J.side j) a (A * v) (w * b) ((k₁ + 7) * b) e S) →
    ∃ (Ω : Type) (_ : Fintype Ω) (B : Set (Row c.R (k + 1) Ω)) (C : Bool → _), (∀ j 𝓔, (∀ T ∈ 𝓤, 2 * ((T - v) / 5) + a + v ∈ 𝓔) → ∀ u ≥ 7 * b,
      ∀ ε' ∈ Icc (13 * 𝓓.card * ε) 1, IsFirst c (J.side j) G β 𝓓 𝓔 a u r (m * S) ε' S ⟨0, B, C j⟩) ∧
      (J.MixesInside G a (c.Θ a) F ν (r * δ) → AreAlike (J.side true) G B C F₂ ν (8 * (r * δ))) := by
  refine (exists_eventually_firstAveraging_largeScale c).mono fun A h ε pε => (h ε pε).imp fun k₀ h k₁ pk => (h k₁ pk).imp fun e => .imp_right fun ⟨w, mw, h⟩ => ⟨w, mw.1, fun β near => ?_⟩
  have := thick.neBot
  obtain ⟨κ, h⟩ := (h β near).exists
  have pρ := κ.ρ_pos; have pV := c.square.vol_pos; have pv := c.M.X.tower.v_pos
  refine ⟨2 * κ.C, c.square.vol / κ.ρ / c.M.X.tower.v, by positivity,
    (h.and (eventually_gt_atTop 0)).mono fun b ⟨h, pb⟩ v large narrow 𝓓 ne range S pS F₂ secs few₂ high δ pδ ν₀ pν₀ => ?_⟩
  have := few₂.fintype
  obtain ⟨τ, low⟩ : ∃ τ, ∀ p ∈ F₂, p.tgt ∈ Ioc 0 τ := (few₂.eventually_all.2 fun p m => (eventually_ge_atTop p.tgt).mono fun _ l => And.intro (high p m) l).exists
  obtain ⟨ζ, pζ, tiny⟩ := exists_pos_mul_lt pδ (Fintype.card (F₂ × Bool) * (c.square.vol / κ.ρ) * S)
  obtain ⟨𝓤, some, window, forms⟩ := formulas κ pb τ pζ
  obtain ⟨φ, ⟨h, forms, top, top', less⟩, count, pφ, small, ν, rat⟩ := exists_countable_direct <| (𝓤.eventually_all.2 fun T m => h v large narrow 𝓓 ne range S pS T (window m)).and <|
    forms.and <| (few₂.eventually_all.2 fun p m => (c.directs_top p.src).and <| (c.directs_top p.tgt).and <| c.directs_ring <| eventually_countable_forall.2 fun T : ℚ =>
      Graded.eventually_mem (show onY c p.val ∈ c.square.graded.sec ((p.tgt, T) - (p.src, T)) by
        rw [Prod.mk_sub_mk, sub_self]; exact c.fst_mem (full_sections.move evenSpareSiteEmbedding (secs m)))).and ((c.directs_top (7 * b + v)).and (directs_small pν₀))
  have : Nonempty (Formula c.R) := ⟨0, 0, 0, 0⟩
  choose! f letters forms using forms count
  have pν := φ.is.comes.pos
  obtain ⟨𝓕, finite, all, mem⟩ : ∃ 𝓕 : Set (Letter c.R), 𝓕.Finite ∧ (∀ p ∈ 𝓕, p ∈ (sections c.R).letters ∧ p.src ∈ Ioc 0 (7 * b) ∧ p.tgt ∈ Ioc 0 (7 * b)) ∧
      ∀ T ∈ 𝓤, ∀ p ∈ F₂, spell c φ.Φ T (f p.tgt T) p ⊆ 𝓕 := by
    refine ⟨⋃ z : 𝓤 × F₂, spell c φ.Φ z.1 (f z.2.1.tgt z.1) z.2, finite_iUnion fun _ => (((finite_singleton _).insert _).insert _).insert _, ?_,
      fun T i p m => subset_iUnion_of_subset (⟨T, i⟩, ⟨p, m⟩) subset_rfl⟩
    rintro q ⟨_, ⟨⟨⟨T, i⟩, p, m⟩, rfl⟩, k⟩
    have mT : T ∈ Ioc 0 (7 * b) := by constructor <;> linarith only [(window i).1, (window i).2, pb]
    exact spell_letters ((top p m).2.2 T) mT (letters _ (low p m) T i) q k
  refine ⟨𝓕, fun q m => (all q m).1, finite, fun q m => (all q m).2, 𝓤, window, ν, Rat.cast_pos.1 (pν.trans_eq rat.symm), rat.trans_le (less small),
    κ.ρ * φ.ν / c.square.vol, by positivity,
    fun m₀ k => (𝓤.eventually_all.2 fun T m => h T m count small m₀ k).exists_gt.imp fun η => .imp_right fun h a ma Λ _ G J slow cap => ?_⟩
  have bound (j) {t} (m : t ∈ Icc (4 * b) (6 * b)) := (cap j).len t (by constructor <;> nlinarith only [m.1, m.2, pb, pk, mw.2])
  have fits (j) := (slow j).fitting ma.1 le_rfl
  choose err pos sum near using fun z : F₂ × Bool => forms _ (low _ z.1.2) (slow z.2).fin (fits z.2)
  obtain ⟨T, mT, le⟩ := Finset.exists_le_of_sum_le some (f := fun T => ∑ z, err z T) (g := fun _ => Fintype.card (F₂ × Bool) * (ζ * φ.ν * S)) <| by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul _ _ (𝓤.card * (ζ * φ.ν * S)) fun z _ => (sum z).trans (by grw [bound z.2 ⟨le_rfl, by linarith only [pb]⟩])).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_left_comm]; rfl
  replace near (z) := near z T mT (κ.ρ * φ.ν / c.square.vol * δ) <| ((Finset.single_le_sum (f := (err · T)) (fun z _ => pos z T) (Finset.mem_univ z)).trans le).trans_lt <|
    lt_of_eq_of_lt (by field_simp) (mul_lt_mul_of_pos_left tiny (by positivity))
  obtain ⟨l, h, near⟩ := ((eventually_all.2 fun j => h T mT a ma (slow j) (cap j) (few₂.toFinset.image (·.tgt)) (κ.ρ * φ.ν / c.square.vol * δ) (by positivity)).and (eventually_all.2 near)).exists
  obtain ⟨F, h, near⟩ := ((eventually_all.2 h).and (eventually_all.2 near)).exists
  obtain ⟨Z, sub, cZ, h⟩ := Graded.eventually_large.1 <| (eventually_all.2 h).and <| (eventually_all.2 fun j => eventually_hasRows (J.side j) ma.1).and
    (Graded.eventually_subset (Graded.le_iff.1 φ.is.le) count)
  obtain ⟨Φ, is⟩ := exists_direct (Q := c.Q) (mem := c.mem) false pν pφ small sub cZ
  replace is := is.mono (Graded.closure_mono subset_union_left)
  obtain ⟨h, has, le⟩ := h _ Graded.subset_closure
  choose D sub slight blur using fun j => h j Φ is
  rw [rat]
  refine ⟨_, inferInstance, _, fun j => ⋃ i, Row.single i '' D j i, fun j 𝓔 m => blur j (m T mT), fun links => (areAlike (τ := 7 * b) (T := T)
    (E := fun i => finiteEquations (eqns φ (κ.𝓒.coset l i)) F) links is (Graded.countable_closure cZ) le has small (slow true).fin ma.1
    (by constructor <;> linarith only [(window mT).1, (window mT).2, pb]) (by linarith only [ma.2, top']) (fun _ _ m => ⟨m.1.1.1.2, m.1.1.1.1.1⟩) finite
    (fun p m => (all p m).2.imp And.right And.right) (f · T) secs few₂ top (mem T mT) (fun p m j => near (⟨p, m⟩, j)) (fun j => (slight j).1)
    fun j => ⟨iUnion_mono fun i => image_mono (sub j i), fun p m => (slight j).2 _ (Finset.mem_image_of_mem _ (few₂.mem_toFinset.2 m))⟩ :)⟩

end FormsAsCovers.Summit.Robustness.Second

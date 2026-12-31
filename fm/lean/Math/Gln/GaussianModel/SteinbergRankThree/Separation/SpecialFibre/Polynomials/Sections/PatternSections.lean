import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Sections.TranslatedSolutions
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Functions
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Values.Approximation

namespace SteinbergRankThree.Separation.Sections
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Adic Coordinates Filter

variable [Datum] {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [NormedAlgebra ℚ_[ℓ] F] {σ : Scale} {K : Lin} [Tensor K]

def Still (q : Pattern K) (ε : ℝ) (v : Addr) : Prop := ∀ a x, q.thick a x - ε ≤ max (q.thick a (x + v)) 0

variable [Complete K] {𝒜 : Adic σ F K} (T : JetDual 𝒜) {z : Fin 3 → F} (hz : LinearIndependent ℚ_[ℓ] z) (g : Addrˣ) {q : Pattern K} {d : D}
  {w ε τ : ℝ} {S : Set Site} {V : Set Addr}

theorem takes_pull (hd : ∀ j k, ‖matL d j k‖ ≤ 1) (hw : 0 < w) {R : Chart (Idx (stdLevel σ) w)} (full : 𝒜.top R = ⊤)
    (dis : Disjoint R.sites T.chart.sites) (o : ∀ a, On (↑R.sites ∪ ↑T.chart.sites)ᶜ (q.sub a)) (e : 0 ≤ ε) (t : 0 ≤ τ) {c : Set Addr} (v v' : Addr)
    (h : ∀ u, u * g.1 ∈ c → Still q ε (addr d * u + v - v')) : (T.jets hz g).Takes (T.act z R dis (slide z w (matL d))) c (q.height * ε)
      (sol 𝒜 z R ((q.pull 1 v).problem τ 0)) (sol 𝒜 z R ((q.pull 1 v').problem (τ + 2 * ε) 0)) := by
  refine takes_slide T hz g hd hw full dis (Set.forall_mem_range.2 o) (Set.forall_mem_range.2 fun a => ⟨_, ⟨a, rfl⟩, rfl, rfl, le_rfl, fun x u m => ?_⟩)
  have k := h u m a (x + v')
  rw [show x + v' + (addr d * u + v - v') = x + addr d * u + v by abel] at k
  change 0 < q.height * (q.thick a (x * 1 + v') - _) → q.height * (q.thick a (x * 1 + v') - _) + _ ≤ q.height * (q.thick a (_ * 1 + v) - _)
  rw [max_eq_left t, max_eq_left (by positivity), ← mul_add, mul_one, mul_one, mul_pos_iff_of_pos_left q.height_pos, mul_le_mul_iff_right₀ q.height_pos]
  grind

variable [IsRich K]

theorem step_le_sol {B w' : ℝ} {β} {M M' : Set (Mark F K)} (h : Margin B β w M w' M') (hB : HasBoundedDistortion z B) (R : Chart (Idx (stdLevel σ) w'))
    (full : 𝒜.top R = ⊤) (o : ∀ μ ∈ M', On (↑R.sites)ᶜ μ.sub) (hz : LinearIndependent ℚ_[ℓ] z) :
    step 𝒜 z w M ≤ sol 𝒜 z R M' ⊔ kernel 𝒜 z R 0 β := by
  obtain ⟨S, c, a, b, y, r⟩ := Site.exists_large <| (Values.eventually_marks h.problem).and <| (Values.eventually_marks h.problem').and <|
    (eventually_on (sol 𝒜 z R M' ⊔ kernel 𝒜 z R 0 β)).and (Site.eventually_subset R.sites.countable_toSet)
  obtain ⟨Q, d, t, -⟩ := h.problem.exists_chart 𝒜 (isLevel_stdLevel σ).poly h.pos c
  refine step_le 𝒜 h.probe.1 h.probe.pos ((Values.count_insert_eq_iff 𝒜 hz h.pos h.problem h.probe.1 t d a y).2 ?_)
  have := h.sol_le 𝒜 hB (isLevel_stdLevel σ) h.probe h.probe le_rfl le_rfl Q R (Finset.disjoint_coe.1 (d.symm.mono_right r)) fun μ m =>
    Set.compl_union .. ▸ On.inter (On.compl (b μ m) d.symm) (o μ m)
  rwa [full, inf_top_eq, sup_left_comm] at this

theorem reaches_conj {𝒥 : Jets K} {M N : K.Map Unit Unit} {B Y : K.Sub Unit} {A : Addr → K.Sub Unit} {s u} (p : 𝒥.IsPoly w M) (p' : 𝒥.IsPoly w N)
    (hw : 0 ≤ w) (inv : M * N = 1) (b : On 𝒥.sitesᶜ B) (y : On 𝒥.sitesᶜ Y) (back : 𝒥.Takes N (about V u) s B Y)
    (forth : ∀ u, 𝒥.Takes M (about V u) s Y (A u)) : 𝒥.Reaches (w + w) s V A u B := by
  obtain ⟨C, -, k, i⟩ := rich_top.exists_isCompl_off auxiliaryOperator_top 𝒥.countable y
  have π := hasMap_projAlong i y k
  have a := p.mul_const π
  have a' := p.mul_const (π.sub .one)
  refine ⟨b, _, ⟨a.mul p', fun u => ((forth u).mul_const π fun x (_ : x ∈ ⊤) => projAlong_mem i x).mul a (p'.takes fun _ _ => trivial)⟩,
    ((a'.takes fun x m => ?_).mul a' back).congr fun x _ => ?_⟩
  · simp [(projAlong_eq_self i).2 m]
  · rw [mul_sub, sub_mul, mul_one, inv]

variable (hd : ∀ j k, ‖matL d j k‖ ≤ 1)
include hd

theorem reaches_sol (hw : 0 < w) {R : Chart (Idx (stdLevel σ) w)} (full : 𝒜.top R = ⊤) (dis : Disjoint R.sites T.chart.sites)
    (o : ∀ a, On (↑R.sites ∪ ↑T.chart.sites)ᶜ (q.sub a)) (e : 0 ≤ ε) (t : 0 ≤ τ)
    (h : ∀ v, v * g.1 ∈ V → Still q ε (addr d * v) ∧ Still q ε (-(addr d * v))) (u) :
    (T.jets hz g).Reaches (3 * w + 3 * w) (q.height * ε) V (fun u => sol 𝒜 z R ((q.pull 1 (addr d * (u * g⁻¹.1))).problem (τ + 2 * ε + 2 * ε) 0)) u
      (sol 𝒜 z R ((q.pull 1 (addr d * (u * g⁻¹.1))).problem τ 0)) := by
  obtain ⟨B, hB⟩ := exists_hasBoundedDistortion hz
  have const (v τ) : On (↑T.chart.sites)ᶜ (sol 𝒜 z R ((q.pull 1 v).problem τ 0)) :=
    On.mono (on_sol 𝒜 R (Set.forall_mem_range.2 o)) (Set.union_subset (by simpa [Set.subset_compl_iff_disjoint_right]) (by simp))
  have hn (j k) : ‖matL (-d) j k‖ ≤ 1 := by simpa using hd j k
  have P := isPolyMatrix_slide (σ := σ) hB hd w
  have P' := isPolyMatrix_slide (σ := σ) hB hn w
  refine reaches_conj (T.isPoly_act hz g R dis P (by positivity)) (T.isPoly_act hz g R dis P' (by positivity)) (by positivity) ?_ (const ..) (const ..)
    (takes_pull T hz g hn hw full dis o e t _ 0 fun x m => ?_) fun u => takes_pull T hz g hd hw full dis o e (by positivity) _ _ fun x m => ?_
  · rw [← T.act_mul hz R dis P P']; simp only [map_neg, slide_mul_neg hB]; exact T.act_one R dis full
  · convert (h (x - u * g⁻¹.1) (by simpa [sub_mul])).2 using 1; rw [map_neg]; noncomm_ring
  · simpa only [add_zero, mul_sub] using (h (x - u * g⁻¹.1) (by simpa [sub_mul])).1

theorem reaches_step (c : S.Countable) (o : ∀ a, On S (q.sub a)) (off : Disjoint S T.chart.sites) (e : 0 < ε) (t : 0 ≤ τ)
    (h : ∀ v, v * g.1 ∈ V → Still q ε (addr d * v) ∧ Still q ε (-(addr d * v))) (u) :
    (T.jets hz g).Reaches (3 * q.degreeAt (τ + ε) + 3 * q.degreeAt (τ + ε)) (q.height * ε) V
      (fun u => (q.pull 1 (addr d * (u * g⁻¹.1))).stepAt 𝒜 z 0 (τ + 6 * ε)) u ((q.pull 1 (addr d * (u * g⁻¹.1))).stepAt 𝒜 z 0 τ) := by
  obtain ⟨B, hB⟩ := exists_hasBoundedDistortion hz
  obtain ⟨β, b⟩ := (q.eventually_isThin B e).exists
  have thin (v) : (q.pull 1 v).IsThin B ε β := by simpa using b.pull 1 v (by simpa using b.probe.small)
  have hw := q.degreeAt_pos (τ + ε)
  obtain ⟨R, r, full, -⟩ := (q.isProblem 0 (0 : Fin 3 → F)).exists_chart 𝒜 (isLevel_stdLevel σ).poly hw (c.union T.chart.sites.countable_toSet)
  obtain ⟨r₁, r₂⟩ := Set.disjoint_union_left.1 r
  have on (v τ) : On S ((q.pull 1 v).stepAt 𝒜 z 0 τ) := (q.pull 1 v).on_stepAt 𝒜 hz 0 o τ
  have hi (v) : Margin B β (q.degreeAt (τ + ε)) ((q.pull 1 v).problem (τ + ε + 2 * ε + 2 * ε) (0 : Fin 3 → F)) ((q.pull 1 v).degreeAt (τ + 6 * ε))
      ((q.pull 1 v).problem (τ + 6 * ε) 0) :=
    ⟨b.probe, Pattern.isProblem .., Pattern.isProblem .., (b.margin (by positivity) (by linarith) z).degree, ((thin v).margin (by positivity) (by linarith) 0).marks⟩
  refine (reaches_sol T hz g hd (τ := τ + ε) hw full (Finset.disjoint_coe.1 r₂.symm) (fun a => On.compl (o a) (r₁.union_right off).symm) e.le (by positivity)
    h u).cancel (E' := kernel 𝒜 z R 0 β) (lt_top_iff_ne_top.2 fun k => ?_) r off c (on_kernel ..) (On _).top (fun _ => on ..) (on ..) (fun u => ?_) ?_
  · have := b.probe.rk_kernel 𝒜 hB (isLevel_stdLevel σ) (b.le_degreeAt _) R
    simp [k, full, eq_comm (a := (0 : ℝ)), hw.ne', b.mass_pos.ne'] at this
  · generalize addr d * (u * g⁻¹.1) = v
    refine (Values.count_insert_eq_iff 𝒜 hz hw (hi v).problem b.probe.1 full r₁ (Set.forall_mem_range.2 o) (on v (τ + 6 * ε))).1 ?_
    exact (hi v).count_insert 𝒜 hB (by rw [Pattern.stepAt])
  · generalize addr d * (u * g⁻¹.1) = v
    rw [inf_top_eq, Pattern.stepAt]
    exact step_le_sol ((thin v).margin t le_rfl 0) hB R full (Set.forall_mem_range.2 fun a => On.compl (o a) r₁.symm) hz

theorem isFunction_value (o : q.In (On (↑T.chart.sites)ᶜ)) (n : ℕ) [NeZero n]
    (h : ∀ v, v * g.1 ∈ V → Still q (1 / n / 6) (addr d * v) ∧ Still q (1 / n / 6) (-(addr d * v))) :
    (T.jets hz g).IsFunction (12 * q.degree) (q.height * (1 / n / 6)) V (2 / n) fun u => (q.pull 1 (addr d * (u * g⁻¹.1))).valueOver 𝒜 z 0 := by
  have n0 : (0 : ℝ) < n := mod_cast NeZero.pos n
  obtain ⟨S, S', c, -, dis, a, b⟩ := q.apart
  let U (u) := (q.pull 1 (addr d * (u * g⁻¹.1))).stepAt 𝒜 z 0
  let L (u) (k : ℕ) : K.Sub Unit := k.casesOn ⊥ fun k => U u (k / n)
  have m (u) : Monotone (U u) := Pattern.stepAt_mono _ 𝒜 hz 0
  have I (u) : q.label.HasIntegral (U u) _ := (q.pull 1 (addr d * (u * g⁻¹.1))).hasIntegral 𝒜 hz 0
  have mix {X : ℕ → K.Sub Unit} (m : Monotone X) (o : ∀ k, q.label.Off (X k)) :
      Monotone (fun t : ℝ => X ⌊n * t⌋₊) ∧ q.label.HasIntegral (fun t => X ⌊n * t⌋₊) ((q.slots n).mix (X ·)) := by
    have m' : Monotone fun t : ℝ => X ⌊n * t⌋₊ := fun _ _ l => m (by gcongr)
    have A := q.label.hasIntegral_of_monotone m' fun _ => o _
    have C : q.label.HasIntegral _ ((q.slots n).mix (X ·)) := Label.hasIntegral_mix (X := fun k : Fin n => X k) _ _ fun _ => o _
    refine ⟨m', q.uniform.eq A C (fun t h => congrArg X (Nat.mod_eq_of_lt ?_).symm) ▸ A⟩
    exact (Nat.floor_lt' (NeZero.ne n)).2 (mul_lt_of_lt_one_right n0 h.2)
  have le (u k) : L u k ≤ U u (k / n) := by cases k; exacts [bot_le, m u (by gcongr; simp)]
  have below (u) := q.uniform.le (mix (X := fun k => U u (k / n)) (fun _ _ _ => m u (by gcongr)) fun _ => (I u).off _).2 (I u) fun t h =>
    m u ((div_le_iff₀' n0).2 (Nat.floor_le (mul_pos n0 h.1).le))
  refine fun u => ⟨(q.slots n).mix (L u ·), (Partition.mix_mono _ fun _ => le ..).trans (below u), ?_, .mono ?_ le_rfl le_rfl le_rfl below⟩
  · obtain ⟨x, y⟩ := mix (X := L u) (monotone_nat_of_le_succ (le u)) fun k => by cases k; exacts [Class.bot _, (I u).off _]
    have := q.uniform.excess_le_of_shift_of_monotone (ε := 2 / n) (I u) y x (by positivity) le_rfl fun t p _ => by
      rw [mul_add, mul_div_cancel₀ _ n0.ne', Nat.floor_add_ofNat (by positivity)]
      exact (excess_eq_zero₂.2 (m u ((le_div_iff₀' n0).2 (Nat.lt_succ_floor _).le))).le
    grw [rk_le_rk_add_excess _ ((q.slots n).mix (L u ·)), this]; simp
  replace a (i) := On.inter (a i) (o.sub i)
  refine .mix (A := fun (k : Fin n) u => U u (k / n)) ?_ (fun k => On.mono (On.inter (b _) (o.label _)) ?_) (c.mono Set.inter_subset_left)
    fun _ u => (q.pull 1 _).on_stepAt 𝒜 hz 0 a _
  · rintro ⟨_ | k, l⟩
    · exact .bot
    refine (reaches_step T hz g hd (τ := k / n) (c.mono Set.inter_subset_left) a (disjoint_compl_left.inter_left' _) (by positivity) (by positivity) h u).mono
      ?_ le_rfl le_rfl fun u => m u (le_of_eq (by push_cast; ring))
    have : (k / n + 1 / n : ℝ) ≤ 1 := by rw [← add_div, div_le_one n0]; exact mod_cast l.le
    rw [Pattern.degreeAt, max_eq_left (by positivity)]; nlinarith [q.degree_pos, one_div_pos.2 n0]
  · rw [JetDual.jets_sites]; grind

end SteinbergRankThree.Separation.Sections

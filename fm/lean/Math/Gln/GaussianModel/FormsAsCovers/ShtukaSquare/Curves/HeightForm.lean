import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Curves.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Curves.Chains
noncomputable section
namespace FormsAsCovers.Blur.Curves
open Grand GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Set Filter Topology MeasureTheory
open Maass (Profile)
open Hodge (height shortTime)
open scoped Pointwise
variable {E : Type} [VField E] {n : ℕ} [NeZero n] {α α' : Profile (FarGroup n)} {W δ : ℝ} {U Q : Set (V n)}

def Jets.Vanishes (J : Jets E α W) (J' : Jets E α' W) (η ε : ℝ) (U : Set (V n)) (μ : Measure (V n)) (h : V n → V n) (z z' : V n) (Λ : E) : Prop :=
  μ.prod (volume.restrict (U ×ˢ U)) {p | ε < J.share₂ J' η Λ (z + h p.1 + p.2.1) (z' + p.1 + p.2.2)} ≤ .ofReal ε

structure Jets.Good [HasField n] (J : Jets E α W) (c : Chain n) (η δ : ℝ) (B : Set (V n)) : Prop where
  chain : IsChainOf J.line c
  generic : Hodge.IsGeneric c
  sound : ∃ ν, Far B δ ν ∧ J.Sound η δ ν

variable (α W) in
theorem eventually_excess_jets_le₂ (q : 0 < δ) : ∀ᶠ u in 𝓝 0, ∀ (E : Type) [VField E] (J : Jets E α W) a, exc (J.K (a + u)) (J.K a) ≤ δ * J.unit := by
  by_cases p : 0 < α.mass
  swap; exact .of_forall fun _ _ _ J => (p J.pos).elim
  refine ((α.tendsto_mass_about.comp (shift.continuous.tendsto (0 : V n))).eventually_le_const (mul_pos q p)).mono fun u l E _ J a => (J.frame.excess_kernel_le ..).trans ?_
  have e : (α.about (shift a) - α.about (shift (a + u)) : Profile _) = (α - α.about (shift u)).about (shift a) := by
    ext x; simp only [Maass.Divisor.sub_apply, Maass.Divisor.about_group_apply, mul_assoc, shift_inv, shift_mul, neg_add]
  have := J.frame.unit_pos
  rw [Function.comp_apply] at l
  rw [e, Maass.Divisor.mass_about, Jets.unit]; linear_combination J.frame.unit * l

variable (α α' W) in
theorem exists_small (nQ : Q ∈ 𝓝 0) (half : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ U) (q : 0 < δ) : ∃ O ∈ 𝓝 (0 : V n), ∀ θ > 0, ∃ ε > 0, ε ≤ θ ∧
    ∀ (E : Type) [VField E] (J : Jets E α W) (J' : Jets E α' W) η r μ h z z' Λ, 0 < η → Continuous h → J.Large J' η r Λ → J.Vanishes J' η ε U μ h z z' Λ →
      ∃ Z, MeasurableSet Z ∧ μ Z ≤ .ofReal θ ∧ ∀ a ∉ Z, ∀ s ∈ O, ∀ t ∈ O, J.Small J' η δ Q Λ (z + h a + s) (z' + a + t) := by
  have q' : 0 < δ / 4 := by positivity
  obtain ⟨O', o, near⟩ := exists_nhds_half_neg ((eventually_excess_jets_le₂ α W q').and (eventually_excess_jets_le₂ α' W q'))
  obtain ⟨O, nO, sub, cO⟩ := local_compact_nhds (inter_mem o nQ)
  have : (volume : Measure (V n × V n)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have vol : 0 < volume.real (O ×ˢ O) := ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ (prod_mem_nhds nO nO)).ne' (cO.prod cO).measure_ne_top
  refine ⟨O, nO, fun θ p => ?_⟩
  obtain ⟨ε, pε, e₁, e₂, e₃⟩ : ∃ ε > 0, ε ≤ θ ∧ ε ≤ δ / 2 ∧ ε ≤ volume.real (O ×ˢ O) * θ := ⟨min θ (min (δ / 2) (volume.real (O ×ˢ O) * θ)), by positivity, by simp⟩
  refine ⟨ε, pε, e₁, fun E _ J J' η r μ h z z' Λ pη c large vanish => ?_⟩
  have : Fact (0 < η) := ⟨pη⟩
  have m : MeasurableSet {p : V n × V n × V n | ε < J.share₂ J' η Λ (z + h p.1 + p.2.1) (z' + p.1 + p.2.2)} :=
    (isOpen_lt continuous_const ((J.continuous_share₂ J' Λ).comp₂ (by fun_prop) (by fun_prop))).measurableSet
  have f := measurable_measure_prodMk_left (ν := volume.restrict (U ×ˢ U)) m
  refine ⟨_, measurableSet_le (measurable_const (a := .ofReal (volume.real (O ×ˢ O)))) f, ?_, fun a out s i t j u k u' k' => not_lt.1 fun big => out ?_⟩
  · have markov := ((mul_meas_ge_le_lintegral f (.ofReal (volume.real (O ×ˢ O)))).trans ((Measure.prod_apply m).ge.trans vanish)).trans (ENNReal.ofReal_le_ofReal e₃)
    rwa [ENNReal.ofReal_mul vol.le, ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 vol).ne' ENNReal.ofReal_ne_top] at markov
  rw [mem_ofPred, Measure.restrict_apply (measurable_prodMk_left m), ← measure_preimage_add _ (u, u')]
  refine ENNReal.ofReal_toReal_le.trans (measure_mono fun ⟨x, y⟩ ⟨mx, my⟩ => ⟨?_, half _ k _ (sub mx).2, half _ k' _ (sub my).2⟩)
  have one := Jets.share₂_le (η := η) (.of_excess_le₂ ((near x (sub mx).1 s (sub i).1).1 E J (z + h a + s + u))) large.disjoint large.toIsLattice (z' + a + t + u')
  have two := Jets.share₂_le (η := η) (Λ := Λ) (.of_excess_le₂ ((near y (sub my).1 t (sub j).1).2 E J' (z' + a + t + u'))) large.disjoint.symm
    (inf_comm J.N _ ▸ large.toIsLattice) (z + h a + (u + x))
  have e (a s u x : V n) : a + s + u + (x - s) = a + (u + x) := by abel
  simp only [e, J'.share₂_comm J] at one two
  change ε < J.share₂ J' η Λ (z + h a + (u + x)) (z' + a + (u' + y)); linarith

variable [HasField n] (α₀ : Profile (FarGroup n)) {a : ℕ}

theorem legless {c : Chain n} (h : Hodge.IsGeneric c) : Legless c := ⟨h.proper, h.anomaly _, h.anomaly' _⟩

theorem shortTime_le (u : U ∈ 𝓝 0) (z : a ≠ 0) (W) : ∃ B, IsCompact B ∧ ∀ α α', Similar α₀ α → Similar α₀ α' → ∃ C, ∃ ε > 0, ∀ R, ∃ C' B', IsCompact B' ∧
    ∀ (E : Type) [VField E] (J : Jets E α W) (J' : Jets E α' W) c c', ∀ η > 0, J.Good c η (1 / 50) B → J'.Good c' η (1 / 50) B →
      C * height a c ≤ η → C' * height a c' ≤ η → ∀ μ Λ z z', Far B' ε μ → J.Large J' η 2⁻¹ Λ → J.Vanishes J' η ε U μ id z z' Λ → shortTime c R ≤ C * η := by
  obtain ⟨Q, nQ, cQ, -, -, third⟩ := exists_third u
  obtain ⟨B, k, C, b, main⟩ := boundaryClaim α₀ nQ W
  refine ⟨B, b, fun α α' sim sim' => ?_⟩
  obtain ⟨K, cK, s, ds, main⟩ := main α α' sim sim'
  obtain ⟨C₁, collides⟩ := exists_collides a (cK.union cQ)
  obtain ⟨D, deep, d₁, d₂⟩ := ((exists_deep a ds).and ((eventually_ge_atTop C₁).and (eventually_ge_atTop (max C 1 + 1)))).exists
  obtain ⟨O, nO, small⟩ := exists_small α α' W (U := U) (δ := 1 / 50) nQ (fun a i b j => by simpa using third a i b j 0 (mem_of_mem_nhds nQ)) (by norm_num)
  obtain ⟨t, -, net⟩ := b.elim_nhds_subcover (fun x => (· - x) ⁻¹' O) fun x _ => (continuous_sub_right x).tendsto' x 0 (sub_self x) nO
  obtain ⟨θ, pθ, tiny⟩ := exists_pos_mul_lt one_pos (2 * (t ×ˢ Finset.range k).card : ℝ)
  obtain ⟨ε, pε, le, small⟩ := small θ pθ
  refine ⟨D, ε, pε, fun R => ?_⟩
  have cS : IsCompact (Chain.box R 1 : Set (V n)) := Chain.isCompact_box ..
  obtain ⟨s', ds', main⟩ := main _ cS
  obtain ⟨D', deep'⟩ := (exists_deep a ds').exists
  refine ⟨D', _, (t ×ˢ Finset.range k).isCompact_biUnion fun p _ => cS.image ((continuous_nsmul p.2).const_add p.1), ?_⟩
  rintro E _ J J' c c' η pη ⟨chain, g, ν, far, sound⟩ ⟨chain', g', ν', far', sound'⟩ low low' μ Λ x x' box large vanish
  by_contra! long
  have := Hodge.height_nonneg a c
  obtain ⟨u, mem, out, e, f, stab, sparse, time⟩ := collides c (legless g) (g.hasHeight z) R (max C 1 * η) (by positivity) (by linear_combination long + η * d₂ + height a c * d₁ + low)
  obtain ⟨Z, mZ, rare, small⟩ := small E J J' η _ μ id x x' Λ pη continuous_id large vanish
  have := box.prob
  obtain ⟨w, good⟩ : ∃ w, w ∉ ⋃ p ∈ t ×ˢ Finset.range k, (· + (p.1 + p.2 • u)) ⁻¹' Z := (ne_univ_iff_exists_notMem _).1 fun all => by
    have sum := (measureReal_biUnion_finset_le (μ := μ) (t ×ˢ Finset.range k) fun p => (· + (p.1 + p.2 • u)) ⁻¹' Z).trans <| Finset.sum_le_card_nsmul _ _ (2 * θ) fun p m => by
      have l := box.le mZ.compl (p.1 + p.2 • u) (mem_biUnion m ⟨u, mem, rfl⟩)
      rw [preimage_compl, measureReal_compl mZ, measureReal_compl (measurable_add_const _ mZ)] at l
      linarith [show μ.real Z ≤ θ from ENNReal.toReal_le_of_le_ofReal pθ.le rare]
    rw [all, probReal_univ, nsmul_eq_mul] at sum; linarith
  refine main E J J' c c' η chain chain' (deep c (legless g) (g.hasHeight z) η pη low) (deep' c' (legless g') (g'.hasHeight z) η pη low') ν ν' far far' sound sound' u mem
    (fun j m => mt .inr (out j m.1)) Λ (x + w) (x' + w) large (fun y m j l => ?_)
    ⟨e, f, stab, fun s => measure_mono_null (sdiff_subset_sdiff_left subset_union_left) (sparse s), le_trans (by grw [← le_max_left]) time⟩
  obtain ⟨p, i, near⟩ := mem_iUnion₂.1 (net m)
  convert small (w + (p + j • u)) (fun h => good (mem_biUnion (x := (p, j)) (by simpa using ⟨i, l⟩) h)) _ near _ near using 1 <;> dsimp <;> abel

theorem depth_lt (u : U ∈ 𝓝 0) (z : a ≠ 0) : ∃ C > 0, ∃ U₀ ∈ 𝓝 (0 : V n), ∀ W ≥ 1, ∃ δ > 0, ∃ B, IsCompact B ∧
    ∀ g h : V n →+ V n, Continuous g → Continuous h → g ≠ .id _ → (∀ x ∈ B, g x - x ∈ U₀ ∧ h (g x) - x ∈ U₀) → ∃ A, IsCompact A ∧
    ∀ α α', Similar α₀ α → Similar α₀ α' → ∃ C', ∃ ε > 0,
    ∀ (E : Type) [VField E] (J : Jets E α W) (J' : Jets E α' W) c c', ∀ η > 0, J.Good c η δ B → J'.Good c' η δ B →
    ∀ r Λ Λ' z z', C * W * r ^ 2 ≤ 1 → J.Large J' η r Λ → J.Large J' η r Λ' →
      J.Vanishes J' η ε U (volume.restrict A) (h ∘ g) z z' Λ → J.Vanishes J' η ε U (volume.restrict A) h z z' Λ' → η < C' * (height a c + height a c') := by
  obtain ⟨Q, nQ, cQ, -, -, third⟩ := exists_third u
  obtain ⟨C, pC, U₀, n₀, main⟩ := labelsClaim α₀ nQ
  refine ⟨C, pC, U₀, n₀, fun W one => ?_⟩
  obtain ⟨δ, q, B, b, main⟩ := main W one
  refine ⟨δ, q, B, b, fun g h cg ch ne near => ?_⟩
  obtain ⟨A, main⟩ := main g h ne near
  refine ⟨_, A.finite_toSet.isCompact.add cQ, fun α α' sim sim' => ?_⟩
  obtain ⟨s, ds, main⟩ := main α α' sim sim'
  obtain ⟨D, deep, pD⟩ := ((exists_deep a ds).and (eventually_ge_atTop 0)).exists
  obtain ⟨O, nO, small⟩ := exists_small α α' W (U := U) nQ (fun a i b j => by simpa using third a i b j 0 (mem_of_mem_nhds nQ)) q
  have pull {f : V n → V n} (c : Continuous f) (z : f 0 = 0) : ∀ᶠ x in 𝓝 0, -f x ∈ O := c.neg.tendsto' 0 0 (by simp [z]) nO
  obtain ⟨P, nP, sub, cP⟩ := local_compact_nhds (inter_mem nQ ((pull continuous_id rfl).and ((pull ch (by simp)).and (pull (ch.comp cg) (by simp)))))
  have vol : 0 < volume.real P := ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ nP).ne' cP.measure_ne_top
  obtain ⟨ε, pε, -, small⟩ := small _ (half_pos vol)
  refine ⟨D, ε, pε, ?_⟩
  rintro E _ J J' c c' η pη ⟨chain, gen, ν, far, sound⟩ ⟨chain', gen', ν', far', sound'⟩ r Λ Λ' x x' hr large large' vanish vanish'
  by_contra! long
  have all {Λ} (f : V n →+ V n) (c : Continuous f) (m : ∀ y ∈ P, -f y ∈ O) (l : J.Large J' η r Λ) (vanish : J.Vanishes J' η ε U (volume.restrict (A + Q)) f x x' Λ) (y) (i : y ∈ A) :
      J.Small J' η δ Q Λ (x + f y) (x' + y) := by
    obtain ⟨Z, mZ, rare, small⟩ := small E J J' η r _ f x x' Λ pη c l vanish
    obtain ⟨p, j, good⟩ : ∃ p ∈ P, y + p ∉ Z := by
      by_contra! bad
      rw [Measure.restrict_apply mZ, ← measure_preimage_add _ y] at rare
      exact (half_lt_self vol).not_ge (ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (measure_mono fun p j => by exact ⟨bad p j, add_mem_add i (sub j).1⟩) rare))
    simpa [← add_assoc] using small _ good _ (m p j) _ (sub j).2.1
  have p := mul_nonneg pD (Hodge.height_nonneg a c)
  have p' := mul_nonneg pD (Hodge.height_nonneg a c')
  exact main E J J' c c' η chain chain' (deep c (legless gen) (gen.hasHeight z) η pη (by linarith)) (deep c' (legless gen') (gen'.hasHeight z) η pη (by linarith))
    ν ν' far far' sound sound' r Λ Λ' x x' hr large large' fun y i =>
    ⟨all (h.comp g) (ch.comp cg) (fun _ j => (sub j).2.2.2) large vanish y i, all h ch (fun _ j => (sub j).2.2.1) large' vanish' y i⟩

end FormsAsCovers.Blur.Curves

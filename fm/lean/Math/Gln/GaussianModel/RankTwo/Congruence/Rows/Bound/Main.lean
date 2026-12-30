import Gln.GaussianModel.RankTwo.Congruence.Rows.Bound.LineInequalities

noncomputable section
namespace RankTwoForms.Congruence.Rows.Bound
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Lattices Filter Topology MeasureTheory Finset

variable {K : Lin} [Tensor K] [ValuedField K] {Q : Type} {p : RayPrime} {n : ℕ} {𝒰 : Ultrafilter ℝ} {𝒱 : Ultrafilter Q} {𝓕 : ℝ → (Fld → K.Sub Unit) → Prop}
  {A I : G × Q → K.Sub Unit} {N : K.Sub Unit} {M : Bool → K.Mod Unit} {r v D w η ζ δ h H C a ρ : ℝ} {s : Lattices.Lat → ℝ}

theorem le_two_mul {c x : ℝ} (hc : 1 ≤ c) (hr : 0 < r) (l : |c * x / r - c| < 1) : x ≤ 2 * r :=
  (div_le_iff₀ hr).1 (by rw [mul_div_assoc] at l; nlinarith [(abs_lt.1 l).2])

theorem on_lines {c : ℕ} (i : Fin c) {I : Fin c → G × Q → K.Sub Unit} {v D : Fin c → ℝ} (cη : c * η ≤ δ)
    (u : (𝒰 : Filter ℝ) ≤ atTop) (z : Sizes p n w η δ H (100 * a / ζ + ζ) C) (large : 1 < δ * p) (hζ : ζ ∈ Set.Ioc 0 δ)
    (tiny : 6 * (2 * (C * n / δ) + 2) * (82 * (H + 1) * ζ) ≤ δ) (hD : ∀ i, 0 < D i) (he : ∀ i, D i / n ≤ η) (sys : IsSystem 𝒰 𝒱 N A r)
    (sys' : ∀ i, IsSystem 𝒰 𝒱 ⊤ (I i) (v i)) {ϱ S R τ} (block : ∀ i, RowBlock p 𝒰 𝒱 𝓕 (I i) (v i) (D i) n η ϱ S R τ)
    (rule : PowerRule p 𝒰 𝒱 𝓕 N A r (p * a) (h + 20 * (H + 1)) ζ) (hM : ∀ b, M b ≲ lat N ∧ lat N ≲ M b)
    (hs : ∀ Λ, |s Λ| ≤ h) {t : ℝ} {W : G → ℝ} (hW : ∀ g, W g = tubeExp 𝒱 A (M true) (M false) g / r + s g + t) :
    ∀ᶠ ρ in 𝒰, ∃ E, Small ρ (a + 10 * C * δ) E ∧ ∀ Λ,
      ∑ g ∈ line ρ Λ, |clip H (W g) - lineMean ρ (fun g => clip H (W g)) g| ≤ ∑ g ∈ line ρ Λ, 2 * E g ∧
      ∀ (cell : Lattices.Lat → Fin c) (χ : Fin c → Bool) (Z : ∀ i, Witness (M (χ i)) A (I i) η), (∀ i, (Z i).length ≤ w / (D i * v i)) →
        let γ i g := D i / r * ultrafilterLimitMean 𝒱 fun q => (Z i).gain (D i / n) (A (g, q)) (I i (g, q))
        ∑ g ∈ line ρ Λ, ((if |W g| ≤ H then min (4 * w) (γ (cell (neighbour p g)) g) else 0) +
          (χ (cell (neighbour p g))).toNat * (lineMean ρ (fun g => clip H (W g)) Λ - clip H (W g))) ≤ ∑ g ∈ line ρ Λ, E g := by
  have H0 := z.height
  have w0 := z.width
  have δ0 := z.margin.1
  have hr := sys.pos
  have n0 : 0 < n := by linarith [z.two_le]
  have C4 : 4 ≤ C := by linarith [z.eq]
  have := sys.hasLim
  obtain ⟨U, cU, oU⟩ := HasLim.exists_on A
  obtain ⟨V, cV, oV⟩ := exists_lies_family M
  obtain ⟨hτ, f, -⟩ := block i
  obtain ⟨σ, d, oI, good⟩ := goodRows u δ0 large (fun i => (sys' i).hasLim) block f.countable (cU.union cV)
  have oA x : On (σ '' S)ᶜ (A x) := On.mono (oU x) (Set.subset_union_left.trans d.subset_compl_right)
  have oM b : Lies (σ '' S)ᶜ (M b) := Lies.mono (oV b) (Set.subset_union_right.trans d.subset_compl_right)
  have pair := pairRule (B := 9 * (H + 1)) (h := h + H + 1) u rule sys p.2.pos hζ (by linarith) (by linarith) f σ oA
  filter_upwards [good, pair M hM oM (-η) t, eventually_all.2 fun b => pair (fun _ => M b) (fun _ => hM b) (fun _ => oM b) (-η) 0,
    eventually_rank u sys (2 * (H + 1)) hζ.1] with ρ ⟨bad, sbad, good⟩ ⟨β₀, s₀, α, sα, main⟩ aux rank
  choose β₁ s₁ α₁ _ aux using aux
  have sβ := (((s₀.add (s₁ true)).add (s₁ false)).add rank).mono (η' := 82 * (H + 1) * ζ) (by linarith [mul_nonneg H0 hζ.1.le])
  have pos g := And.intro (s₀.nonneg g) (And.intro ((s₁ true).nonneg g) (And.intro ((s₁ false).nonneg g) (rank.nonneg g)))
  refine ⟨_, (((sα.add (.const ρ (η := 7 * C * δ) (by positivity))).add (sbad.const_mul (C := C) (by positivity))).add
    (sβ.const_mul (C := 6 * (2 * (C * n / δ) + 2)) (by positivity))).mono ?_, fun Λ => ?_⟩
  · linarith [hζ.2, mul_le_mul_of_nonneg_left cη (by positivity : 0 ≤ C), mul_le_mul_of_nonneg_right C4 δ0.le]
  have e g (m : g ∈ line ρ Λ) : tubeExp 𝒱 A (M true) (M false) g / r + t + s Λ = W g := by rw [hW, (mem_line.1 m).2]; ring
  have key := on_line i (N := N) (s := s Λ) (κ := lineMean ρ (fun g => clip H (W g)) Λ)
    (β := fun g => β₀ g + β₁ true g + β₁ false g + |2 * (H + 1) * (ultrafilterLimitMean 𝒱 fun q => exc N (A (g, q))) / r - 2 * (H + 1)|) z (main Λ).1 (by linarith [hs Λ]) hr
    ((main Λ).2.mono le_rfl fun g => by obtain ⟨_, _, _, _⟩ := pos g; linarith)
    (fun b => (aux b Λ).2.mono (by grw [(aux b Λ).1]) fun g => by obtain ⟨_, _, _, _⟩ := pos g; cases b <;> linarith) good sbad.nonneg
    (fun g l => le_two_mul (c := 2 * (H + 1)) (by linarith) hr (by obtain ⟨_, _, _, _⟩ := pos g; linarith))
    (fun g => by
      rw [exponent_twist₂ (N := N) (twist_within_iff.2 (hM _).1) (within_twist_iff.2 (hM _).2) (lies_twist.2 (oM _)) oA (fun x => On.image (f.on x) σ)
        (by simpa using f.rk_eq) f.pos (by positivity)]
      obtain ⟨_, _, _, _⟩ := pos g; linarith) (abs_lineMean_le (fun _ => abs_clip_le H0 _) Λ) (by
      rw [sum_sub_distrib, sub_eq_zero]
      exact ((sum_congr rfl fun g m => by rw [(mem_line.1 m).2]).trans (sum_lineMean ρ (fun g => clip H (W g)) Λ)).trans (sum_congr rfl fun g m => by rw [e g m]))
  have same : ∑ _ ∈ line ρ Λ, α Λ = ∑ g ∈ line ρ Λ, α g := sum_congr rfl fun g m => by rw [(mem_line.1 m).2]
  dsimp only at key
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, same, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib] at key
  refine ⟨(sum_congr rfl fun g m => by rw [e g m, (mem_line.1 m).2]).trans_le (key.1.trans_eq (mul_sum ..)), fun cell χ Z width => ?_⟩
  intro γ
  refine (sum_congr rfl fun g m => by rw [e g m]).trans_le (key.2 (fun y => χ (cell y)) (fun y g => min (4 * w) (γ (cell y) g))
    (fun y g => ⟨le_min (by positivity) (mul_nonneg (div_pos (hD _) hr).le (gain_mem _ (hM _).1 (div_pos (hD _) (by positivity)) g).1), min_le_left ..⟩)
    fun y => ⟨cell y, ?_⟩)
  exact (exists_gains (Z (cell y)) (hM _).1 (hM _).2 (cU.union cV) (f.countable.image σ) d (Lies.inr (oV _)) (fun x => On.inl (oU x)) (oI _)
    (fun x => On.image (f.on x) σ) (by simpa using f.rk_eq) hr (sys' _).pos f.pos (hD _) n0 (he _) hτ (width _)).imp fun _ k => k.mono fun _ => min_le_right ..

theorem gain_le {M : K.Mod Unit} {e B : ℝ} (Z : Witness M A I η) (b : M ≲ lat N) (he : 0 < e) (hr : 0 < r) (hv : 0 < v) (hD : 0 < D) (hB : 0 < B)
    (width : Z.length ≤ w / (D * v)) {g : G} (le : (D / r * ultrafilterLimitMean 𝒱 fun q => Z.gain e (A (g, q)) (I (g, q))) ≤ B) :
    (D / r * ultrafilterLimitMean 𝒱 fun q => Z.gain e (A (g, q)) (I (g, q))) ≤ min (4 * w) (D / r * ultrafilterLimitMean 𝒱 fun q => Z.gain e (A (g, q)) (I (g, q))) +
      (|B * (ultrafilterLimitMean 𝒱 fun q => exc N (A (g, q))) / r - B| + |B * (ultrafilterLimitMean 𝒱 fun q => exc ⊤ (I (g, q))) / v - B|) := by
  have k := (gain_mem (𝒱 := 𝒱) Z b he g).2
  have y0 := (ultrafilterLimitMean 𝒱).nonneg fun q => exc_nonneg ⊤ (I (g, q))
  generalize (ultrafilterLimitMean 𝒱 fun q => exc N (A (g, q))) = x, (ultrafilterLimitMean 𝒱 fun q => exc ⊤ (I (g, q))) = y at *
  have two {x r : ℝ} (hr : 0 < r) : x ≤ 2 * r ∨ B ≤ |B * x / r - B| := (le_total x (2 * r)).imp_right fun l => le_abs.2 (.inl (by
    grw [← l]; apply le_of_eq; field_simp; ring))
  have w0 : 0 ≤ w := by simpa using (le_div_iff₀ (by positivity)).1 (Z.length.cast_nonneg.trans width)
  rw [← min_add_add_right]
  refine le_min ?_ (le_add_of_nonneg_right (by positivity))
  have := abs_nonneg (B * x / r - B)
  have := abs_nonneg (B * y / v - B)
  rcases two (x := x) hr with a | a; swap; linarith
  rcases two (x := y) hv with b | b; swap; linarith
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  grw [k, a, b, width]; apply le_of_eq; field_simp; ring

theorem sum_covariance {f χ : G → ℝ} (b : ∀ g, |f g| ≤ H) (c Λ) :
    ∑ g ∈ line ρ Λ, χ g * (f g - lineMean ρ f Λ) ≤ ∑ g ∈ line ρ Λ, ((χ g - c) * f g + H * |lineMean ρ χ g - c|) := by
  have e (F : Lattices.Lat → ℝ) : ∑ g ∈ line ρ Λ, F g = #(line ρ Λ) * F Λ := by
    rw [sum_congr rfl fun g m => congrArg F (mem_line.1 m).2]; simp
  have : -(lineMean ρ f Λ * (lineMean ρ χ Λ - c)) ≤ H * |lineMean ρ χ Λ - c| := by grw [neg_le_abs, abs_mul, abs_lineMean_le b]
  simp only [mul_sub, sub_mul, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
  rw [← sum_lineMean ρ f, ← sum_lineMean ρ χ, e, e, e fun Λ => |lineMean ρ χ Λ - c|]
  linear_combination (#(line ρ Λ) : ℝ) * this

instance : RowsHalf := by
  refine ⟨fun {a H w ε} a0 H0 w0 ε0 c c0 => ?_⟩
  have small (c : ℝ) {d : ℝ} (h : 0 < d) : ∀ᶠ x in 𝓝[>] 0, c * x ≤ d :=
    (((continuous_const_mul c).tendsto' 0 0 (mul_zero c)).eventually_le_const h).filter_mono nhdsWithin_le_nhds
  obtain ⟨C, eq⟩ : ∃ C, C = 4 * w + 4 * (H + 1) := ⟨_, rfl⟩
  obtain ⟨δ, δε, hδ⟩ := ((small (20 * C) ε0).and (Ioc_mem_nhdsGT one_half_pos)).exists
  have δ0 := hδ.1
  filter_upwards [Ioc_mem_nhdsGT (show 0 < δ / 24 by positivity), small (2 * w) δ0, small c δ0] with η hη wη cη
  filter_upwards [eventually_ge_atTop 2, (tendsto_const_div_atTop_nhds_zero_nat C).eventually_le_const (show 0 < δ / 4 by positivity)] with n n2 hn
  filter_upwards [Ioc_mem_nhdsGT δ0, small (6 * (2 * (C * n / δ) + 2) * (82 * (H + 1))) δ0] with ζ hζ tiny
  filter_upwards [eventually_equidistributed δ0, RayPrime.tendsto_val.eventually ((tendsto_natCast_atTop_atTop.const_mul_atTop δ0).eventually_gt_atTop 1),
    RayPrime.tendsto_val.eventually <| (tendsto_const_div_atTop_nhds_zero_nat (3 * (2 * (C * n / δ) + 2) * (2 * (100 * a / ζ + ζ + 4 * (9 * (H + 1)))))).eventually_le_const δ0]
    with p hecke large hp K _ _ Q 𝒰 𝒱 𝓕 N A I v D r h ϱ S R τ u hD he sys sys' block rule M s t hM ms hs W
  have lines := on_lines (W := W) ⟨0, c0⟩ cη u
    ⟨n2, hδ, ⟨hη.1.le, hη.2⟩, H0.le, w0.le, wη, eq, hn, by have := hζ.1; positivity, by rwa [← mul_div_assoc (3 * _)]⟩ large hζ
    (by linarith) hD he sys sys' block rule hM hs fun _ => rfl
  have mW : Measurable W := by
    have := (continuous_tubeExp 𝒱 sys.continuous ((hM true).1.trans (hM false).2) ((hM false).1.trans (hM true).2)).measurable
    fun_prop
  clear_value W
  refine ⟨?_, fun cell χ Z mc width => ?_⟩
  · filter_upwards [lines] with ρ ⟨E, ⟨_, _, _, le⟩, k⟩
    refine ⟨lineMean ρ fun g => clip H (W g), by fun_prop, by fun_prop, (integral_le_of_lines fun Λ => (k Λ).1).trans ?_⟩
    rw [integral_const_mul]; linarith
  intro gain
  let γ g := gain (cell (neighbour p g)) g
  let φ Λ : ℝ := (χ (cell Λ)).toNat
  have mγ : Measurable γ := measurable_cases gain (mc.comp (measurable_neighbour p))
    fun i => (continuous_gain 𝒱 sys.continuous (sys' i).continuous (Z i) _).measurable.const_mul _
  have bγ : Bdd γ := .of_abs_le (fun g => single_le_sum (f := fun i => |gain i g|)
    (fun _ _ => abs_nonneg _) (mem_univ (cell (neighbour p g)))) (.sum _ fun i => ((Bdd.const _).mul (bdd_gain 𝒱 (Z i) _)).abs)
  have mφ : Measurable φ := (measurable_of_finite fun i => ((χ i).toNat : ℝ)).comp mc
  have lφ Λ : |φ Λ| ≤ 1 := by simp [φ, Bool.toNat_le]
  have bφ : Bdd φ := ⟨1, lφ⟩
  have volume : volume.real {Λ | χ (cell Λ)} = ∫ Λ, φ Λ := by
    rw [← integral_indicator_one (s := {Λ | χ (cell Λ)}) (mc (.of_discrete (s := {i | χ i})))]
    congr 1; ext Λ; cases e : χ (cell Λ) <;> simp [φ, e]
  obtain ⟨B, B0, hB⟩ := bγ.exists_pos
  rw [volume]
  change (mean 𝒰 fun g => if |W g| ≤ H then γ g else 0) ≤ a + (mean 𝒰 fun g => (φ (neighbour p g) - ∫ Λ, φ Λ) * clip H (W g)) + ε
  have m : Measurable fun g => if |W g| ≤ H then γ g else 0 := .ite (measurableSet_le mW.abs measurable_const) mγ measurable_const
  have b : Bdd fun g => if |W g| ≤ H then γ g else 0 := .ite _ bγ (.const 0)
  have m' : Measurable fun g => (φ (neighbour p g) - ∫ Λ, φ Λ) * clip H (W g) := by clear_value φ; fun_prop
  have b' : Bdd fun g => (φ (neighbour p g) - ∫ Λ, φ Λ) * clip H (W g) := by clear_value φ; fun_prop
  refine le_of_tendsto_of_tendsto (tendsto_mean u _ m b) (((tendsto_mean u _ m' b').const_add a).add_const ε) ?_
  filter_upwards [lines, u hecke, eventually_rank u sys B δ0, eventually_all.2 fun i => eventually_rank u (sys' i) B hη.1]
    with ρ ⟨E, sE, k⟩ hecke rank rank'
  have ranks := rank.add ((Small.sum univ fun i _ => rank' i).mono (η' := δ) (by simpa))
  have error := (sE.add ((hecke φ 1 mφ lφ).const_mul H0.le)).add ranks
  have i := integrable_marked ρ _ m' b'
  have i' := integrable_marked ρ _ error.measurable error.bdd
  refine (integral_le_of_lines (fun Λ => ?_) (integrable_marked ρ _ m b) (i.add i')).trans ?_
  · have k := add_le_add ((k Λ).2 cell χ Z width)
      (sum_covariance (ρ := ρ) (χ := fun g => φ (neighbour p g)) (fun g => abs_clip_le H0.le (W g)) (∫ Λ, φ Λ) Λ)
    rw [← sub_nonpos] at k ⊢
    simp only [← sum_add_distrib, ← sum_sub_distrib, Pi.add_apply] at k ⊢
    refine le_trans (sum_le_sum fun g _ => ?_) k
    have := gain_le (Z (cell (neighbour p g))) (hM _).1 (div_pos (hD _) (by positivity)) sys.pos (sys' _).pos (hD _) B0 (width _) (le_of_abs_le (hB g))
    split_ifs
    · linear_combination this + single_le_sum (fun i _ => (rank' i).nonneg g) (mem_univ (cell (neighbour p g)))
    · linear_combination ranks.nonneg g
  · rw [integral_add' i i']
    linarith [error.le, congrArg (· * δ) eq, mul_pos w0 δ0, mul_pos H0 δ0]

end RankTwoForms.Congruence.Rows.Bound

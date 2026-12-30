import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.CoverTower.SmallerSurface

noncomputable section
namespace FormsAsCovers.Cover
section
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter Grand Grand.Place Grand.Toric FormsAsCovers.Graph FormsAsCovers.Powers FormsAsCovers.Powers.Bands FormsAsCovers.Period.Over Hartogs

variable {L L' : Lin} [World L] [Arith L] [World L'] [Sheaves L'] [Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} {R : Realisation N L'}

local notation "𝔽" => CoverField.of N

theorem AreEquations.orders_of_follows {D u} (h : AreEquations R D u) (rich : (consts R.curve).Rich) {n : ℕ} [HasField n] [NeZero n] (𝓗 : Setting L (base n))
    (𝓜 : (𝔽).Moderate) (𝓣 : (𝔽).Two) (two) : ∀ᶠ p in R.ext.copies, ∀ U cauchy steady ⦃P : Type⦄ ⦃𝓛 : Filter P⦄ ⦃x⦄,
      Hartogs.Follows 𝓗 ⟨_, 𝓜, 𝓣, two, u p, U, cauchy, steady⟩ 𝓛 x →
        ∀ o : Triple L' Z →ₗ[ℝ] P → ℝ, (∀ E ∈ D.range, ∃ χ, D χ = E ∧ ∀ q, o E q = extra (x q).2 χ) → Orders R.curve 𝓛 D.range o := by
  obtain ⟨e, h⟩ := h
  have count := Set.countable_range e
  filter_upwards [ae_nonneg rich count, most_member rich count, eventually_countable_forall.2 fun k : ℕ × ℕ => eventually_imp_distrib_left.2
    fun (⟨_, h⟩ : ∃ E, (e k.1).Has E (1 / (k.2 + 1))) => (e k.1).tied.choose_spec.1.nearIso (Eventually.mono h fun _ => And.left)]
    with p nonneg member iso U cauchy steady P 𝓛 x r o name
  let ord (S : SquarePlaces N) (χ) := S.order (((𝓜.sqFactor 𝓣).adjoin (u := u p) U cauchy).u (0, χ))
  have knows (S χ) : Knows (Set.range e) p S (D χ) (ord S χ) := fun t ε pos => by
    have V := (𝓜.sqFactor 𝓣).isUnits
    obtain ⟨i, low, small⟩ := ((eventually_low S (scalarlike U (t • χ)) (fun b => cauchy _ (listed_mem b) _) (half_pos pos)).and
      (Nat.hyperfilter_le_atTop (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (show 0 < ε / 10 by positivity)))).exists
    obtain ⟨j, has, c⟩ := h (t • χ) i
    obtain ⟨a, eq, near⟩ := (c p).near (iso (j, i) ⟨_, has⟩)
    refine ⟨_, ⟨j, rfl⟩, has_mono (map_rat_smul D t χ ▸ has) (by linarith), (low a eq).move (by linarith) ?_⟩
    filter_upwards [order_smul U S t χ, order_smul V S 0 0, S.order_mul (scalarlike V 0) (scalarlike U χ)] with y a b c
    rw [zero_smul, zero_smul] at b
    exact (a.trans (congrArg (t • ·) (c.trans (add_eq_right.2 b)).symm)).ge
  choose! χ is value using name
  replace knows (S) {E} (m : E ∈ D.range) := is E m ▸ knows S (χ E)
  have lin (E) := (isPolytope_lin ((0, χ E) : Wide n)).toric
  constructor
  · intro E X Y m a b pos lX lY
    refine (r.moderate (ι := Unit) (t := {χ E, χ (0, X, 0), χ (0, 0, Y)}) (fun _ => (((lin (0, X, 0)).inf .zero).add ((lin (0, 0, Y)).inf .zero)).sub (lin E))
      (by simp) fun S => (nonneg S (knows S m) (knows S a) (knows S b) pos lX lY).mono fun y l G eq ε p => ⟨(), ?_⟩).mono fun q l => ?_
    · change min (G _) 0 + min (G _) 0 - G _ ≤ _
      rw [eq _ (by simp), eq _ (by simp), eq _ (by simp)]; exact (sub_nonpos.2 l).trans p.le
    · rw [value _ m, value _ a, value _ b, ← sub_nonpos]
      exact le_of_forall_gt_imp_ge_of_dense fun ε p => by simpa [Period.Over.val] using l ε p
  intro X E E₁ E₂ a b m mem
  refine (r.moderate (ι := ℕ × ℕ) (t := {χ (0, X, 0), χ (0, 0, X)} ∪ ⋃ k, {χ (E k), χ (E₁ k), χ (E₂ k)})
    (fun k => (((lin (E₁ k.1)).inf (lin (E₂ k.1))).sub (lin (E k.1))).add ((((lin (0, X, 0)).inf .zero).add ((lin (0, 0, X)).inf .zero)).nsmul k.2)) (by simp)
    fun S => ?_).mono fun q l p₁ p₂ ε pos => ?_
  · have ae (j : ℕ) : ∀ᵐ y ∂S.μ, ∃ k, 0 ≤ ord S (χ (0, X, 0)) y → 0 ≤ ord S (χ (0, 0, X)) y →
        min (ord S (χ (E₁ k)) y) (ord S (χ (E₂ k)) y) ≤ ord S (χ (E k)) y + 1 / (j + 1) := ae_of_most fun σ pos => by
      obtain ⟨δ, p, most⟩ := member S _ (lt_min pos (Nat.one_div_pos_of_nat (n := j)))
      obtain ⟨k, mem⟩ := mem δ p
      exact (most (knows S a) (knows S b) (knows S (m k).1) (knows S (m k).2.1) (knows S (m k).2.2) mem).mono (by simp)
        (.of_forall fun _ l => ⟨k, fun a b => (l a b).trans (by simp)⟩)
    filter_upwards [MeasureTheory.ae_all_iff.2 ae] with y l G (eq : ∀ χ ∈ _, G (0, χ) = ord S χ y) ε pos
    obtain ⟨j, small⟩ := exists_nat_one_div_lt pos
    obtain ⟨k, l⟩ := l j
    suffices ∃ i : ℕ, min (G (0, χ (E₁ k))) (G (0, χ (E₂ k))) - G (0, χ (E k)) + i • (min (G (0, χ (0, X, 0))) 0 + min (G (0, χ (0, 0, X))) 0) ≤ ε from
      this.elim fun i h => ⟨(k, i), h⟩
    iterate 3 rw [eq _ (.inr (Set.mem_iUnion.2 ⟨k, by simp⟩))]
    iterate 2 rw [eq _ (.inl (by simp))]
    generalize ord S (χ (0, X, 0)) y = s, ord S (χ (0, 0, X)) y = t at l ⊢
    by_cases c : 0 ≤ s ∧ 0 ≤ t
    · exact ⟨0, by rw [zero_smul]; linarith [l c.1 c.2]⟩
    exact (exists_lt_nsmul (a := -(min s 0 + min t 0)) (by clear * - c; grind) (min (ord S (χ (E₁ k)) y) (ord S (χ (E₂ k)) y) - ord S (χ (E k)) y)).imp fun _ l => by
      rw [smul_neg] at l; linarith
  obtain ⟨k, l⟩ := l ε pos
  rw [value _ ‹_›] at p₁ p₂
  exact ⟨k.1, by rw [value _ (m _).1, value _ (m _).2.1, value _ (m _).2.2, ← sub_le_iff_le_add']; simpa [Period.Over.val, p₁, p₂] using l⟩

end

namespace Link
open GaussianFoundations GaussianFoundations.Integers Grand FormsAsCovers.Graph FormsAsCovers.Graph.Base FormsAsCovers.Powers FormsAsCovers.Powers.Bands Filter NumberField MeasureTheory
open GaussianFoundations.Ideles (Place)
open FormsAsCovers.Period.Over

variable {L L' : Lin} [World L] [Arith L] [World L'] [Sheaves L'] [Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} {R : Realisation N L'} {n : ℕ}
  [HasField n] [NeZero n] [IsGauss (Fld n)] [IsPrincipalIdealRing (𝓞 (Fld n))] (le : legField L (base n) ≤ N.field)

theorem main_of_follows (rich : (consts R.curve).Rich) (lie : Z.Lie) (𝓗 : Setting L (base n)) (𝓜 : (CoverField.of N).Moderate) (𝓣 : (CoverField.of N).Two) (two)
    {s : Set (Triple L' Z)} (count : s.Countable) : ∃ D u, AreEquations R D u ∧ (∀ i, ∃ E, Effective R E ∧ D (.single i 1) = balance R (base n) E) ∧
      (∀ E ∈ s, E ∈ triples R → E ∈ named R (base n) D.range) ∧
      ∀ᶠ p in R.ext.copies, ∃ U cauchy steady, ∀ ⦃P : Type⦄ ⦃𝓛 : Filter P⦄ [CountableInterFilter 𝓛] ⦃x⦄,
        Hartogs.Follows 𝓗 ⟨_, 𝓜, 𝓣, two, u p, U, cauchy, steady⟩ 𝓛 x → ∃ o, Measured R le 𝓛 x D o := by
  have := Zeros.riemann GaussianFoundations.Main.riemann
  have := count.to_subtype
  obtain ⟨Y, M, lie₀, -, field⟩ := exists_legCover L (base n)
  obtain ⟨L₀, _, _, _, R₀, isRich_base₂⟩ := Bands.exists_realisation_rich M
  obtain ⟨Θ, fast, pos, theta, theta₀, F, G, pair, prof⟩ := exists_profile le R lie field.ge R₀ lie₀
  obtain ⟨Ω, wide, big⟩ := exists_slow (Bands.exists_spectrum R).choose_spec
  choose φ has val using exists_ripple pair prof
  have ℓ0 : 0 < base n * Real.log 2 := by have := NeZero.pos (base n); positivity
  generalize base n * Real.log 2 = ℓ at has val ℓ0
  obtain ⟨a, deg, anchor⟩ := exists_numbers (R := R) le
  have number (a : (Fld (base n))ˣ) : ((0, divOf R a, 0) : Triple L' Z) ∈ triples R ∧ ((0, 0, divOf R a) : Triple L' Z) ∈ triples R := by
    obtain ⟨x, y⟩ := stable_number R le (isRound a.1)
    exact ⟨by simpa [divOf] using sub_mem (first_mem x) (first_mem y), by simpa [divOf] using sub_mem (second_mem x) (second_mem y)⟩
  obtain ⟨E, eff, mem⟩ := exists_effective (R := R) <| count.union <| (Set.countable_range fun i : ℚ × ℤ => (lift (fixing le) (Θ <| · - (i.1 + i.2 * ℓ)), 0, 0)).union <|
    (Set.countable_range fun i : ℚ × ℤ => (lift (fixing le) (ripple ℓ Θ (i.1 + i.2 * ℓ)), 0, 0)).union <| (Set.countable_range fun j : ℤ => (Z.shift (Z.real j) Ω, 0, 0)).union <|
      Set.countable_range fun i : Place (Fld n) × Fin 4 =>
        ![(0, divOf R (a i.1), 0), (0, 0, divOf R (a i.1)), (0, (pencil R le i.1).div, 0), (0, 0, (pencil R le i.1).div)] i.2
  obtain ⟨D, single, range⟩ : ∃ D : (ℕ →₀ ℝ) →ₗ[ℝ] Triple L' Z, (∀ i, D (.single i 1) = balance R (base n) (E i)) ∧
      D.range = .span ℝ (Set.range fun i => balance R (base n) (E i)) := ⟨_, by simp, Finsupp.range_linearCombination ℝ⟩
  have span : .span ℝ (Set.range E) ≤ named R (base n) D.range := Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ⟨(eff i).mem, _, single i⟩)
  replace mem := fun T k m => span (mem T k m)
  simp only [Set.mem_union, or_imp, forall_and, Set.forall_mem_range] at mem
  obtain ⟨given, moves, ripples, slides, primes⟩ := mem
  simp only [Prod.forall] at moves ripples primes
  obtain ⟨𝔭₀⟩ : Nonempty (Place (Fld n)) := inferInstance
  obtain ⟨u, eqs, units⟩ := exists_equations rich D fun χ => (range.le.trans <| Submodule.span_le.2 <| Set.range_subset_iff.2 fun i =>
    (pencil R le 𝔭₀).admissible_cut (eff i).mem : _ ≤ admissible R) ⟨χ, rfl⟩
  have inRange {T} (m : T ∈ named R (base n) D.range) (a : T.deg₁ = 0) (b : T.deg₂ = 0) : T ∈ D.range := by simpa [balance, a, b, Prod.mk_zero_zero] using m.2
  have vertical {J : L'.Place → ℝ} (z : ∫ v, J v = 0) : ((0, J, 0) ∈ named R (base n) D.range → (0, J, 0) ∈ D.range) ∧
      ((0, 0, J) ∈ named R (base n) D.range → (0, 0, J) ∈ D.range) := by constructor <;> exact (inRange · (by simp [Triple.deg₁, z]) (by simp [Triple.deg₂, z]))
  have pencils (𝔭) := And.intro ((vertical (deg 𝔭).1).1 (primes 𝔭 2 (by simpa using sub_mem (first_mem (pencil R le 𝔭).3) (first_mem (pencil R le 𝔭).4))))
    ((vertical (deg 𝔭).1).2 (primes 𝔭 3 (by simpa using sub_mem (second_mem (pencil R le 𝔭).3) (second_mem (pencil R le 𝔭).4))))
  choose χ₁ e₁ using fun 𝔭 => LinearMap.mem_range.1 ((vertical (deg 𝔭).2).1 (primes 𝔭 0 (number _).1))
  choose χ₂ e₂ using fun 𝔭 => LinearMap.mem_range.1 ((vertical (deg 𝔭).2).2 (primes 𝔭 1 (number _).2))
  choose χ e using fun r k => LinearMap.mem_range.1 <| show (lift (fixing le) (ripple ℓ Θ ((r : ℚ) + (k : ℤ) * ℓ)), 0, 0) ∈ D.range by
    obtain ⟨θ, θ', m, e⟩ := (isHalf le).ripple_mem theta ℓ (r + k * ℓ)
    have x := theta_mem_triples m.1; have y := theta_mem_triples m.2.1
    have k := ripples r k
    rw [← e, show ((θ - θ', 0, 0) : Triple L' Z) = (θ, 0, 0) - (θ', 0, 0) by simp] at k ⊢
    exact inRange (k (sub_mem x y)) (by rw [(hasDegrees_of_mem x).deg₁_sub (hasDegrees_of_mem y)]; simp [Triple.deg₁, m.2.2.1])
      (by rw [(hasDegrees_of_mem x).deg₂_sub (hasDegrees_of_mem y)]; simp [Triple.deg₂, m.2.2.2])
  obtain ⟨σ, sect⟩ : ∃ σ : Triple L' Z →ₗ[ℝ] ℕ →₀ ℝ, ∀ T ∈ D.range, D (σ T) = T := by
    obtain ⟨g, e⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
    obtain ⟨σ, rfl⟩ := g.exists_extend
    exact ⟨σ, fun T m => congr(($e ⟨T, m⟩).1)⟩
  refine ⟨D, u, eqs, fun i => ⟨_, eff i, single i⟩, given, ?_⟩
  have kernel (i : ℕ) := (shares_number (χ := Finsupp.single i 1 - σ (D (.single i 1))) eqs rich le 𝓗 1).1 (by simp [sect, divOf, Prod.mk_zero_zero])
  filter_upwards [units, eqs.orders_of_follows rich 𝓗 𝓜 𝓣 two, eventually_countable_forall.2 fun 𝔭 => ((shares_number eqs rich le 𝓗 _).1 (e₁ 𝔭)).and ((shares_number eqs rich le 𝓗 _).2 (e₂ 𝔭)),
    eventually_countable_forall.2 fun r => eventually_countable_forall.2 fun k => eventually_shares_of_hasProfile eqs rich le 𝓗 isRich_base₂ lie lie₀ field ((isHalf le).ripple_mem theta ..)
      ((isHalf field.ge).ripple_mem theta₀ ..) (has _) (e r k),
    eventually_countable_forall.2 kernel] with p ⟨⟨U, cauchy⟩, steady⟩ orders numbers bands kernel
  refine ⟨U, cauchy, fun i => (steady i).imp fun s => .imp_right fun w t l h m => by
    simpa using ((𝓣.isUnits_sq.agrees_one h m).symm.mul (U.agrees_rep (.single i t) h m).symm).within (by simpa using w t l h m), fun P 𝓛 _ x r => ?_⟩
  obtain ⟨o, def_o⟩ : ∃ o : Triple L' Z →ₗ[ℝ] P → ℝ, ∀ T q, o T q = extra (x q).2 (σ T) := ⟨.pi fun q => Finsupp.linearCombination ℝ (x q).2 ∘ₗ σ, fun _ _ => rfl⟩
  replace orders := orders U cauchy _ r o fun T m => ⟨_, sect T m, def_o T⟩
  have eq : ∀ᶠ q in 𝓛, ∀ χ, o (D χ) q = extra (x q).2 χ := (eventually_countable_forall.2 fun i => r.shares (kernel i)).mono fun q k =>
    DFunLike.congr_fun (show .proj q ∘ₗ o ∘ₗ D = Finsupp.linearCombination ℝ (x q).2 from Finsupp.lhom_ext' fun i => LinearMap.ext_ring <|
      (def_o ..).trans (sub_eq_zero.1 ((map_sub ..).symm.trans ((k i).trans ((val_anomalyExponent ..).trans
        (by simp [(x q).1.det_fixed.fieldAnomaly_eq]))))).symm)
  have anchored := anchor (fun q => (x q).1.det_fixed) (fun 𝔭 => ⟨orders, rich, (pencils 𝔭).1, (pencils 𝔭).2⟩) ⟨_, Set.countable_range _, range.le⟩ fun 𝔭 =>
    ⟨⟨_, e₁ 𝔭⟩, ⟨_, e₂ 𝔭⟩, by
      filter_upwards [eq, r.shares (numbers 𝔭).1, r.shares (numbers 𝔭).2] with q eq x₁ x₂
      rw [← e₁, ← e₂, eq, eq, x₁, x₂]; exact ⟨val_anomalyExponent .., val_fmirror_anomalyExponent ..⟩⟩
  have slide (j : ℤ) : Z.shift (Z.real j) Ω ∈ trueEquationBands R (base n) D.range := slides j <| theta_mem_triples <| by
    simpa [slide_eq_shift, smul_smul, ← Real.exp_add] using (wide.slide j).smul (Real.exp_pos (-(-j / 2))).le
  refine ⟨o, anchored, eq, (eq.and anchored.nonneg).mono fun q ⟨eq, k⟩ fin i => ?_, ?_⟩
  · have := k _ (span (Submodule.subset_span ⟨i, rfl⟩)) (eff i).1.nonneg (eff i).2.nonneg (eff i).3.nonneg
    rw [← orderAt_finite (c := fun q => (x q).1.det) (eff i).mem fin, ← single, eq] at this; simpa [extra] using this
  filter_upwards [eq, anchored.nonneg, anchored.far wide slide, eventually_countable_forall.2 fun i => eventually_countable_forall.2 fun k => r.shares (bands i k)]
    with q eq nonneg far link z
  refine exists_functional (orderAt R o (fun p => (x p).1.det) q ∘ₗ .inl ..) (fun θ m p => nonneg _ m p .rfl .rfl) fast pos ℓ0
    (fun r k => moves r k (theta_mem_triples ((isHalf le).isTheta_move theta _))) big slide (far z) (graph_nonneg _) (fun _ => summable_exp (x q).1.det_fixed) fun r k => ?_
  have adm : Admissible R (D (χ r k)) := (range.le.trans <| Submodule.span_le.2 <| Set.range_subset_iff.2 fun i =>
    (pencil R le 𝔭₀).admissible_cut (eff i).mem : _ ≤ admissible R) ⟨_, rfl⟩
  rw [LinearMap.comp_apply, LinearMap.inl_apply, ← Prod.mk_zero_zero, ← e r k, orderAt_eq adm.1]
  simp only [balance, adm.2, adm.3, zero_smul, Prod.mk_zero_zero, sub_zero, zero_mul, add_zero, eq, link]
  exact val _ _ (x q).1.det_fixed z

end Link
end FormsAsCovers.Cover

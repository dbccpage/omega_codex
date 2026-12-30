import Gln.GaussianModel.SteinbergForms.Automorphic.Average
import Gln.GaussianModel.SteinbergForms.Automorphic.PowerSums
import Gln.GaussianModel.SteinbergRankThree.Automorphic.CompactImage.Equidistribution
import Gln.GaussianModel.RankTwo.Automorphic.Covers.WeilGroup.OpenSubgroup
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.RepresentationOperations
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.GL1
import Gln.GaussianModel.LanglandsGroup.Models.Transfer
import Gln.GaussianModel.LanglandsGroup.Models.MatrixModel

noncomputable section
namespace SteinbergForms.Analysis
open Filter Topology Finset ComplexConjugate Automorphic GaussianFoundations GaussianFoundations.Integers LanglandsGroupTheory
open SteinbergRankThree.Analysis.Image (charSpan)
open LanglandsGroupTheory.Forms (powerSum)

variable {F G : Type} [Field F] [NumberField F]

def weight (i : ℝ ×ₗ ℕ) (v : Place F) : ℝ := Real.log (pnorm v) ^ (ofLex i).2 * Real.exp ((ofLex i).1 * Real.log (pnorm v))

theorem weight_pos (i) (v : Place F) : 0 < weight i v := mul_pos (pow_pos (Real.log_pos (one_lt_two.trans_le (two_le_pnorm v))) _) (Real.exp_pos _)

theorem tendsto_weight {i j} (l : i < j) : Tendsto (fun v : Place F => (weight i v / weight j v : ℂ)) (degOne F) (𝓝 0) := by
  have T := (Real.tendsto_log_atTop.comp (tendsto_atTop.2 fun x => (primes F x).eventually_cofinite_notMem.mono fun _ n =>
    (not_le.1 (mt mem_primes.2 n)).le)).mono_left degOne_le
  obtain ⟨⟨x, k⟩, rfl⟩ := toLex.surjective i
  obtain ⟨⟨y, m⟩, rfl⟩ := toLex.surjective j
  suffices Tendsto (fun t => t ^ k * Real.exp (x * t) / (t ^ m * Real.exp (y * t))) atTop (𝓝 0) from (this.comp T).ofReal.congr fun _ => Complex.ofReal_div ..
  obtain l | ⟨⟨⟩, l⟩ := Prod.Lex.toLex_lt_toLex.1 l
  · refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k - m) _ (sub_pos.2 l)).congr' ((eventually_gt_atTop 0).mono fun t p => ?_)
    simp [Real.rpow_sub p, sub_mul, Real.exp_sub, mul_div_mul_comm]
  · simpa [mul_div_mul_comm] using tendsto_pow_div_pow_atTop_zero (𝕜 := ℝ) l

section
variable [Group G] [TopologicalSpace G] {f g : G → ℂ}

theorem charSpan_bounded (h : f ∈ charSpan G) : ∃ C, ∀ g, ‖f g‖ ≤ C :=
  Submodule.span_induction (fun _ ⟨_, c⟩ => ⟨_, IsChar.norm_le c⟩) ⟨0, by simp⟩ (fun _ _ _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, fun g => norm_add_le_of_le (a g) (b g)⟩)
    (fun c _ _ ⟨_, a⟩ => ⟨_, fun g => norm_mul_le_of_le (le_refl ‖c‖) (a g)⟩) h

theorem charSpan_mul (h : f ∈ charSpan G) (k : g ∈ charSpan G) : f * star g ∈ charSpan G := by
  refine Submodule.span_induction₂ (p := fun f g _ _ => f * star g ∈ charSpan G) 
    (by rintro _ _ ⟨_, a⟩ ⟨_, b⟩; exact Submodule.subset_span ⟨_, a.mul b.star⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ h k <;> simp +contextual [add_mul, mul_add, add_mem, Submodule.smul_mem]

variable [MeasurableSpace G] (W : Weil F G) {a : Place F → ℂ}

def mixed : Submodule ℂ (Place F → ℂ) where
  carrier := {a | ∃ c : ℝ ×ₗ ℕ →₀ charSpan G, ∀ᶠ v in degOne F, a v = c.sum fun i f => weight i v * f.1 (W.Fr v)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨c, h⟩ ⟨d, k⟩ => ⟨c + d, (h.and k).mono fun v e => by rw [Finsupp.sum_add_index' (by simp) (by simp [mul_add]), ← e.1, ← e.2]; rfl⟩
  smul_mem' := fun z _ ⟨c, h⟩ => ⟨z • c, h.mono fun v e => by rw [Finsupp.sum_smul_index' (by simp)]; simp [e, Finsupp.mul_sum, mul_left_comm]⟩

variable [IsTopologicalGroup G] [BorelSpace G]

theorem eq_zero_of_tendsto (h : f ∈ charSpan G) (t : Tendsto (f <| W.Fr ·) (degOne F) (𝓝 0)) : f = 0 := funext fun g => by_contra fun n => by
  have e (g) : ((f * star f) g).re = ‖f g‖ ^ 2 := by simp [Complex.sq_norm, Complex.normSq_apply]
  obtain ⟨m, p, mean⟩ := SteinbergRankThree.Analysis.Image.exists_mean_pos W (g := g) (charSpan_mul h h) (fun g => e g ▸ sq_nonneg _) (by rw [e]; simpa)
  obtain ⟨C, b⟩ := charSpan_bounded (charSpan_mul h h)
  exact p.ne' (mean.unique (SteinbergRankThree.Analysis.hasMean_of_tendsto (m := (0 : ℂ)) (fun _ => b _) (by simpa using t.mul t.star)).re)

theorem exists_decaying {C : ℝ} (h : a ∈ mixed W) (b : ∀ᶠ v in degOne F, ‖a v‖ ≤ C) :
    ∃ f ∈ charSpan G, ∃ w ∈ decaying W, ∀ᶠ v in degOne F, a v = f (W.Fr v) + w v := by
  obtain ⟨c, e⟩ := h
  have le (i) (m : i ∈ c.support) : i ≤ 0 := not_lt.1 fun p => by
    obtain ⟨j, n, max⟩ := c.support.exists_max_image id ⟨i, m⟩
    refine Finsupp.mem_support_iff.1 n (Subtype.ext (eq_zero_of_tendsto W (c j).2 ?_))
    have := ((tendsto_weight (p.trans_le (max i m))).zero_mul_isBoundedUnder_le (g := a) ⟨C, b⟩).sub <| tendsto_finsetSum (c.support.erase j) fun i m =>
      (tendsto_weight ((max i (mem_of_mem_erase m)).lt_of_ne (ne_of_mem_erase m))).zero_mul_isBoundedUnder_le (g := ((c i).1 <| W.Fr ·))
        (isBoundedUnder_of ((charSpan_bounded (c i).2).imp fun _ b _ => b _))
    rw [sum_const_zero, sub_zero] at this
    refine this.congr' (e.mono fun v e => ?_)
    simp [e, Finsupp.sum, sum_erase_eq_sub n, div_mul_eq_mul_div, ← sum_div, show weight 0 v = 1 by simp [weight], (weight_pos j v).ne', inv_mul_eq_div]
  have : (∑ i ∈ c.support, fun v => weight i v * (c i).1 (W.Fr v)) ∈ (charSpan G).map (.funLeft ℂ ℂ W.Fr) ⊔ decaying W := sum_mem fun i m => by
    obtain l | ⟨x, k⟩ := Prod.Lex.le_iff.1 (le i m)
    · exact Submodule.mem_sup_right <| (Submodule.span_le (p := (decaying W).comap (.mulLeft ℂ (fun v => (weight i v : ℂ)) ∘ₗ .funLeft ℂ ℂ W.Fr))).2
        (by rintro f ⟨d, h⟩; exact Submodule.subset_span ⟨_, d, _, f, l, h, rfl⟩) (c i).2
    · exact Submodule.mem_sup_left ⟨_, (c i).2, by ext; simp [weight, x, Nat.le_zero.1 k]⟩
  obtain ⟨_, ⟨f, m, rfl⟩, w, n, k⟩ := Submodule.mem_sup.1 this
  exact ⟨f, m, w, n, e.mono fun v e => e.trans ((congrFun k v).trans (Finset.sum_apply ..)).symm⟩

end

variable {L L' : Lin} [World L] [World L'] {Θ : Integers.Theta L} {Θ' : Integers.Theta L'}

structure Carries (Θ : Integers.Theta L) [Group G] [TopologicalSpace G] [MeasurableSpace G] (W : Weil F G) : Prop where
  char {β} : Represents Θ β → ∃ d f, IsChar d f ∧ ∀ᶠ v in cofinite, ∀ k : ℕ, f (W.Fr v ^ k) = powerSum (β v) k
  represents {d f} : IsChar d f → ∃ β, Represents Θ β ∧ ∀ v, ∀ k : ℕ, f (W.Fr v ^ k) = powerSum (β v) k

theorem exists_unitary [Group G] [TopologicalSpace G] {d} {f : G → ℂ} (h : IsChar d f) :
    ∃ ρ : G →ₜ* Matrix.unitaryGroup (Fin d) ℂ, ∀ g, ∀ k : ℕ, f (g ^ k) = powerSum (ρ g).1.charpoly.roots k :=
  have ⟨ρ, c, u, e⟩ := h; ⟨⟨ρ.codRestrict _ u, c.subtype_mk _⟩, fun g k => (e _).symm.trans (Forms.trace_pow ρ g k)⟩

variable (F Θ) in
def HasWeil : Prop := ∃ (Z : GaussianFoundations.Flow) (G : Subgroup Z) (W : Weil F G), Carries Θ W

variable [large : Integers.Large L] [Integers.Large L']

theorem hasWeil_of_fields [CountablyMany] [Sheaves L] [Places L] {div : Place F → L.Div} (h : HasClassFields Θ div) : HasWeil F Θ := by
  obtain ⟨_, A, abs⟩ := CountablyMany.exists_absolute Θ
  obtain ⟨H, M, true, le⟩ := of_eventually_covers abs h.eventually_codes
  have t := H.isTrue h.factors h.fields
  let Λ := Labels.ofArtin t true le
  obtain ⟨W, -, val⟩ := Tower.exists_weil Λ.isOpen Λ.index h.factors true le fun n ne => by
    let q := Ideles.toQuotient (Ideles.U F n) Ideles.isCompact_U.isClosed fun _ => Ideles.pos_of_U
    exact ⟨_, q, q.map.comp (SteinbergRankThree.Decomposition.hom _), Ideles.lie_quotient ne le_rfl, fun _ => Ideles.toQuotient_eq_one.1,
      values_of_isTrue t ne (χ := q.map) fun c u m => by rw [map_mul, Ideles.toQuotient_eq_one.2 m, mul_one]⟩
  have key {d} (ρ : Λ.group →ₜ* Matrix.unitaryGroup (Fin d) ℂ) : ∀ᶠ v in cofinite, ∃ u, Λ.IsFrob v u ∧ (ρ u).1.charpoly.roots = (ρ (W.Fr v)).1.charpoly.roots := by
    obtain ⟨Y, π, lie, through, -⟩ := exists_through Λ.isOpen ρ ρ Motives.Local.noSmall_unitary Motives.Local.noSmall_unitary
    refine Maass.Legs.eventually_primesAbove.1 ((h.factors.exists_selects (((val ρ Motives.Local.noSmall_unitary).and (Labels.isTrue_ofArtin t true le)).and
      ((likely_isFrobenius A).and (likely_period_unique A π lie)))).mono fun p k 𝔭 m => ?_)
    obtain ⟨v, -, s, ⟨val, true⟩, ⟨⟨θ, per, pos⟩, -⟩, unique⟩ := k 𝔭 m ∅ (by simp)
    obtain ⟨u, e, frob⟩ := true 𝔭 s θ per pos
    obtain ⟨w, c, per', pos'⟩ := val 𝔭 s
    obtain ⟨g, c⟩ := isConj_iff.1 c
    refine ⟨u, frob, ?_⟩
    rw [show ρ u = ρ w from (through w u (unique _ per' _ (e ▸ (Maass.Legs.Square.periodGroup A _).pow_mem per _) (pos'.trans frob.pos.symm))).2, ← c, Submonoid.coe_mul, Matrix.charpoly_mul_comm,
      ← Submonoid.coe_mul, inv_mul_cancel_left]
  refine ⟨_, _, W, fun r => ?_, fun c => have ⟨ρ, e⟩ := exists_unitary c; ⟨_, ⟨_, _, Λ, Labels.represents_of_exists ρ (key ρ)⟩, fun _ => e _⟩⟩
  obtain ⟨d, ρ, e⟩ := (r.absolute abs).2 Λ
  obtain ⟨d, f, c, k⟩ := Forms.isSpectrum_iff.2 ⟨d, ρ, rfl⟩
  exact ⟨d, f, c, (e.and (key ρ)).mono fun v ⟨e, u, frob, same⟩ j => by rw [k, ← e u frob, same]⟩

theorem mem_mixed [Group G] [TopologicalSpace G] [MeasurableSpace G] {W : Weil F G} {a} (h : CoefficientIn Θ a) (k : Carries Θ W) : a ∈ mixed W := by
  obtain ⟨Z, N, Λ, φ, c, e⟩ := h
  obtain ⟨u, e⟩ := (Filter.skolem (P := fun v (u : Λ.group) => Λ.IsFrob v u ∧ ((pnorm v).Prime → ∀ g, φ (g * u * g⁻¹) = a v))).1
    ((e.and Λ.eventually_exists).mono fun v ⟨e, u, frob⟩ => if p : (pnorm v).Prime then (e p).imp fun _ e => ⟨e.1, fun _ => e.2⟩ else ⟨u, frob, (absurd · p)⟩)
  obtain ⟨Φ, ⟨c, m⟩, val⟩ := exists_average Λ.isOpen c (M := (mixed W).comap (.funLeft ℂ ℂ u)) fun j x d f c => by
    obtain ⟨ρ, val⟩ := exists_unitary c
    obtain ⟨_, g, c, same⟩ := k.char ⟨_, _, Λ, Labels.represents_of_exists ρ (e.mono fun v e => ⟨_, e.1, rfl⟩)⟩
    refine ⟨.single (toLex (x, j)) ⟨g, Submodule.subset_span ⟨_, c⟩⟩, ((e.and same).filter_mono degOne_le).mono fun v e => ?_⟩
    have : f (u v) = g (W.Fr v) := by simpa using (val (u v) 1).trans (e.2 1).symm
    rw [Finsupp.sum_single_index (by simp)]; simp [weight, e.1.1.pos, this]
  exact ⟨c, (m.and (eventually_degOne.2 (e.mono fun _ => And.right))).mono fun v e => (val _ _ e.2).symm.trans e.1⟩

theorem Carries.transfer [CountablyMany] [Group G] [TopologicalSpace G] [MeasurableSpace G] {W : Weil F G} (h : Carries Θ' W) (s : SameGroup Θ Θ') : Carries Θ W :=
  ⟨fun r => h.char (r.transfer s.symm), fun c => (h.represents c).imp fun _ => .imp_left (·.transfer s)⟩

variable [KeepsPrimes] [KeepsSteps] [HasSteadyGenerators] [NoNewCovers] [CountablyMany] [HasNeutralRetraction] [ConstantsDecide]

variable (F Θ) in
theorem hasWeil (h : Equipped L) : HasWeil F Θ :=
  have ⟨O, copy⟩ := h.exists_origin large.swaps
  have ⟨_, _, _, _, same, _, _, W, k⟩ := (copy.inherits.reaches (reaches_self (P := fun _ _ Θ => HasWeil F Θ)
    (hasWeil_of_fields (hasClassFields_ground O.codes (Classical.arbitrary _))))).sameGroup h.hard Θ
  ⟨_, _, W, k.transfer same⟩

theorem exists_virtual [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {W : Weil F G} {n} {α : Place F → Fin n → ℂ} {S}
    (h : Equipped L) (k : Carries Θ W) (c : Coefficient fun v => ∑ i, α v i) (st : IsStandard α S) (unit : ∀ v ∉ S, ∀ i, ‖α v i‖ = 1) :
    ∃ f ∈ charSpan G, ∀ᶠ v in cofinite, ∀ k > 0, ∑ i, α v i ^ k = f (W.Fr v ^ (k : ℕ)) :=
  have ⟨_, _, _, _, same, c⟩ := (c L h).sameGroup h.hard Θ
  have ⟨f, m, _, small, e⟩ := exists_decaying W (C := n) (mem_mixed c (k.transfer same.symm))
    ((S.eventually_cofinite_notMem.filter_mono degOne_le).mono fun v m => (norm_sum_le ..).trans (by simp [unit v m]))
  ⟨f, m, st.powers_eq W unit m small (eventually_degOne.1 e)⟩

end SteinbergForms.Analysis

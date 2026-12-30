import Gln.GaussianModel.RankTwo.Points.Rows.Mean
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.SubspaceLimit

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations Maass Planes Filter Topology Finset Lattices MeasureTheory Rows
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {ι Ω α : Type} [Finite ι] {C γ r : ℝ}

namespace Rows
variable (p : RayPrime)

def residue (y : ℕ) : Fin p := ⟨y % p, Nat.mod_lt _ p.2.pos⟩

theorem farLine_rowBasis (Λ y) : farLine p (rowBasis Λ y) = neighbourLattice₂ p Λ (some (residue p y)) := by
  rw [farLine, rowBasis, map_mul, ofInt_fricke, ← mul_assoc, mk_fricke_heckeMatrix, inv_inv]
  exact (mul_dil_eq_iff p ..).2 (keeps_gen_eq_iff.2 (by simp [Lattices.turn, residue]))

theorem slopes_mod (f : Fin p → ℝ) : (slopes p fun y => f (residue p y)) = (∑ b, f b) / (p : ℕ) := by
  obtain ⟨n, e⟩ := dvd_iff_exists_eq_mul_left.1 (dvd_pow_self p.1 p.2.ne_zero)
  have := left_ne_zero_of_mul (e ▸ pow_ne_zero p.1 p.2.ne_zero)
  rw [slopes, Weight.map_apply, Weight.uniform_apply, e, ← finProdFinEquiv.sum_comp]
  simp [residue, Fintype.sum_prod_type, Nat.mod_eq_of_lt, mul_div_mul_left, this]

theorem abs_pointLaw_sub {f : Lattices.Lat × Lattices.Lat → ℝ} (m : Measurable f) (b : ∀ x, |f x| ≤ C) :
    |(pointLaw p fun z => f (farLine p z.1, z.1)) - edgeMean p f| ≤ 2 * C / ((p : ℕ) + 1) := by
  have i (j) : Integrable fun Λ => f (neighbourLattice₂ p Λ j, Λ) := Bdd.integrable ⟨C, fun _ => b _⟩ (Measurable.aestronglyMeasurable (by fun_prop))
  have : IsFiniteMeasure (edges p) := by unfold edges; infer_instance
  have e (Λ y) : (rowBasis Λ y : Lattices.Lat) = Λ := by rw [rowBasis, mk_mul_ofInt, mk_basis]
  change |(Weight.ofMeasure volume fun Λ => slopes p fun y => slopes p fun _ => f (farLine p (rowBasis Λ y), rowBasis Λ y)) - _| ≤ _
  simp only [Weight.const, Weight.IsMean.mass_eq, one_mul, farLine_rowBasis, e, fun Λ => slopes_mod p fun b => f (neighbourLattice₂ p Λ (some b), Λ)]
  have a := (integrable_finsetSum univ fun b _ => i (some b)).div_const (p : ℕ)
  rw [Weight.ofMeasure_apply a, edgeMean, ← integral_neighbour_comm₂ p (F := fun a b => f (a, b)) (Bdd.integrable ⟨C, b⟩ m.aestronglyMeasurable), ← integral_div,
    ← integral_sub a ((integrable_finsetSum _ fun j _ => i j).div_const _)]
  refine (norm_integral_le_of_norm_le_const (G := ℝ) (C := 2 * C / ((p : ℕ) + 1)) (.of_forall fun Λ => ?_)).trans (by simp)
  have o := p.2.pos
  have u := (slopes p).abs_le_const fun y => b (neighbourLattice₂ p Λ (some (residue p y)), Λ)
  rw [slopes_mod p fun b => f (neighbourLattice₂ p Λ (some b), Λ)] at u
  rw [Fintype.sum_option, show ∀ s t : ℝ, s / (p : ℕ) - (t + s) / ((p : ℕ) + 1) = (s / (p : ℕ) - t) / ((p : ℕ) + 1) by intros; field, norm_div,
    Real.norm_of_nonneg (r := _ + 1) (by positivity), Real.norm_eq_abs]
  grw [abs_sub, u, b, two_mul]

theorem slopes_prob_le {c : ℕ → Qbar} (h : Set.InjOn c (.Iio (p.1 ^ p.1))) (T : Finset Qbar) : (slopes p).prob {x | c x ∈ T} ≤ #T / (p : ℕ) ^ 2 := by
  classical
  have := p.2.pos
  rw [slopes, Weight.prob_map, Weight.uniform, Set.preimage_ofPred_eq, Weight.prob_ofFinset, sum_const, nsmul_eq_mul, Fintype.card_fin, ← div_eq_mul_inv]
  gcongr ?_ / ?_
  · exact Nat.cast_le.2 (card_le_card_of_injOn (c ·.1) (fun _ m => (mem_filter.1 m).2) fun i _ j _ e => Fin.ext (h i.2 j.2 e))
  · exact_mod_cast Nat.pow_le_pow_right p.2.pos p.2.two_le

theorem pointLaw_prob_le {s} (h : ∀ Λ y, (slopes p).prob {x | crossing p Λ y x ∈ s} ≤ γ) : (pointLaw p).prob s ≤ γ :=
  show (Weight.ofMeasure volume fun Λ => slopes p fun y => (slopes p).prob {x | crossing p Λ y x ∈ s}) ≤ γ from
    Weight.le_const _ fun Λ => (slopes p).le_const (h Λ)

theorem Invariant.exists_finset {X : Type*} {A : G → Qbar → X} (h : Invariant A) (B : G) (T : Finset Qbar) :
    ∃ U : Finset Qbar, #U ≤ #T + 1 ∧ ∀ z ∉ U, ∃ w ∉ T, A B z = A (basis B) w := by
  classical
  let g (i j) : Qbar := intEmb (coord B i j)
  have d : g 0 0 * g 1 1 - g 0 1 * g 1 0 ≠ 0 := by simp only [g, ← map_mul, ← map_sub, IntMat.det_eq]; simp [intEmb]
  refine ⟨insert (-g 1 1 / g 1 0) (T.image fun w => (g 1 1 * w - g 0 1) / (g 0 0 - g 1 0 * w)), by grw [card_insert_le, card_image_le], fun z n => ?_⟩
  simp only [Finset.mem_insert, mem_image, not_or] at n
  have ne : g 1 0 * z + g 1 1 ≠ 0 := by have := n.1; clear n; grind
  obtain ⟨w, e⟩ : ∃ w, (g 1 0 * z + g 1 1) * w = g 0 0 * z + g 0 1 := ⟨_, mul_div_cancel₀ _ ne⟩
  exact ⟨w, fun m => n.2 ⟨w, m, by clear n; grind⟩, by simpa using h (basis B) _ _ _ e⟩

theorem exists_finset_far {X : Type*} (A : G → Qbar → X) (g : G) (T : Finset Qbar) :
    ∃ U : Finset Qbar, #U ≤ #T + 1 ∧ ∀ z ∉ U, ∃ w ∉ T, onFar p A g z = A (g * hop p.leg⁻¹) w := by
  classical
  have d := det_farOmega p
  refine ⟨insert (farOmega p 0 0 / farOmega p 1 0) (T.image fun w => (ofLine p 1 w).2), by grw [card_insert_le, card_image_le], fun z n => ?_⟩
  simp only [Finset.mem_insert, mem_image, not_or] at n
  have ne : farOmega p 0 0 ≠ farOmega p 1 0 * z := by have := n.1; clear n; grind
  have s : farShift p z = 0 := by simp [farShift, ne]
  obtain ⟨c, o, a, b⟩ := farDir_spec p z
  rw [s, map_zero] at b
  exact ⟨farDir p z, fun m => n.2 ⟨_, m, by clear n m; dsimp only [ofLine]; grind⟩, by simp [onFar, farMat, s]⟩

theorem IsFormula.exists_regular {I : Type} {l : Filter I} {p : I → ℕ} {A : I → G → Qbar → L.Sub ι} (h : IsFormula W l p A)
    (t : ∀ B, Tendsto (fun i => Line.limitRk (A i B)) l (𝓝 r)) (o : 0 < γ) (C) :
    ∃ b : ℝ, ∀ᶠ i in l, ∀ B : G, altitude B ≤ C → ∃ T : Finset Qbar, #T ≤ b * p i + 1 ∧ ∀ z ∉ T, |rk (A i B z) - r| ≤ 3 * γ := by
  obtain ⟨s, n, rat⟩ := h.rational.exists
  obtain ⟨u, hu, u₁, u₂⟩ := ((gt_mem_nhds one_pos).and (ContinuousAt.eventually_lt (f := (n * √·)) (by fun_prop) (continuousAt_const (y := γ)) (by simpa))).exists_gt
  have : ∀ᶠ i in l, ∀ B ∈ {g | Lattices.size g ≤ C}, ∃ T : Finset Qbar, #T ≤ n * (s * p i / s⁻¹ / u ^ 2) ∧ ∀ z ∉ T, |rk (A i B z) - r| ≤ 3 * γ := by
    refine (isCompact_size_le C).induction_on (by simp) (fun _ _ s h => h.mono fun _ h B m => h B (s m))
      (fun _ _ a b => (a.and b).mono fun _ h B m => m.elim (h.1 B) (h.2 B)) fun B _ => ⟨_, nhdsWithin_le_nhds (h.eventually_dist B o), ?_⟩
    filter_upwards [rat, (t B).eventually (eventually_abs_sub_lt _ o)] with i rat t B' m
    refine ((rat B).exists_regular hu u₁.le).imp fun T => .imp_right fun k z n => ?_
    have := (k z n).2; have := (abs_rk_sub_le _ _).trans_lt (m i z)
    simp only [abs_le, abs_lt] at *; constructor <;> linarith
  refine ⟨n * (s / s⁻¹ / u ^ 2), (this.and h.basis).mono fun i h B c => ?_⟩
  obtain ⟨T, t, k⟩ := h.1 _ c
  obtain ⟨U, u, e⟩ := Invariant.exists_finset h.2 B T
  exact ⟨U, by grw [u]; push_cast; linear_combination t, fun z n => let ⟨w, n, e⟩ := e z n; e ▸ k w n⟩

end Rows

namespace Far
variable [Sheaves L] [Places L] (F : Far W)

theorem tendsto_inv : Tendsto (fun i => ((F.p i : ℕ) : ℝ)⁻¹) F.𝒰 (𝓝 0) := (tendsto_natCast_atTop_atTop.comp F.tendsto).inv_tendsto_atTop

theorem isRandomRow : F.IsRandomRow F.w fun z i => (z i).1 := fun f m C b =>
  (F.isLimit_w.tendsto (f := fun i z => f i (farLine (F.p i) z.1, z.1)) (fun _ => tendsto_ultrafilterLimitMean_of_le (.of_forall fun _ => b ..))
    ⟨C, fun _ => Weight.abs_le_const _ fun _ => b ..⟩).congr_dist <| squeeze_zero (fun _ => dist_nonneg) (fun i => abs_pointLaw_sub _ (m i) (b i))
      ((tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp F.tendsto)).const_div_atTop _)

theorem exists_altitude_le (o : 0 < γ) : ∃ C, F.w.prob {z | ¬∀ᶠ i in F.𝒰, altitude (farLine (F.p i) (z i).1) ≤ C} ≤ γ := by
  obtain ⟨C, h⟩ := exists_edgeMean_le o
  refine ⟨C, le_of_eq_of_le (F.w.congr fun z => (ultrafilterLimitMean_eq (tendsto_const_nhds.congr' ?_)).symm) (le_of_tendsto' (F.isRandomRow
    (fun _ x => if altitude x.1 ≤ C then 0 else 1) (fun _ => .ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)) 1 (by grind)) fun i =>
    (h (p := F.p i) (f := fun x => if altitude x.1 ≤ C then 0 else 1) le_rfl zero_le_one (by grind) (by simp +contextual)).trans_eq (by ring : _ = γ))⟩
  by_cases k : ∀ᶠ i in F.𝒰, altitude (farLine (F.p i) (z i).1) ≤ C
  · exact k.mono fun i l => by simp [k, l, -not_eventually]
  · exact (F.𝒰.eventually_not.2 k).mono fun i l => by simp [k, l, -not_eventually]

theorem ae_onRow : ∀ᶠ z in F.w.ae, ∀ᶠ i in F.𝒰, OnRow (F.p i) (z i).2 := by
  refine (F.isLimit_w.ae_iff (p := fun i z => OnRow (F.p i) z.2)).2 (squeeze_zero (by simp) (fun i => ?_) F.tendsto_inv)
  generalize F.p i = p
  refine pointLaw_prob_le p fun Λ y => ?_
  refine (Weight.prob_mono _ (t := {x | x % p = y % p}) fun x (n : ¬OnRow p (crossing p Λ y x).2) => Nat.modEq_iff_dvd.2 (by_contra fun k => 
    n ⟨1, auxMu * (y - x : ℤ), p.ideal.2.mul_notMem p.mu_notMem (by simpa [k] using p.intCast_mem_pow (k := 1) (j := y - x)), by simp [crossing]⟩)).trans ?_
  have := (slopes_mod p fun b => if b = residue p y then 1 else 0).le
  rw [sum_ite_eq'] at this; simpa [Weight.ite_const, residue] using this

def typicalPt : Filter F.Pt := F.w.ae ⊔ F.gauss.ae

theorem ae_add : (F.w + F.gauss).ae = F.typicalPt := Filter.ext fun _ => Weight.ae_add_iff ..

variable {F} in
@[simps] def Row.ofLaw [n : Nonempty α] (w : Weight Ω) [w.IsMean] (g : Ω → F.I → G) (c : Ω → α → F.I → Qbar)
    (h : ∀ a f, Bdd f → (w fun ω => f fun i => (g ω i, c ω a i)) = F.w f) : F.Row F.typicalPt Ω α :=
  have t (a) : Tendsto (fun ω i => (g ω i, c ω a i)) w.ae F.w.ae := fun s m => (h a (sᶜ.indicator _) (by fun_prop)).trans_le m
  { mean := w, basis := g, dir := c
    random f m C b := h n.some (fun z => ultrafilterLimitMean F.𝒰 fun i => f i (farLine (F.p i) (z i).1, (z i).1)) ⟨C, fun _ => Weight.abs_le_const _ fun _ => b ..⟩ ▸
      F.isRandomRow f m C b
    onRow a := (t a).eventually F.ae_onRow
    mem a := (t a).mono_right le_sup_left
    gauss s m := (h n.some (fun z => F.index.prob {k | F.gaussPt (fun i => (z i).1) k ∉ s}) (by fun_prop)).trans_le m.2 }

theorem tendsto_rk_valueOf {A : F.I → G → Qbar → L.Sub ι} (h : IsFormula W F.𝒰 (F.p ·) A) (t : ∀ B, Tendsto (fun i => Line.limitRk (A i B)) F.𝒰 (𝓝 r)) :
    Tendsto (fun z => rk (F.valueOf A z)) F.typicalPt (𝓝 r) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun γ o => ?_
  let good (i) (z : G × Qbar) := |rk (onFar (F.p i) (A i) z.1 z.2) - r| ≤ 3 * (γ / 3)
  suffices ∀ᶠ z in F.typicalPt, ∀ᶠ i in F.𝒰, good i (z i) from this.mono fun z k =>
    have := h.hasLim (fun i => (z i).1 * farMat (F.p i) (z i).2) fun i => farDir (F.p i) (z i).2
    (le_of_tendsto ((F.limit.tendsto_rk _).sub_const r).abs k).trans_eq (by ring)
  have few (C) {η} (e : 0 < η) : ∀ᶠ i in F.𝒰, ∀ g c, altitude (farLine (F.p i) g) ≤ C → Set.InjOn c (.Iio ((F.p i).1 ^ (F.p i).1)) →
      (slopes (F.p i)).prob {x | ¬good i (g, c x)} ≤ η := by
    obtain ⟨b, h⟩ := h.exists_regular t (div_pos o three_pos) C
    filter_upwards [h, (((F.tendsto_inv.const_mul 2).const_add b).mul F.tendsto_inv).eventually_le_const (u := η) (by simpa)] with i h l g c a inj
    obtain ⟨T, t, h⟩ := h _ a
    obtain ⟨U, u, k⟩ := exists_finset_far (F.p i) (A i) g T
    refine ((Weight.prob_mono _ fun x => not_imp_comm.1 fun n => let ⟨w, n, e⟩ := k (c x) n; (e ▸ h w n : |_| ≤ _)).trans (slopes_prob_le _ inj U)).trans ?_
    have := (F.p i).2.pos
    grw [u]; push_cast; grw [t, ← l]; field_simp; linarith
  refine eventually_sup.2 ⟨?_, ?_⟩ <;> refine le_of_forall_pos_le_add (α := ℝ) fun η e => ?_
  · obtain ⟨C, c⟩ := F.exists_altitude_le (half_pos e)
    have k := le_of_tendsto (F.isLimit_w.tendsto_prob fun i z => altitude (farLine (F.p i) z.1) ≤ C ∧ ¬good i z) (b := η / 2) <|
      (few C (half_pos e)).mono fun i h => by
        refine pointLaw_prob_le _ fun Λ y => ?_
        by_cases a : altitude (farLine (F.p i) (rowBasis Λ y)) ≤ C
        · exact (Weight.prob_mono _ fun _ => And.right).trans (h _ (fun x => intEmb (F.p i).gen / (intEmb auxMu * (y - x))) a fun x _ x' _ => by simp [div_eq_mul_inv, intEmb])
        · simpa [crossing, a] using (half_pos e).le
    refine (Weight.prob_mono _ fun z n => or_iff_not_imp_left.2 fun a => (not_not.1 a).and (F.𝒰.eventually_not.2 n)).trans
      (((F.w.prob_union_le ..).trans (add_le_add c k)).trans (by simp))
  obtain ⟨C, c⟩ := F.exists_altitude_le e
  change (F.w fun z => F.index.prob {k | ¬∀ᶠ i in F.𝒰, good i (F.gaussPt (fun i => (z i).1) k i)}) ≤ _
  refine (F.w.le_add_prob {z | ¬∀ᶠ i in F.𝒰, altitude (farLine (F.p i) (z i).1) ≤ C} (g := fun _ => 0) (c := 1) (fun z a => ?_) (by simp)).trans (by rw [mul_one]; exact add_le_add (by simp) c)
  refine (Weight.ae_ulim_iff_tendsto_prob_zero (fun i => slopes (F.p i)) (p := fun i x => good i (F.gaussPt (fun i => (z i).1) (fun _ => x) i))).2
    (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun η e => ?_)
  filter_upwards [few C e, not_not.1 a] with i h a
  simpa [abs_of_nonneg] using! h (F.gaussPt (fun i => (z i).1) 0 i).1 (gaussAt (F.p i) (z i).1 · |>.2) (by simpa [gaussPt] using a)
    fun x (u : x < _) y (v : y < _) e => (gaussRoot_spec _).pow_inj (Nat.lt_succ_of_lt u) (Nat.lt_succ_of_lt v) <|
      have k := onFar_gaussAt (F.p i) (fun _ z => z) (z i).1
      (k x).symm.trans ((congrArg (farDir _) e).trans (k y))

end Far
end RankTwoForms.Points

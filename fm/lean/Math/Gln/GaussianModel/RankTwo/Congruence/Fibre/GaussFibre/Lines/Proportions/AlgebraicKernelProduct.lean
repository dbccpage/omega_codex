import Gln.GaussianModel.RankTwo.Points.Rows.Algebraic
import Gln.GaussianModel.RankTwo.Points.Rows.Bezout

noncomputable section
namespace RankTwoForms.Congruence.Fibre.Lines
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Finset Points Points.Rows Lattices MeasureTheory
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} {S T : Set Site} {σ σ' d d' δ t : ℝ}

theorem ae_rk_le {A : F.I → G → Qbar → L.Sub Unit} (h : IsFormula W F.𝒰 (F.p ·) A) {B} {l : F.I → Lattices.Lat} (low : ∀ᶠ i in F.𝒰, Line.limitRk (A i B) ≤ t)
    (m : ∀ᶠ i in F.𝒰, ∃ C : G, (∀ z, dist (A i C z) (A i B z) < δ) ∧ C = l i) (o : 0 < δ) :
    ∀ᶠ k in F.index.ae, ∀ᶠ i in F.𝒰, rk (A i (basis (l i)) (gaussRoot (F.p i) ^ k i)) ≤ t + 2 * δ := by
  obtain ⟨s, n, rat⟩ := h.rational.exists
  obtain ⟨u, hu, u₁, u₂⟩ := ((gt_mem_nhds one_pos).and (ContinuousAt.eventually_lt (f := (n * √·)) (by fun_prop) (continuousAt_const (y := δ)) (by simpa))).exists_gt
  refine (Weight.ae_ulim_iff_tendsto_prob_zero (fun i => Points.slopes (F.p i)) (p := fun i x => rk (A i (basis (l i)) (gaussRoot (F.p i) ^ x)) ≤ t + 2 * δ)).2 ?_
  refine squeeze_zero' (by simp) ?_ (by simpa only [mul_zero] using (F.tendsto_inv.const_add (n * (s / s⁻¹ / u ^ 2))).mul F.tendsto_inv)
  filter_upwards [m, low, rat, h.basis] with i ⟨C, near, e⟩ low rat inv
  obtain ⟨T, few, reg⟩ := (rat B).exists_regular hu u₁.le
  have same : (basis C * C⁻¹ * basis C : G) = (C : Lattices.Lat) := by
    rw [← smul_eq_mul (_ * _), ← MulAction.Quotient.smul_coe, mk_basis]; simp
  obtain ⟨T', few', k⟩ := Invariant.exists_finset (A := fun g => A i (C * (basis C)⁻¹ * g)) (fun g γ _ _ e => by simpa [mul_assoc] using inv (C * (basis C)⁻¹ * g) γ _ _ e)
    (basis C * C⁻¹ * basis C) T
  refine ((Weight.prob_mono _ fun x => not_imp_comm.1 fun n : gaussRoot (F.p i) ^ x ∉ T' => ?_).trans (slopes_prob_le (c := (gaussRoot (F.p i) ^ ·)) _
    (fun x (u : x < _) y (v : y < _) => (gaussRoot_spec _).pow_inj (Nat.lt_succ_of_lt u) (Nat.lt_succ_of_lt v)) T')).trans ?_
  · obtain ⟨w, n, k⟩ := k _ n
    rw [same] at k; simp [mul_assoc] at k; rw [← e, k]
    linarith [le_of_abs_le (reg w n).2, le_of_abs_le (abs_rk_sub_le (A i C w) (A i B w)), near w]
  have := (F.p i).2.pos
  grw [few']; push_cast; grw [few]; field_simp; rfl

theorem prob_pos {V : Set Lattices.Lat} (o : IsOpen V) (n : V.Nonempty) : 0 < F.w.prob {z | ∀ᶠ i in F.𝒰, farLine (F.p i) (z i).1 ∈ V} := by
  have law := F.isRandomRow (fun _ x => V.indicator (fun _ => 1) x.1) (fun _ => (measurable_const.indicator o.measurableSet).comp measurable_fst) 1
    fun _ x => by by_cases m : x.1 ∈ V <;> simp [m]
  simp only [sum_const, card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul, integral_const_mul, integral_indicator_const _ o.measurableSet, Nat.cast_succ,
    mul_div_cancel_left₀ _ (Nat.cast_add_one_ne_zero (R := ℝ) _), smul_eq_mul, mul_one, tendsto_const_nhds_iff] at law
  refine (ENNReal.toReal_pos (o.measure_ne_zero volume n) (by simp)).trans_eq (law.trans (F.w.congr fun z => ultrafilterLimitMean_eq (tendsto_const_nhds.congr' ?_)))
  by_cases k : ∀ᶠ i in F.𝒰, farLine (F.p i) (z i).1 ∈ V
  · exact k.mono fun i l => by simp [k, l]
  · exact (F.𝒰.eventually_not.2 k).mono fun i l => by simp [k, l, -not_eventually]

theorem exists_frequently {P Q : Type} {w : Weight P} {v : Weight Q} [v.IsMean] {p : P × Q → Prop} {s} (h : ∀ᶠ z in (w.prod v).ae, p z) (o : 0 < w.prob s) :
    ∃ z ∈ s, ∃ᶠ k in v.ae, p (z, k) := by
  by_contra! k
  have := w.markov (s := s) (f := fun z => v.prob {k | ¬p (z, k)}) (by simp) (fun z m => ((v.ae_iff_prob.1 (k z m)).trans Weight.IsMean.mass_eq).ge)
    ⟨1, by simp [abs_of_nonneg]⟩
  rw [mul_one] at this; exact o.not_ge (this.trans h)

theorem le_limitRk {A : F.I → G → Qbar → L.Sub Unit} (h : IsFormula W F.𝒰 (F.p ·) A) (r : ∀ᶠ z in F.gauss.ae, t ≤ rk (F.valueOf A z)) (B) (o : 0 < δ) :
    ∀ᶠ i in F.𝒰, t - 3 * δ < Line.limitRk (A i B) := by
  by_contra low; rw [← Ultrafilter.eventually_not] at low
  obtain ⟨U, near, op, mem⟩ := eventually_nhds_iff.1 (h.eventually_dist B o)
  rw [Far.gauss, Weight.ae_map, eventually_map] at r
  obtain ⟨z, m, k⟩ := exists_frequently r (prob_pos (F := F) (V := (↑) '' U) (QuotientGroup.isOpenMap_coe _ op) ⟨_, B, mem, rfl⟩)
  apply k; dsimp only; rw [Set.mem_ofPred] at m
  refine (ae_rk_le (t := t - 3 * δ) (B := B) (l := fun i => farLine (F.p i) (z i).1) h (low.mono fun _ => not_lt.1) ?_ o).mono fun k le => ?_
  · filter_upwards [m] with i ⟨C, m, e⟩ using ⟨C, near C m i, e⟩
  have := h.hasLim (fun i => basis (farLine (F.p i) (z i).1)) fun i => gaussRoot (F.p i) ^ k i
  rw [Far.valueOf_gaussPt, not_le]; exact (le_of_tendsto (F.limit.tendsto_rk _) le).trans_lt (by linarith)

variable {A B : F.Pt → F.K.Sub Unit} [HasLim A] [HasLim B]

theorem exists_formula (h : F.Algebraic F.typicalPt A d) (r : ∀ᶠ z in F.typicalPt, rk (A z) = 1 - σ) (c : T.Countable) (off : ∀ z, On Tᶜ (A z)) (o : 0 < δ) :
    ∃ E, IsFormula W F.𝒰 (F.p ·) E ∧ (∀ i B z, On Tᶜ (E i B z)) ∧ (∀ᶠ z in F.typicalPt, dist (A z) (F.valueOf E z) ≤ δ) ∧ ∀ B, ∀ᶠ i in F.𝒰, ∀ᶠ ζ : ℕ in atTop,
      ∃ X, Bdl X ∧ (∀ S, On S (E i B ζ) → On S X) ∧ dist X (E i B ζ) ≤ δ ∧ 1 - rk X ≤ σ + 5 * δ ∧ ht X ≤ (d + δ) * ((F.p i : ℕ) * Real.log ζ) := by
  have z := h.nonneg
  obtain ⟨E, e, tilt, near⟩ := h ((d + δ) / δ) (by positivity) δ o
  obtain ⟨⟨S, s, -, a⟩, U, u, on⟩ := And.intro (exists_common_sites ⊤ A) e.on
  obtain ⟨g, fix, away⟩ := exists_perm_disjoint (s.mono (Set.sdiff_subset (t := T))) u c Set.disjoint_sdiff_right
  have := e.hasLim
  replace near : ∀ᶠ z in F.typicalPt, dist (A z) (F.valueOf (fun i B z => perm g (E i B z)) z) ≤ δ := near.mono fun z n => by
    rw [← On.fixed (X := A z) (S := S \ T) (by sites) fix]; simpa [Far.valueOf] using n
  refine ⟨_, e.perm g, fun _ _ _ => On.compl (On.image (on ..) g) away, near, fun B => ?_⟩
  filter_upwards [tilt.perm g B, (e.perm g).rational.exists.choose_spec.choose_spec, le_limitRk (t := 1 - σ - δ) (e.perm g)
    ((eventually_sup.1 (near.and r)).2.mono fun z h => by linarith [le_of_abs_le ((abs_rk_sub_le ..).trans h.1), h.2]) B o] with i tilt rat low
  filter_upwards [tilt, (rat B).tendsto.eventually_const_le low, eventually_gt_atTop 1] with ζ tilt low big
  have p := mul_pos (Nat.cast_pos.2 (F.p i).2.pos) (Real.log_pos (Nat.one_lt_cast.2 big))
  generalize (F.p i : ℕ) * Real.log ζ = v at *
  obtain ⟨X, x, on, eq⟩ := exists_tiltHt' (Λ := (d + δ) / δ * v) (by positivity) (perm g (E i B ζ))
  rw [← eq] at tilt
  have le : dist X (perm g (E i B ζ)) ≤ δ := by have := le_of_add_le_of_nonneg_right tilt (ht_nonneg x); field_simp at this; exact this
  exact ⟨X, x, on, le, by linarith [neg_le_of_abs_le ((abs_rk_sub_le ..).trans le)], le_of_add_le_of_nonneg_left tilt (by positivity)⟩

theorem algebraic_sup (a : F.Algebraic F.typicalPt A d) (b : F.Algebraic F.typicalPt B d') (oa : ∀ z, On S (A z)) (ob : ∀ z, On Sᶜ (B z))
    (ra : ∀ᶠ z in F.typicalPt, rk (A z) = 1 - σ) (rb : ∀ᶠ z in F.typicalPt, rk (B z) = 1 - σ') :
    F.Algebraic F.typicalPt (fun z => A z ⊔ B z) (σ' * d + σ * d') := fun Λ p ε o => by
  obtain ⟨δ, pos, small, half⟩ := ((ContinuousAt.eventually_lt (x₀ := 0) (f := fun δ => (σ' + 5 * δ) * (d + δ) + (σ + 5 * δ) * (d' + δ) + Λ * (δ + δ)) (by fun_prop)
    (continuousAt_const (y := σ' * d + σ * d' + ε)) (by simpa)).and (gt_mem_nhds (half_pos o))).exists_gt
  obtain ⟨T, t, -, on⟩ := exists_common_sites ⊤ B
  obtain ⟨X, x, ox, nx, hx⟩ := exists_formula a ra (T := T \ S) (t.mono Set.sdiff_subset) (fun _ => by sites) pos
  obtain ⟨U, u, on'⟩ := x.on
  obtain ⟨Y, y, oy, ny, hy⟩ := exists_formula b rb (T := U \ (T \ S)) (u.mono Set.sdiff_subset) (fun _ => by sites) pos
  replace ox (i B z) : On (U \ (T \ S)) (X i B z) := by sites
  obtain ⟨⟨V, v, oV⟩, ⟨C, c⟩, C', c'⟩ := And.intro y.on (And.intro x.holder y.holder)
  refine ⟨fun i B z => X i B z ⊔ Y i B z, ⟨⟨_, u.union v, fun _ _ _ => Class.sup _ (On.inl (on' ..)) (On.inr (oV ..))⟩,
    ⟨C + C', fun _ _ _ _ => by grw [dist_sup_sup, c, c', add_mul]⟩, (x.basis.and y.basis).mono fun _ h _ _ _ _ e => congrArg₂ _ (h.1 _ _ _ _ e) (h.2 _ _ _ _ e),
    (x.rational.and y.rational).mono fun _ ⟨⟨_, h⟩, _, k⟩ => ⟨_, (h.and k).mono fun _ h B => (h.1 B).sup (h.2 B)⟩⟩, fun B => ?_, (nx.and ny).mono fun z h => ?_⟩
  · filter_upwards [hx B, hy B] with i hx hy
    filter_upwards [hx, hy] with ζ ⟨X, x, on, dx, rx, hx⟩ ⟨Y, y, on', dy, ry, hy⟩
    have u : 0 ≤ (F.p i : ℕ) * Real.log ζ := by positivity
    have k {X Y : L.Sub Unit} {a b} (x : Bdl X) (r : 1 - rk Y ≤ a) (h : ht X ≤ b) := mul_le_mul r h (ht_nonneg x) (le_trans (by simpa using rk_mono (le_top (a := Y))) r)
    grw [tiltHt_le (mul_nonneg p.le u) (Class.sup _ x y), Indep.ht_sup ⟨_, on _ (ox ..), on' _ (oy ..)⟩ x y, dist_sup_sup, dx, dy, k x ry hx, k y rx hy]
    linear_combination (F.p i : ℕ) * Real.log ζ * small.le
  have := x.hasLim; have := y.hasLim
  rw [show F.valueOf (fun i B z => X i B z ⊔ Y i B z) z = F.valueOf X z ⊔ F.valueOf Y z by
    simpa only [pow_unit] using! F.limit.lim_sup_pow disjoint_compl_right (.of_forall fun i => ox i _ (farDir (F.p i) (z i).2)) (.of_forall fun i => oy i _ (farDir (F.p i) (z i).2))]
  grw [dist_sup_sup]; linarith [h.1, h.2]

theorem algebraic_of_plain {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W} {R : S.Realises Y} {f s} (h : sampledSystem₂ ⊤ A = (F.sample R f).plain s) :
    F.Algebraic F.typicalPt A ((1 / 2) ^ s.card * Member.degree s 0) ∧ ∀ z, rk (A z) = 1 - (1 / 2) ^ s.card := by
  have a := F.algebraic_plain F.typicalPt R f s; rw [← h] at a
  refine ⟨by simpa only [top_inf_eq] using Far.algebraic_samp_kernel_iff.1 a, fun z => ?_⟩
  have r : (sampledSystem₂ ⊤ A).rank z = (1 / 2) ^ s.card := h ▸ Sample.rank_plain (F.sample R f) ..
  rw [← r]; simp [exc]

end RankTwoForms.Congruence.Fibre.Lines

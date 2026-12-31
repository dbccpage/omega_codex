import Gln.GaussianModel.SteinbergRankThree.Coordinates.SpecialPoints.Boxes
import Gln.GaussianModel.SteinbergRankThree.Coordinates.SpecialPoints.SmallChangeOfVariables
import Gln.GaussianModel.SteinbergRankThree.Coordinates.SpecialPoints.Frames
import Gln.GaussianModel.SteinbergRankThree.Coordinates.SpecialPoints.Product
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.Inequalities

noncomputable section

namespace SteinbergRankThree.Coordinates.Cube
open Filter Topology GaussianFoundations Maass Maass.Adic
open scoped Matrix

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] {𝔉 : Type} [Field 𝔉] [NumberField 𝔉] {v : Ideles.Place 𝔉}
  {Q : Line.Embedding v F} {z : Fin 3 → F} {σ : Scale} {m : σ → ℕ} {w w' ε : ℝ} {A : (Fin 3 → Away v) → ℝ} {f f' : σ → Pol F} {x : ∀ i, Idx m w i → F}

variable (Q m) in
def Vanish (A : (Fin 3 → Away v) → ℝ) (f : σ → Pol F) : Prop := ∀ C : ℝ, ∀ᶠ i in σ.𝒰, ∀ c : Fin 3 → 𝔉, (∀ j, c j ∈ Line.disc v (m i)) →
  ∀ n : Fin 3 →₀ ℕ, n.degree < A (fun j => Line.addr v (c j)) * σ.N i → ‖(shifted (fun j => Q.pos (c j)) (f i)).coeff n‖ ≤ Real.exp (C * σ.N i)

theorem triple_mulVec (B : Fin 3 → Line.Div v) (i x p) : (triple (fun j => jets Q z m w (B j)) i *ᵥ x) p =
    (shifted (fun j => Q.pos (p j).1.1) (poly z i x)).coeff (Finsupp.equivFunOnFinite.symm fun j => (p j).1.2) := by
  simp only [poly, Fintype.linearCombination_apply, map_sum, map_smul, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [binom₃, ← pure₃, shifted_pure₃, coeff_pure₃, mul_comm]; rfl

theorem Vanish.kills (h : Vanish Q m A fun i => poly z i (x i)) {B} (f : Fits A B) : Kills (triple fun j => jets Q z m w (B j)) x :=
  fun C => (h C).mono fun i h p => by
    have k (j) := Line.of_orders_ne_zero (p j).2.ne_bot
    simp only [triple_mulVec]
    refine h _ (k · |>.1) _ ?_
    grw [← f _ (k · |>.2), Finsupp.degree_eq_sum, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_lt_sum_of_nonempty (by simp) fun j _ => (Nat.cast_lt.2 (p j).2).trans_le Line.orders_le

theorem exists_vanish (c : Continuous A) {C} (k : IsCompact C) (o : ∀ u ∉ C, A u ≤ 0) (p : 0 < ε) : ∃ s : Finset (Fin 3 → Line.Div v), (∀ B ∈ s, Fits A B) ∧
    ∀ x, (∀ B ∈ s, Kills (triple fun j => jets Q z m w (B j)) x) → Vanish Q m (A · - ε) fun i => poly z i (x i) := by
  obtain ⟨s, a, b⟩ := exists_boxes c k o p
  refine ⟨s, a, fun x h C => ?_⟩
  filter_upwards [s.eventually_all.2 fun B m => h B m C, (σ.tendsto_cast.const_mul_atTop p).eventually_ge_atTop 5] with i h l c d n e
  have q : (0 : ℝ) < σ.N i := mod_cast σ.N_pos i
  obtain ⟨B, m, b⟩ := b (fun j => Line.addr v (c j)) (fun j => n j / σ.N i) (fun _ => div_nonneg (by simp) q.le) (by
    rw [← Finset.sum_div, div_le_iff₀ q]; simpa [Finsupp.degree_eq_sum] using e.le)
  simpa [triple_mulVec] using h B m fun j => ⟨(c j, n j), by
    rw [Line.orders_of_mem (d j)]; refine Nat.le_floor ?_; grw [← b j, add_mul, div_mul_cancel₀ _ q.ne']; push_cast; linarith⟩

theorem Standard.exists_site (h : Standard Q z) {m : ℕ} {c : Fin 3 → 𝔉} (d : ∀ j, c j ∈ Line.disc v m) : ∃ a : matricesWithRowsInSubgroup m, site z a = fun j => Q.pos (c j) :=
  let ⟨a, e⟩ := (Set.ext_iff.1 (range_site (z := z)) fun j => Q.pos (c j)).2 fun _ _ => h.range_dot ▸ subset_closure ⟨_, rfl⟩
  ⟨⟨a, h.mem_matricesWithRowsInSubgroup.2 (e ▸ h.mem_discs.1 d)⟩, e⟩

variable [IsUltrametricDist F]

theorem Vanish.of_faint (k : Vanish Q m A f) (h : Standard Q z) (n : Faint z m fun i => f' i - f i) : Vanish Q m A f' := fun C => by
  filter_upwards [k C, n C] with i k n c d e l
  obtain ⟨a, s⟩ := h.exists_site d
  simpa [s] using (IsUltrametricDist.norm_add_le_max ..).trans (max_le (k c d e l) (n (a, e)))

theorem Standard.isCond (h : Standard Q z) (P : σ.Poly fun i => ℓ ^ m i) (A) : IsCond fun x : ∀ i, Idx m w i → F => Vanish Q m A fun i => poly z i (x i) := by
  refine (isCond_null_family (α := fun i => {p : (Fin 3 → 𝔉) × (Fin 3 →₀ ℕ) // (∀ j, p.1 j ∈ Line.disc v (m i)) ∧ p.2.degree < A (fun j => Line.addr v (p.1 j)) * σ.N i})
    (fun i p => MvPolynomial.lcoeff F p.1.2 ∘ₗ (shifted fun j => Q.pos (p.1.1 j)).toLinearMap ∘ₗ poly z i) fun x b => ?_).congr fun x _ => ?_
  · refine ((h.distorts.tame_poly P).2 b).imp fun C b => b.mono fun i b p => ?_
    obtain ⟨a, s⟩ := h.exists_site p.2.1
    simpa [s] using b (a, p.1.2)
  · exact forall_congr' fun C => eventually_congr (.of_forall fun i => ⟨fun h c d n l => h ⟨(c, n), d, l⟩, fun h p => h _ p.2.1 _ p.2.2⟩)

theorem Aligned.vanish_subst {e g Ψ} (a : Aligned Q z e g Ψ) (h : Standard Q z) (A : Addr → ℝ) :
    Vanish Q m (A ∘ Ψ) (fun i => subst g (f i)) ↔ Vanishes z m 0 A f := forall_congr' fun C => eventually_congr <| .of_forall fun i => by
  simp only [Subtype.forall, Prod.forall, jetsOf, Set.mem_ofPred, a.surjective.forall, a.mem_matricesWithRowsInSubgroup h, a.site, a.addr, add_zero, shifted_subst, and_imp]
  exact forall_congr' fun c => (imp_congr_right fun _ => coeff_subst_iff a.norm_eq a.isUnit fun n => (n : ℝ) < _).trans forall_comm

variable {K : Lin} [Tensor K] [Complete K] (𝒜 : Adic σ F K) {J : Type} [Fintype J]

variable (Q z m) in
def rationalCoordCount (w : ℝ) (A : J → (Fin 3 → Away v) → ℝ) (Y : J → K.Sub Unit) : ℝ :=
  w ^ 3 * portion 𝒜 (fun a (x : ∀ i, Idx m w i → F) => Vanish Q m (A a) fun i => poly z i (x i)) Y .univ

theorem Aligned.rationalCoordCount_sub_mem {e g Ψ} (a : Aligned Q z e g Ψ) (h : Standard Q z) (L : IsLevel m) (p : 0 < w) (l : w < w')
    (n : ∀ x : ∀ i, Idx m w i → F, Moderate x → Faint z m fun i => poly z i (polyInverse z m w' i (subst g (poly z i (x i)))) - subst g (poly z i (x i)))
    {A : J → Addr → ℝ} (t : ∀ a, IsThickness (A a)) (Y) :
    rationalCoordCount Q z m 𝒜 w' (A · ∘ Ψ) Y - count 𝒜 z w (.range fun a => ⟨0, A a, Y a⟩) ∈ Set.Icc 0 (w' ^ 3 - w ^ 3) := by
  rw [count_eq_portion 𝒜 h.indep L p (.range t), ← Set.image_univ, portion_image, Set.mem_Icc, sub_nonneg, sub_le_iff_le_add']
  let T (i) : (Idx m w i → F) →ₗ[F] _ := polyInverse z m w' i ∘ₗ (subst g).toLinearMap ∘ₗ poly z i
  have P := L.poly
  have b (x) (b : Moderate x) : Moderate fun i => T i (x i) :=
    h.distorts.moderate_polyInverse P (by simpa [tame_iff, a.size_subst h] using (h.distorts.tame_poly P).2 b) w'
  have k (A : Addr → ℝ) (x) (b : Moderate x) : Vanish Q m (A ∘ Ψ) (fun i => poly z i (T i (x i))) ↔ Vanishes z m 0 A fun i => poly z i (x i) :=
    .trans ⟨(·.of_faint h (by simpa [T, Faint, Pi.neg_def] using Null.neg (n x b))), (·.of_faint h (n x b))⟩ (a.vanish_subst h A)
  have s := hasSize_idx P p.le; have s' := hasSize_idx P (p.trans l).le
  refine ⟨portion_le_of_injective 𝒜 s s' Set.finite_univ (fun _ _ => Mark.isCond _ h.indep P) (fun _ _ => h.isCond P _) T b (fun x b o => ?_)
    fun a _ x b => (k _ x b).2, portion_le_of_reflects 𝒜 s s' Set.finite_univ (fun _ _ => Mark.isCond _ h.indep P) (fun _ _ => h.isCond P _) T b
    fun a _ x b => (k _ x b).1⟩
  exact (h.distorts.faint_poly P).1 (by simpa [T, faint_iff, a.size_subst h] using ((h.distorts.faint_poly P).2 o).sub (n x b))

variable [IsRich K] {𝒜} {C : Curve K (Line.Shift v) (Away v)} (h : Standard Q z) (line : Line.IsLine Q 𝒜 (m ·) C) (full : C.IsFull) (p : 0 < w)
include h line full p

theorem Standard.tally_le {T} (t : ∀ j, T j ∈ C.frames ∧ (T j).width = w) (d : Apart T) {A : J → Addr → ℝ} (c : ∀ a, IsThickness (A a))
    (Ψ : (Fin 3 → Away v) ≃ₜ Addr) {Y : J → K.Sub Unit} (o : ∀ a, On (support T)ᶜ (Y a)) (q : 0 < ε) :
    w ^ 3 * rk (cell T 0 ⊓ ⨅ a, ker T (A a ∘ Ψ) ⊔ Y a) / rk (cell T 0) ∈
      Set.Icc (rationalCoordCount Q z m 𝒜 w (A · ∘ Ψ) Y) (rationalCoordCount Q z m 𝒜 w (fun a => (A a · - ε) ∘ Ψ) Y) := by
  obtain ⟨R, r, s, o⟩ : ∃ R : Set Site, R.Countable ∧ Disjoint (support T) R ∧ ∀ a, On R (Y a) := by
    choose R l c e using o
    exact ⟨_, Set.countable_iUnion c, Set.subset_compl_iff_disjoint_left.1 (Set.iUnion_subset l), fun a => ⟨_, Set.subset_iUnion R a, c a, e a⟩⟩
  have P := (h.isLevel line.level).poly
  obtain ⟨U, u, d', s'⟩ := exists_apart (h.exists_frame line full p) ((countable_support T).union r)
  choose mem width S sites eq using u
  obtain ⟨S, sites, top, b⟩ := exists_chart 𝒜 d' sites (h.bounded_jets P) eq fun x C => .of_forall fun i ⟨_, l⟩ => by simp at l
  have e := rk_sol (fun j => C.isCopy (t j).1 (mem j) ((width j).trans (t j).2.symm)) d d' r s s' (A · ∘ Ψ) o
  have pos := Finset.prod_pos (s := .univ) fun j _ => (U j).unit_pos
  have k (A : J → _) : rationalCoordCount Q z m 𝒜 w A Y = rk (solve 𝒜 S (fun a x => Vanish Q m (A a) fun i => poly z i (x i)) Y .univ) / ∏ j, (U j).unit := by
    rw [rk_solve 𝒜 Set.finite_univ (fun _ _ => h.isCond P _) fun a _ => On.mono (o a) (sites ▸ (Set.disjoint_union_right.1 s').2.subset_compl_left),
      top, rk_cell_zero U d' p width, mul_assoc, mul_div_cancel_left₀ _ pos.ne', rationalCoordCount]
  rw [rk_cell_zero T d p (t · |>.2), mul_comm (w ^ 3), mul_div_mul_right _ _ (by positivity), ← e, k, k]
  simp only [solve, iInf_univ, top]
  constructor <;> refine div_le_div_of_nonneg_right (rk_mono (inf_le_inf_left _ (iInf_mono fun a => sup_le_sup_right ?_ _))) pos.le
  · exact le_iInf fun B => b B ▸ 𝒜.ker_mono S fun x _ k => k.kills B.2
  obtain ⟨c, _, k, l⟩ := c a
  obtain ⟨s, f, n⟩ := exists_vanish (Q := Q) (z := z) (m := m) (w := w) (c.comp Ψ.continuous) (Ψ.isCompact_preimage.2 k) (fun _ => l _) q
  refine le_trans ?_ (𝒜.ker_mono S fun x _ => n x)
  rw [𝒜.ker_all S fun B _ => isCond_kills (bounded_triple fun _ => h.bounded_jets P _), top]
  exact le_inf (ker_le ..) (Finset.le_inf fun B m => b B ▸ ker_le_box U (f B m))

theorem Standard.eventually_count (q : 0 < ε) : ∀ᶠ θ in 𝓝[>] 0, ∀ e g Ψ, Aligned Q z e g Ψ → (∀ i j, ‖(g - 1) i j‖ ≤ θ) →
    ∀ T, (∀ j, T j ∈ C.frames ∧ (T j).width = w) → Apart T → ∀ (J : Type) [Fintype J] (A : J → Addr → ℝ) (Y : J → K.Sub Unit),
      (∀ a, IsThickness (A a)) → (∀ a, On (support T)ᶜ (Y a)) →
        |w ^ 3 * rk (cell T 0 ⊓ ⨅ a, ker T (A a ∘ Ψ) ⊔ Y a) / rk (cell T 0) - count 𝒜 z w (.range fun a => ⟨0, A a, Y a⟩)| ≤ ε := by
  obtain ⟨w₀, l, p₀, s⟩ := ((eventually_gt_nhds p).and (ContinuousAt.eventually_lt (f := fun x => w ^ 3 - x ^ 3) (g := fun _ => ε) (by fun_prop)
    continuousAt_const (by simpa))).exists_lt
  have L := h.isLevel line.level
  filter_upwards [h.eventually_faint L l] with θ n e g Ψ a near T t d J _ A Y c o
  have k {A : J → _} (c) := a.rationalCoordCount_sub_mem 𝒜 h L p₀ l (n g near) (A := A) c Y
  have b {δ} (q : 0 < δ) := h.tally_le line full p t d c Ψ o q
  have x := count_sub_mem 𝒜 h.indep p₀ (.range (μ := fun a => ⟨0, A a, Y a⟩) c) l.le
  refine abs_le.2 ⟨by linarith [(k c).1, (b q).1, x.2], ?_⟩
  have := (continuous_count 𝒜 h.indep (w := fun _ : ℝ => w₀) (fun _ => p₀) continuous_const (fun a => (c a).family.sub continuous_abs abs_nonneg)
    (Y := fun a _ => Y a) (fun _ => continuous_const) fun _ => 0).tendsto 0
  simp only [abs_zero, sub_zero] at this
  grw [← sub_nonneg.1 x.1, sub_le_comm]
  refine ge_of_tendsto (this.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) (eventually_mem_nhdsWithin.mono fun δ q => ?_)
  linarith [(b (abs_pos.2 q)).2, (k fun a => (c a).sub_const (abs_nonneg δ)).2]

end SteinbergRankThree.Coordinates.Cube

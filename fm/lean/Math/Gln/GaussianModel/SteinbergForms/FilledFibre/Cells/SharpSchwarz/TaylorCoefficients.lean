import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.SharpSchwarz.RowApproximants
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.SharpSchwarz.TubeQuotientNorm

noncomputable section
namespace SteinbergForms.Filling.Cells
open GaussianFoundations Maass RankTwoForms ValuedField Filter Set Topology MeasureTheory MulOpposite SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergForms.Leaf.Potential (lg)
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop hiding power
open SteinbergRankThree.Half (Cl)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Local (p_pos p_rpow_pos p_rpow_le)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {P : CellParameters G} {S : Shape} {D : Discs S} {s : Leaf.Stage}
  {V : Set (Pt (m + 1))} {Z : Option (Eqn (m + 1)) → Pt (m + 1) → Cl} {k : ℕ} {W : Set G} {z : Pt (m + 1)} {b b₁ t t₀ : ℝ} {φ χ : L.Fun}

omit [SteinbergRankThree.Datum] in
theorem degree_pos (i : σ) : 0 < σ.N i := (σ.base_pos i).trans_le (σ.base_le i)

variable (L P D) in
theorem exists_selection (ν : Type) [Fintype ν] (p : 0 < S.thick) (o : 0 ≤ b) : ∃ (J : Type) (_ : Fintype J) (π : J → ∀ i, L.Idx i → ν × (Option (Eqn (m + 1)) →₀ ℕ)),
    (∀ j i u, height P D (π j i u).2 ≤ b * σ.N i) ∧ ∀ i x, height P D x.2 ≤ b * σ.N i → ∃ j u, π j i u = x := by
  classical
  obtain ⟨A, h⟩ := exists_lt_of_height (n := m + 1) P D p b
  have e (i) : L.Idx i ≃ (Option (Eqn (m + 1)) → Fin (σ.N i)) := Fintype.equivOfCardEq (by simp [L.card_idx, mul_add])
  refine ⟨ν × (Option (Eqn (m + 1)) → Fin A), inferInstance, fun j i u =>
    let J := Finsupp.equivFunOnFinite.symm fun a => σ.N i * j.2 a + e i u a; (j.1, if height P D J ≤ b * σ.N i then J else 0), fun j i u => ?_, fun i x l =>
    ⟨(x.1, fun a => ⟨x.2 a / σ.N i, (Nat.div_lt_iff_lt_mul (degree_pos i)).2 (h _ (degree_pos i) _ l a)⟩),
      (e i).symm fun a => ⟨_, Nat.mod_lt (x.2 a) (degree_pos i)⟩, by simp [Nat.div_add_mod, l]⟩⟩
  dsimp only; split; exacts [‹_›, by simp only [height, wt, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_zero, Finset.sum_const_zero]; positivity]

variable (σ) in
structure TaylorCoefficientTests (X : Split s V Z k) where
  d : Cl
  d_mem : ‖d‖ ∈ Ioc 0 1
  q : σ → (Pt (m + 1) → Cl) → X.JetIndex₂ → Cl
  test : TestOn s V q
  eq : ∀ᶠ i in σ.𝒰, ∀ f, s.Analytic V f → q i f = fun x => d * X.c x.1 x.2 f

variable (σ) in
theorem Split.nonempty_taylorTests (X : Split s V Z k) : Nonempty (TaylorCoefficientTests σ X) := by
  obtain ⟨κ, c⟩ := (tendsto_natCast_atTop_atTop.eventually (X.eventually_cauchy le_rfl)).exists
  obtain ⟨q, t, E⟩ := exists_test (σ := σ) (fun _ => (ofStage s V).toSubmodule) (fun _ f (x : X.JetIndex₂) => ℓ ^ κ * X.c x.1 x.2 f) (isWide_below s V 0) <|
    .of_forall fun i f (a : s.Analytic V f) => ⟨fun _ _ => by ext; simp [mul_add], fun _ _ => by ext; simp [mul_left_comm], fun x =>
      ⟨mul_mem (pow_mem (natCast_mem ..) _) (X.rational a ..), fun m => by
        simpa [← NNReal.coe_le_coe, Local.norm_p, wt, inv_mul_le_one₀ (pow_pos p_pos κ)] using c a (fun z i => val_iff.2 m z i.1) x.1 x.2⟩⟩
  exact ⟨_, ⟨norm_pos_iff.2 (by simp), mod_cast IsUltrametricDist.norm_natCast_le_one Cl (ℓ ^ κ)⟩, q, ⟨t, E.mono fun _ E => by simpa using E.2⟩, E.mono fun _ => And.left⟩

theorem eventually_le_rpow (c : ℝ) (p : 0 < t) : ∀ᶠ i in σ.𝒰, c ≤ (ℓ : ℝ) ^ (t * σ.N i) :=
  ((tendsto_rpow_atTop_of_base_gt_one _ ell_gt).comp ((tendsto_natCast_atTop_atTop.comp σ.tendsto_N).const_mul_atTop p)).eventually_ge_atTop c

theorem Split.exists_mon_le (X : Split s V Z k) (A : ℕ) : ∃ C : ℝ≥0, ∀ N > 0, ∀ x : X.JetIndex₂, (∀ a, x.2 a ≤ A * N) → ∀ z, ‖X.mon x z‖₊ ≤ C ^ N := by
  have bdd {f} (i : f ∈ s.polys (m + 1)) : ∀ᶠ C in atTop, ∀ z, ‖f z‖₊ ≤ C :=
    let ⟨C, k⟩ := (Stage.Analytic.of_polys (Y := univ) i).exists_le; (eventually_ge_atTop C).mono fun _ l z => (k z trivial).trans l
  obtain ⟨C, β, z, l⟩ := ((eventually_all.2 fun a => bdd (X.β_mem a)).and ((eventually_all.2 fun a => bdd (X.Z_mem a)).and (eventually_ge_atTop 1))).exists
  refine ⟨(∏ _ : Option (Eqn (m + 1)), C ^ A) * C, fun N p x h w => ?_⟩
  simp only [mon, power, Pi.mul_apply, Finset.prod_apply, Pi.pow_apply, nnnorm_mul, nnnorm_prod, nnnorm_pow, mul_pow, ← Finset.prod_pow, ← pow_mul]
  gcongr (∏ _, ?_) * ?_ with a
  exacts [(pow_le_pow_left' (z a w) _).trans (pow_le_pow_right₀ l (h a)), (β _ w).trans (le_self_pow₀ l p.ne')]

namespace TaylorCoefficientTests
variable {X : Split s V Z k} (τ : TaylorCoefficientTests σ X) {π : ∀ i, L.Idx i → X.JetIndex₂}

abbrev read (W : Set G) (π : ∀ i, L.Idx i → X.JetIndex₂) := L.cut s.2 W • L.read s fun i f u => τ.q i f (π i u)

variable (l : L.level ≤ s.2) (n : MeasurableSet W)
include l n

theorem isBoundedFunctional_read {T} (o : L.sites ⊆ T) : IsBoundedFunctional T W V (τ.read W π) := isTest_cut_smul_read (isTest_comp τ.test.1 _) X.fixes l n o (τ.test.le.mono fun _ h f l _ => h f l _)

private theorem span (X : Split s V Z k) {u} (a : χ.Analytic V) (h : Low χ W (depths V Z u) t) (p : t₀ < t) :
    L.only W χ ∈ L.span s fun i => ((⟨(ofStage s V).toAddSubmonoid, fun c _ m => (Stage.Analytic.const c.2.1).mul m⟩ : Submodule s.1.int _) ⊓
      below s.1 (depths V Z u) fun _ => pw t₀ ^ σ.N i : Submodule ..) :=
  Low.mem_inf ((Fun.le_only n).2 (by simpa)) (X.fixes_depths u) l p ((a.only n).mem_span X.fixes)

theorem cauchy {u} (p : 0 ≤ u) (a : χ.Analytic V) (h : Low χ W (depths V Z u) (t + b)) (o : ∀ i j, wt u (π i j).2 ≤ b * σ.N i) : Deep t (τ.read W π χ) :=
  deep_of_forall_lt fun t' lt => by
    obtain ⟨⟨κ, c⟩, t'', o₁, o₂⟩ := And.intro (X.eventually_cauchy p).exists (exists_between lt)
    refine (deep_iff_power.2 (norm_read_le (span l n X a h (add_lt_add_left o₂ b)) (isTest_comp τ.test.1 π) ?_)).of_eq (read_only n)
    filter_upwards [τ.eq, eventually_le_rpow ((ℓ : ℝ) ^ κ) (sub_pos.2 o₁)] with i e z f m _ x
    grw [negPower_pow, ← NNReal.coe_le_coe, power_coe, e f m.1, coe_nnnorm, norm_mul, τ.d_mem.2, one_mul, c m.1 (val_iff.2 m.2), p_rpow_le]
    linarith [o i x, p_rpow_le.1 z]

variable (B : Between P D V z Z)
include B

theorem deep_of_split (o : b ∈ Icc 0 P.depth) (low : ∀ i j, height P D (π i j).2 ≤ b * σ.N i) (near : φ.Near V fun _ => pw (t + b)) (a : χ.Analytic V)
    (x : Low χ W (S.tube z (5 * P.loss) S.wide) (t + 5 * P.loss)) (y : Low (φ - χ) W (S.tube z P.depth D.inner) (t + b)) : Deep t (τ.read W π φ) := by
  obtain ⟨⟨ψ, c, (e : Low ..)⟩, _, Θ, _, _⟩ := And.intro near (And.intro P.loss_pos (And.intro P.depth_pos o))
  refine ((((τ.isBoundedFunctional_read (π := π) l n .rfl).deep (e.of_le (subset_univ _) .rfl)).add (τ.cauchy l n (Shape.equationValuation_nonneg B.thick_pos Θ.le D.inner_pos D.inner_lt.le) (c.sub a)
    (by simpa using (y.of_le .rfl (B.inner _ le_rfl _ ⟨le_rfl, D.inner_lt.le⟩) le_rfl).sub (e.of_le (subset_univ _) (fun _ m => m.1) le_rfl)) low)).add
    (τ.cauchy (π := π) l n (Shape.equationValuation_nonneg B.thick_pos (by linarith) D.wide_pos le_rfl) a
      (x.of_le .rfl (B.inner _ (by linarith [B.loss_le]) _ ⟨D.inner_lt.le, le_rfl⟩) le_rfl) fun i j => ?_)).of_eq (by simp only [map_sub]; abel)
  obtain ⟨e, e₀, e₁, E⟩ := exists_degree P D B.thick_pos (π i j).2
  rw [(E _).1]; gcongr; exact le_of_mul_le_mul_left (by grw [e₁, low i j, o.2]) Θ

theorem exists_split (b₀ : 0 ≤ b) (le : t₀ ≤ t) (big : b + (t - t₀) ≤ b₁) (small : b₁ ≤ P.depth) (near : φ.Near V fun _ => pw (t + b)) (x : Low φ W V t₀)
    (H : ∀ π : ∀ i, L.Idx i → X.JetIndex₂, (∀ i j, height P D (π i j).2 ≤ b₁ * σ.N i) → Deep t (τ.read W π φ)) : ∃ χ : L.Fun, χ.Analytic univ ∧
      Low χ univ (S.tube z P.loss S.wide) (t - 12 * P.loss) ∧ Low (φ - χ) W (S.tube z P.depth D.inner) (t - 12 * P.loss + b) := by
  obtain ⟨⟨ψ, a, (e : Low ..)⟩, δ, _, κ, c⟩ := And.intro near (And.intro P.loss_pos (And.intro B.loss_le (X.eventually_cauchy le_rfl).exists))
  obtain ⟨J, _, π, low, onto⟩ := exists_selection L P D X.ν B.thick_pos (b := b₁) (by linarith)
  have := mem_span_reads (span (u := 0) l n X a (by simpa using (x.of_le .rfl (fun _ m => m.1) le_rfl).sub (e.of_le (V := depths V Z 0) (subset_univ _) fun _ m => m.1))
    (sub_lt_self t₀ δ)) (fun j => isTest_comp τ.test.1 (π j)) (SteinbergRankThree.OrdScalar.ellPow_inv t) (fun _ => inv_mem (SteinbergRankThree.ellPow_mem _ _ s.1)) fun j =>
      deep_zero_iff.1 (Deep.mul (s := -t) (by simp [Deep]) (((H _ (low j)).sub ((τ.isBoundedFunctional_read (π := π j) l n .rfl).deep (e.of_le (subset_univ _) .rfl))).of_eq
        (by simp [read_only n, mul_sub])))
  suffices L.only W ψ ∈ (L.span s fun i => {g | g ∈ s.polys _ ∧ Val (S.tube z P.loss S.wide) ((t - 12 * P.loss) * σ.N i) g}) ⊔
      L.span s fun i => {f | ∀ w ∈ S.tube z (P.depth - 4 * P.loss) D.inner, ‖f w‖₊ ≤ pw (t - 12 * P.loss + b) ^ σ.N i} by
    obtain ⟨χ, u, ω, v, E⟩ := AddSubgroup.mem_sup.1 this
    refine ⟨χ, ⟨s, span_mono (fun _ => .of_forall fun _ _ m _ _ => Stage.Analytic.of_polys m.1) u⟩,
      Fun.le_of_mem_span (span_mono (fun _ => .of_forall fun _ _ m _ _ => val_iff.1 m.2) u), ?_⟩
    replace v := (Fun.le_only (Z := univ) n).2 (Fun.le_of_mem_span v)
    rw [eq_sub_of_add_eq' E, map_sub, ← Module.End.mul_apply, ← only_inter n n, inter_self, ← map_sub, Fun.le_only n, univ_inter] at v
    simpa using (e.of_le (subset_univ W) fun w m => (B.outer (P.depth - P.loss) ⟨by linarith, by linarith⟩ _ ⟨le_rfl, D.inner_lt.le⟩ (by simpa using m)).1).add
      (Low.of_le (V := S.tube z P.depth D.inner) v .rfl (fun _ m => ⟨antitone_shell _ _ (div_le_div_of_nonneg_right (by linarith) B.thick_pos.le) m.1, m.2⟩) le_rfl)
  obtain ⟨A, deg⟩ := exists_lt_of_height (n := m + 1) P D B.thick_pos b
  obtain ⟨C, bdd⟩ := X.exists_mon_le A
  refine span_le_sup (fun _ => ⟨pw (t₀ - 2 * P.loss) * C, ?_⟩) this
  filter_upwards [τ.eq, eventually_le_rpow ((ℓ : ℝ) ^ κ) δ, eventually_le_rpow (ℓ / ‖τ.d‖) δ] with i eq z₁ z₂ f ⟨⟨(a : s.Analytic V f), v⟩, r⟩ _ _
  obtain ⟨F, mem⟩ := exists_low (n := m + 1) P D B.thick_pos (b * σ.N i)
  have N := (σ.N i).cast_nonneg (α := ℝ)
  replace c (j I) : ‖X.c j I f‖ ≤ (ℓ : ℝ) ^ (-((t₀ - 2 * P.loss) * σ.N i)) :=
    (c a (val_iff.2 v) j I).trans (p_rpow_le.2 (by linarith [p_rpow_le.1 z₁, show wt 0 I = 0 by simp [wt]]))
  have := B.val (t := (t - 12 * P.loss) * σ.N i) X.split (mem_ofLevel.2 ⟨_, a⟩) mem (fun j I => (c j I).trans (p_rpow_le.2 (by nlinarith))) (fun j I _ => by
    obtain o | o := le_total (height P D I) (b₁ * σ.N i); swap; · exact (c j I).trans (p_rpow_le.2 (by grw [← le_max_right]; nlinarith))
    obtain ⟨u, w, E⟩ := onto i (j, I) o
    replace r := NNReal.coe_le_coe.2 (r u w)
    simp only [eq f a, E, coe_nnnorm, norm_mul, norm_inv, NNReal.coe_one, inv_mul_le_one₀ (norm_pos_iff.2 (SteinbergRankThree.ellPow_ne_zero t i))] at r
    grw [(le_div_iff₀' τ.d_mem.1).2 r, (norm_ellPow_mem t i).2, mul_div_assoc, z₂, ← Real.rpow_add p_pos, p_rpow_le, ← le_max_left]; nlinarith) N (by gcongr; linarith)
  simp only [show ∑ a, ∑ J ∈ F, X.c a J f • (power Z J * X.β a) = X.trunc F f by rw [X.trunc_apply, Finset.sum_product]; rfl, ← add_mul] at this
  refine ⟨_, ⟨X.trunc_mem a F, this.1⟩, s.polynomials_le_functions (X.trunc_mem a F), fun w => ?_, val_iff.1 this.2⟩
  rw [X.trunc_apply, Finset.sum_apply, mul_pow]
  exact IsUltrametricDist.nnnorm_sum_le_of_forall_le fun x m => nnnorm_mul_le_of_le (by rw [negPower_pow, ← NNReal.coe_le_coe, power_coe]; exact c ..)
    (bdd _ (degree_pos i) x (fun a => (deg _ (degree_pos i) _ ((mem _).1 (Finset.mem_product.1 m).2) a).le) w)

end TaylorCoefficientTests
end SteinbergForms.Filling.Cells

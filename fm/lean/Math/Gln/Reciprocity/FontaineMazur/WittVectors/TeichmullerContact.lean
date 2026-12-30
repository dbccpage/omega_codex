import Gln.Reciprocity.FontaineMazur.WittVectors.TeichmullerSums
import Gln.GaussianModel.AbcAndZeta.Zeta.ApproximateHeightBound
import Gln.GaussianModel.AbcAndZeta.WittVanishing.DigitHeight.DivisorPairing

noncomputable section

open NumberField Function Discrete CatZeroCone EuclideanCone ModP DigitProfile Filter Topology
  Module LatticeBox FiltrationCone LocalFrame ResiduePoint ParabolicBundle LimitBundleFiltration
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Witt

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}

open scoped House

variable {P : ResiduePoint (𝓞 F)} {ν : ℝ≥0} {L : ℕ}

abbrev form (b : Fin L → 𝓞 F) (V V' : SampleSpace → ℤ) := diag F L V + (-b) • diag F L V'

variable (A) in
theorem red_form (hν : 0 < ν) {ε : ℝ≥0} (hε : ε ≠ 0) {b} (hb : b ∈ deep P ν L ε) {V V'}
    (hV : UniformMod one (P.p ^ L) V) (hV' : IsLocal V') : Full A P.p ν (form b V V') ∧
    P.red (stack A P.p ν (form b V V')) = P.red (stack A P.p ν (diag F L V)) := by
  have agree := (negligible A hν hε (T := (-b) • diag F L V') (hV'.comp fun n j => -b j * n) fun o => by
    convert zsmul_mem (neg_mem hb) (V' o) using 1
    funext j; simp [diag, mul_comm]).agree hV
  exact ⟨agree.left, agree.same.red_eq⟩

theorem composition (hν : 0 < ν) (B : LocalPairing A P) {ε : ℝ≥0} (hε : ε ≠ 0) {b b'}
    (hb : b ∈ deep P ν L ε) (hb' : b' ∈ deep P ν L ε) {V₀ V₁ V₂} (h₀ : UniformMod one (P.p ^ L) V₀)
    (h₁ : UniformMod one (P.p ^ L) V₁ (pair V₀ V₂)) (h₂ : IsLocal V₂) (δ δ' : ℝ≥0) :
    B.pair (stack A P.p ν (form b V₀ V₁)) (δ • stack A P.p ν (diag F L V₀)) +
      B.pair (stack A P.p ν (form b' V₁ V₂)) (δ' • stack A P.p ν (diag F L V₁)) ≤
    B.pair (stack A P.p ν (form (b * b') V₀ V₂)) ((δ + δ') • stack A P.p ν (diag F L V₀)) := by
  have on₀ := factorsThrough_pair_left V₀ V₂
  have on₂ := factorsThrough_pair_right V₀ V₂
  have apart := apart_stacks (A := A) hν (h₀.prodMk h₁ on₀)
  have f₀ := (stack_diag A hν h₀).1
  have f₁ := (stack_diag A hν h₁).1
  obtain ⟨full, reads⟩ := red_form A hν hε hb h₀ h₁.isLocal
  obtain ⟨full', reads'⟩ := red_form A hν hε hb' h₁.unconditional h₂
  obtain ⟨n, inv⟩ := exists_inverse A hν h₁
  have sum : form b V₀ V₁ + b • form b' V₁ V₂ = form (b * b') V₀ V₂ := by
    funext o j; simp [diag]; ring
  have on_Z : (form (b * b') V₀ V₂).FactorsThrough (pair V₀ V₂) := fun _ _ eq => by
    funext j; simp [diag, on₀ eq, on₂ eq]
  have on_Z₀ : (diag F L V₀).FactorsThrough (pair V₀ V₂) := fun _ _ eq => by
    funext j; simp [diag, on₀ eq]
  obtain ⟨full'', eq, first, second⟩ := inv.eliminate full full' reads' (reads ▸ apart) b (sum ▸ on_Z)
  rw [sum] at eq full''
  have splits := inv.splits full'' f₁ rfl on_Z
  have splits₀ := inv.splits f₀ f₁ rfl on_Z₀
  have both : stack A P.p ν (form b V₀ V₁) ∔ stack A P.p ν (diag F L V₁) =
      stack A P.p ν (diag F L V₀) ∔ stack A P.p ν (diag F L V₁) :=
    (translate f₀ f₁ (-b) ((P.inner_le_inner_red ..).trans apart)).2
  have kept : P.PreservesInner (stack A P.p ν (diag F L V₀)) (stack A P.p ν (diag F L V₁)) :=
    apart.trans (acute f₀ f₁)
  have norm : ‖stack A P.p ν (form b V₀ V₁)‖ ^ 2 = ‖stack A P.p ν (diag F L V₁)‖ ^ 2 :=
    full.norm_sq_eq.trans f₁.norm_sq_eq.symm
  have a₁ := acute full f₁
  have a₂ := acute full' f₀
  have a₃ := inv.acute (stack A P.p ν (diag F L V₀)) (FiltrationCone.dependsOnVar_digitPoint.mono on_Z₀)
  have a₄ := inv.acute (stack A P.p ν (form (b * b') V₀ V₂))
    (FiltrationCone.dependsOnVar_digitPoint.mono on_Z)
  generalize stack A P.p ν (diag F L V₀) = I₀, stack A P.p ν (diag F L V₁) = I₁,
    stack A P.p ν (form b V₀ V₁) = x, stack A P.p ν (form b' V₁ V₂) = x',
    stack A P.p ν (form (b * b') V₀ V₂) = x'' at *
  have kept' : P.PreservesInner I₀ (I₀ ∔ I₁) := by
    rw [PreservesInner, kept.red_coneAdd, inner_self_coneAdd, inner_self_coneAdd, P.norm_red,
      kept.inner_red_eq]
  have test : δ • I₀ ∔ δ' • (I₀ ∔ I₁) = (δ + δ') • I₀ ∔ δ' • I₁ := by
    rw [coneAdd_comm, coneAdd_comm I₀, smul_coneAdd, coneAdd_smul_coneAdd_smul, coneAdd_comm, add_comm]
  have one := B.le_pairing_coneAdd_right x ((kept'.symm.smul δ).symm.smul δ')
  rw [test, EuclideanCone.inner_smul_right, ← both, inner_self_coneAdd, norm] at one
  have two := B.le_pairing_coneAdd_right x' ((kept.smul δ').symm.smul (δ + δ'))
  rw [coneAdd_comm, EuclideanCone.inner_smul_right] at two
  have three := (inner_add_inner_le n ((δ + δ') • I₀) (δ' • I₁)).trans (B.inner_le_pairing ..)
  rw [EuclideanCone.inner_smul_right, EuclideanCone.inner_smul_right, inner_comm n, inner_comm n,
    (isOpposite_of_red inv.opposite).inner_eq_neg_norm_sq] at three
  have four := B.pairing_coneAdd (by simpa only [P.red_smul] using inv.opposite.smul δ')
    ((splits₀.smul (δ + δ')).smul_pair δ') (splits.smul_pair δ')
  rw [EuclideanCone.inner_smul_right, splits.symm.inner_eq_neg] at four
  have adds := B.pairing_add_le_pairing_coneAdd_left ((δ + δ') • I₀ ∔ δ' • I₁) first
  have adds' := B.pairing_add_le_pairing_coneAdd_left ((δ + δ') • I₀ ∔ δ' • I₁) second
  rw [← eq] at adds'
  linarith [mul_nonneg δ'.coe_nonneg a₁, mul_nonneg (δ + δ').coe_nonneg a₂,
    mul_nonneg (δ + δ').coe_nonneg a₃, mul_nonneg δ'.coe_nonneg a₄]

section Boxes

variable {p : ℕ}

variable (A ν) in
def graph (b : Fin L → 𝓞 F) (E E' : SampleSpace → Unit → ZMod (p ^ L)) : A :=
  stack A p ν (form b (boxRep one ∘ E) (boxRep one ∘ E'))

theorem pair_graph_congr (𝔭) (b : Fin L → 𝓞 F) (δ : ℝ≥0) {E E' G G' : SampleSpace → Unit → ZMod (p ^ L)}
    (hE : Uniform (pair E E')) (hG : Uniform (pair G G')) :
    (limitLatticePairing 𝔭).pair (graph A ν b E E') (δ • info A E) =
      (limitLatticePairing 𝔭).pair (graph A ν b G G') (δ • info A G) := by
  obtain ⟨g, eq⟩ := hE.exists_smul_eq hG
  obtain rfl : g • E = G := congrArg (Prod.fst ∘ ·) eq
  obtain rfl : g • E' = G' := congrArg (Prod.snd ∘ ·) eq
  rw [← limitLatticePairing_localPerm_smul 𝔭 g, smul_comm, smul_info g hE.fst.isLocal, graph,
    smul_digitPoint]
  rfl

variable (hν : 0 < ν) {E E' : SampleSpace → Unit → ZMod (P.p ^ L)}
include hν

theorem stack_box (hE : Uniform E) : stack A P.p ν (diag F L (boxRep one ∘ E)) = info A E :=
  (stack_diag A hν (uniformMod_boxRep one hE hE.isLocal.independent_unit)).2.trans
    ((isWindowSum P L hν).digitPoint_eq_info (C := integerSplittingHoms F) one hE)

theorem doubling (hE : Uniform (pair E E')) {s : 𝓞 F} (hs : 1 ≤ P.ideal.ord (s : F)) (δ : ℝ≥0) (m : ℕ) :
    2 ^ m * (limitLatticePairing P.ideal).pair (graph A ν (teich P.p L s) E E') (δ • info A E) ≤
      (limitLatticePairing P.ideal).pair (graph A ν (teich P.p L (s ^ 2 ^ m)) E E')
        ((2 ^ m * δ) • info A E) := by
  obtain ⟨G, hG, indep⟩ := hE.isLocal.exists_uniform_independent (α := Unit → ZMod (P.p ^ L))
  induction m with
  | zero => simp
  | succ m ih =>
    have mem : teich P.p L (s ^ 2 ^ m) ∈ deep P ν L ν := AddSubgroup.subset_closure ⟨_, fun _ => by
      have one : (1 : ℝ) ≤ P.ideal.ord ((s ^ 2 ^ m : 𝓞 F) : F) := by
        simpa using one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := m) one_le_two)
          (mod_cast hs : (1 : ℝ) ≤ P.ideal.ord (s : F))
      grw [← one, ← one_le_pow₀ (frob P Unit).one_lt_cast.le]
      simp, rfl⟩
    have step := composition (A := A) hν (localPairing P) hν.ne' mem mem
      (uniformMod_boxRep one hE.fst hE.fst.isLocal.independent_unit)
      ((uniformMod_boxRep one hG indep).mono dvd_rfl (.comp_left .rfl (Prod.map (boxRep one) (boxRep one))))
      (hE.snd.isLocal.comp (boxRep one)) (2 ^ m * δ) (2 ^ m * δ)
    rw [stack_box hν hE.fst, stack_box hν hG] at step
    have first := pair_graph_congr (A := A) (ν := ν) P.ideal (teich P.p L (s ^ 2 ^ m)) (2 ^ m * δ) hE
      (uniform_pair_iff.2 ⟨hE.fst, hG, indep.of_pair_left.symm⟩)
    have second := pair_graph_congr (A := A) (ν := ν) P.ideal (teich P.p L (s ^ 2 ^ m)) (2 ^ m * δ) hE
      (uniform_pair_iff.2 ⟨hG, hE.snd, indep.of_pair_right⟩)
    rw [show teich P.p L (s ^ 2 ^ (m + 1)) = teich P.p L (s ^ 2 ^ m) * teich P.p L (s ^ 2 ^ m) by
      funext j; simp only [teich, Pi.mul_apply]; ring,
      show 2 ^ (m + 1) * δ = 2 ^ m * δ + 2 ^ m * δ by ring]
    exact le_trans (le_of_eq (by ring)) ((add_le_add (ih.trans first.le) (ih.trans second.le)).trans step)

end Boxes

theorem exists_height (x : A) [hx : IsCentered x] {ε : ℝ} (hε : 0 < ε) : ∃ D, NearHeightLE ε x D := by
  classical
  obtain ⟨_, ⟨y, hy, rfl⟩, near⟩ := Metric.mem_closure_iff.1 hx.mem ε hε
  suffices ∃ D, HeightLE (y 1) D from this.imp fun D h => by
    simpa using h.of_dist_le (dist_comm x _ ▸ near.le)
  clear near
  induction hy with
  | ray u => exact ⟨0, fun Λ => by simpa using lipschitzHeight_ofConst_le _⟩
  | smul c _ ih => exact ⟨_, by simpa using ih.choose_spec.smul c⟩
  | @fibre ι _ ν s z off _ ih =>
    choose D hD using ih
    obtain ⟨γ, a, eq⟩ := exists_smul_integer_eq (ν.optionElim s off)
    let μ := ν.trans (MulAction.toPerm γ⁻¹).toEmbedding
    have integral (i) : μ i = .map (algebraMap (𝓞 F) F) (a i) := inv_smul_eq_iff.2 (eq i).symm
    have off' : ↑(a none : F) ∉ Set.range μ :=
      fun ⟨i, node⟩ => off ⟨i, (inv_smul_eq_iff.1 node).trans (eq none)⟩
    obtain ⟨N, hN⟩ := (Set.finite_range fun v => ‖a v‖₊).bddAbove
    have same : harderNarasimhanFibre ν (z · 1) s = harderNarasimhanFibre μ (z · 1) (a none : F) := by
      simp [harderNarasimhanFibre_mobius ν (z · 1) _ γ (ν' := μ) fun _ => smul_inv_smul .., eq]
    refine ⟨∑ v, D v + 4 * ((Fintype.card ι + 1) ^ 2 + 3) * Real.log (2 * (max N 1 : ℝ≥0)) *
      (∑ v, ‖z v 1‖) ^ 2, fun Λ => ?_⟩
    beta_reduce
    grw [same, lipschitzHeight_harderNarasimhanFibre_le integral off' (le_max_right N 1)
      (fun v => by cases v <;> exact le_max_of_le_left (hN ⟨_, rfl⟩)), Finset.sum_le_sum fun v _ => hD v Λ]
    simp

theorem pencil_height {V V' : SampleSpace → 𝓞 F} {l : ℝ≥0} {l' ε : ℝ} (hl : 0 < l)
    (full : A.HasFullNorm (fun _ => window 1 l l') (pairVec V V')) {K : ℕ} (hK : 0 < K) (hε : 0 < ε)
    (many : 2 * (l' * logMass (window 1 l l')) ≤ K * l * ε ^ 2) :
    ∃ D, ∀ (u : 𝓞 F) (N : ℝ≥0), K ≤ N → ‖u‖₊ ≤ N → NearHeightLE (ε + ε) (pt A (window 1 l l') (top V V' u))
      (D + 4 * ((K + 1) ^ 2 + 3) * K * l * logMass (window 1 l l') * Real.log (2 * N)) := by
  obtain ⟨Ω, degree, fibres, contacts⟩ := exists_pencil (NNReal.coe_pos.2 hl) full
  have inside := isSupportedIn_window 1 l l'
  have compact := inside.isCompactlySupported hl
  have val (i μ) := (isIndicator_window (n := 1) (lo := l) (hi := l') () i μ).resolve_left
  set w := window 1 l l'
  have fullSystems (u : 𝓞 F) : A.HasFullNorm (fun _ : Unit => w) fun o _ => top V V' u o := by
    simpa only [charted_top] using full_entry (full.randomTaylorCoeffs
      (P := linearPolynomialCoords Unit) (a := fun _ => w) (ϱ := 1) (by simp) u) (.inl ())
  have self := logInner_eq_logMass_of_eq_one_on_support val
  let x (u : 𝓞 F) := pt A w (top V V' u)
  have norm (u) : ‖x u‖ ^ 2 = logMass w := by simpa [profileInner, self] using (fullSystems u).norm_sq_eq
  have norms (u v) : ‖x u‖ = ‖x v‖ :=
    (sq_eq_sq₀ (EuclideanCone.norm_nonneg _) (EuclideanCone.norm_nonneg _)).1 (by rw [norm, norm])
  have mass : 0 ≤ logMass w := norm 0 ▸ sq_nonneg _
  have weight : lebesgueWeight w ≤ l' * logMass w := by
    rw [mul_comm, logMass, ← MeasureTheory.integral_mul_const]
    exact MeasureTheory.integral_mono compact.integrable_mul_abs (compact.integrable.mul_const _)
      (inside.mul_abs_le hl)
  choose D₀ hD₀ using fun i : Fin K => exists_height (x (i : ℕ)) hε
  obtain ⟨D, le⟩ := (Set.finite_range D₀).bddAbove
  have hD (i) := (hD₀ i).mono le_rfl (le ⟨i, rfl⟩)
  refine ⟨D, fun u N hN hu => ?_⟩
  have one_le : 1 ≤ N := le_trans (mod_cast hK) hN
  have log : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith [show (1 : ℝ) ≤ N from one_le])
  by_cases mem : ∃ i : Fin K, ((i : ℕ) : 𝓞 F) = u
  · obtain ⟨i, rfl⟩ := mem
    exact (hD i).mono (by linarith) (le_add_of_nonneg_right (by positivity))
  have apart : Injective fun i : Fin K => (((i : ℕ) : 𝓞 F) : OnePoint (𝓞 F)) :=
    OnePoint.coe_injective.comp (Nat.cast_injective.comp Fin.val_injective)
  have off : ↑(u : F) ∉ Set.range (markedPointEmbedding apart) :=
    fun ⟨i, eq⟩ => mem ⟨i, RingOfIntegers.coe_injective (Option.some_injective _ eq)⟩
  let z (i : Fin K) := l • x (i : ℕ)
  let h := harderNarasimhanFibre (markedPointEmbedding apart) z (u : F)
  have total : ∑ i, ‖z i‖ = K * l * ‖x u‖ := by
    simp [z, EuclideanCone.norm_smul, norms _ u, mul_assoc]
  have pos : (0 : ℝ) < K * l := by positivity
  have short : ‖h‖ ≤ K * l * ‖x u‖ := total ▸ (norm_fibre_le ..).trans (norm_harderNarasimhanFiltration₂_le ..)
  have sees : K * l * logMass w - lebesgueWeight w ≤ ⟪x u, h⟫ := by
    refine le_trans ?_ (((parabolicDegree_le_inner_harderNarasimhanFiltration₂ (markedPointEmbedding apart) z
      ⟨_, degree⟩).trans (inner_le_inner_fibre _ (fibre_eq_limitFibre _ (u : F)).symm)).trans_eq
      (by rw [fibres]; rfl))
    refine sub_le_sub (le_trans (by simp [logInner_smul_right, self, mul_assoc]) (Finset.sum_le_sum
      fun (i : Fin K) _ => contacts ((i : ℕ) : 𝓞 F) (z i) _ (compact.smul l)
        (absorbs_smul (fullSystems _).absorbsTranslation l) fun j μ ne => ?_)) degree.degree_le
    simpa [val j μ ne] using (inside ne).2.1.le
  refine NearHeightLE.of_dist_le (x := (K * l : ℝ≥0)⁻¹ • h) (fun Λ => ?_) ?_
  · have bound := lipschitzHeight_harderNarasimhanFibre_le (b := fun i : Fin K => ((i : ℕ) : 𝓞 F))
      (fun _ => rfl) off one_le (Option.rec hu fun i => le_trans (by
        exact (Nat.norm_cast_le (α := 𝓞 F) i).trans (by simp)) hN) z Λ
    grw [total, Finset.sum_le_sum fun i _ => (hD i).smul l Λ, mul_pow, norm] at bound
    rw [lipschitzHeight_smul]
    push_cast
    rw [inv_mul_le_iff₀ pos]
    refine bound.trans_eq ?_
    simp; ring
  · refine le_of_sq_le_sq ?_ hε.le
    have norm_le : ‖(K * l : ℝ≥0)⁻¹ • h‖ ^ 2 ≤ ‖x u‖ ^ 2 := pow_le_pow_left₀ (EuclideanCone.norm_nonneg _)
      (by rw [EuclideanCone.norm_smul]; push_cast; rwa [inv_mul_le_iff₀ pos]) 2
    have le_inner : logMass w - ε ^ 2 / 2 ≤ ⟪(K * l : ℝ≥0)⁻¹ • h, x u⟫ := by
      rw [inner_comm, EuclideanCone.inner_smul_right]; push_cast; rw [le_inv_mul_iff₀ pos]; linarith
    rw [dist_sq_eq]
    linarith [norm u]

theorem graph_height (hν : 0 < ν) {V V'} (joint : UniformMod (one.prod one) (P.p ^ L) (pair V V')) {K : ℕ}
    {ε : ℝ} (hK : 0 < K) (hε : 0 < ε) (many : 2 * (P.p * Real.log P.p) ≤ K * ε ^ 2) :
    ∃ D, ∀ (s : 𝓞 F) (H : ℝ≥0), 1 ≤ H → ‖s‖₊ ≤ H →
      NearHeightLE (2 * L * ε) (stack A P.p ν (form (teich P.p L s) V V'))
        (D + 4 * ((K + 1) ^ 2 + 3) * K * L * Real.log P.p * (P.p ^ (L - 1) * ν * Real.log H)) := by
  have p_pos := P.prime.out.pos
  have mass (j : ℕ) : logMass (window 1 (P.p ^ j * ν : ℝ≥0) (P.p * (P.p ^ j * ν))) = _ := logMass_win P hν j
  choose D hD using fun j : Fin L => pencil_height (l := P.p ^ (j : ℕ) * ν) (l' := P.p * (P.p ^ (j : ℕ) * ν))
    (by positivity) ((full_pair A hν joint).of_le fun _ => win_le_wins P.p j) hK hε (by
      rw [mass]; push_cast
      linear_combination (P.p ^ (j : ℕ) * ν : ℝ) * many)
  refine ⟨∑ j, (D j + 4 * ((K + 1) ^ 2 + 3) * K * (P.p ^ (j : ℕ) * ν) * Real.log P.p * Real.log (2 * K)),
    fun s H one_le hs => ?_⟩
  rw [stack, eq_sum_entries (full_form A hν joint _)]
  refine (NearHeightLE.coneSum fun j _ => hD j (-teich P.p L s j) (K * H ^ P.p ^ (L - 1 - j))
    (le_mul_of_one_le_right' (one_le_pow₀ one_le)) ?_).mono (by simp; linarith) ?_
  · grw [nnnorm_neg, teich, nnnorm_pow_le' _ (by positivity), hs]
    exact le_mul_of_one_le_left' (mod_cast hK)
  · rw [← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
    refine (Finset.sum_le_card_nsmul _ _ (4 * ((K + 1) ^ 2 + 3) * K * Real.log P.p *
      (P.p ^ (L - 1) * ν * Real.log H)) fun j _ => ?_).trans_eq (by simp; ring)
    have H_pos : 0 < H := one_pos.trans_le one_le
    rw [mass, ← pow_sub_mul_pow (P.p : ℝ) (show (j : ℕ) ≤ L - 1 by omega)]
    push_cast
    rw [← mul_assoc 2, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    linarith

variable (A) in
theorem contact {p : ℕ} (hp : p.Prime) (hν : 0 < ν) {E E' : SampleSpace → Unit → ZMod (p ^ L)}
    (hE : Uniform (pair E E')) {s : 𝓞 F} (small : ∀ 𝔭 ∈ primeSupport (p : 𝓞 F), 1 ≤ 𝔭.ord (s : F))
    {H : ℝ≥0} (one_le : 1 ≤ H) (hs : house (s : F) ≤ H) {K : ℕ} {ε : ℝ} (hK : 0 < K) (hε : 0 < ε)
    (many : 2 * (p * Real.log p) ≤ K * ε ^ 2) (δ : ℝ≥0) :
    (A.divisorPairing p).pair (graph A ν (teich p L s) E E') (δ • info A E) ≤
      δ * ‖info A E‖ * (4 * L * ε * Real.log p) +
      4 * ((K + 1) ^ 2 + 3) * K * L * Real.log p * (p ^ (L - 1) * ν * Real.log H) := by
  have doubles (m : ℕ) : 2 ^ m * (A.divisorPairing p).pair (graph A ν (teich p L s) E E') (δ • info A E) ≤
      (A.divisorPairing p).pair (graph A ν (teich p L (s ^ 2 ^ m)) E E') ((2 ^ m * δ) • info A E) := by
    have expand (y x : A) : (A.divisorPairing p).pair y x = ∑ 𝔭 ∈ primeSupport (p : 𝓞 F),
      𝔭.normalizedLogNorm * (limitLatticePairing 𝔭).pair y (𝔭.nnord p • x) := rfl
    rw [expand, expand, Finset.mul_sum]
    refine Finset.sum_le_sum fun 𝔭 mem => ?_
    obtain ⟨P, rfl⟩ : ∃ P : ResiduePoint (𝓞 F), P.ideal = 𝔭 := ⟨_, 𝔭.ideal_point⟩
    obtain rfl : P.p = p := by
      have zero : P.toResidue p = 0 := (P.ideal.one_le_ord_algebraMap_iff (K := F)
        (Nat.cast_ne_zero.2 hp.ne_zero)).1
        ((P.ideal.ord_algebraMap_nonneg _).lt_of_ne' (mem_primeSupport.1 mem))
      rwa [map_natCast, CharP.cast_eq_zero_iff _ P.p, Nat.prime_dvd_prime_iff_eq P.prime.out hp] at zero
    rw [mul_left_comm, smul_smul, smul_smul, mul_left_comm _ _ δ]
    exact mul_le_mul_of_nonneg_left (doubling hν hE (small _ mem) _ m) P.ideal.normalizedLogNorm_pos.le
  obtain ⟨𝔭, mem⟩ : (primeSupport (p : 𝓞 F)).Nonempty := Finset.nonempty_of_sum_ne_zero
    ((meanLogAbs_eq_sum (p : 𝓞 F)).symm.trans_ne (by
      simpa [-Real.log_eq_zero] using (Real.log_pos (Nat.one_lt_cast.2 hp.one_lt)).ne'))
  have ne : s ≠ 0 := by rintro rfl; simpa using small 𝔭 mem
  obtain ⟨P, rfl⟩ := ResiduePoint.exists_p_eq (F := F) hp
  have joint := (uniformMod_boxRep one hE.fst hE.independent).prodMk
    (uniformMod_boxRep one hE.snd hE.independent.symm) (.comp_left .rfl _)
  obtain ⟨D, height⟩ := graph_height (A := A) hν joint hK hε many
  have log : meanLogAbs ((P.p : 𝓞 F) : F) = Real.log P.p := by simp
  have obtuse {b : Fin L → 𝓞 F} (ne : ∀ j, b j ≠ 0) : ⟪graph A ν b E E', info A E⟫ ≤ 0 := by
    have full := (stack_diag A hν joint.snd).1
    have scaled : A.HasFullNorm (fun j : Fin L => win P.p ν j) ((-b) • diag F L (boxRep one ∘ E')) := by
      refine full.of_digitPoint_eq (full.isLocal.comp ((-b) • ·)) ?_
      rw [← A.digitPoint_linearMap full.isLocal (T := Matrix.toLin' (Matrix.diagonal (-b)))
        (by simp [Finset.prod_eq_zero_iff, ne]) (by simp +contextual [Pi.single_apply])]
      congr 1
      funext o j; simp [Matrix.mulVec_diagonal]
    rw [inner_comm, graph, form, add_comm]
    exact scaled.inner_digitPoint_add_nonpos (Z := E)
      (hE.independent.symm.comp_left fun e j => -b j * (boxRep one e : ℤ))
      (.comp_left .rfl fun e _ => ((boxRep one e : ℤ) : 𝓞 F)) (dependsOnVar_info hE.fst.isLocal)
  by_contra! lt
  obtain ⟨m, big⟩ := pow_unbounded_of_one_lt (D / (_ - _)) (one_lt_two (α := ℝ))
  rw [div_lt_iff₀ (sub_pos.2 lt)] at big
  let Λ : ℝ≥0 := ⟨2 * (Real.log P.p * ‖(2 ^ m * δ) • info A E‖),
    mul_nonneg two_pos.le (mul_nonneg (Real.log_natCast_nonneg _) (EuclideanCone.norm_nonneg _))⟩
  have Λ_eq : (Λ : ℝ) = 2 * (Real.log P.p * ‖(2 ^ m * δ) • info A E‖) := rfl
  have general := excess_le_add_sqrt (Λ := Λ) (Λ' := Λ) (v := P.p) (z := (2 ^ m * δ) • info A E)
    (y := graph A ν (teich P.p L (s ^ 2 ^ m)) E E') (by rw [log, Λ_eq]) (by rw [log, Λ_eq])
  have bound : lipschitzHeight Λ 0 (graph A ν (teich P.p L (s ^ 2 ^ m)) E E') ≤ _ :=
    height (s ^ 2 ^ m) (H ^ 2 ^ m) (one_le_pow₀ one_le)
      ((nnnorm_pow_le' _ (by positivity)).trans (pow_le_pow_left' (show ‖s‖₊ ≤ H from hs) _)) Λ
  have zero := mul_nonpos_of_nonneg_of_nonpos (log ▸ Real.log_natCast_nonneg P.p : 0 ≤ meanLogAbs _)
    (mul_nonpos_of_nonneg_of_nonpos (2 ^ m * δ).coe_nonneg
      (obtuse (b := teich P.p L (s ^ 2 ^ m)) fun _ => pow_ne_zero _ (pow_ne_zero _ ne)))
  rw [lipschitzHeight_smul_info, BusemannPairing.excess, EuclideanCone.inner_smul_right, mul_zero,
    mul_zero, Real.sqrt_zero] at general
  rw [Λ_eq, EuclideanCone.norm_smul, NNReal.coe_pow, Real.log_pow] at bound
  push_cast at bound
  linarith [doubles m]

end FontaineMazurTheory.Witt

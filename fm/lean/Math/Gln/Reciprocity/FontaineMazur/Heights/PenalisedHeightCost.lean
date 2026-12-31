import Gln.Reciprocity.FontaineMazur.Heights.IndependentCopies

open Finset Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open scoped NNReal RealInnerProductSpace Matrix
noncomputable section
namespace FontaineMazurTheory.Heights

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ Γ Δ : Type} [Fintype ι]
  [Fintype κ] [Finite Γ] [Nonempty Γ] [Finite Δ] [Nonempty Δ]

open CenteredFamily
open scoped Nat

variable {Λ Λ' c c' D D' : ℝ} {x y : CenteredFamily X Γ}

theorem heightLE_nonneg {z : X} (h : HeightLE z D) : 0 ≤ D := by
  simpa using lipschitzHeight_nonneg.trans (h 0)

unseal CenteredFamily.toFun in
theorem heightLE_apply {E} (h : HeightLE (x E) D) (E') : HeightLE (x E') D := by
  have moved (E) : ∃ g : LocalPerm, x E = g • x.1 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ := moved E
  obtain ⟨g', hg'⟩ := moved E'
  simpa [hg, hg'] using (h.localPerm_smul g⁻¹).localPerm_smul g'

def HtLE (x : CenteredFamily X Γ) (D : ℝ) : Prop := ∀ E, HeightLE (x E) D

theorem HtLE.of_uniform (h : ∀ E, Uniform E → HeightLE (x E) D) : HtLE x D :=
  heightLE_apply (h _ (uniform_uniformVariable Γ))

theorem HtLE.nonneg (h : HtLE x D) : 0 ≤ D := heightLE_nonneg (h (uniformVariable Γ))

theorem htLE_zero : HtLE (0 : CenteredFamily X Γ) 0 := fun _ => by simpa using heightLE_zero

theorem htLE_infoComp {α : Type} (π : Γ → α) : HtLE (infoComp X π) 0 :=
  .of_uniform fun _ hE => infoComp_apply (X := X) π hE ▸ heightLE_info_zero _

theorem htLE_one : HtLE (1 : CenteredFamily X Γ) 0 := htLE_infoComp _

theorem HtLE.smul (h : HtLE x D) (t : ℝ≥0) : HtLE (t • x) (t * D) := fun E => by simpa using (h E).smul t

theorem HtLE.coneAdd (h : HtLE x D) (h' : HtLE y D') : HtLE (x ∔ y) (D + D') := fun E => by
  simpa using (h E).coneAdd (h' E)

theorem HtLE.comap (h : HtLE x D) {f : Δ → Γ} (hf : IsBalanced f) : HtLE (x.comap f hf) D :=
  .of_uniform fun _ hE => comap_apply x f hf hE ▸ h _

theorem HtLE.map (h : HtLE x D) {f : Γ → Δ} (hf : IsBalanced f) : HtLE (x.map f hf) D :=
  heightLE_apply (E := f ∘ uniformVariable Γ) (x.map_apply f hf (uniform_uniformVariable Γ) ▸ (h _).condProj _)

theorem HtLE.coneSum {x : ι → CenteredFamily X Γ} {D : ι → ℝ} (h : ∀ i, HtLE (x i) (D i)) :
    HtLE (coneSum univ x) (∑ i, D i) := fun E => by
  simpa [coneSum_apply] using NearHeightLE.coneSum (s := univ) fun i _ => h i E

theorem HtLE.pi {x : ι → CenteredFamily X Γ} {D : ι → ℝ} (h : ∀ i, HtLE (x i) (D i)) : HtLE (.pi x) (∑ i, D i) :=
  .coneSum fun i => (h i).comap _

def PenalisedHeightLE (Λ : ℝ) (x : CenteredFamily X Γ) (c : ℝ) : Prop := ∃ y D, HtLE y D ∧ D + Λ * dist y x ^ 2 ≤ c

theorem PenalisedHeightLE.mono (h : PenalisedHeightLE Λ x c) (le : c ≤ c') : PenalisedHeightLE Λ x c' :=
  h.imp fun _ => .imp fun _ h => ⟨h.1, h.2.trans le⟩

theorem PenalisedHeightLE.comap (h : PenalisedHeightLE Λ x c) {f : Δ → Γ} (hf : IsBalanced f) : PenalisedHeightLE Λ (x.comap f hf) c :=
  let ⟨_, D, hy, le⟩ := h
  ⟨_, D, hy.comap hf, by simpa using le⟩

theorem PenalisedHeightLE.map (h : PenalisedHeightLE Λ x c) (hΛ : 0 ≤ Λ) {f : Γ → Δ} (hf : IsBalanced f) : PenalisedHeightLE Λ (x.map f hf) c :=
  let ⟨_, D, hy, le⟩ := h
  ⟨_, D, hy.map hf, le.trans' (by gcongr; exact dist_map_le ..)⟩

theorem map_comap_self (x : CenteredFamily X Γ) {f : Δ → Γ} (hf : IsBalanced f) : (x.comap f hf).map f hf = x :=
  IsConeEmbedding.nearest_apply (isConeEmbedding_comap f hf) x

theorem PenalisedHeightLE.of_comap {f : Δ → Γ} {hf : IsBalanced f} (h : PenalisedHeightLE Λ (x.comap f hf) c) (hΛ : 0 ≤ Λ) : PenalisedHeightLE Λ x c :=
  map_comap_self x hf ▸ h.map hΛ hf

theorem PenalisedHeightLE.pi {x : ι → CenteredFamily X Γ} {c : ι → ℝ} (h : ∀ i, PenalisedHeightLE Λ (x i) (c i)) :
    PenalisedHeightLE Λ (.pi x) (∑ i, c i) := by
  choose y D hy le using h
  refine ⟨_, _, .pi hy, ?_⟩
  rw [dist_pi_sq, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => le i

theorem PenalisedHeightLE.copies_congr (h : PenalisedHeightLE Λ (.pi fun _ : ι => x) c) (eq : Fintype.card ι = Fintype.card κ) :
    PenalisedHeightLE Λ (.pi fun _ : κ => x) c := pi_equiv (fun _ => x) (Fintype.equivOfCardEq eq) ▸ h.comap _

theorem PenalisedHeightLE.uncurry {x : ι → κ → CenteredFamily X Γ} (h : PenalisedHeightLE Λ (.pi fun i => .pi (x i)) c) :
    PenalisedHeightLE Λ (.pi fun p : ι × κ => x p.1 p.2) c := pi_pi x ▸ h.comap _

theorem PenalisedHeightLE.swap {x : ι → κ → CenteredFamily X Γ} (h : PenalisedHeightLE Λ (.pi fun i => .pi (x i)) c) (hΛ : 0 ≤ Λ) :
    PenalisedHeightLE Λ (.pi fun k => .pi (x · k)) c := by
  have := h.uncurry
  rw [← pi_equiv _ (Equiv.prodComm κ ι)] at this
  exact PenalisedHeightLE.of_comap ((pi_pi fun k i => x i k).symm ▸ this.of_comap hΛ) hΛ

theorem cost_penalisedHeight_nonneg (h : 0 ≤ Λ) : 0 ≤ cost Λ x := Real.sInf_nonneg <| by
  rintro _ ⟨M, y, D, -, hy, rfl⟩
  have := heightLE_nonneg hy
  positivity

theorem PenalisedHeightLE.cost_card_mul_penalisedHeight_le (h : PenalisedHeightLE Λ (.pi fun _ : ι => x) c) (hΛ : 0 ≤ Λ) : Fintype.card ι * cost Λ x ≤ c := by
  obtain ⟨y, D, hy, le⟩ := h.copies_congr (Fintype.card_fin _).symm
  refine le.trans' (mul_comm (cost Λ x) _ ▸ ?_)
  obtain zero | pos := (Fintype.card ι).eq_zero_or_pos
  · have := hy.nonneg
    exact le_of_eq_of_le (by simp [zero] : _ = (0 : ℝ)) (by positivity)
  rw [← le_div_iff₀ (by positivity)]
  refine csInf_le ⟨0, ?_⟩ ⟨_, y, D, pos, hy _, rfl⟩
  rintro _ ⟨M, y, D, -, hy, rfl⟩
  have := heightLE_nonneg hy
  positivity

theorem cost_card_mul_penalisedHeight_le_of_heightLE (h : 0 ≤ Λ) {y : CenteredFamily X (ι → Γ)} {E} {D : ℝ} (le : HeightLE (y E) D) :
    Fintype.card ι * cost Λ x ≤ D + Λ * dist y (.pi fun _ => x) ^ 2 :=
  PenalisedHeightLE.cost_card_mul_penalisedHeight_le ⟨y, D, heightLE_apply le, le_rfl⟩ h

theorem exists_penalisedHeightLE_pi (lt : cost Λ x < c) : ∃ M > 0, ∀ m, M ∣ m → PenalisedHeightLE Λ (.pi fun _ : Fin m => x) (m * c) := by
  obtain ⟨_, ⟨M, y, D, pos, hy, rfl⟩, lt⟩ := exists_lt_of_csInf_lt (by exact ⟨_, 1, 0, 0, one_pos, htLE_zero _, rfl⟩) lt
  have h : PenalisedHeightLE Λ (.pi fun _ : Fin M => x) (c * M) :=
    ⟨y, D, heightLE_apply hy, (div_le_iff₀ (by positivity)).1 lt.le⟩
  refine ⟨M, pos, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact ((PenalisedHeightLE.pi fun _ : Fin k => h).uncurry.copies_congr (by simp [mul_comm])).mono (by simp; linarith)

variable (Λ x) in
theorem eventually_penalisedHeightLE_pi {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, PenalisedHeightLE Λ (.pi fun _ : Fin n ! => x) (n ! * (cost Λ x + ε)) := by
  obtain ⟨M, hM, h⟩ := exists_penalisedHeightLE_pi (lt_add_of_pos_right (cost Λ x) pos)
  exact (eventually_ge_atTop M).mono fun n le => h _ (Nat.dvd_factorial hM le)

theorem cost_penalisedHeight_le_of_eventually (hΛ : 0 ≤ Λ) (t : ℝ)
    (h : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, PenalisedHeightLE Λ (.pi fun _ : Fin n ! => x) (n ! * (c + t * ε))) : cost Λ x ≤ c := by
  have lim : Tendsto (fun ε : ℝ => c + t * ε) (𝓝[>] 0) (𝓝 c) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  refine ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun ε pos => ?_)
  obtain ⟨n, h⟩ := (h ε pos).exists
  simpa [Nat.factorial_pos] using h.cost_card_mul_penalisedHeight_le hΛ

theorem cost_penalisedHeight_le_of_forall_copies {z : CenteredFamily X Δ} (hΛ : 0 ≤ Λ)
    (h : ∀ M c, PenalisedHeightLE Λ' (.pi fun _ : Fin M => x) c → PenalisedHeightLE Λ (.pi fun _ : Fin M => z) c) : cost Λ z ≤ cost Λ' x :=
  cost_penalisedHeight_le_of_eventually hΛ 1 fun _ pos => (eventually_penalisedHeightLE_pi Λ' x pos).mono fun _ hx => by simpa using h _ _ hx

theorem cost_penalisedHeight_mono (h : 0 ≤ Λ) (le : Λ ≤ Λ') : cost Λ x ≤ cost Λ' x :=
  cost_penalisedHeight_le_of_forall_copies h fun _ _ ⟨y, D, hy, hc⟩ => ⟨y, D, hy, hc.trans' (by gcongr)⟩

theorem cost_penalisedHeight_le_of_dist_one_add (h : 0 ≤ Λ) {θ : ℝ} (hθ : 0 < θ) (x y : CenteredFamily X Γ) :
    cost Λ x ≤ cost ((1 + θ) * Λ) y + (1 + θ⁻¹) * Λ * dist x y ^ 2 := by
  refine cost_penalisedHeight_le_of_eventually h 1 fun ε pos => ?_
  filter_upwards [eventually_penalisedHeightLE_pi ((1 + θ) * Λ) y pos] with n ⟨z, D, hz, le⟩
  refine ⟨z, D, hz, ?_⟩
  have sq (a b : ℝ) : (a + b) ^ 2 ≤ (1 + θ) * a ^ 2 + (1 + θ⁻¹) * b ^ 2 := by
    field_simp
    nlinarith [sq_nonneg (θ * a - b)]
  have := (pow_le_pow_left₀ dist_nonneg (dist_triangle_right z (.pi fun _ => x) (.pi fun _ => y)) 2).trans (sq _ _)
  simp only [dist_pi_sq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith [mul_le_mul_of_nonneg_left this h]

theorem cost_penalisedHeight_le_of_dist (h : 0 ≤ Λ) (x y : CenteredFamily X Γ) :
    cost Λ x ≤ cost (2 * Λ) y + 2 * Λ * dist x y ^ 2 := by
  simpa [one_add_one_eq_two] using cost_penalisedHeight_le_of_dist_one_add h one_pos x y

theorem cost_penalisedHeight_smul_le (h : 0 ≤ Λ) (t : ℝ≥0) : cost Λ (t • x) ≤ t * cost (t * Λ) x := by
  refine cost_penalisedHeight_le_of_eventually h t fun ε pos => ?_
  filter_upwards [eventually_penalisedHeightLE_pi (t * Λ) x pos] with n ⟨z, D, hz, le⟩
  refine ⟨_, _, hz.smul t, ?_⟩
  rw [pi_smul, dist_smul_smul]
  linarith [mul_le_mul_of_nonneg_left le t.coe_nonneg]

theorem cost_penalisedHeight_smul (h : 0 ≤ Λ) (t : ℝ≥0) : cost Λ (t • x) = t * cost (t * Λ) x := by
  refine (cost_penalisedHeight_smul_le h t).antisymm ?_
  obtain rfl | pos := eq_zero_or_pos t
  · simpa using cost_penalisedHeight_nonneg h
  have := cost_penalisedHeight_smul_le (x := t • x) (mul_nonneg t.coe_nonneg h) t⁻¹
  rwa [inv_smul_smul₀ pos.ne', NNReal.coe_inv, inv_mul_cancel_left₀ (by positivity),
    le_inv_mul_iff₀ (by positivity)] at this

theorem cost_penalisedHeight_convex_combination_le (h : 0 ≤ Λ) {s t : ℝ≥0} (sum : s + t = 1) :
    cost Λ (s • x ∔ t • y) ≤ s * cost Λ x + t * cost Λ y := by
  refine cost_penalisedHeight_le_of_eventually h (s + t) fun ε pos => ?_
  filter_upwards [eventually_penalisedHeightLE_pi Λ x pos, eventually_penalisedHeightLE_pi Λ y pos] with n ⟨z, D, hz, le⟩ ⟨z', D', hz', le'⟩
  refine ⟨_, _, (hz.smul s).coneAdd (hz'.smul t), ?_⟩
  have sq (a b : ℝ) : (s * a + t * b) ^ 2 ≤ s * a ^ 2 + t * b ^ 2 :=
    (Even.convexOn_pow (𝕜 := ℝ) even_two).2 trivial trivial s.2 t.2 (congrArg NNReal.toReal sum)
  rw [pi_coneAdd, pi_smul, pi_smul]
  grw [dist_coneAdd_coneAdd_le, dist_smul_smul, dist_smul_smul, sq]
  linarith [mul_le_mul_of_nonneg_left le s.coe_nonneg, mul_le_mul_of_nonneg_left le' t.coe_nonneg]

theorem cost_penalisedHeight_coneAdd_le_of_heightLE_zero (h : 0 ≤ Λ) (free : ∀ D, Uniform D → HeightLE (y D) 0) :
    cost Λ (x ∔ y) ≤ cost Λ x := cost_penalisedHeight_le_of_forall_copies h fun M c ⟨z, D, hz, le⟩ =>
  ⟨_, _, hz.coneAdd (.pi fun _ => .of_uniform free), by
    grw [pi_coneAdd, dist_coneAdd_right_le]
    simpa using le⟩

theorem PenalisedHeightLE.of_coneAdd_one {t : ℝ≥0} (h : PenalisedHeightLE Λ (x ∔ t • 1) c) (hΛ : 0 ≤ Λ) : PenalisedHeightLE Λ x c := by
  obtain ⟨z, D, hz, le⟩ := h
  obtain ⟨E, hE⟩ : ∃ E : SampleSpace → Γ, Uniform E := ⟨_, uniform_uniformVariable _⟩
  obtain ⟨o, ho⟩ := hE.exists_isOppositeInfo X
  have : IsCentered o := by obtain ⟨g, I, -, rfl⟩ := ho; infer_instance
  obtain ⟨w, hw⟩ := exists_apply_eq_of_dependsOnVar hE (dependsOnVar_condProj E (z E ∔ t • o))
  have back : x E = condProj E ((x ∔ t • 1) E ∔ t • o) := by
    rw [CenteredFamily.add_apply, nnreal_smul_apply, one_apply hE,
      ((ho.splits (x.dependsOnVar hE)).smul_pair t).coneAdd_coneAdd_eq_self (ho.isOpposite.smul t),
      (x.dependsOnVar hE).condProj_eq_self]
  refine ⟨w, D, heightLE_apply (hw ▸ ((hz E).coneAdd_smul ho.heightLE t).condProj E), le.trans' ?_⟩
  gcongr
  rw [← dist_apply w x E, hw, back, ← dist_apply z _ E]
  exact ((lipschitzWith_condProj E).dist_le_mul _ _).trans ((one_mul _).trans_le (dist_coneAdd_right_le ..))

theorem cost_penalisedHeight_coneAdd_one (h : 0 ≤ Λ) (t : ℝ≥0) : cost Λ (x ∔ t • 1) = cost Λ x :=
  (cost_penalisedHeight_coneAdd_le_of_heightLE_zero h fun D _ => mul_zero (t : ℝ) ▸ htLE_one.smul t D).antisymm <| cost_penalisedHeight_le_of_forall_copies h fun _ _ hc => by
    rw [pi_coneAdd, pi_smul, pi_one] at hc
    exact hc.of_coneAdd_one h

theorem cost_penalisedHeight_map_le (h : 0 ≤ Λ) {f : Γ → Δ} (hf : IsBalanced f) : cost Λ (x.map f hf) ≤ cost Λ x :=
  cost_penalisedHeight_le_of_forall_copies h fun _ _ hc => by rw [pi_map]; exact hc.map h _

theorem cost_penalisedHeight_comap (h : 0 ≤ Λ) {f : Δ → Γ} (hf : IsBalanced f) : cost Λ (x.comap f hf) = cost Λ x :=
  le_antisymm (cost_penalisedHeight_le_of_forall_copies h fun _ _ hc => by rw [pi_comap]; exact hc.comap _)
    (by simpa only [map_comap_self] using cost_penalisedHeight_map_le (x := x.comap f hf) h hf)

theorem cost_penalisedHeight_prod_le_add (h : 0 ≤ Λ) (z : CenteredFamily X Δ) : cost Λ (x.prod z) ≤ cost Λ x + cost Λ z := by
  refine cost_penalisedHeight_le_of_eventually h 2 fun ε pos => ?_
  filter_upwards [eventually_penalisedHeightLE_pi Λ x pos, eventually_penalisedHeightLE_pi Λ z pos] with n ⟨w, D, hw, le⟩ ⟨w', D', hw', le'⟩
  rw [pi_prod]
  refine PenalisedHeightLE.comap ⟨w.prod w', _, (hw.comap _).coneAdd (hw'.comap _), ?_⟩ _
  rw [dist_prod_sq]
  linarith

theorem cost_penalisedHeight_pi_le_sum (h : 0 ≤ Λ) (x : ι → CenteredFamily X Γ) : cost Λ (.pi x) ≤ ∑ i, cost Λ (x i) := by
  refine cost_penalisedHeight_le_of_eventually h (Fintype.card ι) fun ε pos => ?_
  filter_upwards [eventually_all.2 fun i => eventually_penalisedHeightLE_pi Λ (x i) pos] with n hx
  exact ((PenalisedHeightLE.pi hx).swap h).mono (by simp [← mul_sum, sum_add_distrib])

theorem cost_penalisedHeight_pi_const (h : 0 ≤ Λ) : cost Λ (.pi fun _ : ι => x) = Fintype.card ι * cost Λ x := by
  refine le_antisymm (by simpa using cost_penalisedHeight_pi_le_sum h fun _ : ι => x) (le_of_forall_pos_le_add fun ε pos => ?_)
  obtain ⟨n, hx⟩ := (eventually_penalisedHeightLE_pi Λ (.pi fun _ : ι => x) pos).exists
  simpa [mul_assoc, Nat.factorial_pos] using hx.uncurry.cost_card_mul_penalisedHeight_le h

theorem exists_proLApproximants (_h : 0 ≤ Λ) (x : ι → CenteredFamily X Γ) {ε : ℝ} (pos : 0 < ε) :
    ∃ (M : ℕ) (y : ι → CenteredFamily X (Fin M → Γ)) (D : ι → ℝ), 0 < M ∧ ∀ i,
      (∀ E, HeightLE (y i E) (D i)) ∧
      D i + Λ * dist (y i) (.pi fun _ => x i) ^ 2 ≤ M * (cost Λ (x i) + ε) := by
  obtain ⟨n, hx⟩ := (eventually_all.2 fun i => eventually_penalisedHeightLE_pi Λ (x i) pos).exists
  choose y D hy using hx
  exact ⟨_, y, D, n.factorial_pos, hy⟩

theorem cost_penalisedHeight_pi_comap (h : 0 ≤ Λ) (x : ι → CenteredFamily X Γ) {f : Δ → Γ} (hf : IsBalanced f) :
    cost Λ (.pi fun i => (x i).comap f hf) = cost Λ (.pi x) := by rw [pi_comap, cost_penalisedHeight_comap h]

theorem cost_penalisedHeight_pi_coneAdd_le_of_heightLE_zero (h : 0 ≤ Λ) (x : ι → CenteredFamily X Γ)
    (free : ∀ D, Uniform D → HeightLE (y D) 0) : cost Λ (.pi fun i => x i ∔ y) ≤ cost Λ (.pi x) :=
  pi_coneAdd x (fun _ => y) ▸ cost_penalisedHeight_coneAdd_le_of_heightLE_zero h fun D _ => by
    simpa using HtLE.pi (fun _ : ι => .of_uniform free) D

end FontaineMazurTheory.Heights

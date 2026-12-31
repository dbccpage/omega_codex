import Gln.Reciprocity.FontaineMazur.WittVectors.Cone
import Gln.Reciprocity.FontaineMazur.Windows.Laws
import Gln.Reciprocity.FontaineMazur.Registers.Model
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.CanonicalApproximants

noncomputable section

open NumberField IsDedekindDomain Function Discrete CatZeroCone EuclideanCone ModP FiltrationCone FontaineMazurTheory.Window FontaineMazurTheory.Registers
open Real (exp log)
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Witt

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {d δ : Λ}

theorem smul_depth_pos {t : ℝ} (ht : 0 < t) (pos : 0 < d) : 0 < t • d :=
  (smul_nonneg ht.le pos.le).lt_of_ne' (smul_ne_zero ht.ne' pos.ne')

section Points
variable {Ω α : Type} [Finite Ω] [Nonempty Ω]

theorem points_info {Z : Ω → α} (h : Traces.IsUniform Z) : G.points.info Z = Point.info G Z := by
  obtain ⟨n, e, -, same, eq⟩ := G.points.exists_info_eq h
  refine eq.trans (show Point.relabel e (Point.sum (Point.block G _ 1) 0) = _ from ?_)
  rw [← Point.info_id, Point.sum_info_zero, Point.relabel_info]
  refine Point.ext_read fun P => ?_
  simp only [Point.info_read]
  apply info_congr <;> intro o o' <;> simp [← same]

theorem filt_info {Z : Ω → α} (h : Traces.IsUniform Z) :
    Point.filt (G.points.info Z) = info _ (Z ∘ (Placement.std Ω 0).get) := by
  rw [points_info h, ← Point.read_std, Point.info_read]

theorem htLE_points_info (Z : Ω → α) : HtLE (Point.filt (G.points.info Z)) 0 := by
  by_cases h : Traces.IsUniform Z
  · obtain ⟨n, e, -, -, eq⟩ := G.points.exists_info_eq h
    rw [eq, ← Point.read_std]
    show HtLE ((Point.relabel e (Point.sum (Point.block G _ 1) 0)).read _) 0
    simpa only [Point.relabel_read, Point.sum_read, Point.zero_read, coneAdd_zero, Point.block_read] using htLE_point _
  · rw [G.points.info_of_not_isUniform h]
    exact htLE_zero

instance (priority := low) isLocal_pairingAt (d : Λ) : (G.pairingAt d).IsLocal := by
  by_cases pos : 0 < d
  swap
  · rw [Ground.pairingAt, dif_neg pos]
    infer_instance
  refine ⟨fun {Ω _ _ _ _ Z Z'} h x => ?_⟩
  have noise : HtLE (Point.filt (G.points.noise Z')) (0 + 0) := (htLE_points_info Z').coneAdd (htLE_point _)
  rw [Ground.pairingAt_pair pos, Ground.pairingAt_pair pos, ← add_div]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (size_pos pos).le
  grw [pairing_le_inner_approximant pos _ (htLE_points_info Z), pairing_le_inner_approximant pos _ noise]
  simp only [add_zero, ← mul_add, EuclideanCone.inner_comm _ (approximant ..)]
  exact mul_nonpos_of_nonneg_of_nonpos (size_pos pos).le
    ((Point.isConeEmbedding_filt.isOpposite (G.points.isOpposite_info_infoSubWhole_for_noise h)).inner_add_inner_nonpos _)

theorem same_of_congruentMod {x x' : Point G Ω} (h : CongruentMod δ x.filt x'.filt) (pos : 0 < d) (le : d ≤ δ) :
    Same (G.pairingAt d) x x' := fun y => by
  rw [Ground.pairingAt_pair pos, Ground.pairingAt_pair pos, h.mono pos.le le]

theorem pairingAt_le_smul (pos : 0 < d) {t : ℝ} (h₀ : 0 < t) (h₁ : t ≤ 1) (y x : Point G Ω) :
    (G.pairingAt d).pair y x ≤ (G.pairingAt (t • d)).pair y x := by
  have := size_pos pos
  rw [Ground.pairingAt_pair pos, Ground.pairingAt_pair (smul_depth_pos h₀ pos), size_smul, ← mul_div_mul_left _ _ h₀.ne']
  grw [mul_pairing_le_pairing_smul pos.le _ _ h₀.le h₁]

end Points

variable {F O : Type} [Field F] [NumberField F] [CommRing O] {X : FiltrationCone F} {P : PrimeDepths Λ} {V : FieldDepths P F}
  (W : ReceivesPaths X G V) {σ : O →+* 𝓞 F} (inj : Injective σ) (p k : ℕ) [hp : Fact p.Prime] {u e e' : ℝ}
  {m n : Type} [Fintype m] [Fintype n]

open Classical in
def equations (u : ℝ) (M : Matrix m n (Fin k → O)) : Point G (n → ZMod (p ^ k)) :=
  if h : FreeRows M then .mk (W.window (periods p k m u) (forms σ M ∘ (Placement.std (n → ZMod (p ^ k)) 0).get)) <|
    have full := h.alwaysFull X u inj (Placement.std (n → ZMod (p ^ k)) 0).uniform
    have := W.isCentered_window full
    .of_dependsOnVar ((W.dependsOnVar_window full).mono (.comp_left .rfl _))
  else 0

variable {p k} in
theorem equations_read {M : Matrix m n (Fin k → O)} (h : FreeRows M) (Q : Placement (n → ZMod (p ^ k))) :
    (equations W inj p k u M).read Q = W.window (periods p k m u) (forms σ M ∘ Q.get) := by
  classical
  exact Point.read_eq _ _ (fun Q => W.window (periods p k m u) (forms σ M ∘ Q.get)) (by rw [equations, dif_pos h]; rfl)
    fun g Q => W.smul_window (h.alwaysFull X u inj Q.uniform) g

def stacksAt (u : ℝ) : Stacks (Fin k → O) (p ^ k) G.points where
  point := equations W inj p k u
  mass_eq {m n _ _ M} h := by
    classical
    let Q := Placement.std (n → ZMod (p ^ k)) 0
    refine (Point.inner_read _ (Point.block G _ 1) Q).symm.trans ?_
    rw [equations_read W inj h, Point.block_read, ← info_get,
      W.inner_window_info (h.alwaysFull X u inj Q.uniform) Q.uniform (.comp_left .rfl _), profileMass_periods]
  norm_sq {m n _ _ M} h := by
    classical
    rw [← Point.norm_filt, ← Point.read_std, equations_read W inj h,
      W.norm_window_sq (h.alwaysFull X u inj (Placement.uniform _)), profileInner_periods]
  shearDist_le {m n m' n' _ _ _ _ M M'} T C h h' eq := by
    classical
    rw [Traces.Points.shearDist_eq]
    obtain ⟨Q⟩ : Nonempty (Placement ((n → ZMod (p ^ k)) × (n' → ZMod (p ^ k)))) := ⟨.std _ 0⟩
    refine ((Point.isConeEmbedding_read Q).isometry.dist_eq (Point.relabel _ (Point.sum _ _)) (Point.sum _ _)).symm.trans_le ?_
    have tame (Q : Placement (n → ZMod (p ^ k))) := (h.alwaysFull X u inj Q.uniform).isTame
    have tame' (Q : Placement (n' → ZMod (p ^ k))) := (h'.alwaysFull X u inj Q.uniform).isTame
    simp only [Point.relabel_read, Point.sum_read, equations_read W inj h, equations_read W inj h', ReceivesPaths.window,
      ← W.point_coneAdd (tame _) (tame' _)]
    refine W.dist_le ((tame _).coneAdd (tame' _)) ((tame _).coneAdd (tame' _)) fun v => ?_
    simp only [path, dilate_periods]
    exact dist_shear_le (E := Q.fst.get) (E' := Q.snd.get) h h' inj eq Q.uniform

variable {p k} {J J' : Ideal O} {𝔓 : HeightOneSpectrum (𝓞 F)} {x : WittVector p O} {c : ℤ}

theorem filt_point {M : Matrix m n (Fin k → O)} (h : FreeRows M) : Point.filt ((stacksAt W inj p k u).point M) =
    W.window (periods p k m u) (forms σ M ∘ (Placement.std (n → ZMod (p ^ k)) 0).get) :=
  (Point.read_std _).symm.trans (equations_read W inj h _)

theorem filt_graph (u : ℝ) (b : Fin k → O) :
    letI z v := graphAt X σ p (u + v) b (Placement.std (Fin 2 → ZMod (p ^ k)) 0).get
    IsTame z ∧ Point.filt ((stacksAt W inj p k u).point (graphRow b)) = W.point z := by
  simp only [graphAt, ← dilate_periods]
  exact ⟨((freeRows_graphRow b).alwaysFull X u inj (Placement.uniform _)).isTame, filt_point W inj (freeRows_graphRow b)⟩

theorem congruentMod_int (roots : HasRoots p k σ) (hJ : Reaches σ p J 𝔓 e) (h : Vanishes k J (x - c : WittVector p O)) :
    CongruentMod ((exp u * e) • V 𝔓) (Point.filt ((stacksAt W inj p k u).point (graphRow (entries k x))))
      (Point.filt (G.points.info (line (p ^ k) c))) := by
  obtain ⟨tame, eq⟩ := filt_graph (p := p) W inj u (entries k x)
  rw [eq, filt_info (Traces.isUniform_addMonoidHom _), ← W.point_info ((Placement.uniform _).isLocal.comp _)]
  refine W.congruentMod tame (isTame_info _) (mul_pos (Real.exp_pos u) hJ.pos).le fun v => ?_
  rw [mul_right_comm, ← Real.exp_add]
  exact conePairing_graph_info (Placement.uniform _) roots hJ h

theorem congruentMod_frobenius (roots : HasRoots p k σ) (roots' : HasRoots p (k + 1) σ) (hJ : Reaches σ p J 𝔓 e)
    (hJ' : Reaches σ p J' 𝔓 e') (h : x ∈ admissible p k J') :
    CongruentMod ((exp u * e) • V 𝔓) (Point.filt ((stacksAt W inj p k (u + log p)).point (graphRow (entries k x))))
      (Point.filt ((stacksAt W inj p k u).point (graphRow (entries k x.frobenius)))) := by
  obtain ⟨tame, eq⟩ := filt_graph (p := p) W inj (u + log p) (entries k x)
  obtain ⟨tame', eq'⟩ := filt_graph (p := p) W inj u (entries k x.frobenius)
  rw [eq, eq']
  refine W.congruentMod tame tame' (mul_pos (Real.exp_pos u) hJ.pos).le fun v => ?_
  rw [mul_right_comm, ← Real.exp_add, add_right_comm]
  exact conePairing_graph_frobenius (Placement.uniform _) roots roots' hJ hJ' h

theorem isInt (roots : HasRoots p k σ) (hJ : Reaches σ p J 𝔓 e) (h : Vanishes k J (x - c : WittVector p O)) (pos : 0 < d)
    (le : d ≤ (exp u * e) • V 𝔓) : (stacksAt W inj p k u).IsInt (G.pairingAt d) (entries k x) c :=
  same_of_congruentMod (congruentMod_int W inj roots hJ h) pos le

theorem hasIntPart (roots : HasRoots p k σ) (hJ : Reaches σ p J 𝔓 e) (h : x - c ∈ inside p k J) (pos : 0 < d) {s : ℝ}
    (le : d ≤ s • V 𝔓) : (stacksAt W inj p k u).HasIntPart (G.pairingAt d) (entries k x) c := by
  obtain ⟨t, h₀, small⟩ := exists_pos_mul_lt (mul_pos (Real.exp_pos u) hJ.pos) |s|
  have h₁ := lt_min h₀ one_pos
  refine ⟨_, isLocal_pairingAt _, pairingAt_le_smul pos h₁ (min_le_right ..),
    isInt W inj roots hJ (vanishes_of_mem h) (smul_depth_pos h₁ pos) ((smul_le_smul_of_nonneg_left le h₁.le).trans ?_)⟩
  rw [smul_smul]
  exact smul_le_smul_of_nonneg_right (by grw [le_abs_self s, min_le_left, mul_comm, small]) (V.nonneg 𝔓)

theorem pairing_teichmuller_le {s : O} {r : ℕ} (root : s ^ r = p) (hk : 0 < k) {t : ℝ}
    (deep : k ^ 8 * (exp u * (p ^ (k - 1) / r)) ≤ t) :
    pairing (t • P p) (Point.filt (G.points.info fun v : Fin 2 → ZMod (p ^ k) => v 1))
      (Point.filt ((stacksAt W inj p k u).point (graphRow (entries k (WittVector.teichmuller p s))))) ≤
      t * log p * (4 * √(k * log p) + (224 * p ^ 6 + 1) * log p) := by
  have ht : 0 ≤ t := deep.trans' (by positivity)
  obtain ⟨tame, eq⟩ := filt_graph (p := p) W inj u (entries k (WittVector.teichmuller p s))
  have hE := (Placement.std (Fin 2 → ZMod (p ^ k)) 0).uniform
  have bound := le_of_tendsto' (W.tendsto_pairing_prime tame (isTame_info ((Placement.std (Fin 2 → ZMod (p ^ k)) 0).get · 1))
    (s := (k : ℝ)⁻¹ * t) (by positivity) hp.out) (b := (k : ℝ)⁻¹ * (t * log p * (4 * √(k * log p) + 224 * p ^ 6 * log p))) fun v => by
      simp only [← Finset.sum_div, mul_right_comm _ _ (exp v)]
      grw [sum_conePairing_le hE root hk (by positivity), le_inv_mul_iff₀ (by positivity), Real.exp_add]
      refine le_of_eq_of_le (b := t * log p * (4 * √(k * log p)) + 224 * p ^ 6 * log p ^ 2 * (k ^ 8 * (exp u * (p ^ (k - 1) / r))))
        (by field_simp) (by linear_combination 224 * (p : ℝ) ^ 6 * log p ^ 2 * deep)
  have one := hE.comp (isBalanced_eval 1)
  rw [W.point_info (Z := ((Placement.std (Fin 2 → ZMod (p ^ k)) 0).get · 1)) one.isLocal, mul_smul] at bound
  replace bound := (pairing_swap (smul_nonneg ht (P.nonneg p)) _ _ (by positivity)).trans bound
  erw [one.norm_info_sq] at bound
  rw [eq, filt_info (Z := fun v : Fin 2 → ZMod (p ^ k) => v 1) (Traces.isUniform_addMonoidHom (Pi.evalAddMonoidHom (fun _ : Fin 2 => ZMod (p ^ k)) 1))]
  rw [size_smul, P.size_eq hp.out, ZMod.card, Nat.cast_pow, Real.log_pow, sub_le_iff_le_add,
    inv_mul_le_iff₀ (by positivity)] at bound
  refine bound.trans ?_
  field_simp
  nlinarith [show 0 ≤ t * log p ^ 2 by positivity]

theorem sum_loss_le {s : O} {r : ℕ} (root : s ^ r = p) (hk : 0 < k) {t : ℝ} (deep : k ^ 8 * (exp u * (p ^ (k - 1) / r)) ≤ t)
    {ι : Type*} {S : Finset ι} {d : ι → Λ} (apart : Depth.Apart S d) (total : ∑ i ∈ S, d i = t • P p) :
    ∑ i ∈ S, size (d i) * (stacksAt W inj p k u).loss (G.pairingAt (d i)) 1 (entries k (WittVector.teichmuller p s)) ≤
      t * log p * (4 * √(k * log p) + (224 * p ^ 6 + 1) * log p) := by
  refine le_of_eq_of_le ?_ (pairing_teichmuller_le W inj root hk deep)
  rw [← total, pairing_sum_depth apart.nonneg apart.disjoint]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain zero | pos := (apart.nonneg i hi).eq_or_lt
  · simp [← zero]
  rw [Stacks.loss, Ground.pairingAt_pair pos, mul_div_cancel₀ _ (size_pos pos).ne']

theorem loss_nonneg (j : Fin 2) (b : Fin k → O) : 0 ≤ (stacksAt W inj p k u).loss (G.pairingAt d) j b := by
  have hE := (Placement.std (Fin 2 → ZMod (p ^ k)) 0).uniform
  refine le_trans ?_ (Traces.Points.Pairing.inner_le_pair ..)
  rw [← Point.inner_filt, filt_point W inj (freeRows_graphRow b),
    filt_info (Z := fun v : Fin 2 → ZMod (p ^ k) => v j) (Traces.isUniform_addMonoidHom (Pi.evalAddMonoidHom (fun _ : Fin 2 => ZMod (p ^ k)) j))]
  exact W.inner_window_nonneg ((freeRows_graphRow b).alwaysFull X u inj hE)
    ((dependsOnVar_info (hE.isLocal.comp _)).isFinitelySupported (hE.isLocal.comp _))

end FontaineMazurTheory.Witt

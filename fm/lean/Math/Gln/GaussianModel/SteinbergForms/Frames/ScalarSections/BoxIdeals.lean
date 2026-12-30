import Gln.GaussianModel.SteinbergForms.Lamination.Diagonals.ThickEdgeKernels
import Gln.GaussianModel.SteinbergForms.Lamination.Forests.InvariantFamilies
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Scalars.LeadingTerm

noncomputable section

namespace SteinbergForms.Lam.Carry
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ Bop)
open scoped NNReal Pointwise

section
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P X H κ : Type} [Leaf P] [Leaf X] [TopologicalSpace H]
  [MeasureSpace H] [OpensMeasurableSpace H] {L : Cuts K P H} {s : L.Fun} {Y : Set H} {f : σ → P → Cl} {θ : κ → P → ℝ≥0} {t : κ → ℝ} {d : ℕ}

theorem mul_mem_of_le {ρ : σ → P → ℝ≥0} (k : IsMult f) (e : L.only .univ s = s) (h : ∀ R, ∃ c, ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, ‖f i z‖₊ ≤ size c i * ρ i z) :
    L.mul f s ∈ L.vanish fun i _ => ρ i := by
  obtain ⟨b, l⟩ := exists_le e
  choose c h using h
  refine ⟨_, (isMetric_stair c).1.mul (isMetric_stair b).1, (l.mul (isMetric_stair b).1 k).mono fun R => ?_⟩
  filter_upwards [(Finset.Iic R).eventually_all.2 fun R _ => h R] with i h g _ z r
  grw [h _ (Finset.mem_Iic.2 (SteinbergRankThree.Lam.level_le.2 r)) z (SteinbergRankThree.Lam.level_le.1 le_rfl)]; exact (mul_right_comm ..).le

theorem mul_sub_poly_mem {S : Slot P X} {φ θ} (h : S.IsAxis φ θ) (k : IsMult f) (e : L.only .univ s = s) (t) :
    L.mul f s - L.mul (fun i => S.poly (expo t i) φ (f i)) s ∈ L.vanishTo θ t := by
  have k' := (h.isOper t).isMult k
  rw [← LinearMap.sub_apply, ← Jets.mul_sub' k k']
  refine mul_mem_of_le (k.sub k') e fun R => ?_
  obtain ⟨R₁, r₁⟩ := h.isFn.choose_spec.exists_mapsTo R
  obtain ⟨C, near⟩ := h.compare R
  obtain ⟨c, a⟩ := k.le (R ⊔ R₁)
  obtain ⟨d, b⟩ := (IsCount.expo (σ := σ) t).pow_le_size (ℓ ^ (R ⊔ R₁ + 1) * C)
  use c + d
  filter_upwards [a, b, k.isFn.choose_spec] with i a b fn z r
  have q : z ∈ region _ (R ⊔ R₁) := region_mono le_sup_left r
  obtain ⟨F, u⟩ := (S.eventually_slice fn z).exists
  have := sub_taylorPoly_le (B := size c i) ⟨u, fun y l => a _ (S.set_mem q l)⟩ (region_mono le_sup_right (r₁ r)) (S.get_mem q) (expo t i)
  simp only [S.set_get] at this
  refine this.trans ?_
  grw [(near z r).2, size_add, ← b]; exact le_of_eq (by ring)

theorem mul_mem_box (o : ∀ k z, θ k z ≤ 1) (k : IsMult f) (h : s ∈ L.boxIdeal θ t) : L.mul f s ∈ L.boxIdeal θ t :=
  (iSup_le fun a _ x => vanishTo_le_boxIdeal θ t a (mul_mem_vanish k x (isWeight_of_le_one fun _ _ => pow_le_one' (o ..) _)) :
    L.boxIdeal θ t ≤ (L.boxIdeal θ t).comap (L.mul f)) h

theorem absorbs_box {A} (o : ∀ k z, θ k z ≤ 1) (y : MeasurableSet Y) (a : IsOper A) (e : (L.boxIdeal θ t).comap (L.only Y) = LinearMap.ker (L.only Y * L.app A)) :
    L.Absorbs ((L.boxIdeal θ t).comap (L.only Y)) :=
  ⟨e ▸ isClosed_eq ((continuous_only Y).comp (Jets.continuous_app a)) continuous_const,
    fun z h => by rw [Submodule.mem_comap, only_only y z, Set.inter_comm, ← only_only z y]; exact only_mem_boxIdeal z h,
    fun k h => by rw [Submodule.mem_comap, only_mul _ k]; exact mul_mem_box o k h⟩

theorem _root_.SteinbergForms.Lam.Diag.IsBox.absorbs {S : Fin 2 → Slot P X} {φ θ} (h : Diag.IsBox S φ θ) (y : MeasurableSet Y) (t) :
    L.Absorbs ((L.boxIdeal θ t).comap (L.only Y)) := absorbs_box (fun j => (h.axis j).le_one) y (h.isOper t 0) (h.comap_eq y t)

variable [Fintype κ] {S : κ → Slot P (Hs d)} {x : P} (indep : ∀ k l, l ≠ k → ∀ z y, (S l).get ((S k).set z y) = (S l).get z)
  (all : ∀ z, (∀ k, (S k).get z ∈ core ((S k).get x)) → z ∈ core x) (v : x ∈ region P 0)
include indep all v

variable (L t) in
omit [Fintype κ] in
theorem exists_jets (J : Finset κ) : let I (k) := L.vanishTo (fun z => gap ((S k).get x) ((S k).get z)) (t k)
    ∃ A, IsOper A ∧ (∀ s, L.only .univ s = s → s - L.app A s ∈ ⨆ k, I k) ∧ (∀ k, ∀ s ∈ I k, L.app A s ∈ I k ∧ (k ∈ J → L.app A s = 0)) ∧
      ∃ c, IsCount c ∧ ∀ᶠ 𝕜 in atTop, ∀ i B, ∀ f ∈ Sec 𝕜 (core x) fun _ => B, IsFn 𝕜 (A i f) ∧ ∀ z h, (∀ k, height ((S k).get z) ≤ h) →
        (∀ k ∉ J, (S k).get z ∈ core ((S k).get x)) → ‖A i f z‖₊ ≤ B * (ℓ ^ 2 * h) ^ c i := by
  classical
  intro I
  induction J using Finset.induction with
  | empty =>
    exact ⟨_, .id, by simp, by simp, 0, ⟨0, by simp⟩, .of_forall fun _ _ _ f b => ⟨b.1, fun z _ _ c => by simpa using b.2 z (all z (by simpa using c))⟩⟩
  | insert k J _ ih =>
  obtain ⟨A, a, near, kills, c, count, le⟩ := ih
  obtain ⟨_, has⟩ := (Coef.eventually_has ((S k).get x)).exists
  have ax := (S k).isAxis_gap (isFn_point has) fun _ _ => rfl
  have e (s) : L.app (fun i f => (S k).poly (expo (t k) i) (fun _ => (S k).get x) (A i f)) s = (S k).along L (fun _ => (S k).get x) (t k) (L.app A s) :=
    LinearMap.congr_fun (L.app_comp (ax.isOper _) a) s
  refine ⟨_, (ax.isOper (t k)).comp a, fun s o => ?_, fun l s h => ?_, _, count.add (.expo (t k)), ?_⟩
  · rw [e, ← sub_add_sub_cancel s (L.app A s)]
    exact add_mem (near s o) (Submodule.mem_iSup_of_mem k (ax.sub_along_mem (by rw [only_app _ a, o]) _))
  · rw [e]
    obtain rfl | d := eq_or_ne l k
    · simp [ax.along_eq_zero (kills l s h).1 le_rfl]
    exact ⟨ax.along_mem_vanishTo (kills l s h).1 (by simp) (by simp [indep k l d]) _, fun j => by rw [(kills l s h).2 (by simpa [d] using j), map_zero]⟩
  filter_upwards [le, Coef.eventually_has ((S k).get x)] with 𝕜 le has i B f b
  obtain ⟨fn, le⟩ := le i B f b
  refine ⟨((S k).isLinear (isFn_point has) _).isFn fn, fun z h low near => ?_⟩
  obtain ⟨_, u⟩ := ((S k).eventually_slice fn z).exists
  refine (taylorPoly_le_of_core ((S k).get_mem v) u (fun y o => le _ h (fun l => ?_) fun l j => ?_) _ _).trans (by grw [low, pow_add, mul_assoc]) <;>
    obtain rfl | d := eq_or_ne l k
  · rw [Slot.get_set]; exact (mem_region_iff_height.1 (core_subset ((S l).get_mem v) o)).trans ((one_le_height _).trans (low l))
  · rw [indep k l d]; exact low l
  · rwa [Slot.get_set]
  · rw [indep k l d]; exact near l (by simp [d, j])

theorem cancel {Q : Terms σ P H} (low : ∀ k z, height ((S k).get z) ≤ height z) (h : Q.Leads Y x) (y : MeasurableSet Y) :
    let I := L.boxIdeal (fun k z => gap ((S k).get x) ((S k).get z)) t; L.only Y (Q.op L s) ∈ I → L.only Y s ∈ I := by
  classical
  intro M
  obtain ⟨A, a, near, kills, N, count, b⟩ := exists_jets L t indep all v .univ
  have eq : M.comap (L.only Y) = LinearMap.ker (L.only Y * L.app A) := by
    ext s
    rw [LinearMap.mem_ker, Module.End.mul_apply, only_app _ a]
    exact ⟨fun h => (iSup_le fun k s h => (kills k s h).2 (by simp) : M ≤ LinearMap.ker (L.app A)) h,
      fun e => by have := near _ (only_univ_cut y s); rwa [e, sub_zero] at this⟩
  have I : L.Absorbs (LinearMap.ker (L.only Y * L.app A)) := eq ▸ absorbs_box (by simp) y a eq
  refine fun e => eq.ge (?_ : L.only Y (L.app A s) = 0)
  replace e : L.only Y (L.app A (Q.op L s)) = 0 := eq.le e
  obtain ⟨f, k, δ, p, c⟩ := h.exists_contracts (L := L) v
  obtain ⟨t, h⟩ : ∃ t, L.NearSize Y x t (L.only Y s) := by
    obtain ⟨b, l⟩ := exists_le (s := L.only .univ s) (by simp [only_only])
    refine ⟨b 0, _, .ite y (isMetric_stair b).toIsWeight (.const 0), ?_, by simp +contextual, .of_forall fun i g z y => ?_⟩
    · simpa [only_only y] using l.only (τ := fun i g z => if g ∈ Y then stair b i g z else 0) y (by simp +contextual)
    · split <;> simp [stair, Nat.le_zero.1 (SteinbergRankThree.Lam.level_le.2 (core_subset v y))]
  have r (j : ℕ) : ∃ s', L.NearSize Y x (j * δ + t) s' ∧ L.only Y (L.app A (Q.op L s')) = 0 ∧ L.only Y (L.app A s') = L.only Y (L.app A s) := by
    induction j with
    | zero =>
      refine ⟨L.only Y s, by simpa, ?_, by simp [← only_app Y a, only_only y y]⟩
      rw [show Q.op L (L.only Y s) = _ from LinearMap.congr_fun (Q.isScalar.commute_only y) s]; exact I.only y e
    | succ j h =>
      obtain ⟨s', b, e, d⟩ := h
      have z : L.only Y (L.app A (L.mul f (Q.op L s'))) = 0 := I.mul k e
      have z' : L.only Y (L.app A (Q.op L _)) = 0 := I.op Q z
      exact ⟨_, by convert c _ _ b using 1; push_cast; ring, by simp [e, z'], by simp [z, d]⟩
  refine eq_zero_of_le (((IsWeight.const (ℓ ^ 2)).mul IsMetric.height.toIsWeight).power count) fun u => ?_
  obtain ⟨j, l⟩ := exists_lt_nsmul (neg_pos.2 p) (t - u)
  obtain ⟨s', ⟨ρ, w, le, -, near⟩, -, e⟩ := r j
  refine e ▸ (le.app w a ?_).only y fun _ => .of_forall fun _ _ _ _ _ => le_rfl
  refine b.mono fun 𝕜 b R ε p => ⟨0, near.mono fun i near g _ f k z _ => le_mul_of_one_le_of_le (one_le_size.2 p.le)
    ((b i _ f ⟨k.1, fun z y => ?_⟩).2 z _ (low · z) (by simp))⟩
  grw [k.2 z (core_subset v y), near g z y]; rw [nsmul_eq_mul] at l; exact size_mono (by linarith)

end

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V : Type} [Fintype V] [DecidableEq V]

theorem absorbs_ker {e : Edge V} (h : e.start ≠ .inl e.tip) (L : Cuts K (V → Hs₂) (V → LeafGroup)) (ψ) : L.Absorbs (e.ker L ψ) :=
  .iInf fun δ => .iInf fun t => .iInf fun _ => .iInf fun z => .iInf fun _ => (Diag.isBox h δ).absorbs z t

theorem act_mem_ker {a b : V} {L : SteinbergRankThree.Lam.Label K (V → Hs₂) (V → Γ) (V → LeafGroup)} {s ψ} (h : s ∈ Edge.ker ⟨.inl a, b⟩ L.toCuts ψ) (j γ) :
    L.act j γ s ∈ Edge.ker ⟨.inl a, b⟩ L.toCuts ψ := Edge.mem_ker.2 fun δ t Z z l => by
  lamination_instances (V → Hs₂) (V → Γ) (V → LeafGroup)
  have k := Edge.mem_ker.1 h ((γ b).1⁻¹ * δ * γ a) t _ (z.const_smul γ⁻¹) fun g x => by
    simpa [Edge.addr, shift, smul_G, mul_assoc] using l _ (Set.mem_inv_smul_set_iff.1 x)
  rw [← smul_inv_smul γ Z, ← Label.act_only γ (Z := γ⁻¹ • Z) (z.const_smul γ⁻¹)]
  refine (iSup_le fun e s x => vanishTo_le_boxIdeal _ t e (act_mem_vanishTo j γ (by simp) ?_) : _ ≤ (L.boxIdeal (Edge.dist ⟨.inl a, b⟩ δ) t).comap (L.act j γ)) k
  convert x using 3 with y
  rw [Edge.dist, Edge.dist, ← gap_smul (unitMat (γ b).1 e) _ (y b e)]; simp [Edge.base, smul_eq_unitMat, mul_smul]

end SteinbergForms.Lam.Carry

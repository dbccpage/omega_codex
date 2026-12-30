import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.RankOneMatrixValues
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.PlacesWithBands

namespace FormsAsCovers.Graph
open GaussianFoundations GaussianFoundations.Galois Maass Grand Filter Topology 𝔸 Far Real MeasureTheory FarCycle Base
noncomputable section

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {ε : ℝ} {a : (Fld n)ˣ} {I : Type*} {l : Filter I} {x : I → InvertibleMatrixClass L}

theorem Base.hasSize_frob {ι : Type} [Finite ι] {X : L.Sub ι} {s : ℝ} (m : intClosure L X) (p : 0 < s) (h : HasSize X (ε * s) ε) (t) :
    HasSize (frob L t X) (2 * ε * (exp t * s)) (2 * ε) :=
  (hasSize_tiltHt (Λ := exp t * s) (s := 2 * ε * (exp t * s)) (by positivity) (by grw [tiltHt_frob m p.le, h.tiltHt_le p.le]; linarith)).mono le_rfl
    (le_of_eq (by field))

theorem Base.frequently_nearAt [NeZero n] (rank : frank n = 1) (a : (Fld n)ˣ) (t) (p : 0 < ε) : ∃ᶠ r in atTop, ∃ x : Auto L, legField L n x.1.graph ∧
    NearAt (numAt (matrices L) (embeddingInAlgebraicClosure₂ n) a.1) ε r 0 x ∧ NearAt (numAt (matrices L) (embeddingInAlgebraicClosure₂ n) a.1) ε r t x := by
  obtain ⟨H, C, c, -⟩ := exists_small (matrices L) n
  have C0 : 0 < C := c 0 ▸ H.excess_pos 0
  let ψ := Test.mirror (Chain.origin n)
  obtain ⟨l, _, U⟩ := Sht.exists_units L n
  let φ := (anomalyExponent a).exponentFieldMirror
  have k t := ((U φ).flow t (.second H)).eventually_le_const (show 0 < min (ε * exp t / C) ε / 2 by positivity)
  obtain ⟨u, u₀, u₁⟩ := ((k 0).and (k t)).exists
  obtain ⟨b, e⟩ := (u φ).exists_rep
  obtain ⟨x, m, v⟩ := exists_values rank H b
  have key t (h : H.sight.gap (InvertibleMatrixClass.emb (Sht.flow _ n t) (u φ)) (exp t • φ).val ≤ min (ε * exp t / C) ε / 2) :
      ∀ᶠ k in H.𝒰, NearAt (numAt (matrices L) (embeddingInAlgebraicClosure₂ n) a.1) ε (H.side k ^ n) t (x k) := by
    replace h := size_of_disc h
    rw [← e, InvertibleMatrixClass.emb_matrixClass, InvertibleMatrixClass.emb_matrixClass, show (exp t • φ).val = multGL n a • (exp t • ψ) - exp t • ψ by
      simp [φ, ψ, anomalyExponent, ← map_inv, Test.fmirror_multGL, smul_sub]; ext; simp] at h
    refine ((size_anomaly_iff H a _ (by simpa only [Auto.graph_hom] using v t)).1 h (min (ε * exp t / C) ε / 2) (by positivity)).mono fun k h => ?_
    rw [show ∫ x, (exp t • ψ) x = exp t by simp [ψ, integral_const_mul], add_halves] at h
    have := H.side_pos k
    exact h.mono (by grw [FarHeight.unit, c, min_le_left]; exact le_of_eq (by field)) (min_le_right ..)
  exact ((tendsto_pow_atTop (NeZero.ne n)).comp H.tendsto_side).frequently (((key 0 u₀).and (key t u₁)).mono fun k h => ⟨x k, m k, h⟩).frequently

theorem Base.femb_base_eq : embeddingInAlgebraicClosure₂ (base n) = embeddingInAlgebraicClosure₂ n := by unfold embeddingInAlgebraicClosure₂; rfl

theorem Base.legField_base : legField L (base n) = legField L n := by unfold legField; rw [femb_base_eq]

theorem Base.exists_imitation (h : IsRound a.1) (p : 0 < ε) : ∃ x : Auto L, legField L n x.1.graph ∧ ∀ t, NearAt (numAt (matrices L) (embeddingInAlgebraicClosure₂ n) a.1) ε 1 t x := by
  obtain ⟨r, pos, x, m, k⟩ := exists_nearAt (legField_le_closure L n) (fun _ => hasDivisor_numAt (W := matrices L) (embeddingInAlgebraicClosure₂ n) a.ne_zero h)
    (fun t _ p => by have := frequently_nearAt (L := L) (n := base n) rfl a t p; rwa [legField_base, femb_base_eq] at this) p
  have c := legField_le_closure L n m
  refine ⟨flow (-log r) x, graph_flow c _ ▸ legField_frob m _, fun t => ?_⟩
  simpa [NearAt, flow_flow c, exp_add, exp_neg, exp_log pos, pos.ne'] using k (t + -log r)

variable (L) in
theorem exists_imitates (h : IsRound a.1) : ∃ x : ℕ → InvertibleMatrixClass L, Imitates a atTop x := by
  choose x m k using fun i : ℕ => exists_imitation (L := L) h (Nat.one_div_pos_of_nat (n := i))
  refine ⟨fun i => matrixClass (x i), by simpa, fun ε p => (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p).mono fun i l t => ?_⟩
  rw [InvertibleMatrixClass.map_matrixClass _ (legField_le_closure L n (m i)), ← mtx_inv_mul_eq_div (on_numAt ..), InvertibleMatrixClass.size_matrixClass]
  have := k i t; rw [NearAt, mul_one] at this
  exact this.mono (by gcongr) l

theorem Base.map_congr {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {K : SubField L} (le : K ≤ intClosure L) (γ : SitedFieldEmbedding Ω Ω') (σ : PartialFieldEmb K Ω) (σ' : PartialFieldEmb K Ω') {s t : ℝ}
    {X : InvertibleMatrixClass L} (m : X.Over K) (c : ∀ t, K (frob L t X.graph)) (e : γ (σ (frob L s X.graph)) = σ' (frob L t X.graph)) :
    InvertibleMatrixClass.emb γ ((X.map (frob L s)).map σ) = (X.map (frob L t)).map σ' := by
  have k t : K (flow t X.rep).1.graph := graph_flow (le m) t ▸ c t
  show InvertibleMatrixClass.emb γ ((matrixClass (flow s X.rep)).map σ) = (matrixClass (flow t X.rep)).map σ'
  rw [InvertibleMatrixClass.map_matrixClass _ (k s), InvertibleMatrixClass.map_matrixClass _ (k t)]
  exact InvertibleMatrixClass.emb_eq _ (by rwa [Auto.graph_map _ (k s), Auto.graph_map _ (k t), graph_flow (le m), graph_flow (le m)])

theorem Imitates.base (h : Imitates a l x) : Imitates (n := base n) a l x := ⟨by rw [legField_base]; exact h.1, by rw [femb_base_eq]; exact h.2⟩

namespace Imitates
variable [NeZero n] (h : Imitates a l x)
include h

omit [NeZero n] h in
private theorem map_frob {X : InvertibleMatrixClass L} (m : X.Over (legField L n)) (t) : ∃ b : Auto L, legField L n b.1.graph ∧ X.map (frob L t) = matrixClass b ∧
    ∀ s, X.map (frob L (s + t)) = matrixClass (flow s b) :=
  have c := legField_le_closure L n m
  ⟨flow t X.rep, graph_flow c t ▸ legField_frob m t, rfl, fun s => congrArg matrixClass (flow_flow c s t).symm⟩

theorem agrees {s : Sight n (Sht (matrices L) n)} (far : s.IsFar) (t : ℝ) (φ : Test (Fin n) ℝ) :
    (φ 0 = -exp t → ∫ x, φ x = 0 → s.Agrees l (fun i => ((x i).map (frob L t)).map (Sht.leg₁ L n)) (multGL n a • φ - φ)) ∧
    (φ 0 = 0 → ∫ x, φ x = exp t → s.Agrees l (fun i => ((x i).map (frob L t)).map (Sht.leg₂ L n)) (multGL n a • φ - φ)) := by
  have le := legField_le_closure L n
  have first (H : FarHeight (matrices L) n) t φ (e : ∫ x, (φ : Test (Fin n) ℝ) x = 0) :
      H.sight.Agrees l (fun i => ((x i).map (frob L t)).map (Sht.leg₁ L n)) (multGL n a • φ - φ) := by
    refine tendsto_const_nhds.congr fun i => (Sight.gap_nonneg ..).antisymm ?_
    obtain ⟨b, m, k, -⟩ := map_frob (h.mem i) t
    simp only [k, InvertibleMatrixClass.map_matrixClass _ m, Sight.gap, InvertibleMatrixClass.emb_matrixClass]
    refine (InvertibleMatrixClass.Size.div (InvertibleMatrixClass.size_matrixClass.2 (.of_neutral ?_)) ((H.origin.rhoHt_le_iff _).1 (H.rhoHt_multGL a e).le)).disc_le.trans_eq (by simp)
    rw [Auto.graph_hom, Auto.graph_map _ m]; exact H.neutral_leg₁ m
  have second (H : FarHeight (matrices L) n) t φ (e : ∫ x, (φ : Test (Fin n) ℝ) x = exp t) :
      H.sight.Agrees l (fun i => ((x i).map (frob L t)).map (Sht.leg₂ L n)) (multGL n a • φ - φ) := by
    refine tendsto_order.2 ⟨fun _ z => .of_forall fun _ => z.trans_le (Sight.gap_nonneg ..), fun ε p => (h.near (min (ε / 3 / exp t) (ε / 3)) (by positivity)).mono fun i near => ?_⟩
    obtain ⟨b, m, k, f⟩ := map_frob (h.mem i) t
    simp only [k, InvertibleMatrixClass.map_matrixClass _ m, Sight.gap, InvertibleMatrixClass.emb_matrixClass]
    refine (InvertibleMatrixClass.Size.disc_le (s := ε / 3) (δ := ε / 3) ((size_anomaly_iff H a φ (x := fun k => flow (log (H.side k ^ n)) b) ?_).2 fun δ q => .of_forall fun k => ?_)).trans_lt
      (by linarith)
    · simpa only [Auto.graph_hom, Auto.graph_map _ m, graph_flow (le m), H.density_eq] using H.to_values (Sht.hasValues_leg₂ n m)
    specialize near (log (H.side k ^ n) + t)
    rw [f, ← mtx_inv_mul_eq_div (on_numAt ..), InvertibleMatrixClass.size_matrixClass, exp_add, exp_log (pow_pos (H.side_pos k) n), mul_comm _ (exp t)] at near
    have := H.side_pos k; have := H.unit_pos k
    exact e ▸ near.mono (by grw [min_le_left, H.le_unit, ← q.le]; exact le_of_eq (by field)) (by grw [min_le_right]; linarith)
  have congr (γ) (σ σ' : PartialFieldEmb _ (Sht (matrices L) n)) (s t) i := map_congr le γ σ σ' (s := s) (t := t) (h.mem i) (legField_frob (h.mem i))
  have add s t i := (closedFlow L).add s t (le (h.mem i))
  have m t i := legField_frob (h.mem i) t
  have comm {g} (m : g ∈ linearGL n) (φ : Test (Fin n) ℝ) : g • (multGL n a • φ - φ) = multGL n a • g • φ - g • φ := by
    rw [smul_sub, smul_smul, mem_linearGL.1 m, mul_smul]
  induction far generalizing t φ with
  | second H => exact ⟨fun _ => first H t φ, fun _ => second H t φ⟩
  | first H μ =>
    have e : Test.realPartFourierTransform (multGL n a • φ - φ) = multGL n a • -(multGL n a⁻¹ • φ.realPartFourierTransform) - -(multGL n a⁻¹ • φ.realPartFourierTransform) := by
      simp [Test.fmirror_multGL]; abel
    simp only [Sight.agrees_comp, Operator.fmirror_apply, e, fun i => congr μ.emb _ _ t t i (μ.map_leg₁ (m t i)), fun i => congr μ.emb _ _ t t i (μ.map_leg₂ (m t i))]
    have k : ∫ x, (-(multGL n a⁻¹ • φ.realPartFourierTransform)) x = -φ 0 := by simp only [Test.neg_apply, integral_neg, Test.integral_act]; simp
    exact ⟨fun u _ => second H t _ (by rw [k, u, neg_neg]), fun u _ => first H t _ (by rw [k, u, neg_zero])⟩
  | flow _ ξ ih =>
    simp only [Sight.agrees_comp, Operator.smul_apply, smul_sub, smul_comm (exp ξ),
      fun i => congr (Sht.flow _ n ξ) (Sht.leg₁ L n) (Sht.leg₁ L n) t (ξ + t) i (by rw [Sht.flow_leg₁ (m t i), add]),
      fun i => congr (Sht.flow _ n ξ) (Sht.leg₂ L n) (Sht.leg₂ L n) t (ξ + t) i (by rw [Sht.flow_leg₂ (m t i), add])]
    refine (ih (ξ + t) (exp ξ • φ)).imp ?_ ?_ <;> intro k u v <;> apply k <;> simp [integral_const_mul, u, v, exp_add]
  | act _ g ih =>
    simp only [Sight.agrees_comp, Operator.act_apply, comm g.2, fun i => congr (Sht.act _ g.1) (Sht.leg₁ L n) (Sht.leg₁ L n) t t i (Sht.act_leg₁ (m t i) _),
      fun i => congr (Sht.act _ g.1) (Sht.leg₂ L n) (Sht.leg₂ L n) t (log (absDet g.1) + t) i (by rw [Sht.act_leg₂ (m t i) g.2, add])]
    refine ⟨fun u v => (ih _ _).1 ?_ ?_, fun u v => (ih _ _).2 ?_ ?_⟩ <;> (try rw [Test.integral_act]) <;> simp [u, v, exp_add, exp_log (absDet_pos _)]

omit [NeZero n] in
theorem map_zero (i) : (x i).map (frob L 0) = x i := (congrArg matrixClass (flow_zero (legField_le_closure L n (h.mem i)))).trans (x i).matrixClass_rep

theorem isUnitOf_first : Sht.IsUnitOf l (fun i => (x i).map (Sht.leg₁ L n)) (anomalyExponent a) := fun s far => by
  simpa [h.map_zero, anomalyExponent, neg_add_eq_sub] using (h.agrees far 0 (-((multGL n a)⁻¹ • Chain.origin n))).1 (by simp)
    (by simp only [Test.neg_apply, integral_neg, Test.integral_act]; simp [Chain.integral_origin (NeZero.ne n)])

theorem isUnitOf_second : Sht.IsUnitOf l (fun i => (x i).map (Sht.leg₂ L n)) (anomalyExponent a).exponentFieldMirror := fun s far => by
  simpa [h.map_zero, anomalyExponent, ← map_inv, Test.fmirror_multGL] using (h.agrees far 0 (Test.mirror (Chain.origin n))).2 (by simp [Chain.integral_origin (NeZero.ne n)]) (by simp)

end Imitates
end
end FormsAsCovers.Graph

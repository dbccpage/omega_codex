import Gln.GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.EntryTimes

noncomputable section
namespace FormsAsCovers.Tests.Flat
open Grand Grand.𝔸 Grand.Chain Tube Filter Topology NumberField
open scoped Matrix
variable {n : ℕ} {c : Chain n} {g : Label n} {h : GL (Fin n) 𝔸}

theorem tendsto_frame : Tendsto (frame (n := n)) (𝓝 std) (𝓝 1) := by
  have e := (eventually_dist (n := n) n (r := 8⁻¹)).mono fun _ => val_frame
  have a : Tendsto (fun g : Label n => (frame g).1) (𝓝 std) (𝓝 1) :=
    (Continuous.tendsto' (f := fun g : Label n => (Matrix.of g)ᵀ) continuous_id.matrix_transpose _ _ (by simp [of_std])).congr' (EventuallyEq.symm e)
  have b := (continuousAt_matrix_inv 1 (by simp [continuousAt_inv₀])).tendsto.comp a
  exact Units.isEmbedding_embedProduct.tendsto_nhds_iff.2 (a.prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp (by simpa using! b)))

theorem eventually_commute (A : Matrix (Fin n) (Fin n) ℤ) :
    ∀ᶠ g in 𝓝 std, ∀ c k, IsInt k A → Keeps c k → Stays (seen c g) → Commute (frame g).1 (A.map Int.cast) := by
  have near i : ∀ᶠ g in 𝓝 std, dist (comb g (A.map Int.cast *ᵥ Pi.single i 1)) (A.map Int.cast *ᵥ g i) < 2⁻¹ :=
    (Continuous.tendsto' (by fun_prop) _ 0 (by rw [comb_std]; exact dist_self _)).eventually_lt_const (by norm_num)
  filter_upwards [eventually_all.2 near, eventually_dist (n := n) n (r := 8⁻¹)] with g near d c k (e : _ = _) K s
  obtain ⟨a, S, -⟩ := exists_spans s d
  refine Matrix.ext_of_mulVec_single fun i => ?_
  simp only [← Matrix.mulVec_mulVec, frame_mulVec d, comb_single]
  refine ((S 1).clear le_rfl d).eq ?_ ?_ (S 1).lt (S 1).lt (near i)
  · simpa using! (S 1).comb_mem (k := (A · i)) (by simp)
  obtain ⟨x, m, r, f⟩ := (S 1).mem (Finset.mem_univ i)
  have T := (S 1).atomic (S 1).lt
  refine ⟨k.1 *ᵥ x, ?_, ?_, ?_⟩
  · simp only [Chain.group, T, ite_true] at m ⊢
    exact K _ (Function.invFunOn_mem T) x m
  · ext j
    have r l : (x l).1 = g i l := congrArg (· l) r
    simp [e, Matrix.mulVec, dotProduct, Prod.fst_sum, r]
  · rw [mem_lattice] at f ⊢
    exact fun j => by simpa [e, Matrix.mulVec, dotProduct, Prod.snd_sum] using sum_mem (t := .univ) fun l _ => zsmul_mem (f l) (A j l)

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))]

def frameOf (g : Label n) : GL (Fin n) 𝔸 := reframe (Chain.join (frame g) 1)

theorem view_frameOf : view c (h * frameOf g) = seen (view c h) g := view_reframe

theorem tendsto_frameOf : Tendsto (frameOf (n := n)) (𝓝 std) (𝓝 1) :=
  (Continuous.tendsto' (f := fun k => reframe (Chain.join k 1)) (by simp only [reframe, MulAut.conj_apply, Chain.join]; fun_prop) 1 1
    (by simp [Chain.join])).comp tendsto_frame

theorem eventually_linear : ∀ᶠ g in 𝓝 std, ∀ (c : Chain n), c.IsFixed → ∀ h ∈ linearGL n, Stays (seen (view c h) g) → frameOf g ∈ linearGL n := by
  obtain ⟨S, e⟩ := Module.Finite.fg_top (R := ℤ) (M := 𝓞 (Fld n))
  filter_upwards [S.eventually_all.2 fun a _ => eventually_commute (toInt (coords n).vec (a • 1))] with g H c f h m s
  let φ (a : 𝓞 (Fld n)) := (Int.castRingHom ℝ).mapMatrix (toInt (coords n).vec (a • 1))
  have key a (k : a ∈ Submodule.span ℤ S) : Commute (frame g).1 (φ a) := by
    induction k using Submodule.span_induction with
    | mem a k =>
      obtain rfl | z := eq_or_ne a 0
      · simp [φ]
      exact H a k _ _ (isInt_mult (b := .mk0 (a : Fld n) (by simpa using z)) rfl)
        (conj_mult m _ ▸ (keeps_mult f (by simpa [seen] using s.sharp) (a := a) rfl).conj _) s
    | zero => simp [φ]
    | add _ _ _ _ a b => simpa only [φ, add_smul, map_add] using a.add_right b
    | smul k _ _ a => simpa only [φ, smul_assoc, map_zsmul] using a.smul_right k
  refine reframe_mem fun a => Matrix.ext fun i j => Prod.ext ?_ ?_
  · simpa [φ, Matrix.mul_apply, Prod.fst_sum, Chain.join, joinGL] using congrFun₂ (key a (e ▸ trivial)) i j
  · simp [Matrix.mul_apply, Prod.snd_sum, Chain.join, joinGL, Matrix.one_apply]

theorem eventually_frame (m : h ∈ linearGL n) {N} (k : N ∈ 𝓝 h) : ∀ᶠ g in 𝓝 std, ∀ c : Chain n, c.IsFixed → Stays (seen (view c h) g) →
    ∃ k ∈ N, k ∈ linearGL n ∧ view c k = seen (view c h) g := by
  filter_upwards [eventually_linear (n := n), tendsto_frameOf.const_mul h (by rwa [mul_one])] with g a b c f s
  exact ⟨_, b, mul_mem m (a c f h m s), view_frameOf⟩

theorem eventually_label (h : GL (Fin n) 𝔸) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ k in 𝓝 h, ∃ (g : Label n) (u : GL (Fin n) Zhat), dist g std ≤ ε ∧ ∀ c : Chain n, view c k = Chain.join 1 u • seen (view c h) g := by
  have a : Tendsto (fun k => reframe.symm (h⁻¹ * k)) (𝓝 h) (𝓝 1) :=
    Continuous.tendsto' (by simp only [reframe, MulAut.conj_symm_apply]; exact ((continuous_const_mul _).const_mul _).mul_const _) _ _ (by simp)
  have b : Tendsto (fun k : GL (Fin n) 𝔸 => Matrix.of.symm (realGL k).1ᵀ) (𝓝 1) (𝓝 std) :=
    (Units.continuous_val.comp continuous_realGL).matrix_transpose.tendsto' _ _ (by simpa using! of_std.symm)
  filter_upwards [(b.comp a).eventually (eventually_dist 1 pos), (b.comp a).eventually (eventually_dist n (r := 8⁻¹)),
    a ((isOpen_integralGL.preimage continuous_finiteGL).mem_nhds (by simp))] with k d d' ⟨u, e⟩
  refine ⟨_, u⁻¹, (one_mul _).ge.trans d, fun c => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = h * reframe k' := ⟨reframe.symm (h⁻¹ * k), by simp⟩
  simp only [Function.comp, inv_mul_cancel_left, MulEquiv.symm_apply_apply] at d' e ⊢
  rw [view_reframe, seen, ← mul_smul, show frame (Matrix.of.symm (realGL k).1ᵀ) = realGL k from Units.ext (val_frame d')]
  simp only [Chain.join, joinGL_inv, joinGL_mul, map_inv, map_one, inv_one, one_mul, mul_one, e]
  rw [← joinGL_inv, joinGL_parts]

end FormsAsCovers.Tests.Flat

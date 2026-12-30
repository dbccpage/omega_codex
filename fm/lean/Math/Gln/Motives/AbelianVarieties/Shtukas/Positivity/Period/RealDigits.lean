import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.ChangeOfFrame
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.Boxes
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.TwoAdicParts
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Positive.Setting.Digits
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology TensorProduct Matrix
variable {W : HeightedPlaceSystem} {I : Index} {m : Motive} (S : Setting W I m) {s s' : I → ℝ} {τ : ℝ}

theorem top_ge : 2 * (S.a : ℝ) + 100 ≤ S.top ∧ (12 : ℝ) ≤ S.a := by exact_mod_cast And.intro S.flags.le_top S.twelve_le

theorem in_window (W : HeightedPlaceSystem) (x : I → ℝ) :
    ∀ᶠ ω in I.nearly fun i => windowLaw W (x i), ∀ᶠ i in I.𝒰, W.char (ω i) ∈ Galois.window ∅ (x i) := by
  refine Index.nearly_of_ae (p := fun i ω => W.char ω ∈ Galois.window ∅ (x i)) (.of_forall fun i => ?_)
  refine (ae_withDensity_iff ((measurable_from_top (f := fun q : ℕ =>
    if q ∈ Galois.window ∅ (x i) then ENNReal.ofReal (Real.log q / q) else 0)).comp W.law.measurable.fst)).2
    (.of_forall fun ω h => by_contra fun k => h (if_neg k))

variable [StateTheory] [HeightAverageLaws] [S.HasAverages]

theorem averages_rid_beta (τ : ℝ) : S.Averages S.rid (S.β τ) := HasAverages.averages _ (S.state_β _ τ)

theorem state_avg {a b} (hs : ∀ i, 0 < s i) (ha : S.Over a) (hb : S.Over b) (φ : W.Fibre I) (τ : ℝ) :
    φ.State (S.avg S.rid (S.β τ) (fun i => S.x i) s a b) :=
  (W.generic_finer φ).state ((averages_rid_beta S τ).state (.of_over hs ha hb))

theorem state_P (hs : ∀ i, 0 < s i) (φ : W.Fibre I) (τ : ℝ) : φ.State (S.P s τ) := state_avg S hs .one .one φ τ

theorem light_P (hs : ∀ i, 0 < s i) (τ : ℝ) : W.Light (S.P s τ) fun i => s i * I.U i :=
  (averages_rid_beta S τ).light (.of_over hs .one .one)

theorem mor_P (hs : ∀ i, 0 < s i) (φ : W.Fibre I) {c : I → ℤ} {b τ' : ℝ} (h : I.SizeLE (fun i => c i) b) (hb : 0 ≤ b)
    (h0 : 0 ≤ τ) (le : τ + b ≤ τ') (hi : τ + b ≤ 100 * S.top) : φ.Mor (S.P s τ) (S.P s τ') fun i => c i • .id _ := by
  refine (W.generic_finer φ).mor (((averages_rid_beta S τ).frame (C := 1) (c := c) (Θ₂ := fun _ => .id) (Θ := fun _ => (1 : Matrix (Fin S.k) (Fin S.k) ℝ))
    (N := fun i => diagonal fun _ => c i) (.of_over hs .one .one) (.of_over hs .one .one) (S.state_β _ τ') hb
    (fun z hz => S.mor_β _ hz h0 le hi) h (.of_forall fun i l l' => ?_) (by simp) (by simp)).of_eq (.of_forall fun i => ?_))
  · by_cases e : l = l' <;> simp [e, Matrix.one_apply]
  · rw [← map_zsmul_id, conj_rid]
    congr 1
    refine LinearMap.ext fun y => Prod.ext (by simp [turn]) (funext fun l => ?_)
    simp [turn]

theorem morphism_realCoordinate (hs : ∀ i, 0 < s i) (φ : W.Fibre I) (h0 : 0 ≤ τ) (hi : τ + 3 ≤ 100 * S.top) (l : Fin S.k) :
    φ.Mor (S.P s τ) (S.β (τ + 3)) (S.flags.yr l) := by
  have key (ψ : W.Fibre I) (z : I → S.A) (c : I → ℤ) (e : ∀ i, (z i).2 l = c i) (h : I.SizeLE (fun i => c i) 3) :
      ψ.Mor (S.β τ) (S.β (τ + 3)) fun i => (S.flags.yr l i).comp (S.dir S.rid i (z i)) := by
    refine (S.mor_β ψ h h0 le_rfl hi).of_eq (.of_forall fun i => ?_)
    rw [← map_zsmul_id, dir_rid, Flags.yr, ← Res.map_comp]
    congr 1
    ext
    simp [e]
  refine (W.generic_finer φ).mor ((averages_rid_beta S τ).out (.of_over hs .one .one) (S.state_β _ _) (S.light_β _ _)
    (.of_forall fun _ => le_rfl) ?_)
  filter_upwards [in_window W fun i => S.x i] with ω hω _
  refine ⟨fun l' => key _ _ (fun _ => if l = l' then 1 else 0) (by simp [unit, Pi.single_apply])
    (Index.SizeLE.mono (Index.SizeLE.const _) (by norm_num)), key _ _ _ (fun _ => rfl) ?_⟩
  refine (S.size_M.sizeLE.const_mul (Real.exp (1 / 2) + 1)).of_le (hω.mono fun i h => ?_)
  have hM : (1 : ℝ) ≤ S.M i := by exact_mod_cast S.M_pos i
  have hu : (W.char (ω i) : ℝ) / S.x i ≤ Real.exp (1 / 2) :=
    (div_le_iff₀ (Nat.cast_pos.2 (S.x_pos i))).2 (Galois.mem_window.1 h).2.2.2
  generalize ((1 : I → S.X.Γ) i * S.X.lab (ω i) * (1 : I → S.X.Γ) i).1 = g
  have hg : |S.flat (S.F.π g) l| ≤ 1 := abs_le_one_of_orthogonal (S.F.orthogonal g) _ _
  have : |S.M i * (W.char (ω i) / S.x i) * S.flat (S.F.π g) l| ≤ S.M i * Real.exp (1 / 2) * 1 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    gcongr
  generalize (S.M i * (W.char (ω i) / S.x i) * S.flat (S.F.π g) l : ℝ) = r at this
  linarith [abs_sub_abs_le_abs_sub (round r : ℝ) r, abs_sub_comm (round r : ℝ) r, abs_sub_round r]

theorem mor_axis (hs : ∀ i, 0 < s i) (φ : W.Fibre I) (τ : ℝ) (l) : φ.Mor (S.β τ) (S.P s τ) (S.axis l) :=
  (W.generic_finer φ).mor ((averages_rid_beta S τ).into l (.of_over hs .one .one) (S.light_β _ _))

variable [ElementFunctorNoiseTheory] {φ : W.Fibre I}

theorem le_real (hs : ∀ i, 0 < s i) (φ : W.Fibre I) {τ : ℕ} (hi : (τ : ℝ) + 3 ≤ 100 * S.top) :
    φ.N (S.P s τ) ≤ S.flags.real φ (τ + 3) := le_iInf fun l y hy => by
  simpa using ((state_P S hs φ τ).mor_iff (S.state_β φ _)).1 (morphism_realCoordinate S hs φ τ.cast_nonneg hi l) y hy

theorem real_le (hs : ∀ i, 0 < s i) (φ : W.Fibre I) (τ : ℕ) :
    S.flags.real φ τ ⊓ (φ.hom S.flags.y₂).ker ≤ φ.N (S.P s τ) :=
  (S.real_eq φ τ).trans_le <| Finset.sup_le fun l _ => AddSubgroup.map_le_iff_le_comap.2 <|
    ((S.state_β φ _).mor_iff (state_P S hs φ τ)).1 (mor_axis S hs φ τ l)

omit [StateTheory] [HeightAverageLaws] [S.HasAverages] in
theorem yr_turn_eq_sum (Θ : I → m.O →ₗ[ℤ_[2]] m.O) (N : I → Matrix (Fin S.k) (Fin S.k) ℤ) (l) (y) :
    φ.hom (S.flags.yr l) (φ.hom (fun i => Res.map (S.n i) (S.turn (Θ i) (N i))) y) =
      ∑ l', times φ (fun i => N i l l') (φ.hom (S.flags.yr l') y) := by
  simp only [times, Fibre.hom_hom, ← Fibre.hom_sum]
  congr 2
  funext i
  simp only [← map_zsmul_id, Flags.yr, ← Res.map_comp, ← Res.map_sum]
  congr 1
  exact LinearMap.ext fun y => by simp [turn, mulVec, dotProduct]

omit [StateTheory] [HeightAverageLaws] [S.HasAverages] in
theorem y₂_turn (c : I → ℤ) (g : I → GalQ) (N : I → Matrix (Fin S.k) (Fin S.k) ℤ) (y) :
    φ.hom S.flags.y₂ (φ.hom (fun i => Res.map (S.n i) (S.turn (c i • m.V.conj (g i)) (N i))) y) =
      times φ c (φ.hom (S.flags.conj g) (φ.hom S.flags.y₂ y)) := by
  simp only [times, Fibre.hom_hom]
  congr 2
  funext i
  simp only [← map_zsmul_id, Flags.y₂, Flags.conj, ← Res.map_comp]
  rfl

theorem both {γ d : I → S.X.Γ} {τ : ℕ} {Θ : I → Matrix (Fin S.k) (Fin S.k) ℝ} (hs : ∀ i, 0 < s i) (hs' : ∀ i, 0 < s' i)
    (hγ : S.Keeps γ) (hd : S.Keeps d) (le : τ ≤ 3 * S.top)
    (hΘ : ∀ᶠ i in I.𝒰, Θ i = S.twoSidedMulMatrix₂ (S.F.π (d i).1) (S.F.π (d i).1⁻¹))
    (h : φ.Same (S.avg S.rid (S.β (τ + 6)) (fun i => S.x i) s' (γ * d) (γ * d)⁻¹)
      (S.avg S.rid (S.β (τ + 6)) (fun i => S.x i) s γ γ⁻¹)) :
    ∀ y' ∈ φ.N (S.P s' τ), ∃ y ∈ φ.N (S.P s (τ + 12 : ℕ)),
      φ.hom S.flags.y₂ y = times φ (fun i => (S.M i : ℤ) ^ 4) (φ.hom (S.flags.conj fun i => (d i).2) (φ.hom S.flags.y₂ y')) ∧
      ∀ l, φ.hom (S.flags.yr l) y =
        ∑ l', times φ (fun i => round (((S.M i : ℤ) ^ 4 : ℤ) * Θ i l l')) (φ.hom (S.flags.yr l') y') := by
  intro y' hy'
  obtain ⟨t1, t2⟩ := top_ge S
  have le' : (τ : ℝ) ≤ 3 * S.top := by exact_mod_cast le
  have h0 : (0 : ℝ) ≤ τ := τ.cast_nonneg
  have k := hγ.mul hd
  have m1 := (averages_rid_beta S τ).step (S.state_β _ (τ + 6)) (fun z hz => S.mor_β _ hz h0 le_rfl (by linarith))
    (.of_over hs' .one .one) k k.inv (mul_one _).symm (one_mul _).symm
  have m2 := (averages_rid_beta S (τ + 6)).step (S.state_β _ (τ + 12 : ℕ))
    (fun z hz => S.mor_β _ hz (by linarith) (by push_cast; linarith) (by linarith))
    (.of_over hs hγ.over hγ.inv.over) hγ.inv hγ (inv_mul_cancel _).symm (inv_mul_cancel _).symm
  let N i := S.rounded i (γ⁻¹ i) (γ i) * S.rounded i ((γ * d) i) ((γ * d)⁻¹ i)
  let N' i : Matrix (Fin S.k) (Fin S.k) ℤ := .of fun l l' => round (((S.M i : ℤ) ^ 4 : ℤ) * Θ i l l')
  let T (N : I → Matrix (Fin S.k) (Fin S.k) ℤ) i := Res.map (S.n i) (S.turn ((S.M i : ℤ) ^ 4 • m.V.conj (d i).2) (N i))
  have m3 : φ.Mor (S.P s' τ) (S.P s (τ + 12 : ℕ)) (T N) := by
    refine (((W.generic_finer φ).mor m2).comp (((W.generic_finer φ).mor m1).congr (.refl _) h) (state_P S hs' φ _)
      (state_avg S hs hγ.over hγ.inv.over φ _) (state_P S hs φ _)).of_eq ?_
    filter_upwards [hγ.over, k.over] with i a b
    have e := m.V.conj_mul (inv_mem a.2) b.2
    rw [conj_rid, conj_rid, ← Res.map_comp, step, step, turn_comp]
    refine congrArg (fun f => Res.map (S.n i) (S.turn f (N i))) ?_
    rw [show (γ i).2⁻¹ * ((γ * d) i).2 = (d i).2 by simp] at e
    rw [e, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, ← pow_add, GalRep.conj, inv_inv]
    rfl
  have mem := ((state_P S hs' φ _).mor_iff (state_P S hs φ _)).1 m3 y' hy'
  refine ⟨φ.hom (T N') y', ?_, y₂_turn S _ _ _ _, fun l => yr_turn_eq_sum S _ _ _ _⟩
  rw [← sub_add_cancel (φ.hom (T N') y') (φ.hom (T N) y')]
  refine add_mem (real_le S hs φ _ (AddSubgroup.mem_inf.2 ⟨AddSubgroup.mem_iInf.2 fun l => ?_, ?_⟩)) mem
  · rw [AddSubgroup.mem_comap, map_sub, yr_turn_eq_sum, yr_turn_eq_sum, ← Finset.sum_sub_distrib]
    refine sum_mem fun l' _ => ?_
    have small : I.SizeLE (fun i => (N' i l l' - N i l l' : ℤ)) 6 := by
      refine ((sizeLE_of_intSize S.size_sq).const_mul (2 * S.k + 1)).of_le ?_
      filter_upwards [hγ, k, hΘ] with i a b e
      have r := S.rounded_mul i (γ⁻¹ i) (γ i) ((γ * d) i) ((γ * d)⁻¹ i) l l'
      rw [← S.F.map_mul (γ⁻¹ i).1 (inv_mem a.1) _ b.1, ← S.F.map_mul ((γ * d)⁻¹ i).1 (inv_mem b.1) _ a.1,
        show (γ⁻¹ i).1 * ((γ * d) i).1 = (d i).1 by simp, show ((γ * d)⁻¹ i).1 * (γ i).1 = (d i).1⁻¹ by simp, ← e] at r
      have hM : (1 : ℝ) ≤ (S.M i : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (S.M_pos i))
      have := abs_sub_round ((S.M i : ℝ) ^ 4 * Θ i l l')
      simp only [N', N, of_apply, Int.cast_sub, Int.cast_pow, Int.cast_natCast]
      rw [abs_le] at this r ⊢
      constructor <;> linarith [r.1, r.2, this.1, this.2]
    have := S.times_β φ (τ := (τ + 3 : ℕ)) (τ' := (τ + 12 : ℕ)) small (by positivity) (by push_cast; linarith)
      (by push_cast; linarith) _ (AddSubgroup.mem_iInf.1 (le_real S hs' φ (by linarith) hy') l')
    simpa only [times, sub_smul, Fibre.hom_sub] using this
  · rw [AddMonoidHom.mem_ker, map_sub, y₂_turn, y₂_turn, sub_self]

theorem turns [Chebotarev] {c : I → S.X.G} {g : I → GalQ} (hs : ∀ i, 0 < s i) (hs' : ∀ i, 0 < s' i)
    (hd : S.Keeps fun i => (c i, g i))
    (same : ∀ τ : ℕ, ∃ γ, S.Keeps γ ∧ φ.Same (S.avg S.rid (S.β (τ + 6)) (fun i => S.x i) s γ γ⁻¹)
      (S.avg S.rid (S.β (τ + 6)) (fun i => S.x i) s' (γ * fun i => (c i, g i)) (γ * fun i => (c i, g i))⁻¹))
    (adic : ∀ τ : ℕ, φ.Mor (S.RescaledSpreadFlag s' τ) (S.RescaledSpreadFlag s τ) (S.flags.conj g) ∧ φ.Mor (S.RescaledSpreadFlag s τ) (S.RescaledSpreadFlag s' τ) (S.flags.conj g⁻¹)) :
    S.flags.Turns φ (fun i => (S.M i : ℤ) ^ 4) g (fun i => S.twoSidedMulMatrix₂ (S.F.π (c i)) (S.F.π (c i)⁻¹)) s' s ∧
    S.flags.Turns φ (fun i => (S.M i : ℤ) ^ 4) g⁻¹ (fun i => (S.twoSidedMulMatrix₂ (S.F.π (c i)) (S.F.π (c i)⁻¹))ᵀ) s s' := by
  refine ⟨⟨fun τ _ => ?_, fun τ le => ?_⟩, fun τ _ => ?_, fun τ le => ?_⟩
  · exact ((S.state_rescaledSpreadFlag hs' φ τ).mor_iff (S.state_rescaledSpreadFlag hs φ τ)).1 (adic τ).1
  · obtain ⟨γ, hγ, h⟩ := same τ
    have := both S hs hs' hγ hd le (.of_forall fun _ => rfl) h.symm
    dsimp only at this ⊢
    exact this
  · exact ((S.state_rescaledSpreadFlag hs φ τ).mor_iff (S.state_rescaledSpreadFlag hs' φ τ)).1 (adic τ).2
  · obtain ⟨γ, hγ, h⟩ := same τ
    have := both S (φ := φ) (Θ := fun i => (S.twoSidedMulMatrix₂ (S.F.π (c i)) (S.F.π (c i)⁻¹))ᵀ) hs' hs (hγ.mul hd) hd.inv le
      (hd.mono fun i h => (congrArg₂ S.twoSidedMulMatrix₂ (S.π_inv h.1) (S.π_inv (inv_mem h.1))).symm) (by rwa [mul_inv_cancel_right])
    simp only [Pi.inv_apply, Prod.inv_mk, ← Pi.inv_def] at this ⊢
    exact this

theorem periodic [Chebotarev] (ret : S.TwoAdicPartFormula) (tame : ¬S.X.Wild S.K S.p) : S.flags.Periodic S.p := by
  obtain ⟨-, c, per, hc⟩ := (S.cover.prime S.prime (S.F.ramified ▸ S.notMem)).resolve_left tame
  obtain ⟨f, hf, hc⟩ := hc _ _ S.F.sees m.V.isOpen_G fun v σ h k => (m.V.unram v σ (S.F.ramified ▸ h) k).1
  let L := m.V.ker (m.V.expo + 1)
  have : Finite (GalQ ⧸ L) := L.quotient_finite_of_isOpen (m.V.isOpen_ker _)
  have : L.FiniteIndex := L.finiteIndex_of_finite_quotient
  have pos : 1 ≤ L.normalCore.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  let c' ω j := c ω (f * L.normalCore.index * j)
  refine ⟨f * L.normalCore.index, fun i => (S.M i : ℤ) ^ 4, S.K * S.a + 1,
    fun ω j => S.twoSidedMulMatrix₂ (S.F.π (c' ω j)) (S.F.π (c' ω j)⁻¹), Nat.mul_pos hf pos, ?_, fun _ _ => S.twoSidedMul_orthogonal _ _,
    fun s hs s1 => ?_⟩
  · simpa [Index.IntSize, ← pow_add, show (6 + 6 : ℝ) = 12 by norm_num] using Index.HasSize.mul S.size_sq S.size_sq
  have mod : I.Moderate s := ((Index.SizeLE.const 1).of_le (.of_forall fun i => (abs_of_pos (hs i)).trans_le (s1 i))).moderate
  have finer {ω} {Δ Δ' : I → ℝ} (p : ∀ i, 0 < Δ' i) (h : I.SizeLE (fun i => min (s i) 1 / Δ' i) (S.K * S.a))
      (le : ∀ i, Δ i ≤ s i * Real.exp (-(S.K * S.a + 1) * I.U i)) : (W.fibre I ω Δ').Finer (W.fibre I ω Δ) := by
    refine W.fibre_finer ω 1 zero_le_one ((h _ (lt_add_one _)).mono fun i h => (le i).trans ?_)
    have := (div_le_iff₀' (p i)).1 ((le_abs_self _).trans h)
    rw [min_eq_left (s1 i)] at this
    rwa [neg_mul, Real.exp_neg, one_mul, mul_inv_le_iff₀ (Real.exp_pos _)]
  choose Δ₁ p₁ z₁ h₁ using fun τ : ℕ => per (averages_rid_beta S (τ + 6)).regular ((averages_rid_beta S (τ + 6)).neutral (S.height_β _)) S.size_x
    (by linarith [S.large, S.cover.one_le]) hs mod
  choose Δ₂ p₂ z₂ h₂ using fun τ : ℕ => ret c per s τ hs mod
  have h₃ := Index.nearly_of_ae (I := I) (μ := fun _ => W.above S.p) (.of_forall fun _ => hc)
  filter_upwards [eventually_countable_forall.2 h₁, eventually_countable_forall.2 h₂, h₃] with ω h₁ h₂ h₃ _ Δ hΔ j hj s' g
  have hs' i : 0 < s' i := mul_pos (pow_pos (Nat.cast_pos.2 S.prime.pos) _) (hs i)
  have hj' i : 1 ≤ f * L.normalCore.index * j i := Nat.mul_pos (Nat.mul_pos hf pos) (hj i)
  have hg i : g i ∈ L := by
    simp only [g, pow_mul]
    exact pow_mem (L.normalCore_le (L.normalCore.pow_index_mem _)) _
  let d : I → S.X.Γ := fun i => (c' (ω i) (j i), g i)
  have hd : S.Keeps d := h₃.mono fun i h => ⟨by simpa only [d, c', mul_assoc] using h _ (Nat.mul_pos pos (hj i)), hg i⟩
  have same (τ : ℕ) : ∃ γ, S.Keeps γ ∧ (W.fibre I ω Δ).Same (S.avg S.rid (S.β (τ + 6)) (fun i => S.x i) s γ γ⁻¹)
      (S.avg S.rid (S.β (τ + 6)) (fun i => S.x i) s' (γ * d) (γ * d)⁻¹) :=
    let ⟨γ, t, h⟩ := h₁ τ _ hj'
    ⟨γ, .of_tendsto t, (finer (p₁ τ) (z₁ τ) hΔ).same h⟩
  refine turns S (c := fun i => c' (ω i) (j i)) (g := g) hs hs' hd same fun τ => ?_
  obtain ⟨a, b⟩ := h₂ τ _ hj' (.of_forall hg)
  exact ⟨(finer (p₂ τ) (z₂ τ) hΔ).mor a, (finer (p₂ τ) (z₂ τ) hΔ).mor b⟩

end ShtukaTheory.Positive.Setting.Digits

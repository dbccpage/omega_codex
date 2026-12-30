import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Joining.MeanOverPrimes
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.RandomBranchSample.Basic
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Barycentre.Main
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Frame.SumIntersectionWords
import Gln.Reciprocity.FontaineMazur.Ground.Product.Reduction

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

namespace Joining

open Bundle

variable {Λ : DepthSpace} {G : Ground Λ} (P : PrimeDepths Λ) (𝓠 : Filter ℕ) (d : ℝ) (i : Spot)

def depth : Λ := (exp (-d) * exp i.u) • P i.p

theorem depth_pos : 0 < depth P d i :=
  Depth.pos_of_size_pos (depth_nonneg P _ (by positivity))
    ((mul_pos (by positivity) (log_prime_pos i.prime)).trans_eq (size_depth i.prime).symm)

variable (G) in
abbrev Residue := G.Red (depth_pos P d i)

def res (S : G.Sub) : Residue G P d i := G.reduce (depth_pos P d i) S

def limVal (W : ℝ → G.Sub) : ℝ := limUnder atTop fun u => val (W u)

def probe (y : ℝ → G.Sub) (Z : Residue G P d i) : Residue G P d i :=
  res P d i (G.tensor.left (y i.high)) ⊓ G.tensor.redRight _ Z

structure Stands (τ t : ℝ) (y W : ℝ → G.Sub) (Z : ∀ i, Residue G P d i) : Prop where
  algebraic : Algebraic P atTop 𝓠 W
  holds : ∀ᶠ i in late, relVal (probe P d i y (Z i)) (res P d i (W i.u)) ≤ τ * t
  le : limVal W ≤ mean (fun i => val (Z i)) + τ

variable {P 𝓠 d i} {σ τ τ' t ε : ℝ} {Q : Set ℕ} {y A W W' : ℝ → G.Sub} {Z Z' : ∀ i, Residue G P d i}

theorem val_res (S : G.Sub) : val (res P d i S) = val S := val_reduce ..

theorem relVal_res (S T : G.Sub) : relVal (res P d i S) (res P d i T) = relAt P i.p (exp (-d) * exp i.u) S T :=
  (relVal_reduce ..).trans (by rw [depth, size_depth i.prime, relAt])

theorem val_residue_le (Z : Residue G P d i) : val Z ≤ 1 := (val_mono le_top).trans (Red.val_top.trans G.dim_eq).le

theorem hasMean_val (Z : ∀ i, Residue G P d i) : HasMean (fun i => val (Z i)) (mean fun i => val (Z i)) :=
  .of_bounded (fun _ => CompleteMetricLattice.val_nonneg _) fun _ => val_residue_le _

theorem hasMean_relVal (Z Z' : ∀ i, Residue G P d i) :
    HasMean (fun i => relVal (Z i) (Z' i)) (mean fun i => relVal (Z i) (Z' i)) :=
  .of_bounded (fun _ => relVal_nonneg ..) fun _ => (sub_le_self _ (CompleteMetricLattice.val_nonneg _)).trans (val_residue_le _)

theorem eventually_relVal_res_le (h : Invariant P atTop Q ε W) :
    ∀ᶠ d in atTop, ∀ᶠ i in late, i.p ∈ Q → relVal (res P d i (W i.high)) (res P d i (W i.u)) ≤ ε := by
  obtain ⟨θ, hθ, h⟩ := h
  filter_upwards [tendsto_exp_neg_atTop_nhds_zero.eventually_le_const hθ] with d hd
  filter_upwards [tendsto_low.eventually h, tendsto_prime.eventually_ge_atTop θ⁻¹] with i h large mem
  rw [relVal_res]
  exact relAt_le_distAt'.trans ((distAt_mono_depth (by gcongr)).trans (h.distAt_le _ mem large))

theorem eventually_res_inf (h : Tame P atTop W) (h' : Tame P atTop W') (hε : 0 < ε) (d : ℝ) :
    ∀ᶠ i in late, relVal (res P d i (W i.u) ⊓ res P d i (W' i.u)) (res P d i (W i.u ⊓ W' i.u)) ≤ ε := by
  obtain ⟨θ, -, h⟩ := tame_iff.1 h (ε / 4) (by positivity)
  obtain ⟨θ', -, h'⟩ := tame_iff.1 h' (ε / 4) (by positivity)
  filter_upwards [tendsto_low.eventually h, tendsto_low.eventually h',
    (tendsto_log.const_mul_atTop (by positivity : 0 < ε / 2 * exp (-d))).eventually_ge_atTop (θ⁻¹ + θ'⁻¹)] with i h h' large
  have pos := depth_pos P d i
  rw [Red.relVal_eq, div_le_iff₀ (size_pos pos)]
  refine (relVal_red_inf pos.le _ _).trans_le ((h.height.contact_le h'.height pos.le).trans ?_)
  rw [depth, size_depth i.prime, div_eq_mul_inv _ θ, div_eq_mul_inv _ θ']
  linarith [mul_le_mul_of_nonneg_left large (exp_pos i.u).le]

variable [IsThick 𝓠]

theorem tendsto_limVal (h : Algebraic P atTop 𝓠 W) : Tendsto (fun u => val (W u)) atTop (𝓝 (limVal W)) :=
  tendsto_nhds_limUnder h.exists_tendsto_val

theorem mean_res (h : Algebraic P atTop 𝓠 W) {f : Spot → ℝ} (lim : Tendsto f late atTop) :
    mean (fun i => val (res P d i (W (f i)))) = limVal W := by
  simp only [val_res]
  exact (HasMean.of_tendsto ((tendsto_limVal h).comp lim)).mean_eq

theorem mean_sample_le (base : G.HasBaseCurve P) (hy : IsSample P σ t y) (hW : Algebraic P atTop 𝓠 W) (d : ℝ) :
    mean (fun i => val (res P d i (G.tensor.left (y i.high)) ⊓ res P d i (W i.u))) ≤ t * (limVal W + σ) := by
  have ht := hy.pos
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt hη (10 * t + 11)
  obtain ⟨θ, -, height⟩ := tame_iff.1 hy.tame.left ε hε
  obtain ⟨r, hr, steady⟩ := tame_iff.1 hW.tame ε hε
  have key : ∀ᶠ k in ranges, average (fun _ => 1) k ≤ 1 + ε →
      average (fun i => val (res P d i (G.tensor.left (y i.high)) ⊓ res P d i (W i.u))) k ≤
        t * (average (fun i => val (W i.u)) k + σ) + η := eventually_ranges <| by
    filter_upwards [exists_barycentre base (exp_pos (-d)) hε θ⁻¹] with L hL
    filter_upwards [IsRange.forall_ge steady] with a steady
    obtain ⟨R, hR, bary⟩ := hL a W ⟨r, hr, fun u hu => (steady u hu.1).dist_le⟩
    filter_upwards [bary, height, hy.semistable_rename (IndexRelabelling.even.trans IndexRelabelling.even) hR] with x bary height semi total
    rw [← G.rename_rename_sub, ← G.left_eq] at semi
    have holds := bary.2 _ (height.height.mono le_rfl (div_eq_inv_mul ..).le)
    rw [relVal, Tensor.val_left, G.dim_eq, mul_one] at holds
    have one := mul_le_mul_of_nonneg_right (Sample.val_le_one (G.tensor.left (y x))) hε.le
    replace total := mul_le_mul_of_nonneg_left total (CompleteMetricLattice.val_nonneg (G.tensor.left (y x)))
    have sum := average_add (fun i => val (res P d i (G.tensor.left (y i.high)) ⊓ res P d i (W i.u)))
      (fun i => relVal (res P d i (G.tensor.left (y i.high))) (res P d i (W i.u))) (L, a, x)
    rw [average_eq (fun _ _ => val (G.tensor.left (y x)) * 1) fun i h => by rw [relVal, val_res, h]; ring,
      average_eq (f := fun i => relVal _ _) (fun p u => relAt P p (exp (-d) * exp u) (G.tensor.left (y x)) (W u))
        fun i h => by rw [relVal_res, h],
      ← average_eq (f := fun _ => val (G.tensor.left (y x)) * 1) _ fun _ _ => rfl, average_mul] at sum
    rw [average_eq (f := fun i => val (W i.u)) (fun _ u => val (W u)) fun _ _ => rfl]
    linarith [mul_le_mul_of_nonneg_left bary.1 ht.le]
  have lim : Tendsto (average fun i => val (W i.u)) ranges (𝓝 (limVal W)) :=
    HasMean.of_tendsto ((tendsto_limVal hW).comp tendsto_low)
  exact le_of_tendsto_of_tendsto (hasMean_val _) (((lim.add_const σ).const_mul t).add_const η)
    ((Tendsto.eventually_le_const (lt_add_of_pos_right 1 hε) hasMean_one).mp key)

theorem mean_le_of_holds (base : G.HasBaseCurve P) (hy : IsSample P σ t y) (hW : Algebraic P atTop 𝓠 W)
    (holds : ∀ᶠ i in late, relVal (probe P d i y (Z i)) (res P d i (W i.u)) ≤ τ * t) :
    mean (fun i => val (Z i)) ≤ limVal W + τ + 2 * σ := by
  have key := ((hasMean_val Z).const_mul t).le ((hasMean_val fun i =>
      res P d i (G.tensor.left (y i.high)) ⊓ res P d i (W i.u)).add (.const ((σ + τ) * t))) <| by
    filter_upwards [holds, tendsto_high.eventually hy.le_val] with i h large
    have le : val (probe P d i y (Z i) ⊓ res P d i (W i.u)) ≤ val (res P d i (G.tensor.left (y i.high)) ⊓ res P d i (W i.u)) :=
      val_mono (inf_le_inf_right _ inf_le_left)
    have eq : val (probe P d i y (Z i)) = val (y i.high) * val (Z i) := Tensor.val_reduce_inf_redRight ..
    rw [relVal] at h
    linarith [mul_le_mul_of_nonneg_right large (CompleteMetricLattice.val_nonneg (Z i)),
      mul_le_mul_of_nonneg_left (val_residue_le (Z i)) (mul_nonneg hy.nonneg hy.pos.le)]
  exact le_of_mul_le_mul_left (by linarith [mean_sample_le base hy hW d]) hy.pos

namespace Stands

theorem ge (h : Stands P 𝓠 d τ t y W Z) (base : G.HasBaseCurve P) (hy : IsSample P σ t y) :
    mean (fun i => val (Z i)) ≤ limVal W + τ + 2 * σ := mean_le_of_holds base hy h.algebraic h.holds

omit [IsThick 𝓠] in
theorem mono (h : Stands P 𝓠 d τ t y W Z) (pos : 0 < t) (le : τ ≤ τ') : Stands P 𝓠 d τ' t y W Z :=
  ⟨h.algebraic, h.holds.mono fun _ k => k.trans (by gcongr), h.le.trans (by gcongr)⟩

theorem right (hA : Algebraic P atTop 𝓠 A) (pos : 0 < t) (hτ : 0 ≤ τ) :
    Stands P 𝓠 d τ t y (fun u => G.tensor.right (A u)) fun i => res P d i (A i.u) := by
  refine ⟨hA.right, .of_forall fun i => ?_, ?_⟩
  · exact (relVal_nonpos_iff.2 (inf_le_right.trans (Tensor.reduce_right ..).ge)).trans (by positivity)
  · rw [mean_res hA tendsto_low]
    simpa only [limVal, G.right_eq, Embedding.val_sub, le_add_iff_nonneg_right]

theorem of_closes (hA : Algebraic P atTop 𝓠 A) (h : Closes P σ t y A W) (pos : 0 < t) (hσ : 0 < σ) :
    ∀ᶠ d in atTop, Stands P 𝓠 d (2 * σ) t y W fun i => res P d i (A i.high) := by
  filter_upwards [eventually_relVal_res_le (rational_iff.1 h.rational _ (mul_pos hσ pos))] with d near
  refine ⟨.of_rational h.rational, ?_, ?_⟩
  · filter_upwards [near, tendsto_high.eventually h.relVal_le] with i near holds
    have eq : res P d i (G.tensor.left (y i.high) ⊓ G.tensor.right (A i.high)) = probe P d i y (res P d i (A i.high)) :=
      eq_of_le_of_val_le (le_inf (reduce_mono _ inf_le_left) ((reduce_mono _ inf_le_right).trans (Tensor.reduce_right ..).le))
        ((Tensor.val_reduce_inf_redRight ..).le.trans (by rw [val_res, val_res, Tensor.val_inf]))
    rw [← eq, mul_assoc, two_mul]
    exact (relVal_triangle _ (res P d i (W i.high)) _).trans (add_le_add ((relVal_reduce_le ..).trans holds) (near trivial))
  · rw [mean_res hA tendsto_high]
    linarith [le_of_tendsto_of_tendsto (tendsto_limVal h.rational) ((tendsto_limVal hA).add_const σ) h.val_le]

theorem sup_and_inf (base : G.HasBaseCurve P) (hy : IsSample P σ t y) (hσ : 0 < σ) (le : σ ≤ τ)
    (h : Stands P 𝓠 d τ t y W Z) (h' : Stands P 𝓠 d τ t y W' Z') :
    Stands P 𝓠 d (7 * τ) t y (fun u => W u ⊔ W' u) (fun i => Z i ⊔ Z' i) ∧
      Stands P 𝓠 d (7 * τ) t y (fun u => W u ⊓ W' u) fun i => Z i ⊓ Z' i := by
  have pos := mul_pos (hσ.trans_le le) hy.pos
  have holds : ∀ᶠ i in late, relVal (probe P d i y (Z i ⊔ Z' i)) (res P d i (W i.u ⊔ W' i.u)) ≤ 3 * τ * t ∧
      relVal (probe P d i y (Z i ⊓ Z' i)) (res P d i (W i.u ⊓ W' i.u)) ≤ 3 * τ * t := by
    filter_upwards [h.holds, h'.holds, eventually_res_inf h.algebraic.tame h'.algebraic.tame pos d] with i k k' good
    have key := (relVal_inf_add_relVal_sup_le ..).trans (add_le_add k k')
    have sup : probe P d i y (Z i ⊔ Z' i) = probe P d i y (Z i) ⊔ probe P d i y (Z' i) := by
      rw [probe, SupHomClass.map_sup]; exact (Tensor.distributes_reduce ..).inf_sup
    have inf : probe P d i y (Z i ⊓ Z' i) = probe P d i y (Z i) ⊓ probe P d i y (Z' i) := by
      rw [probe, InfHomClass.map_inf]; exact inf_inf_distrib_left ..
    rw [← sup, ← inf] at key
    exact ⟨(relVal_mono le_rfl (sup_le (reduce_mono _ le_sup_left) (reduce_mono _ le_sup_right))).trans
        (((le_add_of_nonneg_left (relVal_nonneg ..)).trans key).trans (by linarith)),
      (relVal_triangle ..).trans ((add_le_add ((le_add_of_nonneg_right (relVal_nonneg ..)).trans key) good).trans (by linarith))⟩
  have sup := h.algebraic.sup h'.algebraic
  have inf := h.algebraic.inf h'.algebraic
  have s := mean_le_of_holds base hy sup (holds.mono fun _ => And.left)
  have i := mean_le_of_holds base hy inf (holds.mono fun _ => And.right)
  have generic := le_of_tendsto_of_tendsto' ((tendsto_limVal sup).add (tendsto_limVal inf))
    ((tendsto_limVal h.algebraic).add (tendsto_limVal h'.algebraic)) fun _ => (val_sup_add_val_inf ..).le
  have reduced := ((hasMean_val Z).add (hasMean_val Z')).le
    ((hasMean_val fun i => Z i ⊔ Z' i).add (hasMean_val fun i => Z i ⊓ Z' i)) (.of_forall fun _ => (val_sup_add_val_inf ..).ge)
  exact ⟨⟨sup, holds.mono fun _ k => k.1.trans (by linarith), by linarith [h.le, h'.le]⟩,
    inf, holds.mono fun _ k => k.2.trans (by linarith), by linarith [h.le, h'.le]⟩

end Stands

def loss {α : Type*} : Word α → ℝ
  | .sup Φ Ψ | .inf Φ Ψ => 7 * max (loss Φ) (loss Ψ)
  | _ => 1

theorem one_le_loss {α : Type*} (Φ : Word α) : 1 ≤ loss Φ := by
  induction Φ with
  | sup Φ Ψ h _ | inf Φ Ψ h _ => rw [loss]; linarith [le_max_left (loss Φ) (loss Ψ)]
  | _ => exact le_rfl

theorem Stands.word (base : G.HasBaseCurve P) (hy : IsSample P σ t y) (hσ : 0 < σ) (le : σ ≤ τ) {α : Type*} (Φ : Word α)
    {W : α → ℝ → G.Sub} {Z : α → ∀ d i, Residue G P d i} (h : ∀ k ∈ Φ.letters, ∀ᶠ d in atTop, Stands P 𝓠 d τ t y (W k) (Z k d)) :
    ∀ᶠ d in atTop, Stands P 𝓠 d (loss Φ * τ) t y (fun u => Φ.eval (W · u)) fun i => Φ.eval (Z · d i) := by
  have hτ := hσ.le.trans le
  induction Φ with
  | var a => simpa only [loss, one_mul, Word.eval] using h a (by simp)
  | bot => exact .of_forall fun d => by simpa [loss, res] using Stands.right (P := P) (𝓠 := 𝓠) (d := d) (y := y) .bot hy.pos hτ
  | top => exact .of_forall fun d => by simpa [loss, res] using Stands.right (P := P) (𝓠 := 𝓠) (d := d) (y := y) .top hy.pos hτ
  | sup Φ Ψ a b | inf Φ Ψ a b =>
    filter_upwards [a fun k hk => h k (by simp [hk]), b fun k hk => h k (by simp [hk])] with d a b
    obtain ⟨s, i⟩ := Stands.sup_and_inf base hy hσ (τ := max (loss Φ) (loss Ψ) * τ)
      (le.trans (le_mul_of_one_le_left hτ (le_max_of_le_left (one_le_loss Φ))))
      (a.mono hy.pos (mul_le_mul_of_nonneg_right (le_max_left ..) hτ))
      (b.mono hy.pos (mul_le_mul_of_nonneg_right (le_max_right ..) hτ))
    simp only [loss, mul_assoc, Word.eval]
    with_reducible assumption

end Joining

end FontaineMazurTheory.Monodromy

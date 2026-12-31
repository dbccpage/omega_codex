import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Separation.SetIntegrals
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Separation.SeparatingFunction
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.FrobeniusSubgroup.FaithfulAction
import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.Amplification

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

namespace Separation

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {K : Type} [Group K] [CompactGroup K] {V : Frobenius P K}
  {𝓠 : Filter ℕ} {𝓜 : Filter (Set K → ℝ → G.Sub)} {α e ε : ℝ} {p : ℕ}

theorem invariant_amplify (Θ : Amplifier G.toBundle G.toBundle α e) (hα : 0 < α) {A : ℝ → G.Sub} (h : Invariant P ⊤ ∅ (ε * α) A) :
    Invariant P ⊤ ∅ ε fun u => Θ.sub (A u) := by
  obtain ⟨θ, hθ, h⟩ := h
  have near {S T : G.Sub} (le : dist S T ≤ ε * α) : dist (Θ.sub S) (Θ.sub T) ≤ ε := (Θ.dist_le S T).trans ((div_le_iff₀ hα).2 le)
  refine .of_bounds (k := θ⁻¹ * α⁻¹) (N := 0) hθ hθ (h.mono fun u h => ⟨fun v hv => near (h.dist_le v hv), ?_, by simp⟩)
  obtain ⟨T, close, low⟩ := h.height
  exact ⟨Θ.sub T, near close, (Θ.degGE low).1, (Θ.degGE low).2.trans' (le_of_eq (by ring))⟩

theorem contact_amplify_le (Θ : Amplifier G.toBundle G.toBundle α e) {δ : Λ} (h : 0 < δ) {S T : G.Sub} (hε : 0 ≤ ε)
    (le : val (S ⊔ T) / α - 1 ≤ ε) : contact δ (Θ.sub S) (Θ.sub T) ≤ (meetDim h S T / α + e + ε) * size δ := by
  have pos := size_pos h
  have a := Θ.le_lengthMod' h.le S T
  have b : relVal (Θ.sub S) (Θ.sub T) ≤ val S / α := (sub_le_self _ (CompleteMetricLattice.val_nonneg _)).trans (Θ.val_le S)
  have c : lengthMod δ S T = size δ * (val S - meetDim h S T) := by rw [meetDim_eq, sub_sub_cancel, mul_div_cancel₀ _ pos.ne']
  rw [c, lengthMod_eq] at a
  linear_combination a + size δ * b + size δ * max_le hε le

variable (G V) in
structure Stage (n : ℕ) (e : ℝ) where
  Y : K → ℝ → G.Sub
  α : ℝ
  ρ : ℝ
  round : SimpleFunc K K
  Θ : Amplifier G.toBundle G.toBundle α e
  cover : V.IsCoverFun Y
  pos : 0 < α
  val_eq : ∀ κ u, val (Y κ u) = α
  parts : ∀ p ≤ n, p.Prime → V.Separates G p {1}ᶜ → Parts P p e (e * α) Y
  mesh_le : ρ ≤ e
  dist_le : ∀ x, dist (round x) x ≤ ρ
  near : ∀ x x', dist x x' ≤ 2 * ρ → ∀ u, relVal (Y x u) (Y x' u) ≤ e * α

theorem nonempty_stage [G.SplitPlaces] (gen : V.Generates 𝓠) (n : ℕ) (he : 0 < e) (le : e ≤ 1) : Nonempty (Stage G V n e) := by
  classical
  obtain ⟨Y, α, cover, pos, val_eq, parts⟩ := exists_parts (G := G) gen ((Finset.Iic n).filter fun p => p.Prime ∧ V.Separates G p {1}ᶜ)
    (fun p hp => (Finset.mem_filter.1 hp).2) he he le
  obtain ⟨ρ, hρ, near⟩ := cover.exists_modulus (mul_pos he pos)
  obtain ⟨r, hr⟩ := exists_rounding K (lt_min he (show 0 < ρ / 3 by positivity))
  obtain ⟨Θ⟩ := G.nonempty_amplifier pos he
  exact ⟨⟨Y, α, _, r, Θ, cover, pos, val_eq, fun p a b c => parts p (Finset.mem_filter.2 ⟨Finset.mem_Iic.2 a, b, c⟩), min_le_left _ _, hr,
    fun x x' le u => (relVal_le_of_dist_le (near x x' (by linarith [min_le_right e (ρ / 3)]) u).le).1⟩⟩

def Stage.marks {n : ℕ} (S : Stage G V n e) (Z : Set K → ℝ → G.Sub) (Ω : Set K) (u : ℝ) : G.Sub :=
  S.Θ.sub (integralOn (Z · u) S.round (S.Y · u) Ω)

variable {e : ℕ → ℝ} (S : ∀ n, Stage G V n (e n)) (lim : Tendsto e atTop (𝓝 0))

variable (𝓜) in
def newMarks : Filter (Set K → ℝ → G.Sub) := ((atTop : Filter ℕ).curry 𝓜).map fun i => (S i.1).marks i.2

theorem eventually_newMarks {R : (Set K → ℝ → G.Sub) → Prop} :
    (∀ᶠ Z in newMarks 𝓜 S, R Z) ↔ ∀ᶠ n in atTop, ∀ᶠ Z in 𝓜, R ((S n).marks Z) := Iff.rfl

include lim

theorem tendsto_val_amplify {T : ℕ → (Set K → ℝ → G.Sub) × ℝ → G.Sub} {a : ℝ} (le : a ≤ 1)
    (h : ∀ n, Tendsto (fun i => val (T n i)) (𝓜 ×ˢ ⊤) (𝓝 (a * (S n).α))) :
    Tendsto (fun i => val ((S i.1.1).Θ.sub (T i.1.1 (i.1.2, i.2)))) (((atTop : Filter ℕ).curry 𝓜) ×ˢ (⊤ : Filter ℝ)) (𝓝 a) := by
  have h (n) : Tendsto (fun i => val (T n i) / (S n).α) (𝓜 ×ˢ ⊤) (𝓝 a) := by simpa [(S n).pos.ne'] using (h n).div_const (S n).α
  have upper := Block.tendsto_curry_uniformly h tendsto_const_nhds
  have lower := Block.tendsto_curry_uniformly (b := a) (fun n => ((tendsto_const_nhds (x := (1 : ℝ))).min (h n)).sub_const (e n))
    (by simpa [le] using lim.const_sub a)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lower upper (fun i => (S _).Θ.le_val _) fun i => (S _).Θ.val_le _

theorem isMoving_newMarks (moving : IsMoving P 𝓜 volume) : IsMoving P (newMarks 𝓜 S) volume := by
  have := moving.neBot
  have : ((atTop : Filter ℕ).curry 𝓜).NeBot :=
    ⟨fun bot => by simpa using eventually_curry_iff.1 (eventually_false_iff_eq_bot.2 bot) |>.exists.choose_spec.exists⟩
  have one {Ω : Set K} (m : MeasurableSet Ω) := tendsto_val_amplify S lim measureReal_le_one fun n =>
    tendsto_val_integralOn moving.grading (S n).round (y := fun i k => (S n).Y k i.2) (fun _ _ => (S n).val_eq _ _) m
  refine .of_indexed (fun Ω m => fine_bot_iff.2 fun ε pos => eventually_curry_iff.2 (.of_forall fun n => ?_))
    (Block.asympGrading_of_relVal (fun _ m => one m) fun Ω Ω' m m' => ?_)
  · exact ((fine_integralOn moving (S n).cover (S n).round m).tame (mul_pos pos (S n).pos)).mono fun _ h => invariant_amplify (S n).Θ (S n).pos h
  · have two := tendsto_val_amplify S lim measureReal_le_one fun n =>
      tendsto_val_integralOn_sup moving.grading (S n).round (y := fun i k => (S n).Y k i.2) (fun _ _ => (S n).val_eq _ _) m m'
    rw [measureReal_diff' m']
    refine (two.sub (one m')).congr fun i => ?_
    rw [relVal_eq_val_sup_sub, SupHomClass.map_sup]; rfl

theorem moves_newMarks (moving : IsMoving P 𝓜 volume) (moves : V.Moves atTop 𝓜) : V.Moves atTop (newMarks 𝓜 S) := by
  intro C Ω Ω' hC hΩ hΩ' maps ε pos
  refine (eventually_newMarks S).2 ((lim.eventually_lt_const (half_pos pos)).mono fun n lt => ?_)
  have hα := (S n).pos
  have nonneg : 0 ≤ e n * (S n).α := mul_nonneg (dist_nonneg.trans (((S n).dist_le 1).trans (S n).mesh_le)) hα.le
  filter_upwards [Frobenius.lengthMod_le_of_modLE hC nonneg (mul_lt_mul_of_pos_right lt hα) fun g hg =>
    modLE_integralOn moving moves (S n).cover (S n).dist_le nonneg (S n).near hΩ.measurableSet hΩ'.measurableSet (maps g hg)] with Z h
  obtain ⟨θ, h, hθ : 0 < θ⟩ := (h.and self_mem_nhdsWithin).exists
  refine ⟨θ, hθ, h.mono fun p h u => ?_⟩
  have ht : 0 ≤ θ * exp u := by positivity
  have depth := smul_nonneg ht (V.above_nonneg p hC.measurableSet)
  rw [← add_halves ε, add_mul]
  refine ((S n).Θ.lengthMod_le depth _ _).trans (add_le_add ((div_le_iff₀ hα).2 ((h u).trans_eq (by ring)))
    (mul_le_mul lt.le ?_ (size_nonneg depth) (half_pos pos).le))
  rw [size_smul]
  exact mul_le_mul_of_nonneg_left (V.size_above_le p hC.measurableSet) ht

theorem separated_newMarks (moving : IsMoving P 𝓜 volume) (hp : p.Prime) (sep : V.Separates G p {1}ᶜ) :
    Separated P (newMarks 𝓜 S) (pure p) := by
  intro Ω m ε pos
  have hη : 0 < ε / 8 := by positivity
  obtain ⟨A, subA, hA, smallA⟩ := exists_isClosed_real_diff_lt volume m hη
  obtain ⟨B, subB, hB, smallB⟩ := exists_isClosed_real_diff_lt volume m.compl hη
  obtain ⟨ρ, hρ, far⟩ := (hA.prod hB).isCompact.exists_forall_le' (f := fun x : K × K => dist x.1 x.2) (a := 0)
    continuous_dist.continuousOn fun x hx => dist_pos.2 fun e => subB hx.2 (e ▸ subA hx.1)
  rw [eventually_newMarks]
  filter_upwards [eventually_ge_atTop p, lim.eventually_le_const hη, lim.eventually_le_const (show 0 < ρ / 3 by positivity)] with n late small fine
  have hα := (S n).pos
  have hy (i : (Set K → ℝ → G.Sub) × ℝ) (k : K) := (S n).val_eq k i.2
  obtain ⟨s, inA, mostA⟩ := exists_main_cells moving.grading (S n).round hy hα m hA.measurableSet subA smallA
  obtain ⟨s', inB, mostB⟩ := exists_main_cells moving.grading (S n).round hy hα m.compl hB.measurableSet subB smallB
  have whole := (((tendsto_val_integralOn_sup moving.grading (S n).round hy m m.compl).div_const (S n).α).sub_const 1).eventually_le_const
    (hη.trans_eq' (by simp [hα.ne']))
  filter_upwards [eventually_uniformly.1 mostA, eventually_uniformly.1 mostB, eventually_uniformly.1 whole] with Z mostA mostB whole
  refine eventually_pure.2 fun u t ht => ?_
  have h : 0 < t • P p := smul_depth_pos ht (P.pos hp)
  have parts := (S n).parts p late hp sep u t ht h s s' (fun k => Z (Ω ∩ (S n).round ⁻¹' {k}) u) (fun k => Z (Ωᶜ ∩ (S n).round ⁻¹' {k}) u)
    fun k hk k' hk' => by
      obtain ⟨x, hx, rfl⟩ := inA k hk
      obtain ⟨x', hx', rfl⟩ := inB k' hk'
      have : ρ ≤ dist x x' := far (x, x') ⟨hx, hx'⟩
      linarith [dist_triangle4 x ((S n).round x) ((S n).round x') x', (S n).dist_le x, (S n).dist_le x', (S n).mesh_le,
        dist_comm x ((S n).round x)]
  have nonneg (s : Finset K) (U : K → G.Sub) : 0 ≤ ∑ x ∈ s, val (U x) := Finset.sum_nonneg fun _ _ => CompleteMetricLattice.val_nonneg _
  replace parts := parts.trans (mul_le_mul (mul_le_mul_of_nonneg_right small hα.le) (add_le_add (mostA u).2 (mostB u).2)
    (add_nonneg (nonneg _ _) (nonneg _ _)) (by positivity))
  have meet := (div_le_iff₀ hα).2 (((meetDim_le_add h _ _ _ _).trans (add_le_add (add_le_add parts (mostA u).1) (mostB u).1)).trans_eq
    (show _ = 6 * (ε / 8) * (S n).α by ring))
  rw [← size_depth (P := P) hp]
  exact (contact_amplify_le (S n).Θ h hη.le (whole u)).trans (mul_le_mul_of_nonneg_right (by linarith) (size_pos h).le)

end Separation

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {K : Type} [Group K] [CompactGroup K] {V : Frobenius P K} {𝓠 : Filter ℕ}

open Separation in
theorem Frobenius.IsCover.exists_separated [G.SplitPlaces] (h : V.IsCover G 𝓠) :
    ∃ 𝓜 : Filter (Set K → ℝ → G.Sub), IsMoving P 𝓜 volume ∧ V.Moves atTop 𝓜 ∧
      ∀ p, p.Prime → V.Separates G p {1}ᶜ → Separated P 𝓜 (pure p) := by
  obtain ⟨𝓜, moving, moves⟩ := h.marks
  obtain ⟨e, -, mem, lim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ)
  have S (n : ℕ) : Stage G V n (e n) := (nonempty_stage h.1 n (mem n).1 (mem n).2.le).some
  exact ⟨_, isMoving_newMarks S lim moving, moves_newMarks S lim moving moves, fun _ => separated_newMarks S lim moving⟩

end FontaineMazurTheory.Monodromy

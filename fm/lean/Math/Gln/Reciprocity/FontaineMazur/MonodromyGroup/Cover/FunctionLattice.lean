import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Family.Lattice
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Marks.MarksNearFrobenius

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

open Metric

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {K : Type} [Group K] [CompactGroup K] {V : Frobenius P K}
  {𝓠 : Filter ℕ} {p : ℕ} {y z : K → ℝ → G.Sub}

namespace Frobenius

theorem IsCoverFun.modSame (hy : V.IsCoverFun y) (g κ : K) :
    ModSame (V.pieces (⊤ : Filter Unit) atTop g) (fun m => y κ m.u) fun m => y (g * κ) m.next := hy.congruent.modSame _ g κ

theorem isCoverFun_of_modSame (continuous : UniformEquicontinuous fun u κ => y κ u) (tame : ∀ κ, Tame P ⊤ (y κ))
    (h : ∀ g κ : K, ModSame (V.pieces (⊤ : Filter Unit) atTop g) (fun m => y κ m.u) fun m => y (g * κ) m.next) : V.IsCoverFun y :=
  ⟨continuous, tame, congruent_of_modSame continuous h⟩

theorem IsCoverFun.exists_modulus (hy : V.IsCoverFun y) {ε : ℝ} (pos : 0 < ε) :
    ∃ ρ > 0, ∀ κ κ' : K, dist κ κ' < ρ → ∀ u, dist (y κ u) (y κ' u) < ε := Metric.uniformEquicontinuous_iff.1 hy.continuous ε pos

theorem isCoverFun_of_rational {R : ℝ → G.Sub} (h : Rational P ⊤ R) : V.IsCoverFun fun _ : K => R :=
  isCoverFun_of_modSame (Metric.uniformEquicontinuous_iff.2 fun ε pos => ⟨1, one_pos, by simpa using fun _ _ _ => pos⟩)
    (fun _ => Algebraic.tame h) fun _ _ => modSame_of_fine (A := fun _ => R) (Algebraic.fine h)

theorem isCoverFun_const {S : G.Sub} (h : S.DegGE 0) : V.IsCoverFun fun (_ : K) _ => S := isCoverFun_of_rational (.const h)

theorem isCoverFun_bot : V.IsCoverFun fun (_ : K) _ => (⊥ : G.Sub) := isCoverFun_of_rational .bot

theorem isCoverFun_top : V.IsCoverFun fun (_ : K) _ => (⊤ : G.Sub) := isCoverFun_of_rational .top

theorem IsCoverFun.map (hy : V.IsCoverFun y) (e : Embedding G.toBundle G.toBundle) :
    V.IsCoverFun fun κ u => e.sub (y κ u) :=
  isCoverFun_of_modSame (by simpa only [Metric.uniformEquicontinuous_iff, e.dist_sub] using hy.continuous)
    (fun κ => Algebraic.map (hy.tame κ) e) fun g κ => (hy.modSame g κ).map fun _ => e

theorem IsCoverFun.left (hy : V.IsCoverFun y) : V.IsCoverFun fun κ u => G.tensor.left (y κ u) := G.left_eq ▸ hy.map _

theorem IsCoverFun.right (hy : V.IsCoverFun y) : V.IsCoverFun fun κ u => G.tensor.right (y κ u) := G.right_eq ▸ hy.map _

theorem IsCoverFun.mul_right (hy : V.IsCoverFun y) (k : K) : V.IsCoverFun fun κ => y (κ * k) :=
  isCoverFun_of_modSame (Metric.uniformEquicontinuous_iff.2 fun _ pos => (hy.exists_modulus pos).imp fun _ h =>
    ⟨h.1, fun _ _ lt => h.2 _ _ ((dist_mul_right ..).trans_lt lt)⟩) (fun _ => hy.tame _) fun g κ => by
      simpa only [mul_assoc] using hy.modSame g (κ * k)

theorem IsCoverFun.shift (hy : V.IsCoverFun y) (c : ℝ) : V.IsCoverFun fun κ u => y κ (u + c) := by
  refine ⟨hy.continuous.comp (· + c), fun κ => Algebraic.shift (hy.tame κ) c, fun ε pos => ?_⟩
  refine (hy.congruent ε pos).imp fun ρ h => ⟨h.1, fun η pos => ?_⟩
  obtain ⟨θ, hθ, h⟩ := h.2 η pos
  refine ⟨θ * exp c, by positivity, h.mono fun p h u => ?_⟩
  simpa only [show θ * exp c * exp u = θ * exp (u + c) by rw [exp_add]; ring, add_right_comm u _ c] using h (u + c)

theorem isCoverFun_of_approx (h : ∀ ε > (0 : ℝ), ∃ z : K → ℝ → G.Sub, V.IsCoverFun z ∧ ∀ κ u, dist (z κ u) (y κ u) ≤ ε) :
    V.IsCoverFun y := by
  refine isCoverFun_of_modSame (Metric.uniformEquicontinuous_iff.2 fun ε pos => ?_)
    (fun κ => .of_approx fun ε pos => (h ε pos).elim fun z h => ⟨_, h.1.tame κ, .of_forall (h.2 κ)⟩) fun g κ => ?_
  · obtain ⟨z, hz, near⟩ := h (ε / 3) (by positivity)
    refine (hz.exists_modulus (ε := ε / 3) (by positivity)).imp fun _ h => ⟨h.1, fun κ κ' lt u => ?_⟩
    linarith [h.2 κ κ' lt u, near κ u, near κ' u, dist_triangle4 (y κ u) (z κ u) (z κ' u) (y κ' u), dist_comm (y κ u) (z κ u)]
  · constructor <;> refine .of_forall_gt fun ε pos => ?_ <;> obtain ⟨z, hz, near⟩ := h _ (half_pos pos) <;>
      refine (((ModLE.of_forall fun _ => (relVal_le_of_dist_le (near ..)).2).trans_zero ?_).trans
        (.of_forall fun _ => (relVal_le_of_dist_le (near ..)).1)).mono (add_halves ε).le
    exacts [(hz.modSame g κ).1, (hz.modSame g κ).2]

theorem IsCoverFun.algebraic (h : V.Generates 𝓠) (hy : V.IsCoverFun y) (κ : K) : Algebraic P ⊤ 𝓠 (y κ) := fun ε pos => by
  have e : 0 < ε / 4 := by positivity
  obtain ⟨ρ, hρ, same⟩ := hy.congruent _ e
  obtain ⟨θ, hθ, same⟩ := same _ e
  obtain ⟨Q, hQ, T, hT, small⟩ := eventually_inf.1 ((h.tendsto_one _ (closedBall_mem_nhds 1 hρ)).eventually_le_const e)
  obtain ⟨N, large⟩ := eventually_atTop.1 (same.and hT)
  refine ⟨Q, hQ, (tame_iff.1 (hy.tame κ) ε pos).of_congruent (N := N) hθ (.of_forall fun u p mem hp le => ?_)⟩
  obtain ⟨same, hT⟩ := large p (mod_cast le)
  have t : 0 < θ * exp u := by positivity
  have log := log_prime_pos hp
  have m : MeasurableSet (closedBall (1 : K) ρ) := measurableSet_closedBall
  have inside := same u 1 κ _ ⟨t.le, le_rfl⟩ _ ⟨V.above_nonneg p m, le_rfl⟩
  simp only [one_smul, dist_red] at inside
  grw [V.size_above_le p m] at inside
  have outside (S T : G.Sub) := lengthMod_le_size' (smul_nonneg t.le (V.above_nonneg p m.compl)) S T
  rw [size_smul, V.size_above p m.compl] at outside
  refine le_of_mul_le_mul_left ?_ (mul_pos t log)
  rw [← dist_red_eq_mul_distAt, dist_red, ← V.above_add_compl p m, smul_add]
  simp only [lengthMod_add (Depth.smul_inf_smul_eq_zero (V.above_inf_eq_zero p m m.compl disjoint_compl_right) t.le t.le)]
  linarith [outside (y κ u) (y κ (u + Real.log p)), outside (y κ (u + Real.log p)) (y κ u),
    mul_le_mul_of_nonneg_left (small p ⟨mem, hT⟩) (mul_pos t log).le]

theorem Generates.apply_eq (h : V.Generates 𝓠) {f : K → ℝ} (hf : Continuous f) (le : ∀ g ∈ V.support, ∀ κ, f κ ≤ f (g * κ))
    (κ : K) : f κ = f 1 := by
  have int {f : K → ℝ} (hf : Continuous f) : Integrable f := hf.integrable_of_hasCompactSupport (.of_compactSpace f)
  have fixed : ∀ g ∈ Subgroup.closure V.support, ∀ κ, f κ = f (g * κ) := fun g mem => by
    induction mem using Subgroup.closure_induction with
    | mem g hg =>
      have hg' : Continuous fun κ => f (g * κ) := by fun_prop
      exact congrFun ((hf.ae_eq_iff_eq volume hg').1 ((integral_eq_iff_of_ae_le (int hf) (int hg') (.of_forall (le g hg))).1
        (integral_mul_left_eq_self f g).symm))
    | one => simp
    | mul a b _ _ ha hb => exact fun κ => by rw [mul_assoc, ← ha, ← hb]
    | inv a _ ha => exact fun κ => by rw [ha (a⁻¹ * κ), mul_inv_cancel_left]
  exact congrFun (hf.ext_on h.dense continuous_const fun g mem => by simpa using (fixed g mem 1).symm) κ

theorem isCoverFun_of_modLE (h : V.Generates 𝓠) (continuous : UniformEquicontinuous fun u κ => y κ u)
    (algebraic : ∀ κ, Algebraic P ⊤ 𝓠 (y κ))
    (le : (∀ g κ : K, ModLE (V.pieces (⊤ : Filter Unit) atTop g) 0 (fun m => y κ m.u) fun m => y (g * κ) m.next) ∨
      ∀ g κ : K, ModLE (V.pieces (⊤ : Filter Unit) atTop g) 0 (fun m => y (g * κ) m.next) fun m => y κ m.u) :
    V.IsCoverFun y ∧ ∀ κ u, val (y κ u) = val (y 1 0) := by
  have := h.thick
  have const (κ u) := (algebraic κ).val_eq u 0
  have hf : Continuous fun κ => val (y κ 0) := continuous_val.comp (continuous.equicontinuous.continuous 0)
  have val_le {g κ κ' : K} {u v : Moment Unit → ℝ} (mem : g ∈ V.support)
      (le : ModLE (V.pieces ⊤ atTop g) 0 (fun m => y κ (u m)) fun m => y κ' (v m)) : val (y κ 0) ≤ val (y κ' 0) :=
    have := neBot_pieces (F := (⊤ : Filter Unit)) mem
    sub_nonpos.1 (le.val_sub.le (tendsto_const_nhds.congr fun x => by rw [const κ (u _), const κ' (v _)]))
  have eq (κ u) : val (y κ u) = val (y 1 0) := (const κ u).trans <| le.elim
    (fun le => h.apply_eq hf (fun g mem κ => val_le mem (le g κ)) κ)
    fun le => neg_injective (h.apply_eq hf.neg (fun g mem κ => neg_le_neg (val_le mem (le g κ))) κ)
  have zero (κ u κ' u') : val (y κ u) - val (y κ' u') ≤ 0 := by rw [eq κ, eq κ', sub_self]
  refine ⟨isCoverFun_of_modSame continuous (fun κ => (algebraic κ).tame) fun g κ => ?_, eq⟩
  rcases le with le | le
  exacts [(le g κ).same (.of_eventually (.of_forall fun _ => zero ..)), ((le g κ).same (.of_eventually (.of_forall fun _ => zero ..))).symm]

theorem IsCoverFun.val_eq (h : V.Generates 𝓠) (hy : V.IsCoverFun y) (κ : K) (u : ℝ) : val (y κ u) = val (y 1 0) :=
  (isCoverFun_of_modLE h hy.continuous (hy.algebraic h) (.inl fun g κ => (hy.modSame g κ).1)).2 κ u

theorem IsCoverFun.continuous_of_dist_le (hy : V.IsCoverFun y) (hz : V.IsCoverFun z) {f : G.Sub → G.Sub → G.Sub}
    (le : ∀ a b a' b', dist (f a a') (f b b') ≤ dist a b + dist a' b') : UniformEquicontinuous fun u κ => f (y κ u) (z κ u) :=
  Metric.uniformEquicontinuous_iff.2 fun ε pos =>
    have ⟨_, hρ, hy⟩ := hy.exists_modulus (half_pos pos)
    have ⟨_, hρ', hz⟩ := hz.exists_modulus (half_pos pos)
    ⟨_, lt_min hρ hρ', fun _ _ lt u => (le ..).trans_lt
      ((add_lt_add (hy _ _ (lt_min_iff.1 lt).1 u) (hz _ _ (lt_min_iff.1 lt).2 u)).trans_eq (add_halves ε))⟩

theorem IsCoverFun.modGood (hy : V.IsCoverFun y) (hz : V.IsCoverFun z) (g κ : K) :
    ModGood (V.pieces (⊤ : Filter Unit) atTop g) (fun m => y κ m.u) fun m => z κ m.u :=
  modGood_of_fine (A := fun _ => y κ) (B := fun _ => z κ) (Algebraic.fine (hy.tame κ)) (Algebraic.fine (hz.tame κ))

theorem IsCoverFun.sup (h : V.Generates 𝓠) (hy : V.IsCoverFun y) (hz : V.IsCoverFun z) :
    V.IsCoverFun fun κ u => y κ u ⊔ z κ u :=
  have := h.thick
  (isCoverFun_of_modLE h (hy.continuous_of_dist_le hz dist_sup_sup_le_add) (fun κ => (hy.algebraic h κ).sup (hz.algebraic h κ))
    (.inl fun g κ => (hy.modSame g κ).1.sup (hz.modSame g κ).1 (hy.modGood hz g κ))).1

theorem IsCoverFun.inf (h : V.Generates 𝓠) (hy : V.IsCoverFun y) (hz : V.IsCoverFun z) :
    V.IsCoverFun fun κ u => y κ u ⊓ z κ u :=
  have := h.thick
  (isCoverFun_of_modLE h (hy.continuous_of_dist_le hz dist_inf_inf_le_add) (fun κ => (hy.algebraic h κ).inf (hz.algebraic h κ))
    (.inr fun g κ => (hy.modSame g κ).2.inf (hz.modSame g κ).2 (hy.modGood hz g κ))).1

theorem IsCoverFun.relVal_eq (h : V.Generates 𝓠) (hy : V.IsCoverFun y) (hz : V.IsCoverFun z) (κ : K) (u : ℝ) :
    relVal (y κ u) (z κ u) = relVal (y 1 0) (z 1 0) := congrArg₂ (· - ·) (hy.val_eq h κ u) ((hy.inf h hz).val_eq h κ u)

protected theorem IsCoverFun.dist_eq (h : V.Generates 𝓠) (hy : V.IsCoverFun y) (hz : V.IsCoverFun z) (κ : K) (u : ℝ) :
    dist (y κ u) (z κ u) = dist (y 1 0) (z 1 0) := by
  rw [dist_eq_relVal_add_relVal, dist_eq_relVal_add_relVal, hy.relVal_eq h hz, hz.relVal_eq h hy]

theorem IsCoverFun.le_of_le (h : V.Generates 𝓠) (hy : V.IsCoverFun y) (hz : V.IsCoverFun z) {κ : K} {u : ℝ} (le : y κ u ≤ z κ u) :
    y ≤ z := fun κ' u' => by
  rwa [← relVal_eq_zero_iff, hy.relVal_eq h hz, ← hy.relVal_eq h hz κ u, relVal_eq_zero_iff]

theorem Generates.isClosed_values (h : V.Generates 𝓠) (κ : K) (u : ℝ) :
    IsClosed {S : G.Sub | ∃ y : K → ℝ → G.Sub, V.IsCoverFun y ∧ y κ u = S} := IsSeqClosed.isClosed fun T S mem lim => by
  choose z hz eq using mem
  have same (κ' u' m n) : dist (z m κ' u') (z n κ' u') = dist (T m) (T n) := by
    rw [(hz m).dist_eq h (hz n), ← (hz m).dist_eq h (hz n) κ u, eq, eq]
  have cauchy (κ' u') : CauchySeq (z · κ' u') := by simpa only [Metric.cauchySeq_iff, same] using lim.cauchySeq
  choose y hy using fun κ' u' => cauchySeq_tendsto_of_complete (cauchy κ' u')
  refine ⟨y, isCoverFun_of_approx fun ε pos => ?_, tendsto_nhds_unique ((hy κ u).congr eq) lim⟩
  obtain ⟨n, near⟩ := (Metric.tendsto_nhds.1 lim ε pos).exists
  exact ⟨z n, hz n, fun κ' u' => (tendsto_nhds_unique ((tendsto_const_nhds.dist (hy κ' u')).congr (same κ' u' n))
    (tendsto_const_nhds.dist lim)).trans_le near.le⟩

theorem Generates.exists_isCoverFun_of_approx (h : V.Generates 𝓠) {A : ℝ → G.Sub}
    (near : ∀ ε > (0 : ℝ), ∃ z : K → ℝ → G.Sub, V.IsCoverFun z ∧ ∀ u, dist (z 1 u) (A u) ≤ ε) :
    ∃ y : K → ℝ → G.Sub, V.IsCoverFun y ∧ y 1 = A := by
  obtain ⟨y, hy, eq⟩ := (h.isClosed_values 1 0).closure_subset (a := A 0) (Metric.mem_closure_iff.2 fun ε pos =>
    have ⟨z, hz, near⟩ := near _ (half_pos pos)
    ⟨z 1 0, ⟨z, hz, rfl⟩, by rw [dist_comm]; linarith [near 0]⟩)
  refine ⟨y, hy, funext fun u => eq_of_forall_dist_le fun ε pos => ?_⟩
  obtain ⟨z, hz, near⟩ := near _ (half_pos pos)
  linarith [dist_triangle_left (y 1 u) (A u) (z 1 u), eq ▸ hz.dist_eq h hy 1 u, near 0, near u]

theorem isCoverFun_iSup {ι : Sort*} {y : ι → K → ℝ → G.Sub} (h : V.Generates 𝓠) (hy : ∀ i, V.IsCoverFun (y i)) :
    V.IsCoverFun fun κ u => ⨆ i, y i κ u := by
  have mem (κ u) : ∃ z : K → ℝ → G.Sub, V.IsCoverFun z ∧ z κ u = ⨆ i, y i κ u :=
    SupClosed.iSup_mem_of_isClosed (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact ⟨_, ha.sup h hb, rfl⟩) (h.isClosed_values κ u)
      ⟨_, isCoverFun_bot, rfl⟩ fun i => ⟨_, hy i, rfl⟩
  choose z hz eq using mem
  have le (κ u κ' u') : z κ u ≤ z κ' u' := (hz κ u).le_of_le h (hz κ' u') ((eq κ u).trans_le (iSup_le fun i =>
    (hy i).le_of_le h (hz κ' u') ((le_iSup (y · κ' u') i).trans (eq κ' u').ge) κ u))
  convert hz 1 0 using 3 with κ u
  rw [← eq, (le κ u 1 0).antisymm (le 1 0 κ u)]

theorem isCoverFun_iInf {ι : Sort*} {y : ι → K → ℝ → G.Sub} (h : V.Generates 𝓠) (hy : ∀ i, V.IsCoverFun (y i)) :
    V.IsCoverFun fun κ u => ⨅ i, y i κ u := by
  have mem (κ u) : ∃ z : K → ℝ → G.Sub, V.IsCoverFun z ∧ z κ u = ⨅ i, y i κ u :=
    InfClosed.iInf_mem_of_isClosed (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact ⟨_, ha.inf h hb, rfl⟩) (h.isClosed_values κ u)
      ⟨_, isCoverFun_top, rfl⟩ fun i => ⟨_, hy i, rfl⟩
  choose z hz eq using mem
  have le (κ u κ' u') : z κ' u' ≤ z κ u := (hz κ' u').le_of_le h (hz κ u) ((eq κ u).ge.trans' (le_iInf fun i =>
    (hz κ' u').le_of_le h (hy i) ((eq κ' u').trans_le (iInf_le _ i)) κ u))
  convert hz 1 0 using 3 with κ u
  rw [← eq, (le 1 0 κ u).antisymm (le κ u 1 0)]

theorem isCoverFun_finsetSup {ι : Type*} {s : Finset ι} {y : ι → K → ℝ → G.Sub} (h : V.Generates 𝓠)
    (hy : ∀ i ∈ s, V.IsCoverFun (y i)) : V.IsCoverFun fun κ u => s.sup (y · κ u) := by
  simpa only [Finset.sup_eq_iSup] using isCoverFun_iSup h fun i => isCoverFun_iSup h (hy i)

theorem isCoverFun_finsetInf {ι : Type*} {s : Finset ι} {y : ι → K → ℝ → G.Sub} (h : V.Generates 𝓠)
    (hy : ∀ i ∈ s, V.IsCoverFun (y i)) : V.IsCoverFun fun κ u => s.inf (y · κ u) := by
  simpa only [Finset.inf_eq_iInf] using isCoverFun_iInf h fun i => isCoverFun_iInf h (hy i)

end Frobenius

end FontaineMazurTheory.Monodromy

import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Family.Basic
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Family.Contact

noncomputable section

open Filter Topology Real Set MetricLattice

namespace FontaineMazurTheory.Monodromy

variable {Λ : DepthSpace} {E : Bundle Λ} {P : PrimeDepths Λ} {ι : Type*} {l : Filter ℝ} [IsRange l] {𝓠 : Filter ℕ}
  {F : Filter ι} {ε s : ℝ} {Q : Set ℕ} {A B : ℝ → E.Sub} {X Y : ι → ℝ → E.Sub}

theorem hasShare_univ (lt : s < 1) : HasShare univ s := fun w pos => by
  filter_upwards [((Primes.hasDensity_one.tendsto_sum_exp_mul pos.le).comp tendsto_exp_atTop).eventually_const_le
    (mul_lt_mul_of_pos_right lt pos)] with x h
  simpa [exp_add, mul_comm (exp x)] using h

instance : IsThick ⊤ := ⟨fun _ h => ⟨1 / 2, by norm_num, mem_top.1 h ▸ hasShare_univ (by norm_num)⟩⟩

class IsThickOrBot (𝓠 : Filter ℕ) : Prop where
  out : IsThick 𝓠 ∨ 𝓠 = ⊥

instance [h : IsThick 𝓠] : IsThickOrBot 𝓠 := ⟨.inl h⟩

instance : IsThickOrBot ⊥ := ⟨.inr rfl⟩

theorem exists_far_val (P : PrimeDepths Λ) (l : Filter ℝ) [IsRange l] (A : ℝ → E.Sub) :
    ∃ a, ∀ {Q ε s}, Invariant P l Q ε A → HasShare Q s → 0 < s → ∀ᶠ u in l, |val (A u) - a| ≤ 2 * ε := by
  obtain ⟨a, -, cluster⟩ := (isCompact_Icc (a := 0) (b := E.dim)).exists_mapClusterPt (f := atTop) (u := fun u => val (A u))
    (tendsto_principal.2 (.of_forall fun _ => ⟨CompleteMetricLattice.val_nonneg _, CompleteMetricLattice.val_le_mass _⟩))
  refine ⟨a, fun {Q ε s} ⟨θ, hθ, h⟩ share pos => h.mono fun u hu => ?_⟩
  refine (isClosed_le (f := fun a => |val (A u) - a|) (by fun_prop) continuous_const).mem_of_mapClusterPt cluster ?_
  filter_upwards [h.filter_mono (IsRange.atTop_le l), (IsRange.tendsto_add atTop (-u)).eventually
    (Lemma1.exists_prime share pos hθ θ⁻¹)] with v hv ⟨p, mem, hp, large, near⟩
  have a := (abs_val_sub_le_distAt hp (by positivity)).trans (hu.distAt_le p mem large)
  have b := (abs_val_sub_val_le _ _).trans (hv.dist_le (u + log p) ⟨by linarith [near.1], by linarith [near.2]⟩)
  rw [abs_sub_comm] at b
  exact (abs_sub_le _ (val (A (u + log p))) _).trans (by linarith)

theorem Invariant.exists_val (h : Invariant P l Q ε A) (share : HasShare Q s) (pos : 0 < s) :
    ∃ a, ∀ᶠ u in l, |val (A u) - a| ≤ 2 * ε := (exists_far_val P l A).imp fun _ k => k h share pos

theorem Algebraic.exists_tendsto_val [IsThick 𝓠] (h : Algebraic P l 𝓠 A) :
    ∃ a, Tendsto (fun u => val (A u)) l (𝓝 a) := by
  refine (exists_far_val P l A).imp fun a k => Metric.tendsto_nhds.2 fun ε pos => ?_
  obtain ⟨Q, mem, h⟩ := h (ε / 3) (by positivity)
  obtain ⟨s, hs, share⟩ := IsThick.exists_share Q mem
  exact (k h share hs).mono fun u h => h.trans_lt (by linarith)

theorem Algebraic.val_eq [IsThick 𝓠] (h : Algebraic P ⊤ 𝓠 A) (u v : ℝ) : val (A u) = val (A v) := by
  obtain ⟨a, lim⟩ := h.exists_tendsto_val
  have key (u : ℝ) : val (A u) = a := tendsto_nhds_unique (tendsto_pure_nhds (fun u => val (A u)) u) (lim.mono_left le_top)
  rw [key, key]

variable [E.IsNeutral]

theorem Fine.sup_inf [k : IsThickOrBot 𝓠] (hX : Fine P l 𝓠 F X) (hY : Fine P l 𝓠 F Y) (pos : 0 < ε) :
    ∃ Q ∈ 𝓠, ∀ᶠ i in F, (Invariant P l Q ε fun u => X i u ⊔ Y i u) ∧ Invariant P l Q ε fun u => X i u ⊓ Y i u := by
  rcases k.out with k | rfl
  · obtain ⟨Q, mem, a⟩ := hX (ε / 22) (by positivity)
    obtain ⟨Q', mem', b⟩ := hY (ε / 22) (by positivity)
    obtain ⟨s, hs, share⟩ := k.exists_share _ (inter_mem mem mem')
    refine ⟨_, inter_mem mem mem', (a.and b).mono fun i h => ?_⟩
    have := (h.1.mono inter_subset_left le_rfl).sup_inf (h.2.mono inter_subset_right le_rfl) (by positivity) share hs
    rwa [mul_div_cancel₀ _ (by norm_num)] at this
  · exact ⟨∅, trivial, ((hX.tame (half_pos pos)).and (hY.tame (half_pos pos))).mono fun i h =>
      add_halves ε ▸ h.1.tame_sup_inf h.2⟩

theorem Fine.sup [IsThickOrBot 𝓠] (hX : Fine P l 𝓠 F X) (hY : Fine P l 𝓠 F Y) :
    Fine P l 𝓠 F fun i u => X i u ⊔ Y i u := fun _ pos => (hX.sup_inf hY pos).imp fun _ h => ⟨h.1, h.2.mono fun _ h => h.1⟩

theorem Fine.inf [IsThickOrBot 𝓠] (hX : Fine P l 𝓠 F X) (hY : Fine P l 𝓠 F Y) :
    Fine P l 𝓠 F fun i u => X i u ⊓ Y i u := fun _ pos => (hX.sup_inf hY pos).imp fun _ h => ⟨h.1, h.2.mono fun _ h => h.2⟩

theorem Algebraic.sup [IsThickOrBot 𝓠] (hA : Algebraic P l 𝓠 A) (hB : Algebraic P l 𝓠 B) :
    Algebraic P l 𝓠 fun u => A u ⊔ B u := algebraic_iff_fine.2 (hA.fine.sup hB.fine)

theorem Algebraic.inf [IsThickOrBot 𝓠] (hA : Algebraic P l 𝓠 A) (hB : Algebraic P l 𝓠 B) :
    Algebraic P l 𝓠 fun u => A u ⊓ B u := algebraic_iff_fine.2 (hA.fine.inf hB.fine)

end FontaineMazurTheory.Monodromy

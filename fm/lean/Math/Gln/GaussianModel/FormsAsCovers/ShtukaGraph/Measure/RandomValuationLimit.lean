import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Measure.Defs

namespace FormsAsCovers.Graph
open Grand Grand.Place Grand.Toric Filter Topology Finset MeasureTheory
open Chow (of)
noncomputable section
variable {E : Type} [AddCommGroup E] {m d : ℕ} {Y : Numbers E m} {S : Set (Val E)} {D H P Q : Val E → ℝ}

variable (E) in
def centred : AddSubmonoid (Val E → ℝ) :=
  { carrier := {P | IsPolytope P ∧ 0 ≤ P}, zero_mem' := ⟨.zero, le_rfl⟩, add_mem' a b := ⟨a.1.add b.1, add_nonneg a.2 b.2⟩ }

theorem seg_centred (φ : E) : seg φ ∈ centred E := ⟨isPolytope_seg φ, seg_nonneg φ⟩

theorem smul_centred [Module ℚ E] (p : P ∈ centred E) {t : ℚ} (z : 0 ≤ t) : (t : ℝ) • P ∈ centred E :=
  ⟨p.1.ratCast_smul z, smul_nonneg (by positivity) p.2⟩

theorem exists_centred (a : IsToric D) : ∃ (k : ℕ) (ψ : Fin k → E), D + ∑ i, seg (ψ i) ∈ centred E := by
  obtain ⟨P, p, q⟩ := isToric_iff.1 a
  obtain ⟨P', p', z⟩ := p.exists_zonotope
  obtain ⟨χ, k, ψ, e⟩ := z.exists_sum
  have r := (q.add p').add (isPolytope_lin (-χ))
  obtain ⟨ω, l⟩ := r.nonempty
  refine ⟨_, Fin.cons (-ω) ψ, ?_⟩
  convert (show _ ∈ centred E from ⟨r.add (isPolytope_seg (-ω)), le_trans (by simp) (add_le_add (mem_points.1 l) (lin_le_seg _))⟩) using 1
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, map_neg]
  linear_combination -e

theorem sub_seg_centred {k : ℕ} {ψ : Fin k → E} (h : H - ∑ i, seg (ψ i) ∈ centred E) (i) : H - seg (ψ i) ∈ centred E := by
  simpa using add_mem h (sum_mem (t := univ.erase i) fun j _ => seg_centred (ψ j))

variable (S) in
structure Random where
  X : Type
  [space : MeasurableSpace X]
  μ : Measure X
  [finite : IsFiniteMeasure μ]
  G : X → Val E
  integrable (φ : E) : Integrable (G · φ) μ
  mem (s : Set E) : s.Countable → ∀ᵐ x ∂μ, ∃ G' ∈ S, ∀ φ ∈ s, G' φ = G x φ

variable (Y d) in
def ratio (H D : Val E → ℝ) : ℝ := Y.num (of D * of H ^ d) / Y.num (of H ^ (d + 1))

theorem ratio_sub (a : IsToric P) (b : IsToric Q) : ratio d Y H (P - Q) = ratio d Y H P - ratio d Y H Q := by
  simp [ratio, Chow.of_sub a b, sub_mul, sub_div]

namespace Random
attribute [instance] space finite
variable (R : Random S)

def mean (f : Val E → ℝ) : ℝ := ∫ x, f (R.G x) ∂(R.μ)

def cut (n : ℕ) (f : Val E → ℝ) : ℝ := ∫ x, min (n : ℝ) (f (R.G x)) ∂(R.μ)

theorem integrable_cut (a : IsToric D) (n : ℕ) : Integrable (fun x => min (n : ℝ) (D (R.G x))) R.μ := (integrable_const _).inf (a.integrable R.integrable)

theorem cut_le (a : IsToric D) (n) : R.cut n D ≤ R.mean D := integral_mono (R.integrable_cut a n) (a.integrable R.integrable) fun _ => min_le_right ..

theorem mean_sub (a : IsToric P) (b : IsToric Q) : R.mean (P - Q) = R.mean P - R.mean Q :=
  integral_sub (a.integrable R.integrable) (b.integrable R.integrable)

theorem tendsto_cut (a : IsToric D) : Tendsto (R.cut · D) atTop (𝓝 (R.mean D)) :=
  integral_tendsto_of_tendsto_of_monotone (R.integrable_cut a) (a.integrable R.integrable) (.of_forall fun _ _ _ _ => by dsimp only; gcongr) <|
    .of_forall fun x => tendsto_const_nhds.congr' ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (D (R.G x))).mono fun _ l => (min_eq_right l).symm)

theorem ratio_le {k : ℕ} {ψ : Fin k → E} (h : ∀ i, ratio d Y H (seg (ψ i)) ≤ R.cut 1 (seg (ψ i))) :
    ratio d Y H (∑ i, seg (ψ i)) ≤ R.mean (∑ i, seg (ψ i)) := by
  simp only [ratio, mean, Chow.of_sum fun i _ => isToric_seg (ψ i), sum_mul, map_sum, sum_div, Finset.sum_apply]
  rw [integral_finsetSum _ fun _ _ => (isToric_seg _).integrable R.integrable]
  exact sum_le_sum fun i _ => (h i).trans (R.cut_le (isToric_seg _) _)

variable (d Y) in
structure Fits (H : Val E → ℝ) : Prop where
  up {P : Val E → ℝ} : P ∈ centred E → P ≤ H → R.mean P ≤ ratio d Y H P
  low {φ : E} : H - seg φ ∈ centred E → ratio d Y H (seg φ) ≤ R.cut 1 (seg φ)

variable {R} in
theorem Fits.mean_le [Module ℚ E] (f : R.Fits d Y H) {k : ℕ} {ψ : Fin k → E} (a : IsToric D) (p : D + ∑ i, seg (ψ i) ∈ centred E) {t : ℚ} (z : 0 < t)
    (h : H - (t : ℝ) • (D + ∑ i, seg (ψ i) + ∑ i, seg (ψ i)) ∈ centred E) : R.mean D ≤ ratio d Y H D := by
  replace p := smul_centred p z.le
  simp only [smul_add, smul_sum, ← seg_smul z.le] at p h
  have s : ∑ i, seg (t • ψ i) ∈ centred E := sum_mem fun _ _ => seg_centred _
  have := sub_le_sub (f.up p (sub_nonneg.1 (by convert (add_mem h s).2 using 1; ring)))
    (R.ratio_le (ψ := fun i => t • ψ i) fun i => f.low (sub_seg_centred (ψ := fun i => t • ψ i) (by convert add_mem h p using 1; ring) i))
  rw [← R.mean_sub p.1.toric s.1.toric, ← ratio_sub p.1.toric s.1.toric, add_sub_cancel_right] at this
  simpa [mean, ratio, Chow.of_ratCast_smul a, integral_const_mul, mul_div_assoc, z] using this

end Random

variable [Module ℚ E]

theorem exists_filter_polytope (h : H ∈ centred E) : ∃ 𝒲 : Ultrafilter (Val E → ℝ),
    (∀ x (j : ℕ), Tendsto (fun K => Y.num (x * of K ^ j)) 𝒲 (𝓝 (Y.num (x * of H ^ j)))) ∧
      ∀ P ∈ centred E, ∀ᶠ K in 𝒲, ∃ t : ℚ, 0 < t ∧ K - H - (t : ℝ) • P ∈ centred E := by
  classical
  let F := (atTop : Filter (Finset (centred E))).bind fun s => atTop.map fun n : ℕ => H + (((n : ℚ)⁻¹ : ℚ) : ℝ) • (∑ P ∈ s, P).1
  have : F.NeBot := (frequently_true_iff_neBot _).1 (frequently_bind.2 (.of_forall fun _ => .of_forall fun _ => trivial))
  refine ⟨.of F, fun x j => Tendsto.mono_left (x := F) (tendsto_def.2 fun U m => mem_bind'.2 (univ_mem' fun s => ?_)) (Ultrafilter.of_le F),
    fun P p => Ultrafilter.of_le F (eventually_bind.2 ((eventually_ge_atTop {⟨P, p⟩}).mono fun s l => eventually_map.2 ?_))⟩
  · have z := (∑ P ∈ s, P).2.1.toric
    have c : Continuous fun t : ℝ => Y.num (x * (of H + t • of (∑ P ∈ s, P).1) ^ j) := by
      simp only [add_pow, mul_sum, map_sum, smul_pow, mul_smul_comm, smul_mul_assoc, map_smul]; fun_prop
    refine eventually_map.2 ((((c.tendsto' 0 _ (by simp)).comp tendsto_inv_atTop_nhds_zero_nat).eventually_mem m).mono fun n m => ?_)
    change Y.num _ ∈ U
    beta_reduce
    rw [Chow.of_add h.1.toric (z.ratCast_smul _), Chow.of_ratCast_smul z]
    simpa using m
  refine (eventually_gt_atTop 0).mono fun n z => ⟨(n : ℚ)⁻¹, by positivity, ?_⟩
  rw [← sum_erase_add _ _ (singleton_subset_iff.1 l), AddSubmonoid.coe_add, add_sub_cancel_left, smul_add, add_sub_cancel_right]
  exact smul_centred (Subtype.prop _) (by positivity)

theorem livesOn_of_random (dim : m = d + 1) (q : Q ∈ centred E) (pos : 0 < Y.num (of Q ^ (d + 1))) (R : (Val E → ℝ) → Random S)
    (fits : ∀ H, IsPolytope H → Q ≤ H → (R H).Fits d Y H)
    (limit : ∀ 𝒲 : Ultrafilter (Val E → ℝ), ∃ R' : Random S, ∀ n, ∀ P ∈ centred E, Tendsto (fun H => (R H).cut n P) 𝒲 (𝓝 (R'.cut n P))) :
    LivesOn Y S := by
  refine .of_prod dim fun D a o anti t Δ p => ?_
  obtain ⟨k, ψ, z⟩ := exists_centred (a 0).neg
  have s {k} (ψ : Fin k → E) : ∑ i, seg (ψ i) ∈ centred E := sum_mem fun _ _ => seg_centred _
  obtain ⟨H, big, dom, under⟩ : ∃ H, H - Q ∈ centred E ∧ H - ∑ i, seg (ψ i) ∈ centred E ∧
      ∀ j, Y.num (of (D j) * ∏ j, of (Δ j)) ≤ Y.num (of (D j) * of H ^ d) := by
    obtain ⟨K, b, c, e⟩ := exists_nonneg (IsPolytope.sum (s := univ) fun j _ => p j)
    have r := add_mem q (s ψ)
    refine ⟨K + (Q + ∑ i, seg (ψ i)), by convert add_mem (show K ∈ centred E from ⟨b, c⟩) (s ψ) using 1; ring,
      by convert add_mem (show K ∈ centred E from ⟨b, c⟩) q using 1; ring, fun j => ((under_sum p).le Y (o j)).trans ?_⟩
    rw [← e, Chow.of_add b.toric r.1.toric]
    exact ((Place.Under.left (of_mem_nef b) (of_mem_nef r.1)).pow d).le Y (o j)
  have h : H ∈ centred E := by simpa using add_mem big q
  have vol : 0 < Y.num (of H ^ (d + 1)) := pos.trans_le <| by
    simpa using Y.prod_mono (s := .range (d + 1)) (fun _ _ => q.1) (fun _ _ => h.1) fun _ _ => sub_nonneg.1 big.2
  obtain ⟨𝒲, lim, large⟩ := exists_filter_polytope (Y := Y) h
  replace lim (D) : Tendsto (ratio d Y · D) 𝒲 (𝓝 (ratio d Y H D)) := (lim _ _).div (by simpa using lim 1 _) vol.ne'
  have good : ∀ᶠ K in 𝒲, K - H ∈ centred E ∧ (R K).Fits d Y K := (large 0 (zero_mem _)).mono fun K ⟨_, _, m⟩ => by
    rw [smul_zero, sub_zero] at m
    exact ⟨m, fits K (by simpa using (add_mem m h).1) (by simpa using (add_mem m big).2)⟩
  obtain ⟨W, w⟩ := limit 𝒲
  have up {D} (a : IsToric D) (o : 0 ≤ D) : W.mean D ≤ ratio d Y H D := by
    obtain ⟨k, ψ, p⟩ := exists_centred a
    refine ((congrArg W.mean (add_sub_cancel_right ..).symm).trans (W.mean_sub p.1.toric (s ψ).1.toric)).trans_le <|
      le_of_tendsto' ((W.tendsto_cut p.1.toric).sub (W.tendsto_cut (s ψ).1.toric)) fun n => le_of_tendsto_of_tendsto ((w n _ p).sub (w n _ (s ψ))) (lim D) ?_
    filter_upwards [good, large _ (add_mem p (s ψ))] with K ⟨_, f⟩ ⟨t, z, m⟩
    refine le_trans ?_ (f.mean_le a p z (by convert add_mem m h using 1; ring))
    have i := (R K).integrable_cut p.1.toric n
    have j := (R K).integrable_cut (s ψ).1.toric n
    refine (integral_sub i j).ge.trans (integral_mono (i.sub j) (a.integrable (R K).integrable) fun x => ?_)
    have : 0 ≤ D ((R K).G x) := o _
    simp only [Pi.add_apply]; grind
  have low := W.ratio_le (ψ := ψ) fun i => le_of_tendsto_of_tendsto (lim _) (w 1 _ (seg_centred _)) <|
    good.mono fun K f => f.2.low (by simpa using add_mem f.1 (sub_seg_centred dom i))
  have zero : Tendsto (fun j => W.mean (D j)) atTop (𝓝 (∫ _, (0 : ℝ) ∂W.μ)) := by
    choose F same using fun j => (a j).exists_finset
    refine integral_tendsto_of_tendsto_of_antitone (fun j => (a j).integrable W.integrable) (by simp) (.of_forall fun _ _ _ l => anti l _) ?_
    filter_upwards [W.mem _ (Set.countable_iUnion fun j => (F j).countable_toSet)] with x ⟨G, m, e⟩
    exact (t G m).congr fun j => same j _ _ fun φ m => e φ (Set.mem_iUnion_of_mem j m)
  refine squeeze_zero (fun j => num_nonneg Y (o j) (under_sum p).1) (fun j => (under j).trans ((div_le_iff₀ (a := W.mean (D j)) vol).1 ?_))
    (by simpa using zero.mul_const (Y.num (of H ^ (d + 1))))
  have := up ((s ψ).1.toric.sub (a j)) (sub_nonneg.2 ((anti j.zero_le).trans (by simpa using z.2)))
  rw [W.mean_sub (s ψ).1.toric (a j), ratio_sub (s ψ).1.toric (a j)] at this
  change ratio d Y H _ ≤ _
  linarith

end
end FormsAsCovers.Graph

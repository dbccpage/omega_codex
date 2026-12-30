import Gln.GaussianModel.SteinbergForms.Crossing.Sections.DenominatorIdeal
noncomputable section
namespace SteinbergForms.Sections
open GaussianFoundations GaussianFoundations.Laurent Maass RankTwoForms Filter Topology Filling Cover Frac Finset
open SteinbergRankThree (Bop)
open Filling.Divisor (std deg volume)
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {ι Λ : Type} [Fintype ι] {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)] {D N : Filling.Divisor n} {ε : ℝ}

section
variable {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {a u t : Frac Y 𝒰} {c p : ι → Frac Y 𝒰} {A : ι → Y.Pt → K.Sub Unit}

def HasKernel (a : Frac Y 𝒰) (A : Y.Pt → K.Sub Unit) : Prop :=
  ∀ f : ℕ → Y.ring, Tendsto (fun i => Y.gauss.mean fun y => exc (Bop.val ((f i).1 y)).range (A y)) 𝒰 (𝓝 ‖a * of 𝒰 f‖)

omit [NeZero n] in
theorem hasKernel_of_graph {g : Y.Pt → K.Map Unit Unit} {A} (h : (val a).HasGraph fun _ y => (g y).graph) (e : ∀ᶠ y in Y.gauss.mean.ae, (g y).ker = A y) :
    HasKernel a A := fun f => by
  rw [norm_def, map_mul, (h.mul_add (y := val (of 𝒰 f)) (Rand.hasGraph_mk.2 .rfl)).1.norm_eq]
  refine (tendsto_ultrafilterLimitMean (𝒰 := 𝒰) (f := fun i => Y.gauss.mean fun y => rk (((g y).graph.relComp (Bop.val ((f i).1 y)).graph).map .snd))
    (.of_mem (a := 0) (b := 1) fun _ => ⟨Weight.nonneg _ fun _ => rk_nonneg _, Weight.le_const _ fun _ => rk_le_one _⟩)).congr fun i => Y.gauss.mean.congr_ae (e.mono fun y e => ?_)
  simp only [← e, ← Lin.Map.rk_image]
  rw [← Lin.Map.image_comp, ← Lin.Map.graph_comp]
  congr 1; ext; simp [Lin.Sub.mem_map_snd, -Lin.Sub.mem_map]

theorem exists_killed (a : Frac Y 𝒰) (pos : 0 < ε) : ∃ t, a * t = 0 ∧ 1 - ‖a‖ - ε ≤ ‖t‖ := by
  obtain ⟨c, f, unit, e⟩ := a.exists_denom
  have key (i) : ∃ b : Y.ring, (f i * b).1 =ᶠ[Y.large] 0 ∧ 1 - Y.gauss.rank (f i).1 - ε ≤ Y.gauss.rank b.1 := by
    obtain ⟨D, m⟩ := (f i).2
    obtain ⟨t, le, big⟩ := (((Divisor.ample_std.tendsto_volume D).eventually_le_const (lt_add_of_pos_right 1 pos)).and (eventually_gt_atTop 0)).exists
    obtain ⟨b, mb, -, z, r⟩ := Y.gauss.exists_common_kernel (c := fun _ : Unit => (f i).1) Set.countable_empty
      (fun _ => ⟨m, fun y => ((Y.exists_on m).choose_spec.2 y).mono (by simp)⟩) (Divisor.ample_std.smul big)
    refine ⟨⟨b, _, mb⟩, z (), ?_⟩
    have k (X : K.Sub Unit) : (Lin.Sub.inter fun _ : Unit => X) = X := by ext; simp
    rw [show (1 - Y.gauss.mean _) = Y.gauss.rank (f i).1 by simp [k, Lin.Map.ker, Lin.Map.rk_preimage, Frames.List.rank, Bop.rank]] at r
    nlinarith [Y.gauss.rank_nonneg (f i).1, Y.gauss.rank_le_one (f i).1]
  choose b z le using key
  refine ⟨of 𝒰 c * of 𝒰 b, by rw [← mul_assoc, e, ← map_mul, of_congr (a := f * b) (b := 0) (.of_forall z), map_zero], ?_⟩
  rw [Frac.norm_unit_mul _ unit, ← Frac.norm_mul_unit a unit, e]
  exact le_of_tendsto_of_tendsto' (((tendsto_rank 𝒰 f).const_sub 1).sub_const ε) (tendsto_rank 𝒰 b) le

theorem excess_preimage_ker_le_rank_mul (v s b : Bop K) (X : K.Sub Unit) :
    exc ((Bop.val v).preimage X) (Bop.val b).ker ≤ 1 - exc (Bop.val v).range X - s.rank + exc (Bop.val (v * s)).range X + (b * s).rank := by
  have range (a b : Bop K) : (Bop.val (a * b)).range = (Bop.val a).image (Bop.val b).range := Lin.Map.image_comp ..
  refine (excess_triangle₄ _ (Bop.val s).range _).trans (add_le_add (le_of_eq ?_) (by rw [← Lin.Map.rk_image, ← range]; rfl))
  rw [range, ← FilledFibreForms.excess_preimage₄ _ (Bop.val s).range, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂ (Bop.val s).range, Lin.Map.rk_preimage, inf_comm]; simp [Bop.rank]

theorem splits_of_fractions (ha : HasKernel a fun y => univ.sup (A · y)) (hc : ∀ o, HasKernel (c o) (A o)) (narrow : ∀ k, deg N k < ε) (mu : u ∈ S Y 𝒰 N)
    (mp : ∀ o, p o ∈ S Y 𝒰 (D + N)) (full : 1 - ε < ‖u‖) (into : ∀ o, ‖c o * p o‖ < ε) (zero : a * u * t = 0) (fixes : 1 - ‖a * u‖ - ‖t‖ + ‖(u - ∑ o, p o) * t‖ < ε) :
    Y.Splits A D ε := by
  obtain ⟨_, -, ⟨d, rfl⟩, h⟩ := exists_common (s := univ) (D := Option.elim' N fun _ => D + N) (a := Option.elim' u p) (E := ε • std n 1 - N)
    (fun o _ => o.rec mu mp) fun k => by simpa using narrow k
  obtain ⟨v, mv, ev⟩ : u * d ∈ exact Y 𝒰 (ε • std n 1) := by simpa using h none (mem_univ _)
  choose q mq eq using fun o => show p o * d ∈ exact Y 𝒰 (D + ε • std n 1) by simpa using h (some o) (mem_univ _)
  obtain ⟨e, s, unit, es⟩ := (d⁻¹.1 * t).exists_denom
  have sum := ((((ha v).const_sub 1).sub (tendsto_rank 𝒰 s)).add (ha (v * s))).add (tendsto_rank 𝒰 ((v - ∑ o, q o) * s))
  simp only [map_mul, map_sub, map_sum, ev, eq, ← es, ← sum_mul, ← sub_mul, ← mul_assoc, Frac.norm_mul_unit _ unit, Frac.norm_mul_unit _ d.isUnit,
    Frac.norm_unit_mul _ d⁻¹.isUnit, Units.mul_inv_cancel_right, zero, norm_zero, add_zero] at sum
  obtain ⟨i, full, into, fixes⟩ := (((tendsto_rank 𝒰 v).eventually_const_le (by rwa [ev, Frac.norm_mul_unit _ d.isUnit])).and
    ((eventually_all.2 fun o => (hc o (q o)).eventually_le_const (by rw [eq, ← mul_assoc, Frac.norm_mul_unit _ d.isUnit]; exact into o)).and (sum.eventually_le_const fixes))).exists
  refine ⟨v i, (q · i), ⟨mv i, full⟩, (mq · i), into, le_trans ?_ fixes⟩
  refine (Weight.mono _ (g := fun y => 1 - exc (Bop.val ((v i).1 y)).range (univ.sup (A · y)) - ((s i).1 y).rank + exc (Bop.val (((v * s) i).1 y)).range (univ.sup (A · y)) +
    ((((v - ∑ o, q o) * s) i).1 y).rank) fun y => ?_).trans (by simp [Frames.List.rank])
  simp only [Pi.mul_apply, Pi.sub_apply, Finset.sum_apply, Subring.coe_mul, AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum]
  exact excess_preimage_ker_le_rank_mul ..
end

theorem Splitter.splits {l : Filter Λ} {K : Λ → Lin} [∀ j, Tensor (K j)] [∀ j, ValuedField (K j)] {Y : ∀ j, Fibre n (K j)} {a : ∀ j, Frac (Y j) 𝒰} {c}
    {A : ∀ j, ι → (Y j).Pt → (K j).Sub Unit} (h : Splitter l a 1 c D) (ha : ∀ j, HasKernel (a j) (total A j)) (hc : ∀ j o, HasKernel (c o j) (A j o)) (pos : 0 < ε) :
    ∀ᶠ j in l, (Y j).Splits (A j) D ε := by
  obtain ⟨N, u, p, lim, full, mu, mp, into, fixes⟩ := h
  choose t zero le using fun j => exists_killed (a j * u j) (half_pos pos)
  filter_upwards [eventually_all.2 fun k => (tendsto_pi_nhds.1 lim k).eventually_lt_const pos, Tendsto.eventually_const_lt (sub_lt_self 1 pos) full,
    eventually_all.2 fun o => Tendsto.eventually_lt_const pos (into o), Tendsto.eventually_lt_const (half_pos pos) (fixes t (by simp [Tends, zero, tendsto_const_nhds]))] with j x y z w
  exact splits_of_fractions (ha j) (hc j) x (mu j) (mp · j) y z (zero j) (by simp at w; linarith [le j])

end SteinbergForms.Sections

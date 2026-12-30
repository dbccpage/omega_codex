import Gln.GaussianModel.RankTwo.MainComponent.Curve.RowProportions
import Gln.GaussianModel.RankTwo.MainComponent.Curve.GeneralSublattices

noncomputable section
namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Filter Topology Scale Run

variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {𝓢 : Surface K P} {𝒰 : Ultrafilter I} {N : Fam K P I} {Y : I → K.Mod Unit} {a b k : ℝ}

theorem up_point_le {Y : K.Mod Unit} {E J : K.Sub Unit} (e : Basis Y E) (w : Y ≲ ball 0) (i : Indep e.rel J) (A Θ) :
    e.up (ball Θ ⊔ sub (J ⊔ e.rel.relPreimage A)) ≤ twist Θ Y ⊔ sub (J ⊔ A) := by
  have : Indep E J := by rw [← e.source]; sites
  have inf (U) : e.up U = e.up (U ⊓ sub E) := by rw [e.up_inf, e.up_sub, e.relImage_source, inf_of_le_left (e.up_le U)]
  have j := relImage_inf_pow (core_eq_bot w ▸ e.iso) i E
  rw [Hom.map_sup, ← sup_assoc, sup_comm, ← e.down_sub, e.up_sup (e.down_le _), e.up_down, inf, ← mul_lat (I := ball Θ ⊔ sub J), sup_mul_eq, mul_lat, mul_lat,
    e.up_sup inf_le_right, ← inf, e.up_ball, ← Hom.map_inf sub J, e.up_sub, inf_comm J, core_eq_bot w]
  simp only [pow_unit] at j
  simp only [j, Hom.map_sup, Hom.map_inf, Lax.map_bot]; order

namespace Surface.Rect
variable (h : 𝓢.Rect 𝒰 N.familySample a b) (l : Y ≤ N.lat)
include h l

theorem jensen (p : 0 ≤ k) (big : ∀ i, twist k (N.lat i) ≤ Y i) : ∃ C, ∀ Θ ≥ 0, (k + Θ) * 𝓢.gaussShare 𝒰 N Y k ≤ (k + Θ + b) * 𝓢.share 𝒰 N Y k + C := by
  refine (h.sees_cell l p).imp fun C sees Θ q => ?_
  obtain ⟨R⟩ : Nonempty (Run 𝓢.grids 𝒰) := inferInstance
  obtain ⟨r⟩ : Nonempty R.Row := inferInstance
  have w (i) : Y i ≲ ball 0 := ((l i).trans (N.lat_le_ball i)).within
  have s (i) : span (Y i) = N.source i := le_antisymm (by simpa using span.mono (l i)) (by simpa using span.mono (big i))
  have e (i) : Basis (Y i) (N.source i) := (s i ▸ nonempty_basis_span _ (w i)).some
  let M : Fam K P I := ⟨N.source, fun i z => (e i).rel.relPreimage (N.ker i z)⟩
  have iso (i) : (N.familySample i).Iso (M.familySample i) := by
    have := Samp.iso_sampled_relImage (core_eq_bot (w i) ▸ (e i).iso.symm) (N.ker i)
    rw [s, N.samp_source_ker_eq_samp] at this; simpa using! this
  have rank (i) : (M.familySample i).rank = (N.familySample i).rank := (iso i).rank_eq.symm
  have own : (R.row M).LenLe (R.of M.lat) (R.van M (one r) ⊤ Θ) (Θ ^ 2 / 2 + b * Θ) :=
    lenLe_row (M := fun i _ _ _ => M.lat i) (Z := fun i C r ω => C.van (M.ker i) ω {r} univ Θ) r (fun i _ _ => .of_ball (fun _ => M.lat_le_ball i) fun _ => Grid.ball_le_van _) <|
      Grids.degree_of_rowBound (fun i => rank i ▸ h.rank_pos i) (fun ε e => (h.rows ε e).mono fun i h => h _ (iso i)) Θ q
  simp only [Run.row, Run.scale, rank] at own
  let V : R.Mod := fun j ω => (e (R.i j)).up (R.van M (one r) ⊤ Θ j ω)
  have top : (R.row N).LenLe (R.of Y) V (Θ ^ 2 / 2 + b * Θ) := own.shorter <| .of_forall fun j ω => by
    convert Shorter.relImage (e (R.i j)).rel _ _ using 1
    exacts [(e _).up_lat.symm, rfl]
  obtain ⟨t, -, most, least⟩ := exists_cols (R := R) (t := ⊥) (x := k + Θ + b) (.of_le (x := 0) (by simp)) (by linarith [h.snd_nonneg])
  have rest := h.lenLe_of_points (M := R.of Y ⊓ V) (Z := R.van N (one r) t (k + Θ)) l k r .univ most <| by
    filter_upwards [R.eventually (p := fun i C => On C.sitesᶜ (e i).rel) (.of_forall fun i =>
      (Site.exists_large (eventually_on (e i).rel)).elim fun _ o => (𝓢.grids.off o.1).mono fun _ => On.compl o.2)] with j o
    refine ⟨withinEach (inf_le_of_left_le (of_mono l)) le_rfl j, fun ω _ => ?_⟩
    rw [Run.van, Grid.van_eq_inf']
    refine (len_finsetInf_le _ _ _ fun _ _ => Grid.within_van _ (inf_le_left.trans_within (w _))).trans (sum_le_sum fun c _ => ?_)
    have := ((R.C j).cone ω).on_ker (r j) c
    have i : (R.of Y ⊓ V) j ω ≤ _ := inf_le_of_right_le <| ((e _).up_mono ((Grid.van_le _ (mem_singleton_self _) (mem_univ c)).trans
      (by gcongr; exact inf_le_right))).trans (up_point_le (J := ((R.C j).cone ω).ker (r j) c) (e (R.i j)) (w _) (by sites) (N.ker _ ((R.C j).pt ω (r j) c)) Θ)
    have := w (R.i j)
    rw [Grid.van_point, Grid.van_point]
    refine (len_mono_left i _).trans_eq ?_
    rw [len_sup_of_le le_sup_right, len_twist_left _ _ _]; simp [add_comm k]
  rw [cell_univ] at rest
  have up := (top.add rest).add ((h.plain.near_row (T := ⊤) r least).mono (inf_le_inf_right _ (of_mono l)) le_rfl).lenLe
  have low := (h.plain.lenGe_row r q (R.long_cols _)).tw k
  have mid := (sees (k + Θ) (by linarith) R r .univ).2
  rw [tw_van] at low
  rw [cell_univ, Weight.prob_univ, Weight.IsMean.mass_eq] at mid
  linarith [mid.le (up.sub_bot low fun j _ => big _) fun j => div_pos (mul_pos (R.C j).pos (h.rank_pos _)) (R.C j).γ.pos]

theorem gaussShare_le_const (p : 0 ≤ k) : 𝓢.gaussShare 𝒰 N Y k ≤ 𝓢.share 𝒰 N Y k := by
  have j : 𝓢.Has 𝒰 N _ k k := has_twist_lat p (fun _ => le_rfl) le_rfl
  obtain ⟨C, c⟩ := h.jensen (sup_le l j.le) p fun _ => le_sup_right
  rw [j.share_sup h.toEven l, j.gaussShare_sup h.toEven l] at c
  by_contra! n
  obtain ⟨Θ, q, x⟩ := ((eventually_ge_atTop 0).and (((tendsto_atTop_add_const_left _ k tendsto_id).atTop_mul_const (sub_pos.2 n)).eventually_gt_atTop
    (b * 𝓢.share 𝒰 N Y k + C))).exists
  rw [id] at x; linarith [c Θ q]

end Surface.Rect

instance : Maximum 𝓢 𝒰 where
  gaussShare_le {N a b Y m} h l m₀ := le_of_forall_pos_le_add fun ε e => by
    have p : 0 ≤ ∫ Λ, m Λ := MeasureTheory.integral_nonneg m₀
    obtain ⟨θ, lt, top⟩ : ∃ θ > ∫ Λ, m Λ, ∀ Λ, m Λ ≤ θ :=
      m.exists_forall_le.elim fun B h => ⟨max B (_ + 1), lt_max_of_lt_right (lt_add_one _), fun _ => le_max_of_le_left (h _)⟩
    have old (i) : 𝓢.g.IsMeanExchangeable (N.ker i) := Samp.sampled_old_iff_old_inf.1 (h.old i)
    choose Z i gen using fun i => exists_general_sublattice 𝓢.g (N.ker i) (l i) (N.lat_le_ball i).within p lt (mul_pos e (h.rank_pos i))
      fun _ p => ⟨_, h.tendsto_gauss (l i) p⟩
    have z : Z ≤ N.lat := le_trans i l
    suffices 𝓢.gaussShare 𝒰 N Y (∫ Λ, m Λ) - 𝓢.gaussShare 𝒰 N Z θ + (𝓢.share 𝒰 N Z θ - 𝓢.share 𝒰 N Y m) ≤ ε by
      linarith [h.gaussShare_le_const z (p.trans lt.le)]
    refine le_of_tendsto' (((h.tendsto_gaussShare l _).sub (h.tendsto_gaussShare z _)).add ((h.tendsto_share z _).sub (h.tendsto_share l _))) fun j => ?_
    have one := 𝓢.w.lenShare_vanish_le_add (N.lat j) (N.kernel j) (fun _ => θ) (fun z => m (𝓢.plane z)) (Z j) (z j).within ((z j).trans (N.lat_le_ball j)).within
    have two := 𝓢.w.lenShare_le_lenShare _ (i j) (N.withinAll j (l j) fun z => m (𝓢.plane z))
    have three : (𝓢.w fun z => max (θ - m (𝓢.plane z)) 0 * exc (span (Z j)) (N.kernel j z)) ≤ 𝓢.w fun z => (θ - m (𝓢.plane z)) * rk (span (Z j)) :=
      𝓢.w.mono fun z => by rw [max_eq_left (sub_nonneg.2 (top _))]; exact mul_le_mul_of_nonneg_left (excess_le_rk₂ ..) (sub_nonneg.2 (top _))
    have := gen j
    rw [Fam.lenShare_ker (l j).within, Fam.lenShare_ker (z j).within] at this
    simp only [Weight.mul_const, Weight.map_sub, Weight.const, Weight.IsMean.mass_eq, Surface.mean_level] at three
    simp only [← sub_div, ← add_div, div_le_iff₀ (h.rank_pos j), MeasureTheory.SimpleFunc.const_apply]; linarith

end RankTwoForms.Component

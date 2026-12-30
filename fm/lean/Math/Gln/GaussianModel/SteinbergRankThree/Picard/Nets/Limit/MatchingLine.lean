import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Limit.Edges
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Limit.MatchingIdealProduct
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.LimitTerms

noncomputable section

namespace SteinbergRankThree.Picard

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Lam Filter Topology Set Function
open scoped NNRat NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {𝒰 : Ultrafilter ℕ} {Ω : Lin} [Tensor Ω] [Complete Ω] {P ι κ D : Type}
  [MulAction 𝔾 P] {S : Surface Ω 𝔾 P} {v : S.Var} [Fintype ι] [DecidableEq ι] [Fintype κ] {τ : RescaledFrameLimit K 𝒰 v}

theorem Edge.iInf_sub {R : Roots K ι} (A : R.At) (m : κ ⊕ κ ≃ ι) {e : κ → Edge ι} (h : ∀ j, (e j).a = m (.inl j) ∧ (e j).b = m (.inr j)) {t : κ → ℝ} (p : 0 ≤ t)
    (w : ∀ a, graphCostWidth * ∑ j, t j ≤ A.w a) : ⨅ j, (e j).sub A (t j) = A.source.sub (A.framings.ideal (weight e t)) := by
  refine le_antisymm ((le_inf ?_ le_rfl).trans (iInf_sub_le A (fun j k n => by simp [ends, h, n, n.symm]) p w)) (le_iInf fun j => ?_)
  · refine (Label.Source.space_pi ..).ge.trans' (le_iInf (m.surjective.forall.2 ?_))
    have (j : κ) (b) := (iInf_le (fun j => (e j).sub A (t j)) j).trans ((Label.Source.sub_le ..).trans ((A.comap (e j).ends).space_le b))
    rintro (j | j); exacts [(h j).1 ▸ this j true, (h j).2 ▸ this j false]
  refine le_trans (Ideals.ideal_mono (.of_forall fun i g z => ?_)) ((A.sub_ideal_comap (e j).ends
    ((isWeight_graphGap true false (e j).measurable (e j).bounded).power (.expo _))).trans_le inf_le_right)
  exact (Finset.prod_le_prod_of_subset_of_le_one (Finset.subset_univ {j}) fun _ _ _ => pow_le_one' (graphGap_le_one ..) _).trans_eq (Finset.prod_singleton ..)

namespace RescaledFrameLimit

variable (τ) in
def cost : ℝ := τ.S₀.bound / rate ⊔ graphCostWidth

theorem Window.isGraph {w : D → ι → ℝ} (𝒲 : τ.Window w) (d) (e : Edge ι) (loose : Loose e.U) {s θ : ℝ} (p : 0 < s) (o : 0 ≤ θ)
    (l : ∀ a, τ.cost * (s * θ) < w d a) :
    Modules.IsGraph (𝒲.frame d e.a) (𝒲.frame d e.b) s e.U θ (τ.sub fun n => e.sub (𝒲.term n d) (τ.t n * (s * θ))) := by
  let f : Edge Bool := { e with a := true, b := false, ne := by simp }
  have r := rate_pos; have b := τ.S₀.bound_pos
  have lim {ψ : Profile 𝔾} {θ} (k : ψ.peak ≤ θ) (l : ∀ a, τ.cost * (s * θ) < w d a) := (𝒲.lim d e.a).D_wide (𝒲.lim d e.b) (ψ := s • ψ)
    (by simpa only [frame_sites] using 𝒲.disjoint e.ne) <| by
      have := ψ.peak_nonneg.trans k
      refine le_inf ?_ ?_ <;> grw [width_eq, ← l, cost, ← le_sup_left, Divisor.peak_smul, k, sup_of_le_left p.le] <;> exact le_of_eq (by field_simp)
  refine ⟨τ.on_sub fun n => On.mono (((𝒲.term n d).comap e.ends).source.on_sub_T _) (iUnion_subset ?_), fun {ψ} k => ?_, fun {ψ} k => ?_⟩
  · rintro (_ | _); exacts [((𝒲.lim d e.b).sites n).trans subset_union_right, ((𝒲.lim d e.a).sites n).trans subset_union_left]
  · have u (g : 𝔾) : ψ g ≤ θ := (k g).trans (indicator_apply_le' (fun _ => le_rfl) fun _ => o)
    refine (τ.sub_mono fun n => ?_).trans (lim (Divisor.peak_le.2 u) l).le
    have t := τ.pos n
    refine f.ideal_le_D _ ((isWeight_graphGap true false e.measurable e.bounded).power (.expo _)) (.of_forall fun _ _ _ => le_rfl) fun g => ?_
    suffices 0 < ψ g → g ∈ e.U by simpa [t.le, p.le, t, p, u]
    exact fun h => mem_of_indicator_ne_zero (h.trans_le (k g)).ne'
  obtain ⟨V, op, sub, sp⟩ := loose
  obtain ⟨χ, one, supp, le⟩ := Maass.exists_profile (G := 𝔾) e.bounded op sub
  obtain ⟨x, x0, k⟩ := e.bounded.exists_forall_le' ψ.continuous.continuousOn k
  obtain ⟨y, y0, y1, l⟩ := ((eventually_le_nhds x0).and (eventually_all.2 fun a => ((tendsto_id.const_mul s).const_mul _).eventually_lt_const (l a))).exists_gt
  have y2 := o.trans y0.le
  have pk : (ψ ⊓ y • χ).peak ≤ y := by grw [inf_le_right, Divisor.peak_smul, Divisor.peak_le.2 le]; simp [y2]
  refine (Frame.D_anti _ _ (Divisor.scale_mono s inf_le_left)).trans ((lim pk l).ge.trans (τ.sub_mono fun n => ?_))
  have t := τ.pos n
  have := Edge.Above.le_ideal_of_isFan (T := ((𝒲.term n d).comap e.ends).framings) (e := fun _ : Unit => f) (α := fun _ => τ.t n • s • (ψ ⊓ y • χ))
    (s := fun _ => τ.t n * (s * y)) (t := fun _ => τ.t n * (s * θ))
    ⟨fun _ => sp.mono le_rfl fun g m => supp fun z => m (by simp [z]), fun _ g m => by simp [t.le, p.le, y2, one g (subset_closure m), y1.trans (k g (subset_closure m))],
      fun a => ((mul_lt_mul_of_pos_left (l _) t).trans_eq (𝒲.w_eq ..).symm).trans_le' <| by
        grw [Divisor.peak_smul, Divisor.peak_smul, pk, sup_of_le_left t.le, sup_of_le_left p.le, id, cost, ← le_sup_right]
        rw [Fintype.sum_unique, mul_left_comm]⟩
    ⟨injective_of_subsingleton _, fun _ _ => f.ne.symm⟩ fun _ => by gcongr
  unfold Edge.weight at this
  simp only [iInf_const, Finset.univ_unique, Finset.prod_singleton] at this
  exact (le_inf ((Label.Source.space_pi ..).ge.trans' (le_iInf (Bool.rec (Frame.D_le_right ..) (Frame.D_le_left ..)))) le_rfl).trans this

variable (τ) in
theorem isMatching (m : κ ⊕ κ ≃ ι) {e : κ → Edge ι} (h : ∀ j, (e j).a = m (.inl j) ∧ (e j).b = m (.inr j)) (loose : ∀ j, Loose (e j).U) {t w} {r : ℕ+}
    (b : Frac.Broad (edgeLine e t w, r)) (thin : τ.cost * ∑ j, (t j : ℝ) < r) :
    (τ.windows ι).IsMatching m (fun j => (e j).U) (fun j => t j / (rate * r)) (edgeLine e t w, r) := by
  filter_upwards [eventually_ge_atTop {(edgeLine e t w, r)}] with D d
  filter_upwards [eventually_ge_atTop 1] with s l
  have i := b.inside (D := D) (d (by simp))
  have p := rate_pos; have c : 0 ≤ τ.cost := le_sup_of_le_right (by simp)
  have eq (n j) : t j * (τ.step s r n).1 = τ.t n * (s * (t j / (rate * r))) := by simp only [sup_of_le_right l]; ring
  have wide (a : ι) : τ.cost * (s * ((∑ j, (t j : ℝ)) / (rate * r))) < widths (Frac.bound D) s (ratio (edgeLine e t w) r) a := by
    grw [widths, sup_of_le_right l, ← le_sup_left]; field_simp; exact thin
  refine ⟨_, ?_, fun j => by
    rw [← (h j).1, ← (h j).2]
    exact ((τ.scales ι (Frac.bound D)).win s).isGraph _ (e j) (loose j) (by positivity) (by positivity) fun a => (wide a).trans_le' <| by
      gcongr τ.cost * (s * (?_ / _)); exact Finset.single_le_sum (f := fun j => (t j : ℝ)) (by simp) (by simp)⟩
  refine Eq.trans (congrArg τ.sub (funext fun n => ?_)) (τ.sub_iInf _)
  have := τ.pos n
  simp only [Scales.term_edgeLine _ i, eq]
  refine (Edge.iInf_sub _ m h (fun _ => by dsimp; positivity) fun a => ?_).symm
  grw [Window.w_eq, ← wide, cost, ← le_sup_right, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_div, mul_left_comm]

end RescaledFrameLimit
end SteinbergRankThree.Picard

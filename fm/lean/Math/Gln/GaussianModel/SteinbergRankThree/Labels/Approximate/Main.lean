import Gln.GaussianModel.SteinbergRankThree.Labels.Approximate.Operators
import Gln.GaussianModel.SteinbergRankThree.Labels.Approximate.Cuts

namespace SteinbergRankThree.Near
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Filter MeasureTheory
open scoped Pointwise

variable [Datum] [NormalBases] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H : Type} [Leaf P] [Group Γ] [MulAction Γ P]
  [LeafAction P Γ] [MulAction Γ H] [TopologicalSpace H] [MeasureSpace H] {Z₀ : Set H} {n : ℕ}

theorem eventually_label [τ : Transversal Γ H] (s : Finset Γ) (𝒵) (h : Separated P K Γ H) (w : IsWindow Z₀) (pos : 0 < n) :
    ∀ᶠ S : Set Site in Site.large, ∀ᶠ t in atTop, ∀ R : Chart fun i => Jet P (t * σ.N i),
      ordMap K R (fun _ => 1) = 1 → Disjoint S R.sites → Nonempty (NearLabel K Z₀ s 𝒵 n R S) := by
  have := τ.countable; have := τ.secondCountable; have := τ.borel; have := τ.finite
  have := ProbabilityTheory.cond_isProbabilityMeasure_of_finite w.pos (measure_ne_top_of_subset subset_closure w.bounded.measure_ne_top)
  obtain ⟨u, law, const⟩ := exists_label (ValuedField.const_isRich (K := K)).packings (ProbabilityTheory.cond volume Z₀)
  have e := law ▸ isCut_proj u
  have p : (0 : ℝ) < 1 / n := by positivity
  obtain ⟨c, one, rel⟩ := NormalBases.out (e := fun Z => (constants P K).onMap (proj u Z)) s 𝒵 (separates h) w
    ⟨by simp [e.univ], fun a b => by simp [e.inter a b], fun a b d => by simp [e.union a b d],
      fun a => by rw [← e.rank_eq a, ← (constants P K).rk_eq, Hom.map_image, Lax.map_top]⟩ (fun Z => ⟨(proj u Z).graph, trivial, by simp⟩) (half_pos p)
  choose a acts o using fun γ => exists_acts Γ (c γ)
  have one := (acts 1).eventually .one (one.trans_lt (half_lt_self p))
  have comm := s.eventually_all.2 fun γ g => 𝒵.eventually_all.2 fun Z z => eventually_imp_distrib_left.2 fun m =>
    ((acts γ).mul (.const _)).eventually ((Acts.const _).mul (acts γ)) (((rel γ g).1 Z z m).trans_lt (half_lt_self p))
  have mul := s.eventually_all.2 fun γ g => s.eventually_all.2 fun δ d =>
    (((acts γ).shift δ).mul (acts δ)).eventually ((acts _).mul (.const _)) (((rel γ g).2 δ d).trans_lt (half_lt_self p))
  obtain ⟨T, t, k⟩ := u.exists_on
  filter_upwards [eventually_thick.1 (one.and (comm.and mul)), eventually_countable_forall.2 o,
    eventually_countable_forall.2 fun γ => (acts γ).tame pos, Site.eventually_subset t] with S rel o tame l
  filter_upwards [rel n, s.eventually_all.2 fun γ _ => tame γ] with t rel tame R r d
  exact ⟨{
    cut Z := .mk _ ⟨0, divisible_proj u const Z⟩
    isCut := ⟨Bop.ext e.univ, fun a b => Bop.ext (e.inter a b), fun a b d => Bop.ext (e.union a b d), e.rank_eq⟩
    on_cut Z := show On S (proj u Z).graph from hasMap_proj u (k.subset l) Z
    norm_cut Z := by simpa using (Bop.norm_le_iff (a := .mk _ ⟨0, divisible_proj u const Z⟩) (t := 0)).2 (divisible_proj u const Z)
    c γ z := a γ ⟨t, R, z⟩
    «on» γ z := o γ ⟨t, R, z⟩
    one z m := (rel R r d z m).1
    comm γ g Z i b z m := (rel R r d z m).2.1 γ g Z i b
    mul γ g δ i z m := (rel R r d z m).2.2 γ g δ i
    tame γ g := tame γ g R r d }⟩

instance : NearLabels where
  out s 𝒵 n S h w pos _ i := by
    obtain ⟨T, t, e⟩ := Site.exists_large (eventually_label s 𝒵 h w pos)
    obtain ⟨g, -, l⟩ := exists_perm_into (T := S) Set.countable_empty t (by simpa)
    rw [Set.empty_union] at l
    exact e.mono fun t e R o d => move_inv_move R g ▸ (e _ (chart_one_move o g⁻¹) (.of_image (f := g) (by
      simpa [Set.image_image] using d.mono_left l))).map (·.move l)

end SteinbergRankThree.Near

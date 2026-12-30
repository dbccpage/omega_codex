import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.LetterChain
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.ColengthLimit
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Eigenvalues.Main
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.TrivialValuation

noncomputable section
namespace SteinbergRankThree.Gauss.Sections
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Hodge Finset RankTwoForms RankTwoForms.ValuedField

variable {F : Lin} [Tensor F] [Complete F] {V : Hodge.Variety F} {N A : F.Sub Unit} {T : Set Site} (Γ : Sections V N A T) {B : Fibre V.const}
  {I K : B.κ.Sub Unit} {θ d ε ε' c : ℝ}

theorem words_mono (l : I ≤ K) (e : ε' ≤ ε) (s) : Γ.words s I ε' ≤ Γ.words s K ε :=
  inf_le_inf_left _ <| (atLeast_mono subset_rfl (fun _ _ => (perm _).mono l) _).trans (atLeast_antitone _ _ (by gcongr))

theorem excess_words_le (W : Whole V) (i : On T I) (o : On T K) (ik : I ≤ K) (k : K ≤ B.c N) (p : 0 < θ) (d0 : 0 ≤ d) (e : ε' < ε)
    (h : ∀ w : B.Arc, w.potential θ N A I ≤ w.potential θ N A K + d) (lt : d / (ε - ε') * (V.cls (sys N A) ⬝ V.cls (sys N A)) < c) :
    ∀ᶠ s in late V, exc (Γ.words s K ε') (Γ.words s I ε ⊔ B.c (Γ.relations s)) / exc (Γ.source s) (Γ.kernel s) / s.unit ≤ c := by
  rcases (Variety.cls_dot_nonneg (V := V) (sys N A) (sys N A)).eq_or_lt with z | v0
  · filter_upwards [Γ.eventually_corank (B := B) (c := c) (by simpa [← z] using lt), Γ.eventually] with s h ⟨_, _, _, _⟩
    grw [← (h (Γ.words s I ε)).2, corank, show Γ.words s K ε' ≤ _ from inf_le_left]
  have γ := sub_pos.2 e
  rcases le_total 1 ε with e1 | e1
  · refine .of_forall fun s => ?_
    rw [excess_eq_zero₂.2 (le_sup_of_le_left (by simp [Layout.words, words, Nat.ceil_eq_zero.2 (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 e1) s.m.cast_nonneg)]))]
    grw [← lt]; simp only [zero_div]; positivity
  have level {Z 𝒴 δ} z j := W.level (Z := Z) (𝒴 := 𝒴) (δ := δ) Γ.finite v0 z j
  have min := Γ.eventually.mono fun _ h => h.min
  generalize V.cls (sys N A) ⬝ V.cls (sys N A) = v at *
  obtain ⟨η, small, η0 : 0 < η⟩ := (((ContinuousAt.eventually_lt (f := fun η : ℝ => (d + η) * v + (v + 1) * η) (g := fun η => c * (ε - ε' - η)) (x₀ := 0)
    (by fun_prop) (by fun_prop) (by simpa [div_mul_eq_mul_div, div_lt_iff₀ γ] using lt)).and (eventually_lt_nhds γ)).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  obtain ⟨E, _, _, j, t⟩ := exists_trivial B.κ
  obtain ⟨Z, q, 𝒴, δ, δ0, z, y, step⟩ := Fibre.step W j t Γ.finite ik k p d0 η0 h
  have x := W.top ▸ Γ.finite.over
  have good {K} (k : K ≤ B.c N) : (latticeSystemMk N A (cutLat θ (j (B.c N)) (j K))).Good (B.c.push j) := LatticeSystem.good_iff.2 ⟨x, Fibre.cutLat_le p.le k, θ, le_sup_right⟩
  filter_upwards [level z (2 * q + 1) y δ0, Γ.eventually, min, (tendsto_stage_index_atTop V).eventually_ge_atTop (2 * q + 1),
    ((tendsto_natCast_atTop_atTop.comp (tendsto_stage_index_atTop V)).const_mul_atTop η0).eventually_ge_atTop (2 * q + 1)]
    with s ⟨P, oP, eP, level⟩ ⟨u, r, pad, _⟩ min mq (big : _ ≤ η * s.m)
  have gap : (ε - ε' - η) * s.m ≤ (⌈(1 - ε') * s.m⌉₊ - ⌈(1 - ε) * s.m⌉₊ - 2 * q : ℝ) := by
    linarith [Nat.le_ceil ((1 - ε') * s.m), Nat.ceil_lt_add_one (mul_nonneg (sub_nonneg.2 e1) s.m.cast_nonneg)]
  have := sub_pos.2 small.2; have : 0 < s.m := by omega
  have key := Fibre.Steps.words_le (j := j) (η := η) (c := θ * (d + η) * (s.unit * v)) p.le (Sys.source_mem_sys.1 x.source) Γ.on_N Γ.on_A i o ik k t (Γ.layout s) p pad
    (by positivity) (by omega) (le_trans (by positivity) gap) (fun a b ab N' A' M n' a' m' e =>
      step _ ((LatticeSystem.good_plain oP).mul (((good (ik.trans k)).pow a).mul ((good k).pow b))) _ (by positivity) (by simpa [← pow_add, ab] using level)
        T N' A' M Γ.on_N Γ.on_A i o n' a' m' (by rw [e, eP, LatticeSystem.plain_mul _ oP (W.top ▸ z.over), pow_add, pow_add]; ac_rfl)) min
  replace key := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left gap p.le) (exc_nonneg ..)).trans key
  grw [(le_div_iff₀' (by positivity)).2 key, ← (div_le_iff₀ ‹_›).2 small.1.le]
  exact le_of_eq (by field_simp)

end SteinbergRankThree.Gauss.Sections

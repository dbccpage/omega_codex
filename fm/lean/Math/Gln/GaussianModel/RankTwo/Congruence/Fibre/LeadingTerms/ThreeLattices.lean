import Gln.GaussianModel.RankTwo.Congruence.Fibre.LeadingTerms.ExponentZero
import Gln.GaussianModel.RankTwo.Congruence.Fibre.LeadingTerms.NearlyDivisibleLattice
import Gln.GaussianModel.RankTwo.Congruence.Fibre.LeadingTerms.NearlyCompleteLattices
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Statement
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.HullPreservation.FarDimensions
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.HullPreservation.HullComparison

namespace RankTwoForms.Congruence.Fibre.Choice
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Heights Heights.Complete Filter Topology MeasureTheory RankTwoForms.Congruence.Fibre.Keeps
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} (𝓢 : Surface K P)

structure Chosen (X : Frame K P) (r C n ε ℓ : ℝ) (f : Fin 2 → Level) (Y : K.Mod Unit) (M : Fin 2 → K.Mod Unit) (N : K.Mod Unit) : Prop where
  le : N ≤ X.lat
  source : Y ≤ X.lat
  within : X.lat ≲ Y
  le_top (j) : M j ≤ N
  between (j) : Between 𝓢 X (Kind.far r C n (f j)).m (C * r) 0 ℓ (M j)
  exponent (j) : 𝓢.w.lenShare (vanish N X.kernel fun z => (Kind.far r C n (f j)).m (𝓢.plane z)) (M j) ≤ ℓ * X.rank
  near : X.len (M 0) Y ≤ ℓ
  values : (𝓢.g fun z => len Y (N ⊔ sub (X.kernel z))) ≤ ℓ * X.rank
  generates (c : Chart N) : (1 - ℓ) * X.rank ≤ 𝓢.g.share (c.kernel X.kernel) (c.leads (M 0) ⊔ c.leads (M 1))
  le_hull (c : Chart N) (j) : (n ^ 2 - (∫ Λ, f j Λ ^ 2) - ε - ℓ) * (r ^ 2 * X.κ * X.rank) ≤ 𝓢.g.hull (n ^ 2 * r ^ 2 * X.κ) (c.leads (M j)) (c.kernel X.kernel)

variable {𝓢}

theorem lenShare_le {X : Space K P} {M N : K.Mod Unit} (w : Weight P) (m : P → ℝ) (i : M ≤ X.lat) (v : X.lat ≲ N) (b : Bdd m := by fun_prop) :
    w.lenShare (vanish N X.kernel m) M ≤ w.lenShare (X.vanish m) M + w fun z => len X.lat (N ⊔ sub (X.kernel z)) := by
  have b₁ := bdd_len M (X.vanish m)
  have b₂ := bdd_len X.lat fun z => N ⊔ sub (X.kernel z)
  rw [w.lenShare_def, w.lenShare_def, ← w.map_add]
  refine w.mono (fun z => ?_) (bdd_len M _)
  rw [← len_twist (m z) X.lat (N ⊔ _), Hom.map_sup, twist_sub]
  exact (len_triangle M (twist (m z) X.lat ⊔ sub (X.kernel z)) (twist (m z) N ⊔ sub (X.kernel z))).trans_eq
    (congrArg _ (len_sup_of_le (le_sup_right (a := twist (m z) N))))

variable (𝓕 : Frames 𝓢) in
def Chooses (r C n ε : ℝ) (f : Level) : Prop := ∀ ⦃I : Type⦄ (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] (X : I → Frame K P), (∀ i, (X i).Valid) →
  Tendsto X 𝒰 (𝓕.frames (n * r ^ 2) (C * r)) → 𝓢.IsFrame 𝒰 (fun i => (X i).toSample₂) (fun i => (X i).κ) (n * r ^ 2) (C * r) →
  ∀ 𝒴 ∈ 𝓕.complete (.far r C n f), ∀ ℓ ∈ Set.Ioc 0 1, ∀ᶠ i in 𝒰, ∀ 𝓒, Supplies 𝓢 (X i) 𝓒 → (X i).toSample₂.Steady 𝓢.g →
    ∃ Y M N, (X i, Y) ∈ 𝒴 ∧ (∀ j, M j ∈ 𝓒) ∧ N ∈ 𝓒 ∧ Chosen 𝓢 (X i) r C n ε ℓ ![f, 0] Y M N

theorem chosen_of_keeps {X : Frame K P} {r C n ε ℓ f Y M Z} (h : Keeps 𝓢 X r C n ε (ℓ ^ 2 / 8) f Y M) (x : X.Valid) (l : ℓ ∈ Set.Ioc 0 1) (y : Y 0 ≤ X.lat) (y' : X.lat ≲ Y 0)
    (steady : X.toSample₂.Steady 𝓢.g) (i : Z ≤ X.lat) (v : X.lat ≲ Z) (gauss : X.defect 𝓢 0 (C * r) Z ≤ ℓ ^ 2 / 8)
    (points : excess 𝓢.w X.1 X.lat Z ≤ ℓ / 4) (n1 : n ^ 2 ≤ 1) : Chosen 𝓢 X r C n ε ℓ f (Y 0) M (M 0 ⊔ M 1 ⊔ twist (ℓ / 4) Z) := by
  obtain ⟨l0, l1⟩ := l
  have small : ℓ ^ 2 / 8 ≤ ℓ / 2 := by nlinarith
  have r0 := x.rank_pos
  have k0 := x.κ_pos
  have := x.hasLim
  have up (j) : M j ≤ M 0 ⊔ M 1 := by fin_cases j; exacts [le_sup_left, le_sup_right]
  have le := sup_le (h.between 0).le (h.between 1).le
  have ge := (h.between 0).within.trans (.of_le (up 0))
  have top := sup_le le ((twist_le Z (by positivity : 0 ≤ ℓ / 4)).trans i)
  obtain ⟨c⟩ := Chart.nonempty (M 0 ⊔ M 1)
  have out : excess 𝓢.g X.1 Z (M 0 ⊔ M 1) ≤ ℓ ^ 2 / 4 := by
    have := x.gauss_le 𝓢 0 (C * r) Z
    have w := (h.between 0).within
    rw [share_eq] at this
    linarith [excess_triangle 𝓢.g x.1 Z (twist (C * r) X.lat) (M 0), excess_mono 𝓢.g x.1 (le_refl Z) (up 0), (h.between 0).excess_twist_le x]
  have key (d : Chart (M 0 ⊔ M 1 ⊔ twist (ℓ / 4) Z)) {U} (u : U ≤ M 0 ⊔ M 1) {Λ} (p : 0 ≤ Λ) :
      𝓢.g.hull Λ (c.leads U) (c.kernel X.kernel) ≤ 𝓢.g.hull Λ (d.leads U) (d.kernel X.kernel) + Λ * (ℓ * X.rank) := by
    refine (hull_le_larger (allSteady x · top steady) c d rfl u (by within) (by within) (by positivity) p).trans (add_le_add le_rfl ?_)
    rw [mul_div_assoc]; gcongr; rw [div_le_iff₀ (by positivity)]; linarith [(div_le_iff₀ r0).1 out]
  refine ⟨top, y, y', fun j => le_sup_of_le_left (up j), fun j => (h.between j).deeper x le_rfl (by linarith), fun j => ?_, by linarith [h.near 0], ?_, fun d => ?_,
    fun d j => ?_⟩
  · have m := (h.between j).le
    have a := (div_le_iff₀ r0).1 ((x.points_le 𝓢 _ (C * r) (M j)).trans (h.between j).defect)
    have b : excess 𝓢.w X.1 X.lat (M 0 ⊔ M 1 ⊔ twist (ℓ / 4) Z) ≤ ℓ / 2 := (excess_mono 𝓢.w x.1 (le_refl X.lat) (le_sup_right (b := twist (ℓ / 4) Z))).trans <| by
      linarith [excess_triangle 𝓢.w x.1 X.lat Z (twist (ℓ / 4) Z), excess_self 𝓢.w x.1 Z (by positivity : 0 ≤ ℓ / 4)]
    exact (lenShare_le 𝓢.w _ m (by within)).trans (by linear_combination a + (div_le_iff₀ r0).1 b + X.rank * small)
  · have w := (h.between 0).within
    refine (𝓢.g.mono (fun z => le_add_of_nonneg_of_le (len_nonneg ..) (len_mono_right _ (sup_le_sup_right (le_sup_of_le_left (up 0)) _))) (bdd_len (Y 0) _)
      ((bdd_len (M 0 ⊔ M 1) fun z => Y 0 ⊔ sub (X.kernel z)).add (bdd_len (Y 0) fun z => M 0 ⊔ sub (X.kernel z)))).trans ((h.values 0).trans (by gcongr; linarith))
  · have := key d le_rfl zero_le_one
    have e : span (M 0 ⊔ M 1) = X.source := by simpa only [span_lat] using (span.mono le).antisymm ge.span_le
    simp only [Weight.hull_one, c.leads_self, d.leads_sup (le_sup_of_le_left (up 0))] at this
    rw [Weight.share_def _ (c.kernel _)] at this
    simp only [c.excess_kernel, e, x.rank_eq, Weight.const, Weight.IsMean.mass_eq] at this; linarith
  · have low := h.le_hull c j
    rw [Chart.fibre, Samp.hull_sampled _ (c.kernel X.kernel) _] at low
    linear_combination low + key d (up j) (by positivity : 0 ≤ n ^ 2 * r ^ 2 * X.κ) + (r ^ 2 * X.κ * ℓ * X.rank) * n1

theorem chooses {𝓕 : Frames 𝓢} (h : Fibres 𝓕) (C₀ : ℝ) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ r in atTop, ∀ C ≤ C₀, ∀ n f, IsFar r C n f → ∫ Λ, f Λ ^ 2 ≤ 1 / 8 → Chooses 𝓕 r C n ε f := by
  filter_upwards [h C₀ ε e] with r h C c n f far var I 𝒰 _ X x late frame 𝒴 mem ℓ l
  have l0 := l.1
  have all : ∀ j, IsFar r C n (![f, 0] j) := Fin.forall_fin_two.2 ⟨far, far.zero⟩
  have b0 : 0 < C * r := far.valid.b
  obtain ⟨η₁, p₁, h⟩ := h C c n far.n_mem f far.abs_le far.mean var (2 * (C * r)) (ℓ ^ 2 / 8) (by positivity)
  obtain ⟨η₂, p₂, mem⟩ := (𝓕.eventually_complete (p := (· ∈ 𝒴))).1 mem
  choose η p holds using fun j => exists_holds 𝓢 (𝓕.colength (.far r C n (![f, 0] j))) (lt_min p₁ p₂)
  obtain ⟨c', d, d0, shallow⟩ := exists_shallow x frame far.b_le (by positivity : 0 < ℓ / 4)
  obtain ⟨η', p', holds'⟩ := exists_holds 𝓢 c' (lt_min d0 (by positivity : 0 < ℓ ^ 2 / 8))
  filter_upwards [late.eventually h, late.eventually mem, shallow η' p',
    eventually_all.2 fun j => late.eventually ((𝓕.isLeast_colength (all j).valid).1 _ (p j))] with i h mem ⟨Z₀, z₀, shallow⟩ some 𝓒 s steady
  choose Y y hy deep _ using fun j => holds j (H := 2 * (C * r)) s (x i) (all j).valid.m
    (fun Λ => by have := (all j).abs_order Λ; simp; grind) b0.le (by linarith) (some j).choose_spec
  obtain ⟨Z, z, hz, deep', near⟩ := holds' s (x i) le_rfl (fun _ => b0.le) b0.le le_rfl z₀
  obtain ⟨ρ, δ, k, γ, η, ρ0, δ0, k0, γ0, η0, flat, keeps⟩ := h Y fun j => ⟨(hy j).mono (min_le_left ..) (by simp), deep j⟩
  obtain ⟨M, m, flat⟩ := s.flat (fun j => ⟨y j, (hy j).le, (hy j).within⟩) flat ρ0 δ0 k0 γ0 η0
  exact ⟨Y 0, M, _, mem _ ((hy 0).mono (min_le_right ..) (by simp)), fun j => (m j).1, s.supClosed (s.supClosed (m 0).1 (m 1).1) (s.twist_mem _ z),
    chosen_of_keeps (keeps M (fun j => (m j).2) flat) (x i) l (hy 0).le (hy 0).within steady hz.le hz.within (hz.defect.trans (min_le_right ..))
      (shallow Z deep' (near.trans (min_le_left ..))) (by nlinarith [far.n_mem.1, far.n_mem.2])⟩

end RankTwoForms.Congruence.Fibre.Choice

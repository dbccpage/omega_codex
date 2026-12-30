import Gln.GaussianModel.Foundations.Motives.Readings.Splitting.Endomorphisms
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Basic
import Gln.GaussianModel.Foundations.Motives.Reductions.Automorphisms
import Gln.GaussianModel.Foundations.Limit.Main

noncomputable section
namespace GaussianFoundations.Motives.Split
open Filter Topology MeasureTheory GaussianFoundations.Flag
variable {J ι H : Type} [Finite ι] [Group H] {𝒰 : Ultrafilter J} {L : J → Lin} {c : J → ℝ} {L' : Lin} [∀ n, World (L n)] [World L']
  (Λ : EquivariantLimit 𝒰 L c L') {S : Set Site} {y z : ∀ n, (L n).SubspaceFlag} {v w : L'.SubspaceFlag}

theorem exists_to {X : ∀ n, (L n).Sub ι} (s : S.Countable) (o : ∀ n, On S (X n)) (k : ∀ n, Neutral (X n)) : ∃ Y, Λ.To X Y :=
  Λ.exists_lim_of_on s o (.of_ht_le (C := 0) (.of_forall fun n => ⟨(k n).1, by simp [(k n).2]⟩))

theorem exists_hom (τ : ∀ n, H → Aut (L n)) (mul : ∀ γ δ, ∀ᶠ n in 𝒰, τ n (γ * δ) = τ n γ * τ n δ)
    (o : ∀ γ, ∃ S : Set Site, S.Countable ∧ ∀ n, On S (Aut.graph (τ n γ))) :
    ∃ σ : H →* Aut L', ∀ γ, ToMap Λ.toLimit (fun n => (τ n γ).1.1) (σ γ).1.1 := by
  choose S s o using o
  choose g h using fun γ => exists_toMap (exists_to Λ (s γ) (o γ) fun n => (τ n γ).2.1).choose_spec
  exact ⟨toAut ⟨⟨g, (h 1).eq .one ((mul 1 1).mono fun n e => by rw [mul_one, left_eq_mul] at e; simp [e])⟩,
    fun γ δ => (h _).eq ((h γ).comp (h δ)) ((mul γ δ).mono fun n e => congr($e.1.1))⟩ fun γ => neutral_of_to (h γ) fun n => (τ n γ).2.1, h⟩

def toLim : Lim (L'.Sub Unit) (𝒰 : Filter J) fun n => (L n).Sub Unit := ⟨Λ.To, Λ.to_top, Λ.to_inf, Λ.tendsto_rk⟩

theorem exists_tends (U : UnifSq 𝒰 y) (s : S.Countable) (o : ∀ n, (y n).In (On S ·)) (k : ∀ n, (y n).In (Neutral ·)) :
    ∃ w, (toLim Λ).Tends y w ∧ w.In (Neutral ·) ∧ w.In (On S ·) := by
  choose Y h using fun t => exists_to Λ s (o · t) (k · t)
  have n := near_reg (Lim.tame (Λ := toLim Λ) h U)
  exact ⟨_, ⟨Y, h, n⟩, n.isIn (closed_neutral _) fun t => neutral_of_to (h t) (k · t), n.isIn (On.closed _ _) fun t => Λ.on_of_to (h t) (o · t)⟩

theorem exists_tends_of_law {μ : Measure ℝ} [IsFiniteMeasure μ] (i : MemLp id 2 μ)
    (h : ∀ {f : ℝ → ℝ} (C : ℝ), Continuous f → (∀ x, |f x| ≤ C * (x ^ 2 + 1)) → Tendsto (fun n => ∫ x, f x ∂(y n).law) 𝒰 (𝓝 (∫ x, f x ∂μ)))
    (s : S.Countable) (o : ∀ n, (y n).In (On S ·)) (k : ∀ n, (y n).In (Neutral ·)) :
    ∃ w, UnifSq 𝒰 y ∧ (toLim Λ).Tends y w ∧ w.law = μ ∧ w.In (Neutral ·) ∧ w.In (On S ·) := by
  have le {R : ℝ} (p : 0 ≤ R) (x : ℝ) : |max (x ^ 2 - R) 0| ≤ x ^ 2 := by rw [abs_of_nonneg (by simp)]; simp [p, sq_nonneg]
  have t : Tendsto (fun R : ℝ => ∫ x, max (x ^ 2 - R) 0 ∂μ) atTop (𝓝 (∫ _, 0 ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (· ^ 2) (.of_forall fun _ => by fun_prop) ((eventually_ge_atTop 0).mono fun _ p => .of_forall (le p))
      i.integrable_sq (.of_forall fun x => tendsto_const_nhds.congr' ((eventually_ge_atTop (x ^ 2)).mono fun R l => by simpa))
  have U : UnifSq 𝒰 y := fun ε p => by
    obtain ⟨R, l, r⟩ := ((t.eventually_lt_const (u := ε) (by simpa)).and (eventually_ge_atTop 0)).exists
    exact ⟨R, (h 1 (by fun_prop) fun x => (le r x).trans (by simp)).eventually_le_const l⟩
  obtain ⟨w, t, r⟩ := exists_tends Λ U s o k
  refine ⟨w, U, t, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_, r⟩
  have b x : |f x| ≤ ‖f‖ * (x ^ 2 + 1) := (f.norm_coe_le_norm x).trans (le_mul_of_one_le_right (by simp) (by simp [sq_nonneg]))
  exact tendsto_nhds_unique (t.integral U f.continuous _ b) (h _ f.continuous b)

variable {Λ}

theorem smul_eq_of_tends {τ : ∀ n, Aut (L n)} {σ : Aut L'} (g : ToMap Λ.toLimit (fun n => (τ n).1.1) σ.1.1) (h : (toLim Λ).Tends y v)
    (k : (toLim Λ).Tends z w) (U : UnifSq 𝒰 y) (V : UnifSq 𝒰 z) (e : Tendsto (fun n => d2 (τ n • y n) (z n)) 𝒰 (𝓝 0)) : σ • v = w := by
  obtain ⟨Y, h, n⟩ := h
  have t : (toLim Λ).Tends (fun n => τ n • y n) (σ • v) := ⟨(σ • Y ·), fun t => g.image (h t), fun _ _ l => by simpa using n l⟩
  exact dist_eq_zero.1 (tendsto_nhds_unique (t.dist k (by simpa [UnifSq, sqTail] using U) V)
    (squeeze_zero (by simp) (fun n => by simpa using dist_le_d2 (τ n • y n) (z n)) e))

theorem unifSq_const {L : Lin} [World L] (y : L.SubspaceFlag) : UnifSq 𝒰 fun _ : J => y := fun _ p =>
  (y.tendsto_sqTail.eventually_le_const p).exists.imp fun _ h => .of_forall fun _ => h

theorem tends_const {L : Lin} [World L] (Λ : Limit.Power L L') (y : L.SubspaceFlag) :
    (toLim Λ.toEquivariantLimit).Tends (fun _ => y) (y.map (.ofEmb Λ.emb.toEmb)) :=
  ⟨_, fun _ => Λ.to_emb _, fun _ _ l => by simpa using y.antitone l.le⟩

end GaussianFoundations.Motives.Split

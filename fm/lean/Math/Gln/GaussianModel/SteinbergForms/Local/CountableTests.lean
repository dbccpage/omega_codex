import Gln.GaussianModel.SteinbergForms.Local.TubeConfigurations
import Gln.GaussianModel.SteinbergForms.Theta.Limit

noncomputable section
namespace SteinbergForms.Theta
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Set Lin.Sub TopologicalSpace
open SteinbergForms.Local (lower)
variable {k K K' : Lin} [Tensor k] [Tensor K] [Tensor K'] {A Λ : Type}

def Family.scale (x : Family K A) (t : ℝ) : Family K A := fun w => (x (Real.exp t * w)).comap fun a => (a.1, Real.exp t * a.2)

namespace Test
variable (T : Test k Λ A) (j : SitedFieldEmbedding k K) (x : Λ → Family K A)

abbrev scale (t : Λ → ℝ) : Test k Λ A :=
  { T with degree b := Real.exp (t (T.label b)) * T.degree b, degree_pos b := mul_pos (Real.exp_pos _) (T.degree_pos b),
           order a := Real.exp (t (T.label (T.factor a))) * T.order a }

theorem count_scale (t) : (T.scale t).count j x = T.count j fun l => (x l).scale (t l) := rfl

abbrev split : Test k (Fin T.n) A := { T with label b := b }

theorem count_split : T.split.count j (fun b => x (T.label b)) = T.count j x := rfl

abbrev Param := (Fin T.n → Λ × ℝ) × (Fin T.m → ℝ)

abbrev vary (q : T.Param) : Test k Λ A := { T with label b := (q.1 b).1, degree b := Real.exp (q.1 b).2, degree_pos _ := Real.exp_pos _, order := q.2 }

def param (η : ℝ) : T.Param := (fun b => (T.label b, Real.log (T.degree b)), (T.order · - η))

theorem count_param (η) : (T.vary (T.param η)).count j x = T.count j (lower η x) := by
  simp only [count, config, param, Real.exp_log (T.degree_pos _)]; rfl

variable [TopologicalSpace Λ]

omit [Tensor k] in
theorem continuous_param : Continuous T.param := by unfold param; fun_prop

end Test

variable [TopologicalSpace Λ] {j : SitedFieldEmbedding k K} {j' : SitedFieldEmbedding k K'} {x : Λ → Family K A} {x' : Λ → Family K' A} {𝒯 : Set (Test k Λ A)}

variable (j x) in
def Family.Continuous : Prop := ∀ T : Test k Λ A, _root_.Continuous fun q => (T.vary q).count j x

variable (x) in
def Family.Semi : Prop := ∀ {m : ℕ} (l : Λ × ℝ) (a : Fin m → A) {ν ν' : Fin m → ℝ}, (∀ i, ν' i < ν i) → ∀ ε > 0, ∀ᶠ q in 𝓝 ((l, ν), l, ν'),
  ((x q.1.1.1 (Real.exp q.1.1.2)).comap fun i => (a i, q.1.2 i)).Below ((x q.2.1.1 (Real.exp q.2.1.2)).comap fun i => (a i, q.2.2 i)) ε

theorem sum_share_le (n : ℕ) {ε : ℝ} (p : 0 ≤ ε) : ∑ _ : Fin n, ε / (n + 1) ≤ ε := by
  rw [Fin.sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀' (by positivity)]; linarith

theorem Family.Semi.count_le [Complete K] [IsRich K] (s : Family.Semi x) (j : SitedFieldEmbedding k K) (T : Test k Λ A) {η η' ε : ℝ} (l : η < η') (p : 0 < ε) :
    ∀ᶠ q in 𝓝 (T.param η, T.param η'), (T.vary q.1).count j x ≤ (T.vary q.2).count j x + ε := by
  filter_upwards [eventually_all.2 fun b => ((by fun_prop : _root_.Continuous fun q : T.Param × T.Param => ((q.1.1 b, q.1.2), q.2.1 b, q.2.2)).tendsto
    (T.param η, T.param η')).eventually (s ((T.param η).1 b) T.site (fun i => sub_lt_sub_left l (T.order i)) (ε / (T.n + 1)) (by positivity))] with q B
  exact ((Config.Below.tensor B).mono (sum_share_le _ p.le)).comap (fun a => (T.factor a, a)) _

theorem Family.Continuous.tendsto (h : Family.Continuous j x) (T : Test k Λ A) : Tendsto (fun η => T.count j (lower η x)) (𝓝 0) (𝓝 (T.count j x)) := by
  simpa [Function.comp_def, T.count_param] using ((h T).comp T.continuous_param).tendsto 0

variable (𝒯) in
def Test.Dense : Prop := ∀ (T : Test k Λ A) (q : T.Param), ∀ ε > 0, ∃ᶠ p in 𝓝 q, ∃ U ∈ 𝒯, ∀ (K : Lin) [Tensor K] (j : SitedFieldEmbedding k K) x, dist (U.count j x) ((T.vary p).count j x) ≤ ε

variable (Λ A) in
theorem Test.exists_dense [SeparableSpace Λ] [Countable A] (small : ∀ S : Set Site, S.Countable → IsSeparable {X : k.Sub Unit | On S X}) :
    ∃ 𝒯 : Set (Test k Λ A), 𝒯.Countable ∧ Test.Dense 𝒯 := by
  choose R r o using fun T : Test k Λ A => exists_on_family T.mark
  obtain ⟨S, s, G⟩ : ∃ S : Set Site, S.Countable ∧ ∀ R : Set Site, R.Countable → ∃ g : Equiv.Perm Site, g '' R ⊆ S := by
    obtain ⟨C, g, h, -⟩ := Config.exists_isLimit (K := fun _ => k) (pure ⟨∅, countable_empty⟩) fun R : {R : Set Site // R.Countable} => ⟨R, R.2, Empty.elim, nofun⟩
    exact ⟨_, C.countable, fun R r => ⟨_, h ⟨R, r⟩⟩⟩
  obtain ⟨Y, y, cl⟩ := small S s
  have := y.to_subtype
  choose D c d using fun n m => exists_countable_dense ((Fin n → Λ × ℝ) × (Fin m → ℝ))
  have := fun n m => (c n m).to_subtype
  refine ⟨_, countable_range fun (p : Σ n m, D n m × (Fin m → Fin n) × (Fin m → A) × (Fin m → Y)) => let ⟨n, m, q, f, a, Z⟩ := p
    (⟨n, fun b => (q.1.1 b).1, fun b => Real.exp (q.1.1 b).2, fun _ => Real.exp_pos _, m, f, a, q.1.2, (Z ·)⟩ : Test k Λ A), fun T q ε e => ?_⟩
  obtain ⟨g, l⟩ := G _ (r T)
  choose Z m N using fun a => Metric.mem_closure_iff.1 (cl (On.mono (On.image (o T a) g) l)) (ε / (T.m + 1)) (by positivity)
  refine (mem_closure_iff_frequently.1 (d _ _ q)).mono fun p i => ⟨_, ⟨⟨T.n, T.m, ⟨p, i⟩, T.factor, T.site, fun a => ⟨_, m a⟩⟩, rfl⟩, fun K _ j x => ?_⟩
  rw [Test.count.eq_1 (T.vary p), ← Config.count_perm _ g]
  refine (((T.vary p).config x).dist_count_le (fun a => j (Z a)) _).trans ((Finset.sum_le_card_nsmul _ _ (ε / (T.m + 1)) fun a _ => ?_).trans ?_)
  · rw [← j.map_perm, Emb.dist_eq, dist_comm]; exact (N a).le
  · rw [Finset.card_fin, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀' (by positivity)]; linarith

theorem Test.Dense.haveSameType_of_count_le [Complete K] [IsRich K] (d : Test.Dense 𝒯) (s : Family.Semi x) (c : Family.Continuous j' x')
    (ge : ∀ T ∈ 𝒯, ∀ η > 0, T.count j' x' ≤ T.count j (lower η x)) (le : ∀ T ∈ 𝒯, T.count j x ≤ T.count j' x') : HaveSameType j' j x' x := fun T => by
  refine le_antisymm (le_of_tendsto ((c.tendsto T).mono_left (nhdsWithin_le_nhds (s := Iio 0))) ?_) (ge_of_tendsto ((c.tendsto T).mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_) <;>
    refine eventually_mem_nhdsWithin.mono fun η p => le_of_forall_pos_le_add fun ε e => ?_ <;> have q : 0 < ε / 4 := (by positivity) <;> rw [← T.count_param]
  · obtain ⟨v, ⟨U, m, N⟩, B, C⟩ := ((d T (T.param η) _ q).and_eventually ((((by fun_prop : Continuous fun v : T.Param => ((v.1, (v.2 · - -(η / 2))), T.param 0)).tendsto'
      (T.param η) _ (by simp only [Test.param, Prod.mk.injEq, true_and, and_true]; ext; ring)).eventually (s.count_le j T (div_neg_of_neg_of_pos p two_pos) q)).and
        (((c T).tendsto _).eventually_const_le (sub_lt_self _ q)))).exists
    change (T.vary v).count j (lower (-(η / 2)) x) ≤ (T.vary (T.param 0)).count j x + _ at B
    rw [T.count_param, Local.lower_zero] at B
    linarith [ge U m (-(η / 2)) (by linarith [p.out]), abs_le.1 (N K j (lower (-(η / 2)) x)), abs_le.1 (N K' j' x')]
  obtain ⟨v, ⟨U, m, N⟩, B, C⟩ := ((d T (T.param η) _ q).and_eventually ((s.count_le j T p q).curry_nhds.self_of_nhds.and
    (((c T).tendsto _).eventually_le_const (lt_add_of_pos_right _ q)))).exists
  rw [T.count_param, Local.lower_zero] at B
  linarith [le U m, abs_le.1 (N K j x), abs_le.1 (N K' j' x')]

end SteinbergForms.Theta

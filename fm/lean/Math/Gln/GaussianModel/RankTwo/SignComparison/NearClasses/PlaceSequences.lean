import Gln.GaussianModel.RankTwo.Lift.NearModule.Limit.SlowGrowthDiagonals
import Gln.GaussianModel.RankTwo.Arithmetic.Assembly.Points
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Ultrapower

noncomputable section
namespace RankTwoForms.Same.Near
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Filter Topology ValuedField Lift.Near Arithmetic.ArithmeticSynthesis MeasureTheory

variable {I ι κ : Type} [Finite ι] [Finite κ]

def after (𝒰 : Ultrafilter I) : Ultrafilter (ℕ × I) := (hyperfilter ℕ).bind fun n => 𝒰.map (n, ·)

theorem eventually_after {𝒰 : Ultrafilter I} {p : ℕ × I → Prop} : (∀ᶠ x in after 𝒰, p x) ↔ ∀ᶠ n in hyperfilter ℕ, ∀ᶠ i in 𝒰, p (n, i) := .rfl

theorem tendsto_fst_after (𝒰 : Ultrafilter I) : Tendsto Prod.fst (after 𝒰 : Filter (ℕ × I)) atTop := fun _ h =>
  eventually_after.2 (mem_of_superset (Nat.hyperfilter_le_atTop h) fun _ h => .of_forall fun _ => h)

theorem tendsto_snd_after (𝒰 : Ultrafilter I) : Tendsto Prod.snd (after 𝒰 : Filter (ℕ × I)) 𝒰 := fun _ h => eventually_after.2 (.of_forall fun _ => h)

instance (𝒰 : Ultrafilter I) : Unbounded (after 𝒰 : Filter (ℕ × I)) := ⟨_, tendsto_fst_after 𝒰⟩

theorem tendsto_after {𝒰 : Ultrafilter I} {f : ℕ × I → ℝ} {g : ℕ → ℝ} {a} (h : ∀ n, Tendsto (fun i => f (n, i)) 𝒰 (𝓝 (g n))) (k : Tendsto g (hyperfilter ℕ) (𝓝 a)) :
    Tendsto f (after 𝒰) (𝓝 a) := tendsto_nhds.2 fun _ o m => eventually_after.2 ((k.eventually (o.mem_nhds m)).mono fun n m => h n (o.mem_nhds m))

instance instHasLimMkNatOfProd {L : Lin} [Tensor L] (X : ℕ × I → L.Sub ι) [HasLim X] (n) : HasLim fun i => X (n, i) := let ⟨_, c, o⟩ := HasLim.exists_on X; .of_on c fun _ => o _

theorem exists_fubini (L : Lin) [Tensor L] (𝒰 : Ultrafilter I) : ∃ σ : SitedFieldEmbedding (FieldUltrapower (after 𝒰) L) (FieldUltrapower (hyperfilter ℕ) (FieldUltrapower 𝒰 L)),
    ∀ {ι : Type} [Finite ι] (X : _ → L.Sub ι) [HasLim X], σ (ulim _ X) = ulim _ fun n => ulim 𝒰 fun i => X (n, i) := by
  refine (exists_of_rel (fun {ι} _ A B => ∃ (X : _ → L.Sub ι) (_ : HasLim X), ulim (after 𝒰) X = A ∧ (ulim (hyperfilter ℕ) fun n => ulim 𝒰 fun i => X (n, i)) = B)
    (fun _ _ A => let ⟨X, l, e⟩ := exists_ultralimit_eq A; ⟨_, X, l, e, rfl⟩) ?_ ?_ ?_ ?_ ?_).imp fun _ h _ _ X l => h ⟨X, l, rfl, rfl⟩
  · rintro ι _ _ _ _ _ ⟨X, _, rfl, rfl⟩ ⟨Y, _, rfl, rfl⟩; exact ⟨_, inferInstance, ultralimit_inf .., by simp only [ultralimit_inf]⟩
  · rintro ι κ _ _ m _ _ ⟨X, _, rfl, rfl⟩; exact ⟨_, inferInstance, ultralimit_map₂ .., by simp only [ultralimit_map₂]⟩
  · rintro ι κ _ _ m _ _ ⟨X, _, rfl, rfl⟩; exact ⟨_, inferInstance, ultralimit_comap .., by simp only [ultralimit_comap]⟩
  · rintro ι _ g _ _ ⟨X, _, rfl, rfl⟩; exact ⟨_, inferInstance, ultralimit_perm .., by simp only [ultralimit_perm]⟩
  · rintro ι _ _ _ ⟨X, _, rfl, rfl⟩
    exact tendsto_nhds_unique (tendsto_after (f := (rk <| X ·)) (fun n => tendsto_rk_ultralimit ..) (tendsto_rk_ultralimit ..)) (tendsto_rk_ultralimit ..)

theorem exists_field {E K K' : Lin} [Tensor E] [Complete E] [Tensor K] [Tensor K'] [ValuedField K] [ValuedField K'] {e : SitedFieldEmbedding E K} {e' : SitedFieldEmbedding E K'} {c : ℝ} {k : SubField E}
    (V : ValuedPow (hyperfilter ℕ) 1 K) (V' : ValuedPow (hyperfilter ℕ) 1 K') (p : 0 < c) (r : k.Rich) (o : ⊤ ≤ old k)
    (same : ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (m : Mat ι κ) X, ∀ θ > 0, test θ m (e X) = test (c * θ) m (e' X))
    (const : ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (m : Mat ι κ) X, k X → ∀ θ > 0, test θ m (e' X) = rk (X.map m)) :
    ∃ (N : Lin) (_ : Tensor N) (_ : Complete N) (_ : IsRich N) (i : SitedFieldEmbedding E N) (σ : SitedFieldEmbedding N V.K) (σ' : SitedFieldEmbedding N V'.K),
      σ.comp i = (V.diag one_pos).comp e ∧ σ'.comp i = (V'.diag one_pos).comp e' ∧ ∀ X : ℕ → E.Sub Unit, ∃ y, σ y = V.lim (e <| X ·) ∧ σ' y = V'.lim (e' <| X ·) := by
  have point {K : Lin} [Tensor K] [ValuedField K] (V : ValuedPow (hyperfilter ℕ) 1 K) (e : SitedFieldEmbedding E K) : ∃ x : Galois.Point (FieldUltrapower (hyperfilter ℕ) E) V.K,
      ∀ {ι : Type} [Finite ι] (X : ℕ → E.Sub ι), x (ulim _ X) = V.lim (e <| X ·) := ⟨V.point.comp (.uprod _ fun _ => e.toPoint), by simp [ValuedLimit.lim]⟩
  obtain ⟨⟨x, h⟩, x', h'⟩ := And.intro (point V e) (point V' e')
  obtain ⟨s, hs⟩ := exists_partialFieldEmb x' (F := k.upow _) fun ι κ _ _ m => by
    rintro _ ⟨X, _, a, rfl⟩
    rw [h', ← ultralimit_map₂]
    exact ge_of_tendsto (tendsto_test_atTop ..) ((eventually_gt_atTop 0).mono fun θ o =>
      (V'.test_lim_eq ((tendsto_rk_ultralimit _ fun n => (X n).map m).congr fun n => (const m _ (a n) _ (by simpa)).symm) o).ge)
  obtain ⟨N, _, _, _, y, σ', onto, eq⟩ := Arithmetic.ArithmeticSynthesis.exists_image x' (.id _) (r.upow _) (fun _ _ X _ => (SitedFieldEmbedding.id _).range_self X)
    (fun _ _ _ _ => (r.upow _).swaps_iff_le_exchangeable.1 ((r.swaps_iff_le_exchangeable.2 o).upow _) (by simp [SubField.upow])) s fun X _ => hs X
  obtain ⟨σ, eq'⟩ := onto.exists_emb (y := x) fun ι κ _ _ m X => by
    obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
    rw [← σ'.rk_eq, Hom.map_map, eq, SitedFieldEmbedding.id_apply, h, h']
    exact tendsto_nhds_unique_of_eventuallyEq (tendsto_test_atTop ..) ((tendsto_test_atTop ..).comp (tendsto_id.const_mul_atTop p)) <| (eventually_gt_atTop 0).mono fun θ o =>
      V.test_lim_eq (by simpa [same m _ θ o] using V'.tendsto_test_lim m (e' <| X ·) (mul_pos p o)) o
  have diag {ι : Type} [Finite ι] (X : E.Sub ι) : σ' (y (udiag _ E X)) = V'.diag one_pos (e' X) := by rw [eq, SitedFieldEmbedding.id_apply, ← ulim_const_eq_ultrapowerDiagonal, h', V'.diag_apply]
  refine ⟨N, _, ‹_›, ‹_›, (y.comp (udiag _ E).toPoint).toSitedFieldEmbedding fun _ _ X Y => ?_, σ, σ', SitedFieldEmbedding.ext fun _ _ X => (eq' _).trans ?_, SitedFieldEmbedding.ext fun _ _ => diag,
    fun X => ⟨_, (eq' _).trans (h X), (eq _).trans (h' X)⟩⟩
  · exact (by simp only [Hom.map_sup, diag]; simp only [← Hom.map_sup, Emb.rk_eq] : _ = rk (σ' (y (udiag _ E X) ⊔ y (udiag _ E Y)))).trans_le (σ'.rk_eq _).le
  · rw [SitedFieldEmbedding.comp_apply, V.diag_apply, ← h fun _ => X, ulim_const_eq_ultrapowerDiagonal]; rfl

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Θ : Integers.Theta L} (F : Far W) (V : ValuedPow (hyperfilter ℕ) 1 F.K)

theorem exists_iterate : ∃ x : Galois.Point (FieldUltrapower (after F.𝒰) L) V.K,
    ∀ {ι : Type} [Finite ι] (X : _ → L.Sub ι) [HasLim X], x (ulim _ X) = V.lim fun n => F.limit.lim fun i => X (n, i) :=
  let ⟨σ, h⟩ := exists_fubini L F.𝒰; ⟨V.point.comp (.comp (.uprod _ fun _ => F.limit.point) σ.toPoint), fun X _ => by simp [h, ValuedLimit.lim]⟩

abbrev iterate : Far W where
  I := ℕ × F.I
  𝒰 := after F.𝒰
  p x := F.p x.2
  v x := F.v x.2
  tendsto := F.tendsto.comp (tendsto_snd_after _)
  limit := {
    K := V.K
    point := (exists_iterate F V).choose
    surjective Y := by
      obtain ⟨Y, -, rfl⟩ := V.exists_lim Y
      choose X l e using fun n => F.limit.exists_lim (Y n)
      choose T c o using fun n => HasLim.exists_on (X n)
      have : HasLim X.uncurry := .of_on (Set.countable_iUnion c) fun i => On.mono (o ..) (Set.subset_iUnion ..)
      exact ⟨_, ((exists_iterate F V).choose_spec X.uncurry).trans (congrArg _ (funext e))⟩
    tendsto_test m X _ θ p := by
      rw [(exists_iterate F V).choose_spec]
      exact tendsto_after (fun n => F.limit.tendsto_test_lim m (fun i => X (n, i)) p) (by simpa using V.tendsto_test_lim m (fun n => F.limit.lim fun i => X (n, i)) p) }

theorem lim_iterate (X : ℕ × F.I → L.Sub ι) [HasLim X] : (iterate F V).limit.lim X = V.lim fun n => F.limit.lim fun i => X (n, i) := (exists_iterate F V).choose_spec X

variable (q : ∀ F : Far W, (F.I → ℕ) → Prop) in
def Thrice : Prop := ∃ c, q F c ∧ ∀ V, q (iterate F V) (c ·.2) ∧ q (iterate F V) Prod.fst

theorem typical_thrice [HasCopies L] (same : ∀ p, Θ.primes.div p = W.primes.div p) {q : ∀ F : Far W, (F.I → ℕ) → Prop} {s t} (typ : s ∈ typicalFar W)
    (h : ∀ᶠ r in slow W Θ t, r.toFar ∈ s → q r.toFar r.c) : ∀ᶠ F in typicalFar W, Thrice F q := by
  obtain ⟨B, usual, h⟩ := h
  have small (c) {δ} (d : 0 < δ) : ∃ n, ∀ᶠ t in atTop, primeLaw W t {x | (n, x) ∉ B c} ≤ δ := by
    have e : Θ.primes = W.primes := by generalize Θ.primes = D, W.primes = E at same; cases D; cases E; congr; exact funext same
    refine (usual c _ (ENNReal.mul_pos (ENNReal.ofReal_pos.2 one_half_pos).ne' d.ne')).exists.imp fun n h => ?_
    filter_upwards [eventually_ge_atTop firstWindow, eventually_atTop.2 ⟨_, h⟩, (Motives.PrimeWeights.tendsto_sum zero_le_one).eventually_const_le one_half_lt_one] with t p h l
    rw [primeLaw_eq p, Measure.smul_apply, smul_eq_mul, Motives.PrimeWeights.window_univ, ← e, ← ENNReal.div_eq_inv_mul]
    exact ENNReal.div_le_of_le_mul' (by grw [h, l])
  refine typicalFar_of_monotone fun ε e => ?_
  obtain ⟨δ, d, sum⟩ := ENNReal.exists_pos_sum_of_countable' (ENNReal.half_pos e.ne').ne' ℕ
  obtain ⟨A, rare, typ⟩ := typ _ (ENNReal.half_pos e.ne')
  choose n small using fun c => small c (d c)
  refine ⟨fun N => A ∪ ⋃ c ∈ Finset.range N, {x | (n c, x) ∉ B c}, fun _ _ l => Set.union_subset_union_right _ (Set.biUnion_subset_biUnion_left (Finset.range_mono l)),
    fun N => ?_, fun F m => ?_⟩
  · filter_upwards [rare, (Finset.range N).eventually_all.2 fun c _ => small c] with t a b
    grw [measure_union_le, measure_biUnion_finset_le, Finset.sum_le_sum b, ENNReal.sum_le_tsum, sum, a, ENNReal.add_halves]
  have a : ∀ᶠ i in F.𝒰, (F.p i, F.v i) ∉ A := by simpa using m 0
  have b (c) : ∀ᶠ i in F.𝒰, (n c, F.p i, F.v i) ∈ B c := (m (c + 1)).mono fun i h => by_contra fun k => h (.inr (Set.mem_biUnion (Finset.self_mem_range_succ c) k))
  obtain ⟨c, l, k⟩ := exists_slow b
  replace k := k.mono fun _ k => k _ le_rfl
  have snd := tendsto_snd_after F.𝒰
  exact ⟨c, h ⟨F, _, c, l⟩ k (typ F a), fun V => ⟨h ⟨iterate F V, _, _, l.comp snd⟩ (snd.eventually k) (typ _ (snd.eventually a)),
    h ⟨iterate F V, (n ·.1), _, tendsto_fst_after _⟩ (eventually_after.2 (.of_forall b)) (typ _ (snd.eventually a))⟩⟩

end RankTwoForms.Same.Near

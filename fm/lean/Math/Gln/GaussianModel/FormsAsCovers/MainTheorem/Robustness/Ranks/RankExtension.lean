import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.LimitAlongLevels

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Ranks
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational
open FormsAsCovers.Shear (tw sec)
open Language.Thick (coh len_coh)
open Transport.Frame (irreg IsSharp)

namespace Family
variable {r : ℕ} {ι : Type*} {𝒰 : Ultrafilter ι} {L : ι → Stage r} {t : ∀ i, (L i).Cx → ℝ} {Q : ∀ i, (L i).Cx} {e ε : ℝ} {a b o N : ℕ} {C : ℝ} (F : Family 𝒰 t a b o N C)

theorem deep_cut (q : IsDeep 𝒰 Q) (θ) : IsDeep 𝒰 (fun i => (F.σ i).lo θ (Q i)) ∧ IsDeep 𝒰 fun i => (F.σ i).hi θ (Q i) :=
  have k := (q.has.and F.small).mono fun i k => (F.w i).has_cut k.2 ((F.σ i).cuts θ _) k.1
  have u i := (F.w i).under_cut (κ := (L i).κ) ((F.σ i).isExt θ (Q i)) ((F.σ i).below_lo ..).mono ((F.σ i).above_hi ..) fun _ _ => le_rfl
  ⟨(q.modulus.smul F.four).deep (k.mono fun i k => ⟨k.1, (u i).1⟩), (q.modulus.smul F.four).deep (k.mono fun i k => ⟨k.2, (u i).2⟩)⟩

def rankExtensionConstantCost (r N : ℕ) (C : ℝ) : ℝ :=
  (C ^ 3 * (C + 1) + 10 ^ 6 * C ^ 2) * (1 + 2 * cost r N * C ^ 2) + (2 * C ^ 3 * (C + 2) + 5050 * C ^ 2) * (4 * cost r N * C ^ 2) + 2 * C ^ 2

theorem value_rows (q : IsDeep 𝒰 Q) (reg : ∀ᶠ i in 𝒰, ∀ n ∈ Icc 1 N, irreg (Q i) (n • (L i).h) ≤ e) (p : 0 < ε) :
    ∀ᶠ i in 𝒰, |F.value (fun i => coh 0 (Q i)) - t i (Q i)| ≤ rankExtensionConstantCost r N C * e + ε := by
  have p : 0 < ε / 3 := by positivity
  have c := F.C_pos; have := cost_twist_constant_pos r N
  obtain ⟨q₁, hi⟩ := F.deep_cut q (1 / 5)
  obtain ⟨lo, q₀⟩ := F.deep_cut q₁ (-(1 / 5))
  have small {Z : ∀ i, (L i).Cx} (z : IsDeep 𝒰 Z) (m : ∀ᶠ i in 𝒰, (F.σ i).mass (Z i) ≤ C * e) :
      ∀ᶠ i in 𝒰, |t i (Z i)| ≤ C * (C * e) + ε / 3 ∧ ∀ n ∈ Icc 1 N, Tests.Mods.row (Z i) (n • (L i).h) ≤ cost r N * C * (C * e) :=
    (m.and (F.test.bound z _ p)).mono fun i k => ⟨by grw [k.2, (F.w i).le_mass, k.1], fun n m => by grw [(F.w i).row_le (mem_Icc.1 m).2, k.1]⟩
  have s₁ := small hi (reg.mono fun i k => (F.w i).hi_le fun n m => pos_le_irreg.trans (k n m))
  have s₀ := small lo (reg.mono fun i k => ((F.σ i).mass_iso ((F.σ i).loLoIso (by norm_num) _)).trans_le ((F.w i).lo_le fun n m => neg_le_irreg.trans (k n m)))
  have h₁ := F.value_near (fun i => cohMap ((F.σ i).loι (1 / 5) (Q i))) (q₁.isFit N).1 (q.isFit N).1
    (s₁.mono fun i k n m => (isoError_le_row ((F.σ i).isTri ..) _).trans (mul_le_mul_of_nonneg_left (k.2 n m) zero_le_two))
  have h₀ := F.value_near (fun i => cohMap ((F.σ i).hiπ (-(1 / 5)) ((F.σ i).lo (1 / 5) (Q i)))) (q₁.isFit N).1 (q₀.isFit N).1 (s₀.mono fun i k n m =>
    (isoError_le_row ((F.σ i).isTri ..).rot.choose_spec _).trans (mul_le_mul_of_nonneg_left ((Tests.Mods.row_shift ..).trans_le (k.2 n m)) zero_le_two))
  have h₂ := F.value_narrow (e := e + 2 * (cost r N * C * (C * e))) q₀ (fun i => (F.σ i).between_slice ..) ((reg.and (s₁.and s₀)).mono fun i k n m => by
    linarith only [k.1 n m, k.2.1.2 n m, k.2.2.2 n m, (irreg_near ((F.σ i).isExt (1 / 5) (Q i)) (n • (L i).h)).2,
      (irreg_near ((F.σ i).isExt (-(1 / 5)) ((F.σ i).lo (1 / 5) (Q i))).rot (n • (L i).h)).1.trans_eq (congrArg _ (Tests.Mods.row_shift ..))]) p
  filter_upwards [s₁, s₀, h₂, F.test.add, q.has, q₁.has, q₀.has, lo.has, hi.has] with i ⟨s₁, _⟩ ⟨s₀, _⟩ h₂ add q q₁ q₀ lo hi
  rw [add ((F.σ i).isExt ..) q₁ q hi, add ((F.σ i).isExt ..) lo q₁ q₀, rankExtensionConstantCost]
  rw [abs_le] at h₀ h₁ h₂ s₀ s₁ ⊢
  exact ⟨by linarith only [h₀.1, h₁.2, h₂.1, s₀.2, s₁.2], by linarith only [h₀.2, h₁.1, h₂.2, s₀.1, s₁.1]⟩

theorem extends_value {K : ℕ} (le : N ≤ K) (near : 2 * C ^ 3 * (C + 2) + 5050 * C ^ 2 ≤ K) (rows : rankExtensionConstantCost r N C ≤ K) : Extends 𝒰 K t F.value := by
  have sub := Icc_subset_Icc_right (a := 1) le
  have fit {M : ∀ i, (L i).Mod} (m : IsFit 𝒰 K M) : IsFit 𝒰 N M := m.imp fun _ k => k.mono fun _ k n m => k n (sub m)
  refine ⟨⟨fun {T} t m v => ?_, fun {M M'} u v => ?_, fun {M M' η} f u v l => ?_⟩, fun {Q ε} q p => ?_⟩
  · have u : Bdd 𝒰 N fun i => (T i).X₁ := (fit m).bdd.imp fun _ k => (k.and t).mono fun i k n m => have := k.2.mono_f; (len_le_of_mono ((T i).f.app _)).trans (k.1 n m)
    unfold value; linarith only [F.top_ext t u (fit v).bdd ((fit v).inverts F.mem.1), F.form_ext t u (fit m).bdd (fit v).bdd]
  · have m : Bdd 𝒰 N fun i => M i ⊞ M' i := let ⟨_, u⟩ := (fit u).bdd; let ⟨_, v⟩ := (fit v).bdd
      ⟨_, (u.and v).mono fun i k n m => (len_sum ..).trans_le (add_le_add (k.1 n m) (k.2 n m))⟩
    have t := Eventually.of_forall (f := 𝒰) fun i => (ShortComplex.Splitting.ofHasBinaryBiproduct (M i) (M' i)).shortExact
    unfold value; linarith only [F.top_ext t (fit u).bdd (fit v).bdd ((fit v).inverts F.mem.1), F.form_ext t (fit u).bdd m (fit v).bdd, F.top_sum m]
  · exact (F.value_near f (fit u) (fit v) (l.mono fun i l n m => (single_le_sum (f := fun n : ℕ => isoError ((f i).app (n • (L i).h)))
      (fun _ _ => isoError_nonneg _) (sub m)).trans l)).trans (mul_le_mul_of_nonneg_right near ((sum_nonneg fun _ _ => isoError_nonneg _).trans l.exists.choose_spec))
  obtain ⟨m, l⟩ := (q.isFit K).2
  have pos i : 0 ≤ ∑ n ∈ Icc 1 K, irreg (Q i) (n • (L i).h) := sum_nonneg fun _ _ => Frame.irreg_nonneg ..
  obtain ⟨e, lim⟩ : ∃ e, Tendsto _ _ (𝓝 e) :=
    ⟨_, tendsto_limUnder pos (l.mono fun i l => sum_le_card_nsmul _ _ m fun n m => (irreg_le_row ..).trans (l n (mem_Icc.1 m).2))⟩
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt p (2 * K + 1)
  filter_upwards [F.value_rows (e := e + δ) q ((lim.eventually_le_const (lt_add_of_pos_right e δ0)).mono fun i l n m =>
    (single_le_sum (f := fun n : ℕ => irreg (Q i) (n • (L i).h)) (fun _ _ => Frame.irreg_nonneg ..) (sub m)).trans l) δ0, lim.eventually_const_le (sub_lt_self e δ0)] with i k l
  have := ge_of_tendsto' lim pos
  grw [k, rows, ← l]; linarith only [small]

end Family

theorem exists_rank (r : ℕ) [NeZero r] : ∀ᶠ N : ℕ in atTop, ∀ {ι : Type} (𝒰 : Ultrafilter ι) {L : ι → Stage r} {t : ∀ i, (L i).Cx → ℝ},
    (∀ᶠ i in 𝒰, (L i).κ.Small (L i).A ((N : ℝ)⁻¹ • (L i).h)) → IsDeepTest 𝒰 t → ∃ σ, Extends 𝒰 N t σ := by
  obtain ⟨C₀, z, -, -, sharp⟩ := Frame.exists_sharp r
  obtain ⟨b, o, N, two, le, window⟩ := exists_window r r.lt_succ_self
  obtain ⟨C, window, big, weights⟩ := ((window C₀).and ((eventually_ge_atTop (10 ^ 12)).and (eventually_ge_atTop (∑ n, |(z n).re|)))).exists
  have large (x : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  filter_upwards [eventually_ge_atTop N, large (2 * C), large (2 * C ^ 3 * (C + 2) + 5050 * C ^ 2), large (Family.rankExtensionConstantCost r N C)] with K l₀ l₁ l₂ l₃ ι 𝒰 L t small test
  choose σ f using fun i => sharp (L i).toCase _ (L i).ample
  have w i := window _ (L i).moves (f i)
  obtain ⟨i, -⟩ := small.exists
  have := (w i).order; have : 0 < C := big.trans_lt' (by simp)
  exact ⟨_, Family.extends_value (o := o) ⟨_, w, by omega, big, small.mono fun i s => s.mono (L i).ample.nef (inv_anti₀ (by positivity) l₁), test, _, weights, fun i X => by
    simp [Stability.proj, show ((σ i).comap (tw _ _ (o • (L i).h))).Z X = _ from (f i).charge _, Frame.chi_shift, add_smul]⟩ l₀ l₂ l₃⟩

end FormsAsCovers.Summit.Robustness.Ranks

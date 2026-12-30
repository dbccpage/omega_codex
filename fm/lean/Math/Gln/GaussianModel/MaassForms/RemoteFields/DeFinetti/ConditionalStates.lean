import Gln.GaussianModel.MaassForms.RemoteFields.DeFinetti.DivisionByFlag
import Gln.GaussianModel.MaassForms.RemoteFields.DeFinetti.Marginals
import Gln.GaussianModel.Foundations.Nullstellensatz.DeFinetti.Limit

noncomputable section
namespace Maass.Remote.DeFinettiTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz GaussianFoundations.Nullstellensatz.DeFinettiTheory Equiv GaussianFoundations.Flag Finset Filter Topology

variable {K L : Lin} [Tensor K] [Tensor L] {e : SitedFieldEmbedding K L} {P : Spins} {b c q θ : ℝ} {m k r : ℕ} {σ : Finset ℕ → RankOneConstantFlag L} {Z : L.Sub Unit}

variable (P b) in
abbrev groups (c0 : 0 < c) (J : ℕ) : Shape where
  toSpins := P
  lo o := 2⁻¹ * (c ^ o.getD 0 * c ^ o.getD J)⁻¹
  hi o := c ^ o.getD 0 * c ^ o.getD J
  pos o := by positivity
  Rel o o' x := o = some J ∧ o' = none ∧ b ^ J = x

def test {S : Shape} (r : ℕ) (Z : L.Sub Unit) (M : Model S L) : ℝ := (M.y (some r)).meanOn (M.i Z)

theorem rising_test {S : Shape} (r) (Z : L.Sub Unit) : Rising (test (S := S) r Z) := by
  convert Rising.pair (P := S) (.var (some r)) (.const (ind Z) ⟨_, _, Shadow.lawSupportedIn_ind Z⟩); simp [test, img, map_ind]

variable (e) in
structure IsMean {S : Shape} (q : ℝ) (E : (Model S L → ℝ) →ₗ[ℝ] ℝ) : Prop where
  flat (f) : (∀ M, Over e M → f M = 0) → E f = 0
  mono : Monotone E
  one : E 1 ∈ Set.Icc 1 q
  mean (o) : E (fun M => (M.y o).mean) = 1

variable [Complete K] [Complete L] (rK : Rich K) (rL : Rich L) (c0 : 0 < c) (J : ℕ) (oZ : On (P.sites (Set.Ici r))ᶜ Z)
include rK rL oZ

theorem System.exists_conditioned (h : System e P b c σ) (l : k < m) (q1 : 1 < q) (q2 : q ≤ 2) {H : ℕ → ℝ}
    (hH : ∀ k, entropy ((next P)^[m - k] σ (range k)) = H k) : ∃ E, IsMean (S := groups P b c0 J) e q E ∧
      E (fun M => entropy (M.y (some 1))) - E (fun M => entropy (M.y (some 0))) = H (k + 1) - H k ∧
      (∀ j, k + j < m → j * H (k + j + 1) - (j + 1) * H (k + j) + H k ≤ E (key j)) ∧ (k + r ≤ m → (σ (range m)).meanOn Z ≤ E (test r Z)) := by
  obtain ⟨n, n1, sum⟩ : ∃ n, 1 ≤ n ∧ k + n = m := ⟨m - k, by omega⟩
  let A := Ico n m
  have card {j} (l : j ≤ n) : #(range j ∪ A) = k + j := by rw [card_union_of_disjoint (disjoint_left.2 (by grind))]; simp [A]; omega
  have zero : 0 ∉ A := by grind
  let τ j := (next P)^[n - j] σ
  have t j : System e P b c (τ j) := h.iterate _
  have nx {j} (l : j < n) : next P (τ (j + 1)) = τ j := (Function.iterate_succ_apply' ..).symm.trans (congrArg ((next P)^[·] σ) (by omega))
  let z (o : Option ℕ) := τ (o.getD J) (range (o.getD 0) ∪ A)
  have zj j : z (some j) = τ j (range j ∪ A) := rfl
  have z0 : z (some 0) = τ 0 A := by simp [z]
  have z1 : z (some 1) = τ 1 (insert 0 A) := by simp [z]
  have s := (t 0).state A
  have sh : IsShadow (On (P.sites {0})ᶜ ·) (z (some 1)).meanOn (τ 0 A) := by
    obtain ⟨o, ⟨_, k⟩, -⟩ := (t 1).state (insert 0 A)
    have := (shadow_spec k o (P.sites A)).1
    rw [(t 1).shadow_eq zero, ← z1, nx n1] at this
    refine this.restrict (fun Z o => On.mono o ?_) fun t => P.on_compl (s.on t)
    rw [coe_insert, Set.insert_eq, P.sites_union]; clear * -; grind
  have w o : Within _ (z o) (τ 0 A) := ((t _).within ..).trans (h.within_iterate ..)
  obtain ⟨E, B, flat, mono, one, mean, ent, cr, pr, le⟩ := exists_quotients_over (P := groups P b c0 J) (z := z) e rK rL (P.countable_sites A)
    (P.disjoint_sites (by simpa using zero)) ((t 0).pos A) s.on (fun o x => P.sites_union .. ▸ P.on_mono (((t _).state _).on x) (by simp))
    (fun o => by simpa using (w o).inv) (fun o => ⟨(w o).pos.le, (w o).le⟩) (by rintro _ _ _ ⟨rfl, rfl, rfl⟩; simpa [z] using (t J).le_pow A J)
    sh q1 q2 ((t 0).mem A) ((t 1).mem _)
  have m1 o : (z o).mean = 1 := ((t _).state _).mean
  have Hj {j B} (l : #B = k + j) : entropy (τ j B) = H (k + j) := by rw [(t j).entropy_eq, l, ← hH, show m - (k + j) = n - j by omega]
  have B0 {j} (l : j ≤ n) : B (some j) ≤ B (some 0) := le _ _ (by simp [m1]) fun x => by
    have := (t j).meanOn_le (B := range j) (A := A) (disjoint_left.2 (by clear * - l; grind)) (P.on_compl (s.on x) (by clear * - l; grind))
    rw [card_range, ← Function.iterate_add_apply, Nat.add_sub_cancel' l] at this
    rwa [z0]
  refine ⟨E, ⟨flat, mono, by simpa [s.mean] using one, fun o => (mean o).trans (m1 o)⟩, ?_, fun j l => ?_, fun l => ?_⟩
  · rw [ent, ent, zj, zj, Hj (card n1), Hj (card n.zero_le), (B0 n1).antisymm (le _ _ (by simp [m1]) fun t => z0 ▸ (sh.eq t).ge)]; simp
  · replace l : j < n := by omega
    have c v (hv : v ∈ range (j + 1)) : -H (k + j) - B (some (j + 1)) ≤
        E fun M => cross (M.y (some (j + 1))) (img (perm (P.move (swap v j))) (M.y (some j))) := by
      refine le_trans (sub_le_sub_right (Eq.ge ?_) _) (cr _ (some j) _ (P.move_fix (by clear * - hv l; grind)))
      have mem i : i ∈ (range j ∪ A).image (swap v j) ↔ swap v j i ∈ range j ∪ A := by
        rw [← (swap v j).injective.mem_finset_image (a := swap v j i)]; simp only [swap_apply_self]
      rw [zj, zj, ← (t j).symm, ← Hj ((card_image_of_injective _ (swap v j).injective).trans (card l.le)), ← nx l,
        ← (t _).cross_next (v := v) (by rw [mem]; clear * - l; grind)]
      congr 2; ext i; rw [mem_insert, mem]; clear * - hv l; grind
    have e : key (P := groups P b c0 J) (K := L) j = (j : ℝ) • (fun M => entropy (M.y (some (j + 1)))) + ∑ v ∈ range (j + 1),
        (fun M => cross (M.y (some (j + 1))) (img (perm (P.move (swap v j))) (M.y (some j)))) + fun M => entropy (M.y (some 0)) := by ext; simp [key]
    replace c := sum_le_sum c
    rw [e, map_add, map_add, map_smul, map_sum, ent, ent, zj, zj, Hj (card l), Hj (card n.zero_le)]
    simp only [sum_const, card_range, nsmul_eq_mul, smul_eq_mul, add_zero, Nat.succ_eq_add_one, ← add_assoc k, Nat.cast_succ] at c ⊢
    linarith [B0 (j := j + 1) l]
  have u : Ico r n ∪ (range r ∪ A) = range m := by clear * - l sum; grind
  have := h.meanOn_le (B := Ico r n) (A := range r ∪ A) (disjoint_left.2 (by clear * -; grind)) (P.off_mono oZ (by clear * -; grind))
  rw [u, Nat.card_Ico] at this
  have p := pr (some r) (ind Z) ((isLat_class _).ind (P.off_mono oZ (by clear * - l sum; grind)))
  simp only [img, map_ind, pair_ind] at p
  exact this.trans p

theorem exists_mean : ∃ C : ℝ, ∀ n ≥ r, ∀ σ, System e P b c σ → ∃ E, IsMean (S := groups P b c0 J) e (1 + 1 / (n + 1)) E ∧
    (∀ j ≤ n, -(j * (j + 1) * C) / (n + 1) ≤ E (key j)) ∧ (σ (range (2 * n + 1))).meanOn Z ≤ E (test r Z) := by
  obtain ⟨C, C0, bound⟩ := (isCompact_range ((Rising.entropy (P := groups P b c0 J) (K := L) (some 1)).1.sub (Rising.entropy (some 0)).1)).isBounded.exists_pos_norm_le
  replace bound M := abs_le.1 (bound _ ⟨M, rfl⟩)
  refine ⟨C * 2, fun n l σ h => ?_⟩
  have q2 : (1 + 1 / (n + 1) : ℝ) ≤ 2 := by linarith [div_le_self zero_le_one (by simp : (1 : ℝ) ≤ n + 1)]
  have n0 : (0 : ℝ) < n + 1 := by positivity
  choose! E is ent ke pr using fun k (m : k ∈ range (n + 1)) =>
    h.exists_conditioned rK rL c0 J oZ (k := k) (m := 2 * n + 1) (by clear * - m; grind) (lt_add_of_pos_right _ (by positivity)) q2 fun _ => rfl
  obtain ⟨A, a⟩ : ∃ A : _ →ₗ[ℝ] ℝ, ∀ f, A f = (∑ k ∈ range (n + 1), E k f) / (n + 1) := ⟨(n + 1 : ℝ)⁻¹ • ∑ k ∈ range (n + 1), E k, by simp [div_eq_inv_mul]⟩
  have ge {x f} (h : ∀ k ∈ range (n + 1), x ≤ E k f) : x ≤ A f := by rw [a, le_div_iff₀' n0]; simpa using sum_le_sum h
  have le {x f} (h : ∀ k ∈ range (n + 1), E k f ≤ x) : A f ≤ x := by rw [a, div_le_iff₀' n0]; simpa using sum_le_sum h
  have eq {x f} (h : ∀ k ∈ range (n + 1), E k f = x) : A f = x := (le fun k m => (h k m).le).antisymm (ge fun k m => (h k m).ge)
  refine ⟨A, ⟨fun f z => eq fun k m => (is k m).flat f z, fun f g l => by rw [a, a]; gcongr with k m; exact (is k m).mono l,
    ⟨ge fun k m => (is k m).one.1, le fun k m => (is k m).one.2⟩, fun o => eq fun k m => (is k m).mean o⟩, fun j l => ?_,
    ge fun k m => pr k m (by clear * - m l; grind)⟩
  rw [a]; gcongr
  refine (le_sum_key (H := fun k => entropy ((next P)^[2 * n + 1 - k] σ (range k))) (fun k l => ?_) le_rfl).trans
    (sum_le_sum fun k m => ke k m j (by clear * - m l; grind))
  obtain ⟨E, is, ent, -⟩ := h.exists_conditioned rK rL c0 J oZ (k := k) (m := 2 * n + 1) (by omega) one_lt_two le_rfl fun _ => rfl
  rw [← ent, ← map_sub, abs_le]
  exact ⟨le_trans (by simpa [C0] using is.one.2) (is.mono (a := (-C) • 1) fun M => by simpa using (bound M).1),
    (is.mono (b := C • 1) fun M => by simpa using (bound M).2).trans (by simpa [C0] using is.one.2)⟩

theorem exists_law (h : ∀ m ≥ r, ∃ σ, System e P b c σ ∧ θ ≤ (σ (range m)).meanOn Z) : ∃ ν : Law (Model (groups P b c0 J) L),
    (∀ t, Over e (ν.p t)) ∧ (∀ o, ν.mean (fun M => (M.y o).mean) = 1) ∧ (∀ j, 0 ≤ ν.mean (key j)) ∧ θ ≤ ν.mean (test r Z) := by
  obtain ⟨C, k⟩ := exists_mean (e := e) (b := b) rK rL c0 J oZ
  choose σ s le using fun n => h (2 * (n + r) + 1) (by omega)
  choose E is ke pr using fun n => k (n + r) (by omega) _ (s n)
  have top := Nat.hyperfilter_le_atTop
  have inv (x : ℝ) : Tendsto (fun n : ℕ => x / ((n + r : ℕ) + 1)) (hyperfilter ℕ) (𝓝 0) := by
    simpa [Function.comp_def, add_assoc] using ((tendsto_const_div_atTop_nhds_zero_nat x).comp (tendsto_add_atTop_nat (r + 1))).mono_left top
  obtain ⟨ν, lim⟩ := Nullstellensatz.DeFinettiTheory.exists_limit Model.inducing (hyperfilter ℕ) E (fun n => (is n).mono)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (((inv 1).const_add 1).trans_eq (by simp)) (fun n => (is n).one.1) fun n => (is n).one.2)
  refine ⟨ν, fun t => by_contra fun n => ?_, fun o => tendsto_nhds_unique (lim _ (Rising.mean (.var o)).1) (by simp [(is _).mean]),
    fun j => le_of_tendsto_of_tendsto (inv _) (lim _ (rising_key j).1) (((eventually_ge_atTop j).filter_mono top).mono fun n l => ke n j (by omega)),
    ge_of_tendsto' (lim _ (rising_test r Z).1) fun n => (le n).trans (pr n)⟩
  have := (Model.inducing (P := groups P b c0 J) (K := L)).completelyRegularSpace
  obtain ⟨f, c, z, one⟩ := CompletelyRegularSpace.completely_regular (ν.p t) _ (isClosed_over (e := e)) n
  replace c : Continuous fun M => (f M - 1 : ℝ) := by fun_prop
  simpa [z] using ν.eq_of_le c (a := 0) (fun _ => sub_nonpos.2 (f _).2.2) (ge_of_tendsto' (lim _ c) fun n => ((is n).flat _ fun M m => by simp [one m]).ge) t

end Maass.Remote.DeFinettiTheory

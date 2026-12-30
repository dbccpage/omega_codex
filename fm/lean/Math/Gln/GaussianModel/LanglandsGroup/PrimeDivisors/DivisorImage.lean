import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Twists.FunctionsOnPlaces
import Gln.GaussianModel.Foundations.Graphs.Excess
import Gln.GaussianModel.Foundations.MovingDivisors.RegularDivisors.Convergence

namespace LanglandsGroupTheory.Primes
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Sheaf GaussianFoundations.Graphs Lin.Sub Filter Topology MeasureTheory Set BoundedContinuousFunction
open GaussianFoundations.Integers (constants)
open SteinbergRankThree.Constants (KeepsHeights)

variable {L K : Lin} [World L] [Sheaves L] [Places L] [World K] [Sheaves K] [Places K] {M : SubField L} {j : PartialFieldEmb M K} {ι κ α : Type} [Finite ι]
  [Finite κ] {J : L.Place → ℝ} {J' : K.Place → ℝ}

def Over (P : Class L) (J : L.Place → ℝ) : Prop := ∃ I, (∀ n, images P (I n)) ∧ TendsTo I J

theorem Over.mono {P Q : Class L} (l : P ≤ Q) : Over P J → Over Q J :=
  .imp fun _ => .imp_left fun h n => have ⟨κ, _, X, f, x, e⟩ := h n; ⟨κ, ‹_›, X, f, l x, e⟩

theorem Over.of_rat {P : Class L} (pos : 0 ≤ J) (h : ∀ q : ℚ, Over P (|(q : ℝ)| • J)) {t : ℝ} (l : 0 ≤ t) : Over P (t • J) := by
  have i : Integrable J := by simpa using (h 1).choose_spec.2.integrable
  have (n : ℕ) : ∃ I, images P I ∧ err (t • J) I ≤ 1 / (n + 1) := by
    obtain ⟨q, near⟩ := Rat.denseRange_cast.mem_nhds (Continuous.tendsto' (f := fun s : ℝ => 2 * (|t - (|s|)| * ∫ v, |J v|)) (by fun_prop) t 0
      (by simp [abs_of_nonneg l]) (gt_mem_nhds (show (0 : ℝ) < 1 / (n + 1) by positivity)))
    obtain ⟨I, m, T⟩ := h q
    obtain ⟨k, e⟩ := (T.err.eventually_le_const (sub_pos.2 near)).exists
    refine ⟨I k, m k, (err_le (i.smul t) T.integrable _).trans ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← sub_mul, abs_mul, integral_const_mul]; linarith
  choose I m e using this
  exact ⟨I, m, tendsTo_iff_err.2 ⟨i.smul t, .of_forall (smul_nonneg l pos), squeeze_zero (by simp) e tendsto_one_div_add_atTop_nhds_zero_nat⟩⟩

structure DegreeOne (J : L.Place → ℝ) : Prop where
  nonneg : 0 ≤ J
  integral : ∫ v, J v = 1

noncomputable def placesOf (J : L.Place → ℝ) : Measure L.Place := volume.withDensity fun v => .ofReal (J v)

namespace DegreeOne
variable (h : DegreeOne J)
include h

theorem integrable : Integrable J := integrable_of_integral_eq_one h.integral

theorem finite : IsFiniteMeasure (placesOf J) := isFiniteMeasure_withDensity_ofReal h.integrable.2

theorem integral_eq (f : L.Place → ℝ) : ∫ v, f v ∂placesOf J = ∫ v, J v * f v := by
  rw [placesOf, integral_withDensity_eq_integral_toReal_smul₀ h.integrable.aemeasurable.ennreal_ofReal (by simp)]
  simp [ENNReal.toReal_ofReal (h.nonneg _)]

theorem ae_iff {Q : L.Place → Prop} : (∀ᵐ v ∂placesOf J, Q v) ↔ ∀ᵐ v, 0 < J v → Q v :=
  (ae_withDensity_iff' h.integrable.aemeasurable.ennreal_ofReal).trans (by simp)

end DegreeOne

variable (j J J') in
structure IsImage : Prop where
  heights : KeepsHeights j
  source : DegreeOne J
  target : DegreeOne J'
  lenMod_eq {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : L.Sub ι} {t : ℝ} : M X → Bdl X → 0 ≤ t →
    lenMod (t • J') ((sheaf (j X)).map f) = lenMod (t • J) ((sheaf X).map f)

theorem exists_image (k : KeepsHeights j) (packs : (M ⊓ constants L).HasPackings) (swaps : (M ⊓ constants L).Swaps M) (one : DegreeOne J)
    (h : ∀ ⦃t : ℝ⦄, 0 ≤ t → Over M.toClass (t • J)) : ∃ J', IsImage j J J' := by
  obtain ⟨J', pos, g⟩ := SteinbergRankThree.Constants.Twists.exists_multiples k packs swaps one.nonneg fun t =>
    ⟨one.integrable.smul t, fun ε e => ⟨_, _, h (posPart_nonneg t), h (negPart_nonneg t), by simpa [← sub_mul]⟩⟩
  exact ⟨J', k, one, ⟨pos, by simpa [one.integral] using (g 1).integral⟩,
    fun f _ t m b l => (g t).lenMod_eq (smul_nonneg l one.nonneg) (smul_nonneg l pos) f m b⟩

private theorem rk_inf_eq {β : Type*} [Lattice β] [OrderBot β] [RankLattice β] (a b : β) : rk (a ⊓ b) = (rk a + rk b - dist a b) / 2 := by
  rw [dist_eq_rk]; linarith [rk_sup_add_inf a b]

private def meets (X Y : α → L.Sub ι) (v : L.Place) (a : α) : Icc (0 : ℝ) (Nat.card ι) := ⟨rk (val v (X a) ⊓ val v (Y a)), rk_nonneg _, rk_le_card _⟩

private theorem measurable_meets (X Y : α → L.Sub ι) : Measurable (meets X Y) :=
  measurable_pi_iff.2 fun a => Measurable.subtype_mk (Continuous.measurable (by simp only [rk_inf_eq, Spec.rk_eq]; fun_prop))

namespace IsImage
variable (h : IsImage j J J') {X Y : L.Sub ι}
include h

theorem lenMod_sup (x : M X) (y : M Y) (a : Bdl X) (b : Bdl Y) {t : ℝ} (l : 0 ≤ t) :
    lenMod (t • J') (sheaf (j X) ⊔ sheaf (j Y)) = lenMod (t • J) (sheaf X ⊔ sheaf Y) := by
  have := h.lenMod_eq (.fst + .snd) (M.prod x y) (Bdl.prod a b) l
  rwa [j.map_prod x y, sheaf_prod a b, sheaf_prod (h.heights x a).1 (h.heights y b).1, ← Lin.Sub.sup_eq_map, ← Lin.Sub.sup_eq_map] at this

theorem excMod_eq (x : M X) (y : M Y) (a : Bdl X) (b : Bdl Y) {t : ℝ} (l : 0 ≤ t) : excMod (t • J') (j X) (j Y) = excMod (t • J) X Y := by
  rw [Graphs.excMod_eq (h.source.integrable.smul t) (.of_forall (smul_nonneg l h.source.nonneg)) a b,
    Graphs.excMod_eq (h.target.integrable.smul t) (.of_forall (smul_nonneg l h.target.nonneg)) (h.heights x a).1 (h.heights y b).1,
    h.lenMod_sup x y a b l, j.rk_eq y]
  simp [integral_const_mul, h.source.integral, h.target.integral]

theorem isOver {P : Class L} {Q : Class K} (m : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, P X → M X ∧ Q (j X)) {t : ℝ} (l : 0 ≤ t) :
    Over P (t • J) → Over Q (t • J') := by
  rintro ⟨I, i, T⟩
  choose κ _ X f x b e using i
  have s n : SteinbergRankThree.Constants.Twists.Same h.heights (I n) ((sheaf (j (X n))).map (f n)) := ⟨_, _, _, _, (m (x n)).1, b n, e n, rfl⟩
  refine ⟨_, fun n => ⟨_, _, _, f n, (m (x n)).2, (h.heights (m (x n)).1 (b n)).1, rfl⟩, h.target.integrable.smul t,
    .of_forall (smul_nonneg l h.target.nonneg), T.cork.congr fun n => ?_, T.lenMod.congr fun n => ?_, ?_⟩
  · rw [sheafCorank, sheafCorank, (s n).sat_eq, j.rk_eq]
    rw [← e, Hom.map_map, sat_sheaf (b n)]; exact M.map (m (x n)).1
  · rw [h.lenMod_eq _ (m (x n)).1 (b n) l, e]
  · simpa [(s _).height_eq, integral_const_mul, h.source.integral, h.target.integral] using T.height

theorem integral_rk (x : M X) (y : M Y) (a : Bdl X) (b : Bdl Y) :
    ∫ v, rk (val v (j X) ⊓ val v (j Y)) ∂placesOf J' = ∫ v, rk (val v X ⊓ val v Y) ∂placesOf J := by
  have lim {L : Lin} [World L] [Sheaves L] [Places L] {J : L.Place → ℝ} (one : DegreeOne J) {X Y : L.Sub ι} (a : Bdl X) (b : Bdl Y) :
      Tendsto (fun t : ℝ => rk X + rk Y - lenMod (t • J) (sheaf X ⊔ sheaf Y) / t) (𝓝[>] 0) (𝓝 (∫ v, rk (val v X ⊓ val v Y) ∂placesOf J)) := by
    have i := integrable_mul_rk (.fst + .snd) one.integrable (X.prod Y)
    have e (v : L.Place) : rk (val v X ⊓ val v Y) = rk X + rk Y - rk (val v X ⊔ val v Y) := by
      rw [← (val v).rk_eq X, ← (val v).rk_eq Y, ← rk_sup_add_inf]; ring
    simp only [Lax.map_prod, ← Lin.Sub.sup_eq_map] at i
    simp only [one.integral_eq, e, mul_sub, integral_sub (one.integrable.mul_const _) i, integral_mul_const, one.integral, one_mul]
    simpa only [image_sup, image_sheaf _ a, image_sheaf _ b] using!
      (tendsto_lenMod_div one.integrable (.of_forall one.nonneg) (sheaf X ⊔ sheaf Y)).const_sub (rk X + rk Y)
  refine tendsto_nhds_unique_of_eventuallyEq (lim h.target (h.heights x a).1 (h.heights y b).1) (lim h.source a b) ?_
  filter_upwards [self_mem_nhdsWithin] with t l
  rw [h.lenMod_sup x y a b (le_of_lt l), j.rk_eq x, j.rk_eq y]

theorem joint_law [Countable α] {X Y : α → L.Sub ι} (x : ∀ a, M (X a) ∧ Bdl (X a)) (y : ∀ a, M (Y a) ∧ Bdl (Y a)) {s : Set (α → ℝ)} (m : MeasurableSet s) :
    placesOf J' {v | (fun a => dist (val v (j (X a))) (val v (j (Y a)))) ∈ s} = placesOf J {v | (fun a => dist (val v (X a)) (val v (Y a))) ∈ s} := by
  have := h.source.finite
  have := h.target.finite
  let P : Class L := M.toClass ⊓ Bdl
  let c (a : α) : (α → Icc (0 : ℝ) (Nat.card ι)) →ᵇ ℝ := mkOfCompact ⟨fun f => f a, by fun_prop⟩
  have key : (placesOf J').map (meets (fun a => j (X a)) fun a => j (Y a)) = (placesOf J).map (meets X Y) := by
    refine ext_of_forall_mem_subalgebra_integral_eq_of_polish (A := ⟨Algebra.adjoin ℝ (range c), fun h => h⟩) (fun f g ne => ?_) fun f m => ?_
    · obtain ⟨a, ne⟩ := Function.ne_iff.1 ne
      exact ⟨_, ⟨_, ⟨c a, Algebra.subset_adjoin ⟨a, rfl⟩, rfl⟩, rfl⟩, Subtype.val_injective.ne ne⟩
    replace m : f ∈ Submodule.span ℝ (Submonoid.closure (range c)) := (Algebra.adjoin_eq_span ℝ _).le m
    induction m using Submodule.span_induction with
    | zero => simp
    | add f g _ _ a b => simp [integral_add (f.integrable _) (g.integrable _), a, b]
    | smul c f _ a => simp [integral_const_mul, a]
    | mem f m =>
      obtain ⟨κ, _, A, B, p, q, e, e'⟩ : ∃ (κ : Type) (_ : Finite κ) (A B : L.Sub κ), P A ∧ P B ∧ (∀ v, f (meets X Y v) = rk (val v A ⊓ val v B)) ∧
          ∀ v, f (meets (fun a => j (X a)) (fun a => j (Y a)) v) = rk (val v (j A) ⊓ val v (j B)) := by
        induction m using Submonoid.closure_induction with
        | mem f m => obtain ⟨a, rfl⟩ := m; exact ⟨ι, ‹_›, X a, Y a, x a, y a, fun _ => rfl, fun _ => rfl⟩
        | one => exact ⟨Unit, inferInstance, ⊤, ⊤, P.top, P.top, by simp⟩
        | mul f g _ _ a b =>
          obtain ⟨κ, _, A, B, p, q, e, e'⟩ := a
          obtain ⟨μ, _, A', B', p', q', k, k'⟩ := b
          obtain ⟨S, c, a, b, a', b'⟩ := Site.exists_large ((eventually_on A).and ((eventually_on B).and ((eventually_on A').and (eventually_on B'))))
          obtain ⟨π, d⟩ := Site.exists_disjoint c c
          have mul {L : Lin} [World L] [Sheaves L] [Places L] (v : L.Place) {A B : L.Sub κ} {A' B' : L.Sub μ} (a : On S A) (b : On S B) (a' : On S A')
              (b' : On S B') : rk (val v A ⊓ val v B) * rk (val v A' ⊓ val v B') = rk (val v (A.tens (perm π A')) ⊓ val v (B.tens (perm π B'))) := by
            replace a' := On.compl (On.image a' π) d
            replace b' := On.compl (On.image b' π) d
            rw [val_tens v ⟨S, a, a'⟩, val_tens v ⟨S, b, b'⟩, tens_inf_tens, Tensor.rk_tens ((On S).inf (on_val v a) (on_val v b))
              ((On _).inf (on_val v a') (on_val v b')), val_perm, val_perm, ← Hom.map_inf, Emb.rk_eq]
          have copy {A : L.Sub μ} (p : P A) : P (perm π A) := ⟨M.perm_mem π p.1, Invariant.bdl_perm π p.2⟩
          have map {A : L.Sub κ} {A' : L.Sub μ} (p : P A) (p' : P A') : j (A.tens (perm π A')) = (j A).tens (perm π (j A')) := by
            rw [j.map_tens p.1 (copy p').1, j.map_perm π p'.1]
          refine ⟨_, inferInstance, _, _, P.tens p (copy p'), P.tens q (copy q'), fun v => ?_, fun v => ?_⟩
          · rw [← mul v a b a' b', ← e, ← k]; rfl
          · rw [map p p', map q q']
            open SteinbergRankThree.Constants in
            exact (congrArg₂ _ (e' v) (k' v)).trans (mul v (Twists.on_image p.1 a) (Twists.on_image q.1 b) (Twists.on_image p'.1 a') (Twists.on_image q'.1 b'))
      simp only [integral_map (measurable_meets ..).aemeasurable f.continuous.aestronglyMeasurable, e, e', h.integral_rk p.1 q.1 p.2 q.2]
  have := congrArg (· ((fun f a => rk (X a) + rk (Y a) - 2 * (f a).1) ⁻¹' s)) key
  have t : MeasurableSet ((fun (f : α → Icc (0 : ℝ) (Nat.card ι)) a => rk (X a) + rk (Y a) - 2 * (f a).1) ⁻¹' s) := m.preimage (by fun_prop)
  simp only [Measure.map_apply (measurable_meets ..) t] at this
  simpa [preimage, meets, rk_inf_eq, mul_div_cancel₀, x, y] using this

theorem ae_mem {Z : Flow} {B : ℕ → Z → L.Sub ι} {C : Set Z} (m : ∀ n u, M (B n u) ∧ Bdl (B n u)) (c : ∀ n, Continuous (B n)) (σ : IsSigmaCompact Cᶜ)
    (ae : ∀ᵐ v, 0 < J v → ∀ u, (∀ n, val v (B n u) = val v (B n 1)) → u ∈ C) :
    ∀ᵐ v, 0 < J' v → ∀ u, (∀ n, val v (j (B n u)) = val v (j (B n 1))) → u ∈ C := by
  obtain ⟨S, s, e⟩ := σ
  obtain ⟨U, o, basis⟩ := (nhds_basis_opens (0 : ℕ → ℝ)).exists_antitone_subbasis
  have (k : ℕ) : ∀ᵐ v ∂placesOf J', ¬∃ u ∈ S k, ∀ n, val v (j (B n u)) = val v (j (B n 1)) := by
    obtain ⟨T, sub, count, d⟩ := (s k).isSeparable.exists_countable_dense_subset
    have := count.to_subtype
    have iff {β : Type} [MetricSpace β] {f : ℕ → Z → β} (c : ∀ n, Continuous (f n)) :
        (∀ i, ∃ a : T, (fun n => dist (f n a) (f n 1)) ∈ U i) ↔ ∃ u ∈ S k, ∀ n, f n u = f n 1 := by
      let g u n := dist (f n u) (f n 1)
      have c : Continuous g := by fun_prop
      have : closure (g '' T) = g '' S k :=
        (closure_minimal (image_mono sub) ((s k).image c).isClosed).antisymm ((image_mono d).trans (image_closure_subset_closure_image c))
      have := Set.ext_iff.1 this 0
      rw [mem_closure_iff_nhds_basis basis.1] at this
      simp only [exists_mem_image] at this
      simpa [g, funext_iff] using this
    have := h.joint_law (X := fun a : T × ℕ => B a.2 a.1) (fun _ => m ..) (fun a => m a.2 1) (s := {f | ∀ i, ∃ a, (fun n => f (a, n)) ∈ U i})
      (measurableSet_setOfPred.2 (.forall fun i => .exists fun a => (o i).2.measurableSet.mem.comp (by fun_prop)))
    simp only [mem_ofPred_eq, fun v => iff fun n => (val v).continuous.comp' (c n),
      fun v => iff fun n => (val v).continuous.comp' (j.continuous (fun u => (m n u).1) (c n))] at this
    refine measure_eq_zero_iff_ae_notMem.1 (this.trans (measure_eq_zero_iff_ae_notMem.2 ((h.source.ae_iff.2 ae).mono fun v h ⟨u, m, p⟩ => ?_)))
    exact e.subset (mem_iUnion_of_mem k m) (h u p)
  exact h.target.ae_iff.1 ((ae_all_iff.2 this).mono fun v h u p => by_contra fun n => (mem_iUnion.1 (e.superset n)).elim fun k m => h k ⟨u, m, p⟩)

end IsImage
end LanglandsGroupTheory.Primes

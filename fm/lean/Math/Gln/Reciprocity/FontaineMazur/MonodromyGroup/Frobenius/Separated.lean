import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Frobenius.MeasurableChoices
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Barycentre.Main

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

open Metric

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {X Y : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] {𝔪 : Measure X} [IsProbabilityMeasure 𝔪] [MetricSpace Y] {rel : X → X → Y} {𝓜 : Filter (Set X → ℝ → G.Sub)}

namespace LocalStep

variable {ι : Type*} {F : Filter ι} {δ : ι → Λ} {f g : ι → ℝ} {a b a' b' : ι → G.Sub} {M N : ι → Set X → G.Sub} {A B A' B' : Set X}

def Small (F : Filter ι) (δ : ι → Λ) (f : ι → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ᶠ i in F, f i ≤ size (δ i) * ε

theorem Small.mono (h : Small F δ g) (le : ∀ i, f i ≤ g i) : Small F δ f := fun ε pos => (h ε pos).mono fun i => (le i).trans

theorem Small.add (hf : Small F δ f) (hg : Small F δ g) : Small F δ fun i => f i + g i := fun _ pos =>
  ((hf _ (half_pos pos)).and (hg _ (half_pos pos))).mono fun _ h => by linarith [h.1, h.2]

theorem small_of_relAt {p : ι → ℕ} {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i)
    (h : ∀ ε > (0 : ℝ), ∀ᶠ i in F, relAt P (p i) (t i) (a i) (b i) ≤ ε) :
    Small F (fun i => t i • P (p i)) fun i => lengthMod (t i • P (p i)) (a i) (b i) := fun ε pos => (h ε pos).mono fun i h => by
  by_cases hp : (p i).Prime
  · simp only [lengthMod_eq_mul_relAt, size_depth hp]
    exact mul_le_mul_of_nonneg_left h (mul_nonneg (ht i) (log_natCast_nonneg _))
  · simp [P.eq_zero hp]

def Good (F : Filter ι) (δ : ι → Λ) (a b : ι → G.Sub) : Prop := Small F δ fun i => contact (δ i) (a i) (b i)

def Matches (F : Filter ι) (δ : ι → Λ) (rel : X → X → Y) (M N : ι → Set X → G.Sub) : Prop :=
  ∀ ⦃A B A' B' : Set X⦄, IsClosed A → IsClosed B → IsClosed A' → IsClosed B' → Disjoint (image2 rel A B) (image2 rel A' B') →
    Small F δ fun i => lengthMod (δ i) (G.tensor.left (M i A) ⊓ G.tensor.right (M i B))
      (G.tensor.left (N i A'ᶜ) ⊔ G.tensor.right (N i B'ᶜ))

omit [CompactSpace X] in
theorem isIdeal_compl (h : AsympGrading F 𝔪 M) {Q : (ι → G.Sub) → Prop} (top : Q fun _ => ⊤) (mono : ∀ {a b}, AsympLE F a b → Q a → Q b)
    (inf : ∀ {A B}, IsClosed A → IsClosed B → Q (M · Aᶜ) → Q (M · Bᶜ) → Q fun i => M i Aᶜ ⊓ M i Bᶜ) : IsIdeal fun A => Q (M · Aᶜ) where
  empty := by rw [compl_empty]; exact mono h.univ.ge top
  mono a b sub := mono (h.mono b.measurableSet.compl a.measurableSet.compl (compl_subset_compl.2 sub))
  union a b c d := by rw [compl_union]; exact mono (h.inter a.measurableSet.compl b.measurableSet.compl).ge (inf a b c d)

variable (hδ : ∀ i, 0 ≤ δ i)
include hδ

theorem Small.of_tendsto (h : Tendsto f F (𝓝 0)) : Small F δ fun i => size (δ i) * f i := fun _ pos =>
  (h.eventually_le_const pos).mono fun i h => mul_le_mul_of_nonneg_left h (size_nonneg (hδ i))

theorem Good.symm (h : Good F δ a b) : Good F δ b a := h.mono fun i => (contact_comm (hδ i) ..).le

theorem Good.congr (h : Good F δ a b) (ha : AsympEq F a a') (hb : AsympEq F b b') : Good F δ a' b' :=
  ((h.add (.of_tendsto hδ ha)).add (.of_tendsto hδ hb)).mono fun i => by
    linarith [(abs_le.1 (abs_contact_sub_le (hδ i) (a i) (b i) (a' i) (b' i))).1]

variable (hM : AsympGrading F 𝔪 M)
include hM

theorem Good.any (h : Good F δ (M · A) (M · Aᶜ)) (m : MeasurableSet A) (m' : MeasurableSet B) : Good F δ (M · A) (M · B) := by
  have a := hM.tendsto_val_inf m m.compl
  have b := (hM.tendsto_val_sup m m').sub ((AsympEq.rfl.sup (hM.inter m' m.compl)).tendsto_val (hM.tendsto_val_sup m (m'.inter m.compl)))
  rw [inter_compl_self, measureReal_empty] at a
  rw [← diff_eq, union_diff_self, sub_self] at b
  refine ((h.add (.of_tendsto hδ a)).add (.of_tendsto hδ b)).mono fun i => ?_
  linarith [contact_le_of_ge (hδ i) (le_refl (M i A)) (inf_le_left (a := M i B) (b := M i Aᶜ)),
    contact_le_of_le (hδ i) (le_refl (M i A)) (inf_le_right (a := M i B) (b := M i Aᶜ)),
    mul_nonneg (size_nonneg (hδ i)) (CompleteMetricLattice.val_nonneg (M i A ⊓ (M i B ⊓ M i Aᶜ)))]

theorem Good.union (h : Good F δ (M · A) (M · Aᶜ)) (h' : Good F δ (M · B) (M · Bᶜ)) (m : MeasurableSet A) (m' : MeasurableSet B) :
    Good F δ (M · (A ∪ B)) (M · (A ∪ B)ᶜ) := by
  have k := (m.union m').compl
  refine Good.congr hδ (((h'.any hδ hM m' k).add ((h.any hδ hM m (m'.union k)).congr hδ .rfl (hM.union m' k))).mono fun i => ?_)
    (hM.union m m').symm .rfl
  refine (contact_le_add_sup (hδ i) le_sup_right _).trans (add_le_add le_rfl ((contact_le_of_ge (hδ i) le_sup_left le_rfl).trans ?_))
  simp [sup_assoc]

theorem good_of_closed {W : Set X} (m : MeasurableSet W)
    (h : ∀ A B, IsClosed A → IsClosed B → A ⊆ W → B ⊆ Wᶜ → Good F δ (M · A) (M · B)) : Good F δ (M · W) (M · Wᶜ) := fun ε pos => by
  have inner {W : Set X} (m : MeasurableSet W) : ∃ A ⊆ W, IsClosed A ∧ ∀ᶠ i in F, dist (M i W) (M i A) ≤ ε / 3 := by
    obtain ⟨A, sub, closed, lt⟩ := m.exists_isClosed_diff_lt (measure_ne_top 𝔪 W) (ε := .ofReal (ε / 3)) (by simpa)
    refine ⟨A, sub, closed, (hM.tendsto_dist m closed.measurableSet).eventually_le_const ?_⟩
    rw [diff_eq_empty.2 sub, measureReal_empty, add_zero]
    exact ENNReal.toReal_lt_of_lt_ofReal lt
  obtain ⟨A, sA, cA, a⟩ := inner m
  obtain ⟨B, sB, cB, b⟩ := inner m.compl
  filter_upwards [a, b, h A B cA cB sA sB (ε / 3) (by positivity)] with i a b c
  linarith [(abs_le.1 (abs_contact_sub_le (hδ i) (M i W) (M i Wᶜ) (M i A) (M i B))).2,
    mul_le_mul_of_nonneg_left (add_le_add a b) (size_nonneg (hδ i))]

theorem good_of_rel (continuous : Continuous rel.uncurry) (diagonal : ∀ x y z, rel x y = rel z z → x = y)
    (h : ∀ x A B, IsClosed A → IsClosed B → Disjoint (rel x '' A) (rel x '' B) → Good F δ (M · A) (M · B)) {W : Set X}
    (m : MeasurableSet W) : Good F δ (M · W) (M · Wᶜ) := by
  set N : Set X → Set X → Prop := fun A B => ∃ W, MeasurableSet W ∧ Good F δ (M · W) (M · Wᶜ) ∧ A ⊆ W ∧ B ⊆ Wᶜ
  have symm {A B} : N A B → N B A := fun ⟨W, m, k, a, b⟩ => ⟨Wᶜ, m.compl, by simpa using k.symm hδ, b, by simpa⟩
  have left (B) : IsIdeal (N · B) :=
    ⟨⟨∅, .empty, Good.congr hδ ((Small.of_tendsto hδ tendsto_const_nhds).mono fun i => by simp [contact_of_le]) hM.empty.symm .rfl,
      le_rfl, by simp⟩, fun _ _ sub ⟨W, m, k, a, b⟩ => ⟨W, m, k, sub.trans a, b⟩, fun _ _ ⟨W, m, k, a, b⟩ ⟨W', m', k', a', b'⟩ =>
      ⟨_, m.union m', k.union hδ hM k' m m', union_subset_union a a', by simpa using ⟨b, b'⟩⟩⟩
  have ideal : IsIdeal₂ N := ⟨fun _ => left _, fun {A} _ => by rw [show N A = (N · A) from funext fun _ => propext ⟨symm, symm⟩]; exact left _⟩
  refine good_of_closed hδ hM m fun A B cA cB sA sB => ?_
  obtain ⟨U, m, k, a, b⟩ := ideal.of_local cA cB fun a ha b hb => by
    obtain ⟨U, U', hU, hU', mem, mem', disjoint⟩ := t2_separation fun eq : rel a a = rel a b => sB hb (diagonal _ _ _ eq.symm ▸ sA ha)
    have cont := continuous.uncurry_left a
    obtain ⟨r, pos, c, d⟩ := ((eventually_closedBall_subset ((hU.preimage cont).mem_nhds mem)).and
      (eventually_closedBall_subset ((hU'.preimage cont).mem_nhds mem'))).exists_gt
    have m := (hU.preimage cont).measurableSet
    exact ⟨r, pos, _, m, good_of_closed hδ hM m fun A B cA cB sA sB => h a A B cA cB
      ((disjoint_compl_right (a := U)).mono (image_subset_iff.2 sA) ((image_subset_iff (t := Uᶜ)).2 sB)), c, fun x hx => disjoint.notMem_of_mem_right (d hx)⟩
  have zero := hM.tendsto_val_inf m m.compl
  rw [inter_compl_self, measureReal_empty] at zero
  rw [← inter_eq_right.2 a, ← inter_eq_right.2 b]
  refine Good.congr hδ ((k.add (.of_tendsto hδ zero)).mono fun i => (contact_le_of_le (hδ i) inf_le_left inf_le_left).trans ?_)
    (hM.inter m cA.measurableSet).symm (hM.inter m.compl cB.measurableSet).symm
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_self _ (CompleteMetricLattice.val_nonneg _)) (size_nonneg (hδ i)))

theorem Matches.good [𝔪.IsOpenPosMeasure] (h : Matches F δ rel M N) (hN : AsympGrading F 𝔪 N) (continuous : Continuous rel.uncurry)
    (good : ∀ {A B A' B' : Set X}, IsClosed A → IsClosed B → IsClosed A' → IsClosed B' →
      Good F δ (fun i => G.tensor.left (N i Aᶜ) ⊔ G.tensor.right (N i Bᶜ)) fun i => G.tensor.left (N i A'ᶜ) ⊔ G.tensor.right (N i B'ᶜ))
    (x : X) (A B : Set X) (cA : IsClosed A) (cB : IsClosed B) (apart : Disjoint (rel x '' A) (rel x '' B)) : Good F δ (M · A) (M · B) := by
  obtain ⟨r, pos, apart⟩ := exists_disjoint_cthickening continuous (isClosed_singleton (x := x)) cA (isClosed_singleton (x := x)) cB (by simpa)
  rw [cthickening_singleton _ pos.le] at apart
  set O := closedBall x r
  replace apart := apart.mono (image2_subset_left (self_subset_cthickening A)) (image2_subset_left (self_subset_cthickening B))
  set R : ι → Set X → G.Sub := fun i A => G.tensor.left (M i O) ⊓ G.tensor.right (M i A) with hR
  set Z : ι → G.Lat := fun i => (R i A).red (δ i) ⊓ (R i B).red (δ i)
  set Q : (ι → G.Sub) → Prop := fun a => Small F δ fun i => relVal (Z i) ((a i).red (δ i))
  have top : Q fun _ => ⊤ := (Small.of_tendsto hδ tendsto_const_nhds).mono fun i => by
    rw [mul_zero]; exact relVal_nonpos_iff.2 (inf_le_of_left_le (Bundle.Sub.red_mono le_top _))
  have mono {a b} (le : AsympLE F a b) (h : Q a) : Q b := (h.add (.of_tendsto hδ le)).mono fun i =>
    (relVal_triangle ..).trans (add_le_add le_rfl (lengthMod_le (hδ i) ..))
  have inf {a b} (k : Good F δ a b) (h : Q a) (h' : Q b) : Q fun i => a i ⊓ b i := ((h.add h').add k).mono fun i => relVal_red_inf_le (hδ i) ..
  have ideal : IsIdeal₂ fun A B => Q fun i => G.tensor.left (N i Aᶜ) ⊔ G.tensor.right (N i Bᶜ) :=
    ⟨fun {B} c => isIdeal_compl hN (Q := fun a => Q fun i => G.tensor.left (a i) ⊔ G.tensor.right (N i Bᶜ)) (by simpa using top)
      (fun le => mono ((le.map _).sup .rfl)) fun a b k k' => by simpa only [G.tensor.left_inf_sup_right] using inf (good a c b c) k k',
    fun {A} c => isIdeal_compl hN (Q := fun a => Q fun i => G.tensor.left (N i Aᶜ) ⊔ G.tensor.right (a i)) (by simpa using top)
      (fun le => mono (AsympLE.rfl.sup (le.map _))) fun a b k k' => by simpa only [G.tensor.left_sup_right_inf] using inf (good c a c b) k k'⟩
  have all := ideal.of_local isClosed_univ isClosed_univ fun a _ b _ => by
    obtain ⟨C, cC, out, le⟩ : ∃ C, IsClosed C ∧ rel a b ∉ image2 rel O C ∧ ∀ i, Z i ≤ (R i C).red (δ i) := by
      by_cases mem : rel a b ∈ image2 rel O A
      exacts [⟨B, cB, apart.notMem_of_mem_left mem, fun _ => inf_le_right⟩, ⟨A, cA, mem, fun _ => inf_le_left⟩]
    obtain ⟨s, hs, k⟩ := exists_disjoint_cthickening continuous (A := O) isClosed_closedBall cC (isClosed_singleton (x := a))
      (isClosed_singleton (x := b)) (by rwa [image2_singleton, disjoint_singleton_right])
    simp only [cthickening_singleton _ hs.le] at k
    exact ⟨s, hs, (h isClosed_closedBall cC isClosed_closedBall isClosed_closedBall
      (k.mono_left (image2_subset (self_subset_cthickening O) (self_subset_cthickening C)))).mono fun i => relVal_mono (le i) le_rfl⟩
  rw [compl_univ] at all
  have small := mono (b := fun i => R i A ⊓ R i B) (((hN.empty.le.map _).sup (hN.empty.le.map _)).trans (.of_le (by simp))) all
  have mass : 0 < 𝔪.real O := ENNReal.toReal_pos (measure_closedBall_pos 𝔪 x pos).ne' (measure_ne_top _ _)
  intro ε hε
  filter_upwards [small (𝔪.real O / 2 * ε) (by positivity),
    (hM.tendsto_val (Ω := O) measurableSet_closedBall).eventually_const_le (half_lt_self mass)] with i a b
  have eq : contact (δ i) (R i A) (R i B) = val (M i O) * contact (δ i) (M i A) (M i B) := by
    simp only [hR, contact, G.tensor.lengthMod_inf_inf (hδ i), relVal, G.tensor.inf_inf_inf, inf_idem, G.tensor.val_inf]
    ring
  rw [relVal_red_inf (hδ i), eq] at a
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_right b (contact_nonneg (hδ i) (M i A) (M i B))]) (half_pos mass)

end LocalStep

open LocalStep

omit [CompactSpace X] [BorelSpace X] in
theorem Relates.at_every_prime (h : Relates P 𝓜 rel) (base : G.HasBaseCurve P) {A B A' B' : Set X} (cA : IsClosed A) (cB : IsClosed B)
    (cA' : IsClosed A') (cB' : IsClosed B') (apart : Disjoint (image2 rel A B) (image2 rel A' B')) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ Z in 𝓜 ×ˢ 𝓜, ∀ c : ℝ, ∀ᶠ s : ℝ in atBot, ∀ (u a b : ℝ) (p j : ℕ), a = u ∧ b = u + j * log p ∨ b = u ∧ a = u + j * log p →
      relAt P p (2 * (exp s * exp u)) (G.tensor.left (Z.1 A a) ⊓ G.tensor.right (Z.2 B (a + c)))
        (G.tensor.left (Z.1 A'ᶜ b) ⊔ G.tensor.right (Z.2 B'ᶜ (b + c))) ≤ ε := by
  filter_upwards [h cA cB cA' cB' apart (ε / 102) (by positivity)] with Z h c
  obtain ⟨R, invariant, between⟩ := h c
  obtain ⟨θ, hθ, near⟩ := invariant.every_prime base (by positivity)
  filter_upwards [tendsto_exp_atBot.eventually_le_const (half_pos hθ)] with s le u a b p j ends
  have : relAt P p (θ * exp u) (R a) (R b) ≤ 100 * (ε / 102) := by
    refine le_trans ?_ (near u p j)
    rcases ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [relAt_le_distAt, relAt_le_distAt']
  exact (relAt_mono_depth (t' := θ * exp u) (by nlinarith [exp_pos u])).trans
    ((relAt_le_add _ _ (R a) (R b)).trans (by linarith [(between a).1, (between b).2]))

theorem Relates.separated [𝔪.IsOpenPosMeasure] (h : Relates P 𝓜 rel) (base : G.HasBaseCurve P) (moving : IsMoving P 𝓜 𝔪)
    (continuous : Continuous rel.uncurry) (diagonal : ∀ x y z, rel x y = rel z z → x = y) : Separated P 𝓜 atTop := by
  set F := 𝓜.curry ((atBot : Filter ℝ).curry ((atTop : Filter ℕ).curry (⊤ : Filter (ℝ × ℕ))))
  have index : Tendsto Prod.fst F 𝓜 := tendsto_fst.mono_left curry_le_prod
  set δ : (Set X → ℝ → G.Sub) × ℝ × ℕ × ℝ × ℕ → Λ := fun i => (2 * (exp i.2.1 * exp i.2.2.2.1)) • P i.2.2.1 with δ_eq
  have hδ (i) : 0 ≤ δ i := depth_nonneg _ _ (by positivity)
  have high := moving.along index fun i => i.2.2.2.1 + i.2.2.2.2 * log i.2.2.1
  have same : Matches F δ rel (fun i Ω => i.1 Ω (i.2.2.2.1 + i.2.2.2.2 * log i.2.2.1)) fun i Ω => i.1 Ω i.2.2.2.1 :=
    fun A B A' B' a b c d apart => small_of_relAt (fun _ => by positivity) fun ε pos =>
      eventually_curry_iff.2 <| (h.at_every_prime base a b c d apart pos).diag_of_prod.mono fun Z k =>
      eventually_curry_iff.2 <| (k 0).mono fun s k => .of_forall fun i => by simpa using k i.2.1 _ _ i.1 i.2.2 (.inr ⟨rfl, rfl⟩)
  have good {A B : (Set X → ℝ → G.Sub) → ℝ → G.Sub} (hA : Fine P ⊤ ⊥ 𝓜 A) (hB : Fine P ⊤ ⊥ 𝓜 B) :
      Good F δ (fun i => A i.1 i.2.2.2.1) fun i => B i.1 i.2.2.2.1 := fun ε pos => by
    simp only [F, eventually_curry_iff, eventually_top]
    filter_upwards [hA.tame (show 0 < ε / 4 by positivity), hB.tame (show 0 < ε / 4 by positivity)] with Z ⟨θ, _, a⟩ ⟨θ', _, b⟩
    refine .of_forall fun s => ?_
    filter_upwards [((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (mul_pos pos (exp_pos s))).eventually_ge_atTop
      (θ⁻¹ + θ'⁻¹)] with p large ⟨u, j⟩
    by_cases hp : p.Prime
    · refine ((a u).height.contact_le (b u).height (hδ _)).trans ?_
      have := mul_le_mul_of_nonneg_left large (exp_pos u).le
      simp only [δ_eq, size_depth hp, Function.comp, div_eq_mul_inv (exp u)] at this ⊢
      linarith
    · simp [δ_eq, P.eq_zero hp]
  have tame {A B : Set X} (a : IsClosed A) (b : IsClosed B) := (moving.tame a.measurableSet.compl).left.sup (moving.tame b.measurableSet.compl).right
  intro Ω m ε pos
  have low := moving.along index fun i => i.2.2.2.1
  have apart := Matches.good hδ high same low continuous fun a b c d => by have k := good (tame a b) (tame c d); exact k
  have := good_of_rel hδ high continuous diagonal apart m ε pos
  simp only [F, eventually_curry_iff, eventually_top] at this
  filter_upwards [this] with Z k
  obtain ⟨s, k⟩ := k.exists
  filter_upwards [k] with p k u t ht
  by_cases hp : p.Prime
  swap; · simp only [P.eq_zero hp, smul_zero, contact_zero]; positivity
  obtain ⟨j, large⟩ := exists_nat_ge ((s + u - log (t / 2)) / log p)
  rw [div_le_iff₀ (log_prime_pos hp)] at large
  have k := k (u - j * log p, j)
  have low : 2 * (exp s * exp (u - j * log p)) ≤ t := by
    rw [← exp_add, ← le_div_iff₀' two_pos, ← le_log_iff_exp_le (half_pos ht)]; linarith
  simp only [δ_eq, sub_add_cancel, size_depth hp, Lemma1.contact_eq hp] at k ⊢
  have log_pos := log_prime_pos hp
  rw [mul_comm ε]
  gcongr
  exact (sub_le_sub_left (relAt_mono_depth low) _).trans (le_of_mul_le_mul_left k (by positivity))

end FontaineMazurTheory.Monodromy

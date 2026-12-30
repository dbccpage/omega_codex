import Gln.Reciprocity.FontaineMazur.MonodromyGroup.JointGroup.Retraction
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Galois.UntwistingFamilies
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Marks.MarksNearFrobenius

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

namespace Joint

open Galois Frobenius Metric

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {K J Γ H : Type} [Group K] [CompactGroup K] [Group J] [CompactGroup J]
  [Group Γ] [Fintype Γ] [SheetGroup Γ] [Group H] [CompactGroup H] {a : J →* K} {b : J →* Γ} {f : J →* H} {φ : Γ → K → H}
  {law : Cover.FrobeniusLaw Γ} {W : Cover.Places P law} {M : ℕ → Γ → ℝ → G.Sub} {𝓜 : Filter (Set K → ℝ → G.Sub)} {q : Filter ℕ} {ε : ℝ}

variable (W M) in
def Improves : Prop := ∀ ε > (0 : ℝ), ∀ᶠ m in atTop, (∃ h, IsFiniteMarks W univ ε m h (M m)) ∧
  ∀ p ≤ m, law.Good p → ∀ u, ∀ t > (0 : ℝ), ∀ δ ∈ Icc 0 (t • P p), overlapMod δ .univ (M m · u) ≤ ε * (t * log p)

theorem exists_improves (marks : G.HasMarks W univ) : ∃ M : ℕ → Γ → ℝ → G.Sub, Improves W M := by
  have : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a b : Γ, dist a b ≤ 4 * r → a = b := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    rcases eq_or_ne a b with rfl | ne
    · simp
    · filter_upwards [Ioo_mem_nhdsGT (div_pos (dist_pos.2 ne) four_pos)] with r hr le using by linarith [hr.2]
  obtain ⟨r, hr, small⟩ := (eventually_mem_nhdsWithin.and this).exists
  obtain ⟨N, marks⟩ := marks r hr
  choose h M marks using fun m : ℕ => marks (1 / (m + 1)) (by positivity) m
  refine ⟨fun m γ u => M m u γ, fun ε pos => ?_⟩
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (5 * Fintype.card Γ : ℝ)).eventually_le_const (u := ε / 2) (by simpa),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (half_pos pos)] with m le le'
  have k := isFiniteMarks small (marks m) isUpperSet_univ (by positivity) le
  refine ⟨⟨_, k.mono (by linarith)⟩, fun p range good u t ht δ hδ => ?_⟩
  have a := (marks m).separated p good range u trivial t ht (Overlap.redSum δ .univ (M m u)) fun κ _ =>
    (Bundle.Sub.red_anti hδ.2 _).trans (le_supOver (Y := fun κ => (M m u κ).red δ) (Finset.mem_univ κ))
  have b := val_sub_val G.o (Overlap.redSum δ .univ (M m u))
  have c : ∑ γ, val (M m u γ) - 1 ≤ ε / 2 := (sub_le_sub_left (val_le_one' _) _).trans (k.overlap_le u trivial)
  rw [G.val_o] at b
  rw [overlapMod, Overlap.spanMod, G.dim_eq]
  linarith [relVal_nonneg (Overlap.redSum δ .univ (M m u)) G.o, mul_le_mul_of_nonneg_left c (size_nonneg hδ.1),
    mul_le_mul_of_nonneg_left ((size_mono hδ.2).trans_eq (size_depth good.1)) pos.le,
    mul_le_mul_of_nonneg_right le' (by positivity : 0 ≤ t * log p)]

def product (M : ℕ → Γ → ℝ → G.Sub) (φ : Γ → K → H) (i : (Set K → ℝ → G.Sub) × ℕ) (Ω : Set H) (u : ℝ) : G.Sub :=
  dirSum .univ (M i.2 · u) fun γ => i.1 (φ γ ⁻¹' Ω) u

theorem pieces_le {ι : Type} {F : Filter ι} {V : Frobenius P K} {V' : Frobenius P J} (ca : Continuous a)
    (left : ∀ᶠ p : ℕ in q, p.Prime → ∀ C, MeasurableSet C → V'.above p (a ⁻¹' C) = V.above p C) (j : J) :
    V'.pieces F q j ≤ V.pieces F q (a j) := fun s mem => by
  obtain ⟨ρ, (pos : 0 < ρ), h⟩ := (eventually_mem_nhdsWithin.and (eventually_pieces.1 mem)).exists
  refine eventually_pieces.2 (nhdsWithin_le_nhds ((eventually_closedBall_subset (ca.tendsto j (closedBall_mem_nhds _ pos))).mono
    fun r sub η hη => (h η hη).mono fun i h => h.mono fun θ h => ?_))
  filter_upwards [h, left] with p h left u d hd
  refine h u d ⟨hd.1, hd.2.trans ?_⟩
  by_cases hp : p.Prime
  · exact (V'.above_mono p measurableSet_closedBall (ca.measurable measurableSet_closedBall) sub).trans_eq (left hp _ measurableSet_closedBall)
  · rw [V'.above_of_not_prime hp measurableSet_closedBall]; exact V.above_nonneg p measurableSet_closedBall

namespace Improves

variable (hM : Improves W M)
include hM

theorem tendsto_val {ι : Type} {F : Filter ι} {n : ι → ℕ} (late : Tendsto n F atTop) (u : ι → ℝ) {y : ι → Γ → G.Sub} {w : Γ → ℝ}
    (lim : ∀ γ, Tendsto (fun i => val (y i γ)) F (𝓝 (w γ))) :
    Tendsto (fun i => val (dirSum .univ (M (n i) · (u i)) (y i))) F (𝓝 (∑ γ, (Fintype.card Γ : ℝ)⁻¹ * w γ)) := by
  have each (γ) : Tendsto (fun i => val (M (n i) γ (u i))) F (𝓝 (Fintype.card Γ : ℝ)⁻¹) :=
    nhds_basis_closedBall.tendsto_right_iff.2 fun ε pos => (late.eventually (hM ε pos)).mono fun i k => k.1.choose_spec.abs_val _ trivial γ
  have zero : Tendsto (fun i => overlap .univ (M (n i) · (u i))) F (𝓝 0) := tendsto_zero_of_eventually_le (fun _ => overlap_nonneg)
    fun ε pos => (late.eventually (hM ε pos)).mono fun i k => k.1.choose_spec.overlap_le _ trivial
  have sum := tendsto_finset_sum .univ fun γ _ => (each γ).mul (lim γ)
  have low := sum.sub zero
  rw [sub_zero] at low
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le low sum (fun _ => le_val_dirSum ..) fun _ => val_dirSum_le ..

theorem isMoving (moving : IsMoving P 𝓜 volume) (m : ∀ γ, Measurable (φ γ))
    (haar : ∀ {Ω}, MeasurableSet Ω → ∑ γ, (Fintype.card Γ : ℝ)⁻¹ * volume.real (φ γ ⁻¹' Ω) = volume.real Ω) :
    IsMoving P ((𝓜 ×ˢ atTop).map (product M φ)) volume := by
  have := moving.neBot
  set F := (𝓜 ×ˢ (atTop : Filter ℕ)) ×ˢ (⊤ : Filter ℝ)
  have grading := moving.along (F := F) tendsto_fst.fst Prod.snd
  have lim {Ω} (h : MeasurableSet Ω) : Tendsto (fun i => val (product M φ i.1 Ω i.2)) F (𝓝 (volume.real Ω)) :=
    haar h ▸ hM.tendsto_val tendsto_fst.snd Prod.snd fun γ => grading.tendsto_val (m γ h)
  have mono {Ω Ω'} (h : MeasurableSet Ω) (h' : MeasurableSet Ω') (sub : Ω ⊆ Ω') :
      AsympLE F (fun i => product M φ i.1 Ω i.2) fun i => product M φ i.1 Ω' i.2 :=
    .finsetSup fun γ _ => AsympLE.rfl.inf ((grading.mono (m γ h) (m γ h') (preimage_mono sub)).map _)
  refine .of_indexed (fun Ω h => ?_) ⟨fun Ω => lim, fun Ω Ω' h h' => ?_⟩
  · have tame (γ) : Fine P ⊤ ⊥ atTop (M · γ) := fine_bot_iff.2 fun ε pos => (hM ε pos).mono fun n ⟨⟨h, k⟩, _⟩ =>
      .of_bounds (k := h) (N := 0) (inv_pos.2 (one_pos.trans_le k.one_le)) one_pos (.of_forall fun u =>
        ⟨fun v hv => k.dist_le u trivial v trivial (by rw [abs_of_nonpos] <;> linarith [hv.1, hv.2]) γ,
          .of_degGE (k.degGE u trivial γ) pos.le, by simp⟩)
    unfold product dirSum
    induction (Finset.univ : Finset Γ) using Finset.cons_induction with
    | empty => exact Algebraic.bot.fine
    | cons γ s _ ih =>
      simpa only [Finset.sup_cons] using (((tame γ).comp tendsto_snd).left.inf ((moving.tame (m γ h)).comp tendsto_fst).right).sup ih
  · refine ((mono (h.inter h') h inter_subset_left).le_inf (mono (h.inter h') h' inter_subset_right)).asympEq (lim (h.inter h')) ?_
    have sup := hM.tendsto_val (F := F) tendsto_fst.snd Prod.snd fun γ => grading.tendsto_val_sup (m γ h) (m γ h')
    simp only [← preimage_union, haar (h.union h'), dirSum_sup] at sup
    rw [eq_sub_of_add_eq' (measureReal_union_add_inter (μ := volume) (s := Ω) h')]
    exact (((lim h).add (lim h')).sub sup).congr fun i => (eq_sub_of_add_eq' (val_sup_add_val_inf ..)).symm

theorem separated {p : ℕ} (good : law.Good p) (h : Separated P 𝓜 (pure p)) (m : ∀ γ, Measurable (φ γ)) :
    Separated P ((𝓜 ×ˢ atTop).map (product M φ)) (pure p) := fun Ω hΩ ε pos => by
  have card := one_le_card Γ
  refine ((eventually_all.2 fun γ => h (m γ hΩ) (ε / 2 / Fintype.card Γ) (by positivity)).prod_mk
    ((hM _ (half_pos pos)).and (eventually_ge_atTop p))).mono fun i ⟨a, b, le⟩ u t ht => ?_
  have hδ := depth_nonneg P p ht.le
  have c := Finset.sum_le_card_nsmul .univ _ _ fun γ _ =>
    (mul_le_of_le_one_left (contact_nonneg hδ ..) (val_le_one' (M i.2 γ u))).trans (a γ u t ht)
  rw [Finset.card_univ, nsmul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ (by positivity)] at c
  simp only [contact, mul_sub, Finset.sum_sub_distrib, mul_left_comm _ (size _), ← Finset.mul_sum] at c
  refine (sub_le_sub (mul_le_mul_of_nonneg_left (relVal_dirSum_le_sum ..) (size_nonneg hδ)) (le_lengthMod_dirSum _ _ _ _ hδ)).trans ?_
  simp only [preimage_compl]
  linarith [b.2 p le good u t ht _ ⟨hδ, le_rfl⟩]

variable (hq : q = atTop ∨ ∃ p, law.Good p ∧ q = pure p)
include hq

theorem eventually_gap (pos : 0 < ε) : ∀ᶠ m in atTop, ∀ᶠ p : ℕ in q, p.Prime → ∀ u g γ,
    gap (exp u • W.above p {g}) (M m γ u) (M m (g * γ) (u + log p)) ≤ ε * (exp u * log p) := by
  have range : ∀ᶠ m in atTop, ∀ h : ℝ, ∀ᶠ p : ℕ in q, (p.Prime → law.Good p) ∧ (p ≤ m ∨ h ≤ p) := by
    obtain rfl | ⟨p, good, rfl⟩ := hq
    · exact .of_forall fun _ h => (eventually_good law).and ((tendsto_natCast_atTop_atTop.eventually_ge_atTop h).mono fun _ => .inr)
    · exact (eventually_ge_atTop p).mono fun _ le _ => ⟨fun _ => good, .inl le⟩
  filter_upwards [hM ε pos, range] with m ⟨⟨h, k⟩, _⟩ range
  exact (range h).mono fun p r hp u g γ =>
    (k.gap_le p (r.1 hp) r.2 u trivial γ).trans' (Finset.single_le_sum (f := fun g =>
      gap (exp u • W.above p {g}) (M m γ u) (M m (g * γ) (u + log p))) (fun _ _ => gap_nonneg) (Finset.mem_univ g))

theorem eventually_overlap (pos : 0 < ε) : ∀ᶠ m in atTop, ∀ θ > (0 : ℝ), ∀ᶠ p : ℕ in q, ∀ u, ∀ δ ∈ Icc 0 ((θ * exp u) • P p),
    overlapMod δ .univ (M m · u) ≤ ε * (θ * exp u * log p) := by
  obtain rfl | ⟨p, good, rfl⟩ := hq
  · have card := one_le_card Γ
    filter_upwards [hM (ε / 2 / Fintype.card Γ) (by positivity)] with m ⟨⟨h, k⟩, _⟩ θ hθ
    filter_upwards [eventually_le_mul_log (show 0 < ε / 2 * θ by positivity) (Fintype.card Γ * (Fintype.card Γ * h))] with p large u δ hδ
    refine (overlapMod_le_of_degGE hδ.1 (fun γ _ => k.degGE u trivial γ) (k.overlap_le u trivial)).trans ?_
    have : size δ ≤ θ * exp u * log p := (size_mono hδ.2).trans (by rw [size_smul]; gcongr; exact size_prime_le_log P p)
    rw [Finset.card_univ, mul_add, mul_left_comm _ (size δ), mul_div_cancel₀ _ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left this pos.le, mul_le_mul_of_nonneg_left large (exp_pos u).le]
  · filter_upwards [hM ε pos, eventually_ge_atTop p] with m k le θ hθ u using k.2 p le good u _ (by positivity)

theorem moves {V : Frobenius P K} {V' : Frobenius P J} (moving : IsMoving P 𝓜 volume) (moves : V.Moves q 𝓜)
    (joint : IsMoving P ((𝓜 ×ˢ atTop).map (product M φ)) volume) (ca : Continuous a) (cb : Continuous b) (cf : Continuous f)
    (m : ∀ γ, Measurable (φ γ)) (equivariant : ∀ j γ k, φ (b j * γ) (a j * k) = f j * φ γ k)
    (left : ∀ᶠ p : ℕ in q, p.Prime → ∀ C, MeasurableSet C → V'.above p (a ⁻¹' C) = V.above p C)
    (right : ∀ᶠ p : ℕ in q, p.Prime → ∀ C, V'.above p (b ⁻¹' C) = W.above p C) :
    (V'.push cf.measurable).Moves q ((𝓜 ×ˢ atTop).map (product M φ)) := fun C Ω Ω' cC cΩ oΩ into ε pos => by
  set F := 𝓜 ×ˢ (atTop : Filter ℕ)
  refine (lengthMod_le_of_modLE (V := V') (F := F) (q := q) (a := fun x => product M φ x.index Ω x.u) (b := fun x => product M φ x.index Ω' x.next)
    (cC.preimage cf) le_rfl pos fun j mem => ?_).mono fun i h => (eventually_mem_nhdsWithin.and h).exists
  have fibre : IsOpen (b ⁻¹' {b j}) := (isOpen_discrete _).preimage cb
  have finite (γ) : ModSame (V'.pieces F q j) (fun x => M x.index.2 γ x.u) fun x => M x.index.2 (b j * γ) x.next := by
    constructor <;> refine (boundOn_of_total fun η hη => ?_).modLE fibre.measurableSet (fibre.mem_nhds rfl)
    all_goals
      filter_upwards [tendsto_snd.eventually (hM.eventually_gap hq hη)] with i h
      refine ⟨1, one_pos, (h.and right).mono fun p h u => ?_⟩
      by_cases hp : p.Prime
      · rw [one_mul, h.2 hp]
        exact le_trans (by simp [gap, Moment.next, lengthMod_nonneg]) (h.1 hp u (b j) γ)
      · rw [V'.above_of_not_prime hp fibre.measurableSet, smul_zero, lengthMod_zero]; positivity
  have compact (γ) : ModSame (V'.pieces F q j) (fun x => x.index.1 (φ γ ⁻¹' ((f j * ·) ⁻¹' Ω')) x.u)
      fun x => x.index.1 (φ (b j * γ) ⁻¹' Ω') x.next := by
    have := moves.modSame moving (F := F) tendsto_fst (a j) (m (b j * γ) oΩ.measurableSet)
    simp only [preimage_preimage, smul_eq_mul, equivariant] at this ⊢
    exact ⟨this.le.filter_mono (pieces_le ca left j), this.ge.filter_mono (pieces_le ca left j)⟩
  have good : V'.BoundOn F q univ 0 fun x δ => overlapMod δ .univ (M x.index.2 · x.u) := fun η hη => by
    filter_upwards [tendsto_snd.eventually (hM.eventually_overlap hq hη)] with i h
    filter_upwards [eventually_mem_nhdsWithin] with θ (hθ : 0 < θ)
    exact (h θ hθ).mono fun p h u d hd => (h u _ ⟨smul_nonneg (by positivity) hd.1,
      smul_le_smul_of_nonneg_left (by simpa using hd.2) (by positivity)⟩).trans_eq (by ring)
  have same := ModSame.dirSum (s := .univ) (Z := fun x γ => M x.index.2 γ x.u) (Z' := fun x γ => M x.index.2 (b j * γ) x.next)
    (y := fun x γ => x.index.1 (φ γ ⁻¹' ((f j * ·) ⁻¹' Ω')) x.u) (y' := fun x γ => x.index.1 (φ (b j * γ) ⁻¹' Ω') x.next)
    (𝓕 := V'.pieces F q j) (fun γ _ => finite γ) (fun γ _ => compact γ) (good.upperLE .univ univ_mem)
  have first := (joint.along (tendsto_map.comp (tendsto_index (V := V') (q := q) (g := j))) (·.u)).mono cΩ.measurableSet
    (measurable_const_mul (f j) oΩ.measurableSet) (into _ mem)
  refine ModLE.zero_trans (.of_relVal (.of_tendsto ?_)) (same.le.trans_zero (.of_le fun x => Finset.sup_le fun γ _ =>
    le_dirSum (Finset.mem_univ (b j * γ)) (M x.index.2 · x.next) fun γ => x.index.1 (φ γ ⁻¹' Ω') x.next))
  exact first

end Improves

end Joint

end FontaineMazurTheory.Monodromy

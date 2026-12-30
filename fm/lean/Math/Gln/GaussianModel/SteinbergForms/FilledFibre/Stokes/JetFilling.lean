import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.FrameValues

noncomputable section
namespace SteinbergForms.Filling.Stokes.FineListLimitData
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small deep_zero_iff)
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {A : Leaf.Annulus} {W : Walls m} [m.AtLeastTwo] [F : Fence W]
  {D : Divisor (m + 1)} {X : Region L} {V : ℕ → Finset Rim} {d d' : ℕ → Leaf.Side → ℝ} {μ v : ℝ}
open Stage (Blocks mix)

variable (X μ) in
def reach : Set (Pt (m + 1)) := {z | z.base ∈ X.A.set μ ∧ ‖z.entry‖ ≤ (exists_lists L X.A X.Z.subset X.Z.isOpen X.Z.nonempty).choose}

theorem inner_reach (p : 0 < μ) : X.A.Inner μ ∅ (reach X μ) := ⟨⟨_, (exists_lists L X.A X.Z.subset X.Z.isOpen X.Z.nonempty).choose_spec.1, X.A.off.imp fun _ h => ⟨h.1, fun _ i =>
  have s := set_anti X.A p.le i.1; ⟨i.2, h.2 _ (by simpa using s.1) (by simpa using s.2)⟩⟩⟩, 1, one_pos, fun _ h => ⟨h.1, by simp⟩⟩

theorem nonempty (room : (X.sites \ L.sites).Infinite) (apart : ∀ k, (V k : Set Rim).Pairwise Rim.Apart) (μ0 : 0 < μ)
    (holds : ∀ k, ∀ c ∈ V k, X.A.Holds μ c ∧ c.centre ∈ X.A.set 0) (d0 : ∀ k x, 0 < d k x) (v0 : 0 < v) (sum : ∀ k, ∑ c ∈ V k, c.volume m (d k) = v) :
    ∃ P : FineListLimitData X V d, P.set ⊆ reach X μ := by
  have := L.second; have κ0 := listUnit_pos L
  have vol (k) (c : Rim) : 0 < c.volume m (d k) := mul_pos (pow_pos (mul_pos (d0 ..) (d0 ..)) _) (d0 ..)
  have small {α : Type} (l : Filter α) [l.IsCountablyGenerated] := l.exists_antitone_basis.choose_spec.1.smallSets.isCountablyGenerated
  have (w : Vertex m) : w.generic.IsCountablyGenerated := by unfold Vertex.generic; infer_instance
  have (k : ℕ) : (L.long (gauss m) (V k)).IsCountablyGenerated := by unfold Setting.long; infer_instance
  have : (Stokes.fine G).IsCountablyGenerated := by unfold Stokes.fine; infer_instance
  choose B basis using fun k => (L.long (gauss m) (V k)).exists_antitone_basis
  obtain ⟨C, fine⟩ := (Stokes.fine G).exists_antitone_basis
  choose U u r pos mem using fun j => exists_fine (fine.mem j) j
  have lists := (exists_lists L X.A X.Z.subset X.Z.isOpen X.Z.nonempty).choose_spec.2
  choose Y spec long share using fun i : ℕ × ℕ => ((lists _ (apart i.1) (fun c k => (holds _ c k).imp_left fun h =>
    ⟨h.1.trans (by simp [μ0.le]), fun x k => (h.2 x k).trans' (by simp [μ0.le])⟩) _ (u i.2) _ (pos i.2).1).and_eventually
      (Eventually.and ((basis i.1).mem i.2) (eventually_share (ε := 1 / (2 * listUnit L * v)) (by positivity)))).exists
  let f := (Nat.pairEquiv.toEmbedding.trans room.natEmbedding).trans (.subtype _)
  let T (j : ℕ) := f '' {x | x.1 = j}
  have big (j) : (T j).Infinite := (infinite_of_injective_forall_mem (Prod.mk_right_injective j) fun _ : ℕ => rfl).image f.injective.injOn
  have sub (j) : T j ⊆ X.sites \ L.sites := image_subset_iff.2 fun x _ => (room.natEmbedding _ (Nat.pairEquiv x)).2
  have far {j k} (n : j ≠ k) : Disjoint (T j) (T k) := (disjoint_image_iff f.injective).2 (by grind)
  have proj (j) {t : ℝ} (p : 0 < t) (l : t ≤ 1) : ∃ e : Bop K, Bop.IsProj e ∧ e.On (T j) ∧ e.rank = t :=
    let ⟨π, b, r⟩ := Limit.exists_blocks_le (K := K) (big j) (m := fun _ : Unit => t) (fun _ => p.le) (by simpa); ⟨π (), b.proj _, b.on _, r _⟩
  obtain ⟨e, pe, oe, re⟩ := proj 0 (t := 1 / (listUnit L * v + 1)) (by positivity) (by bound)
  obtain ⟨t, pt, ot, rt⟩ := proj 1 (t := listUnit L * v / (listUnit L * v + 1)) (by positivity) (by bound)
  choose π blocks one rank using fun i => Limit.exists_blocks (K := K) (big 2) (m := fun j => (Y i).share ((Y i).leaves j) * ((Y i).rim j).volume m (d i.1) / v)
    (fun j => div_nonneg (mul_nonneg (share i j).1 (vol ..).le) v0.le) (by rw [← Finset.sum_div, (Y i).sum_share (·.volume m (d i.1)), sum, div_self v0.ne'])
  replace rank (i j) : (π i j * t).rank = listUnit L * e.rank * ((Y i).share ((Y i).leaves j) * ((Y i).rim j).volume m (d i.1)) := by
    rw [((blocks i).on j).rank_mul ot (far (by simp)), rank, re, rt]; field_simp
  let 𝒰 := uiter X.𝒦 fun _ => hyperfilter ℕ
  have inner {p : ℕ × ℕ → Prop} (h : ∀ k, ∀ᶠ j in atTop, p (k, j)) : ∀ᶠ i in 𝒰, p i := eventually_uiter.2 (.of_forall fun k => Nat.hyperfilter_le_atTop (h k))
  have out : Tendsto Prod.fst 𝒰.1 X.𝒦 := fun _ h => eventually_uiter.2 (mem_of_superset h fun _ h => .of_forall fun _ => h)
  have top : Tendsto Prod.snd 𝒰.1 atTop := fun _ h => inner fun _ => h
  have : Unbounded 𝒰.1 := ⟨_, top⟩
  obtain ⟨pow, _⟩ := exists_isScaled (𝒰 := 𝒰) (K := K)
  have tiny {P : ℕ → Set G × ℝ → Prop} (h : ∀ k, ∀ᶠ p in Stokes.fine G, P k p) : ∀ᶠ i : ℕ × ℕ in 𝒰, P i.1 (U i.2, r i.2) := inner fun k => (fine.tendsto mem).eventually (h k)
  have on (j) : T j ⊆ L.sites ∪ X.sites := fun _ h => .inr (sub j h).1
  have keep {j} (n : j ≠ 3) : T j ⊆ L.sites ∪ X.sites \ T 3 := fun _ h => .inr ⟨(sub j h).1, (far n).subset_compl_right h⟩
  refine ⟨⟨𝒰, out, pow, ⟨(U ·.2), (r ·.2), (u ·.2), (pos ·.2 |>.1), squeeze_zero (pos ·.2 |>.1.le) (pos ·.2 |>.2) (tendsto_one_div_add_atTop_nhds_zero_nat.comp top)⟩,
    fun ⟨_, a, b⟩ => b _ (tiny a), Y, fun h => inner fun k => ((basis k).tendsto fun j => long (k, j)).eventually (h k), tiny, fun i => (spec i).2.1,
    reach X μ, μ, μ0, inner_reach μ0, fun k c i => (holds k c i).1,
    inner fun k => (((basis k).tendsto fun j => long (k, j)).eventually (eventually_generic fun c i => Grids.generic_set _ (holds k c i).1)).mono
      fun _ h j z i => ⟨h j z i, (spec _).2.2 j z i⟩, e, t, ⟨pe, oe.mono fun _ h => (sub 0 h).2, by rw [re]; positivity⟩, ⟨pt, ot.mono (on 1), by rw [rt]; positivity⟩,
    oe.mono fun _ h => (sub 0 h).1,
    π, fun i => ⟨(blocks i).1, fun j => ((blocks i).on j).mono (on 2)⟩, one, ⟨_, (sub 1).trans sdiff_subset, ot, fun i j => ((blocks i).on j).mono (far (by simp)).subset_compl_right⟩,
    fun i j => Nonempty.some ((Y i).nonempty_jet (d0 _) j 1 ((Y i).measurable j) ((Y i).leaves_subset j) (L.countable.union (X.countable.mono (sdiff_subset (t := T 3))))
      subset_union_left (union_subset_union_right _ sdiff_subset) ((big 3).mono fun _ h => ⟨on 3 h, (·.elim (sub 3 h).2 (·.2 h))⟩) pe
      (((blocks i).proj j).mul pt (((blocks i).on j).commute ot (far (by simp)))) (oe.mono fun _ h => ⟨keep (by simp) h, (sub 0 h).2⟩)
      ((((blocks i).on j).mono (keep (by simp))).mul (ot.mono (keep (by simp)))) (by rw [rank, (spec i).1]; ring) ?_), rank⟩, le_rfl⟩
  have := vol i.1 ((Y i).rim j)
  grw [(spec i).1, (share i j).2, (Finset.single_le_sum (fun c _ => (vol i.1 c).le) (a := (Y i).rim j) ((Y i).node j).1.2).trans (sum _).le]; field_simp; simp

omit [AdicField σ K] in
theorem le_count {J : Type} [Fintype J] {p a : J → Bop K} {t : J → ℝ} {h ε : ℝ} (o : Bop.Orth p) (l : ∀ j, t j ≤ h) {c : Bop K} (e : ∀ j, p j * c = p j * a j)
    (r : ∀ j, (p j * a j - (Bop.power K (t j)).1 * p j).rank ≤ ε) : ∑ j, (p j).rank ≤ c.count h + Fintype.card J * ε := by
  let b := ∑ j, (Bop.power K (t j))⁻¹.1 * p j
  have deep : Deep (-h) b := .sum fun j _ => (Deep.power_inv _).mul (o.proj j).deep (by linarith [l j])
  have : ∑ j, p j - b * c = ∑ j, -(Bop.power K (t j))⁻¹.1 * (p j * a j - (Bop.power K (t j)).1 * p j) := by simp [b, mul_sub, Finset.sum_mul, mul_assoc, e, neg_add_eq_sub]
  grw [← Blocks.rank_sum (S := univ) ⟨o, by simp [Bop.On]⟩, ← o.proj_sum.count le_rfl, Bop.count_le_add 0 _ (b * c), deep.count_mul_left c (t := h) (θ := 0),
    Bop.count_le_rank 0, this, Finset.le_sum_of_subadditive Bop.rank (by simp) Bop.rank_add_le, Finset.sum_le_sum fun j _ => (Bop.rank_mul_le_right ..).trans (r j)]
  simp

variable (P : FineListLimitData X V d)

open Classical in
theorem exists_fill (pole : D ∈ poles W) {β : ℕ → Rim →₀ ℝ} {b : ℕ → ℝ} {u : ℕ → Rim → ℝ} (nef : ∀ k c, β k c < 0 → X.A.Misses c) (le : ∀ k x, d' k x ∈ Ioo 0 (d k x))
    (deg : ∀ k j, d' k (.inl j) < D.deg j) (thin : ∀ k, ∀ c ∈ V k, d' k (.inr c) < β k c)
    (height : ∀ k, ∀ c ∈ V k, ∀ y, ‖y - c.centre‖₊ = pw c.depth → b k + level y (β k) = u k c) {η : ℝ} (η0 : 0 < η)
    (collar : ∀ᶠ μ in 𝓝 0, ∀ k, ∀ y ∈ X.A.set 0 \ X.A.set μ, -η ≤ b k + level y (β k)) : ∃ S, P.Within W D 0 S ∧ ∀ (s : ℕ → Set Rim) (h : ℝ),
      ((∀ k, ∀ c ∈ s k, h ≤ u k c) → Deep h (limitBoundedOperator P.pow (P.part s) * P.lim S)) ∧ ((∀ k, ∀ c ∈ s k, u k c ≤ h) → ∀ v,
        (∀ k, v ≤ ∑ c ∈ V k, (s k).indicator (·.volume m (d' k)) c) → P.unit * v ≤ (limitBoundedOperator P.pow (P.part s) * P.lim S).count (h + 3 * η)) := by
  obtain ⟨S, H⟩ := Request.diag (l := P.𝒰.1) (P := fun (q : Request X.A W) i (S : L.Fun) => Good q D 0 S ∧
      (∀ j, Deep (u i.1 ((P.list i).rim j) + 2 * η) ((P.jets i j).read S)) ∧ ∀ (s : ℕ → Set Rim) h, (∀ c ∈ s i.1, u i.1 c ≤ h) →
        P.unit * ∑ c ∈ V i.1, (s i.1).indicator (·.volume m (d' i.1)) c ≤ (P.part s i * P.read i S).count (h + 3 * η) + q.err) fun q => by
    obtain ⟨μ, μ0, inner⟩ := q.interior.union (P.interior (W := W))
    obtain ⟨μ', p, collar, l⟩ := (collar.and (eventually_le_nhds μ0)).exists_gt
    obtain ⟨ν, ν0, l'⟩ := exists_margin p
    replace inner := inner_mono inner (show (ν : ℝ) ≤ μ by linarith)
    filter_upwards [P.long fun k => eventually_onto Nat.AtLeastTwo.prop (lt_min ν0 P.margin_pos) (fun c i => (P.holds k c i).imp (·.trans (by simp))
      fun h x k => (h x k).trans' (negPower_anti (sub_le_sub_left inf_le_right _))) (hasPoles pole) (nef k) (le k) (by simpa [sides, -Fin.forall_fin_two] using ⟨deg k, thin k⟩) η0,
      P.long fun k => eventually_generic fun c i => (generic_dist _ c c.centre).mono fun z h => height k c i z.base (by simpa [Rim.size] using h), P.eventually_zone W]
      with i onto height zone
    obtain ⟨C, big⟩ := exists_level_le (β i.1)
    obtain ⟨Y, θ, y, max⟩ := maximum L (A := shrink X.A ν) ν0 pole (fun j => (le 0 _).1.le.trans (deg 0 j).le) η0 η (Y := q.set ∪ P.zone W) (b i.1 - C) (by simpa)
    replace y := Grids.inner_union (by simpa using y : X.A.Inner ν W Y) inner
    have orth : Bop.Orth (P.block i · * P.total) := ⟨fun j => ((P.blocks i).proj j).mul P.proj_total.1 (P.commute_total i j).symm,
      fun j k n => by simp [(P.commute_total i k).mul_mul_mul_comm, (P.blocks i).mul n]⟩
    obtain ⟨p, part, onto⟩ := onto (P.jets i) orth
    have := q.pos
    obtain ⟨S, -, sec, bound, fill⟩ := onto _ (inner_mono y inf_le_left) (Max.max θ q.depth - (b i.1 + 3 * η)) (q.err / (Fintype.card (P.list i).J + 1)) (by positivity)
    have power := Deep.power (K := K) (b i.1 + 3 * η)
    replace sec := sec.smul (θ' := Max.max θ q.depth) (by simpa using deep_iff_nnnorm_le_power.1 power)
    replace bound := (bound.weaken fun z k => by rw [bound_inner (inner_mono y ν0.le) pole k, ← pw_add]).shift (f := fun z => -η + (low z D + level z.base (β i.1)))
      (g := fun z => low z D + (b i.1 + level z.base (β i.1)) + 2 * η) power fun _ _ => by linarith
    refine ⟨_, ⟨sec.mono (by grind) le_sup_right, ((max _ (sec.mono subset_union_left le_sup_left)
      ((bound.onto subset_union_left).weaken fun z _ => negPower_anti (by linarith [abs_le.1 (big z.base)])) ((bound.onto fun _ h => .inl h.1).weaken fun z k => negPower_anti ?_)).onto
      subset_union_left).weaken fun z k => by simp [q.interior.divisorWeight_eq_powNeg_of_interior pole k]⟩, fun j => deep_iff_nnnorm_le_power.2 ((P.jets i j).le ((bound.onto fun _ k => .inr (.inr ((zone j).1 k.1))).weaken
      fun z k => by rw [low_eq_zero ((zone j).1 k.1).2 pole, height j z k.1, zero_add])), fun s h l => ?_⟩
    · linarith [collar i.1 z.base ⟨set_anti _ ν0.le (y.2.choose_spec.2 (.inl k.1)).1, fun h => k.2 (by simpa using set_anti _ l' h)⟩]
    have kill {j k} (n : j ≠ k) : p j * (P.block i k * P.total) = 0 := by rw [← (part j).2.2.1, mul_assoc, orth.mul n, mul_zero]
    refine le_trans (le_of_eq ?_) ((le_count (J := {j // (P.list i).rim j ∈ s i.1}) (p := (p ·)) (a := (P.jets i · |>.read S)) (c := P.part s i * P.read i S) (h := h - b i.1)
      (t := fun j => u i.1 ((P.list i).rim j) - b i.1) ⟨fun j => (part j).1, fun j k n => by dsimp only; rw [← (part k).2.1, ← mul_assoc, kill (Subtype.coe_ne_coe.2 n), zero_mul]⟩
      (fun j => sub_le_sub_right (l _ j.2) _) (fun j => ?_) fun j => fill j _ ?_).trans (add_le_add ?_ (by grw [Fintype.card_subtype_le]; field_simp; simp)))
    · rw [← (P.list i).sum_share, Finset.mul_sum, ← Finset.sum_subtype {j | (P.list i).rim j ∈ s i.1} (by simp) fun j => (p j).rank, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      have o (x) := ((le i.1 x).1.trans (le i.1 x).2).ne'
      unfold indicator; split
      exacts [mul_right_cancel₀ (by simp [Rim.volume, o]) (((part j).2.2.2.trans (by rw [P.rank, unit]; ring)).symm), by simp]
    · rw [part_read, Finset.mul_sum, Fintype.sum_eq_single j.1 fun k n => by
        unfold indicator; split; exacts [by dsimp only; rw [← (P.jets i k).mul_read, ← mul_assoc, kill n.symm, zero_mul], mul_zero _]]
      simp [j.2]
    · rw [bound_inner (inner_mono y ν0.le) pole (.inr (.inr (zone j).2.2)), low_eq_zero (zone j).2.2.2 pole, ← height j _ ((P.list i).point_mem j).2]; simp
    · simpa [mul_assoc] using (Deep.power_inv (b i.1 + 3 * η)).count_mul_right (P.part s i * (P.read i S * (Bop.power K (b i.1 + 3 * η)).1)) (θ := h - b i.1) (t := h + 3 * η)
  have w : P.Within W D 0 S := fun q => (H q).mono fun _ ⟨_, l, h⟩ => h.1.mono l
  have := limited (w.deep pole)
  refine ⟨S, w, fun s h => ?_⟩
  rw [lim, ← limitBoundedOperator_mul P.pow]
  refine ⟨fun l => deep_lim _ ((H (.nth 0)).mono fun i ⟨_, _, k⟩ => P.part_read .. ▸ .sum fun j _ => ?_), fun l v big => le_count_lim _ (by fun_prop) fun ε p =>
    (H (P.interior.ask 0 ε)).mono fun i ⟨_, e, k⟩ => ((mul_le_mul_of_nonneg_left (big i.1) P.unit_pos.le).trans (k.2.2 s h (l _))).trans (add_le_add_right e.2.2 _)⟩
  unfold indicator; split
  exacts [(k.2.1 j).mono (by linarith [l i.1 ((P.list i).rim j) ‹_›]), .zero]

end SteinbergForms.Filling.Stokes.FineListLimitData

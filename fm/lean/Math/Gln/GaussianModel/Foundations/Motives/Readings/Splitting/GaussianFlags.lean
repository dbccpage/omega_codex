import Gln.GaussianModel.Foundations.Motives.Readings.Splitting.Endomorphisms
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.TensorFactors

noncomputable section
namespace GaussianFoundations.Motives.Split
open Filter Topology MeasureTheory ProbabilityTheory GaussianFoundations.Flag Finsupp
variable {L L' : Lin} [World L] [World L'] {I : Type}

variable (L I) in
structure Gauss where
  q : (I →₀ ℝ) → L.SubspaceFlag
  neutral (c) : (q c).In (Neutral ·)
  additive : Flag.Additive q
  smul {a : ℝ} (c) : 0 ≤ a → q (a • c) = a • q c
  law (i) : (q (single i 1)).law = gaussianReal 0 1
  digit : Site → I
  on_q (c) : (q c).In (On (digit ⁻¹' c.support) ·)

theorem moments_of_law {y : L.SubspaceFlag} {v} (h : y.law = gaussianReal 0 v) : y.mean = 0 ∧ ‖y‖ ^ 2 = v := by
  refine ⟨by simp [mean, h], (Real.sq_sqrt (by positivity)).trans ?_⟩
  rw [h, ← variance_fun_id_gaussianReal (μ := 0), variance_eq_integral (by fun_prop)]; simp

theorem exists_line {y z : L.SubspaceFlag} (o : y + z = 0) (h : y.law = gaussianReal 0 1) : ∃ f : ℝ → L.SubspaceFlag, f 0 = 0 ∧ f 1 = y ∧ (∀ a, (f a).mean = 0) ∧
    (∀ a b, pair (f a) (f b) = a * b) ∧ ∀ P : Class L, y.In (P ·) → z.In (P ·) → ∀ a, (f a).In (P ·) := by
  obtain ⟨m, n⟩ := moments_of_law h
  have k {a : ℝ} (h : ¬0 ≤ a) : 0 ≤ -a := by linarith
  refine ⟨fun a => if 0 ≤ a then a • y else (-a) • z, by simp, by simp, fun a => ?_, fun a b => ?_, fun P p q a => ?_⟩ <;> dsimp only
  · split_ifs with h; simp [mean_smul _ h, m]; simp [mean_smul _ (k h), mean_opposite o, m]
  · split_ifs <;> rw [pair_smul_left _ _ (by linarith), pair_smul_right _ _ (by linarith)] <;>
      simp [Flag.pair_self, Flag.pair_comm z y, pair_opposite o, norm_opposite o, n]
  · split; exacts [p.smul (isLat_class P) _, q.smul (isLat_class P) _]

theorem exists_gauss {y z : ℕ → L.SubspaceFlag} (d : Site → ℕ) (o : ∀ i, y i + z i = 0) (h : ∀ i, (y i).law = gaussianReal 0 1) (ny : ∀ i, (y i).In (Neutral ·))
    (nz : ∀ i, (z i).In (Neutral ·)) (oy : ∀ i, (y i).In (On (d ⁻¹' {i}) ·)) (oz : ∀ i, (z i).In (On (d ⁻¹' {i}) ·)) :
    ∃ G : Gauss L ℕ, ∀ i, G.q (single i 1) = y i := by
  choose f zero one mean pair cls using fun i => exists_line (o i) (h i)
  obtain ⟨s, s₀, s₁⟩ : ∃ s : (ℕ →₀ ℝ) → ℕ → L.SubspaceFlag, (∀ c, s c 0 = 0) ∧ ∀ c n, s c (n + 1) = s c n + f n (c n) :=
    ⟨fun c => Nat.rec 0 fun n w => w + f n (c n), fun _ => rfl, fun _ _ => rfl⟩
  have mem (P : Class L) (k : P.Closed) (c : ℕ →₀ ℝ) n (h : ∀ i < n, (f i (c i)).In (P ·)) : (s c n).In (P ·) := by
    induction n with
    | zero => exact s₀ c ▸ (isLat_class P).zero
    | succ n ih => exact s₁ c n ▸ (ih (h · <| Nat.lt_succ_of_lt ·)).add (h n (by simp)) (isLat_class P) (k _)
  have lies {T : Set ℕ} {i} (m : i ∈ T) a : (f i a).In (On (d ⁻¹' T) ·) := fun t => On.mono (cls i _ (oy i) (oz i) a t) (by grind)
  have m c n : (s c n).mean = 0 := by induction n <;> simp [*]
  have p c c' n : (s c n).pair (s c' n) = ∑ i ∈ .range n, c i * c' i := by
    induction n with
    | zero => simp [s₀]
    | succ n ih =>
      have a c := mem _ (On.closed (d ⁻¹' Set.Iio n)) c n fun i l => lies (Set.mem_Iio.2 l) _
      have b := lies (Set.mem_singleton n)
      rw [s₁, s₁, (factors_on (T := d ⁻¹' {n}) (.preimage _ (by simp))).pair_add (a c) (b _) (a c') (b _)]
      simp [ih, pair, m, Finset.sum_range_succ]
  have ex (c : ℕ →₀ ℝ) : ∃ N, ∀ᶠ n in atTop, s c N = s c n ∧ c.support ⊆ .range n := by
    obtain ⟨N, l⟩ := c.support.exists_nat_subset_range
    refine ⟨N, (eventually_ge_atTop N).mono fun n k => ⟨?_, l.trans (by simpa)⟩⟩
    induction n, k using Nat.le_induction with
    | base => rfl
    | succ n k ih => simp [s₁, notMem_support_iff.1 (mt (@l n) (by simpa)), zero, ih]
  choose N ev using ex
  have lin := linear_of_pair (q := fun c => s c (N c)) (linearCombination ℝ lapply) fun c c' => by
    obtain ⟨n, ⟨a, l⟩, b, -⟩ := ((ev c).and (ev c')).exists
    simp [a, b, p, linearCombination_apply, sum_of_support_subset _ l]
  have e i : s (single i 1) (N (single i 1)) = y i := by
    have k n : s (single i 1) n = if i < n then y i else 0 := by
      induction n with
      | zero => simp [s₀]
      | succ n ih => rw [s₁, ih, single_apply]; split_ifs <;> first | omega | simp [*]
    obtain ⟨n, a, l⟩ := (ev (single i 1)).exists
    simp at l; simp [a, k, l]
  refine ⟨⟨_, fun c => mem _ closed_neutral c _ fun i _ => cls i _ (ny i) (nz i) _, lin.1, fun c p => lin.2 _ p c, fun i => by rw [e, h], d,
    fun c => mem _ (On.closed _) c _ fun i _ => ?_⟩, e⟩
  by_cases k : c i = 0; exacts [k ▸ zero i ▸ (isLat_class _).zero, lies (by simpa) _]

theorem exists_proj {A B : L.Sub Unit} (c : IsCompl A B) (a : Neutral A) (b : Neutral B) :
    ∃ e : End L, Neutral.HasMap e ∧ ∀ u v, e u = v ↔ v ∈ A ∧ u - v ∈ B := by
  have ex u : ∃ v ∈ A, u - v ∈ B := Lin.Sub.mem_sup_iff_sub.1 (c.sup_eq_top.ge (Lin.Sub.mem_top (x := u)))
  choose f h k using ex
  have e u v : f u = v ↔ v ∈ A ∧ u - v ∈ B := ⟨(· ▸ ⟨h u, k u⟩), fun m =>
    sub_eq_zero.1 (c.inf_eq_bot.le (Lin.Sub.mem_inf.2 ⟨sub_mem (h u) m.1, by simpa using sub_mem m.2 (k u)⟩))⟩
  let F : End L := ⟨f, A.comap .snd ⊓ B.comap (.fst - .snd), by simp [Lin.Sub.Rel, e]⟩
  refine ⟨F, ?_, e⟩
  rw [Class.HasMap, show F.graph = A.comap .snd ⊓ B.comap (.fst - .snd) from Lin.Sub.ext fun x => Lin.Map.mem_graph.trans ((e ..).trans (by simp))]
  in_class

namespace Gauss
variable (G : Gauss L I) (c c' : I →₀ ℝ) (s t : ℝ) {u v : Unit → L.M}

theorem law_single (i) (a : ℝ) : (G.q (single i a)).law = gaussianReal 0 (a ^ 2).toNNReal := by
  wlog p : 0 ≤ a generalizing a
  · rw [law_opposite (y := G.q (single i (-a))) (by simpa using G.additive.add_neg (single i (-a))), this _ (by linarith), gaussianReal_map_neg]; simp
  rw [← smul_single_one, G.smul _ p, Flag.smul_eq _ p, law_comp, G.law, gaussianReal_map_const_mul]
  congr 1; simp; ext; simp [sq_nonneg]

variable {c c'} in
theorem indep (d : Disjoint c.support c'.support) (s t) : GaussianFoundations.Indep (G.q c s) (G.q c' t) := On.indep (G.on_q c s) (G.on_q c' t) (.preimage _ (by simpa))

theorem law_q : (G.q c).law = gaussianReal 0 (c.sum fun _ a => a ^ 2).toNNReal := by
  induction c using Finsupp.induction with
  | zero => simpa using G.law_single (G.digit (Classical.arbitrary _)) 0
  | single_add i a c m z h =>
    have d : Disjoint (single i a).support c.support := by simpa [support_single _ z] using m
    rw [G.additive, law_add, joint_eq_prod fun s t => (G.indep d s t).rk_inf, h, law_single, sum_add_index_of_disjoint d, sum_single_index (by simp),
      Real.toNNReal_add (sq_nonneg _) (show 0 ≤ c.sum fun _ a => a ^ 2 from sum_nonneg' fun _ => sq_nonneg _)]
    exact gaussianReal_conv_gaussianReal.trans (by simp)

theorem norm_q : ‖G.q c‖ ^ 2 = c.sum fun _ a => a ^ 2 := (moments_of_law (G.law_q c)).2.trans (Real.coe_toNNReal _ (sum_nonneg' fun _ => sq_nonneg _))

theorem pair_q : pair (G.q c) (G.q c') = c.sum fun i a => a * c' i := by
  classical
  have := G.norm_q (c + c')
  rw [G.additive, Flag.norm_add_sq, norm_q, norm_q, sum_of_support_subset _ support_add _ (by simp),
    sum_of_support_subset c (Finset.subset_union_left (s₂ := c'.support)) _ (by simp),
    sum_of_support_subset c' (Finset.subset_union_right (s₁ := c.support)) _ (by simp)] at this
  rw [sum_of_support_subset c (Finset.subset_union_left (s₂ := c'.support)) _ (by simp)]
  simpa [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] using this

def map (φ : Ext L L') : Gauss L' I :=
  have e := Flag.Map.isEmb_ofEmb (ι := Unit) φ.toEmb
  ⟨fun c => (G.q c).map (.ofEmb φ.toEmb), fun c t => φ.neutral_iff.2 (G.neutral c t), fun c c' => by simp only [G.additive c c', e.map_add],
    fun c p => by simp [G.smul c p], fun i => (e.law _).trans (G.law i), G.digit, fun c t => φ.on_iff.2 (G.on_q c t)⟩

theorem exists_proj : ∃ e : End L, Neutral.HasMap e ∧ ∀ u v, e u = v ↔ v ∈ G.q c t ∧ u - v ∈ (G.q (-c)).above (-t) :=
  Split.exists_proj (isCompl_above (G.additive.add_neg c) t) (G.neutral c t) ((G.neutral _).above (closed_neutral _) _)

def proj : End L := (G.exists_proj c t).choose

theorem neutral_proj : Neutral.HasMap (G.proj c t) := (G.exists_proj c t).choose_spec.1
theorem proj_eq : G.proj c t u = v ↔ v ∈ G.q c t ∧ u - v ∈ (G.q (-c)).above (-t) := (G.exists_proj c t).choose_spec.2 ..
theorem proj_mem (u) : G.proj c t u ∈ G.q c t := ((G.proj_eq c t).1 rfl).1
theorem sub_mem (u) : u - G.proj c t u ∈ (G.q (-c)).above (-t) := ((G.proj_eq c t).1 rfl).2
theorem proj_fix (h : u ∈ G.q c t) : G.proj c t u = u := (G.proj_eq c t).2 ⟨h, by simp⟩
theorem proj_mul {a : End L} (h : ∀ u, a u ∈ G.q c t) : G.proj c t * a = a := Lin.Map.ext fun u => G.proj_fix c t (h u)

theorem proj_keeps (m : u ∈ G.q c' s) : G.proj c t u ∈ G.q c' s := by
  obtain ⟨v, a, b⟩ := Lin.Sub.mem_sup_iff_sub.1 ((split_of_pair (G.additive.add_neg c)
    (by simp [Flag.pair_comm _ (G.q c'), G.additive.pair_neg]) t s).le m)
  exact (G.proj_eq c t).2 ⟨a.2, b.2⟩ ▸ a.1

variable {c c'}

theorem mem_above {a : End L} (h : ∀ t, ∀ u ∈ G.q c t, a u ∈ G.q c' t) (m : u ∈ (G.q c).above t) : a u ∈ (G.q c').above t :=
  Lin.Map.mem_preimage.1 <| le_of_tendsto_of_tendsto' (tendsto_above ..) ((a.continuous_preimage.tendsto _).comp (tendsto_above ..))
    (fun t u m => Lin.Map.mem_preimage.2 (h t u m)) m

theorem commute_proj {a : End L} (h : ∀ t, ∀ u ∈ G.q c t, a u ∈ G.q c t) (h' : ∀ t, ∀ u ∈ G.q (-c) t, a u ∈ G.q (-c) t) : Commute (G.proj c t) a :=
  Lin.Map.ext fun u => (G.proj_eq c t).2 ⟨h t _ (G.proj_mem c t u), by simpa using G.mem_above _ h' (G.sub_mem c t u)⟩

end Gauss
end GaussianFoundations.Motives.Split

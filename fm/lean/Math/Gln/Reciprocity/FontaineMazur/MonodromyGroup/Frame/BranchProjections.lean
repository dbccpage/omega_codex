import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Frame.Steps
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Frame.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Product.MeanHeight

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

namespace Frame

open CatZeroCone EuclideanCone CompleteMetricLattice
open scoped RealInnerProductSpace NNReal

variable {Λ : DepthSpace} {G : Ground Λ} {F : ℝ → G.Sub} {I J I' J' : Set ℕ} {V W W' : G.Sub} {b : Bool} {s s' e e' : ℕ}

def span (F : ℝ → G.Sub) (I J : Set ℕ) : Set G.Sub :=
  {W | ∃ Φ : Word (ℕ × ℕ × ℝ), (∀ a ∈ Φ.letters, a.1 ∈ I ∧ a.2.1 ∈ J) ∧ Φ.eval (branchLetter (fun _ => F) id) = W}

theorem bot_mem : ⊥ ∈ span F I J := ⟨.bot, by simp, rfl⟩

theorem top_mem : ⊤ ∈ span F I J := ⟨.top, by simp, rfl⟩

theorem sup_mem : W ∈ span F I J → W' ∈ span F I J → W ⊔ W' ∈ span F I J :=
  fun ⟨Φ, h, e⟩ ⟨Ψ, k, f⟩ => ⟨.sup Φ Ψ, List.forall_mem_append.2 ⟨h, k⟩, congrArg₂ (· ⊔ ·) e f⟩

theorem inf_mem : W ∈ span F I J → W' ∈ span F I J → W ⊓ W' ∈ span F I J :=
  fun ⟨Φ, h, e⟩ ⟨Ψ, k, f⟩ => ⟨.inf Φ Ψ, List.forall_mem_append.2 ⟨h, k⟩, congrArg₂ (· ⊓ ·) e f⟩

theorem place_mem (hs : s ∈ I) (he : e ∈ J) (c : ℝ) : (place G s e).sub (F c) ∈ span F I J :=
  ⟨.var (s, e, c), List.forall_mem_singleton.2 ⟨hs, he⟩, rfl⟩

theorem span_mono (hI : I ⊆ I') (hJ : J ⊆ J') : span F I J ⊆ span F I' J' :=
  fun _ ⟨Φ, h, e⟩ => ⟨Φ, fun a ha => ⟨hI (h a ha).1, hJ (h a ha).2⟩, e⟩

theorem atLeast_mem {V : ℕ → G.Sub} {n : ℕ} (h : ∀ k < n, V k ∈ span F I J) (j : ℕ) : atLeast V n j ∈ span F I J :=
  atLeast_induction (p := (· ∈ span F I J)) bot_mem top_mem (fun _ _ => sup_mem) (fun _ _ => inf_mem) h j

theorem exists_bound : W ∈ span F I J → ∃ n, W ∈ span F univ (Iio n) := fun ⟨Φ, _, e⟩ =>
  (Φ.letters.map (·.2.1)).toFinset.exists_nat_subset_range.imp fun _ hn =>
    ⟨Φ, fun _ ha => ⟨trivial, Finset.mem_range.1 (hn (List.mem_toFinset.2 (List.mem_map_of_mem ha)))⟩, e⟩

theorem on_place {u : Set (ℕ ⊕ ℕ)} (hs : .inl s ∈ u) (he : .inr e ∈ u) (V : G.Sub) : G.IsSupportedOnFactors u ((place G s e).sub V) :=
  (Ground.embOn_copy₂ (G := G) _ hs he).sub V

theorem on_eval {α : Type*} {u : Set (ℕ ⊕ ℕ)} (Φ : Word α) {x : α → G.Sub} (h : ∀ a ∈ Φ.letters, G.IsSupportedOnFactors u (x a)) : G.IsSupportedOnFactors u (Φ.eval x) :=
  Φ.eval_induction (p := G.IsSupportedOnFactors u) Ground.on_bot Ground.on_top Ground.IsSupportedOnFactors.sup Ground.IsSupportedOnFactors.inf h

theorem on_of_mem (h : W ∈ span F I J) : G.IsSupportedOnFactors (Sum.inl '' I ∪ Sum.inr '' J) W := by
  obtain ⟨Φ, h, rfl⟩ := h
  exact on_eval Φ fun a ha => on_place (by simpa using (h a ha).1) (by simpa using (h a ha).2) _

theorem ext_parity {f g : ℕ ↪ ℕ} (even : ∀ n, f (2 * n) = g (2 * n)) (odd : ∀ n, f (2 * n + 1) = g (2 * n + 1)) : f = g := by
  ext n
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  exacts [even k, odd k]

def pair (b : Bool) (s s' : ℕ) (V : G.Sub) (e : ℕ) : G.Sub :=
  bif b then (place G s e).sub V ⊔ (place G s' e).sub V else (place G s e).sub V ⊓ (place G s' e).sub V

theorem pair_mem (hs : s ∈ I) (hs' : s' ∈ I) (he : e ∈ J) (c : ℝ) : pair b s s' (F c) e ∈ span F I J := by
  cases b
  exacts [inf_mem (place_mem hs he c) (place_mem hs' he c), sup_mem (place_mem hs he c) (place_mem hs' he c)]

theorem relabel_pair (b : Bool) (s s' : ℕ) (V : G.Sub) (e e' : ℕ) :
    (G.relabel (Equiv.swap (.inr e : ℕ ⊕ ℕ) (.inr e')).toEmbedding).sub (pair b s s' V e) = pair b s s' V e' := by
  have (s : ℕ) : (G.relabel (Equiv.swap (.inr e : ℕ ⊕ ℕ) (.inr e')).toEmbedding).sub ((place G s e).sub V) = (place G s e').sub V := by
    simp only [place, Ground.copy₂, Ground.relabel, Ground.rename_rename_sub]
    refine congrArg (fun f => (G.rename f).sub V) (ext_parity (fun n => ?_) fun n => ?_) <;> simp [Equiv.swap_apply_def]
  cases b <;> simp only [pair, cond, SupHomClass.map_sup, InfHomClass.map_inf, this]

theorem val_inf_pair (h : W ∈ span F I J) (he : e ∉ J) (he' : e' ∉ J) : val (W ⊓ pair b s s' V e) = val (W ⊓ pair b s s' V e') := by
  rw [← (G.relabel (Equiv.swap (.inr e : ℕ ⊕ ℕ) (.inr e')).toEmbedding).val_sub, InfHomClass.map_inf, relabel_pair, (on_of_mem h).relabel_eq]
  exact fun i hi => Equiv.swap_apply_of_ne_of_ne (by rintro rfl; simp [he] at hi) (by rintro rfl; simp [he'] at hi)

def mean (b : Bool) (s s' : ℕ) (V : G.Sub) : RealFiltration G.Sub :=
  G.proj (Sum.inl '' {s, s'} : Set (ℕ ⊕ ℕ)) (.indicator (pair b s s' V 0))

theorem mean_comm (b : Bool) (s s' : ℕ) (V : G.Sub) : mean b s s' V = mean b s' s V := by
  rw [mean, mean, pair, pair, Set.pair_comm, sup_comm, inf_comm]

theorem dist_mean_sq_le (b : Bool) (s s' : ℕ) (V : G.Sub) {j : ℕ → ℕ} (inj : j.Injective) {n : ℕ} (pos : 0 < n) :
    dist (runningMean (fun k => .indicator (pair b s s' V (j k))) n) (mean b s s' V) ^ 2 ≤ 1 / n := by
  refine Ground.dist_runningMean_proj_sq_le (s := (Sum.inl '' {s, s'} : Set (ℕ ⊕ ℕ))) (u := fun k => Sum.inl '' {s, s'} ∪ Sum.inr '' {j k}) pos
    (fun k _ a f hf => ?_) (fun k _ i lt => ?_) (fun k _ => ?_) fun k _ => ?_
  · rw [← Embedding.step_filt, Embedding.filt_indicator,
      on_of_mem (pair_mem (F := fun _ => V) (b := b) (mem_insert s {s'}) (mem_insert_of_mem s (mem_singleton s')) (mem_singleton (j k)) 0) f hf]
  · rintro x ⟨h | ⟨_, rfl, rfl⟩, h'⟩
    · exact h
    · simp [inj.eq_iff, lt.ne] at h'
  · rw [← relabel_pair b s s' V 0, ← Embedding.filt_indicator]
    exact Ground.proj_relabel (by rintro _ ⟨i, -, rfl⟩; simp [Equiv.swap_apply_def]) _
  · rw [norm_indicator_sq]; exact (val_mono le_top).trans G.dim_eq.le

theorem tendsto_mean (b : Bool) (s s' : ℕ) (V : G.Sub) {j : ℕ → ℕ} (inj : j.Injective) :
    Tendsto (runningMean fun k => .indicator (pair b s s' V (j k))) atTop (𝓝 (mean b s s' V)) := by
  have := (squeeze_zero' (.of_forall fun _ => sq_nonneg _) ((eventually_gt_atTop 0).mono fun _ => dist_mean_sq_le b s s' V inj)
    tendsto_one_div_atTop_nhds_zero_nat).sqrt
  exact tendsto_iff_dist_tendsto_zero.2 (by simpa only [sqrt_sq dist_nonneg, sqrt_zero] using this)

theorem step_mean_mem (hs : s ∈ I) (hs' : s' ∈ I) (hJ : J.Infinite) (c t : ℝ) : (mean b s s' (F c)).step t ∈ closure (span F I J) :=
  step_mem_closure (tendsto_mean b s s' (F c) (Subtype.val_injective.comp hJ.natEmbedding.injective))
    ((eventually_gt_atTop 0).mono fun n pos a => by
      rw [step_runningMean_indicator _ pos]; exact atLeast_mem (fun k _ => pair_mem hs hs' (Subtype.prop _) c) _) t

theorem supClosed_closure : SupClosed (closure (span F I J)) := fun _ h _ k =>
  map_mem_closure₂ (f := (· ⊔ ·)) continuous_sup h k fun _ h _ k => sup_mem h k

theorem infClosed_closure : InfClosed (closure (span F I J)) := fun _ h _ k =>
  map_mem_closure₂ (f := (· ⊓ ·)) continuous_inf h k fun _ h _ k => inf_mem h k

structure IsRandom (P : PrimeDepths Λ) (𝓠 : Filter ℕ) (F : ℝ → G.Sub) : Prop where
  thick : IsThick 𝓠
  algebraic : Algebraic P ⊤ 𝓠 F
  indep : ∀ (o : ℕ) (I J : Set ℕ), ∀ W ∈ span F (insert o I) J, ∀ W' ∈ span F (insert o Iᶜ) Jᶜ, val (W ⊓ W') = val W * val W'
  distributes : ∀ {s s'}, s ≠ s' → ∀ e c, ∀ W ∈ span F univ {e}ᶜ, val (W ⊓ pair true s s' (F c) e) + val (W ⊓ pair false s s' (F c) e) ≤
    val (W ⊓ (place G s e).sub (F c)) + val (W ⊓ (place G s' e).sub (F c))
  near : ∀ r > (0 : ℝ), ∃ q > (0 : ℝ), ∀ᶠ n : ℕ in atTop, q ≤ val (atLeast (pair false 0 1 (F 0)) n ⌈(val (F 0) - r) * n⌉₊)

end Frame

end FontaineMazurTheory.Monodromy

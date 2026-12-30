import Gln.Motives.AbelianVarieties.Shtukas.Theta.CountingSections
import Gln.Motives.AbelianVarieties.Shtukas.Chart.ReadingFlags
import Gln.Motives.AbelianVarieties.Shtukas.Chart.Grading
open scoped FiniteCoverTheory.Flags

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace ShtukaTheory.Theta.UpperProof
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology Finset

section
variable {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] {n : ℕ} {A : ℕ → L} {X X' Y Y' : L}

def grGap (n : ℕ) (A : ℕ → L) (X Y : L) : ℝ := ∑ k ∈ range n, GaussianFoundations.exc (X ⊓ A (k + 1) ⊔ A k) (Y ⊓ A (k + 1) ⊔ A k)

theorem grGap_mono (h : X ≤ X') (k : Y' ≤ Y) : grGap n A X Y ≤ grGap n A X' Y' :=
  sum_le_sum fun _ _ => GaussianFoundations.excess_mono₃ (by gcongr) (by gcongr)

theorem grGap_of_le (h : X ≤ Y) : grGap n A X Y = 0 := sum_eq_zero fun _ _ => FiniteCoverTheory.Flags.exc_eq_zero_of_le (by gcongr)

theorem mul_gradedGap_le_gradedFlagDist (y z : GaussianFoundations.Flag L) {lo hi s t : ℝ} (a : lo ≤ s) (b : s ≤ t) (c : t ≤ hi) :
    (t - s) * grGap (L := L) n A (y t) (z s) ≤ gradedFlagDist n A (clip y lo hi) (clip z lo hi) := by
  rw [Chart.grD1_eq_sum_pieceGap, grGap, mul_sum]
  refine le_add_of_le_of_nonneg (sum_le_sum fun k _ => ?_) (sum_nonneg fun _ _ => Chart.pieceGap_nonneg ..)
  set g := GaussianFoundations.exc (α := L) (y t ⊓ A (k + 1) ⊔ A k) (z s ⊓ A (k + 1) ⊔ A k)
  have i : Integrable ((Set.Ioc s t).indicator fun _ => g) :=
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
  refine le_of_eq_of_le (by simp [b]) (integral_mono i (Chart.integrable_piece ..) fun u => ?_)
  by_cases h : u ∈ Set.Ioc s t
  · simp only [Set.indicator_of_mem h, clip_apply_eq_ite, (a.trans_lt h.1).not_ge, h.2.trans c, ↓reduceIte]
    exact GaussianFoundations.excess_mono₃ (sup_le_sup_right (inf_le_inf_right _ (y.antitone h.2)) _)
      (sup_le_sup_right (inf_le_inf_right _ (z.antitone h.1.le)) _)
  · simp [h, GaussianFoundations.exc_nonneg]

end

variable (W : HeightedPlaceSystem) {Ω κ : Type} [Finite Ω] [Nonempty Ω] [Fintype κ] (q : κ → Setoid Ω)

structure Events where
  ev : Set (κ → ℝ) → W.L Ω
  chart : IsChart q
  len_eq {A} : MeasurableSet A → GaussianFoundations.rk (ev A) = (gauss q).real A
  union {A B} : MeasurableSet A → MeasurableSet B → ev (A ∪ B) = ev A ⊔ ev B
  inter {A B} : MeasurableSet A → MeasurableSet B → ev (A ∩ B) = ev A ⊓ ev B
  cut_eq (c t) : (W.chart q c) t = ev {g | t ≤ c ⬝ᵥ g}

variable {q} in
theorem exists_events (h : IsChart q) : Nonempty (Events W q) :=
  let ⟨ev, l, hom, e⟩ := W.events h
  ⟨ev, h, l _, fun a b => (hom _ _ a b).1, fun a b => (hom _ _ a b).2, e⟩

@[fun_prop] theorem measurable_dot (c : κ → ℝ) : Measurable fun g : κ → ℝ => c ⬝ᵥ g := by unfold dotProduct; fun_prop

theorem measurable_half (c : κ → ℝ) (t : ℝ) : MeasurableSet {g : κ → ℝ | t ≤ c ⬝ᵥ g} :=
  measurableSet_le measurable_const (measurable_dot c)

namespace Events
variable {W q} (E : Events W q) {A B : Set (κ → ℝ)}

theorem mono (a : MeasurableSet A) (b : MeasurableSet B) (h : A ⊆ B) : E.ev A ≤ E.ev B :=
  inf_eq_left.1 (by rw [← E.inter a b, Set.inter_eq_left.2 h])

@[simp] theorem empty : E.ev ∅ = ⊥ :=
  (bot_le.eq_of_not_lt fun h => (GaussianFoundations.rk_strictMono h).ne (by simp [E.len_eq])).symm

@[simp] theorem univ : E.ev .univ = ⊤ := le_top.eq_of_not_lt fun h => (GaussianFoundations.rk_strictMono h).ne (by simp [E.len_eq, W.total_eq])

structure Nice (A : Set (κ → ℝ)) : Prop where
  meas : MeasurableSet A
  ht : W.ht (E.ev A) = 0
  ht' : W.ht (E.ev Aᶜ) = 0

variable {E}

theorem Nice.compl (h : E.Nice A) : E.Nice Aᶜ := ⟨h.1.compl, h.3, by simpa using h.2⟩

theorem Nice.neutral (a : E.Nice A) (b : E.Nice B) : W.ht (E.ev (A ∩ B)) = 0 ∧ W.ht (E.ev (A ∪ B)) = 0 := by
  simpa [E.inter a.1 b.1, E.union a.1 b.1, a.2, b.2] using W.ht_submod (E.ev A) (E.ev B)

theorem Nice.inter (a : E.Nice A) (b : E.Nice B) : E.Nice (A ∩ B) :=
  ⟨a.1.inter b.1, (a.neutral b).1, Set.compl_inter A B ▸ (a.compl.neutral b.compl).2⟩

theorem Nice.union (a : E.Nice A) (b : E.Nice B) : E.Nice (A ∪ B) := by simpa [Set.compl_inter] using (a.compl.inter b.compl).compl

variable (E)

theorem nice_const (p : Prop) : E.Nice {_g | p} := by
  by_cases h : p <;> constructor <;> simp [h, W.ht_bot, W.ht_top]

theorem nice_all {α : Type} (s : Finset α) {p : α → (κ → ℝ) → Prop} (h : ∀ a, E.Nice {g | p a g}) : E.Nice {g | ∀ a ∈ s, p a g} := by
  classical
  induction s using Finset.induction with
  | empty => simpa using E.nice_const True
  | insert a s _ ih => simpa only [forall_mem_insert, Set.ofPred_and] using (h a).inter ih

theorem nice_half (c : κ → ℝ) (t : ℝ) : E.Nice {g | t ≤ c ⬝ᵥ g} := by
  have z (c t) : W.ht (E.ev {g | t ≤ c ⬝ᵥ g}) = 0 := by rw [← E.cut_eq]; exact W.ht_chart c t E.chart
  have m := (measurable_half c t).compl
  refine ⟨measurable_half c t, z c t, ?_⟩
  let S (n : ℕ) := {g : κ → ℝ | 1 / (n + 1) - t ≤ -c ⬝ᵥ g}
  have mono : Monotone S := fun a b h g k => le_trans (α := ℝ) (by gcongr) k
  have un : ⋃ n, S n = {g | t ≤ c ⬝ᵥ g}ᶜ := by
    ext g
    simp only [S, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_compl_iff, not_le, neg_dotProduct]
    exact ⟨fun ⟨n, h⟩ => by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)],
      fun h => (exists_nat_one_div_lt (sub_pos.2 h)).imp fun _ k => by linarith⟩
  have lim := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop (μ := gauss q) mono)
  suffices t : Tendsto (fun n => E.ev (S n)) atTop (𝓝 (E.ev {g | t ≤ c ⬝ᵥ g}ᶜ)) by
    have := ((W.height_lowerSemicontinuous Ω).isClosed_preimage 0).mem_of_tendsto t (.of_forall fun n => (z _ _).le)
    exact nonpos_iff_eq_zero.1 this
  rw [tendsto_iff_dist_tendsto_zero]
  rw [un] at lim
  refine (sub_self ((gauss q).real _) ▸ lim.const_sub _).congr fun n => ?_
  rw [GaussianFoundations.dist_of_le (E.mono (measurable_half _ _) m (un ▸ Set.subset_iUnion S n)), E.len_eq m, E.len_eq (measurable_half _ _)]
  rfl

structure Chain (n : ℕ) (C : ℕ → Set (κ → ℝ)) : Prop where
  mono : Monotone C
  nice (k) : E.Nice (C k)
  zero : C 0 = ∅
  top : C n = .univ

variable {E} {n : ℕ} {C : ℕ → Set (κ → ℝ)} (ω : W.Place) (Δ : ℝ)

theorem Nice.red_inf (a : E.Nice A) (b : E.Nice B) :
    (W.red ω Δ).sub (E.ev A) ⊓ (W.red ω Δ).sub (E.ev B) = (W.red ω Δ).sub (E.ev (A ∩ B)) := by
  rw [E.inter a.1 b.1]
  refine (((W.red ω Δ).subFlagMap₂.inf_le (E.ev A) (E.ev B)).eq_of_not_lt fun h => (GaussianFoundations.rk_strictMono h).ne ?_).symm
  exact ((W.red ω Δ).len_sub (E.ev A ⊓ E.ev B)).trans (W.meet_neutral ω Δ a.2 b.2).symm

theorem Nice.red_sup (a : E.Nice A) (b : E.Nice B) :
    (W.red ω Δ).sub (E.ev A) ⊔ (W.red ω Δ).sub (E.ev B) ≤ (W.red ω Δ).sub (E.ev (A ∪ B)) := by
  rw [E.union a.1 b.1]; exact (W.red ω Δ).subFlagMap₂.le_sup (E.ev A) (E.ev B)

namespace Chain
variable (h : E.Chain n C)
include h

theorem diff (k) : E.Nice (C (k + 1) \ C k) := (h.nice _).inter (h.nice _).compl

theorem sup_eq (k) : (range k).sup (fun k => E.ev (C (k + 1) \ C k)) = E.ev (C k) := by
  induction k with
  | zero => simp [h.zero]
  | succ k ih =>
    rw [range_add_one, sup_insert, ih, ← E.union (h.diff k).1 (h.nice k).1]
    exact congrArg _ (sdiff_sup_cancel (h.mono k.le_succ))

theorem splits : Splits W n fun k => E.ev (C (k + 1) \ C k) := by
  refine ⟨fun k _ => (h.diff k).2, by rw [h.sup_eq, h.top, E.univ], ?_⟩
  rw [sum_congr rfl fun k _ => (E.len_eq (h.diff k).1).trans (measureReal_sdiff (h.mono k.le_succ) (h.nice k).1),
    sum_range_sub fun k => (gauss q).real (C k)]
  simp [h.zero, h.top]

theorem gap_graded (a : E.Nice A) (P : W.L Ω) (k) :
    GaussianFoundations.exc ((graded W (fun k => E.ev (C (k + 1) \ C k)) (.var P) k).eval (W.red ω Δ).sub) ((W.red ω Δ).sub (E.ev A)) ≤
      grGap k (fun k => (W.red ω Δ).sub (E.ev (C k))) ((W.red ω Δ).sub P) ((W.red ω Δ).sub (E.ev A)) := by
  have mono : Monotone ((W.red ω Δ).sub (Ω := Ω)) := ((W.red ω Δ).subFlagMap₂ (Ω := Ω)).monotone
  induction k with
  | zero => exact (FiniteCoverTheory.Flags.exc_eq_zero_of_le (mono bot_le)).le
  | succ k ih =>
    simp only [graded, Formula.eval, h.sup_eq]
    rw [grGap, sum_range_succ]
    refine (FiniteCoverTheory.Flags.excess_anti_right _ (sup_idem _).le).trans ((GaussianFoundations.excess_sup_sup ..).trans (add_le_add ih ?_))
    refine (FiniteCoverTheory.Flags.excess_anti_right _ ?_).trans (GaussianFoundations.excess_inf_right_le ..)
    have b := a.inter (h.nice (k + 1))
    rw [a.red_inf ω Δ (h.nice _)]
    refine (inf_le_inf_right _ (b.red_sup ω Δ (h.nice k))).trans ?_
    rw [(b.union (h.nice k)).red_inf ω Δ (h.diff k)]
    exact mono (E.mono ((b.union (h.nice k)).inter (h.diff k)).1 a.1 fun g p => (p.1.resolve_right p.2.2).1)

end Chain

variable {ω Δ} {α : Type} [Fintype α] (K : Counts W α Ω) {G : Germs α} {g : Grid} {f : α → (κ → ℝ) → ℝ} {Φ : (κ → ℝ) → ℝ}
  (pos : 0 < Δ) (ok : g.HasPositiveParameters) (reg : G.Regular (W.pri ω)) (le : ∀ a x, f a x ≤ g.m) (nice : ∀ a (j : ℕ), E.Nice {x | f a x ≤ j})
  (int : Integrable Φ (gauss q)) (bound : ∀ x, max (G.D * g.κ - g.η * ∑ a, f a x) 0 ≤ Φ x)
include pos ok reg le nice int bound

theorem loc_events : K.loc ω Δ G g (fun a j => .var (E.ev {x | f a x ≤ j})) ≤ ∫ x, Φ x ∂gauss q := by
  classical
  obtain ⟨enc, inj⟩ := exists_injective_nat (α → ℕ)
  let code (x : κ → ℝ) := enc fun a => ⌈f a x⌉₊
  let o (a : α) (k : ℕ) := min (Function.invFun enc k a) g.m
  have ho (a x) : o a (code x) = ⌈f a x⌉₊ := by simp [o, code, Function.leftInverse_invFun inj _, le]
  obtain ⟨n, hn⟩ : ∃ n, ∀ x, code x < n := ⟨(Iic fun _ : α => g.m).sup enc + 1, fun x =>
    Nat.lt_succ_of_le (le_sup (f := enc) (b := fun a => ⌈f a x⌉₊) (mem_Iic.2 fun a => Nat.ceil_le.2 (le a x)))⟩
  have fib (k) : E.Nice {x | code x = k} := by
    by_cases h : ∃ v, enc v = k
    · obtain ⟨v, rfl⟩ := h
      convert E.nice_all .univ (p := fun a x => f a x ≤ v a ∧ ∀ j ∈ range (v a), ¬f a x ≤ j) fun a =>
        (nice a (v a)).inter (E.nice_all (range (v a)) fun j => (nice a j).compl) using 1
      ext x
      simp only [code, inj.eq_iff, funext_iff, Set.mem_ofPred_eq, mem_univ, true_imp_iff, mem_range, ← Nat.ceil_le]
      exact forall_congr' fun a => ⟨fun e => by simp [e], fun e => e.1.eq_of_not_lt fun k => e.2 _ k le_rfl⟩
    · convert E.nice_const False using 1
      ext x; exact iff_false_intro fun e => h ⟨_, e⟩
  have pre (s : Finset ℕ) : E.Nice {x | code x ∈ s} ∧ (s.sup fun k => E.ev {x | code x = k}) = E.ev {x | code x ∈ s} := by
    induction s using Finset.induction with
    | empty => simpa using E.nice_const False
    | insert a s _ ih =>
      simp only [mem_insert, Set.ofPred_or, sup_insert, ih.2]
      exact ⟨(fib a).union ih.1, (E.union (fib a).1 ih.1.1).symm⟩
  have ch : E.Chain n fun k => {x | code x < k} :=
    ⟨fun a b h x k => lt_of_lt_of_le k h, fun k => by simpa using (pre (range k)).1, by simp, by simp [hn]⟩
  have e (k) : {x | code x < k + 1} \ {x | code x < k} = {x | code x = k} := by ext; simp; omega
  have := K.loc_split (ω := ω) (Δ := Δ) o pos ok ch.splits reg fun _ _ => min_le_right _ _
  simp only [e, (pre _).2, mem_filter, mem_range, hn, true_and, ho, Nat.ceil_le] at this
  refine this.trans ?_
  let T (k : ℕ) := Set.indicator {x | code x = k} fun _ => max (G.D * g.κ - g.η * ∑ a, (o a k : ℝ)) 0
  have i (k) (_ : k ∈ range n) : Integrable (T k) (gauss q) := (integrable_const _).indicator (fib k).1
  refine le_of_eq_of_le ?_ (integral_mono (integrable_finsetSum _ i) int fun x => le_trans ?_ (bound x))
  · rw [integral_finsetSum _ i]
    exact sum_congr rfl fun k _ => by rw [integral_indicator_const _ (fib k).1, E.len_eq (fib k).1]; rfl
  · simp only [T, Set.indicator_apply, Set.mem_ofPred_eq, sum_ite_eq, mem_range, hn, ↓reduceIte, ho]
    have := ok.2
    gcongr with a; exact Nat.le_ceil _

theorem Chain.loc_le (h : E.Chain n C) {P : α → ℕ → W.L Ω} {δ : ℝ}
    (close : ∀ a (j : ℕ), grGap n (fun k => (W.red ω Δ).sub (E.ev (C k))) ((W.red ω Δ).sub (P a j))
      ((W.red ω Δ).sub (E.ev {x | f a x ≤ j})) ≤ δ) :
    K.loc ω Δ G g (fun a j => .var (P a j)) ≤ (∫ x, Φ x ∂gauss q) + g.η * (Fintype.card α * (g.m * δ)) := by
  refine (K.loc_graded _ pos ok h.splits).trans ((K.loc_le _ _ pos ok).trans
    (add_le_add (loc_events K pos ok reg le nice int bound) (mul_le_mul_of_nonneg_left ?_ ok.2.le)))
  exact (sum_le_sum fun a _ => sum_le_sum fun j _ => (GaussianFoundations.excess_eq_rank_sub_rank_inf₂ _ _).ge.trans ((h.gap_graded ω Δ (nice a j) _ n).trans (close a j))).trans (by simp)

end Events
end ShtukaTheory.Theta.UpperProof

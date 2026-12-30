import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.LeafAxioms
import Gln.GaussianModel.SteinbergForms.Cycles.Flatness.LeafCube

noncomputable section
namespace SteinbergForms.Cycle.Split
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset
open Flat (delta stems widths)
open Minors.Modules (Plain Cuts factors)
seal Finset.inf Finset.sup

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P I J : Type} [MulAction G P] [Fintype I] [DecidableEq I] {ε η : ℝ} {s t : Finset I}
  {S : Variety Ω G P} [S.Smooth] {F : S.Ground} {L : Leaves Ω G P I (Fin 2)} {M : Tuple Ω G P (Fin 2)}
set_option linter.unusedSectionVars false

theorem Regular.abs_sub_le {A B : Finset I → Ω.Sub Unit} {f : Finset I → ℝ} (h : Regular A B ε) (a : ∀ s t, s ⊆ t → A s ≤ A t ⊔ B t) (b : Monotone B) {w}
    (k : ∀ s, |exc (A s) (B s) - f s * w| ≤ ε) (l : t ⊆ s) : |exc (A s) (cut A B s t) - delta f s t * w| ≤ (2 * 2 ^ #t - 1) * ε := by
  induction t using Finset.induction generalizing s with
  | empty => norm_num [cut, k]
  | insert c t n ih =>
    rw [insert_subset_iff] at l
    have sub := subset_erase.2 ⟨l.2, n⟩
    have eq := excess_cut_insert (t := t) a b (notMem_erase c s)
    rw [insert_erase l.1] at eq
    rw [eq, Flat.delta_insert _ n, card_insert_of_notMem n, pow_succ, abs_le]
    have x := abs_le.1 (ih l.2); have y := abs_le.1 (ih sub)
    constructor <;> linarith [show defect .. ≤ _ from h _ t c sub (notMem_erase c s), show 0 ≤ defect A B (s.erase c) t c from exc_nonneg ..]

theorem abs_delta_le (u : Finset J) {a : J → ℝ} {h C : ℝ} (p : 0 ≤ h) (q : h ≤ 1) (c : ∀ j, |a j| ≤ C) (l : t ⊆ s) :
    |delta (fun s => ∏ j ∈ u, (a j + ∑ _ ∈ s, h)) s t| ≤ (C + 2 * Fintype.card I) ^ #u * h ^ #t := by
  induction u using cons_induction generalizing s t with
  | empty =>
    obtain rfl | n := t.eq_empty_or_nonempty; · simp
    have := Flat.delta_prod ∅ 1 a 0 l n.card_pos
    simp only [prod_empty, mul_one] at this; simp [this, p]
  | cons j u n ih =>
    have := (abs_nonneg _).trans (c j)
    simp only [prod_cons]
    grw [Flat.delta_mul _ _ _ l, abs_add_le, abs_mul, abs_add_le, c, ih l, abs_sum_le_sum_abs (s := t), sum_le_card_nsmul t _ ((C + 2 * Fintype.card I) ^ #u * h ^ #t)
      fun i m => by grw [abs_mul, ih (erase_subset_erase i l), abs_of_nonneg p, ← card_erase_add_one m]; exact le_of_eq (by ring),
      abs_of_nonneg (by positivity), sum_le_card_nsmul s _ 1 fun _ _ => q, nsmul_eq_mul, nsmul_eq_mul, s.card_le_univ]
    nth_grw 2 [t.card_le_univ]
    exact le_of_eq (by rw [card_cons]; ring)

variable (o : L.Off F M.sites)
include o

theorem inf_diagonal (s : Finset I) (γ α) : s.inf L.space ⊓ M.space ⊓ ((M.frame 0).D (M.frame 1) γ ⊔ s.sup (L.thinLeafRelation M.frame α)) =
    s.inf L.space ⊓ (M.frame 0).D (M.frame 1) γ ⊔ s.inf L.space ⊓ M.space ⊓ s.sup (L.thinLeafRelation M.frame α) := by
  let A := M.sum ⟨L.frame.uncurry, o.apart⟩ (Set.disjoint_iUnion_right.2 fun _ => o.off ..)
  have d (a b ψ) : Plain (factors A) ((A.frame a).D (A.frame b) ψ) := .D (.inl ⟨a, rfl⟩) (.inl ⟨b, rfl⟩) ψ
  have cuts : Cuts (factors A) (s.inf L.space ⊓ M.space) := .inf (.finsetInf fun i _ => .finsetInf fun c _ => .frame (factors A) (.inr (i, c)))
    (.finsetInf fun v _ => .frame (factors A) (.inl v))
  have e : _ ⊓ ((M.frame 0).D (M.frame 1) γ ⊔ s.sup (L.thinLeafRelation M.frame α)) = _ ⊓ (M.frame 0).D (M.frame 1) γ ⊔ _ := (cuts (d (.inl 0) (.inl 1) γ)).2
    (Y := s.sup (L.thinLeafRelation M.frame α)) (.finsetSup fun i _ => .finsetSup fun c _ => d (.inl _) (.inr (i, c)) _)
  rw [e, inf_assoc, inf_eq_right (a := M.space) |>.2 (Finset.le_inf (by simp [Fin.forall_fin_two]))]

theorem tendsto_diagonal {γ : Cell G} (f : ∀ k, S.Fits (M.frame k) γ) (s : Finset I) :
    letI w := widths L M id s; ∃ c ∈ Set.Icc (G.vol (w 0 + w 1 - S.bound • γ.peak) * γ.area) (G.vol (w 0 + w 1 + S.bound • γ.peak) * γ.area),
      Tendsto (fun α => exc (s.inf L.space ⊓ (M.frame 0).D (M.frame 1) γ) (s.sup (L.thinLeafRelation M.frame α)) / (M.unit * s.prod (L.jets α))) (stems G I (Fin 2))
        (𝓝 (∏ k, G.vol (w k) - c)) := by
  obtain ⟨N, n⟩ := Minors.Modules.exists_fresh S Set.countable_empty (w := widths L M id s) fun _ =>
    (Frame.width_pos _).add (sum_nonneg fun _ _ => sum_nonneg fun _ _ => (Frame.width_pos _).le)
  have g (k) := (f k).of_width_le (n.mem k) (n.width k ▸ le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => (Frame.width_pos _).le))
  have lim {X} (h) := Flat.tendsto_leaves (J := Unit) (X := fun _ => X) ⟨fun i k => F.subset (o.mem i k), by simpa using o.off, o.apart, o.nonempty,
    fun i => (o.range i).imp_left fun _ => trivial⟩ (f · |>.mem) Set.countable_empty (by simp) n {()} (fun _ => h) (Class.top _)
  have key := (lim (.const (Class.bot _))).sub (lim (.inner (v := Sum.inl (0 : Fin 2)) (u := Sum.inl (1 : Fin 2)) (by simp) (by simp) (by simp)
    (small_of (f 0).small) (by exact (f 0).wide) (by exact (f 1).wide)))
  simp only [top_inf_eq, inf_singleton, bot_sup_eq, excess_bot₂, N.rk_space, mul_div_cancel_left₀ _ N.unit_pos.ne', n.width, Function.comp_def, Sum.elim_inl, id] at key
  refine ⟨_, ⟨(le_div_iff₀ N.unit_pos).2 ?_, (div_le_iff₀ N.unit_pos).2 ?_⟩, key.congr fun α => ?_⟩
  · simpa [n.width, Tuple.space, Tuple.unit, Fin.univ_succ, mul_comm, mul_left_comm, mul_assoc] using S.le_excess_diagonal₂ (g 0) (g 1) (N.disjoint zero_ne_one)
  · simpa [n.width, Tuple.space, Tuple.unit, Fin.univ_succ, mul_comm, mul_left_comm, mul_assoc] using S.excess_diagonal_le₃ (g 0) (g 1) (N.disjoint zero_ne_one)
  rw [← sub_div, ← excess_inf_eq_sub₃ le_sup_right]
  refine congrArg (· / _) ((congrArg (exc · _) (inf_diagonal o s γ α)).trans ?_)
  simp [exc, sup_assoc]

theorem delta_fan [DecidableEq J] [Fintype J] (e : J ↪ I) (m : ∀ j, L.marks (e j) = {0}) {s : Finset J} (c : 2 * G.m < #s) :
    delta (fun s => ∏ k, G.vol (widths L M id (s.map e) k)) s s = 0 := by
  refine .trans (congrArg (delta · s s) (funext fun s => ?_)) (Flat.delta_prod (univ : Finset (Fin 2 × Fin G.m)) (G.vol (M.frame 1).width) ((M.frame 0).width ·.1)
    (fun a j => (L.frame (e j) 0).width a.1) subset_rfl (by simpa))
  simp [widths, m, filter_singleton, DimGroup.vol, Fintype.prod_prod_type]; ring

omit o in
variable (F) in
theorem eventually_drift (w : Fin 2 → Width) {v : ℝ} (pv : 0 ≤ v) (β : Cell G) (pos : 0 < η) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
    ∀ {I : Type} [Fintype I] [DecidableEq I] {L : Leaves Ω G P I (Fin 2)} {M : Tuple Ω G P (Fin 2)} (e : Option (Fin (2 * G.m)) ↪ I) (γ : Finset _ → Cell G),
      L.Off F M.sites → (∀ k, S.Fits (M.frame k) (t • β) ∧ ∀ a, (M.frame k).width a = w k a - 2 * G.m * (t * v)) →
      (∀ i, L.marks (e i) = univ ∧ ∀ k a, (L.frame (e i) k).width a = t * v) → (∀ s, γ s ≤ t • β ∧ γ (s.erase none) = γ s) →
        ∃ f, delta f univ univ ≤ η * t ^ (2 * G.m) ∧ ∀ s, Tendsto (fun α => exc ((s.map e).inf L.space ⊓ (M.frame 0).D (M.frame 1) (γ s))
          ((s.map e).sup (L.thinLeafRelation M.frame α)) / (M.unit * (s.map e).prod (L.jets α))) (stems G I (Fin 2)) (𝓝 (f s)) := by
  obtain ⟨δ, pd, small⟩ := exists_pos_mul_lt (half_pos pos) (2 ^ (2 * G.m + 1) * β.area)
  obtain ⟨r, pr, near⟩ := Metric.continuous_iff.1 G.continuous_vol (w 0 + w 1) δ pd
  have zero (c : ℝ) {r} (p : 0 < r) : ∀ᶠ t in 𝓝[>] 0, t * c < r := nhdsWithin_le_nhds ((Continuous.tendsto' (by fun_prop) 0 0 (zero_mul c)).eventually_lt_const p)
  filter_upwards [self_mem_nhdsWithin, zero v one_pos, zero (2 * G.m * v) one_pos, zero (2 * (2 * G.m + 1) * v + S.bound * ‖β.peak‖) pr,
    zero ((‖w‖ + 1 + 2 * (2 * G.m + 1)) ^ (2 * (2 * G.m)) * v ^ (2 * G.m + 1)) (half_pos pos)] with t (pt : 0 < t) t₁ t₂ t₃ t₄ I _ _ L M e γ o m l g
  have eq (s : Finset _) (k a) : widths L M id (s.map e) k a = w k a - 2 * G.m * (t * v) + ∑ _ ∈ s, t * v := by simp [widths, m, l, filter_eq']
  choose c mem lim using fun s => tendsto_diagonal o (fun k => (m k).1.mono (g s).1) (s.map e)
  refine ⟨_, ?_, lim⟩
  have tv := mul_nonneg pt.le pv
  have close (s) : |c s - G.vol (w 0 + w 1) * (γ s).area| ≤ δ * (t ^ (2 * G.m) * β.area) := by
    have key (x : ℝ) (b : |x| = S.bound) := abs_lt.1 <| near (widths L M id (s.map e) 0 + widths L M id (s.map e) 1 + x • (γ s).peak) <| (dist_pi_lt_iff pr).2 fun a => by
      have : |x * (γ s).peak a| ≤ S.bound * (t * ‖β.peak‖) := by
        have := S.bound_pos
        grw [abs_mul, b, abs_of_nonneg (Cell.peak_nonneg ..), Cell.peak_mono (g s).1 a, ← β.peak.le_norm a]; simp [pt.le]
      have card : (#s : ℝ) ≤ 2 * G.m + 1 := mod_cast s.card_le_univ.trans (by simp)
      simp only [Real.dist_eq, Pi.add_apply, eq, Finset.sum_const, nsmul_eq_mul, Pi.smul_apply, smul_eq_mul, abs_lt]
      rw [abs_le] at this; constructor <;> nlinarith [(#s).cast_nonneg (α := ℝ), G.m.cast_nonneg (α := ℝ)]
    have a := key _ (abs_of_pos S.bound_pos); have b := key (-S.bound) (by simp [S.bound_pos.le])
    have area := Cell.area_mono (g s).1
    rw [neg_smul, ← sub_eq_add_neg] at b; rw [Cell.area_smul, max_eq_left pt.le] at area
    rw [abs_le]; constructor <;> nlinarith [(mem s).1, (mem s).2, (γ s).area_nonneg]
  have still : delta (fun s => G.vol (w 0 + w 1) * (γ s).area) univ univ = 0 := by
    nth_rw 2 [← insert_erase (mem_univ none)]
    simp only [Flat.delta_insert _ (notMem_erase none univ)]; simp only [delta, erase_sdiff_comm, g, sub_self]
  have main := (le_abs_self _).trans <| abs_delta_le (s := (univ : Finset (Option (Fin (2 * G.m))))) (univ : Finset (Fin 2 × Fin 2 × Fin G.m))
    (a := fun j => w j.1 j.2.1 - 2 * G.m * (t * v)) (C := ‖w‖ + 1) tv t₁.le (fun j => (abs_sub ..).trans
      (add_le_add ((norm_le_pi_norm (w j.1) _).trans (norm_le_pi_norm w _)) (by rw [abs_of_nonneg (by positivity)]; linarith))) subset_rfl
  have rest : delta (fun s => G.vol (w 0 + w 1) * (γ s).area - c s) univ univ ≤ _ :=
    sum_le_card_nsmul _ _ _ fun u _ => (le_abs_self _).trans (by simpa [abs_sub_comm] using close (univ \ u) : _ ≤ δ * (t ^ (2 * G.m) * β.area))
  refine le_trans (le_of_eq ?_) ((add_le_add main (sub_le_sub rest still.ge)).trans ?_)
  · simp only [delta, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => by simp [DimGroup.vol, eq, Fintype.prod_prod_type]; ring
  have p := pow_pos pt (2 * G.m)
  simp [mul_pow, pow_succ t]; nlinarith

end SteinbergForms.Cycle.Split

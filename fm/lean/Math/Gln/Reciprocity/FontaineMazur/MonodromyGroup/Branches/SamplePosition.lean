import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Branches.AlgebraicBranches
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Marks.Defs

noncomputable section

open Filter hiding map_sup map_inf
open Topology Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy.Branches

variable {Λ : DepthSpace} {G : Ground Λ} {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {ξ : Grading G.Sub μ} {Ω Ω' : Set X}
  {P : PrimeDepths Λ} {𝓠 : Filter ℕ} {A F : ℝ → G.Sub} {S : ℕ → ℝ → ℝ → G.Sub} {b : ℝ → X → G.Sub} {α : Type} {ε : ℝ}

theorem IsBranching.dist_sum_le {V : G.Sub} {b : X → G.Sub} (h : IsBranching ξ V b) {r : SimpleFunc X X} (near : ∀ x, dist (r x) x ≤ ε) :
    dist (r.range.sup fun x => G.tensor.left (ξ (r ⁻¹' {x})) ⊓ b x) V ≤ ε := by
  classical
  have key (s : Finset X) : dist (s.sup fun x => G.tensor.left (ξ (r ⁻¹' {x})) ⊓ b x) (V ⊓ G.tensor.left (ξ (r ⁻¹' s))) ≤
      ε * μ.real (r ⁻¹' s) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s out ih =>
      have := h.splits.inf_union (r.measurableSet_preimage {x}) (r.measurableSet_preimage s)
      simp only [read_apply] at this
      rw [Finset.sup_insert, Finset.coe_insert, insert_eq, preimage_union, this,
        measureReal_union (Disjoint.preimage _ (by simpa)) (r.measurableSet_preimage _), mul_add, inf_comm V]
      exact (dist_sup_sup_le_add ..).trans (add_le_add (h.dist_le (r.measurableSet_preimage _) fun y hy =>
        Metric.mem_closedBall'.2 (mem_singleton_iff.1 hy ▸ near y)) ih)
  simpa using key r.range

def levels : Filter (ℕ × ℕ) := atTop.curry atTop

instance : levels.NeBot := ⟨fun h => by
  obtain ⟨_, h⟩ := (eventually_curry_iff.1 (eventually_false_iff_eq_bot.2 h)).exists
  exact h.exists.choose_spec⟩

def half (j : Bool) : ℕ ↪ ℕ := cond j IndexRelabelling.odd IndexRelabelling.even

theorem half_zero (j : Bool) : half j 0 = j.toNat := by cases j <;> rfl

def evPair (b : ℝ → X → G.Sub) (R : Bool → ℝ → G.Sub) (u : Bool → ℝ) (Φ : Word ((Option X × Bool × Bool) × ℕ)) : G.Sub :=
  ev (·.2.1.toNat) (fun a => a.1.elim (R a.2.1 (u a.2.2)) (b (u a.2.2))) Φ

variable (F S b) in
def Matches (W : (Bool → ℕ × ℕ) → (Bool → ℝ) → G.Sub) (W' : (Bool → ℝ) → G.Sub) : Prop :=
  ∀ ε > (0 : ℝ), ∃ Φ, ∀ᶠ k in Filter.pi fun _ => levels, ∀ u,
    dist (W k u) (evPair b (fun j => S (k j).2 (u j)) u Φ) ≤ ε ∧ dist (W' u) (evPair b (fun _ => F) u Φ) ≤ ε

namespace Matches

variable {W Y : (Bool → ℕ × ℕ) → (Bool → ℝ) → G.Sub} {W' Y' : (Bool → ℝ) → G.Sub}

variable (F S b) in
theorem word (Φ) : Matches F S b (fun k u => evPair b (fun j => S (k j).2 (u j)) u Φ) fun u => evPair b (fun _ => F) u Φ :=
  fun ε pos => ⟨Φ, by simp [pos.le]⟩

theorem sup (hW : Matches F S b W W') (hY : Matches F S b Y Y') : Matches F S b (fun k u => W k u ⊔ Y k u) fun u => W' u ⊔ Y' u := by
  intro ε pos
  obtain ⟨Φ, p⟩ := hW _ (half_pos pos)
  obtain ⟨Ψ, q⟩ := hY _ (half_pos pos)
  exact ⟨Φ.sup Ψ, (p.and q).mono fun k ⟨p, q⟩ u => ⟨(dist_sup_sup_le_add ..).trans ((add_le_add (p u).1 (q u).1).trans (add_halves ε).le),
    (dist_sup_sup_le_add ..).trans ((add_le_add (p u).2 (q u).2).trans (add_halves ε).le)⟩⟩

theorem inf (hW : Matches F S b W W') (hY : Matches F S b Y Y') : Matches F S b (fun k u => W k u ⊓ Y k u) fun u => W' u ⊓ Y' u := by
  intro ε pos
  obtain ⟨Φ, p⟩ := hW _ (half_pos pos)
  obtain ⟨Ψ, q⟩ := hY _ (half_pos pos)
  exact ⟨Φ.inf Ψ, (p.and q).mono fun k ⟨p, q⟩ u => ⟨(dist_inf_inf_le_add ..).trans ((add_le_add (p u).1 (q u).1).trans (add_halves ε).le),
    (dist_inf_inf_le_add ..).trans ((add_le_add (p u).2 (q u).2).trans (add_halves ε).le)⟩⟩

theorem finsetSup {W : α → (Bool → ℕ × ℕ) → (Bool → ℝ) → G.Sub} {W' : α → (Bool → ℝ) → G.Sub} (s : Finset α)
    (h : ∀ a, Matches F S b (W a) (W' a)) : Matches F S b (fun k u => s.sup (W · k u)) fun u => s.sup (W' · u) := by
  induction s using Finset.cons_induction with
  | empty => exact word F S b .bot
  | cons a s _ ih => simpa only [Finset.sup_cons] using (h a).sup ih

variable (h : IsBranchedFrame ξ P 𝓠 A F S b)
include h

theorem abs_val_le (hW : Matches F S b W W') (pos : 0 < ε) : ∀ᶠ k in Filter.pi fun _ => levels, ∀ u, |val (W k u) - val (W' u)| ≤ ε := by
  obtain ⟨Φ, p⟩ := hW (ε / 3) (by positivity)
  obtain ⟨m, hm⟩ := h.exchanges (·.2.1.toNat) (·.1) Φ (ε / 3) (by positivity)
  have late : ∀ᶠ k in levels, m ≤ k.2 := eventually_curry_iff.2 (.of_forall fun _ => eventually_ge_atTop m)
  filter_upwards [p, eventually_pi fun _ : Bool => late] with k p late u
  have same : |val (evPair b (fun j => S (k j).2 (u j)) u Φ) - val (evPair b (fun _ => F) u Φ)| ≤ ε / 3 := by
    refine le_of_eq_of_le (congrArg (fun W => |val (ev _ W Φ) - _|) (funext ?_))
      (hm (u ·.2.2) (fun s => S (k (s == 1)).2 (u (s == 1))) fun s => .inr ⟨_, late _, _, rfl⟩)
    rintro ⟨_, _ | _, _⟩ <;> rfl
  have a := (abs_val_sub_val_le ..).trans (p u).1
  have c := (abs_val_sub_val_le ..).trans (p u).2
  rw [abs_le] at same a c ⊢
  constructor <;> linarith [same.1, same.2, a.1, a.2, c.1, c.2]

theorem relVal_le (hW : Matches F S b W W') (hY : Matches F S b Y Y') (pos : 0 < ε) :
    ∀ᶠ k in Filter.pi fun _ => levels, ∀ u, relVal (W k u) (Y k u) ≤ relVal (W' u) (Y' u) + ε := by
  filter_upwards [hW.abs_val_le h (half_pos pos), (hW.inf hY).abs_val_le h (half_pos pos)] with k p q u
  unfold relVal; linarith [(abs_le.1 (p u)).2, (abs_le.1 (q u)).1]

theorem dist_le (hW : Matches F S b W W') (hY : Matches F S b Y Y') (pos : 0 < ε) :
    ∀ᶠ k in Filter.pi fun _ => levels, ∀ u, dist (W k u) (Y k u) ≤ dist (W' u) (Y' u) + ε := by
  filter_upwards [hW.relVal_le h hY (half_pos pos), hY.relVal_le h hW (half_pos pos)] with k p q u
  simp only [dist_eq_relVal_add_relVal]; linarith [p u, q u]

end Matches

namespace IsBranchedFrame

variable (h : IsBranchedFrame ξ P 𝓠 A F S b) [IsThick 𝓠]
include h

theorem exists_marks : ∃ Z : ℕ × ℕ → Set X → ℝ → G.Sub, (∀ k Ω, Algebraic P ⊤ 𝓠 (Z k Ω)) ∧
    (∀ k Ω u, G.IsSupportedOnFactors (univ : Set (ℕ ⊕ ℕ)) (Z k Ω u)) ∧ ∀ j {Ω}, MeasurableSet Ω →
      Matches F S b (fun k u => (move G (half j) (half j)).sub (Z (k j) Ω (u j))) fun _ => (atSample G j.toNat).sub (ξ Ω) := by
  have : Nonempty (Word (Option X × ℕ)) := ⟨.bot⟩
  choose! word near using fun (Ω : Set X) (ε : ℝ) => exists_word_event (Ω := Ω) (ε := ε) h.branching (h.frame.val_eq · 0)
  refine ⟨fun k Ω u => ev₁ (S k.2 u u) (b u) (word Ω (1 / (k.1 + 1))), fun k Ω => algebraic_ev _ ?_, fun _ _ _ => on_ev _,
    fun j Ω hΩ ε pos => ⟨reindex (·, j, j) (half j) (word Ω (ε / 4)), ?_⟩⟩
  · rintro (_ | x) e
    · simpa using (Algebraic.of_rational (h.rational k.2 0)).map (place G 0 e)
    · exact h.algebraic x 0 e
  have p : 0 < ε / 4 := by positivity
  have same (Φ) : ∀ᶠ m in atTop, ∀ u, |val (ev₁ (S m u u) (b u) Φ) - val (ev₁ (F u) (b u) Φ)| ≤ ε / 4 :=
    eventually_atTop.2 ((h.exchanges (fun _ => 0) id Φ _ p).imp fun _ k m le u =>
      k (fun _ => u) (fun _ => S m u) fun _ => .inr ⟨m, le, u, rfl⟩)
  have key : ∀ᶠ k in levels, ∀ u, dist (ev₁ (S k.2 u u) (b u) (word Ω (1 / (k.1 + 1)))) (ev₁ (S k.2 u u) (b u) (word Ω (ε / 4))) ≤ ε := by
    refine eventually_curry_iff.2 ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p).mono fun n small => ?_)
    filter_upwards [same (.sup (word Ω (1 / (n + 1))) (word Ω (ε / 4))), same (.inf (word Ω (1 / (n + 1))) (word Ω (ε / 4)))] with m s i u
    have := (dist_triangle_right ..).trans (add_le_add ((near Ω _ hΩ (by positivity) u).trans small) (near Ω _ hΩ p u))
    simp only [ev₁, ev_sup, ev_inf, MetricLattice.dist_eq] at s i this ⊢
    linarith [(abs_le.1 (s u)).2, (abs_le.1 (i u)).1]
  have eq (R u Φ) : evPair b R u (reindex (·, j, j) (half j) Φ) = (move G (half j) (half j)).sub (ev₁ (R j (u j)) (b (u j)) Φ) :=
    ev_reindex Φ _ (fun _ => rfl) fun _ => .inl (half_zero j).symm
  filter_upwards [eventually_pi fun _ : Bool => key] with k key u
  rw [eq, eq, ← half_zero, ← move_atSample (g := half j), Embedding.dist_sub, Embedding.dist_sub, dist_comm ((atSample G 0).sub _)]
  exact ⟨key j _, (near Ω _ hΩ p _).trans (by linarith)⟩

theorem exists_isNormal : ∃ 𝓜, IsNormal P 𝓜 𝓠 μ fun x u => (place G 0 0).sub (b u x) := by
  obtain ⟨Z, alg, on, M⟩ := h.exists_marks
  obtain ⟨e, he⟩ := exists_halves G
  have left (k Ω u) : G.tensor.left (Z k Ω u) = e.sub ((move G (half false) (half false)).sub (Z k Ω u)) := (he _ (on _ _ _)).1.symm
  have right (k Ω u) : G.tensor.right (Z k Ω u) = e.sub ((move G (half true) (half true)).sub (Z k Ω u)) := (he _ (on _ _ _)).2.symm
  have diag : Tendsto (fun k (_ : Bool) => k) levels (Filter.pi fun _ => levels) := tendsto_pi.2 fun _ => tendsto_id
  have lim {f : (Set X → ℝ → G.Sub) × ℝ → ℝ} {a : ℝ} (near : ∀ ε > (0 : ℝ), ∀ᶠ k in levels, ∀ u, |f (Z k, u) - a| ≤ ε) :
      Tendsto f (levels.map Z ×ˢ ⊤) (𝓝 a) := Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε pos =>
    (Eventually.prod_inl (la := levels.map Z) (p := fun Z => ∀ u, |f (Z, u) - a| ≤ ε) (near ε pos) ⊤).mono fun i h => h i.2
  have rat (m) : Rational P ⊤ fun u => S m u u := by simpa using h.rational m 0
  refine ⟨levels.map Z, fun u => (place G 0 0).isometry_sub.comp (h.branching u).isometry, fun x => h.algebraic x 0 0,
    ⟨inferInstance, fun Ω _ => fine_of_tame (eventually_map.2 (.of_forall fun k => (alg k Ω).tame)), fun Ω hΩ => lim fun ε pos => ?_,
      fun Ω Ω' hΩ hΩ' => lim fun ε pos => ?_⟩, fun C D C' D' hC hD hC' hD' disjoint ε pos => ?_, fun ε pos => ?_⟩
  · filter_upwards [diag.eventually ((M false hΩ).abs_val_le h pos)] with k p u
    simpa only [Embedding.val_sub, ξ.val_eq hΩ] using p fun _ => u
  · filter_upwards [diag.eventually ((M false (hΩ.inter hΩ')).dist_le h ((M false hΩ).inf (M false hΩ')) pos)] with k p u
    simpa only [← map_inf, Embedding.dist_sub, ξ.map_inter hΩ hΩ', dist_self, zero_add, sub_zero, abs_dist] using p fun _ => u
  · obtain ⟨Φ, hΦ⟩ := exists_word_distance h.branching (h.frame.val_eq · 0) hC hD hC' hD' disjoint (half_pos pos)
    have W := Matches.word F S b (reindex (none, ·, false) (.refl ℕ) Φ)
    have eq (R u) : evPair b R u (reindex (none, ·, false) (.refl ℕ) Φ) = ev₂ (R false (u false)) (R true (u false)) Φ :=
      (Φ.eval_bind ..).trans (Φ.eval_congr (by rintro ⟨_ | _, _⟩ - <;> rfl))
    simp only [eq] at W
    have pair : Tendsto (fun k j => cond j k.2 k.1) (levels ×ˢ levels) (Filter.pi fun _ => levels) :=
      tendsto_pi.2 fun | false => tendsto_fst | true => tendsto_snd
    rw [prod_map_map_eq, eventually_map]
    filter_upwards [pair.eventually (((M false hC.measurableSet).inf (M true hD.measurableSet)).relVal_le h W (half_pos pos)),
      pair.eventually (W.relVal_le h ((M false hC'.measurableSet.compl).sup (M true hD'.measurableSet.compl)) (half_pos pos))]
      with k p q c
    refine ⟨fun u => e.sub (ev₂ (S k.1.2 u u) (S k.2.2 (u + c) u) Φ), rational_iff.1 (Algebraic.map (algebraic_ev Φ ?_) e) ε pos, fun u => ?_⟩
    · rintro (_ | _) n
      · exact (rat _).map _
      · simpa using ((h.rational k.2.2 (-c)).shift c).map (place G 1 n)
    · simp only [left, right, ← map_inf, ← map_sup, Embedding.relVal_sub]
      exact ⟨(p (cond · (u + c) u)).trans ((add_le_add (hΦ u).1 le_rfl).trans (add_halves ε).le),
        (q (cond · (u + c) u)).trans ((add_le_add (hΦ u).2 le_rfl).trans (add_halves ε).le)⟩
  · have p : 0 < ε / 5 := by positivity
    refine ⟨_, p, fun r near => eventually_map.2 ?_⟩
    filter_upwards [diag.eventually ((Matches.finsetSup r.range fun x => (M false (r.measurableSet_preimage {x})).inf
      (.word F S b (.var ((some x, false, false), 1)))).dist_le h (.word F S b (.var ((none, false, false), 1))) p)] with k le
    refine ((rational_iff.1 (((rat k.2).map (place G 0 1)).map e) _ p).of_dist_le (ε' := ε / 5 + ε / 5)
      (.of_forall fun u => ?_)).mono subset_rfl (by linarith)
    have frame := (h.branching u).dist_sum_le near
    rw [← (place G 0 1).dist_sub, map_finset_sup] at frame
    simp only [Function.comp_def, map_inf, place_left_eq] at frame
    have := (le fun _ => u).trans (add_le_add frame le_rfl)
    rw [← e.dist_sub, map_finset_sup, dist_comm] at this
    refine le_of_eq_of_le (congrArg _ (Finset.sup_congr rfl fun x _ => ?_)) this
    rw [left, ← (he _ (on_placed trivial trivial)).2, ← map_inf, move_place, (h.branching u).isRight x _ 0]; rfl

end IsBranchedFrame

end FontaineMazurTheory.Monodromy.Branches

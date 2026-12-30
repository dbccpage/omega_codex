import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.FormalSquare
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.IdealRows
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.Main

noncomputable section

namespace FormsAsCovers.Summit.Robustness

open GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply lin_left lin_right unshared HasConsts moveConsts)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal
open FormsAsCovers.Blur.ModuleRanks.Layer (berth relationSites mult gens deg idealInDegree img)
open GaussianFoundations.Galois Grand

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Setup L n} {ν : ℝ} {τ : ℚ} {𝓢 : Graded (ℚ × ℚ) c.square.R}
  {Φ Φ' : ℚ × ℚ → ℚ × ℚ → c.square.R → c.R}
  {Λ : Type} [Ring Λ] {k : ℕ} {a T v : ℚ} {G : Gauge Λ} {M : Presentation c.R Λ k}

set_option maxHeartbeats 600000

abbrev finiteEquations {R : Type} (A : Set ((ℚ × ℚ) × R)) (F : Finset ((ℚ × ℚ) × R)) : Set ((ℚ × ℚ) × R) := {p ∈ A ∩ F | 0 ≤ p.1.1}

theorem finite_subfamily {R : Type} (A : Set ((ℚ × ℚ) × R)) (F) : (finiteEquations A F).Finite := F.finite_toSet.subset fun _ m => m.1.2

variable (c) in
theorem rels_span (U) : Layer.Spans c.square (c.square.rels U) := Layer.spans_rels (Q := c.Q) (mem := c.mem) U

variable (c) in
structure Spanning (U : Set (Diagonal.Label n)) (A : Set ((ℚ × ℚ) × c.square.R)) : Prop where
  sub : A ⊆ mult c.square (c.square.rels U)
  zero (D : ℚ × ℚ) : c.square.space₂.excess (c.square.rels U) (gens A) (deg D) = 0

theorem eventually_spanning (U) : ∀ᶠ 𝓢 in c.square.graded.large, Spanning c U (mult c.square (c.square.rels U) ∩ 𝓢.all) := by
  have h : Layer.Spans c.square _ := rels_span c U
  obtain ⟨B, sub, count, z⟩ := h.exists_dense
  exact (Graded.eventually_subset (sub.trans (Layer.mult_subset h.1)) count).mono fun _ k =>
    ⟨inter_subset_left, fun D => bot_unique ((c.square.space₂.excess_mono subset_rfl (image_mono (subset_inter sub k))).trans (z D).le)⟩

theorem Spanning.eventually {U A} (h : Spanning c U A) (D) {ε} (pos : 0 < ε) : ∀ᶠ F in atTop, c.square.space₂.excess (c.square.rels U) (gens (finiteEquations A F)) (deg D) ≤ ε :=
  (Layer.eventually_finset (rels_span c U).1 (h.zero D) pos).mono fun F => (Layer.excess_le_of_right_eq_zero (S := c.square) (𝔟 := gens (A ∩ F)) (𝔠 := gens (finiteEquations A F)) <| c.square.G.eq_zero <| c.square.space₂.ideal_le_iff.2 <|
    forall_mem_image.2 fun p m ξ i => by
      obtain l | l := le_or_gt 0 p.1.1
      · exact c.square.space₂.ideal_le_iff.1 le_rfl _ (mem_image_of_mem _ (show p ∈ finiteEquations A F from ⟨m, l⟩)) ξ i
      have : p.2 = 0 := Models.graded_eq_zero (y := true) (Layer.mult_subset (rels_span c U).1 (h.sub m.1)) l
      simp only [Prod.map_snd, id, this, zero_smul, zero_mem]).trans

theorem eventually_finiteEquations_subset (U F) : ∀ᶠ 𝓢 in c.square.graded.large, finiteEquations (mult c.square (c.square.rels U)) F ⊆ 𝓢.all :=
  Graded.eventually_subset (fun _ m => Layer.mult_subset (rels_span c U).1 m.1.1) (finite_subfamily ..).countable

local notation "𝕐" => c.M.X.geometry.toSpace

theorem eventually_partition (κ : c.Cell) (l) (big : 2 * κ.C ≤ v) (low : v ≤ T) (top : T ≤ τ) : ∀ᶠ 𝓢 in c.square.graded.large, ∀ Φ, IsDirect c.Q c.mem false ν τ 𝓢 Φ → ∀ i,
    ∃ f ∈ (sections c.R).sec v, ∀ j (t : ℚ), ∀ E ⊆ 𝓢.all, (𝕐).G ((𝕐).im ((if j = i then Φ ((0, T) - (v, v)) (0, T) (c.square.theta (v, v)) else 0) - f) (t - v))
      (idealInDegree 𝕐 (img (Q := c.Q) (mem := c.mem) false Φ T E) t) ≤ .ofReal (ν / c.M.X.tower.v) * c.square.space₂.excess (c.square.rels (κ.𝓒.coset l j)) (gens E) (deg (t, T)) := by
  obtain ⟨C, lC, small⟩ := κ.small
  obtain ⟨C', le, one⟩ := Formula.exists_bound ((frank n * frank n : ℕ) + 2)
  let := Formula.sequences c.M c.ι
  have nice := (κ.isLabelled.sized le one).toNice
  have full (U) := Formula.basis_spans (S := c.square) (rels_span c U)
  filter_upwards [Formula.eventually_holds c.Q c.mem κ.𝓒 (k := v) (by linarith [κ.C_pos])] with 𝓢 holds Φ h i
  have both := union_subset (holds.coset i) (holds.part l {i}ᶜ)
  obtain ⟨f, m, zero⟩ := exists_parts nice (𝔞 := img false Φ T (Formula.basis c.square (κ.𝓒.coset l i))) (𝔟 := img false Φ T (Formula.basis c.square (Formula.part κ.𝓒 l {i}ᶜ)))
    (union_subset (Layer.img_mem h (holds.coset i)) (Layer.img_mem h (holds.part ..))) ((Formula.basis_countable.image _).union (Formula.basis_countable.image _))
    (direct_mem (T := T) (x := v) (y := v) (f := c.square.theta (v, v)) h holds.power) fun t le => by
      have := Layer.excess_idealInDegree_image h top (singleton_subset_iff.2 holds.power) both t
      rw [img, img, image_singleton, image_union, gens, gens, image_singleton, image_union] at this
      exact this.trans (mul_eq_zero_of_right _ (c.square.G.zero_trans (Formula.power_glues (S := c.square) (k := v) (D := deg (t, T)) (Diagonal.isPure c.Q c.mem) small
        (by rify at big; linarith) ⟨Rat.cast_le.2 le, Rat.cast_le.2 low⟩ i) (bot_unique ((Layer.excess_union_le₂ ..).trans (add_nonpos (full ..).le (full ..).le)))))
  refine ⟨f, m, fun j t E sub => ?_⟩
  have key {Z U} (z : (𝕐).G Z (idealInDegree 𝕐 (img false Φ T (Formula.basis c.square U)) t) = 0) (has : Formula.basis c.square U ⊆ 𝓢.all) (le : κ.𝓒.coset l j ⊆ U) :=
    ((𝕐).G.triangle ..).trans ((add_le_add z.le ((Layer.excess_idealInDegree_image h top has sub t).trans_le (mul_le_mul' le_rfl (c.square.space₂.excess_mono
      (Formula.gens_basis.trans (show c.square.rels U ⊆ c.square.rels (κ.𝓒.coset l j) from fun _ m => ⟨m.1, m.2.subset le⟩)) subset_rfl)))).trans (zero_add _).le)
  split_ifs with e
  · exact key (zero t).1 (holds.coset i) (e ▸ le_rfl)
  · exact key (zero t).2 (holds.part ..) (subset_iUnion₂ (s := fun i _ => κ.𝓒.coset l i) j (by simpa))

theorem rank_power (h : IsDirect c.Q c.mem false ν τ 𝓢 Φ) (has : HasRows c M a 𝓢) (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞) {𝓓 w σ} (b : IsBracket M G 𝓓 w σ) (low : v ∈ Icc 0 w)
    (pow : c.square.theta (v, v) ∈ 𝓢.sec (v, v)) {E : Set _} {D} (few : E.Finite) (mem : ∀ p ∈ E, p ∈ 𝓢.all ∧ 0 ≤ p.1.1) (r : Rows D)
    (sub : blurRows (onX c) Φ M a (c.Θ a) T E ⊆ D) (j) : rank M G 𝓓 (σ j) ⟨0, {.direct Φ (T + a) none ((0, a) + (v, v)) fun _ => onX c (c.Θ a) * c.square.theta (v, v)}, D⟩ ≤
      rank M G 𝓓 (σ j) ((blur c Φ M a (T - v) E).twist v) := by
  let u (T) := moveHom paritySiteEmbedding (moveHom berth (Φ ((0, T) - (v, v)) (0, T) (c.square.theta (v, v))))
  have mu (T) : u T ∈ (sections c.R).sec v := full_sections.move paritySiteEmbedding (full_sections.move berth (direct_mem h pow))
  have mul (src D) {f : Fin k → _} (m : ∀ i, f i ∈ 𝓢.sec D) :
      (Row.direct Φ (T - v + a) src D f).mul v (fun _ _ => u (T + a)) = .direct Φ (T + a) src (D + (v, v)) (f · * c.square.theta (v, v)) := by
    refine congrArg₂ (Row.mk src) (add_comm ..) (funext₂ fun _ i => ?_)
    rw [Fintype.sum_unique]; dsimp only [u]
    rw [← (c.square.theta_comm _ (f i)).eq, add_comm D, direct_mul h pow (m i), map_mul, map_mul, sub_add_eq_add_sub]
  have rows := has.rows h (T - v) few mem
  rw [← mul none _ fun _ => has.gen]
  refine b.rank_twist fin (has.seed h _) rows r rfl low (mu _) ((rows.mul low.1 fun _ _ => mu _).within r (forall_mem_image.2 fun x mx => ?_)) j
  obtain ⟨src, D, f, m, rfl, i⟩ : ∃ src D f, (∀ i, f i ∈ 𝓢.sec D) ∧ x = .direct Φ (T - v + a) src D f ∧ .direct Φ (T + a) src D f ∈ blurRows (onX c) Φ M a (c.Θ a) T E := by
    obtain ⟨r, rfl⟩ | ⟨p, m, rfl⟩ := mx
    exacts [⟨_, _, _, has.rel r, rfl, .inl ⟨r, rfl⟩⟩, ⟨_, _, _, fun _ => 𝓢.mul_mem has.gen (mem p m).1, rfl, .inr ⟨p, m, rfl⟩⟩]
  obtain ⟨_, -, lies⟩ := h.lies
  have scalar : Lies ∅ (c.square.theta (v, v)) := lies_both (c.fst.lies_iff.2 (.of_fixed (c.Θ_scalar v).fixed)) (lies_onX (.of_fixed (c.Θ_scalar v).fixed))
  rw [mul src D m]
  refine ⟨_, sub i, u (T + a - D.2), by simpa using mu _, .inr ⟨rfl, (QuaternionForms.lies_move paritySiteEmbedding (QuaternionForms.lies_move berth (lies (Graded.mem_sub (p := ((v, v), c.square.theta (v, v))) pow _) scalar))).mono ?_⟩,
    fun _ i => by dsimp only [u]; rw [direct_mul h (m i) pow, map_mul, map_mul]⟩
  rintro _ ⟨_, ⟨_, ⟨_, ⟨⟩, _⟩ | ⟨s, -, rfl⟩, rfl⟩, rfl⟩; simp [Layer.berth_eq]

variable (c) in
abbrev firstBlur {N : ℕ} (Φ : ℚ × ℚ → ℚ × ℚ → c.square.R → c.R) (M : Presentation c.R Λ k) (a T : ℚ) (E : Fin N → Set ((ℚ × ℚ) × c.square.R)) : Formal c.R k :=
  .inner (onX c) Φ M a (c.Θ a) T E

theorem eventually_glued [NeZero k] (κ : c.Cell) {l} {A : Fin (κ.𝓒.index l) → _} (spans : ∀ i, Spanning c (κ.𝓒.coset l i) (A i)) (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞) (pa : 0 ≤ a) (big : 2 * κ.C ≤ v)
    (low : v ≤ T) (top : T ≤ τ) (𝓓 : Finset ℚ) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ F in atTop, ∀ᶠ 𝓢 in c.square.graded.large, ∀ Φ, IsDirect c.Q c.mem false ν τ 𝓢 Φ →
      let E i := finiteEquations (mult c.square (c.square.rels (κ.𝓒.coset l i))) F; let P := firstBlur c Φ M a T fun i => finiteEquations (A i) F
      let e t := ∑ i, (blur c Φ M a T (insert ((v, v), c.square.theta (v, v)) (E i))).len M G t + ε
      (∀ w ≥ 0, P.Fits (sections _) w) ∧ (∀ t ∈ 𝓓, ∑ i, (blur c Φ M a T (finiteEquations (A i) F)).len M G t ≤ P.len M G t + e t) ∧ ∀ w ≥ v, ∀ σ, IsBracket M G 𝓓 w σ → ∀ j,
        rank M G 𝓓 (σ j) P ≤ ∑ i, rank M G 𝓓 (σ j) ((blur c Φ M a (T - v) (E i)).twist v) + 2 * ∑ t ∈ 𝓓, e t := by
  obtain ⟨m, times⟩ := len_times fin
  lift ε to ℝ≥0 using pos.le
  obtain ⟨ζ, pζ, small⟩ := exists_pos_mul_lt (NNReal.coe_pos.1 pos) (κ.𝓒.index l * m * (1 + κ.𝓒.index l) * (ν / c.M.X.tower.v).toNNReal)
  have pv : 0 ≤ v := by linarith [κ.C_pos]
  filter_upwards [eventually_all.2 fun i => 𝓓.eventually_all.2 fun t _ => (spans i).eventually (t, T) (ENNReal.coe_pos.2 pζ)] with F near
  filter_upwards [eventually_partition (ν := ν) κ l big low top, eventually_hasRows M pa, eventually_all.2 fun i => eventually_finiteEquations_subset (κ.𝓒.coset l i) F,
    Formula.eventually_holds c.Q c.mem κ.𝓒 pv] with 𝓢 parts has mem holds Φ h E P e
  choose f mf parts using parts Φ h
  have pow : c.square.theta (v, v) ∈ 𝓢.sec (v, v) := holds.power
  have le (i) : finiteEquations (A i) F ⊆ E i := fun _ m => ⟨⟨(spans i).sub m.1.1, m.1.2⟩, m.2⟩
  let B := blurRows (onX c) Φ M a (c.Θ a) T
  let I := img (Q := c.Q) (mem := c.mem) false Φ T
  let row := Row.times k (berth.trans paritySiteEmbedding) (Φ ((0, T + a) - (0, a)) (0, T + a) (onX c (c.Θ a)))
  let eqn (p : (ℚ × ℚ) × c.square.R) : Row c.R k Unit := .direct Φ (T + a) none ((0, a) + p.1) fun _ => onX c (c.Θ a) * p.2
  have eq {p} (m : p ∈ 𝓢.all) : eqn p = row (p.1.1, Φ ((0, T) - p.1) (0, T) p.2) := congrArg₂ (Row.mk none) (zero_add _) <| funext₂ fun _ _ => by
    dsimp only; rw [direct_mul h has.gen m, add_sub_cancel_right]; exact Variety.move_move' ..
  have eqs {E} (sub : E ⊆ 𝓢.all) : eqn '' E = row '' I E := (image_congr fun _ m => eq (sub m)).trans (image_image ..).symm
  let Z (j) := range fun i => (v, (if j = i then Φ ((0, T) - (v, v)) (0, T) (c.square.theta (v, v)) else 0) - f i)
  have mZ (j) : ∀ p ∈ Z j, 0 ≤ p.1 ∧ p ∈ (sections c.R).all := forall_mem_range.2 fun i => ⟨pv, sub_mem (by split_ifs; exacts [direct_mem h pow, zero_mem _]) (mf i)⟩
  let D (j) := B (E j) ∪ row '' Z j
  have r (j) : Rows (D j) := rows_union.2 ⟨has.rows h T (finite_subfamily ..) fun p m => ⟨mem j m, m.2⟩, rows_times (direct_mem h has.gen) (finite_range _) (mZ j)⟩
  have sub (j) : B (finiteEquations (A j) F) ⊆ D j := (union_subset_union_right _ (image_mono (le j))).trans subset_union_left
  have rg := has.seed h T
  have rh : Rows {eqn ((v, v), c.square.theta (v, v))} := rows_singleton.2 ⟨add_nonneg le_rfl pv, direct_in h fun _ => 𝓢.mul_mem has.gen pow⟩
  have glued := within_glued (M := M) (D := D) rg rh rfl (fun i => moveHom paritySiteEmbedding (moveHom berth (f i)))
    (fun i => full_sections.move _ (full_sections.move _ (by simpa [eqn] using mf i))) fun i j => .inr ⟨_, ⟨i, rfl⟩, by
      rw [eq (p := ((v, v), c.square.theta (v, v))) pow]; refine congrArg (Row.mk none v) (funext₂ fun _ _ => ?_)
      simp only [row, mul_sub, map_sub, map_mul, apply_ite, mul_zero, map_zero]; simp only [QuaternionForms.moveHom_apply, Variety.move_move']⟩
  have tiny (j) {t} (i : t ∈ 𝓓) : (Formal.mk 0 (D j) (B (finiteEquations (A j) F))).len M G t ≤ m * ((1 + κ.𝓒.index l) * ((ν / c.M.X.tower.v).toNNReal * ζ) : ℝ≥0) := by
    have mem' := (le j).trans (mem j)
    refine times (𝔞 := I (E j) ∪ Z j) (𝔟 := I (finiteEquations (A j) F)) (r j) ((r j).mono (sub j)) (direct_mem (T := T + a) h has.gen)
      (union_subset (union_subset (Layer.img_mem h (mem j)) fun p m => (mZ j p m).2) (Layer.img_mem h mem'))
      ((((finite_subfamily ..).image _).union (finite_range _)).union ((finite_subfamily ..).image _)) ?_ ((eqs mem').ge.trans subset_union_right) ?_
    · rintro _ ((m | m) | m)
      exacts [.inl (.inl m), .inr (image_mono subset_union_left ((eqs (mem j)).le m)), .inr (image_mono subset_union_right m)]
    replace near := mul_le_mul' (le_refl (ENNReal.ofReal (ν / c.M.X.tower.v))) (near j t i)
    rw [idealInDegree, iSup_union, iSup_range]; push_cast; rw [one_add_mul]
    refine ((𝕐).G.sup_le_add ..).trans (add_le_add ((Layer.excess_idealInDegree_image h top (mem j) mem' t).trans_le (le_trans (mul_le_mul' le_rfl ?_) near)) ?_)
    · exact Layer.excess_le_of_left_eq_zero (Layer.excess_gens_eq_zero_of_subset_mult (fun _ m => m.1.1) _)
    exact ((𝕐).G.iSup_le_sum ..).trans ((Finset.sum_le_sum fun i _ => (parts i j t _ mem').trans near).trans (by simp [ENNReal.ofReal]))
  have total (t) (i : t ∈ 𝓓) : ∑ j, ((Formal.mk 0 {seed k (onX c) Φ a (c.Θ a) T} ({eqn ((v, v), c.square.theta (v, v))} ∪ D j)).len M G t +
      (Formal.mk 0 (D j) (B (finiteEquations (A j) F))).len M G t) ≤ e t := by
    rw [Finset.sum_add_distrib]
    refine add_le_add (Finset.sum_le_sum fun j _ => ?_) ((Finset.sum_le_sum fun j _ => tiny j i).trans (le_of_eq_of_le (by simp [mul_assoc]) (NNReal.coe_le_coe.2 small.le)))
    have sub : B (insert ((v, v), c.square.theta (v, v)) (E j)) ⊆ {eqn ((v, v), c.square.theta (v, v))} ∪ D j := by
      rintro _ (m | ⟨p, rfl | m, rfl⟩)
      exacts [.inr (.inl (.inl m)), .inl rfl, .inr (.inl (.inr ⟨p, m, rfl⟩))]
    have r := rows_union.2 ⟨rh, r j⟩
    exact len_mono fin rg r rg (r.mono sub) (within_of_subset le_rfl) (within_of_subset sub)
  refine ⟨fun w => fits_diag rg fun j => (r j).mono (sub j), fun t i => (le_len_diag fin rg rh r sub glued).trans (add_le_add le_rfl (total t i)), fun w le σ b j => ?_⟩
  exact (b.rank_diag fin rg rh r sub glued (pv.trans le) ((zero_add v).trans_le le) j).trans (add_le_add (Finset.sum_le_sum fun i _ =>
    rank_power h has fin b ⟨pv, le⟩ pow (finite_subfamily ..) (fun p m => ⟨mem i m, m.2⟩) (r i) subset_union_left j) (mul_le_mul_of_nonneg_left (Finset.sum_le_sum total) two_pos.le))

end FormsAsCovers.Summit.Robustness

import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.WeakRank.Calculus

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Second

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply unshared HasConsts moveConsts berth relationSites spare)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal

set_option maxHeartbeats 600000

variable {Λ ι : Type} [Ring Λ] [Fintype ι] [DecidableEq ι] {k : ℕ} {a T v : ℚ} {G : Gauge Λ}

namespace IsWeak

variable {K : Type} [OpField K] {d : ℕ} [NeZero d] {X : Polarised K Unit d} {M : Presentation X.Lim Λ k}

theorem multiple {𝓓 w ρ u} {g : Row X.Lim k Unit} {C D} (b : IsWeak M G 𝓓 w ρ) (rg : Rows {g}) (c : Rows C) (r : Rows D) (zero : g.deg = 0) (low : v ∈ Icc 0 w)
    (mem : u ∈ (sections X.Lim).sec v) (sub : Within M ((·.mul v fun _ _ => u) '' C) D) :
    ρ ⟨0, {g.mul v fun (_ : Unit) _ => u}, D⟩ ≤ ρ (.twist ⟨0, {g}, C⟩ v) := by
  have p {D} (r : Rows D) : (Formal.mk 0 {g.mul v fun (_ : Unit) _ => u} D).Fits (sections _) w :=
    Formal.fits_iff.2 ⟨by simpa only [image_singleton] using rg.mul (u := fun (_ : Unit) _ => u) low.1 fun _ _ => mem, r, by simpa [zero] using low⟩
  have q := p (c.mul (u := fun (_ : Unit) _ => u) low.1 fun _ _ => mem)
  refine le_trans (b.within q (p r) (within_of_subset subset_union_left) (within_of_subset subset_union_left) sub) ?_
  obtain ⟨f, onto⟩ := exists_arrow g C low.1 mem
  have p : (Formal.twist ⟨0, {g}, C⟩ v).Fits (sections _) w := Formal.fits_iff.2 ⟨rg, c, by simpa [zero] using low⟩
  exact (b.onto f p q onto :)

theorem diag {𝓓 w ρ} {g h : Row X.Lim k Unit} {D : ι → Set _} (b : IsWeak M G 𝓓 w ρ) (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞) (rg : Rows {g}) (rh : Rows {h}) (r : ∀ i, Rows (D i))
    (glued : Within M (⋃ i, Row.single i '' {h}) ({g.diag ι} ∪ ⋃ i, Row.single i '' D i)) (lg : g.deg ≤ w) (lh : h.deg ≤ w) :
    ρ (.diag g D) ≤ ∑ i, ρ ⟨0, {h}, D i⟩ + 2 * ∑ t ∈ 𝓓, ∑ i, (Formal.mk 0 {g} ({h} ∪ D i)).len M G t := by
  have low : 0 + h.deg ∈ Icc 0 w := by simp [lh, (rows_singleton.1 rh).1]
  have p := fits_diag rg r lg
  have q := Formal.fits_iff (P := .pi 0 (fun _ => {h}) D) (w := w) |>.2 ⟨rows_pi fun _ => rh, rows_pi r, fun _ m => by obtain ⟨i, _, rfl, rfl⟩ := mem_iUnion.1 m; exact low⟩
  exact (b.more p q glued).trans ((add_comm ..).trans_le (add_le_add (b.pi fin (A := fun _ => {h}) (C := D) fun i => Formal.fits_iff.2 ⟨rh, r i, fun _ e => e ▸ low⟩).le
    ((b.le (p.change subset_rfl (rows_union.2 ⟨q.gen, q.rel⟩))).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => len_rest fin rg rh r rg.diag within_diag) two_pos.le))))

end IsWeak

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup L n} {ν : ℝ} {τ : ℚ} {𝓢 : Graded (ℚ × ℚ) c.square.R}
  {Φ Φ' : ℚ × ℚ → ℚ × ℚ → c.square.R → c.R} {M : Presentation c.R Λ k}

local notation "𝕐" => c.M.X.geometry.toSpace

theorem weak_power (h : IsDirect c.Q c.mem false ν τ 𝓢 Φ) (has : HasRows c M a 𝓢) {𝓓 w ρ} (b : IsWeak M G 𝓓 w ρ) (low : v ∈ Icc 0 w)
    (pow : c.square.theta (v, v) ∈ 𝓢.sec (v, v)) {E : Set _} {D} (few : E.Finite) (mem : ∀ p ∈ E, p ∈ 𝓢.all ∧ 0 ≤ p.1.1) (r : Rows D)
    (sub : blurRows (onX c) Φ M a (c.Θ a) T E ⊆ D) : ρ ⟨0, {.direct Φ (T + a) none ((0, a) + (v, v)) fun _ => onX c (c.Θ a) * c.square.theta (v, v)}, D⟩ ≤
      ρ ((blur c Φ M a (T - v) E).twist v) := by
  let u (T) := moveHom paritySiteEmbedding (moveHom berth (Φ ((0, T) - (v, v)) (0, T) (c.square.theta (v, v))))
  have mu (T) : u T ∈ (sections c.R).sec v := full_sections.move paritySiteEmbedding (full_sections.move berth (direct_mem h pow))
  have mul (src D) {f : Fin k → _} (m : ∀ i, f i ∈ 𝓢.sec D) :
      (Row.direct Φ (T - v + a) src D f).mul v (fun _ _ => u (T + a)) = .direct Φ (T + a) src (D + (v, v)) (f · * c.square.theta (v, v)) := by
    refine congrArg₂ (Row.mk src) (add_comm ..) (funext₂ fun _ i => ?_)
    rw [Fintype.sum_unique]; dsimp only [u]
    rw [← (c.square.theta_comm _ (f i)).eq, add_comm D, direct_mul h pow (m i), map_mul, map_mul, sub_add_eq_add_sub]
  have rows := has.rows h (T - v) few mem
  rw [← mul none _ fun _ => has.gen]
  refine b.multiple (has.seed h _) rows r rfl low (mu _) ((rows.mul low.1 fun _ _ => mu _).within r (forall_mem_image.2 fun x mx => ?_))
  obtain ⟨src, D, f, m, rfl, i⟩ : ∃ src D f, (∀ i, f i ∈ 𝓢.sec D) ∧ x = .direct Φ (T - v + a) src D f ∧ .direct Φ (T + a) src D f ∈ blurRows (onX c) Φ M a (c.Θ a) T E := by
    obtain ⟨r, rfl⟩ | ⟨p, m, rfl⟩ := mx
    exacts [⟨_, _, _, has.rel r, rfl, .inl ⟨r, rfl⟩⟩, ⟨_, _, _, fun _ => 𝓢.mul_mem has.gen (mem p m).1, rfl, .inr ⟨p, m, rfl⟩⟩]
  obtain ⟨_, -, lies⟩ := h.lies
  have scalar : Lies ∅ (c.square.theta (v, v)) := lies_both (c.fst.lies_iff.2 (.of_fixed (c.Θ_scalar v).fixed)) (lies_onX (.of_fixed (c.Θ_scalar v).fixed))
  rw [mul src D m]
  refine ⟨_, sub i, u (T + a - D.2), by simpa using mu _, .inr ⟨rfl, (QuaternionForms.lies_move paritySiteEmbedding (QuaternionForms.lies_move berth (lies (Graded.mem_sub (p := ((v, v), c.square.theta (v, v))) pow _) scalar))).mono ?_⟩,
    fun _ i => by dsimp only [u]; rw [direct_mul h (m i) pow, map_mul, map_mul]⟩
  rintro _ ⟨_, ⟨_, ⟨_, ⟨⟩, _⟩ | ⟨s, -, rfl⟩, rfl⟩, rfl⟩; simp [Layer.berth_eq]

theorem eventually_weakRank_le [NeZero k] (κ : c.Cell) {l} {A : Fin (κ.𝓒.index l) → _} (spans : ∀ i, Spanning c (κ.𝓒.coset l i) (A i)) (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞) (pa : 0 ≤ a) (big : 2 * κ.C ≤ v)
    (low : v ≤ T) (top : T ≤ τ) (𝓓 : Finset ℚ) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ F in atTop, ∀ᶠ 𝓢 in c.square.graded.large, ∀ Φ, IsDirect c.Q c.mem false ν τ 𝓢 Φ →
      let E i := finiteEquations (Layer.mult c.square (c.square.rels (κ.𝓒.coset l i))) F; let g := seed k (onX c) Φ a (c.Θ a) T; let C i := blurRows (onX c) Φ M a (c.Θ a) T (finiteEquations (A i) F)
      let e t := ∑ i, (blur c Φ M a T (insert ((v, v), c.square.theta (v, v)) (E i))).len M G t + ε
      ∃ D ≥ C, (Formal.diag g D).Fits (sections _) 0 ∧ (∀ t ∈ 𝓓, (Formal.pi 0 D C).len M G t ≤ ε ∧ ∑ i, (blur c Φ M a T (finiteEquations (A i) F)).len M G t ≤ (Formal.diag g D).len M G t + (e t + ε)) ∧
        ∀ 𝓔 ⊆ 𝓓, ∀ w ≥ v, ∀ ρ, IsWeak M G 𝓔 w ρ → ρ (.diag g D) ≤ ∑ i, ρ ((blur c Φ M a (T - v) (E i)).twist v) + 2 * ∑ t ∈ 𝓔, e t := by
  obtain ⟨m, times⟩ := len_times fin
  lift ε to ℝ≥0 using pos.le
  obtain ⟨ζ, pζ, small⟩ := exists_pos_mul_lt (NNReal.coe_pos.1 pos) (κ.𝓒.index l * m * (1 + κ.𝓒.index l) * (ν / c.M.X.tower.v).toNNReal)
  have pv : 0 ≤ v := by linarith [κ.C_pos]
  filter_upwards [eventually_all.2 fun i => 𝓓.eventually_all.2 fun t _ => (spans i).eventually (t, T) (ENNReal.coe_pos.2 pζ)] with F near
  filter_upwards [eventually_partition (ν := ν) κ l big low top, eventually_hasRows M pa, eventually_all.2 fun i => eventually_finiteEquations_subset (κ.𝓒.coset l i) F,
    Formula.eventually_holds c.Q c.mem κ.𝓒 pv] with 𝓢 parts has mem holds Φ h E g C e
  choose f mf parts using parts Φ h
  have pow : c.square.theta (v, v) ∈ 𝓢.sec (v, v) := holds.power
  have le (i) : finiteEquations (A i) F ⊆ E i := fun _ m => ⟨⟨(spans i).sub m.1.1, m.1.2⟩, m.2⟩
  let B := blurRows (onX c) Φ M a (c.Θ a) T
  let I := Layer.img (Q := c.Q) (mem := c.mem) false Φ T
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
    rw [Layer.idealInDegree, iSup_union, iSup_range]; push_cast; rw [one_add_mul]
    refine ((𝕐).G.sup_le_add ..).trans (add_le_add ((Layer.excess_idealInDegree_image h top (mem j) mem' t).trans_le (le_trans (mul_le_mul' le_rfl ?_) near)) ?_)
    · exact Layer.excess_le_of_left_eq_zero (Layer.excess_gens_eq_zero_of_subset_mult (fun _ m => m.1.1) _)
    exact ((𝕐).G.iSup_le_sum ..).trans ((Finset.sum_le_sum fun i _ => (parts i j t _ mem').trans near).trans (by simp [ENNReal.ofReal]))
  replace tiny (t) (i : t ∈ 𝓓) : ∑ j, (Formal.mk 0 (D j) (C j)).len M G t ≤ ε :=
    (Finset.sum_le_sum fun j _ => tiny j i).trans (le_of_eq_of_le (by simp [mul_assoc]) (NNReal.coe_le_coe.2 small.le))
  have total (t) : ∑ j, (Formal.mk 0 {g} ({eqn ((v, v), c.square.theta (v, v))} ∪ D j)).len M G t ≤ e t := by
    refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun j _ => ?_) pos.le
    have sub : B (insert ((v, v), c.square.theta (v, v)) (E j)) ⊆ {eqn ((v, v), c.square.theta (v, v))} ∪ D j := by
      rintro _ (m | ⟨p, rfl | m, rfl⟩)
      exacts [.inr (.inl (.inl m)), .inl rfl, .inr (.inl (.inr ⟨p, m, rfl⟩))]
    have r := rows_union.2 ⟨rh, r j⟩
    exact len_mono fin rg r rg (r.mono sub) (within_of_subset le_rfl) (within_of_subset sub)
  have old (j) : Rows (C j) := (r j).mono (sub j)
  refine ⟨D, sub, fits_diag rg r le_rfl, fun t i => ⟨(len_pi fin r old).trans_le (tiny t i), ?_⟩, fun 𝓔 _ w le ρ b => ?_⟩
  · have one := le_len_diag (t := t) fin rg rh r le_rfl glued
    simp only [fun j => (within_of_subset subset_rfl).len (e := 0) (t := t) fin (r j) (r j), add_zero] at one
    have two := Finset.sum_le_sum (s := .univ) fun j _ => len_triangle (e := 0) (t := t) fin rg (r j) (old j)
    simp only [fun j => union_eq_left.2 (show C j ⊆ D j from sub j), Finset.sum_add_distrib] at two
    exact two.trans ((add_le_add (one.trans (add_le_add le_rfl (total t))) (tiny t i)).trans (add_assoc ..).le)
  exact (b.diag fin rg rh r glued (pv.trans le) ((zero_add v).trans_le le)).trans (add_le_add (Finset.sum_le_sum fun i _ =>
    weak_power h has b ⟨pv, le⟩ pow (finite_subfamily ..) (fun p m => ⟨mem i m, m.2⟩) (r i) subset_union_left) (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => total t) two_pos.le))

end FormsAsCovers.Summit.Robustness.Second

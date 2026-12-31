import Gln.GaussianModel.TensorProducts.CutsAndConvexity.Cuts

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.𝔸 Grand.Limit Real Ages Theory Finset

variable {I P ι J : Type} {r : I → ℕ} [Fintype I] [Setting I r P] {R Q B K : ι → ℝ} {𝒯 : Theory R P} {n k : ℕ} {c : ι → P → Chain n}
  {x H U : ι → P → ℝ} {N : ι → ℕ}

namespace Ages

theorem exists_min (h : 𝒯.Slim U) {a : J → ι → P → ℝ} (g : ∀ j, 𝒯.Good (a j)) (z : ∀ j i p, 0 ≤ a j i p) (s : Finset J) :
    ∃ W, 𝒯.Slim W ∧ ∀ i p t, t ≤ W i p ↔ t ≤ U i p ∧ ∀ j ∈ s, t ≤ a j i p := by
  induction s using cons_induction with
  | empty => exact ⟨U, h, by simp⟩
  | cons j s _ ih => obtain ⟨W, h, e⟩ := ih; exact ⟨_, h.min_good (g j) fun _ _ _ => z .., fun i p t => by simp [e]; tauto⟩

def Sees (c : Chain n) (x : ℝ) (N : ℕ) (ε U : ℝ) (T : Set (Fin k → Fin n → 𝔸)) (D : ℝ) : Prop :=
  D ≤ U ∧ (∀ t, ∀ v ∈ T, (∀ j, v j ∈ c.group 1 t) → min U (x - t) ≤ D) ∧ (0 < D → ∃ v ∈ T, ∀ j, ∃ u ∈ c.group 1 (x - D), Close N ε u (v j))

theorem IsCleanCutAtScale.ages_hat (h : IsCleanCutAtScale 𝒯 c K x H) {i p u e} {M : ℝ} (m : p ∈ 𝒯.good i) (a : 0 < ageOf (c i p) (x i p) u) (fine : 4 * K i ≤ M) (l : M * ‖u - e‖ ≤ 1) :
    ages (c i p) (x i p) (hat M e) = ageOf (c i p) (x i p) u := by
  rw [ages_eq_single (u := u), hat_eq_one (by rwa [real_located]), one_mul]
  intro u' b z
  have := of_hat z
  rw [real_located] at this
  exact h.eq m b a e (by nlinarith [norm_nonneg (u' - e)]) (by nlinarith [norm_nonneg (u - e)])

theorem IsCleanCutAtScale.exists_sees (h : IsCleanCutAtScale 𝒯 c K x H) (g : 𝒯.Good fun i p => H i p - x i p) (T : ι → Set (Fin k → Fin n → 𝔸)) (lev : 𝒯.IsLevel c N) (b : Bounded R B)
    (small : ∀ i, 16 * K i * exp (-B i) ≤ 1) (slim : 𝒯.Slim U) (hQ : Bounded R Q) (e : ι → Fin k → Euc (Fin n))
    (good : ∀ j, 𝒯.Good fun i p => ages (c i p) (x i p) (hat (4 * K i) (e i j)))
    (sub : ∀ i, ∀ v ∈ T i, ∀ j, (finite (v j) ∈ lattice (Fin n) 1 ∧ ‖real (v j)‖ ≤ Q i) ∧ real (v j) ≠ 0 ∧ 8 * K i * ‖real (v j) - e i j‖ ≤ 1) :
    ∃ D, 𝒯.Good D ∧ ∀ i, ∀ p ∈ 𝒯.good i, Sees (c i p) (x i p) (N i) (2 * exp (-B i)) (U i p) (T i) (D i p) := by
  let a (j i p) := ages (c i p) (x i p) (hat (4 * K i) (e i j))
  have a0 (j i p) : 0 ≤ a j i p := ages_nonneg fun _ => hat_nonneg
  obtain ⟨W, sW, iff⟩ := exists_min (a := a) slim good a0 univ
  choose s mem net using fun i => exists_boxes (lev.2 i).1 (exp_pos (-B i)) (T i) fun v m j => (sub i v m j).1
  choose A cv pl using fun j => (h.comp (Sigma.fst (β := (s ·)))).exists_plateau (isLevel_comp lev _) (v := fun k => k.2.1 j)
    ((hQ.comp _).of_nonneg (fun _ => norm_nonneg _) fun k => (sub k.1 _ (mem k.1 k.2.2) j).1.2) (b.comp _) fun k => by linarith [small k.1]
  have le {i p} (m : p ∈ 𝒯.good i) (j v) : 0 ≤ a j i p - A j ⟨i, v⟩ p := by
    refine sub_nonneg.2 ((le_or_gt _ 0).elim (·.trans (a0 ..)) fun pos => ?_)
    obtain ⟨u, l, le⟩ := (pl j ⟨i, v⟩ p m).ge pos
    replace l := l.le
    have := h.pos i
    rw [real_located] at l
    refine le.trans (h.ages_hat m (pos.trans_le le) le_rfl ?_).ge
    grw [norm_sub_le_norm_sub_add_norm_sub u (real (v.1 j)), l]; linarith [small i, (sub i _ (mem i v.2) j).2.2]
  choose D z top eq using fun i p => Ages.exists_top fun v : s i => W i p - ∑ j, (a j i p - A j ⟨i, v⟩ p)
  have up {i p} (m : p ∈ 𝒯.good i) : D i p ≤ U i p := by
    obtain e | ⟨v, e⟩ := eq i p <;> rw [e]
    exacts [slim.nonneg i p m, (sub_le_self _ (sum_nonneg fun j _ => le m j v)).trans ((iff ..).1 le_rfl).1]
  refine ⟨D, ?_, fun i p m => ⟨up m, fun t v mv gr => ?_, fun pos => ?_⟩⟩
  · obtain ⟨F, gF, cF, plus, -⟩ := sW.good.exists_good_cvx_add_sub
    obtain ⟨G, gG, cG, plus', -⟩ := (Good.sum (s := univ) fun j _ => good j).exists_good_cvx_add_sub
    refine Cvx.good_of_add_vertical (v := fun i p => F i p + (G i p + ∑ j, a j i p) + ∑ _ : Fin k, (H i p - x i p))
      (((cF.add plus').add (.sum (univ : Finset (Fin k)) fun _ => h.cvx)).of_sup (((plus.add cG).comp _).add (.sum univ cv)) .zero
        (fun i p _ => ⟨by linarith [z i p], fun v => ?_⟩) fun i p _ => (eq i p).imp (fun e => by linarith) (.imp fun v e => ?_))
      ((gF.add (gG.add (.sum fun j _ => good j))).add (.sum fun _ _ => g)) (slim.vertical.of_le fun i p m => (abs_of_nonneg (z i p)).trans_le (up m))
    · have := top i p v
      rw [sum_sub_distrib] at this; dsimp only; rw [sum_add_distrib]; linarith
    rw [sum_sub_distrib] at e; dsimp only; rw [sum_add_distrib]; linarith
  · obtain l | l := le_or_gt (x i p) t
    · exact min_le_of_right_le (by linarith [z i p])
    obtain ⟨w, mw, near⟩ := net i v mv
    have old (j) := le_ageOf (x := x i p) (sub i v mv j).2.1 ⟨v j, gr j, rfl, (sub i v mv j).1.1⟩
    have e (j) : a j i p = _ := h.ages_hat m ((sub_pos.2 l).trans_le (old j)) le_rfl (by linarith [(sub i v mv j).2.2])
    refine ((iff i p _).2 ⟨min_le_left .., fun j _ => min_le_of_right_le ((old j).trans (e j).ge)⟩).trans
      (((le_sub_self_iff _).2 (sum_nonpos fun j _ => sub_nonpos.2 ((e j).trans_le ((pl j ⟨i, w, mw⟩ p m).le ?_)))).trans (top i p ⟨w, mw⟩))
    simpa using ((h.sharp.off lev m).located (h.clean m t l).1 (gr j) (sub i v mv j).1.1 (sub i v mv j).2.1).trans (near j)
  obtain ⟨v, e⟩ := (eq i p).resolve_left pos.ne'
  refine ⟨v, mem i v.2, fun j => ?_⟩
  have : D i p ≤ A j ⟨i, v⟩ p := by linarith [single_le_sum (fun j _ => le m j v) (mem_univ j), ((iff i p _).1 le_rfl).2 j (mem_univ j)]
  obtain ⟨u, l, le⟩ := (pl j ⟨i, v⟩ p m).ge (pos.trans_le this)
  exact ⟨_, (c i p).group_mono 1 (sub_le_sub_left (this.trans le) _) (located_mem_of_ageOf (pos.trans_le (this.trans le))).2, l⟩

end Ages

theorem Theory.IsCut.exists_detector (h : 𝒯.IsCut c Q x) {k : ℕ} (T : ι → Set (Fin k → Fin n → 𝔸)) (a : 𝒯.IsLevel c N) (b : Bounded R B) (s : 𝒯.Slim U)
    (sub : ∀ i, ∀ v ∈ T i, ∀ j, finite (v j) ∈ lattice (Fin n) 1 ∧ real (v j) ≠ 0 ∧ ‖real (v j)‖ + 1 ≤ Q i) :
    ∃ D, 𝒯.Slim D ∧ ∀ i, ∀ p ∈ 𝒯.good i, D i p ≤ U i p ∧ (∀ t, ∀ v ∈ T i, (∀ j, v j ∈ (c i p).group 1 t) → min (U i p) (x i p - t) ≤ D i p) ∧
      (0 < D i p → ∃ v ∈ T i, ∀ j, ∃ u ∈ (c i p).group 1 (x i p - D i p), Close (N i) (exp (-B i)) u (v j)) := by
  obtain ⟨K, H, t, g⟩ := h.exists_timely
  have := t.bounded
  obtain ⟨S, net⟩ := exists_cells n (h.bounded.sub (.const 1)) ((Bounded.const 8).mul t.bounded) fun i => by linarith [t.pos i]
  let L (i) := Fintype.piFinset fun _ : Fin k => S i
  let B' (i) := max (B i + log 2) (16 * K i)
  have small (i) : 16 * K i * exp (-B' i) ≤ 1 := by
    rw [exp_neg, mul_inv_le_iff₀ (exp_pos _)]; linarith [add_one_le_exp (B' i), show 16 * K i ≤ B' i from le_max_right ..]
  obtain ⟨D, good, sees⟩ := (t.comp (Sigma.fst (β := (L ·)))).exists_sees (g.comp _) (fun e => {v ∈ T e.1 | ∀ j, 8 * K e.1 * ‖real (v j) - e.2.1 j‖ ≤ 1})
    (isLevel_comp a _) (Bounded.comp (f := B') (by unfold B'; bounded) _) (small ·.1) (s.comp _) (h.bounded.comp _) (·.2.1)
    (fun j => (h.comp _).good_ages (rough_hat (((Bounded.const 4).mul t.bounded).comp Sigma.fst) (fun e => by linarith [t.one_le e.1])
      fun e => by linarith [net.le e.1 _ (Fintype.mem_piFinset.1 e.2.2 j)]))
    fun e v m j => let ⟨a, b, c⟩ := sub e.1 v m.1 j; ⟨⟨a, by linarith⟩, b, m.2 j⟩
  obtain ⟨E, slim, top⟩ := Slim.exists_top (s := L) (by simpa [L] using net.card.pow k) good s fun e p m => (sees e p m).1
  refine ⟨E, slim, fun i p m => ⟨?_, fun t v mv gr => ?_, fun pos => ?_⟩⟩
  · obtain e | ⟨v, e⟩ := (top i p).2 <;> rw [e]
    exacts [s.nonneg i p m, (sees ⟨i, v⟩ p m).1]
  · choose e me l using fun j => net.covers i (real (v j)) (le_sub_iff_add_le.2 (sub i v mv j).2.2)
    exact ((sees ⟨i, e, Fintype.mem_piFinset.2 me⟩ p m).2.1 t v ⟨mv, l⟩ gr).trans ((top i p).1 _)
  obtain ⟨v, e⟩ := (top i p).2.resolve_left pos.ne'
  rw [e] at pos ⊢
  obtain ⟨w, mw, near⟩ := (sees ⟨i, v⟩ p m).2.2 pos
  refine ⟨w, mw.1, fun j => (near j).imp fun u => .imp_right (·.mono ?_)⟩
  dsimp only; grw [← show B i + log 2 ≤ B' i from le_max_left .., neg_add', exp_sub, exp_log two_pos]; linarith

end GaussianTensorProducts

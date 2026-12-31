import Gln.GaussianModel.SteinbergForms.Lifting.Toric.RationalWeights
import Gln.GaussianModel.SteinbergForms.Lifting.Toric.FanBlowup

noncomputable section
namespace SteinbergForms.Lifting.Toric
open CategoryTheory Limits RamanujanBound Finset Degrees Exp Scheme
open scoped NNRat

variable {n : ℕ} {Y : Scheme n} {C : LenCat ℚ} {N : Y.forms.Mod C} {q κ W : ℕ} {S : Fin 2 → Finset (Fin n)} {δ ε : ℚ≥0} {s : Y.B} {e : Exp n}

theorem nn_smul (t : ℚ≥0) (g : Class n) : t • g = (t : ℚ) • g := (NNRat.cast_smul_eq_nnqsmul ℚ t g).symm

macro "classes" : tactic =>
  `(tactic| (simp -failIfUnchanged only [cls.map_add, cls.map_smul, nn_smul, Bool.cond_not, Bool.cond_true, Bool.cond_false] <;> (try push_cast) <;> module))

theorem rees_congr {g g'} (h : s ∈ rees Y g) (e : g = g' := by classes) : s ∈ rees Y g' := e ▸ h

theorem mono_smul_rees {g : Class n} (d : signed e.deg = g.1) (l : g.2 ≤ lin e) (t : ℚ≥0) : Y.mono (t • e) ∈ rees Y (t • g) :=
  rees_anti (mono_rees Y _) (by simp [cls_apply, d]) fun v => by simpa [cls_apply, NNRat.smul_def] using mul_le_mul_of_nonneg_left (l v) t.cast_nonneg

variable (n q) in
def terms : Class n := (signed ![(q : ℚ≥0), 1], fun v => ⨅ i, lin (term q i) v)

theorem term_rees (t : ℚ≥0) (i) : Y.mono (t • term q i) ∈ rees Y (t • terms n q) :=
  mono_smul_rees (congrArg _ (deg_term q i)) (fun v => ciInf_le (f := fun i => lin (term q i) v) (Set.finite_range _).bddBelow i) t

variable (q κ ε N) in
def Incident : Prop := ∀ i, ∃ s ∈ multiples (fun k : {k // k ≠ i} => ε • term q k.1) (rees Y ((κ * ε) • terms n q)),
  Y.mono (((κ + 1) * ε) • term q i) - s ∈ ann N (((κ + 1) * ε) • term q i).deg

theorem sub_ann (h : Y.mono e - s ∈ ann N e.deg) (m : Exp n) : Y.mono (m + e) - Y.mono m * s ∈ ann N (m + e).deg := by
  rw [Y.mono_add, ← mul_sub, deg_add]; exact mul_ann (Y.mono_sec m) h

theorem span_map (f : Y.B →ₗ[ℚ] Y.B) {T} {J : Submodule ℚ Y.B} (m : s ∈ Submodule.span ℚ T) (h : ∀ t ∈ T, f t ∈ J) : f s ∈ J :=
  (Submodule.span_le (p := J.comap f)).2 h m

variable [NeZero n]

theorem Incident.mono (h : Incident N q κ δ) (p : 0 < δ) (l : δ ≤ ε) : Incident N q (2 * n * (κ + 1)) ε := fun i => by
  obtain ⟨s, ms, z⟩ := h i
  let mix := Fintype.linearCombination ℚ≥0 (term (n := n) q)
  have hmix a : Y.mono (mix a) ∈ rees Y ((∑ k, a k) • terms n q) := by
    rw [Fintype.linearCombination_apply]
    induction (univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => simpa [Y.mono_zero] using one_rees Y
    | cons k _ _ h => rw [sum_cons, sum_cons, Y.mono_add, add_smul]; exact rees_mul (term_rees ..) h
  obtain ⟨c, m, rfl⟩ := mem_multiples.1 ms; set s := ∑ k : {k // k ≠ i}, Y.mono (δ • term q k.1) * c k with hs
  have sec : s ∈ Y.sec (((κ + 1) * δ) • term q i).deg := rees_le Y (g := ((κ + 1) * δ) • terms n q) (by rw [deg_smul, map_smul, deg_term]; rfl)
    (sum_mem fun k _ => rees_congr (rees_mul (term_rees δ k.1) (m k)))
  have pow (j : ℕ) : Y.mono (j • ((κ + 1) * δ) • term q i) - s ^ j ∈ ann N (j • ((κ + 1) * δ) • term q i).deg ∧ s ^ j ∈
      Submodule.span ℚ {x | ∃ a, ∃ c ∈ rees Y ((j * κ * δ) • terms n q), a i = 0 ∧ ∑ k, a k = j * δ ∧ x = Y.mono (mix a) * c} := by
    induction j with
    | zero => exact ⟨by simp [Y.mono_zero], Submodule.subset_span ⟨0, 1, by simp [one_rees, Y.mono_zero]⟩⟩
    | succ j h =>
      constructor
      · have := sub_ann z (j • ((κ + 1) * δ) • term q i); rw [succ_nsmul]; rw [deg_add] at this ⊢
        convert add_mem this (ann_mul h.1 sec) using 1; simp only [sub_mul, pow_succ, sub_add_sub_cancel]
      rw [pow_succ]; apply span_map (.mulRight ℚ s) h.2
      rintro _ ⟨a, t, mt, z, e, rfl⟩
      simp only [LinearMap.mulRight_apply, hs, mul_sum]
      exact sum_mem fun k _ => Submodule.subset_span ⟨a + Pi.single k.1 δ, t * c k, rees_congr (rees_mul mt (m k)), by simp [z, k.2.symm],
        by simp [sum_add_distrib, e, add_mul], by rw [(Y.mono_comm _ t).symm.mul_mul_mul_comm]; simp [mix, Y.mono_add]⟩
  obtain ⟨j, lo, hi⟩ : ∃ j : ℕ, ε ≤ j * δ ∧ j * δ ≤ 2 * ε := ⟨⌈ε / δ⌉₊, (div_le_iff₀ p).1 (Nat.le_ceil _), by
    grw [Nat.ceil_lt_add_one zero_le, add_mul, div_mul_cancel₀ _ p.ne', one_mul, two_mul, l]⟩
  obtain ⟨t, et⟩ := exists_add_of_le (show (n * (κ + 1) * (j * δ) : ℚ≥0) ≤ 2 * n * (κ + 1) * ε + ε from le_add_right (by grw [hi]; exact le_of_eq (by ring)))
  refine ⟨Y.mono (t • term q i) * s ^ (n * j), span_map (.mulLeft ℚ _) (pow _).2 ?_, ?_⟩
  · rintro _ ⟨a, c, m, z, e, rfl⟩
    obtain ⟨k, -, big⟩ : ∃ k ∈ univ, ε ≤ a k := exists_le_of_sum_le univ_nonempty (by simp [e, mul_assoc]; gcongr)
    obtain ⟨b, rfl⟩ := exists_add_of_le (show Pi.single k ε ≤ a from fun l => by by_cases h : l = k <;> simp [h, big])
    simp only [LinearMap.mulLeft_apply, map_add, Y.mono_add, mul_assoc (Y.mono _)]
    rw [(Y.mono_comm ..).left_comm, Fintype.linearCombination_apply_single]
    refine mul_mem_multiples (⟨k, by rintro rfl; exact (p.trans_le (l.trans big)).ne' z⟩ : {k // k ≠ i})
      (rees_congr (rees_mul (term_rees t i) (rees_mul (hmix b) m)) ?_)
    simp only [← add_smul]; congr 1; simp [sum_add_distrib] at e; push_cast; linear_combination e + et.symm
  · convert sub_ann (pow (n * j)).1 (t • term q i) using 3 <;> match_scalars <;> linear_combination et

variable (S q κ ε N) in
structure Stratum : Prop where
  incident {δ : ℚ≥0} : ε ≤ δ → Incident N q κ δ
  dead {k : Fin 2} {i : Fin n} : i ∉ S k → IsAnnihilatedByMonomial N (ε • coord k i)

omit [NeZero n] in
theorem Stratum.bad (h : Stratum N q κ S ε) (b : Bad S e) (l : ε ≤ δ) : IsAnnihilatedByMonomial N (δ • e) :=
  let ⟨_, _, m, o⟩ := b; (h.dead m).mono (smul_coord_le.2 (l.trans (le_mul_of_one_le_right zero_le o)))

theorem mono_deep {g : Class n} {f} (d : signed e.deg = g.1) (p : 0 ≤ f) (l : g.2 + f ≤ lin e) :
    Y.mono (((κ + 1) * ε) • e) ∈ rees Y (((κ + 1) * ε) • g + ε • (0, f)) := by
  rw [add_mul, one_mul, add_smul _ _ e, Y.mono_add]
  exact rees_congr (rees_mul (mono_smul_rees d ((le_add_of_nonneg_right p).trans l) _) (mono_smul_rees (g := g + (0, f)) (by simpa) l _))

theorem Stratum.deep [NeZero q] (h : Stratum N q κ S ε) {g : Class n} {f} (d : signed e.deg = g.1) (p : 0 ≤ f) (k : Deep S q g.2 f e) :
    ∃ s ∈ rees Y (((κ + 1) * ε) • g + ε • (0, f)), Y.mono (((κ + 1) * ε) • e) - s ∈ ann N (((κ + 1) * ε) • e).deg := by
  obtain b | l | ⟨i, m, rfl, a, b⟩ := k
  · exact ⟨0, zero_mem _, by rw [sub_zero]; exact h.bad b (le_mul_of_one_le_left zero_le le_add_self)⟩
  · exact ⟨_, mono_deep d p l, by simp⟩
  obtain ⟨s, ms, z⟩ := h.incident le_rfl i; obtain ⟨c, mem, rfl⟩ := mem_multiples.1 ms
  refine ⟨Y.mono (((κ + 1) * ε) • m) * ∑ k with k.1 ∈ S 0 ∩ S 1, Y.mono (ε • term q k.1) * c k, ?_, ?_⟩
  · rw [mul_sum]; refine sum_mem fun k o => ?_
    have u : Y.mono ((κ * ε) • m) * c k ∈ rees Y ((κ * ε) • g) :=
      rees_anti (g := (κ * ε) • (cls m + terms n q)) (rees_congr (rees_mul (mono_rees Y _) (mem k))) 
        (by simp only [Prod.smul_fst, ← d, deg_add, map_add, deg_term]; rfl) fun v => by
        simp only [Prod.smul_snd, Pi.smul_apply, NNRat.smul_def]; gcongr
        exact sub_le_iff_le_add'.1 (le_ciInf fun k => by simpa [cls_apply, add_comm] using a k v)
    convert rees_mul (mono_smul_rees (g := g + (0, f)) (by simp [← d, deg_term]) (b k (mem_erase.2 ⟨k.2, (mem_filter.1 o).2⟩)) ε) u using 1
    · congr 1; classes
    · simp only [← mul_assoc, ← Y.mono_add]; congr 2; module
  rw [smul_add]; refine sub_ann ?_ _
  rw [← sum_filter_add_sum_filter_not univ (·.1 ∈ S 0 ∩ S 1), ← sub_sub] at z
  refine (Submodule.sub_mem_iff_left _ (sum_mem fun k o => ?_)).1 z
  convert ann_mul (h.bad (bad_term q (mem_filter.1 o).2) le_rfl) (rees_le Y (signed.map_smul ..) (mem k)) using 2
  simp only [deg_smul, deg_term]; module

variable (S N W) in
def Flat (u σ : Weight) (c : ℝ) : Prop := ∀ b v (e : Exp n), weight b ≤ W → Good S e → v + e.deg ≤ σ →
  isoError (N.act (weight b + u + v) (weight b + u + v + e.deg) (Y.mono e)) ≤ c

omit [NeZero n] in
theorem Good.sum {ι : Type} {I : Finset ι} {m : ι → Exp n} (h : ∀ i, Good S (m i)) : Good S (∑ i ∈ I, m i) := fun k j p => by simp [h _ k j p]

omit [NeZero n] in
theorem Good.smul (h : Good S e) (t : ℚ≥0) : Good S (t • e) := fun k j p => by simp [h k j p]

theorem Flat.homology {u σ c} (h : Flat N W S u σ c) (reg : Segre W N) {r D : ℕ} (lr : r ≤ W) (lD : D ≤ W) {o m : Fin r → Exp n} {d}
    (eo : ∀ k, (o k).deg = D) (em : ∀ k, (m k).deg = d) (cases : ∀ k, Good S (m k) ∨ IsAnnihilatedByMonomial N (m k))
    (all : ∀ i j, ∃ k, o k = pure D i j ∧ Good S (m k)) {b v} (lb : weight b + r • (D : Weight) ≤ W) (lv : v + r • d ≤ σ) (le : weight b + u + v ≤ W) :
    N.homology (fun j => weight b + u + v + j • (D + d)) (fun k => Y.mono (o k + m k)) ≤ 2 ^ r * c := by
  classical
  obtain ⟨k₀, -, g₀⟩ := all 0 0
  let μ k := if Good S (m k) then m k else m k₀
  let y k := if Good S (m k) then Y.mono (o k) else 0
  have deg (I : Finset (Fin r)) : (∑ k ∈ I, μ k).deg = #I • d :=
    (map_sum (⟨⟨Exp.deg, deg_zero⟩, deg_add⟩ : Exp n →+ Weight) ..).trans (by simp [μ, apply_ite Exp.deg, em])
  have z := reg D y lr lD (fun k => ite_mem.2 ⟨fun _ => eo k ▸ Y.mono_sec _, by simp⟩) (fun k s => by by_cases h : Good S (m k) <;> simp [y, h, Y.mono_comm])
    (fun i j => (all i j).imp fun k h => by simp [y, h]) _ le
  have := le_of_abs_le <| homology_near N N (fun j => weight b + u + v + j • (D : Weight)) (fun j => weight b + u + v + j • (D + d)) y
    (fun k => Y.mono (o k + m k)) (fun I => N.act _ _ (Y.mono (∑ k ∈ I, μ k))) fun K k p => by
      have step : weight b + u + v + #(K.erase k) • (D + d) + (o k + m k).deg = weight b + u + v + #K • (D + d) := by
        rw [← card_erase_add_one p, deg_add, eo, em]; module
      by_cases g : Good S (m k) <;> simp only [y, g, ↓reduceIte]
      · rw [act_act N (Y.mono_sec _) (Y.mono_sec _) (by rw [← card_erase_add_one p, eo]; module) (by rw [deg]; module),
          act_act N (Y.mono_sec _) (Y.mono_sec _) (by rw [deg]; module) step, ← Y.mono_add, ← Y.mono_add, ← add_sum_erase _ _ p]
        congr 2; simp only [μ, g, ↓reduceIte]; abel
      · rw [Mod.act_zero, zero_comp, ← step, (((cases k).resolve_left g).mono le_add_self).2, comp_zero]
  rw [z, sub_zero] at this
  refine this.trans ((sum_le_card_nsmul _ _ c fun I _ => ?_).trans (by simp))
  have w : weight (b + #I • (D : Fin 2 → ℕ)) = weight b + #I • (D : Weight) := by ext1; simp
  have l := card_finset_fin_le I
  have := h _ v (∑ k ∈ I, μ k) (w.trans_le (le_trans (by gcongr) lb)) (.sum fun k => by by_cases g : Good S (m k) <;> simp [μ, g, g₀])
    (le_trans (by rw [deg]; gcongr) lv)
  rwa [w, deg, add_right_comm _ _ u, add_right_comm _ _ v, add_assoc _ (#I • _), ← smul_add] at this

end SteinbergForms.Lifting.Toric

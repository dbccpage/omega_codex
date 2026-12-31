import Gln.GaussianModel.Ramanujan.Labels.Mixtures.ConcaveDeficiency
import Gln.GaussianModel.Ramanujan.Labels.Tests
import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism

noncomputable section

namespace RamanujanBound.Labels

open GaussianFoundations Maass Real Finset Lin.Sub
open GaussianFoundations.Flag (Integrates)

variable {L : Lin} [Tensor L] {U : Type} [Fintype U] {S : Set Site} {F F' Z : L.Sub Unit} {b : ℕ}

namespace Whole

variable (α ψ : Whole L)

theorem step_eq_bot {r : ℕ} (l : α.N ≤ r) : α.step r = ⊥ := le_bot_iff.1 (α.last ▸ α.antitone l)

def sum (φ : ℝ → ℝ) (Z : L.Sub Unit) : ℝ := ∑ r ∈ range α.N, (φ (r + 1) - φ r) * rk (α.step r ⊓ Z)

theorem sum_eq {n : ℕ} (l : α.N ≤ n) (φ Z) : α.sum φ Z = ∑ r ∈ range n, (φ (r + 1) - φ r) * rk (α.step r ⊓ Z) :=
  sum_subset (range_mono l) fun r _ h => by simp [α.step_eq_bot (r := r) (by simpa using h)]

theorem sum_linear (c : ℝ) : α.sum (c * ·) Z = c * α.mass Z := by simp [sum, mass, mul_add, mul_sum]

theorem mass_eq {n : ℕ} (l : α.N ≤ n) : α.mass Z = ∑ r ∈ range n, rk (α.step r ⊓ Z) := by simpa [sum, mass] using α.sum_eq l id Z

theorem peak_eq [Complete L] {c t : ℝ} (l : 0 ≤ c) (pos : 0 < t) : peak (fun Z => c * α.mass Z) t = α.sum (fun x => max (c * x) t) ⊤ := by
  have sub (Z) : c * α.mass Z = α.sum (fun x => max (c * x) t) Z + α.sum (fun x => min (c * x) t) Z := by
    simp only [← sum_linear, sum, ← sum_add_distrib, ← add_mul, sub_add_sub_comm, max_add_min, add_sub_add_right_eq_sub]
  have tele (n : ℕ) : ∑ r ∈ range n, (min (c * (r + 1)) t - min (c * r) t) = min (c * n) t := by simpa [pos.le] using sum_range_sub (fun r : ℕ => min (c * r) t) n
  refine le_antisymm ?_ ?_
  · rw [peak, sub]; generalize mixture (L := L) (ι := Unit) _ _ = Z
    have a : α.sum (fun x => max (c * x) t) Z ≤ α.sum (fun x => max (c * x) t) ⊤ :=
      sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (rk_mono (by simp)) (sub_nonneg.2 (by dsimp only; gcongr; simp))
    have b : α.sum (fun x => min (c * x) t) Z ≤ min (c * α.N) t * rk Z := by
      rw [← tele, sum_mul]; exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (rk_mono (by simp)) (sub_nonneg.2 (by dsimp only; gcongr; simp))
    nlinarith [min_le_right (c * α.N) t, rk_nonneg Z]
  obtain rfl | l := l.eq_or_lt
  · simpa [sum] using (α.isMass.mul le_rfl).peak_nonneg t
  obtain ⟨k, lo, hi⟩ : ∃ k : ℕ, c * k ≤ t ∧ t ≤ c * (k + 1) :=
    ⟨⌊t / c⌋₊, (le_div_iff₀' l).1 (Nat.floor_le (by positivity)), (div_le_iff₀' l).1 (Nat.lt_floor_add_one _).le⟩
  refine le_trans (le_of_eq ?_) ((α.isMass.mul l.le).le_peak t (α.step k))
  have e := (tele (α.N + (k + 1))).trans (min_eq_right (hi.trans (by gcongr; simp)))
  rw [sub, ← congrArg (· * rk (α.step k)) e]; simp only [α.sum_eq (Nat.le_add_right _ (k + 1)), sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun r _ => ?_
  obtain h | rfl | h := lt_trichotomy r k
  · have : c * (r + 1) ≤ t := le_trans (by gcongr; exact_mod_cast h) lo
    simp [α.antitone h.le, this, show c * r ≤ t by linarith]
  · simp
  · have : t ≤ c * r := hi.trans (by gcongr; exact_mod_cast h)
    simp [α.antitone h.le, this, show t ≤ c * (r + 1) by linarith]

def mul : Whole L where
  step r := (range ψ.N).sup fun b => α.step (r / (b + 1)) ⊓ ψ.step b
  antitone _ _ l := sup_mono_fun fun _ _ => inf_le_inf_right _ (α.antitone (Nat.div_le_div_right l))
  N := α.N * ψ.N
  last := (Finset.sup_eq_bot_iff ..).2 fun b m => by
    rw [α.step_eq_bot ((Nat.le_div_iff_mul_le b.succ_pos).2 (Nat.mul_le_mul_left _ (mem_range.1 m))), bot_inf_eq]

structure Value (F F' : L.Sub Unit) (b : ℕ) : Prop where
  le : b ≤ ψ.N
  full : ∀ r < b, F' ≤ ψ.step r ⊔ F
  empty : ψ.step b ⊓ F' ≤ F

theorem refine {ψ : U → Whole L} (o : ∀ u r, On S ((ψ u).step r)) {Q : L.Sub Unit → L.Sub Unit → Prop}
    (trans : ∀ F G H, F ≤ G → G ≤ H → Q F G → Q G H → Q F H)
    (base : ∀ F F', On S F → On S F' → F ≤ F' → ∀ b : U → ℕ, (∀ u, (ψ u).Value F F' (b u)) → Q F F') : ∀ F F', On S F → On S F' → F ≤ F' → Q F F' := by
  classical
  suffices ∀ s : Finset (L.Sub Unit), (∀ X ∈ s, On S X) → (∀ F F', On S F → On S F' → F ≤ F' → (∀ X ∈ s, F' ≤ X ⊔ F ∨ X ⊓ F' ≤ F) → Q F F') →
      ∀ F F', On S F → On S F' → F ≤ F' → Q F F' by
    refine this (univ.biUnion fun u => (range (ψ u).N).image (ψ u).step) (by grind) fun F F' a a' l h => ?_
    have last (u) : (ψ u).step (ψ u).N ⊓ F' ≤ F := by simp [(ψ u).last]
    have ex (u) : ∃ b, (ψ u).step b ⊓ F' ≤ F := ⟨_, last u⟩
    refine base F F' a a' l (fun u => Nat.find (ex u)) fun u => ⟨Nat.find_le (last u), fun r k => (h _ ?_).resolve_right (Nat.find_min _ k), Nat.find_spec (ex u)⟩
    exact mem_biUnion.2 ⟨u, mem_univ _, mem_image_of_mem _ (mem_range.2 (k.trans_le (Nat.find_le (last u))))⟩
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert X s _ ih =>
    simp only [forall_mem_insert]
    refine fun o h => ih o.2 fun F F' a a' l k => ?_
    have m := (On S).sup ((On S).inf o.1 a') a
    exact trans F (X ⊓ F' ⊔ F) F' (by order) (by order) (h _ _ a m (by order) ⟨.inl (by order), fun Y i => (k Y i).imp (fun _ => by order) fun _ => by order⟩)
      (h _ _ m a' (by order) ⟨.inr (by order), fun Y i => (k Y i).imp (fun _ => by order) fun _ => by order⟩)

variable {α ψ}

theorem Value.mass_sub (h : ψ.Value F F' b) (l : F ≤ F') : ψ.mass F' - ψ.mass F = b * (rk F' - rk F) := by
  rw [mass, mass, ← sum_sub_distrib, ← sum_subset (range_mono h.le), sum_congr rfl (g := fun _ => rk F' - rk F)]
  · simp [mul_sub]
  · intro r m; simpa using (piece_le (X := ψ.step r) (X' := ⊤) l (by simp)).antisymm (piece_le l (by simpa using h.full r (mem_range.1 m)))
  · intro r _ m; have := ψ.antitone (show b ≤ r by simpa using m); have := h.empty
    rw [sub_eq_zero]; congr 1; order

theorem Value.piece (h : ψ.Value F F' b) (o : ∀ r, On S (α.step r)) (o' : ∀ r, On Sᶜ (ψ.step r)) (a : On Sᶜ F) (a' : On Sᶜ F') (l : F ≤ F') :
    (∀ φ, (α.mul ψ).sum φ F' - (α.mul ψ).sum φ F = (rk F' - rk F) * α.sum (fun x => φ (b * x)) ⊤) ∧
      ∀ Z, F ≤ Z → Z ≤ F' → (α.mul ψ).mass Z - (α.mul ψ).mass F ≤ b * (α.mass Z - α.mass F) := by
  obtain ⟨A, e⟩ : ∃ A : ℕ → L.Sub Unit, ∀ r, A r = if b = 0 then ⊥ else α.step (r / b) := ⟨_, fun _ => rfl⟩
  have on (r) : On S (A r) := by rw [e]; split_ifs; exacts [(On S).bot, o _]
  have pow (X : L.Sub Unit) : X.pow Unit = X := by ext; simp [Unique.forall_iff]
  have upper (r) : (α.mul ψ).step r ⊓ F' ≤ A r ⊔ F := by
    have : (α.mul ψ).step r ≤ A r ⊔ ψ.step b := by
      dsimp only [mul]; refine Finset.sup_le fun c _ => ?_
      obtain k | k := lt_or_ge c b
      · rw [e, ite_eq_right (by omega)]; exact inf_le_left.trans (le_sup_of_le_left (α.antitone (Nat.div_le_div_left k c.succ_pos)))
      · exact inf_le_right.trans (le_sup_of_le_right (ψ.antitone k))
    have d := inf_sup_pow (On.indep_compl (on r) (o' b)).symm (On.indep_compl (on r) a').symm
    rw [pow] at d; have := h.empty; order
  have lower (r) : A r ⊓ F' ≤ (α.mul ψ).step r ⊔ F := by
    obtain _ | c := b; · simp [e]
    grw [h.full c c.lt_succ_self, (On.indep_compl (on r) (o' c)).inf_sup (On.indep_compl (on r) a), e, ite_eq_right c.succ_ne_zero]
    exact sup_le_sup (le_sup (f := fun b => α.step (r / (b + 1)) ⊓ ψ.step b) (mem_range.2 h.le)) inf_le_right
  have total (φ : ℝ → ℝ) (Z) : ∑ r ∈ range (α.mul ψ).N, (φ (r + 1) - φ r) * rk (A r ⊓ Z) = α.sum (fun x => φ (b * x)) Z := by
    obtain rfl | p := b.eq_zero_or_pos; · simp [e, sum]
    rw [← sum_subset (range_mono (show α.N * b ≤ (α.mul ψ).N from Nat.mul_le_mul_left _ h.le))
      fun r _ k => by simp [e, α.step_eq_bot ((Nat.le_div_iff_mul_le (y := r) p).2 (by simpa using k))], sum]
    induction α.N with
    | zero => simp
    | succ n ih =>
      rw [add_one_mul, sum_range_add, ih, sum_range_succ, add_right_inj, sum_congr rfl fun r m => by
        rw [e, ite_eq_right p.ne', Nat.div_eq_of_lt_le (k := n) (by omega) (by rw [add_one_mul]; simpa using m)], ← sum_mul]
      congr 1; simpa [add_assoc, mul_add, mul_comm] using sum_range_sub (fun r : ℕ => φ (n * b + r)) b
  refine ⟨fun φ => ?_, fun Z k k' => ?_⟩
  · rw [← total, sum, sum, mul_sum, ← sum_sub_distrib]; congr! 1 with r
    rw [← mul_sub, (piece_le l (upper r)).antisymm (piece_le l (lower r)), (On.indep_compl (on r) a).rk_inf, (On.indep_compl (on r) a').rk_inf, inf_top_eq]; ring
  · have t (Z) : ∑ r ∈ range (α.mul ψ).N, rk (A r ⊓ Z) = b * α.mass Z := by simpa [sum_linear] using total id Z
    rw [mul_sub, ← t, ← t, mass, mass, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_le_sum fun r _ => piece_le k ((inf_le_inf_left _ k').trans (upper r))

theorem mass_mul (o : ∀ r, On S (α.step r)) (o' : ∀ r, On Sᶜ (ψ.step r)) : (α.mul ψ).mass ⊤ = α.mass ⊤ * ψ.mass ⊤ := by
  simpa [(isMass _).bot] using refine (ψ := fun _ : Unit => ψ) (Q := fun F F' => (α.mul ψ).mass F' - (α.mul ψ).mass F = α.mass ⊤ * (ψ.mass F' - ψ.mass F))
    (fun _ => o') (by grind) (fun F F' a a' l b h => by
      have := ((h ()).piece o o' a a' l).1 (1 * ·)
      simp only [← mul_assoc, sum_linear] at this; rw [(h ()).mass_sub l]; linarith) ⊥ ⊤ (On _).bot (On _).top bot_le

end Whole

variable [Complete L] [IsRich L] {α ψ : U → Whole L} {p : U → ℝ}

theorem piece_le_peak (c : S.Countable) (o : ∀ u r, On S ((α u).step r)) (pos : 0 ≤ p) (a : On Sᶜ F) (a' : On Sᶜ F') (l : F ≤ Z) (l' : Z ≤ F') {t : ℝ} (ht : 0 ≤ t) :
    ∑ u, p u * ((α u).mass Z - (α u).mass F) - t * (rk Z - rk F) ≤ (rk F' - rk F) * peak (fun Z => ∑ u, p u * (α u).mass Z) t := by
  have h := isMass_family α pos
  have on : On S (mixture (fun Z => ∑ u, p u * (α u).mass Z) t) := (h.supermodular t).on_greatestMax c fun g f X _ => ⟨trivial, by
    have this (u r) : rk ((α u).step r ⊓ perm g X) = rk ((α u).step r ⊓ X) := by rw [← (perm g).rk_eq (_ ⊓ X), Hom.map_inf, On.fixed (o u r) f]
    simp [Whole.mass, this]⟩
  obtain ⟨C, -, oc, i⟩ := rich_top.exists_isCompl_off auxiliaryOperator_top c a
  obtain ⟨D, -, od, j⟩ := rich_top.exists_isCompl_off auxiliaryOperator_top c a'
  have od := (On _).sup a od
  have best := h.le_peak t (Z ⊓ C ⊔ mixture (fun Z => ∑ u, p u * (α u).mass Z) t ⊓ (F ⊔ D))
  rw [peak] at best ⊢; generalize mixture (fun Z => ∑ u, p u * (α u).mass Z) t = ρ at *
  have zero : Z ⊓ C ⊓ (ρ ⊓ (F ⊔ D)) = ⊥ := by have := sup_inf_assoc_of_le D (l.trans l'); have := i.inf_eq_bot; have := j.inf_eq_bot; order
  have super := h.super (Z ⊓ C) (ρ ⊓ (F ⊔ D))
  have e : ∑ u, p u * (α u).mass (ρ ⊓ (F ⊔ D)) = (∑ u, p u * (α u).mass ρ) * rk (F ⊔ D) := by
    simp only [Whole.mass, ← inf_assoc, fun u r => (On.indep_compl ((On S).inf (o u r) on) od).rk_inf, sum_mul, mul_assoc]
  have ri := rk_add_of_isCompl i; have rj := rk_add_of_isCompl j; have rd := rk_sup_add_inf F D; have rz := rk_sup_add_inf Z C
  rw [(j.disjoint.mono_left (l.trans l')).eq_bot, rk_bot] at rd; rw [(i.codisjoint.mono_left l).eq_top, rk_top] at rz
  rw [Nat.card_unique, Nat.cast_one] at ri rj rz
  have : ∑ u, p u * ((α u).mass Z - (α u).mass F) ≤ ∑ u, p u * (α u).mass (Z ⊓ C) := sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (by
    simp only [Whole.mass, ← sum_sub_distrib]; refine sum_le_sum fun r _ => ?_
    have := (IsMass.meet ((α u).step r)).super Z C
    rw [(i.codisjoint.mono_left l).eq_top, inf_top_eq, (On.indep_compl (o u r) oc).rk_inf] at this
    rw [(On.indep_compl (o u r) a).rk_inf]; linear_combination this - rk ((α u).step r) * ri) (pos u)
  have sum := rk_sup_le (Z ⊓ C) (ρ ⊓ (F ⊔ D))
  rw [zero, h.bot, e] at super; rw [(On.indep_compl on od).rk_inf] at sum
  rw [show rk F' - rk F = 1 - rk (F ⊔ D) by linarith, show rk Z - rk F = rk (Z ⊓ C) by linarith]
  linarith [mul_le_mul_of_nonneg_left sum ht]

def Test.part (T : Test L) (f : L.Sub Unit → ℝ) (c : Bool) (k : ℕ := T.n) : ℝ := ∑ i ∈ range k, if T.guess i = c then f (T.F (i + 1)) - f (T.F i) else 0

omit [Tensor L] [Complete L] [IsRich L] in
theorem Test.part_nonneg (T : Test L) {f : L.Sub Unit → ℝ} (h : Monotone f) (c k) : 0 ≤ T.part f c k :=
  sum_nonneg fun i _ => by split_ifs; exacts [sub_nonneg.2 (h (T.mono i.le_succ)), le_rfl]

theorem deficiency_mul_le (o : ∀ u r, On S ((α u).step r)) (o' : ∀ u r, On Sᶜ ((ψ u).step r)) (T : Test L) (oT : ∀ k, On Sᶜ (T.F k)) (pos : 0 ≤ p) :
    deficiency (fun u => (α u).mul (ψ u)) p ≤ ∑ c, deficiency α fun u => p u * T.part (ψ u).mass c := by
  wlog c : S.Countable generalizing S
  · obtain ⟨A, l, c, h⟩ := On.exists_countable_family fun x : U × ℕ => o x.1 x.2
    have l := Set.compl_subset_compl.2 l
    exact this (fun u r => h (u, r)) (fun u r => On.mono (o' u r) l) (fun k => On.mono (oT k) l) c
  have h := isMass_family (fun u => (α u).mul (ψ u)) pos
  let K (s : ℝ) (Z) := ∑ u, ((α u).mul (ψ u)).sum (fun x => max (p u * x) (exp s)) Z
  let B (F F' : L.Sub Unit) (v : ℝ) : Prop := ∃ d w, Integrates d w ∧ w ≤ v ∧ ∀ s Z, F ≤ Z → Z ≤ F' →
    ∑ u, p u * ((α u).mul (ψ u)).mass Z - ∑ u, p u * ((α u).mul (ψ u)).mass F - exp s * (rk Z - rk F) ≤ d s + (K s F' - K s F)
  have trans {F G H v v' v''} (l : F ≤ G) (l' : G ≤ H) : B F G v → B G H v' → v + v' ≤ v'' → B F H v'' := fun ⟨_, _, i, a, k⟩ ⟨_, _, i', a', k'⟩ e =>
    ⟨_, _, i.add i', by linarith, fun s Z m m' => by
      linear_combination k s (Z ⊓ G) (le_inf m l) inf_le_right + k' s (Z ⊔ G) le_sup_right (sup_le m' l') + h.super Z G + exp s * rk_sup_add_inf Z G⟩
  have weight {F F'} (l : F ≤ F') : 0 ≤ fun u => p u * ((ψ u).mass F' - (ψ u).mass F) := fun u => mul_nonneg (pos u) (sub_nonneg.2 ((ψ u).isMass.mono l))
  have piece := Whole.refine (Q := fun F F' => B F F' (deficiency α fun u => p u * ((ψ u).mass F' - (ψ u).mass F))) o'
    (fun F G H l l' a b => trans l l' a b ((deficiency_add α (weight l) (weight l')).trans_eq (by congr 1; ext; simp; ring))) fun F F' a a' l b v => by
      have w : 0 ≤ fun u => p u * b u := fun u => mul_nonneg (pos u) (by simp)
      have e (u) := (v u).piece (o u) (o' u) a a' l
      refine ⟨_, _, (integrates_gain (fun u => (α u).isMass.mul (w u)) univ).mul (rk F' - rk F),
        (deficiency_mul α w (sub_nonneg.2 (rk_mono l))).ge.trans_eq (by congr 1; ext u; rw [(v u).mass_sub l]; ring), fun s Z m m' => ?_⟩
      refine le_trans ?_ ((piece_le_peak c o w a a' m m' (exp_pos s).le).trans_eq ?_)
      · simp only [← sum_sub_distrib, ← mul_sub, mul_assoc]; gcongr with u; exacts [pos u, (e u).2 Z m m']
      · simp only [K, ← sum_sub_distrib, fun u => (e u).1, ← mul_sum, fun u => (α u).peak_eq (w u) (exp_pos s), ← mul_assoc]; ring
  have all (k) : B ⊥ (T.F k) (∑ c, deficiency α fun u => p u * T.part (ψ u).mass c k) := by
    have w (c k) : 0 ≤ fun u => p u * T.part (ψ u).mass c k := fun u => mul_nonneg (pos u) (T.part_nonneg (ψ u).isMass.mono c k)
    induction k with
    | zero => exact ⟨_, _, .zero, sum_nonneg fun c _ => deficiency_nonneg α (w c 0), by simp [T.zero]⟩
    | succ k ih =>
      have l := T.mono k.le_succ
      refine trans bot_le l ih (piece _ _ (oT _) (oT _) l) ?_
      have := deficiency_add α (w (T.guess k) k) (weight l)
      simp only [Test.part, sum_range_succ, Pi.add_def, ← mul_add] at this ⊢
      cases e : T.guess k <;> simp [e] at this ⊢ <;> linarith
  obtain ⟨d, w, i, l, k⟩ := all T.n
  refine ((integrates_gain (fun u => ((α u).mul (ψ u)).isMass.mul (pos u)) univ).le i fun s => ?_).trans l
  simp only [fun u => ((α u).mul (ψ u)).peak_eq (pos u) (exp_pos s)]
  simpa [T.last, peak, (Whole.isMass _).bot, show K s ⊥ = 0 by simp [K, Whole.sum]] using
    k s (mixture (fun Z => ∑ u, p u * ((α u).mul (ψ u)).mass Z) (exp s))

end RamanujanBound.Labels

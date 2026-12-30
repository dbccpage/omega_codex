import Gln.GaussianModel.RationalPoints.Construction.FlatPieces.GradedFlagDegree.HarderNarasimhanLattice
import Gln.GaussianModel.RationalPoints.Construction.FlatPieces.GradedFlagDegree.SubquotientProduct
import Gln.GaussianModel.Foundations.Flag.Main

noncomputable section
namespace GaussianFoundations.Points.Construction.GaussianMixingBounds
open Finset hiding mem_inf mem_pow
open Lin.Sub SlopeInstability GaussianFoundations.Flag
variable {L : Lin} [Tensor L] {ι : Type} [Finite ι] {K : Class L} {P T : Set Site} {Q' Q X : L.Sub ι} {A B M : L.Sub Unit} {l h u : ℝ}

variable (K T) in
structure Degree where
  C : Class L
  d {ι : Type} [Finite ι] : L.Sub ι → ℝ
  coef {ι : Type} [Finite ι] {Q : L.Sub ι} : K Q → On Tᶜ Q → C Q
  closed {ι : Type} [Finite ι] : IsClosedDegree (fun X : L.Sub ι => C X) d
  stairs {ι : Type} [Finite ι] {P : Set Site} {Q' Q : L.Sub ι} {A B : L.Sub Unit} : T ⊆ P → K Q' → K Q → PairOn Pᶜ Q' Q → C A → C B → PairOn P A B →
    d (stairs Q' Q A B) = rk Q' * d B + (rk Q - rk Q') * d A
  copy {g : Equiv.Perm Site} {A : L.Sub Unit} : (∀ s ∈ T, g s = s) → C A → C (perm g A) ∧ d (perm g A) = d A

theorem on_univ (A : L.Sub ι) : On .univ A := (Sited.exists_fixed A).imp fun _ h => ⟨Set.subset_univ _, h⟩

namespace Degree
variable (δ : Degree K T)

theorem super : Super (fun X : L.Sub ι => δ.C X) δ.d := ⟨δ.closed.isLat, δ.closed.bot, δ.closed.super⟩

abbrev Step (A B : L.Sub ι) := IsStep (fun X => δ.C X) δ.d A B

theorem d_inf_pow (t : T ⊆ P) (k : K Q) (q : On Pᶜ Q) (c : δ.C A) (a : On P A) : δ.d (Q ⊓ A.pow ι) = rk Q * δ.d A := by
  simpa [GaussianMixingBounds.stairs] using δ.stairs t K.bot k (.bot q) c c ⟨a, a, le_rfl⟩

def slope : ℝ := δ.d (⊤ : L.Sub Unit)

theorem d_coef (k : K Q) (q : On Tᶜ Q) : δ.d Q = rk Q * δ.slope := by simpa [slope] using δ.d_inf_pow le_rfl k q (Class.top _) (Class.top _)

theorem grade {σ : Type*} [LinearOrder σ] [Fintype σ] {U : σ → L.Sub ι} (k : ∀ a, K (U a)) (o : ∀ a, On Tᶜ (U a)) (e : univ.sup U = ⊤)
    (r : ∑ a, rk (U a) = Nat.card ι) (x : δ.C X) (u : ℝ) :
    δ.d X - u * rk X ≤ ∑ a, (δ.d ((X ⊔ Finset.sup {b | b < a} U) ⊓ U a) - u * rk ((X ⊔ Finset.sup {b | b < a} U) ⊓ U a)) := by
  have := (δ.super.tilt u).grade (fun a => δ.coef (k a) (o a)) e x
  rw [sum_sub_distrib, sum_sub_distrib (f := fun a => δ.d (U a))] at this
  simp only [δ.d_coef (k _) (o _), δ.d_coef K.top (Class.top _), ← sum_mul, ← mul_sum, r, rk_top] at this
  linarith

theorem step_pow (s : δ.Step A B u M) : δ.Step (A.pow ι) (B.pow ι) u (M.pow ι) := by
  refine ⟨Class.pow _ s.mem, pow_mono s.ge, pow_mono s.le, fun {X} x a b => ?_⟩
  have := Fintype.ofFinite ι
  let _ : LinearOrder ι := .lift' _ (Fintype.equivFin ι).injective
  let f (j : ι) : Mat Unit ι := .of fun x i => if i = j then x () else 0
  let U (j) : L.Sub ι := .map (f j) ⊤
  have mem (j y) : (fun i => if i = j then y else 0) ∈ U j := mem_map.2 ⟨fun _ => y, trivial, by simp [f]⟩
  have r (j) : rk (U j) = 1 := (rk_map_eq fun x _ e => funext fun _ => by simpa [f] using congrFun e j).trans (by simp)
  have all (R : Class L) (j) : R (U j) := R.map R.top
  have e := δ.d_inf_pow (ι := ι) (Set.subset_univ _) K.top (Class.top _) s.mem (on_univ _)
  rw [top_inf_eq] at e
  refine (δ.grade (all _) (all _) (top_unique fun x _ => ?_) (by simp [r]) x u).trans
    ((sum_le_sum (g := fun _ => δ.d M - u * rk M) fun j _ => ?_).trans (by simp [e]; linarith))
  · rw [show x = ∑ j, fun i => if i = j then x j else 0 by ext; simp]
    exact sum_mem fun j m => le_sup (f := U) m (mem ..)
  set Y := (X ⊔ Finset.sup {b | b < j} U) ⊓ U j
  let Z : L.Sub Unit := Y.comap (f j)
  have z {y} : y ∈ Z ↔ (fun i => if i = j then y () else 0) ∈ Y := by simp [Z, f]
  have c : δ.C Z := Class.comap _ (Class.inf _ (Class.sup _ x (Class.finsetSup _ fun _ _ => all ..)) (all ..))
  have e : Y = U j ⊓ Z.pow ι := by
    ext y; by_cases m : y ∈ U j
    · obtain ⟨w, -, e⟩ := mem_map.1 m
      simp only [f, Mat.of_app] at e; subst e
      simp only [mem_inf, m, true_and, mem_pow]
      exact ⟨fun k i => by split; exacts [z.2 k, Z.fun_zero_mem], fun k => by simpa using z.1 (k j)⟩
    · simp [Y, m]
  rw [e, δ.d_inf_pow (Set.subset_univ _) (all ..) (all ..) c (on_univ _), rk_inf_pow (all (Apart Z) j), r, one_mul, one_mul]
  refine s.max c (fun y m => z.2 ⟨le_sup_left (α := L.Sub ι) (a (mem_pow.2 fun i => by split; exacts [m, A.fun_zero_mem])), mem ..⟩) fun y m => ?_
  have : X ⊔ Finset.sup {b | b < j} U ≤ B.comap (.pull fun _ => j) := sup_le (fun y m => by simpa using mem_pow.1 (b m) j)
    (Finset.sup_le fun i m => map_le_iff.2 fun y _ => by simp [f, (mem_filter.1 m).2.ne'])
  simpa using this (z.1 m).1

theorem step_stairs (t : T ⊆ P) (k' : K Q') (k : K Q) (q : PairOn Pᶜ Q' Q) (le : A ≤ B) {G : Flag (Between A B)} (lev : Levels G l h)
    (s : ∀ t, δ.Step A B t (G t).1) (o : ∀ t, On P (G t).1) (u : ℝ) : δ.Step (GaussianMixingBounds.stairs Q' Q A B) (Q ⊓ B.pow ι) u (GaussianMixingBounds.stairs Q' Q (G u).1 B) := by
  have co {Q : L.Sub ι} (k : K Q) (o : On Pᶜ Q) := δ.coef k (On.mono o (Set.compl_subset_compl.2 t))
  have b : δ.C B := by simpa [lev.top] using (s l).mem
  have anti : Antitone fun t => (G t).1 := fun _ _ p => G.antitone p
  refine ⟨mem_stairs (co k' q.left) (co k q.right) (s u).mem b, stairs_mono le_rfl (s u).ge, stairs_le q.le (s u).le, fun {X} x lo hi => ?_⟩
  have cut (v) : (G v).1.pow ι ⊓ GaussianMixingBounds.stairs Q' Q (G u).1 B = GaussianMixingBounds.stairs Q' Q (G (max v u)).1 (G v).1 := by
    obtain p | p := le_total v u
    · rw [max_eq_right p, pow_inf_stairs_of_ge (anti p) (s v).le]
    · rw [max_eq_left p, pow_inf_stairs_of_le q.le (anti p)]
  have pair (v) : PairOn P (G (max v u)).1 (G v).1 := ⟨o _, o _, anti (le_max_left ..)⟩
  have low {X} (lo : GaussianMixingBounds.stairs Q' Q A B ≤ X) (hi : X ≤ Q ⊓ B.pow ι) : A.pow ι ⊓ X = A.pow ι ⊓ Q :=
    le_antisymm (inf_le_inf_left _ (hi.trans inf_le_left)) (le_inf inf_le_left ((inf_comm ..).le.trans (le_sup_right.trans lo)))
  refine δ.super.le_of_tight (Y := fun t => (G t).1.pow ι) (fun _ _ p => pow_mono (anti p)) (fun t => δ.step_pow (s t)) x (min_le_right l u) (le_max_right h u)
    ?_ ?_ (fun v w p => ?_) (sup_le (le_sup_of_le_right (le_sup_left.trans lo)) (le_sup_of_le_left inf_le_right))
    (le_sup_of_le_right (le_inf (inf_le_right.trans (hi.trans inf_le_left)) inf_le_left))
  · rw [lev.eq_top (min_le_left ..)]; exact (sup_le hi (stairs_le q.le (s u).le)).trans inf_le_right
  · rw [lev.eq_bot (le_max_left ..), Between.val_bot, inf_eq_left.2 le, low lo hi, low (stairs_mono le_rfl (s u).ge) (stairs_le q.le (s u).le)]
  · have win {a b} (p : v ≤ a) (r : a ≤ b) : v * (rk (G a).1 - rk (G b).1) ≤ δ.d (G a).1 - δ.d (G b).1 := by
      nlinarith [(s a).max (s b).mem (s b).ge (s b).le, rk_mono (anti r)]
    simp only [cut, rk_stairs q (pair _), δ.stairs t k' k q (s _).mem (s _).mem (pair _)]
    linear_combination mul_le_mul_of_nonneg_left (win le_rfl p) (rk_nonneg Q') + mul_le_mul_of_nonneg_left (win (le_max_left v u) (max_le_max_right u p)) (sub_nonneg.2 (rk_mono q.le))

structure Bounded (A B : L.Sub Unit) (r : ℝ) : Prop where
  left : δ.C A
  right : δ.C B
  upper (X : L.Sub Unit) : δ.C X → A ≤ X → X ≤ B → δ.d X - δ.d A ≤ r * (rk X - rk A)
  lower (X : L.Sub Unit) : δ.C X → A ≤ X → X ≤ B → -r * (rk B - rk X) ≤ δ.d B - δ.d X

theorem exists_steps [Complete L] {r : ℝ} (t : T ⊆ P) (a : PairOn P A B) (pos : 0 ≤ r) (b : δ.Bounded A B r) (c : T.Countable) :
    ∃ G : Flag (Between A B), Levels G (-r) (r + 1) ∧ (∀ t, δ.Step A B t (G t).1) ∧ ∀ t, On P (G t).1 := by
  obtain ⟨G, lev, s⟩ := GaussianMixingBounds.exists_steps (l := -r) (h := r + 1) δ.closed b.left b.right a.le (by linarith) (by simpa using b.upper) b.lower
  obtain ⟨S, p, n, e⟩ := a.left
  obtain ⟨S', p', n', e'⟩ := a.right
  refine ⟨G, lev, fun t => (s t).1, fun u => ⟨T ∪ (S ∪ S'), by simp [*], c.union (n.union n'), fun g f => ?_⟩⟩
  obtain ⟨m, d⟩ := δ.copy (fun s m => f s (.inl m)) (s u).1.mem
  refine eq_of_le_of_rk_le ((s u).2 ⟨m, ?_, ?_, fun x p q => by simpa [d] using (s u).1.max x p q⟩) (by simp)
  · exact (e g fun s m => f s (.inr (.inl m))).ge.trans (Lax.mono _ (s u).1.ge)
  · exact (Lax.mono _ (s u).1.le).trans (e' g fun s m => f s (.inr (.inr m))).le

end Degree
end GaussianFoundations.Points.Construction.GaussianMixingBounds

import Gln.GaussianModel.SteinbergForms.FilledFibre.Discs.NumeratorMatrix
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Main

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms ValuedField MeasureTheory MulOpposite Filter Topology Set Discs
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small toMap)
open SteinbergForms.Leaf (Setting Pt Roots Rim)
open Limit (Common Outline Level)
open Stage (mix)
open Matrix (diagonal)
open scoped Pointwise NNReal
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G α ι κ : Type} [Group Γ] [Group G] [Fintype α] [Fintype ι] [Fintype κ]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} [m.AtLeastTwo] {X : Region L} {W : Walls m} {t θ δ ε η ρ lo hi : ℝ}

variable {K' : Lin} [Tensor K'] [ValuedField K'] {Y : Fibre (m + 1) K'}

theorem Region.exists_common {a : α → X.B} {φ : α → _} (h : ∀ j, a j ∈ X.ge countable_empty (φ j)) (s : Finset α) :
    ∃ u ∈ X.units ∅, ∀ j ∈ s, ∃ q, X.AnnulusValuationGe q.1 (φ j) ∧ a j * X.incl u = X.incl q := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨1, one_mem _, nofun⟩
  | cons j s _ k =>
    obtain ⟨u, i, k⟩ := k
    obtain ⟨v, l, q, g, e⟩ := Region.mul_mem_ge (h j) (show X.incl u ∈ X.ge countable_empty 0 from isFrac ⟨i.1, i.2.1⟩)
    exact ⟨u * v, mul_mem i l, (Finset.forall_mem_cons ..).2 ⟨⟨q, g.2.mono (by simp), by rw [_root_.map_mul, ← mul_assoc, e]⟩, fun j o =>
      let ⟨q, g, e⟩ := k j o; ⟨q * v, (Region.ge_mul g l.2.1).mono (by simp), by simp only [_root_.map_mul, ← mul_assoc, e]⟩⟩⟩

namespace Region.Restriction
variable (ρ : X.Restriction Y)

theorem acts' {D E : Divisor (m + 1)} {a} (d : D.Primitive) (e : E.Primitive) (h : a ∈ X.ring.sec (E - D)) :
    Y.Acts D E (ρ.res a) ∧ (Y.act D E (ρ.res a)).act (ball 0) ≤ ball 0 :=
  have k := ρ.res_mem (fun l i => by classical exact (Finset.mem_union.1 (Finsupp.support_sub i)).elim (e l) (d l)) h
  ⟨⟨k.mem, ρ.off_res a⟩, Y.act_le k (ρ.off_res a)⟩

theorem image_mul_le (a : X.ring.Matrix) {c} (h : c ∈ X.ring.sec 0) :
    (Y.matrix a.source a.target ((a.entry.map (· * c)).map ρ.res)).act (ball 0) ≤ (Y.matrix a.source a.target (a.entry.map ρ.res)).act (ball 0) := by
  have x (j) := ρ.acts' (a := c) (a.source_primitive j) (a.source_primitive j) (by rwa [sub_self])
  have y (i j) := (ρ.acts' (a.source_primitive j) (a.target_primitive i) (a.mem i j)).1
  have e (i j) := (Y.gauss.act_congr (ρ.acts' (a.source_primitive j) (a.target_primitive i) (X.ring.sec_mono (add_zero _).le (X.ring.mul_mem (a.mem i j) h))).1
    ((y i j).mul (x j).1) (ρ.res_mul ..)).trans ((y i j).act_mul (x j).1)
  intro _ k; obtain ⟨v, p, rfl⟩ := (mem_act _).1 k
  rw [← directSum_ball, mem_directSum_mod] at p
  refine (mem_act _).2 ⟨fun u => sub.onMap (Y.act (a.source u.1) (a.source u.1) (ρ.res c)) (v ⟨u.1, ·⟩) u.2, ?_, by simp [Frames.matrix, e]⟩
  exact (directSum_ball 0).le (mem_directSum_mod.2 fun u => mem_directSum_mod.1 ((directSum_ball 0).ge ((x u.1).2 ((mem_act _).2 ⟨_, (directSum_ball 0).le (mem_directSum_mod.2 (p ⟨u.1, ·⟩)), rfl⟩))) u.2)

theorem image_within (a : X.ring.Matrix) : (Y.matrix a.source a.target (a.entry.map ρ.res)).act (ball 0) ≲ ball 0 := .of_le fun _ k => by
  obtain ⟨v, p, rfl⟩ := (mem_act _).1 k
  have h (i j) : ((Lin.Map.ofMat (.extend fun u => (⟨i, u⟩ : Σ i, Fin (Y.dim (a.target i))))).comp ((Y.act (a.source j) (a.target i) (ρ.res (a.entry i j))).comp
      (.ofMat (.pull fun u => (⟨j, u⟩ : Σ j, Fin (Y.dim (a.source j))))))).act (ball 0) ≤ ball 0 := by
    grw [act_comp, act_comp, act_ofMat (.pull _), map_ball_le, (ρ.acts' (a.source_primitive j) (a.target_primitive i) (a.mem i j)).2, act_ofMat, map_ball_le]
  simpa [Frames.matrix] using sum_mem (t := .univ) fun i _ => sum_mem (t := .univ) fun j _ => h i j ((mem_act _).2 ⟨v, p, rfl⟩)

theorem lead_row_le {D} {f : κ → Y.Pt → Bop K'} (h : ∀ j, Y.Acts D D (f j)) (t) :
    rk (lead t ((Y.matrix (fun _ : κ => D) (fun _ : Unit => D) (.of fun _ => f)).act (ball 0))) ≤ Y.unit * D.volume := by
  have e : Y.matrix (fun _ : κ => D) (fun _ : Unit => D) (.of fun _ => f) = ((Lin.Map.ofMat (.extend fun u => ⟨(), u⟩)).comp (Y.act D D 1)).comp
      (∑ j, (Y.act D D (f j)).comp (.ofMat (.pull fun u => ⟨j, u⟩))) := by
    ext1 x; have k (j y) : Y.act D D 1 (Y.act D D (f j) y) = Y.act D D (f j) y := congr($((h j).one_comp) y)
    simp [Frames.matrix, k]
  refine (rk_lead_le ..).trans ?_
  rw [span_act, span_ball, e, Lin.Map.image_comp, Lin.Map.image_comp, ← Y.rk_frame]
  exact (Lin.Map.rk_image_le ..).trans (rk_mono (Lin.Map.image_mono _ le_top))

set_option maxHeartbeats 800000 in
theorem Staged.alike {ρ : X.Restriction Y} {𝒴} (staged : ρ.Staged 𝒴) : ρ.Alike 𝒴 := by
  intro ε pε
  obtain ⟨B, H⟩ := Region.Staged.compare X (div_pos pε (show 0 < 4 by simp))
  refine ⟨B, fun a W _ w t t' r pr Z int amp pt lt => ?_⟩
  by_cases pole : ∀ D ∈ a.divisors, D ∈ poles W
  swap; · exact ⟨fun _ => univ, 0, by simp, fun _ _ _ _ _ _ _ _ _ h => (pole fun D i => (h D i).pole).elim⟩
  have mem : ∀ j, Sum.elim a.target a.source j ∈ a.divisors := Sum.rec (fun i => .inr ⟨i, rfl⟩) fun j => .inl ⟨j, rfl⟩
  cases isEmpty_or_nonempty a.ι
  · have z {K : Lin} [Ranked K] {ι : Type} [Fintype ι] [IsEmpty ι] (A : K.Sub ι) : rk A = 0 := by
      rw [show A = ⊥ from le_bot_iff.1 fun x _ => by simp [Subsingleton.elim x 0], rk_bot]
    exact ⟨fun _ => univ, 0, by simp, by intros; simp +zetaDelta [z, mul_nonneg pε.le a.size_nonneg]⟩
  obtain ⟨δ, pδ, rfl⟩ : ∃ δ > 0, t' = t + 4 * δ := ⟨(t' - t) / 4, by linarith, by ring⟩
  choose F pF lF ge using fun p : a.ι × a.κ => show ∃ F ∈ poles (coords m), (a.entry p.1 p.2 = 0 ∨ F ≤ a.target p.1 - a.source p.2) ∧
      a.entry p.1 p.2 ∈ X.ge countable_empty (low ·.2 F) from
    (Region.exists_toric (a.mem p.1 p.2)).elim (fun e => ⟨0, zero_mem _, .inl e, e ▸ zero_mem _⟩) (.imp fun _ h => ⟨h.1, .inr h.2.1, h.2.2⟩)
  obtain ⟨u, unit, k⟩ := Region.exists_common ge .univ
  choose q gq eq zq using fun i j => show ∃ q : X.forms, X.AnnulusValuationGe q.1 (low ·.2 (F (i, j))) ∧ a.entry i j * X.incl u = X.incl q ∧ (q = 0 ∨ F (i, j) ≤ a.target i - a.source j) from
    (lF (i, j)).elim (fun e => ⟨0, .zero, by simp [show a.entry i j = 0 from e], .inl rfl⟩) fun l => (k (i, j) (by simp)).imp fun _ h => ⟨h.1, h.2, .inr l⟩
  have gu : ∀ b : Bool, X.AnnulusValuationGe (cond b u 1).1 (low ·.2 0) := Bool.rec (AnnulusStageData.ValuationGe₂.one.mono fun _ => by simp) (unit.2.1.mono fun _ => by simp)
  have su (b : Bool) : X.incl (cond b u 1) ∈ X.ring.sec 0 := Region.mem_sec (c := countable_empty) (zero_mem _) (isFrac ⟨b.rec (one_mem _) unit.1, gu b⟩)
  obtain ⟨U, eU⟩ := Region.isUnit_incl unit
  have sU : U⁻¹.1 ∈ X.ring.sec 0 := Region.mem_sec (c := countable_empty) (zero_mem _) ⟨u, unit, 1, ⟨one_mem _, gu false⟩, by simp [← eU]⟩
  let b : X.ring.Matrix := { a with entry := a.entry.map (· * X.incl u), mem i j := X.ring.sec_mono (add_zero _).le (X.ring.mul_mem (a.mem i j) (su true)) }
  have same := (ρ.image_mul_le a (su true)).antisymm ((ρ.image_mul_le b sU).trans_eq' (by congr 3; ext1; simp [b, ← eU]))
  have main {t t' : ℝ} := H (staged b q (fun i j => (eq i j).symm) (fun i j => (zq i j).imp_right fun l => ⟨_, pF _, l, gq i j⟩) W fun D i => ⟨(amp D i).1, pole D i⟩) (ρ.image_within b)
    Y.unit_pos (fun j => ⟨(amp _ (mem j)).1, pole _ (mem j)⟩) (fun i j => ⟨_, pF _, gq i j⟩) int w (t := t) (t' := t') (r := r)
  let c (j : a.κ) : X.ring.Matrix := ⟨Unit, Bool, fun _ => a.source j, fun _ => a.source j, .of fun _ b => X.incl (cond b u 1), fun _ => a.source_primitive j,
    fun _ => a.source_primitive j, fun _ b => (sub_self (a.source j)).symm ▸ su b⟩
  have good (j) := And.intro (amp _ (mem (.inr j))).1 (pole _ (mem (.inr j)))
  have side (j) := H (staged (c j) (fun _ b => cond b u 1) (fun _ _ => rfl) (fun _ b => .inr ⟨0, zero_mem _, (sub_self _).ge, gu b⟩) W
    (by rintro _ (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> exact good j)) (ρ.image_within (c j)) Y.unit_pos (Sum.rec (fun _ => good j) fun _ => good j) (fun _ b => ⟨0, zero_mem _, gu b⟩) int w
    (t := t + δ + δ + δ) (t' := t + 4 * δ) pr (by positivity) (by linarith)
  obtain ⟨good, M, large, h⟩ := (main pr pt (lt_add_of_pos_right t pδ)).and ((main (t := t + δ) (t' := t + 4 * δ) pr (by positivity) (by linarith)).and (eventually_all.2 side))
  refine ⟨good, M, large, fun discs P sub thick hd x hx big R ov v val onto => ?_⟩
  obtain ⟨lo, hi, side⟩ := h ⟨discs, P⟩ sub thick hd
  have pos := mul_pos P.unit_pos hx.1
  obtain ⟨int, -, lo⟩ := lo x hx (by nlinarith [hx.1]) (R <| Sum.elim a.target a.source ·) fun j => ov _ (mem j)
  obtain ⟨-, hi, -⟩ := hi x hx big (R <| Sum.elim a.target a.source ·) fun j => ov _ (mem j)
  replace side (j) := (side j x hx big (fun _ => R (a.source j)) (Sum.rec (fun _ => ov _ (mem (.inr j))) fun _ => ov _ (mem (.inr j)))).2.1
  choose n en using fun j => Bop.exists_lattice (R (a.source j)) (.of_le (int (.inr j)))
  have dn (j) : Deep 0 (n j) := Bop.deep_iff.2 (en j ▸ int (.inr j))
  have du : Deep 0 (P.values u) := Bop.deep_iff.2 (onto u unit).le
  have dv {a q F} (e : a * X.incl u = X.incl q) (p : F ∈ poles (coords m)) (g : X.AnnulusValuationGe q.1 (low ·.2 F)) : Deep 0 (v a) := by
    have := Bop.deep_iff.1 (P.deep_values (t := 0) g fun _ h => (low_eq_zero h.2 p).ge)
    rw [← val, ← e, _root_.map_mul, val, Bop.lattice_mul, onto u unit] at this; exact Bop.deep_iff.2 this
  choose y dy cy le _ using fun j => exists_row (n := fun b : Bool => P.values (cond b u 1) * n j) (Bool.rec (by simpa using dn j) (du.mul (dn j)))
  have gap (b : Bool) {s} (o : 0 ≤ s) (l : s ≤ t + δ) : matrixLatticeCount s (fun i j => v (a.entry i j)) y ≤ matrixLatticeCount (s + δ) (fun i j => v (a.entry i j)) (P.values (cond b u 1) * n ·) +
      P.unit * x * (3 * (ε / 4)) * a.size := by
    refine (tally_le (le · b) dy (fun i j => ((dv (eq i j) (pF _) (gq i j)).mono (s := -δ)).small le_rfl) pδ.le o).trans (add_le_add le_rfl ?_)
    grw [Ring.Matrix.size, ← le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => volume_nonneg _), Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have A := (div_le_iff₀' pos).1 ((side j).trans (add_le_add ((div_le_iff₀' Y.unit_pos).2 (lead_row_le (fun b => (ρ.acts' (a.source_primitive j) (a.source_primitive j)
      ((c j).mem () b)).1) _)) le_rfl))
    have B := ((y j).count_mono (s := s + δ + δ) (t := t + δ + δ + δ) (by linarith)).trans_eq (cy j _)
    rw [Discs.count, act_lattices (fun (_ : Unit) b => P.values (cond b u 1)) fun _ => n j, en] at B
    have C : rk (fib (R (a.source j))) ≤ (P.values (cond b u 1) * n j).count δ := by
      rw [← en, ← lead_zero, ← Bop.count]; cases b; · simpa using! (n j).count_mono pδ.le
      simpa [← mul_assoc, ← val, ← _root_.map_mul, ← eU] using! (dv (a := U⁻¹.1) (by simp [← eU]) (zero_mem _) (gu false)).count_mul_left (θ := 0) (t := δ) (P.values u * n j)
    replace A := B.trans A; simp [c] at A; linarith [show _ ≤ rk (fib (R (a.source j))) from (ov (a.source j) (mem (.inr j))).full]
  have e₁ : (toMap (.of fun i j => P.values (q i j))).act (directSum₄ fun j => R (a.source j)) =
      (toMap (.of fun i j => v (a.entry i j) * (P.values (cond true u 1) * n j))).act (ball 0) := by
    simp only [← en, ← act_lattices, ← val, ← eq, _root_.map_mul, mul_assoc]; rfl
  have e₀ : a.image v R = (toMap (.of fun i j => v (a.entry i j) * (P.values (cond false u 1) * n j))).act (ball 0) := by
    rw [act_lattices]; simp only [Bool.cond_false, _root_.map_one, one_mul, en]; rfl
  have sz : ∑ j, (Sum.elim a.target a.source j).volume = a.size := (Fintype.sum_sum_type _).trans (add_comm ..)
  dsimp only [b, Sum.elim_inr] at lo hi ⊢; rw [Bool.cond_true] at same; rw [e₁, same, sz] at lo hi; rw [e₀]
  have A := (tally_mono (le · false) (le_refl t)).trans (gap true pt (by linarith))
  have B := ((tally_mono (le · true) (le_refl (t + δ))).trans (gap false (by positivity) le_rfl)).trans
    (add_le_add (tally_mono (θ := t + 4 * δ) (fun _ => le_rfl) (by linarith)) le_rfl)
  rw [← div_le_div_iff_of_pos_right pos, add_div, mul_assoc (P.unit * x), mul_div_cancel_left₀ _ pos.ne'] at A B
  simp only [matrixLatticeCount, Discs.count] at A B; constructor <;> linarith

end Region.Restriction
end SteinbergForms.Filling.Stokes

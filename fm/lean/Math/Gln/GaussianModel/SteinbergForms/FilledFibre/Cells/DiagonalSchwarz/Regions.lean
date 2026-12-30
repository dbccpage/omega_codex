import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.BallAffinoid
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.DiagonalSupremum
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.DiagonalSchwarz.Defs
import Gln.GaussianModel.SteinbergForms.Leaf.Hartogs.Runge

noncomputable section
namespace SteinbergForms.Filling.Cells
open Filter Set Topology SteinbergForms.Leaf SteinbergForms.Leaf.Potential
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {m : ℕ} {W : Finset (Fin 2 × (Fin (m + 1) → ℚ_[ℓ]))} {B V Y : Set (Pt (m + 1))} {F : Set SL(m + 1, ℚ_[ℓ])} {A : Leaf.Annulus}
  {S : Shape} {z z' : Pt (m + 1)} {y y' : Roots ℂ_[ℓ]} {δ d s t r r' Θ : ℝ}

theorem above_mono (l : Y ⊆ B) : above A Y ⊆ above A B := inter_subset_inter_left _ l

theorem affinoid_above (h : Affinoid V) (A) : Affinoid (above A V) := by
  classical
  have this (H : Finset (Roots ℂ_[ℓ] × ℚ)) : Affinoid {w ∈ V | ‖w.base - A.centre‖₊ ≤ pw A.depth ∧ ∀ h ∈ H, pw h.2 ≤ ‖w.base - h.1‖₊} := by
    induction H using Finset.induction with
    | empty => simpa [← NNReal.coe_le_coe] using affinoid_base h A.centre A.depth
    | insert h H _ I => convert affinoid_hole I h.1 h.2 using 3; simp only [Finset.forall_mem_insert, mem_ofPred]; tauto
  simpa only [above, Leaf.Annulus.set, add_zero, sub_zero, mem_ofPred] using this A.holes

theorem eventually_apart_mem (h : Affinoid V) : ∀ᶠ d in 𝓝[>] 0, ∀ z ∈ V, ∀ w, apart z w ≤ d → w ∈ V := by
  obtain ⟨d, p, k⟩ := (Metric.nhds_basis_ball.comap _).eventually_iff.1 (tight_mem h)
  filter_upwards [Ioo_mem_nhdsGT p] with _ o z m w l using (k (x := (w, z)) (mem_ball_zero_iff.2 (l.trans_lt o.2))).2 m

namespace Clear

theorem subset (h : Clear W B) (l : Y ⊆ B) : Clear W Y := ⟨h.1.subset l, h.2.imp fun _ => .imp_right fun k z m => k z (l m)⟩

theorem union (h : Clear W B) (k : Clear W Y) : Clear W (B ∪ Y) := let ⟨a, p, x⟩ := h.2; let ⟨b, q, y⟩ := k.2
  ⟨h.1.union k.1, min a b, lt_min p q, fun z m l i => min_le_iff.2 (m.imp (x z · l i) (y z · l i))⟩

theorem biUnion {ι : Type} {s : Set ι} {B : ι → _} (f : s.Finite) (h : ∀ i ∈ s, Clear W (B i)) : Clear W (⋃ i ∈ s, B i) := by
  induction s, f using Finite.induction_on with
  | empty => exact ⟨⟨0, one_pos, 1, one_pos, by simp⟩, 1, by simp⟩
  | insert _ _ I => rw [forall_mem_insert] at h; rw [biUnion_insert]; exact h.1.union (I h.2)

theorem smul (h : Clear W B) (f : F.Finite) : Clear W (F • B) := iUnion_smul_set F B ▸ biUnion f fun γ _ =>
  ⟨h.1.smul γ, h.2.imp fun _ => .imp_right fun k => forall_mem_image.2 fun z m => by simpa only [Shtuka.wall_sl_smul (h.1.tame.log_ne m)] using k z m⟩

theorem zone (h : Clear W B) : ∃ c > 0, ∀ A : Leaf.Annulus, above A B ⊆ A.zone 0 W c := h.2.imp fun _ => .imp_right fun k _ z m => ⟨m.2, k z m.1⟩

theorem inner (h : Clear W B) (A : Leaf.Annulus) : A.Inner 0 W (above A B) := ⟨h.1.subset (sep_subset ..), h.zone.imp fun _ => .imp_right (· A)⟩

theorem exists_cover (h : Clear W B) : ∃ t : Set (Set (Pt (m + 1))), t.Finite ∧ (∀ V ∈ t, Affinoid V) ∧ Clear W (⋃₀ t) ∧ B ⊆ ⋃₀ t ∧ ∀ᶠ U in fine B, ∃ V ∈ t, U ⊆ V := by
  obtain ⟨c, p, k⟩ := h.2
  obtain ⟨t, f, a, b, e⟩ := Potential.exists_cover h.1 (fine_subset (W.eventually_all.2 fun l m => (slow_wall h.1 l.1 l.2).gt (k · · l m) (half_lt_self p)))
  exact ⟨t, f, (a · · |>.1), sUnion_eq_biUnion ▸ biUnion f fun V m => ⟨(a V m).1.bounded, _, half_pos p, fun _ i l j => ((a V m).2 i l j).le⟩, subset_of_around b, e⟩

end Clear

def Within (d : ℝ) (Y B : Set (Pt (m + 1))) : Prop := ∀ z ∈ Y, ∃ V ⊆ B, Affinoid V ∧ ∀ w, apart z w ≤ d → w ∈ V

theorem Within.mem (h : Within d Y B) (m : z ∈ Y) (l : apart z z' ≤ d) : z' ∈ B := let ⟨_, s, _, k⟩ := h z m; s (k _ l)

theorem Clear.exists_within (h : Clear W Y) : ∃ B ⊇ Y, Clear W B ∧ Fixed B ∧ ∀ᶠ d in 𝓝[>] 0, Within d Y B := by
  obtain ⟨t, f, a, c, l, -⟩ := h.exists_cover
  have := f.to_subtype
  exact ⟨_, l, c, sUnion_eq_iUnion ▸ Fixed.iUnion fun V => (a V V.2).fixes, (f.eventually_all.2 fun V m => eventually_apart_mem (a V m)).mono fun _ k z m =>
    let ⟨V, i, j⟩ := l m; ⟨V, subset_sUnion_of_mem i, a V i, k V i z j⟩⟩

theorem slow_log {w : Pt (m + 1) → ℝ≥0} (h : Slow B w) {c} (p : 0 < c) : Slow B fun z => lg (max (w z) c) :=
  h.map (Φ := fun x => lg (max x c)) (Continuous.logb (by fun_prop) fun _ => by positivity)

theorem slow_bound (h : Clear W B) {D} (poles : HasPoles W D) (v : Leaf.Vertex m) (β) : Slow B (v.bound D β) := by
  have prod {ι : Type} {w : ι → Pt (m + 1) → ℝ≥0} (e : ι →₀ ℝ) (k : ∀ i ∈ e.support, Slow B (w i) ∧ Above B (w i)) : Slow B fun z => e.prod (w · z ^ ·) := by
    simp only [Finsupp.prod, ← Finset.prod_fn]
    refine Finset.prod_induction _ (Slow B) (fun _ _ a b => a.map₂ b continuous_mul) (.const 1) fun i m => ?_
    obtain ⟨s, c, p, l⟩ := k i m
    exact (s.map (Φ := fun x => max x (c / 2) ^ e i) (continuous_iff_continuousAt.2 fun x =>
      (NNReal.continuousAt_rpow_const (.inl (by positivity))).comp (f := (max · (c / 2))) (by fun_prop))).congr ((s.gt l (half_lt_self p)).mono fun _ l => by simp [l.le])
  obtain ⟨c, p, l⟩ := h.2
  refine (prod D fun i j => ⟨(Slow.finsetSup fun _ _ => (slow_wall h.1 _ _).map (continuous_id.div_const _)).div (slow_wall h.1 _ _)
    ⟨c, p, (l · · _ (poles.mem i j))⟩, ?_⟩).map₂
    (prod β fun i _ => ⟨(slow_dist h.1 i.centre).map (continuous_id.max continuous_const), _, negPower_pos _, fun _ _ => le_max_right ..⟩) continuous_mul
  obtain ⟨⟨R, o, x⟩, e, q, y⟩ := And.intro h.1.tame.base_off.bdd h.1.tame.off
  have s : Steady {z : Pt (m + 1) | ‖z.base‖ ≤ R ∧ e ≤ ‖Roots.log z.base‖} := ⟨⟨R, o, e, q, fun _ => id⟩, by simp⟩
  obtain ⟨⟨a, u, A⟩, b, B⟩ := And.intro (above_metric v h.1 i.side) (Runge.exists_wall_le s i.side i.form)
  exact ⟨a / (b + 1), by positivity, fun z k => div_le_div₀ zero_le (A z k) (p.trans_le (l z k _ (poles.mem i j))) ((B z ⟨x z k, y z k⟩).trans le_self_add)⟩

theorem Shape.tubeAt_congr (h : ‖y - y'‖ ≤ r) : S.tubeAt y z t r = S.tubeAt y' z t r :=
  ext fun _ => and_congr_right' ⟨fun k => by simpa using Local.add_le k h, fun k => by simpa using Local.sub_le k h⟩

structure Tubes (S : Shape) (B : Set (Pt (m + 1))) (F : Set SL(m + 1, ℚ_[ℓ])) (Θ δ d : ℝ) : Prop where
  thick_pos : 0 < S.thick
  pos : 0 < δ
  wide : S.wide ∈ Ioc 0 d
  small : ∀ z ∈ B, ∀ s, ∀ z' ∈ shell S.level z s, apart z z' ≤ d
  move : ∀ γ ∈ F, ∀ z ∈ B, ∀ z', apart (γ • z) z' ≤ S.wide → ∀ t ∈ Icc 0 Θ,
    shell S.level z' ((t + δ) / S.thick) ⊆ γ • shell S.level z (t / S.thick) ∧ γ • shell S.level z ((t + δ) / S.thick) ⊆ shell S.level z' (t / S.thick)
  symm : ∀ z ∈ B, ∀ t ∈ Icc 0 Θ, ∀ z' ∈ S.tube z (t + δ) S.wide, ∀ w, apart z w ≤ S.wide → w ∈ shell S.level z' (t / S.thick)
  stable : ∀ z ∈ B, ∀ y, ‖z.base - y‖ ≤ S.wide → ∀ r ∈ Ioc 0 S.wide, ∀ t ∈ Icc 0 Θ,
    ∃ U, S.tubeAt y z (t + δ) r ⊆ U ∧ U ⊆ S.tubeAt y z t r ∧ Stable (S.tubeAt y z 0 S.wide) U

theorem eventually_tubes (b : Bounded B) (f : F.Finite) (Θ) (p : 0 < δ) (q : 0 < d) : ∀ᶠ S in thin, Tubes S B F Θ δ d := by
  have h := ((Clear.smul (W := ∅) ⟨b, 1, by simp⟩ f).1.union b).tame
  obtain ⟨e, T, e₀, e₁⟩ := ((tame_thick h).and (Ioo_mem_nhdsGT q)).exists
  refine (eventually_stable b Θ p).mp (eventually_thin ?_)
  filter_upwards [shell_small b.tame e₀, eventually_ne_atTop 0] with a s a₀
  obtain ⟨C, M, N, S, C₀⟩ := ((f.eventually_all.2 fun γ _ => (shell_smul T γ).and (shell_smul T γ⁻¹)).and <|
    (shell_near T).and <| (shell_symm T a₀).and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_le_div p (C + C)] with η ⟨η₀, l⟩
  filter_upwards [N a (Θ / η + C), N a (Θ / η + C + C), S (Θ / η + C), Ioo_mem_nhdsGT e₀] with r N N' S o
  have m₀ {z} (m : z ∈ F • B ∪ B) : ∃ w ∈ F • B ∪ B, apart w z ≤ e := ⟨z, m, by simpa using e₀.le⟩
  have I {t} (i : t ∈ Icc 0 Θ) : t / η + C ∈ Icc C (Θ / η + C) := ⟨by simpa using div_nonneg i.1 η₀.le, by grw [i.2]⟩
  have A {z : Pt (m + 1)} {t} : shell a z ((t + δ) / η) ⊆ shell a z (t / η + C + C) := antitone_shell _ _ (by rw [add_div]; linarith)
  have Z {z : Pt (m + 1)} {t} : shell a z (t + C) ⊆ shell a z t := antitone_shell _ _ (by linarith)
  have R {z : Pt (m + 1)} : apart z z ≤ r := by simpa using o.1.le
  refine Tubes.mk (S := ⟨a, η, r⟩) η₀ p ⟨o.1, by linarith [o.2]⟩ (fun z m t z' i => (s z m t z' i).trans e₁.le) (fun γ g z m z' x t i => ?_) fun z m t i z' ⟨j, x⟩ w k => ?_
  · have j : γ • z ∈ F • B ∪ B := .inl (smul_mem_smul g m)
    exact ⟨fun w k => mem_smul_set_iff_inv_smul_mem.2 (Z (by
      simpa using (M γ g).2 a _ (m₀ j) _ (C₀.trans (I i).1) w (N' z' ⟨_, j, x.trans o.2.le⟩ _ ⟨by linarith [(I i).1], by linarith [(I i).2]⟩
        w (A k) _ w (by rwa [apart, norm_sub_rev]) R))),
      smul_set_subset_iff.2 fun w k => Z (N _ (m₀ j) _ (I i) _ ((M γ g).1 a z (m₀ (.inr m)) _ (C₀.trans (I i).1) w (A k)) _ _ x R)⟩
  have m₁ : ∃ w ∈ F • B ∪ B, apart w z' ≤ e := ⟨z, .inr m, s z m _ z' j⟩
  exact Z (N z' m₁ _ (I i) z (S z (m₀ (.inr m)) z' m₁ x _ ⟨C₀.trans (I i).1, (I i).2⟩ (A j)) z' w R k)

namespace Tubes
variable (h : Tubes S B F Θ δ d) {γ : SL(m + 1, ℚ_[ℓ])}
include h

theorem anti (l : s ≤ t := by linarith) : S.tubeAt y z t r ⊆ S.tubeAt y z s r :=
  fun _ m => ⟨antitone_shell _ _ (div_le_div_of_nonneg_right l h.thick_pos.le) m.1, m.2⟩

theorem down (g : γ ∈ F) (m : z ∈ B) (x : apart (γ • z) z' ≤ S.wide) (s) (i : 0 ≤ s := by linarith) (j : s ≤ Θ := by linarith) (l : s + δ ≤ t := by linarith) :
    S.tubeAt y z' t r ⊆ γ • S.tubeAt y z s r := fun w k => by
  obtain ⟨w, a, rfl⟩ := (h.move γ g z m z' x s ⟨i, j⟩).1 (h.anti l k).1
  exact ⟨w, ⟨a, by simpa using k.2⟩, rfl⟩

theorem up (g : γ ∈ F) (m : z ∈ B) (x : apart (γ • z) z' ≤ S.wide) (s) (i : 0 ≤ s := by linarith) (j : s ≤ Θ := by linarith) (l : s + δ ≤ t := by linarith) :
    γ • S.tubeAt y z t r ⊆ S.tubeAt y z' s r :=
  smul_set_subset_iff.2 fun w k => ⟨(h.move γ g z m z' x s ⟨i, j⟩).2 (smul_mem_smul_set (h.anti l k).1), by simpa using k.2⟩

end Tubes
end SteinbergForms.Filling.Cells

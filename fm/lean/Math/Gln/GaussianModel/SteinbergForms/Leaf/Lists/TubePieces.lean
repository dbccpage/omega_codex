import Gln.GaussianModel.SteinbergForms.Leaf.Lists.SmallBalls
import Gln.GaussianModel.SteinbergForms.Leaf.Hartogs.CompactMonodromyBumps
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.Mass.Refinement

noncomputable section

namespace SteinbergForms.Leaf.Grid.Node

open Filter Topology Set Grids Filling.Cells
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal MatrixGroups Pointwise

variable [SteinbergRankThree.Datum] {m a : ℕ} {v : Vertex m} {V : Finset Rim} {X : Grid v V} (u : X.Node) {B Y U P : Set (Pt (m + 1))} {z w : Pt (m + 1)} {s t δ : ℝ} {μ μ' : ℚ}

def scaled (s t : ℝ) (i : Colour m) (z : Pt (m + 1)) : ℝ := (u.dist i z / pw ((u.2.1.1 i).elim t fun _ => s) : ℝ≥0)

theorem scaled_le (o : Roots.log z.base ≠ 0) (f : Option (Fin 2) → ℝ) (h : ∀ k, f (some k) = f (some 0)) :
    (∀ i, u.scaled s t i z ≤ (ℓ : ℝ) ^ (-f (u.2.1.1 i))) ↔ z ∈ u.tube (f (some 0) + s) (f none + t) := .trans (forall_congr' fun i => by
  rw [scaled, ← power_coe, NNReal.coe_le_coe, div_le_iff₀ (negPower_pos _), ← pw_add]; cases u.2.1.1 i; exacts [.rfl, by rw [h]; rfl]) (and_iff_right o).symm

theorem base_sub (p : 0 < s) (q : 0 < t) (h : z ∈ u.tube s t) (k : w ∈ u.tube s t) : ‖w.base - z.base‖₊ ≤ pw (t + u.1.1.depth) := by
  have := nn_sub_le ((u.mem_tube p q).1 k).2.2 ((u.mem_tube p q).1 h).2.2
  rwa [sub_sub_sub_cancel_right] at this

theorem mass_eq (c : Cuts U a) (aff : Affinoid U) (b : Bounded B) (s₀ : 0 < s) (t₀ : 0 < t) {γ : SL(m + 1, ℚ_[ℓ])} (h : HasMass (γ • P) (u.scaled s t) μ')
    (points : ∀ K, ∃ z ∈ B ∩ u.tube K K, z.transpose ∈ U ∧ c.mass c.M z.transpose = μ ∧ (∀ w, Beside a z w → w ∈ B) ∧ P = {w ∈ u.tube s t | Beside a z w}) : μ = μ' := by
  classical
  obtain ⟨e, E⟩ : ∃ e : Colour m ≃ Option (Eqn (m + 1)), ∀ i (x y : ℝ), (u.2.1.1 i).elim x (fun _ => y) = (e i).elim x fun _ => y := by
    have e : Colour m ≃ Option (Eqn (m + 1)) := (Finite.card_eq.1 (Nat.succ_injective (.trans (by simp; ring) (c.family aff le_rfl).card.symm))).some
    refine ⟨e.setValue (last u.2.1) none, fun i x y => ?_⟩
    have := (eq_last (i := i)).trans ((e.setValue (last u.2.1) none).injective.eq_iff' (e.setValue_eq ..)).symm
    revert this; cases u.2.1.1 i <;> cases e.setValue (last u.2.1) none i <;> simp
  obtain ⟨D, D₀, sh, pc⟩ := ((eventually_gt_atTop 0).and ((eventually_shell v V b a).and c.eventually_piece)).exists
  refine HasMass.eq' h γ (C := 2 * D) (by positivity) fun K => ?_
  obtain ⟨r, mem⟩ := ((tendsto_nhdsWithin_iff.2 ⟨Local.tendsto_rpow_neg, .of_forall fun _ => Local.p_rpow_pos _⟩).eventually (c.mem_shell (s + 4 * D + K))).exists
  obtain ⟨T, sh, T₀, T₁⟩ := ((eventually_forall_ge_atTop.2 (sh (s + 2 * D + K))).and ((eventually_ge_atTop (c.M : ℝ)).and (eventually_ge_atTop r))).exists
  obtain ⟨z, ⟨i, tube⟩, j, rfl, sub, rfl⟩ := points (s + t + T + 3 * D + K)
  obtain ⟨_, _⟩ := And.intro (c.M.cast_nonneg (α := ℝ)) (Rat.cast_pos (K := ℝ) |>.2 u.1.1.pos)
  refine ⟨_, _, ((c.family aff le_rfl).hasMass j).transpose.reindex e, fun i => (u.2.1.1 i).elim (t + T + 2 * D + u.1.1.depth - c.M) fun _ => s + 2 * D,
    fun i => (u.2.1.1 i).elim (T + 2 * D) fun _ => 2 * D, fun i => by dsimp only; cases u.2.1.1 i <;> constructor <;> dsimp <;> linarith, fun x ⟨x₀, x₁⟩ => ?_⟩
  have near : z ∈ u.tube (2 * D + x + s) (T + 2 * D + x + t) := u.tube_anti (by linarith) (by linarith) tube
  have M {w} := u.mem_tube (z := w) (s := 2 * D + x + s) (t := T + 2 * D + x + t) (by linarith) (by linarith)
  replace sh := sh (T + 2 * D + x + t) (by linarith) u z ⟨i, u.tube_anti (by linarith) (by linarith) tube⟩
  have S {w : Pt (m + 1)} (o) := u.scaled_le (z := w) (s := s) (t := t) o (fun k => (k.elim (T + 2 * D) fun _ => 2 * D) + x) fun _ => rfl
  constructor
  · rintro _ ⟨w, ⟨k, l⟩, rfl⟩
    replace l (i) := l (e.symm i)
    simp only [E, e.apply_symm_apply] at l
    have d := mul_pow_le.1 (l none)
    have n : Beside a z w := fun j => (k.1 j).1
    replace l := mem _ j _ k.1 (d.trans (Local.p_rpow_le.2 (by dsimp; linarith))) (s + 2 * D + x + 2 * D) (by linarith) fun i => l (some i)
    rw [Shtuka.base_transpose, Shtuka.base_transpose, ← power_coe] at d
    replace l := (sh w (sub w n) (sub_add_sub_cancel w.base z.base _ ▸ nn_add_le (le_trans d (negPower_anti (by dsimp; linarith))) (M.1 near).2.2)
      (2 * D + x + s) ⟨by linarith, by linarith⟩).1 (antitone_shell _ _ (by linarith) l)
    exact ⟨⟨w, ⟨u.tube_anti (by linarith) (by linarith) l, n⟩, rfl⟩, (S (by simpa using l.1)).2 ((u.smul_mem_tube γ).2 l)⟩
  rintro _ ⟨⟨w, ⟨k, n⟩, rfl⟩, l⟩
  replace l := (u.smul_mem_tube γ).1 ((S (by simpa using k.1)).1 l)
  have d {y} (le : y ≤ T + 2 * D + x + t + u.1.1.depth) : ‖w.transpose.base - z.transpose.base‖ ≤ (ℓ : ℝ) ^ (-y) := by
    rw [Shtuka.base_transpose, Shtuka.base_transpose, ← power_coe]; exact (u.base_sub (by linarith) (by linarith) near l).trans (negPower_anti le)
  obtain ⟨p, q⟩ := pc _ j (s + 2 * D + x - 2 * D) (by linarith) _
    ((sh w (sub w n) (M.1 l).2.2 _ ⟨by linarith, by linarith⟩).2 n (u.tube_anti (by dsimp; linarith) le_rfl l))
  refine ⟨w, ⟨q _ _ (d (by linarith)), fun i => ?_⟩, rfl⟩
  simp only [E]; cases e i; exacts [mul_pow_le.2 (d (by dsimp; linarith)), p _]

variable (Y a μ) in
def _root_.SteinbergForms.Leaf.Grids.Common : Prop := ∀ z ∈ Shtuka.transpose ⁻¹' Y, ∀ U (c : Cuts U a) M, Affinoid U → c.M ≤ M → z ∈ U → c.mass M z = μ

variable (v V) in
theorem eventually_piece (y : Affinoid Y) (sub : B ⊆ Y) {C : Set SL(m + 1, ℚ_[ℓ])} (k : IsCompact C) (p : 0 < δ) : ∀ᶠ a in atTop, ∀ μ, Common a Y μ → ∃ s > (0 : ℕ), ∃ t > (0 : ℕ),
    ∀ {X : Grid v V} (u : X.Node), (∀ z ∈ u.class, ∃ γ : SL(m + 1, ℚ_[ℓ]), γ • z ∈ B) → (∀ s > 0, (u.tube s s).Nonempty) → ∃ P, ∃ o ∈ B ∩ P, P ⊆ u.tube s t ∧
      (∀ z ∈ u.tube s t, ∃ b, ∀ h, h • z ∈ P ↔ h * b ∈ principal m a) ∧ ∀ h ∈ C, Affinoid (h • P) ∧ HasMass (h • P) (u.scaled s t) μ ∧ ∀ z ∈ h • P, apart (h • o) z ≤ δ := by
  have b := y.bounded
  obtain ⟨Y', ar, y'⟩ := Potential.around_bounded (b.compact_smul k)
  obtain ⟨δ', ⟨p, le⟩, ball', smooth, dist⟩ := (Eventually.and (Ioo_mem_nhdsGT p) <| (ball_subset y').and <| (ball_smooth y'.bounded).and <|
    (sides V).eventually_all.2 fun k _ => ball_dist v V y' k).exists
  obtain ⟨ε, ε₀, move, ball, cuts⟩ := (eventually_mem_nhdsWithin.and <| (apart_smul k p).and <| (ball_subset y).and (ball_cuts (bounded_transpose b))).exists
  filter_upwards [cuts, beside_small b ε₀] with a cuts small μ common
  obtain ⟨r, ⟨r₀, r₁⟩, orbit⟩ := (Eventually.and (Ioo_mem_nhdsGT ε₀) (beside_orbit b a)).exists
  obtain ⟨K, K₀, cuts, orbit, contact⟩ := ((eventually_gt_atTop 0).and <| cuts.and <| orbit.and (eventually_orbit v V b r₀)).exists
  obtain ⟨D, D₀, sh⟩ := ((eventually_gt_atTop 0).and (eventually_shell v V b a)).exists
  obtain ⟨s, s₁⟩ := exists_nat_ge (K + D)
  obtain ⟨t, t₁, sh⟩ := (tendsto_natCast_atTop_atTop.eventually ((eventually_ge_atTop K).and (sh K))).exists
  obtain ⟨s₀, t₀⟩ : (0 : ℝ) < s ∧ (0 : ℝ) < t := ⟨by linarith, by linarith⟩
  refine ⟨s, mod_cast s₀, t, mod_cast t₀, fun {X} u bdd points => ?_⟩
  replace bdd {z} (i : z ∈ u.tube s t) := bdd z (u.tube_subset s₀ t₀ i)
  replace points (K) : (u.tube s t ∩ u.tube K K).Nonempty := (points (max K (s + t)) (by positivity)).mono
    (subset_inter (u.tube_anti (by simp) (by simp)) (u.tube_anti le_sup_left le_sup_left))
  replace sh {z w} (i : z ∈ Y ∩ u.tube s t) (j : w ∈ u.tube s t) (n : Beside a z w) :=
    (sh u z ⟨i.1, u.tube_anti s₁ le_rfl i.2⟩ w (ball z i.1 (small z i.1 w n)) ((u.mem_tube s₀ t₀).1 j).2.2 K ⟨K₀, le_rfl⟩).2 n (u.tube_anti s₁ le_rfl j)
  replace orbit {z w} {b : SL(m + 1, ℚ_[ℓ])} (i : z ∈ Y ∩ u.tube s t) (j : w ∈ u.tube s t) (d : apart z (b • w) ≤ r) (h) : Beside a z (h • w) ↔ h * b⁻¹ ∈ principal m a := by
    have := orbit z i.1 _ d (h * b⁻¹)
    rw [mul_smul, inv_smul_smul] at this; exact ⟨fun n => this.2 (sh i (by simpa) n), this.1⟩
  obtain ⟨o, oB, oT⟩ : (B ∩ u.tube s t).Nonempty := let ⟨_, i, _⟩ := points 0; let ⟨_, j⟩ := bdd i; ⟨_, j, by simpa⟩
  have O : o ∈ Y ∩ _ := ⟨sub oB, oT⟩
  replace contact {w} (i : w ∈ u.tube s t) : ∃ b : SL(m + 1, ℚ_[ℓ]), apart o (b • w) ≤ r := by
    obtain ⟨γ, j⟩ := bdd i
    obtain ⟨b, d⟩ := contact u o ⟨O.1, u.tube_anti (by linarith) t₁ oT⟩ _ ⟨sub j, by simpa using u.tube_anti (by linarith) t₁ i⟩
    exact ⟨b * γ, by rwa [mul_smul]⟩
  refine ⟨{w ∈ u.tube s t | Beside a o w}, o, ⟨oB, oT, fun j => (self_mem_shell (bounded_transpose b).tame (z := o.transpose) O.1 a 0 j).1⟩, sep_subset ..,
    fun z i => (contact i).elim fun b d => ⟨b⁻¹, fun h => (and_iff_right (by simpa)).trans (orbit O i d h)⟩, fun h i => ?_⟩
  obtain ⟨U, c, aff, oU, near, inside⟩ := cuts o.transpose O.1
  replace inside {w} (i : w ∈ u.tube s t) (n) := inside _ oU _ (sh O i n) (by
    grw [Shtuka.base_transpose, Shtuka.base_transpose, u.base_sub s₀ t₀ oT i, negPower_le_negPower]; linarith [Rat.cast_pos (K := ℝ) |>.2 u.1.1.pos])
  have mem := Potential.subset_of_around ar (smul_mem_smul i O.1)
  have close : h • Shtuka.transpose ⁻¹' piece a c.M o.transpose.base (c.ρ o.transpose) o.transpose ⊆ {w | apart (h • o) w ≤ δ'} :=
    smul_set_subset_iff.2 fun w j => move h i _ _ (small o O.1 w fun k => (j.1 k).1)
  have bd := y'.bounded.subset (close.trans (ball' _ mem))
  have S {w : Pt (m + 1)} (o) := u.scaled_le (z := w) (s := s) (t := t) o 0 fun _ => rfl
  simp only [Pi.zero_apply, neg_zero, Real.rpow_zero, zero_add] at S
  have eq : {z ∈ h • Shtuka.transpose ⁻¹' piece a c.M o.transpose.base (c.ρ o.transpose) o.transpose | ∀ i, u.scaled s t i z ≤ 1} = h • {w ∈ u.tube s t | Beside a o w} :=
    Subset.antisymm (fun z ⟨j, l⟩ => have l := (S (bd.log_ne j)).1 l; let ⟨w, j, e⟩ := j; ⟨w, ⟨by simpa [← e] using l, fun k => (j.1 k).1⟩, e⟩)
      (smul_set_subset_iff.2 fun w j => ⟨⟨w, (inside j.1 j.2).1, rfl⟩, (S (by simpa using j.1.1)).2 (by simpa using j.1)⟩)
  have := ((c.family aff le_rfl).transposed oU h bd ((smooth _ mem).imp fun _ => .imp fun _ => .imp_right fun k z j => k z (close j))).inside (σ := u.scaled s t) oU bd (by simp; ring)
    (fun i ε => exists_agree (((dist _ (u.side_mem i) _ mem X _).subset close).div (by cases u.2.1.1 i; exacts [.pw t, .pw s]) (.const (negPower_pos _))))
    (by rw [eq]; rintro _ ⟨w, j, rfl⟩; simpa only [inv_smul_smul] using (inside j.1 j.2).2)
  rw [eq] at this
  obtain ⟨A, μ', H⟩ := this
  refine ⟨A, ?_, fun z j => (close (eq.ge j).1).trans le.le⟩
  rwa [u.mass_eq (μ := μ) c aff b s₀ t₀ H fun K => ?_]
  obtain ⟨z, ⟨i, j⟩, d⟩ : ∃ z ∈ u.tube s t ∩ u.tube K K, apart o z ≤ r := let ⟨_, i⟩ := points K; let ⟨_, d⟩ := contact i.1; ⟨_, by simpa using i, d⟩
  have zY := ball o O.1 (d.trans r₁.le)
  have zU := near (apart_transpose.trans_le (d.trans r₁.le))
  refine ⟨z, ⟨zY, j⟩, zU, common _ zY _ c _ aff le_rfl zU, fun w n => ball z zY (small z zY w n), sep_ext_iff.2 fun w k => ?_⟩
  obtain ⟨b, e⟩ := contact k
  simpa only [one_smul] using (orbit O k e 1).trans (orbit ⟨zY, i⟩ k (apart_trans ((apart_comm ..).trans_le d) e) 1).symm

end SteinbergForms.Leaf.Grid.Node

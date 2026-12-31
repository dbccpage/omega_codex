import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.NefWeights
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Sections
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.ApproximateSurjectivity
import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.OperatorMatrices

noncomputable section
namespace SteinbergForms.Filling.Stokes.Make
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small IsProj)
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {A : Leaf.Annulus} {W : Walls m} {Y : Set (Pt (m + 1))} {D : Divisor (m + 1)}

open ValuedField Matrix in
theorem exists_square {ι J : Type} [Fintype ι] [Fintype J] (a : Matrix ι J (Bop K)) (h : ∀ i j, Deep 0 (a i j)) : ∃ (y : ι → J → Bop K) (z : J → ι → Bop K),
    (∀ i j, ‖y i j‖ ≤ 1 ∧ ‖z j i‖ ≤ 1) ∧ ∀ i j, ∑ k, (∑ l, a i l * y k l) * z j k = a i j := by
  classical
  have col {J J' : Type} [Fintype J] [Fintype J'] {a : Matrix ι J (Bop K)} {c : Matrix ι J' (Bop K)} (e : (Bop.toMap a).act (ball 0) = (Bop.toMap c).act (ball 0)) (j) :=
    exists_mulVec_eq (a := c) (x := (a · j)) <| by
      rw [show of (fun i _ => a i j) = a * of fun k (_ : Unit) => if k = j then (1 : Bop K) else 0 by ext; simp [Matrix.mul_apply], Bop.toMap_mul, act_comp, ← e]
      gcongr; exact Bop.act_toMap_le fun k _ => show Deep 0 (ite ..) by split; exacts [.one, .zero]
  obtain ⟨B, e⟩ := FilledFibreForms.exists_act_ball (Bop.act_toMap_within a)
  obtain ⟨c, rfl, -⟩ := Bop.exists_toMap (e.trans_le (Bop.act_toMap_le h))
  choose y o p using col e
  choose z q r using col e.symm
  exact ⟨y, z, fun _ _ => ⟨o .., q ..⟩, fun i j => .trans (Finset.sum_congr rfl fun k _ => congr($(p k) i * _)) (congrFun (r j) i)⟩

variable (L) in
theorem exists_generators (two : 2 ≤ m) [Fence W] (d : D ∈ poles W) (n : 0 ≤ D.deg) (q : Request A W) : ∃ (k : ℕ) (r : Request A W), ∀ (r' : Request A W) T,
    L.sites ⊆ T → T.Countable → (T \ L.sites).Infinite → ∃ S : Fin k → L.Fun, (∀ j, (S j).On T ∧ Good r' D 0 (S j)) ∧ ∀ φ : L.Fun, Good r D 0 φ →
      ∃ (x : Bop K) (y : Fin k → Bop K), Shrinks x q.err ∧ (∀ j, ‖y j‖ ≤ 1) ∧ (op x • φ - ∑ j, op (y j) • S j).IsBoundedByPow univ q.set fun _ => Leaf.pw q.depth := by
  obtain ⟨μ, p, h⟩ := q.inner
  obtain ⟨ν, p, l⟩ := exists_margin p
  obtain ⟨k, Y, θ, y, -, H⟩ := L.montel (gauss m) two p (hasPoles d) n ((inner_shrink ν ν).2 (inner_mono h l)) q.depth
  obtain ⟨U, c, i, o⟩ := SteinbergForms.Filling.Stage.exists_room L.countable
  obtain ⟨ρ, -, H⟩ := H _ (L.countable.union c) subset_union_left (by simpa [o.symm.sdiff_eq_left])
  let q₀ : Request A W := ⟨Y, ⟨ν, p, by simpa using y⟩, θ, 1, one_pos⟩
  have : Nonempty (Ici q₀) := ⟨q₀, self_mem_Ici⟩
  replace H {r : Ici q₀} {φ} (g : Good r.1 D 0 φ) := H φ (g.mono r.2).1 (coarseBound_zero_eq_gauss_bound ▸ (g.mono r.2).2)
  obtain ⟨r, stable⟩ := Montel.exists_stable ρ (fun r : Ici q₀ => {φ | Good r.1 D 0 φ}) (fun _ _ g => (H g).1) θ q.pos
  refine ⟨k, r, fun r' T s c i => ?_⟩
  obtain ⟨N, l, l'⟩ := (r.1.le_nth.and r'.le_nth).exists
  obtain ⟨J, _, S, good, gen⟩ := stable ⟨_, le_trans r.2 l⟩ fun _ g => Good.mono g l
  obtain ⟨y, z, int, eq⟩ := exists_square (.of fun i j => ρ i (S j)) fun i j => (H (good j)).1 i
  have sum {r : Request A W} {J : Type} [Fintype J] {S : J → L.Fun} {y : J → Bop K} (g : ∀ j, Good r D 0 (S j)) (o : ∀ j, ‖y j‖ ≤ 1) :
      Good r D 0 (∑ j, op (y j) • S j) := Finset.sum_induction _ _ (fun _ _ => Good.stable.add) Good.stable.zero fun j _ => Good.stable.smul (g j) (o j)
  let S' (i) := ∑ j, op (y i j) • S j
  have good' (i) : Good (.nth N) D 0 (S' i) := sum good (int i · |>.1)
  choose U cU oU using fun i => (S' i).exists_on
  obtain ⟨g, f, into⟩ := Cells.exists_perm_into (countable_iUnion cU) s c i
  refine ⟨fun i => (L.copy g f).map (S' i), fun i => ⟨((L.copy g f).on_iff.2 (oU i)).mono (((image_mono (subset_iUnion U i)).trans into).trans le_sup_left),
    (Good.stable.copy f).2 ((good' i).mono l')⟩, (L.copy g f).map.surjective.forall.2 fun φ h => ?_⟩
  replace h := (Good.stable.copy f).1 h
  obtain ⟨x, w, sx, o, deep⟩ := gen φ h
  have e (i) : ‖∑ j, z j i * w j‖ ≤ 1 := Bop.deep_zero_iff.1 (.sum fun j _ => (Bop.deep_zero_iff.2 (int i j).2).mul (Bop.deep_zero_iff.2 (o j)))
  refine ⟨g • x, fun i => g • ∑ j, z j i * w j, sx.perm g, by simpa using e, ?_⟩
  simpa only [map_sub, map_sum, (L.copy g f).smul] using (le_copy f).2 <|
    (H (Good.stable.sub (Good.stable.smul h sx.1) (sum (good' · |>.mono l) e))).2 fun i => (deep i).of_eq <| by
      simp only [Matrix.of_apply] at eq
      simp only [S', map_sub, map_sum, map_smul, op_smul_eq_mul, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]; simp only [← Finset.sum_mul, eq]

end SteinbergForms.Filling.Stokes.Make

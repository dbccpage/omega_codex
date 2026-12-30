import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.PositiveWidth
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.CoordinateContinuity
import Gln.GaussianModel.SteinbergForms.Local.Main

noncomputable section

namespace SteinbergForms.Cover.Points

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Set Theta
open Filling (Filled Proper)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Leaf (Roots Shtuka)
open scoped MatrixGroups

variable [Datum] [SteinbergRankThree.Datum] {c : Local.Choice} {I O : Type} {𝒰 : Ultrafilter I} {k L Ω K : Lin} [Tensor k] [Tensor L] [Tensor Ω] [Tensor K] [ValuedField K]
  {σ : Scale} [SteinbergRankThree.AdicField σ K] {V : ValuedPow 𝒰 1 K} {out : I → O} {y : O → Roots Cl} (Y : Filled (leafLattice c.𝔭) V out y)

def families (x : Y.Pt) := c.family V (fun i => (Y.pt x i).1.1) fun i => (Y.pt x i).2

def fixed (z : Pos c.𝔭) : Y.Pt := Y.pt.symm fun i => (z.1, z.2 • Shtuka.diag 0 (y (out i)))

variable [Complete L] (j : SitedFieldEmbedding k V.K) (j' : SitedFieldEmbedding k L) (X : CM.Label → Family L Local.Address)

def good : Set Y.Pt := {x | IsTame 𝒰 (fun i => (Y.pt x i).2) ∧ HaveSameType j' j X (families Y x)}

def Converge {J : Type} (F : Filter J) (x' : J → Y.Pt) (x : Y.Pt) : Prop := ∀ (p : Pattern k _) l d κ, (p.map j').Regular (X l) d κ →
  Under F ((p.map j).value (families Y x l)) fun a => (p.map j).value (families Y (x' a) l)

theorem near_fixed (z) {ε} (p : 0 < ε) : Near Y ε (fixed Y z) z :=
  ⟨by simpa [fixed] using tendsto_const_nhds, by simp [fixed, Y.mem_disc], .of_forall fun i => by
    simp only [fixed, Equiv.apply_symm_apply, inv_smul_smul, gap, Shtuka.base_diag, pi_norm_lt_iff p, Pi.sub_apply, Shtuka.entry_up]
    simp [Shtuka.diag, apply_ite Roots.up, p]⟩

variable {Y j j' X} [Complete k] [IsRich k] [Local.Unbounded 𝒰] (cont : Family.Continuous j' X) {x : Y.Pt}

include cont

theorem converge {J : Type} {F : Filter J} {x' : J → Y.Pt} {z} {z' : J → _} (g : x ∈ good Y j j' X) (g' : ∀ a, x' a ∈ good Y j j' X)
    (e : (fun i => (Y.pt x i).2) =ᶠ[𝒰] z) (e' : ∀ a, (fun i => (Y.pt (x' a) i).2) =ᶠ[𝒰] z' a)
    (t : Tends (c.tame σ) 𝒰 F (fun i => (Y.pt x i).1.1) z (fun a i => (Y.pt (x' a) i).1.1) z') : Converge Y j j' X F x' x := by
  replace t : Tends (c.tame σ) 𝒰 F _ (fun i => (Y.pt x i).2) _ fun a i => (Y.pt (x' a) i).2 := fun a b r p => (t a b r p).mono fun _ t N m D =>
    (t N m D).mono fun a t => by filter_upwards [t, e, e' a] with _ t u v; rw [u, v]; exact t
  intro p l d κ r
  exact t.under (e := c.label) cont g.1 (g' · |>.1) g.2 (g' · |>.2) r

theorem good_shift {γ} (m : γ ∈ leafLattice c.𝔭) (g : x ∈ good Y j j' X) : shift Y γ x ∈ good Y j j' X ∧ Converge Y j j' X (pure ()) (fun _ => shift Y γ x) x := by
  obtain ⟨δ, a, b⟩ : ∃ δ, γ.1.1 = c.𝔭.unitAddr δ ∧ γ.2.1 = (Local.contra.comp c.𝔭.unitMat δ).1 := by
    obtain ⟨γ, rfl⟩ := m
    exact ⟨γ, rfl, by rw [MonoidHom.comp_apply Local.contra, ← toGL_toSL, Local.val_contra, ← map_inv]; rfl⟩
  have d : ‖(Local.contra.comp c.𝔭.unitMat δ).1.det‖ = 1 := by simp [← b, -MonoidHom.coe_comp]
  obtain ⟨z, t, e⟩ := g.1.exists_eq
  have e' : (fun i => (Y.pt (Points.shift Y γ x) i).2) =ᶠ[𝒰] ((Local.contra.comp c.𝔭.unitMat δ).1 • z ·) := e.mono fun _ e => by
    simp only [Points.shift, Equiv.apply_symm_apply, Shtuka.sl_smul, b, e]
  have l (i) : (Y.pt (Points.shift Y γ x) i).1.1 = c.𝔭.unitAddr δ * (Y.pt x i).1.1 := by simp [Points.shift, a]
  have g' : Points.shift Y γ x ∈ good Y j j' X := ⟨⟨_, t.range_smul _, e'.mono fun i e => ⟨i, e.symm⟩⟩, by
    unfold families Local.Choice.family; simp only [family_congr e', l]
    exact (c.tame σ).sameTests_smul_of_norm_det_eq_one cont t (by simp only [← family_congr e]; exact g.2) d⟩
  exact ⟨g', converge cont g (fun _ => g') e (fun _ => e') (by simp only [l]; exact tends_smul t d)⟩

omit cont [Local.Unbounded 𝒰] in
theorem eventually_close {z} (g : IsTame 𝒰 fun i => (Y.pt (fixed Y z) i).2) : ∃ S, Local.Tame S ∧ ∀ N ∈ 𝓝 1, ∀ δ > 0, ∀ᶠ x in around Y z, ∀ᶠ m in 𝒰,
    (Y.pt (fixed Y z) m).2 ∈ S ∧ (Y.pt x m).2 ∈ S ∧ (Y.pt x m).1.1⁻¹ * (Y.pt (fixed Y z) m).1.1 ∈ N ∧ ‖(Y.pt (fixed Y z) m).2.entry - (Y.pt x m).2.entry‖ < δ := by
  obtain ⟨_, ⟨⟨R, R1, bd⟩, d, d0, off⟩, mem⟩ := g
  refine ⟨{z | ‖z.entry‖ ≤ max R (1 / 2) ∧ d ≤ ‖Roots.log z.base‖}, ⟨⟨_, max_lt R1 one_half_lt_one, fun _ => And.left⟩, d, d0, fun _ => And.right⟩, fun N i δ δ0 => ?_⟩
  obtain ⟨R', R'1, back⟩ := exists_entry_le z.2⁻¹.1 R1
  obtain ⟨η, η0, cont⟩ := (Metric.nhds_basis_ball.comap _).eventually_iff.1 (NormedAddGroup.tendsto_nhds_zero.1
    (tendsto_entry z.2.1 (z := Prod.fst (α := Shtuka Cl n)) (w := Prod.snd) tendsto_comap) _ (lt_min δ0 one_half_pos))
  have p := lt_min η0 (one_half_pos (α := ℝ))
  refine mem_around.2 ⟨_, p, ?_⟩
  filter_upwards [(continuous_fst.tendsto z).eventually (((by fun_prop : Continuous fun g : c.𝔭.G => g.1⁻¹ * z.1.1).tendsto' z.1 1 (by simp)).eventually_mem i).eventually_nhds,
    ((continuous_snd.inv.mul_const z.2).tendsto' z 1 (by simp)).eventually
      (Filling.Ergodic.eventually_dist (isCompact_singleton (x := 1)) (max_lt R'1 one_half_lt_one) p)] with w a b x k
  filter_upwards [mem, k.1.eventually a, k.2, k.3, Y.disc_subset fun _ => p,
    Y.disc_subset fun _ => (Metric.eventually_nhds_iff.1 (eventually_leg one_pos 1 (Real.toNNReal_pos.2 d0))).choose_spec.1] with m mem a base gap u v
  simp only [fixed, Equiv.apply_symm_apply] at mem ⊢
  have one : ‖(Shtuka.diag 0 (y (out m))).entry - (w.2⁻¹ • (Y.pt x m).2).entry‖ < min η (1 / 2) := by
    simp only [pi_norm_lt_iff p] at gap ⊢
    intro s t
    rw [Pi.sub_apply, Pi.sub_apply, norm_sub_rev, ← Roots.norm_up, map_sub, ← sub_add_sub_cancel _ ((Shtuka.diag 0 (Y.pt x m).2.base).entry s t)]
    refine (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt (by simpa only [Points.gap, base_sl_smul] using! gap s t) ?_)
    simp only [Shtuka.diag]; split_ifs
    exacts [mem_ball_iff_norm.1 (u base), by simpa, by simpa]
  have two := b 1 rfl _ (sub_sub_cancel (Shtuka.diag 0 (y (out m))).entry (w.2⁻¹ • (Y.pt x m).2).entry ▸
    Leaf.norm_sub_le' (le_max_of_le_left (inv_smul_smul z.2 (Shtuka.diag (0 : Fin n) (y (out m))) ▸ back _ (bd _ mem))) (le_max_of_le_right (lt_min_iff.1 one).2.le))
  have near : ‖(z.2 • Shtuka.diag (0 : Fin n) (y (out m))).entry - (Y.pt x m).2.entry‖ < min δ (1 / 2) := by
    simpa only [← Shtuka.sl_smul, smul_inv_smul] using cont (x := (Shtuka.diag 0 (y (out m)), z.2⁻¹ • (Y.pt x m).2)) (mem_ball_zero_iff.2 <| (dist_eq_norm ..).ge.trans_lt <|
      (IsUltrametricDist.dist_triangle_max _ (w.2⁻¹ • (Y.pt x m).2).entry _).trans_lt (max_lt ((dist_eq_norm ..).trans_lt (lt_min_iff.1 one).1)
        (by simpa [dist_comm, mul_smul] using (lt_min_iff.1 two).1)))
  refine ⟨⟨le_max_of_le_left (bd _ mem), off _ mem⟩, ⟨?_, (off _ mem).trans (Leaf.norm_eq_of_lt (lt_of_lt_of_le ?_ (off _ mem))).ge⟩, a, (lt_min_iff.1 near).1⟩
  · simpa only [sub_sub_cancel] using Leaf.norm_sub_le' (le_max_of_le_left (bd _ mem)) (le_max_of_le_right (lt_min_iff.1 near).2.le)
  simpa using Real.lt_toNNReal_iff_coe_lt.1 ((Roots.leg_unity _).ge.trans_lt ((Metric.eventually_nhds_iff.1
    (eventually_leg one_pos 1 (Real.toNNReal_pos.2 d0))).choose_spec.2 ((dist_zero_right _).trans_lt (mem_ball_iff_norm.1 (v base))) Roots.unity (by simp)))

theorem converge_fixed {z} (g : fixed Y z ∈ good Y j j' X) : Converge Y j j' X (J := good Y j j' X) (comap (↑) (around Y z)) (↑) (fixed Y z) := by
  obtain ⟨S, t, close⟩ := eventually_close g.1
  exact converge cont g Subtype.prop .rfl (fun _ => .rfl) (tends_near t fun N i δ p => (close N i δ p).comap _)

end SteinbergForms.Cover.Points

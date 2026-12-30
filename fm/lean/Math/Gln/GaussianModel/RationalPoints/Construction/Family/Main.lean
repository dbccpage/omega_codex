import Gln.GaussianModel.RationalPoints.Construction.Family.Grids
import Gln.GaussianModel.RationalPoints.Construction.Family.Twist
import Gln.GaussianModel.RationalPoints.Construction.Family.Probes
import Gln.GaussianModel.RationalPoints.Construction.Peeling.SectionDegrees

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub Filter Fam Peel

theorem FibreDeg.twist_d {k : Type} [Field k] [Ground k] [Uncountable k] {ι J : Type} [Finite ι] [Finite J] {L : Lin} [Module k L.M] [Linear k L] [Ranked L]
    [Complete L] {τ : Type*} [Fintype τ] {B : FibreDeg k L} {T : Vectors J τ} {t : J → ℤ} {Y : (Fam (J → M k) L).Sub ι} {a : ℕ} (pos : 0 < a)
    (m : B.Mem T (sec t Y (a + 1))) (φ : τ → ℤ) : (B.twist ι (stdBasis k (a + 1)) T φ).C (moving (stdBasis k (a + 1)) (sec t Y (a + 1))) ∧
      (B.twist ι (stdBasis k (a + 1)) T φ).d (moving (stdBasis k (a + 1)) (sec t Y (a + 1))) =
        (B.mix _ T).d (sec t Y a) + ∑ i, T.p i * gain t (T.v i) Y (φ i) a := by
  have h := isBasis_std (k := k) (a + 1)
  have z := deg_zeroAt (J := J) L h (by omega)
  have n := (mem_lift (φ := φ)).2 m
  have f : B.C.fam _ (moving (stdBasis k (a + 1)) (sec t Y (a + 1))) := Class.inf _ n.1 (Class.left _ (Class.fam_mono (sInf_le B.scalars) (z 0).1))
  obtain ⟨q, e⟩ := ((slices_moving h (by omega) _).fibreDeg_eq f).exists
  obtain ⟨c, s⟩ := exists_similar_zero t Y h pos q
  have g : B.C.fam _ (sec t Y (a + 1) ⊓ scalarKer (evalAt ι (stdBasis k (a + 1)) q)) := Class.inf _ m.1 (by in_class)
  rw [s.symm.fibreDeg_eq g, FibreDeg.deg_pull _ _ (by simpa using Class.fam_pull (move_surjective t (-c)) (by fun_prop) (s.symm.mem g))] at e
  refine ⟨⟨⟨f, inf_le_left.trans n.2, fun i => Class.inf _ (n.3 i) (Class.left _ (z _).2.1)⟩, inf_le_right⟩, ?_⟩
  simp only [Deg.within_d, mix_d, ← e, rk_moving Y t h pos, gain, Vectors.twist, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← mul_assoc, ← Finset.sum_mul]
  ring

namespace Vars
variable {k : Type} [Field k] [Ground k] [Uncountable k] {X : Type} [Variety k X] {L : Lin} [World L] [Module k L.M] [Scalars k L] {ι J : Type} [Finite ι]
  [Finite J] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.C.toClass.HasScalars k] [c.Spectral] [c.spectrum.Growth] {σ τ : Type*} [Fintype σ]
  (V : Vars c) (P : Peel.Mixture c σ)

private theorem isClosed_sum (s : Finset σ) (t : ℝ) : IsClosed {Y : L.Sub ι | (∀ i ∈ s, V.Fin (P.v i) Y) ∧ t ≤ ∑ i ∈ s, P.p i * V.deg (P.v i) Y} := by
  have bdd (s : Finset σ) : ∃ K, ∀ Y : L.Sub ι, (∀ i ∈ s, V.Fin (P.v i) Y) → ∑ i ∈ s, P.p i * V.deg (P.v i) Y ≤ K :=
    ⟨∑ i ∈ s, P.p i * (|V.ν (V.lift (P.v i))| * Nat.card ι), fun Y h => Finset.sum_le_sum fun i m => mul_le_mul_of_nonneg_left
      ((sub_le_self _ (Degrees.ht_nonneg (h i m).2.2)).trans (mul_le_mul (le_abs_self _) (rk_le_card Y) (rk_nonneg _) (abs_nonneg _))) (P.pos i).le⟩
  induction s using Finset.cons_induction generalizing t with
  | empty => simpa using isClosed_const
  | cons i s _ ih =>
    simp only [Finset.forall_mem_cons, Finset.sum_cons]
    exact isClosed_add (by simpa using bdd {i}) (bdd s) (fun t => by simpa only [div_le_iff₀' (P.pos i)] using V.isClosed_deg (P.v i) (t / P.p i)) ih t

variable (k) in
def fibreDeg : FibreDeg k L :=
  have fin {ι : Type} [Finite ι] {Y : L.Sub ι} (h : (V.SubsheafClass ⊓ ⨅ i, V.Fin (P.v i)) Y) := Class.iInf_apply.1 h.2
  { amb := V.amb
    C := V.SubsheafClass ⊓ ⨅ i, V.Fin (P.v i)
    scalars := ⟨fun a => ⟨Class.scalar _ a, Class.iInf_apply.2 fun _ => Class.scalar _ a⟩⟩
    d Y := ∑ i, P.p i * V.deg (P.v i) Y
    mem_ambient := ⟨(finite_ambient (x := 0)).1, Class.iInf_apply.2 fun _ => finite_ambient⟩
    d_bot := by simp [Vars.deg_bot]
    d_right κ _ Y h := by
      have := Fintype.ofFinite κ
      simp [right, fun i => Vars.deg_pi fun _ : κ => fin h i, Finset.mul_sum, mul_left_comm]
    kfibre f _ _ h h' := by
      simp only [← Finset.sum_add_distrib, ← mul_add]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by simpa using deg_fibre (V.Coef.hasMap_ofMatrix f) (fin h i) (fin h' i)) (P.pos i).le
    nonpos h l := Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (P.pos i).le (Vars.deg_nonpos (fin h i) l)
    closed ι _ t := by simpa [and_assoc] using (V.closed_sh ι).and (V.isClosed_sum P .univ t)
    general {_ _ _ _ Y} h := ⟨∑ i, P.p i * V.famDeg (P.v i) Y,
      (eventually_all.2 fun i => deg_general (x := P.v i) (V := V) (Y := Y) (Eventually.mono h fun _ h => fin h i)).mono fun _ e => by simp only [e]⟩ }

variable {V P}

@[simp] theorem fibreDeg_ambient : (V.fibreDeg k P).amb = V.amb := rfl
@[simp] theorem fibreDeg_d (Y : L.Sub ι) : (V.fibreDeg k P).d Y = ∑ i, P.p i * V.deg (P.v i) Y := rfl

theorem fibreDeg_fam {Y : (Fam X L).Sub ι} : (V.fibreDeg k P).C.fam X Y ↔ V.SubsheafClass.fam X Y ∧ ∀ i, (V.Fin (P.v i)).fam X Y := by
  simp only [Class.fam_apply, fibreDeg, Class.inf_apply, Class.iInf_apply, eventually_and, eventually_all]

theorem fibreDeg_deg {Y : (Fam X L).Sub ι} (h : ∀ i, (V.Fin (P.v i)).fam X Y) : (V.fibreDeg k P).deg Y = ∑ i, P.p i * V.famDeg (P.v i) Y :=
  FibreDeg.deg_eq ((eventually_all.2 fun i => deg_general (h i)).mono fun _ e => by simp only [fibreDeg_d, e])

theorem fibreDeg_mem {T : Vectors J τ} {Y : (Fam (J → M k) L).Sub ι} : (V.fibreDeg k P).Mem T Y ↔
    V.SubsheafClass.fam _ Y ∧ Y ≤ (const _ V.amb).pow ι ∧ (∀ i, (V.Fin (P.v i)).fam _ Y) ∧ ∀ i, Fam.Fin (T.v i) Y :=
  ⟨fun h => ⟨(fibreDeg_fam.1 h.1).1, h.2, (fibreDeg_fam.1 h.1).2, h.3⟩, fun ⟨a, b, c, d⟩ => ⟨fibreDeg_fam.2 ⟨a, c⟩, b, d⟩⟩

end Vars
end GaussianFoundations.Points.Construction

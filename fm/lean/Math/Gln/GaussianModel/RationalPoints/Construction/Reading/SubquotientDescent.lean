import Gln.GaussianModel.RationalPoints.Construction.Reading.ExactFunctor
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.SubquotientsAndProducts

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub MeasureTheory Galois Topology
open Filter hiding mem_bot mem_top mem_map mem_comap mem_sup map comap pi ker
open Zeros (Spectrum)
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] [Ground k] {ι κ σ τ E U X : Type} [Finite ι] [Finite κ] [Fintype σ] [Fintype τ] [Variety k X]
  [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E] [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] {K : Lin} [Ranked K] [Module k K.M] [Linear k K]
  {K' : Lin} [Ranked K'] [Module k K'.M] [Linear k K'] {φ : Lax K K'} [φ.KeepsScalars k]

structure Descends (φ : Lax K K') (P : LPoint X K) : Prop where
  rk_eq {ι : Type} [Finite ι] (A : X → Submodule k (ι → k)) : rk (φ (P A)) = rk (P A)
  image {ι κ : Type} [Finite ι] [Finite κ] (f : Matrix κ ι k) {A : X → Submodule k (ι → k)} {B} : Subbundle A → Subbundle B →
    (∀ p, (A p).map (actₗ k f) = B p) → φ (P B) = (φ (P A)).scalarMap₂ f

namespace Descends
variable {P : LPoint X K} (h : Descends φ P)

def point : LPoint X K' where
  base := φ P.base
  pull A := φ (P A)
  junk n := by simp [P.junk n]
  top := by simp
  image f _ _ := h.image f
  inter {ι κ} _ _ f A C B a b c e := by
    have i := P.inter f a b c e
    obtain ⟨u, d, r⟩ := Subbundle.exists_difference f a b c e
    have key {K : Lin} [Ranked K] [Module k K.M] [Linear k K] (A : K.Sub ι) B : rk (A ⊓ scalarComap f B) + rk ((A.prod B).scalarMap₂ u) = rk A + rk B := by
      rw [← FlatSheaf.rk_kfibre f A B]; congr 2; ext z; simp only [mem_scalarMap, mem_sup, r, exists_exists_and_eq_and]
      exact ⟨fun ⟨w, m, e⟩ => ⟨_, neg_mem (mem_prod.1 m).1, _, (mem_prod.1 m).2, by rwa [act_neg, neg_add_eq_sub]⟩,
        fun ⟨v, m, w, n, e⟩ => ⟨Sum.elim (-v) w, mem_prod.2 ⟨neg_mem m, n⟩, by simpa [← Pi.neg_def, add_comm w]⟩⟩
    have x := key (P A) (P B)
    have y := key (φ (P A)) (φ (P B))
    rw [← P.apply_submoduleDirectSum_eq_prod a b, ← P.image u (a.subbundle_directSum b) d fun _ => rfl, ← i] at x
    rw [← φ.map_prod, ← P.apply_submoduleDirectSum_eq_prod a b, ← h.image u (a.subbundle_directSum b) d fun _ => rfl] at y
    exact eq_of_le_of_rk_le (le_inf (φ.mono (i ▸ inf_le_left)) (φ.le_scalarComap (i ▸ inf_le_right))) (by simp only [h.rk_eq] at y ⊢; linarith)

@[simp] theorem point_apply (A : X → Submodule k (ι → k)) : h.point A = φ (P A) := rfl

end Descends

namespace FlatSheafReading
variable {W : FlatSheaf k (Fin 2 → E) K} {W' : FlatSheaf k (Fin 2 → E) K'} (y : FlatSheafReading σ W) {y' : FlatSheafReading σ W'}

def Induces (φ : Lax K K') (y' : FlatSheafReading σ W') : Prop := ∀ H ⦃ι : Type⦄ [Finite ι] (A : _ → Submodule k (ι → k)), y'.div H A = φ (y.div H A)

theorem exists_induces (h : ∀ H, Descends φ (y.div H)) (f : ∀ {x} {Y : K.Sub (Fin 4)}, W.Fin x Y → W'.Fin x (φ Y))
    (n : ∀ {x} {Y : K.Sub (Fin 4)}, W.Neutral x Y → W'.Neutral x (φ Y)) : ∃ y' : FlatSheafReading σ W', y.Induces φ y' :=
  ⟨⟨⟨fun H => (h H).point, fun H => ⟨by simp [Descends.point]⟩, fun H n => LPoint.ext fun _ _ A b => by simp [b, y.div_apply H n b]⟩,
    fun H j x => f (y.fin_line H j x), fun H i j _ e => n (y.axis H i j e), fun H j _ e => n (y.diag H j e)⟩, fun _ _ _ _ => rfl⟩

variable {y}

omit [φ.KeepsScalars k] in
theorem Induces.pencil (h : y.Induces φ y') (H i a) : y'.point H i a pencil = φ (y.point H i a pencil) := by
  rw [point, point, LPoint.point_apply _ .pencil, LPoint.point_apply _ .pencil, h]

variable [Uncountable k] {Q : Subquot K Unit}

theorem exists_subquot {W'} (w : W.IsSubquot Q W') (b : y.Invariant Q.bot) (t : y.Invariant Q.top) : ∃ y' : FlatSheafReading σ W', y.Induces Q.lax y' := by
  refine y.exists_induces (fun H => ⟨fun A => mul_left_cancel₀ Q.size_pos.ne' ?_, fun f A B p q e => ?_⟩) w.fin_lax (w.neutral_lax (b.1 _) (t.1 _))
  · rw [Q.rk_lax, (t.2 H).rk_eq, (b.2 H).rk_eq, Subquot.size]; ring
  · have r {ι} [Finite ι] (Y : K.Sub ι) : Q.lax (Y ⊓ Q.top.pow ι) = Q.lax Y := Q.raise_inj.1 (by simp [Q.raise_lax])
    rw [← r, (t.2 H).image f p q e, Q.lax_scalarMap _ inf_le_right, r]

end FlatSheafReading
end GaussianFoundations.Points.Construction

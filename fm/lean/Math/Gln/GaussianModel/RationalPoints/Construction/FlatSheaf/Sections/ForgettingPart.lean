import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Basic
import Gln.GaussianModel.RationalPoints.Scalars.Matrix

noncomputable section
namespace GaussianFoundations.Points.Construction.FlatSheaf
open Lin.Sub
variable {Z : Flow} {S : Zeros.Spectrum Z} {k : Type} [Field k] {ι κ U : Type} [Finite ι] [Finite κ] [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U]
  {K K' : Lin} [Ranked K] [Module k K.M] [Linear k K] [Ranked K'] [Module k K'.M] [Linear k K']

structure Onto (G : FlatSheaf k U K) (G' : FlatSheaf k U K') (r : ℝ) where
  V : K.Sub Unit
  raise {ι : Type} [Finite ι] : K'.Sub ι → K.Sub ι
  pos : 0 < r
  raise_bot {ι : Type} [Finite ι] : raise ⊥ = V.pow ι
  raise_inf {ι : Type} [Finite ι] (X Y : K'.Sub ι) : raise (X ⊓ Y) = raise X ⊓ raise Y
  raise_kcomap {ι κ : Type} [Finite ι] [Finite κ] (f : Matrix κ ι k) (X : K'.Sub κ) : raise (X.scalarComap f) = (raise X).scalarComap f
  surjective {ι : Type} [Finite ι] {E : K.Sub ι} : V.pow ι ≤ E → ∃ X, raise X = E
  rk_raise {ι : Type} [Finite ι] (X : K'.Sub ι) : rk (raise X) = rk (V.pow ι) + r * rk X
  fin {ι : Type} [Finite ι] {p} {X : K'.Sub ι} : G.Fin p (raise X) ↔ G'.Fin p X
  ht_raise {ι : Type} [Finite ι] {p} {X : K'.Sub ι} : G'.Fin p X → G.ht p (raise X) = r * G'.ht p X
  h0_raise {ι : Type} [Finite ι] {p} {X Y : K'.Sub ι} : G'.IsBundleQuotientAlong p X Y → ∀ t, G.h0 p (raise X) (raise Y) t = r * G'.h0 p X Y t

structure Split (G : FlatSheaf k U K) (G' : FlatSheaf k U K') (r : ℝ) (T : K.Sub Unit) extends G.Onto G' r where
  inf_eq : T ⊓ V = ⊥
  rk_le : r ≤ rk T

namespace Split
variable {G : FlatSheaf k U K} {G' : FlatSheaf k U K'} {r : ℝ} {T : K.Sub Unit} (Q : G.Split G' r T) {p : U} {X Y : K'.Sub ι} {E : K.Sub ι}

theorem raise_mono (l : X ≤ Y) : Q.raise X ≤ Q.raise Y := by rw [← inf_eq_left, ← Q.raise_inf, inf_eq_left.2 l]
theorem le_raise (X : K'.Sub ι) : Q.V.pow ι ≤ Q.raise X := Q.raise_bot (ι := ι) ▸ Q.raise_mono bot_le
theorem raise_top : Q.raise (⊤ : K'.Sub ι) = ⊤ := by simpa using Q.raise_kcomap (0 : Matrix ι ι k) ⊤

theorem neutral_V : G.Neutral p (Q.V.pow ι) :=
  Q.raise_bot (ι := ι) ▸ G.neutral_iff.2 ⟨Q.fin.2 (Class.bot _), by simp [Q.ht_raise]⟩

theorem pow_inf : T.pow ι ⊓ Q.V.pow ι = ⊥ :=
  le_bot_iff.1 fun x m => funext fun i => congrFun (mem_bot.1 (Q.inf_eq.le ⟨mem_pow.1 m.1 i, mem_pow.1 m.2 i⟩)) ()

theorem pow_sup : T.pow ι ⊔ Q.V.pow ι = ⊤ := eq_of_le_of_rk_le le_top <| by
  have h := rk_sup_add_inf (T.pow ι) (Q.V.pow ι)
  have e := Q.rk_raise (⊤ : K'.Sub ι)
  rw [Q.pow_inf, rk_bot, rk_pow T] at h; rw [Q.raise_top, rk_top (L := K')] at e
  nlinarith [Q.rk_le, (Nat.card ι).cast_nonneg (α := ℝ)]

def up (X : K'.Sub ι) : K.Sub ι := Q.raise X ⊓ T.pow ι

theorem up_sup_V (X : K'.Sub ι) : Q.up X ⊔ Q.V.pow ι = Q.raise X := by rw [up, inf_sup_assoc_of_le _ (Q.le_raise X), Q.pow_sup, inf_top_eq]

theorem rk_up (X : K'.Sub ι) : rk (Q.up X) = r * rk X := by
  have h := rk_sup_add_inf (Q.up X) (Q.V.pow ι)
  rw [Q.up_sup_V, Q.rk_raise, up, inf_assoc, Q.pow_inf, inf_bot_eq, rk_bot] at h
  rw [up]; linarith

theorem up_inf (X Y : K'.Sub ι) : Q.up (X ⊓ Y) = Q.up X ⊓ Q.up Y := by rw [up, Q.raise_inf, inf_inf_distrib_right]; rfl
theorem up_top : Q.up ⊤ = T.pow ι := by rw [up, Q.raise_top, top_inf_eq]
theorem up_bot : Q.up (⊥ : K'.Sub ι) = ⊥ := rk_eq_zero.1 (by simp [Q.rk_up])

theorem up_le_iff : Q.up X ≤ Q.up Y ↔ X ≤ Y := by
  refine ⟨fun l => inf_eq_left.1 (eq_of_le_of_rk_le inf_le_left (le_of_mul_le_mul_left ?_ Q.pos)), fun l => inf_le_inf_right _ (Q.raise_mono l)⟩
  rw [← Q.rk_up, ← Q.rk_up, Q.up_inf, inf_eq_left.2 l]

theorem up_injective (e : Q.up X = Q.up Y) : X = Y := (Q.up_le_iff.1 e.le).antisymm (Q.up_le_iff.1 e.ge)
theorem up_kcomap (f : Matrix ι κ k) (X : K'.Sub ι) : Q.up (X.scalarComap f) = (Q.up X).scalarComap f ⊓ T.pow κ := by rw [up, Q.raise_kcomap, scalarComap_inf_pow]; rfl

theorem exists_up (E : K.Sub ι) : ∃ X, Q.up X = E ⊓ T.pow ι := (Q.surjective (E := E ⊓ T.pow ι ⊔ _) le_sup_right).imp fun _ e => by
  rw [up, e, sup_inf_assoc_of_le _ inf_le_right, inf_comm (Q.V.pow ι), Q.pow_inf, sup_bot_eq]

private theorem choose_kcomap (f : Matrix ι κ k) (E : K.Sub ι) : (Q.exists_up (E.scalarComap f)).choose = (Q.exists_up E).choose.scalarComap f :=
  Q.up_injective (by rw [Q.up_kcomap, (Q.exists_up _).choose_spec, (Q.exists_up _).choose_spec, scalarComap_inf_pow])

def down : Lax K K' where
  toFun E := (Q.exists_up E).choose
  map_top := Q.up_injective (by rw [(Q.exists_up _).choose_spec, Q.up_top, top_inf_eq])
  map_bot := Q.up_injective (by rw [(Q.exists_up _).choose_spec, Q.up_bot, bot_inf_eq])
  le_comap {_ _ _ _ f X Y} l := by
    rw [← scalarComap_toK (k := k), ← choose_kcomap, ← Q.up_le_iff, (Q.exists_up _).choose_spec, (Q.exists_up _).choose_spec, scalarComap_toK]
    gcongr

theorem up_down (E : K.Sub ι) : Q.up (Q.down E) = E ⊓ T.pow ι := (Q.exists_up E).choose_spec
theorem down_kcomap (f : Matrix ι κ k) (E : K.Sub ι) : Q.down (E.scalarComap f) = (Q.down E).scalarComap f := Q.choose_kcomap f E

instance : Q.down.KeepsScalars k := ⟨fun l => (Q.down.mono l).trans (Q.down_kcomap ..).le⟩

theorem le_down_iff : X ≤ Q.down E ↔ Q.up X ≤ E := by rw [← Q.up_le_iff, Q.up_down, le_inf_iff]; exact and_iff_left inf_le_right
theorem down_inf (E E' : K.Sub ι) : Q.down (E ⊓ E') = Q.down E ⊓ Q.down E' := eq_of_forall_le_iff (by simp [le_down_iff])

theorem fin_up (t : G.Fin p T) : G.Fin p (Q.up X) ↔ G'.Fin p X :=
  ⟨fun h => Q.fin.1 (Q.up_sup_V X ▸ Class.sup _ h Q.neutral_V.1), fun h => Class.inf _ (Q.fin.2 h) (Class.pow _ t)⟩

theorem le_ht_up (t : G.Fin p T) (h : G'.Fin p X) : r * G'.ht p X ≤ G.ht p (Q.up X) := by
  rw [← Q.ht_raise h, ← Q.up_sup_V]; exact G.ht_sup_neutral ((Q.fin_up t).2 h) Q.neutral_V

theorem fin_down (t : G.Fin p T) (h : G.Fin p E) : G'.Fin p (Q.down E) := (Q.fin_up t).1 (by rw [Q.up_down]; in_class)

theorem ht_down_le (t : G.Fin p T) (h : G.Fin p E) : r * G'.ht p (Q.down E) ≤ G.ht p E + Nat.card ι * G.ht p T := by
  grw [Q.le_ht_up t (Q.fin_down t h), Q.up_down, G.ht_inf_le h (Class.pow _ t), G.ht_pow t]

theorem ht_up (t : G.Neutral p T) (h : G'.Fin p X) : G.ht p (Q.up X) = r * G'.ht p X :=
  ((G.ht_inf_neutral (Q.fin.2 h) (Class.pow _ t)).trans (Q.ht_raise h).le).antisymm (Q.le_ht_up t.1 h)

theorem h0_up (t : G.Neutral p T) (h : G'.IsBundleQuotientAlong p X Y) (a : ℝ) : G.h0 p (Q.up X) (Q.up Y) a = r * G'.h0 p X Y a := by
  have u : G.IsBundleQuotientAlong p (Q.up X) (Q.up Y) := ⟨(Q.fin_up t.1).2 h.1, (Q.fin_up t.1).2 h.2, Q.up_le_iff.2 h.3⟩
  have v : G.IsBundleQuotientAlong p (Q.raise X) (Q.raise Y) := ⟨Q.fin.2 h.1, Q.fin.2 h.2, Q.raise_mono h.3⟩
  rw [← Q.h0_raise h]
  refine (G.h0_inf_le v (Class.pow _ t.1) a).antisymm (show _ ≤ G.h0 p (Q.up X) (Q.up Y) a from ?_)
  have l := G.h1_sup_le u Q.neutral_V.1 a
  have e := G.h0_sub_h1 u a
  have e' := G.h0_sub_h1 v a
  simp only [Q.up_sup_V, Q.rk_up, Q.rk_raise, Q.ht_up t, Q.ht_raise, h.1, h.2] at l e e'
  linarith

end Split
end GaussianFoundations.Points.Construction.FlatSheaf

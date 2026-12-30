import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.ForgettingPart
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Intersection
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Limit

noncomputable section
namespace GaussianFoundations.Points.Construction.FlatSheaf.Split
open Lin.Sub
variable {Z : Flow} {S : Zeros.Spectrum Z} {k : Type} [Field k] {ι U : Type} [Finite ι] [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U]
  {K K₀ K₁ K₂ : Lin} [Ranked K] [Module k K.M] [Linear k K] [Ranked K₀] [Module k K₀.M] [Linear k K₀] [Ranked K₁] [Module k K₁.M] [Linear k K₁]
  [Ranked K₂] [Module k K₂.M] [Linear k K₂] {N : Submodule ℝ S.N} [IsProbeSpace N] {G : FlatSheaf k (U × N) K₀} {G₁ : FlatSheaf k (U × N) K₁}
  {G₂ : FlatSheaf k (U × N) K₂} {r : ℝ} {T : K₀.Sub Unit} (Q : G.Split G₁ r T) (R : G.Split G₂ r T)

private theorem up_eq (X : K₂.Sub ι) : Q.up (Q.down (R.raise X)) = R.up X := Q.up_down _

private theorem comap_eq {κ : Type} [Finite κ] (f : Mat κ ι) (X : K₂.Sub ι) : Q.down (R.raise (X.comap f)) = (Q.down (R.raise X)).comap f := by
  rw [← scalarComap_toK (k := k), R.raise_kcomap, Q.down_kcomap, scalarComap_toK]

def exchange : Emb K₂ K₁ := Spec.embOf
  { toFun X := Q.down (R.raise X)
    map_top := by simp [R.raise_top]
    map_bot := Q.up_injective (by rw [up_eq, up_bot, up_bot])
    le_comap l := (Q.down.mono (R.raise_mono l)).trans (comap_eq ..).le
    rk_eq X := mul_left_cancel₀ Q.pos.ne' (by rw [← Q.rk_up, up_eq, R.rk_up]) }
  fun f X Y => by simp only [R.raise_inf, Q.down_inf, comap_eq, le_rfl]

theorem up_exchange (X : K₂.Sub ι) : Q.up (Q.exchange R X) = R.up X := Q.up_down _

theorem fin_exchange {p} (t : G.Fin p T) {X : K₂.Sub ι} : G₁.Fin p (Q.exchange R X) ↔ G₂.Fin p X := by rw [← Q.fin_up t, up_exchange, R.fin_up t]

theorem ht_exchange {p} (t : G.Neutral p T) {X : K₂.Sub ι} (h : G₂.Fin p X) : G₁.ht p (Q.exchange R X) = G₂.ht p X :=
  mul_left_cancel₀ Q.pos.ne' (by rw [← Q.ht_up t ((Q.fin_exchange R t.1).2 h), up_exchange, R.ht_up t h])

theorem neutral_exchange {p} (t : G.Neutral p T) {X : K₂.Sub ι} (h : G₂.Neutral p X) : G₁.Neutral p (Q.exchange R X) :=
  G₁.neutral_iff.2 ⟨(Q.fin_exchange R t.1).2 h.1, (Q.ht_exchange R t h.1).trans (G₂.ht_of_neutral h)⟩

theorem layered {W : FlatSheaf k U K} {Λ V A} (t : ∀ v, G.Neutral (v, 0) T) (h : W.Layered G₂ Λ V A) :
    W.Layered G₁ ((Q.exchange R).comp Λ) (fun a => Q.exchange R (V a)) A := by
  have := h.scalars
  have e {ι : Type} [Finite ι] (Y : K.Sub ι) (a) : (Q.exchange R).comp Λ Y ⊓ (Q.exchange R (V a)).pow ι = Q.exchange R (Λ Y ⊓ (V a).pow ι) := by simp
  refine ⟨⟨fun {_ _ _ _ f _ Y} l => (Q.down.mono (R.raise_mono (Λ.le_scalarComap l))).trans (by rw [R.raise_kcomap, Q.down_kcomap]; rfl)⟩, fun _ _ l => Lax.mono _ (h.mono l),
    fun v a => Q.neutral_exchange R (t v) (h.neutral v a), fun y => (Q.fin_exchange R (t _).1).2 (h.fin y), fun Y _ p l => by rw [e, Emb.rk_eq, h.rk_eq Y p l],
    fun {ι _ Y' Y v a' a} y' y o p l l' b => ?_, fun {ι _ Y X v a' a _ _ _} q m p l l' f lo hi => ?_⟩
  · have s : G₂.IsBundleQuotientAlong (v, 0) (Λ Y' ⊓ (V a).pow ι ⊔ (V a').pow ι) (Λ Y ⊓ (V a).pow ι ⊔ (V a').pow ι) := by
      have := h.fin y; have := h.fin y'; have := G₂.fin_of_neutral (h.neutral v a); have := G₂.fin_of_neutral (h.neutral v a')
      exact ⟨by in_class, by in_class, by gcongr⟩
    rw [← h.h0_eq y' y o p l l', e, e, ← Lax.map_pow, ← Hom.map_sup, ← Hom.map_sup]; congr 1
    refine mul_left_cancel₀ Q.pos.ne' ?_
    rw [← Q.h0_up (t v) ⟨(Q.fin_exchange R (t v).1).2 s.1, (Q.fin_exchange R (t v).1).2 s.2, Lax.mono _ s.3⟩, up_exchange, up_exchange, R.h0_up (t v) s]
  · obtain ⟨X, rfl⟩ : ∃ E, Q.exchange R E = X := ⟨R.exchange Q X, Q.up_injective (by rw [up_exchange, up_exchange])⟩
    rw [Q.fin_exchange R (t v).1] at f; rw [← Lax.map_pow, Emb.le_iff] at lo hi
    rw [e, ← Lax.map_pow, ← Hom.map_sup, Emb.excess_hom_eq, Emb.rk_eq, Emb.rk_eq, Q.ht_exchange R (t v) f]
    exact h.descend q m p l l' f lo hi

end GaussianFoundations.Points.Construction.FlatSheaf.Split

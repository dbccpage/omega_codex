import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Grading.Stage
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.StagesAndLimit

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Stages
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι : Type} [AddCommGroup U]
  [Module ℝ U] [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] [Finite ι] {k : Type} [Field k] [Module k L.M] [Scalars k L] [c.C.toClass.HasScalars k]
  {W : Stages c U I} {𝒰 : Ultrafilter I} {K : Lin} [Ranked K] [Module k K.M] [Linear k K] {Λ : W.Limit 𝒰 k K} {F : FlatSheaf k U K} {x : U}

namespace Chain
variable (Λ) (C : W.Chain) (l : ℕ) (X : W.Family ι) (A : K.Sub ι)

structure Inside : Prop where
  lim : Λ.To X A
  ge : C.pow l ≤ X
  le : X ≤ C.pow (l + 1)

structure Tends (F : FlatSheaf k U K) (G : ℕ → K.Sub Unit) : Prop where
  gives : Λ.Gives F
  neutral (i v) : F.Neutral v (G i)
  lim (i) : Λ.To (C.step i) (G i)
  best (i v) : W.Best 𝒰 (C.step i) v

variable {Λ C l X A} {G : ℕ → K.Sub Unit} {X' : W.Family ι} {A' : K.Sub ι}

theorem Inside.has (h : C.Inside Λ l X A) (n j) : (C.piece n j l).Has (X n j) := ⟨(h.lim.has.has n j).sh, h.ge n j, h.le n j⟩

private theorem best_inf_sup (h' : Λ.To X' A') (h : Λ.To X A) (f' : W.Fin X') (f : W.Fin X) (b' : W.Best 𝒰 X' x) (b : W.Best 𝒰 X x) (l : A' ≤ A) :
    W.Best 𝒰 (fun n j => X' n j ⊓ X n j) x ∧ W.Best 𝒰 (fun n j => X' n j ⊔ X n j) x := by
  suffices ∀ ε > 0, ∃ t, ∀ᶠ n in 𝒰, max ((W n).price x (fun j => X' n j ⊓ X n j) t) ((W n).price x (fun j => X' n j ⊔ X n j) t) ≤ ε from
    ⟨fun ε p => (this ε p).imp fun _ h => h.mono fun _ => le_of_max_le_left, fun ε p => (this ε p).imp fun _ h => h.mono fun _ => le_of_max_le_right⟩
  intro ε p
  have p : 0 < ε / 6 := by positivity
  obtain ⟨s, a'⟩ := b' _ p
  obtain ⟨t, a⟩ := b _ p
  obtain ⟨T, s', t', z⟩ : ∃ T, s ≤ T ∧ t ≤ T ∧ 0 ≤ T := ⟨max s (max t 0), by simp⟩
  refine ⟨T, ?_⟩
  filter_upwards [a', a, (((h'.le_iff h).1 l).const_mul (2 * T)).eventually_le_const (by rwa [mul_zero])] with n a' a e
  linarith [f'.price_max_slopeTail_inf_sup_le f n x z, f'.price_stageDegreeExcess_antitone n x s', f.price_stageDegreeExcess_antitone n x t']

namespace Tends
variable (h : C.Tends Λ F G)
include h

theorem inside (t : Λ.To X A) (l) : C.Inside Λ l (fun n j => X n j ⊓ C.pow (l + 1) n j ⊔ C.pow l n j) (A ⊓ (G (l + 1)).pow ι ⊔ (G l).pow ι) :=
  ⟨(t.inf (h.lim _).pow).sup (h.lim _).pow, fun _ _ => le_sup_right, fun n j => sup_le inf_le_right (C.pow_le l n j)⟩

variable (ι) in
theorem tendsto_ht (l x) : Tendsto (fun n => (W n).ht x (C.pow (ι := ι) l n)) 𝒰 (𝓝 0) := by
  have := (h.gives.tendsto_ht (h.lim l) (C.fin l) (h.best l x)).const_mul (Nat.card ι : ℝ)
  rw [F.ht_of_neutral (h.neutral l x), mul_zero] at this
  exact this.congr fun n => by gather_sums; exact Stage.sum_congr _ fun j => (((C.fin l).piece n j).ht_pow x).symm

theorem best_pow (l x) : W.Best 𝒰 (C.pow l : W.Family ι) x := h.gives.best_of_le (h.lim l).pow (C.fin l).pow (.of_forall fun _ => le_rfl) <| by
  rw [F.ht_of_neutral (Class.pow _ (h.neutral l x))]; exact h.tendsto_ht ι l x

theorem exists_ge (i : C.Inside Λ l X' A') (f' : W.Fin X') (b' : W.Best 𝒰 X' x) (a : F.Fin x A) (ge : A' ≤ A) (le : A ≤ (G (l + 1)).pow ι) :
    ∃ X ≥ X', C.Inside Λ l X A ∧ W.Fin X ∧ W.Best 𝒰 X x := by
  obtain ⟨X, t, f, b⟩ := h.gives.exists_best_at a
  have t₁ := inf_of_le_left le ▸ t.inf (h.lim (l + 1)).pow
  have f₁ := f.inf (C.fin (l + 1)).pow
  exact ⟨_, fun _ _ => le_sup_left, ⟨sup_of_le_right ge ▸ i.lim.sup t₁, fun n j => le_sup_of_le_left (i.ge n j), fun n j => sup_le (i.le n j) inf_le_right⟩, f'.sup f₁,
    (best_inf_sup i.lim t₁ f' f₁ b' (best_inf_sup t (h.lim _).pow f (C.fin _).pow b (h.best_pow _ x) le).1 ge).2⟩

theorem exists_best (a : F.Fin x A) (ge : (G l).pow ι ≤ A) (le : A ≤ (G (l + 1)).pow ι) : ∃ X, C.Inside Λ l X A ∧ W.Fin X ∧ W.Best 𝒰 X x :=
  (h.exists_ge ⟨(h.lim l).pow, le_rfl, C.pow_le l⟩ (C.fin l).pow (h.best_pow l x) a ge le).imp fun _ => And.right

variable (i : C.Inside Λ l X A) (f : W.Fin X) (b : W.Best 𝒰 X x)
include i f b

theorem tendsto_sub : Tendsto (fun n => (W n).ht x (X n) - (W n).ht x (C.pow (ι := ι) l n)) 𝒰 (𝓝 (F.ht x A)) := by
  simpa using (h.gives.tendsto_ht i.lim f b).sub (h.tendsto_ht ι l x)

theorem price_tendsto_h0_add_h1_in_piece (t : ℝ) : Tendsto (fun n => (W n).h0 x (X n) (C.pow (l + 1) n) (-t) + (W n).h1 x (C.pow l n) (X n) t) 𝒰
    (𝓝 (F.h0 x A ((G (l + 1)).pow ι) (-t) + F.h1 x ((G l).pow ι) A t)) :=
  (h.gives.tendsto_h0 i.lim (h.lim _).pow f (C.fin _).pow b (h.best_pow _ x) i.le _).add
    (h.gives.tendsto_h1 (h.lim _).pow i.lim (C.fin _).pow f (h.best_pow _ x) b i.ge t)

end Tends
end Chain
end GaussianFoundations.Points.Construction.Flat.Stages

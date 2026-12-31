import Gln.GaussianModel.MaassForms.Curve.ChineseRemainder.Separation
import Gln.GaussianModel.MaassForms.Curve.ChineseRemainder.Jets
import Gln.GaussianModel.MaassForms.Curve.IsomorphicFrames

noncomputable section

namespace Maass.Curve.Var

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor Ω'] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι]
  {C : Curve Ω G P} (v : C.Var) {T : Frame Ω G P} {A B : Ω.Sub ι} {ε : ℝ} {σ : PartialFieldEmb v.const Ω'} {y y' : PPoint v.field Ω'}

def Moves (g : G) (y y' : PPoint v.field Ω') : Prop := ∀ (ι : Type) [Finite ι] (A : Ω.Sub ι), v.field A → y' A = y (v.tr g A)

theorem moves_of_same {g g' : G} (h : Remainder.Same g y g' y') : v.Moves (g'⁻¹ * g) y y' := fun ι _ A a => by
  simpa only [Remainder.shift_apply, v.tr_tr _ _ a, inv_mul_cancel, v.tr_one a] using (h ι _ (v.field_tr g'⁻¹ a)).symm

theorem exists_away {V : Set G} (n : V ∈ 𝓝 1) : ∃ U ∈ 𝓝 (1 : G), ∀ ψ : Profile G, support ψ ⊆ U → ∀ {Ω' : Lin} [Tensor Ω'] (y y' : PPoint v.field Ω'),
    (∀ g ∈ V, ¬v.Moves g y y') → Remainder.Away ψ y ψ y' :=
  let ⟨_, u, h⟩ := exists_nhds_one_split n
  ⟨_, inter_mem u (inv_mem_nhds_one G u), fun _ s _ _ _ _ d _ _ p p' e => d _ (h _ (s p'.ne').2 _ (s p.ne').1) (v.moves_of_same e)⟩

theorem fill (b : v.Subbundle₃ B) (M : ℝ) (p : 0 < ε) : ∃ W, ∀ T ∈ v.frames, W ≤ T.width → On T.sitesᶜ B → ∀ {Ω' : Lin} [Tensor Ω'] (σ : PartialFieldEmb v.const Ω') (L),
    L ≤ σ (T.K 0) → On T.sites L → rk (T.K 0) - rk L ≤ M * T.unit → rk B * (rk (T.K 0) - rk L) - ε * T.unit ≤ exc (σ (v.Γ T B)) (L.pow ι) := Remainder.fill b M p

theorem rk_inf_K [Fintype κ] (m : T ∈ v.frames) {y : κ → PPoint v.field Ω'} (e : ∀ k, (y k).Extends σ) {ψ : κ → Profile G}
    (d : Pairwise fun a b => ∀ g g', 0 < ψ a g → 0 < ψ b g' → ¬v.Moves (g'⁻¹ * g) (y a) (y b)) :
    rk (σ (T.K 0) ⊓ Finset.univ.inf fun k => y k (T.K ((ψ k).about v.pt))) = T.unit * max (T.width - ∑ k, (ψ k).mass) 0 :=
  Remainder.rk_meet m e (d.mono fun _ _ h g g' p p' s => h g g' p p' (v.moves_of_same s))

theorem moves_of_dist (m : T ∈ v.frames) (e : y.Extends σ) (e' : y'.Extends σ) {ψ : Profile G} (l : 2 * ψ.mass ≤ T.width)
    (h : dist (y (T.K (ψ.about v.pt))) (y' (T.K (ψ.about v.pt))) < 2 * T.unit * ψ.mass) : ∃ g g', 0 < ψ g ∧ 0 < ψ g' ∧ v.Moves (g'⁻¹ * g) y y' := by
  by_contra! n
  exact h.ne (Remainder.dist_of_away m e e' l fun g g' p p' s => n g g' p p' (v.moves_of_same s))

theorem exists_separating : ∃ B : Ω.Sub Unit, v.Subbundle₃ B ∧ ∀ V ∈ 𝓝 (1 : G), ∃ δ > 0, ∀ {Ω' : Lin} [Tensor Ω'] (σ : PartialFieldEmb v.const Ω') (y y' : PPoint v.field Ω'),
    y.Extends σ → y'.Extends σ → dist (y B) (y' B) ≤ δ → ∃ g ∈ V, v.Moves g y y' := by
  refine (Remainder.exists_separating v).imp fun B ⟨b, h⟩ => ⟨b, fun V n => ?_⟩
  obtain ⟨U, u, a⟩ := v.exists_away n
  obtain ⟨ψ, s, δ, p, h⟩ := h U u
  refine ⟨_, half_pos p, fun σ y y' e e' d => ?_⟩
  by_contra! n
  linarith [h σ y y' e e' (a ψ s y y' n)]

theorem card_special (a : v.field A) (b : v.field B) {V : Set G} (n : V ∈ 𝓝 1) (p : 0 < ε) : ∃ N, ∀ {Ω' : Lin} [Tensor Ω'] (σ : PartialFieldEmb v.const Ω')
    (y : Fin N → PPoint v.field Ω'), (∀ k, (y k).Extends σ) → (Pairwise fun a b => ∀ g ∈ V, ¬v.Moves g (y a) (y b)) →
      ∃ k, exc A B - ε < exc (y k A) (y k B) := by
  obtain ⟨U, u, w⟩ := v.exists_away n
  obtain ⟨α, s, N, h⟩ := ((thin_support u).and (Remainder.card_special a b p)).exists
  exact ⟨N, fun σ y e d => h σ y e (d.mono fun _ _ => w α ((subset_tsupport _).trans s) _ _)⟩

theorem eq_of_K (m : T ∈ v.frames) (p : 0 < T.width) (e : y.Extends σ) (e' : y'.Extends σ)
    (h : ∀ ψ : Profile G, y (T.K (ψ.about v.pt)) = y' (T.K (ψ.about v.pt))) (a : v.field A) : y A = y' A := by
  by_contra n
  obtain ⟨U, u, w⟩ := v.exists_away (((Remainder.continuous_shift y a).tendsto 1).eventually_ne (b₂ := y' A) (by rwa [Remainder.shift_apply, v.tr_one a]))
  obtain ⟨α, s, q, l⟩ := ((thin_support u).and (thin_mass_pos.and (tendsto_mass_thin.eventually_le_const (half_pos p)))).exists
  simpa [h, q.ne', T.unit_pos.ne'] using
    Remainder.dist_of_away m e e' (by linarith) (w α ((subset_tsupport _).trans s) y y' fun g n f => n (f ι A a).symm)

theorem excess_sections_point_eq (m : T ∈ v.frames) (a : v.dom T A) (e : y.Extends σ) (ψ : Profile G) :
    exc (σ (v.Γ T A)) ((y (T.K (ψ.about v.pt))).pow ι) = T.unit * (v.h0 A T.width - v.h0 A (T.width - ψ.mass)) := by
  have k := v.field_K m ψ
  refine le_antisymm ?_ (by grw [excess_eq_rank_sub_rank_inf₂, Remainder.rk_Γ_inf_point m a e, σ.rk_eq (v.const_Γ T A), v.rk_Γ m a, mul_sub])
  grw [← e.eq (v.const_Γ T A), ← y.map_pow k, y.exc_value_le₂ (v.const_le (v.const_Γ T A)) (Class.pow _ k), Remainder.excess_sections_kernel_pow m a, Divisor.mass_about]

end Maass.Curve.Var

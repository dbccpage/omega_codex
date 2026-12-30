import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Restriction.Sections
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.StagesAndLimit
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.SectionAlgebra

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Cutting.Setting
open Filter Topology Rules Lin.Sub Scale
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] [Finite ι] {W : Stages c U I} {M : Master W} {𝒰 : Ultrafilter I} {N : Submodule ℝ c.spectrum.N} [IsProbeSpace N]
  {A r r' b : ℝ} {C : Setting M 𝒰 N A} {k : Type} [Field k] [Module k L.M] [Scalars k L] [c.C.toClass.HasScalars k] {K : Lin} [Ranked K] [Module k K.M] [Linear k K]
  {F : FlatSheaf k U K} {Λ : W.Limit 𝒰 k K} {G : F.Untwisted M.x N A} {X X₁ X₂ : W.Family ι} {Y Y₁ Y₂ : K.Sub ι}

theorem tendsto_count (g : Λ.Gives F) (h : Λ.To X Y) (f : W.Fin X) {x} (b : W.Best 𝒰 X x) (a) : Tendsto (fun n => (W n).h0 x (W.bot n) (X n) a) 𝒰 (𝓝 (F.h0 x ⊥ Y a)) :=
  g.tendsto_h0 Λ.to_bot h W.fin_bot f g.neutral.best_bot b (fun n j => (f.has n j).bot_le) a

@[simp] theorem comass_start : comass C.start.ξ = 0 := by simp [comass]

namespace Slice
variable (t : C.Slice) {R : M.Realises Λ G.toValues A} {S S' : t.stages.Family ι} {E E' : G.lin.Sub ι}

theorem P_bot : t.P (W.bot : W.Family ι) = t.ev t.stages.bot := funext₂ fun _ _ => congrArg _ Spot.pow_Φ_lo.symm
theorem P_top : t.P (W.top : W.Family ι) = t.ev t.stages.top := funext₂ fun _ _ => congrArg _ Spot.pow_Φ_hi.symm
theorem bot_le (h : t.stages.Has S) : t.P W.bot ≤ t.ev S := t.P_bot.trans_le (t.ev_mono t.stages.has_bot h fun i j => (h.has i j).bot_le)
theorem le_top (h : t.stages.Has S) : t.ev S ≤ t.P W.top := t.P_top.trans_ge (t.ev_mono h t.stages.has_top fun i j => (h.has i j).le_top)
theorem bundles_bot : Bundles (t.P (W.bot : W.Family ι)) := t.P_bot (ι := ι) ▸ t.bundles t.stages.fin_bot
theorem bundles_top : Bundles (t.P (W.top : W.Family ι)) := t.P_top (ι := ι) ▸ t.bundles t.stages.fin_top

theorem near (h : (R.exact t.a).To S E) (h' : (R.exact t.a).To S' E') (l : E ≤ E') : C.scale.Near C.filter (t.ev S) (t.ev S') :=
  (excess_eq_zero₂.2 l ▸ (h.tendsto_excess₂ h').comp C.tendsto_val).congr fun i => (t.scale_excess_ev_eq h.has h'.has i).symm

theorem tendsto_rk (h : (R.exact t.a).To S E) : Tendsto (fun i => C.scale.rk (t.ev S) i - C.scale.rk (t.P (W.bot : W.Family ι)) i) C.filter (𝓝 (rk E)) :=
  (excess_bot₂ E ▸ (h.tendsto_excess₂ (R.exact t.a).to_bot).comp C.tendsto_val).congr fun i => by
    rw [Function.comp_apply, ← t.scale_excess_ev_eq h.has t.stages.has_bot, Scale.sequence_excess_eq_rk_sub, ← P_bot, inf_of_le_right (t.bot_le h.has)]

theorem tendsto_gain (h : (R.exact t.a).To S E) (f : t.stages.Fin S) (best : t.stages.Best (M.ultra 𝒰) S (C.v, t.φ)) (b : ℝ) :
    Tendsto (C.scale.gain b (t.P W.bot) (t.ev S)) C.filter (𝓝 ((b - comass t.ξ) * rk E - G.sheaf.ht (C.v, t.φ) E)) := by
  refine (((h.tendsto_rk.const_mul _).sub ((R.gives_exact t.a).tendsto_ht h f best)).comp C.tendsto_val).congr fun i => ?_
  have l : t.stages.bot ≤ S := fun i j => (f.has i j).bot_le
  have e := t.stages.has_bot.h0_sub_h1 f.1 i.1 (C.v, t.φ) (b - comass t.ξ)
  have e' : C.scale.h0 (t.P W.bot) (t.ev S) b i - C.scale.h1 (t.P W.bot) (t.ev S) b i = C.scale.gain b (t.P W.bot) (t.ev S) i := by
    unfold gain; apply le_antisymm <;> each_piece j <;> rw [h0_sub_h1] <;> linarith
  rw [← t.h0_eq t.stages.fin_bot f l, ← t.h1_eq t.stages.fin_bot f l, ← P_bot, e', Stage.ht_bot, Stage.rk_bot] at e
  rw [e, Function.comp_apply]; ring

theorem best (f : t.stages.Fin S) (h : t.stages.Best (M.ultra 𝒰) S (C.v, t.φ)) : C.scale.Best C.filter (t.P W.bot) (t.ev S) (t.P W.top) := fun ε p => by
  obtain ⟨u, h⟩ := h ε p
  refine ⟨u + comass t.ξ, -u + comass t.ξ, (C.tendsto_val.eventually h).mono fun i h => ?_⟩
  rw [P_bot, P_top, t.h1_eq t.stages.fin_bot f fun i j => (f.has i j).bot_le, t.h0_eq f t.stages.fin_top fun i j => (f.has i j).le_top, add_sub_cancel_right,
    add_sub_cancel_right]
  exact ⟨h.trans' (Stage.sum_le _ fun j => le_add_of_nonneg_left ((f.piece i.1 j).h0_nonneg (Piece.fin_top _) (f.has i.1 j).le_top ..)),
    h.trans' (Stage.sum_le _ fun j => le_add_of_nonneg_right ((Piece.fin_bot _).h1_nonneg (f.piece i.1 j) (f.has i.1 j).bot_le ..))⟩

theorem near_Ψ (f : W.Fin X) : C.scale.Near C.filter (t.H X) (t.ev (M.exactΨ (M.first A) t.a X)) := by
  rw [t.ev_Ψ f]
  exact ((Near.refl _).le_inf ((t.near_P W.fin_top).mono (t.H_mono f W.fin_top fun n j => (f.has n j).le_top) le_rfl)).mono le_rfl le_sup_left

theorem Ψ_le (f : W.Fin X) : t.ev (M.exactΨ (M.first A) t.a X) ≤ t.H X ⊔ t.P W.bot := (t.ev_Ψ f).trans_le (sup_le_sup_right inf_le_left _)

theorem H_bot_le (f : W.Fin X) : t.H W.bot ≤ t.H X := t.H_mono W.fin_bot f fun n j => (f.has n j).bot_le
theorem H_le_top (f : W.Fin X) : t.H X ≤ t.H W.top := t.H_mono f W.fin_top fun n j => (f.has n j).le_top

end Slice

variable (g : Λ.Gives F) (R : M.Realises Λ G.toValues A)
include g R

variable (C ι) in
theorem embeds : C.scale.Embeds C.filter (C.start.H (W.bot : W.Family ι)) (C.start.H W.top) (C.start.P W.bot) (C.start.P W.top) where
  h₀ i j := (C.start.subquotient_H_bot_top ι i j).1
  h₃ i j := (C.start.subquotient_H_bot_top ι i j).2
  p₀ := C.start.bundles_bot
  p₃ := C.start.bundles_top
  h_le := C.start.H_bot_le W.fin_top
  p_le := C.start.P_top.trans_ge (C.start.bot_le (Stages.has_top _))
  near := C.start.near_P W.fin_bot
  injective := by
    have a := C.start.tendsto_rk (R.exact_Ψ (Λ.to_top (ι := ι)) W.fin_top g.neutral.best_top C.le)
    have b := C.start.tendsto_rk_H W.fin_top (tendsto_count g (Λ.to_top (ι := ι)) W.fin_top g.neutral.best_top C.a)
    rw [← G.rk_Ψ (Class.top _) C.le, mul_div_cancel_left₀ _ C.pos.ne'] at b
    rw [C.start.ev_Ψ W.fin_top] at a
    have l := C.start.H_bot_le (W.fin_top (ι := ι))
    have l' := (C.start.P_top (ι := ι)).trans_ge (C.start.bot_le (Stages.has_top _))
    refine Small.tendsto ((((Small.of (b.sub a))).add ((C.start.near_P (W.fin_bot (ι := ι))).small 1)).mono fun i => ?_)
      fun ε p => .of_forall fun i => (sub_nonpos.2 (Scale.sequence_excess_nonneg ..)).trans p.le
    generalize C.start.H (W.bot : W.Family ι) = H₀, C.start.H (W.top : W.Family ι) = H₃, C.start.P (W.bot : W.Family ι) = P₀, C.start.P (W.top : W.Family ι) = P₃ at l l'
    have m := C.scale.rk_modular (H₃ ⊓ P₃) P₀ i
    have n := C.scale.sequence_excess_nonneg H₃ P₃ i
    rw [show H₃ ⊓ P₃ ⊓ P₀ = H₃ ⊓ P₀ by order] at m
    simp only [Scale.sequence_excess_eq_rk_sub, show H₃ ⊓ P₀ ⊓ H₀ = H₀ ⊓ P₀ by order] at n ⊢; linarith
  h0 := by simpa [comass] using (C.start.small_sections ι).1
  h1 := by simpa [comass] using (C.start.small_sections ι).2
  values := by
    have n := (R.gives_exact C.a).neutral
    have t := (R.gives_exact C.a).tendsto_h0 (x := (C.v, 0)) ((R.exact C.a).to_bot (ι := ι)) (R.exact C.a).to_top (Stages.fin_bot _) (Stages.fin_top _) n.best_bot n.best_top
      (fun _ _ => Piece.bot_le_top _) 0
    rw [FlatSheaf.h0_of_nonpos _ (FlatSheaf.isBundleQuotientAlong_bot _ (Class.top _)) (Class.bot _) le_rfl] at t
    refine (Small.of (t.comp C.tendsto_val)).mono fun i => ?_
    rw [Slice.P_bot, Slice.P_top, C.start.h0_eq (Stages.fin_bot _) (Stages.fin_top _) fun _ _ => Piece.bot_le_top _, comass_start, sub_zero, sub_zero]; rfl
  above := (C.start.small_outside ι 0).1

theorem loss_le (t : C.Slice) (h : Λ.To X Y) (h₂ : Λ.To X₂ Y₂) (f₁ : W.Fin X₁) (f : W.Fin X) (f₂ : W.Fin X₂) (best : W.Best 𝒰 X M.x) (best₂ : W.Best 𝒰 X₂ M.x) (l : X₁ ≤ X)
    (q : G.sheaf.IsBundleQuotientAlong (C.v, 0) (G.Ψ C.a Y) (G.Ψ C.a Y₂)) (q' : G.sheaf.IsBundleQuotientAlong (C.v, t.φ) (G.Ψ t.a Y) (G.Ψ t.a Y₂))
    (cuts : C.scale.Cuts C.filter (C.start.H W.bot) (C.start.H X₁) (C.start.H X₂) (C.start.H W.top) C.start.K t.K b r) :
    letI d (a b : ℝ) (φ : N) := b * rk (G.Ψ a Y) - G.sheaf.ht (C.v, φ) (G.Ψ a Y) + G.sheaf.h0 (C.v, φ) (G.Ψ a Y) (G.Ψ a Y₂) b
    d C.a b 0 - d t.a (b - comass t.ξ) t.φ ≤ r := by
  have pair (t : C.Slice) (q : G.sheaf.IsBundleQuotientAlong (C.v, t.φ) (G.Ψ t.a Y) (G.Ψ t.a Y₂)) : ∃ S S₂ : C.Family ι, (Bundles S ∧ Bundles S₂) ∧ (t.P W.bot ≤ S ∧ S ≤ S₂ ∧ S₂ ≤ t.P W.top) ∧
      (C.scale.Best C.filter (t.P W.bot) S (t.P W.top) ∧ C.scale.Best C.filter (t.P W.bot) S₂ (t.P W.top)) ∧
      (C.scale.Near C.filter (t.H X) S ∧ C.scale.Near C.filter S (t.H X ⊔ t.P W.bot)) ∧ (C.scale.Near C.filter (t.H X₂) S₂ ∧ C.scale.Near C.filter S₂ (t.H X₂ ⊔ t.P W.bot)) ∧
      Tendsto (fun i => C.scale.gain b (t.P W.bot) S i + C.scale.h0 S S₂ b i) C.filter
        (𝓝 ((b - comass t.ξ) * rk (G.Ψ t.a Y) - G.sheaf.ht (C.v, t.φ) (G.Ψ t.a Y) + G.sheaf.h0 (C.v, t.φ) (G.Ψ t.a Y) (G.Ψ t.a Y₂) (b - comass t.ξ))) := by
    obtain ⟨S, S₂, s, s₂, u, u₂, v, v₂, l⟩ := (R.gives_exact t.a).exists_best_pair q
    have a := R.exact_Ψ h f best (t.le.trans C.le)
    have a₂ := R.exact_Ψ h₂ f₂ best₂ (t.le.trans C.le)
    exact ⟨_, _, ⟨t.bundles u, t.bundles u₂⟩, ⟨t.bot_le u.1, t.ev_mono u.1 u₂.1 l, t.le_top u₂.1⟩, ⟨t.best u v, t.best u₂ v₂⟩,
      ⟨(t.near_Ψ f).trans (t.near a s le_rfl), (t.near s a le_rfl).mono le_rfl (t.Ψ_le f)⟩,
      ⟨(t.near_Ψ f₂).trans (t.near a₂ s₂ le_rfl), (t.near s₂ a₂ le_rfl).mono le_rfl (t.Ψ_le f₂)⟩, (t.tendsto_gain s u v b).add
        ((((R.gives_exact t.a).tendsto_h0 s s₂ u u₂ v v₂ l _).comp C.tendsto_val).congr fun i => (t.h0_eq u u₂ l b i).symm)⟩
  obtain ⟨S₁, S₂, ⟨u, u₂⟩, ⟨l₀, l₁, l₂⟩, -, ⟨n, -⟩, ⟨-, n₂⟩, lim⟩ := pair C.start q
  obtain ⟨T₁, T₂, ⟨v, v₂⟩, ⟨k₀, k₁, k₂⟩, ⟨w, w₂⟩, ⟨-, m⟩, ⟨m₂, -⟩, lim'⟩ := pair t q'
  have e := C.embeds ι g R
  have sq (i j) : IsSubbundlePair (S₁ i j) (S₂ i j) := ⟨u i j, u₂ i j, l₁ i j⟩
  obtain ⟨S, s, low, high, opt⟩ : ∃ S, Bundles S ∧ S₁ ≤ S ∧ S ≤ S₂ ∧ ∀ i, C.scale.h0 S₁ S₂ b i ≤ C.scale.gain b S₁ S i := by
    refine ⟨fun i j => step (S₁ i j) (S₂ i j) (-(C.scale.shift i j + b)), fun i j => bundle_step (sq i j) _, fun i j => le_step (sq i j) _, fun i j => step_le (sq i j) _, fun i => ?_⟩
    unfold gain; each_piece j
    have := h0_step (sq i j) (-(C.scale.shift i j + b))
    rw [neg_neg] at this; linarith
  have n := n.mono le_rfl low
  have n₂ := n₂.mono high le_rfl
  have cut := e.cut s (l₀.trans low) (high.trans l₂) cuts (inf_eq_left.1 (C.start.H_inf W.fin_top)) t.bundles_K
    (by rw [t.H_inf W.fin_bot, t.P_inf W.has_bot]; exact (t.small_outside ι 0).2) (C.start.H_bot_le f₂) (C.start.H_le_top f₁) (C.start.H_le_top f₂)
    (n.mono (C.start.H_mono f₁ f l) le_rfl) n₂
  rw [t.P_inf W.has_bot] at cut
  have up := small_between t.bundles_bot t.bundles_top v v₂ (((s.inf e.h₃).inf t.bundles_K).sup t.bundles_bot) k₀ k₁ k₂ le_sup_right
    (sup_le ((t.P_inf W.has_top).le.trans' (inf_le_inf_right _ (inf_le_of_left_le (high.trans l₂)))) (k₀.trans (k₁.trans k₂))) w w₂
    (m.trans ((((n.le_inf (.of_le (C.start.H_le_top f))).inf (.refl t.K)).mono (t.H_inf f).ge le_rfl).sup (.refl _)))
    (((((e.inf_near n₂ (C.start.H_bot_le f₂) (C.start.H_le_top f₂)).inf (.refl t.K)).mono le_rfl (t.H_inf f₂).le).trans m₂).sup_le (.of_le (k₀.trans k₁))) b
  rw [comass_start, sub_zero] at lim
  exact ((cut.add up).add (.of (lim'.sub lim))).le fun i => by have := opt i; unfold gain at *; linarith

theorem le_ht (t t' : C.Slice) (zero : C.v = 0) (le : t.ξ ≤ t'.ξ) (h₁ : Λ.To X₁ Y₁) (h₂ : Λ.To X₂ Y₂) (f₁ : W.Fin X₁) (f₂ : W.Fin X₂) (b₁ : W.Best 𝒰 X₁ M.x)
    (b₂ : W.Best 𝒰 X₂ M.x) (l : X₁ ≤ X₂) (one : F.h0 M.x Y₁ ⊤ (C.a - A) = 0)
    (c₁ : C.scale.Cuts C.filter (C.start.H W.bot) (C.start.H X₁) (C.start.H X₁) (C.start.H W.top) C.start.K t.K 0 r)
    (c₂ : C.scale.Cuts C.filter (C.start.H W.bot) (C.start.H X₂) (C.start.H X₂) (C.start.H W.top) t.K t'.K 0 r') :
    comass t'.ξ * (F.h0 M.x ⊥ Y₂ t'.a / A) ≤ G.sheaf.ht (0, t.φ) (G.Φ Y₁ ⊔ G.Ψ t.a Y₂) + comass t.ξ * (rk (G.Φ Y₁ ⊔ G.Ψ t.a Y₂) - rk Y₁) + (r + r') := by
  have e := C.embeds ι g R
  have fin (φ) : G.sheaf.Fin (C.v, φ) (G.Φ Y₁) := G.fin_Φ φ (zero ▸ F.fin_zero Y₁)
  have low := t.le.trans C.le
  obtain ⟨Q, q, u, v⟩ := (R.gives_exact C.a).exists_best_at (fin 0)
  obtain ⟨S, s, u', v'⟩ := (R.gives_exact t.a).exists_best_at (Y := G.Φ Y₁ ⊔ G.Ψ t.a Y₂)
    (Class.sup _ (fin t.φ) (Class.inf _ (zero ▸ G.fin_Γ t.φ Y₂) (Class.pow _ (G.fin_T _ t.a))))
  have ψ₂ := R.exact_Ψ h₂ f₂ b₂ low
  have n₁ := C.start.near (R.exact_Φ C.a h₁) q le_rfl
  have n₂ := (t.near_Ψ f₂).trans (t.near ψ₂ s le_sup_right)
  have sub {X : W.Family ι} (h : W.Has X) : t.P X ≤ C.start.P X := (t.P_inf h).ge.trans inf_le_left
  have top : t.ev S ≤ C.start.P W.top := (t.le_top u'.1).trans (sub W.has_top)
  have up : C.scale.Near C.filter (t.ev S) (t.H X₂ ⊔ C.start.P X₁) := by
    refine (t.near s ((R.exact_Φ t.a h₁).sup ψ₂) le_rfl).mono le_rfl ?_
    rw [show t.ev (fun i j => _ ⊔ _) = t.P X₁ ⊔ t.ev (M.exactΨ (M.first A) t.a X₂) from
      funext₂ fun i j => PHom.map_sup _ ((R.exact_Φ t.a h₁).has.has i.1 j).moving_of_has (ψ₂.has.has i.1 j).moving_of_has]
    exact sup_le (le_sup_of_le_right (sub f₁.1)) ((t.Ψ_le f₂).trans (sup_le_sup_left ((t.bot_le (R.exact_Φ t.a h₁).has).trans (sub f₁.1)) _))
  have one : C.scale.Near C.filter (C.start.P X₁ ⊓ C.start.H W.top) (C.start.H X₁) := by
    have T := R.exact_T (ι := ι) C.le
    have n := C.start.near ((R.exact_Φ C.a h₁).inf T) (R.exact_Ψ h₁ f₁ b₁ C.le) (G.Ψ_eq (g.fin_of_best h₁ f₁ b₁) C.le one).ge
    rw [show C.start.ev (fun i j => _ ⊓ _) = C.start.P X₁ ⊓ C.start.ev (M.exactΨ (M.first A) C.a W.top) from
      funext₂ fun i j => PHom.map_inf _ ((R.exact_Φ C.a h₁).has.has i.1 j).moving_of_has (T.has.has i.1 j).moving_of_has] at n
    exact (e.inf_near ((((Near.refl _).inf (C.start.near_Ψ W.fin_top)).trans n).mono le_rfl (C.start.Ψ_le f₁)) (C.start.H_bot_le f₁) (C.start.H_le_top f₁)).mono
      (le_inf le_rfl inf_le_right) le_rfl
  have bS := t.bundles u'
  have bQ := C.start.bundles u
  have cut := e.cut_twice (bS.sup bQ) (le_sup_of_le_right (C.start.bot_le u.1)) (sup_le top (C.start.le_top u.1)) c₁ c₂ (inf_eq_left.1 (C.start.H_inf W.fin_top)) t.bundles_K
    (C.start.H_mono f₁ f₂ l) (C.start.H_le_top f₂) (((C.start.near_P f₁).trans n₁).mono le_rfl le_sup_right) (n₂.mono (t.H_inf f₂).le le_sup_left)
    (t.H_inf f₂ ▸ up.sup_le ((C.start.near q (R.exact_Φ C.a h₁) le_rfl).mono le_rfl le_sup_right)) one
  rw [t'.H_inf W.fin_bot] at cut
  have last : C.scale.Near C.filter (t'.H X₂) ((t.ev S ⊔ C.start.ev Q) ⊓ C.start.H W.top ⊓ t.K ⊓ t'.K) := by
    have k := Slice.K_anti (ι := ι) le
    rw [← t'.H_inf f₂]
    exact (((n₂.mono ((t.H_inf f₂).le.trans' (inf_le_inf_left _ k)) le_sup_left).le_inf (.of_le (inf_le_of_left_le (C.start.H_le_top f₂)))).le_inf
      (.of_le (inf_le_of_right_le k))).le_inf (.of_le inf_le_right)
  have meet := (t.near (R.exact_Φ t.a h₁) s le_sup_left).le_inf (n₁.mono (sub f₁.1) le_rfl)
  have neutral : Tendsto (C.scale.h0 (t.P (W.bot : W.Family ι)) (t.P W.top) (comass t.ξ)) C.filter (𝓝 0) := by
    have n := (R.gives_exact t.a).neutral
    have lim := (R.gives_exact t.a).tendsto_h0 (x := (C.v, t.φ)) ((R.exact t.a).to_bot (ι := ι)) (R.exact t.a).to_top (Stages.fin_bot _) (Stages.fin_top _) n.best_bot n.best_top
      (fun _ _ => Piece.bot_le_top _) 0
    rw [FlatSheaf.h0_of_nonpos _ (FlatSheaf.isBundleQuotientAlong_bot _ (Class.top _)) (Class.bot _) le_rfl] at lim
    refine (lim.comp C.tendsto_val).congr fun i => ?_
    rw [Slice.P_bot, Slice.P_top, t.h0_eq (Stages.fin_bot _) (Stages.fin_top _) fun _ _ => Piece.bot_le_top _, sub_self]; rfl
  have lim := neutral.sub ((((t.tendsto_gain s u' v' 0).add (C.start.tendsto_gain q u v 0)).add ((t.tendsto_rk (R.exact_Φ t.a h₁)).const_mul (comass t.ξ))).add
    ((t'.tendsto_rk_H f₂ (tendsto_count g h₂ f₂ b₂ t'.a)).const_mul (comass t'.ξ)))
  rw [comass_start, zero, G.ht_Φ _ (F.fin_zero Y₁), FlatSheaf.ht_of_neutral _ (F.neutral_zero Y₁), G.Φ.rk_eq] at lim
  refine (((((cut.add (.of lim)).add (meet.small (comass t.ξ))).add (last.small (comass t'.ξ))).add (t'.small_sections ι).1).add (t'.small_outside ι (comass t'.ξ)).2).le fun i => ?_
  have bE := (((bS.sup bQ).inf e.h₃).inf t.bundles_K).inf t'.bundles_K
  have h₀ : Bundles (t'.H (W.bot : W.Family ι)) := fun i j => (t'.subquotient_H_bot_top ι i j).1
  have k₁ := C.scale.gain_le t.bundles_bot t.bundles_top (bS.inf bQ) ((t.bot_le u'.1).trans (t.le_top u'.1)) (inf_le_of_left_le (t.le_top u'.1))
    (inf_of_le_right (le_inf (t.bot_le u'.1) ((sub W.has_bot).trans (C.start.bot_le u.1)))) (comass t.ξ) i
  have k₂ := C.scale.gain_le h₀ (Y := t'.H W.top) (fun i j => (t'.subquotient_H_bot_top ι i j).2) bE (t'.H_bot_le W.fin_top)
    ((t'.H_inf W.fin_top).le.trans' (inf_le_inf_right _ (inf_le_of_left_le inf_le_right))) rfl (comass t'.ξ) i
  have k₃ := C.scale.le_gain (h₀.inf t'.bundles_bot) h₀ (bE.inf h₀) (by
    have := Slice.K_anti (ι := ι) le; have := C.start.bot_le u.1; have := e.h_le
    rw [← t'.H_inf W.fin_bot, ← t'.P_inf W.has_bot]; order) inf_le_right (comass t'.ξ) i
  have r₁ := mul_le_mul_of_nonneg_left (C.scale.rk_le (t.P X₁) (t.ev S ⊓ C.start.ev Q) i) t.divisor.profile.comass_nonneg
  have r₂ := mul_le_mul_of_nonneg_left (C.scale.rk_le (t'.H X₂) ((t.ev S ⊔ C.start.ev Q) ⊓ C.start.H W.top ⊓ t.K ⊓ t'.K) i) t'.divisor.profile.comass_nonneg
  unfold gain at *; linarith [C.scale.super bS bQ i]

end GaussianFoundations.Points.Construction.Flat.Cutting.Setting

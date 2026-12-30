import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.GridParts
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.EqualDegreeParts
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.SectionAlgebra

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Master
open Lin.Sub Filter Topology
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] [Finite ι] {W : Stages c U I} {𝒰 : Ultrafilter I} {A A' a : ℝ} {M : Master W} {s t : M.Part}
  {k : Type} [Field k] [Module k L.M] [Scalars k L] {K : Lin} [Ranked K] [Module k K.M] [Linear k K] [c.C.toClass.HasScalars k]
  [Unbounded (𝒰 : Filter I)] {N : Submodule ℝ c.spectrum.N} [IsProbeSpace N] {Λ : W.Limit 𝒰 k K} {F : FlatSheaf k U K} {B : ℝ≥0∞} {X : W.Family ι} {Y : K.Sub ι}

namespace Level.Link
variable {G : M.Level N Λ F s A'} {G' : M.Level N Λ F t A} (Q : G.Link G')

theorem up_Ψ (h : W.Has X) (l : a ≤ A) {E E'} (e : G.limit.To (M.Ψ s a X) E) (e' : G'.limit.To (M.Ψ t a X) E') : Q.up E' = E :=
  Q.up_eq (fun i j => ((M.has_spot h i j).H_mono (Spot.has_top _) (h.1 _ j).le_top a).trans
    (inf_le_inf_left _ fun _ m => mem_pow.2 fun b => (M.spot i j).van_mono l (mem_pow.1 m b))) e e'

theorem to_up (h : W.Fin X) (l : a ≤ A) {E} (e : G'.limit.To (M.Ψ t a X) E) : G.limit.To (M.Ψ s a X) (Q.up E) :=
  have t := G.limit.to_lim (M.has_Ψ N s h a); (Q.up_Ψ h.1 l t e).symm ▸ t

theorem to_down (h : Λ.To X Y) :
    G'.limit.To (fun i j => (M.spot i j).induce (t i j) ((M.spot i j).H A (W i.1 j).top ⊓ M.Φ s X i j)) (Q.down (G.Φ Y)) := by
  have x := G.to_Φ h
  have e := G'.limit.to_lim (M.has_induce N t (fun i j => Class.inf _ (M.sh_H W.fin_top A i j) (x.has.1 i j).sh) fun i j => Class.inf _ (M.on_H W.has_top A i j) (x.has.2 i j))
  have u := Q.up_eq (fun _ _ => inf_le_left) (((G.to_T A).inf x).of_eq fun i j => (M.has_spot h.has i j).induce_inf ..) e
  rwa [Q.up_injective ((Q.up_down _).trans ((inf_comm ..).trans u.symm))]

end Level.Link

variable (flat : W.IsFlat 𝒰 B) (r : W.Rounds 𝒰 M.round)
include flat r

variable (M N) in
theorem exists_untwisted (centred : ∀ n j, M.round n j = (W n j).form) (sw : c.C.HasSwaps) (g : Λ.Gives F) (pos : 0 < A) :
    ∃ G : F.Untwisted M.x N A, Nonempty (M.Realises Λ G.toValues A) := by
  have le (n : ℕ) : A ≤ A + n := le_add_of_nonneg_right n.cast_nonneg
  have level {A} (p : 0 < A) := DependsOnlyOnPieceData.level N (s := M.first A) flat r (fun _ _ _ _ _ _ => rfl) sw g (M.degree_first p.le) p
  obtain ⟨G⟩ := level pos
  obtain ⟨G'⟩ := (M.few_secondGridPart centred A).level N flat r sw g (M.degree_second pos.le) pos
  obtain ⟨G₂⟩ := DependsOnlyOnPieceData.level N (s := M.first A ⊔ M.second A) flat r (fun i j j' v p e => congrArg (_ ∪ ·) (M.few_secondGridPart centred A i j j' v p e)) sw g
    (M.degree_both pos.le) (add_pos pos pos)
  obtain ⟨Q⟩ := G₂.nonempty_link G le_sup_left (by linarith) (M.free_both A)
  obtain ⟨Q'⟩ := G₂.nonempty_link G' le_sup_right (by linarith) (M.free_both A)
  have H (n : ℕ) := (level (pos.trans_le (le n))).some
  have R (n) := ((H n).nonempty_link G (M.first_mono (le n)) (le n) (M.free_first _ _)).some
  have neutral := G₂.neutral_T flat r (M.free_both A) pos.le
  have lay := Q.layered Q'.toSplit neutral (G'.layered (M.spread pos))
  have same {a} (l : a ≤ A) : Q.exchange Q'.toSplit (G'.V (M.last A) a) = G.T a := by
    refine (eq_of_le_of_rk_le (Q.le_down_iff.2 ?_) (le_of_mul_le_mul_left ?_ pos)).symm
    · have v := Q'.to_raise (G'.to_V (ι := Unit) (M.last A) a)
      rw [pow_unit] at v
      refine (Q.to_up W.fin_top l (G.limit.to_lim (M.has_Ψ N _ W.fin_top a))).le v fun i j => sup_le (le_inf ?_ (inf_le_right.trans (M.top_eq ..).ge))
        ((M.bot_eq ..).ge.trans (v.has.1 i j).bot_le)
      refine fun x m => ⟨m.2.1, mem_finsetInf.2 fun n e => ?_⟩
      dsimp only; split
      · exact mem_finsetInf.1 m.2.2 n (Finset.mem_union_right _ e)
      · next o =>
        obtain ⟨n, rfl⟩ : ∃ k, 2 * k + 1 = n := let ⟨_, _, e⟩ := Finset.mem_image.1 e; ⟨_, e⟩
        rw [(M.spot i j).has_bot.point_eq]
        refine ⟨m.2.1, (le_sup_left : _ ≤ _ ⊔ (M.spot i j).val _ _) (mem_pow.2 fun b => (M.spot i j).van_le_J ?_ (mem_pow.1 m.1.2 b))⟩
        simp only [last, show (2 * n + 1) / 2 = n by omega, Spot.width] at o ⊢; linarith
    · have e := lay.rk_eq (⊤ : K.Sub Unit) (le_max_right a 0) (max_le l pos.le)
      rw [Lax.map_top, top_inf_eq, pow_unit] at e
      grw [G.rk_T (M.free_first _ _) l, rk_mono (lay.mono (le_max_left a 0)), e]; simp
  have to_C {ι : Type} [Finite ι] {X : W.Family ι} {Y} (h : Λ.To X Y) (n) := (R n).to_down h
  have inside {ι : Type} [Finite ι] {X : W.Family ι} {Y a E} (h : Λ.To X Y) (f : W.Fin X) (l : a ≤ A) (e : G.limit.To (M.Ψ _ a X) E) :
      E ≤ Q.exchange Q'.toSplit (G'.Φ Y) ∧ E ≤ (G.T a).pow ι ∧ ∀ n, E ≤ (R n).down ((H n).Φ Y) :=
    ⟨Q.le_down_iff.2 <| (G₂.Ψ_le_Φ h (Q.to_up f l e)).trans <| (G₂.to_Φ h).le (Q'.to_raise (G'.to_Φ h)) fun i j =>
      le_inf (Spot.values_anti Finset.subset_union_right) ((G₂.to_Φ h).has.1 i j).le_top,
      e.le (G.to_T a) fun i j => sup_le_sup_right (inf_le_inf_right _ ((M.has_spot f.1 i j).H_mono (Spot.has_top _) (f.has _ j).le_top a)) _,
      fun n => (R n).le_down_iff.2 ((H n).Ψ_le_Φ h ((R n).to_up f l e))⟩
  obtain ⟨Γ, _, V, e, ge⟩ := lay.exists_untwisted (x := M.x) (Φ := G.Φ) (C := fun n => (R n).down.comp (H n).Φ.toLax) pos G.fin_Φ G.h0_Φ
    (fun y l => by simpa only [same l] using G.rk_le (M.free_first _ _) y)
    (fun φ Y => (Q.fin_exchange _ (G₂.ht_T flat r (M.free_both A) pos.le _).1).2 (G'.fin_Φ φ (F.fin_zero Y)))
    (fun n => Q.neutral_exchange _ (neutral _) (G'.neutral_Φ 0 n))
    (fun p a => by
      rcases le_total a A with l | l
      · rw [same l]
        rcases le_total 0 a with z | z
        · exact (G.ht_T flat r (M.free_first _ _) z p).1
        · rw [show G.T a = ⊥ by simpa [z, pos.ne'] using G.rk_T (M.free_first _ _) l]; exact Class.bot _
      · have t : G.T A = ⊤ := eq_of_le_of_rk_le le_top (le_of_mul_le_mul_left (by simp [G.rk_T (M.free_first _ _) le_rfl]) pos)
        rw [top_unique ((t.ge.trans (same le_rfl).ge).trans (lay.mono l))]; exact Class.top _)
    (fun n => by
      have p := (H n).pos
      refine ⟨fun _ _ => by simp [FlatSheaf.Split.down_inf], fun _ _ => by simp [FlatSheaf.Split.down_kcomap], fun {ι _ Y v} φ y => ?_, fun {ι _ Y a} y l => ?_⟩
      · obtain ⟨t, b⟩ := (H n).ht_T flat r (M.free_first _ _) pos.le (v, φ)
        have y := (H n).neutral_Φ φ y
        refine ⟨(R n).fin_down t y.1, le_of_mul_le_mul_left (((R n).ht_down_le t y.1).trans ?_) (R n).pos⟩
        grw [FlatSheaf.ht_of_neutral _ y, b, zero_add]; apply le_of_eq; field_simp
      · have u := (R n).rk_up ((R n).down ((H n).Φ Y) ⊓ (G.T a).pow ι)
        rw [(R n).up_inf, (R n).up_down, (R n).up_Ψ W.has_top l ((H n).to_T a) (G.to_T a)] at u
        grw [← (H n).rk_le (M.free_first _ _) y, same l, ← u.ge.trans (rk_mono (inf_le_inf_right _ inf_le_left))]
        rw [← mul_assoc, mul_div_cancel₀ _ p.ne']; rfl)
    (fun Y m n l => let ⟨_, h⟩ := Λ.exists_to Y; (to_C h n).le (to_C h m) fun i j =>
      sup_le_sup_right (inf_le_inf_right _ (inf_le_inf_left _ (Spot.values_anti (M.first_mono (by gcongr) i j)))) _)
    (fun Y => let ⟨_, h⟩ := Λ.exists_to Y; (to_C h 0).le (G.to_Φ h) fun i j => sup_le
      (inf_le_left.trans (inf_le_right.trans (Spot.values_anti (M.first_mono (le 0) i j)))) ((M.bot_eq ..).ge.trans ((G.to_Φ h).has.1 i j).bot_le))
    fun {_ _ Y a} y l => by
      obtain ⟨X, h, f, b⟩ := g.exists_best_at y
      have e := G.limit.to_lim (M.has_Ψ N _ f a)
      obtain ⟨h₁, h₂, h₃⟩ := inside h f l e
      exact ⟨_, le_inf h₁ (by rwa [same l]), h₃, G.le_rk (M.free_first _ _) l h f b e⟩
  have rank := @V.rk_Ψ
  refine ⟨V, ?_⟩
  rw [e] at rank ⊢
  refine ⟨G.limit, G.gives, G.to_Φ, fun l => by simpa only [same l] using G.to_T _, fun {_ _ X Y a} h f b l => ?_⟩
  have e := G.limit.to_lim (M.has_Ψ N _ f a)
  obtain ⟨h₁, h₂, h₃⟩ := inside h f l e
  convert e using 1
  exact (eq_of_le_of_rk_le (le_inf (ge h₁ h₃) (by rwa [← same l] at h₂))
    (le_of_mul_le_mul_left ((rank (g.fin_of_best h f b) l).trans_le (G.le_rk (M.free_first _ _) l h f b e)) pos)).symm

theorem Realises.ht_eq (g : Λ.Gives F) {G : F.Untwisted M.x N A} {G' : F.Untwisted M.x N A'} (e : M.Realises Λ G.toValues A) (e' : M.Realises Λ G'.toValues A')
    {v} (x : F.Fin M.x Y) (y : F.Fin v Y) (l : a ≤ A) (l' : A ≤ A') (z : F.h0 M.x Y ⊤ (a - A) = 0) :
    A' * G'.sheaf.ht (v, 0) (G'.Ψ a Y) = A * G.sheaf.ht (v, 0) (G.Ψ a Y) := by
  let level {A} {G : F.Untwisted M.x N A} (e : M.Realises Λ G.toValues A) : M.Level N Λ F (M.first A) A :=
    ⟨g, M.degree_first G.pos.le, G.pos, G.lin, e.limit, G.sheaf, e.gives, G.Φ, e.to_Φ⟩
  obtain ⟨Q⟩ := (level e').nonempty_link (level e) (M.first_mono l') l' (M.free_first _ _)
  obtain ⟨X, h, f, b⟩ := g.exists_best_at x
  have := Q.ht_up ((level e').neutral_T flat r (M.free_first _ _) G.pos.le v) (G.fin_Ψ 0 x y l z)
  rw [Q.up_Ψ f.1 l (e'.to_Ψ h f b (l.trans l')) (e.to_Ψ h f b l), div_mul_eq_mul_div, eq_div_iff G'.pos.ne', mul_comm] at this
  exact this

end GaussianFoundations.Points.Construction.Flat.Master

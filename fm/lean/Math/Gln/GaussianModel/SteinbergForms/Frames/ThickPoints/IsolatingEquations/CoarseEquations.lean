import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.IsolatingEquations.Basic
import Gln.GaussianModel.SteinbergForms.Frames.FrameInclusion
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Correction.Basic

namespace SteinbergForms.Variety.Var.Isolation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology SteinbergRankThree.Including Lin.Map Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {v : S.Var}
  {T L : Frame Ω G P} {Ψ γ : Cell G} {N N' Y Y' A Q : Ω.Sub Unit} {f : Ω.Map Unit Unit} {δ ε : ℝ} {w w' : Width}

theorem image_Γ_le (m : T ∈ v.frames) (y : v.dom T Y) (c : v.const f.graph) (o : On T.sitesᶜ f.graph) : f.image (v.Γ T Y) ≤ v.Γ T (f.image Y) := by
  have s := v.isSection_Γ m y
  have le {X : Ω.Sub Unit} (x : On T.sites X) : f.image (X.pow Unit) ≤ X.pow Unit := by
    simpa using image_le_iff.2 (le_preimage (On.indep_compl x o).symm)
  refine IsSection.le_Γ ⟨Class.relImage _ c s.const, (f.image_mono s.le).trans (le T.on_space), fun p => (s.thin p).mono fun α h => ?_⟩
  refine (excess_mono₃ le_rfl ?_).trans ((f.excess_image_le₄ ..).trans h)
  rw [Frame.mark, image_sup]
  exact sup_le_sup (le (T.on_K ..)) (le_inf (f.image_mono inf_le_left) ((f.image_mono inf_le_right).trans (le T.on_space)))

variable (v Ψ N Y) in
def Kills : Prop := ∀ᶠ T in far v, N ⊓ T.K v.pt Ψ ≤ v.Γ T Y ⊔ Y ⊓ T.space

namespace Kills

theorem refl : Kills v Ψ Y Y := .of_forall fun T => le_sup_of_le_right (inf_le_inf_left _ (T.K_le ..))

theorem mono (h : Kills v Ψ N Y) (l : N' ≤ N) (k : Y ≤ Y') : Kills v Ψ N' Y' := Eventually.mono h fun T h => by grw [l, h, k]

theorem sup (h : Kills v Ψ N Y) (k : Kills v Ψ N' Y') : Kills v Ψ (N ⊔ N') (Y ⊔ Y') := by
  filter_upwards [h.mono le_rfl (le_sup_left (b := Y')), k.mono le_rfl (le_sup_right (a := Y)), far_off N, far_off N'] with T h k n n'
  rw [Indep.sup_inf (T.off_indep_K _ _ n) (T.off_indep_K _ _ n')]; exact sup_le h k

protected theorem perm (h : Kills v Ψ N Y) (g) : Kills v Ψ (perm g N) (perm g Y) := by
  filter_upwards [(tendsto_move g⁻¹).eventually h] with T h
  simpa [← v.Γ_move] using (perm g).le_iff.2 h

theorem image (h : Kills v Ψ N Y) (y : v.field Y) (c : v.const f.graph) : Kills v Ψ (f.image N) (f.image Y) := by
  filter_upwards [h, far_mem, far_off N, far_off Y, far_off f.graph] with T h m n oY o
  grw [← SteinbergRankThree.Correction.image_inf (T.off_indep_K _ _ o) (T.off_indep_K _ _ n), h, image_sup, image_Γ_le m ⟨y, oY⟩ c o,
    SteinbergRankThree.Correction.image_inf (T.off_indep_space o) (T.off_indep_space oY)]

end Kills

variable (s : γ.star.supp ⊆ S.nhd) (mar : Margin γ.star γ Ψ)
include s mar

theorem kills_frame (m : L ∈ v.frames) (f : S.Fits L γ) (q : v.const Q) (o : On L.sitesᶜ Q) : Kills v Ψ (L.space ⊓ Q) (L.K v.pt γ ⊓ Q) := by
  filter_upwards [far_mem, far_disjoint L.countable, far_off Q, far_fits f.small] with T t d oQ e
  have k := On.compl (L.on_K v.pt γ) d
  have h := S.le_D_sup (f.star s) (e.star s) d.symm f v.pt (A := 0) (Margin.mono mar le_rfl (Cell.sub_le ..) le_rfl)
  rw [L.K_zero, Frame.D_star] at h
  grw [v.Γ_inf t ⟨v.field_K m γ, k⟩ ⟨v.const_le q, oQ⟩, v.Γ_K t m d e f, v.Γ_const t q oQ, inf_right_comm, h,
    Indep.sup_inf (On.indep_compl (T.on_D L γ) (Set.compl_union .. ▸ On.inter oQ o))
      ((L.off_indep_K _ _ o).symm.inf_left (T.off_indep_space oQ).symm), inf_right_comm _ T.space]
  exact sup_le_sup_right (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans (by simp)))) _

theorem kills_of_small (m : L ∈ v.frames) (f : S.Fits L γ) (h : Into v.const ε (v.pad L γ) (sys N A)) (x : (sys N A).Over v.const v.field)
    (l : exc N A ≤ L.unit * γ.area) (lt : 2 * ε < δ) : ∃ Y, v.field Y ∧ exc Y A ≤ δ * exc N A ∧ Kills v Ψ N Y := by
  obtain ⟨-, a, p⟩ := Sys.over_sys.1 x
  have u := p.trans_le l
  obtain ⟨Q, q, o, r⟩ : ∃ Q : Ω.Sub Unit, v.const Q ∧ On L.sitesᶜ Q ∧ rk Q = exc N A / (L.unit * γ.area) := by
    obtain ⟨Q, q, -, -, r⟩ := v.rich.exists_between (ι := Unit) (t := exc N A / (L.unit * γ.area)) v.const.bot v.const.top bot_le
      (by rw [rk_bot]; positivity) (by simpa [div_le_one u])
    obtain ⟨g, o⟩ := exists_on_compl L.countable Q
    exact ⟨_, v.const.perm_mem g q, o, by simpa⟩
  have e := sys_inf L.on_space (L.on_K v.pt γ) o
  have eq : exc (L.space ⊓ Q) (L.K v.pt γ) = exc N A := by
    simpa [S.exc_K f, r, mul_div_cancel₀ _ u.ne'] using congrArg Sys.rank e
  rw [← into_mul_const_left q fun z => (div_pos p u).ne (by rw [← r, z, rk_bot]), pad, ← e] at h
  have k := v.field.inf (v.field_K m γ) (v.const_le q)
  obtain ⟨F, c, -, -, gen, -, near⟩ := h.exists_onto v.rich (v.rich.swaps_iff_le_exchangeable.2 v.field_le_overfield_const)
    (Sys.over_sys.2 ⟨v.const.inf (v.const_space m) q, v.field_K m γ, eq ▸ p⟩) x eq lt Set.countable_empty (by simp)
  refine ⟨_, v.field.sup (Class.relImage _ (v.const_le c) k) a, ?_, (((kills_frame s mar m f q o).image k c).sup .refl).mono gen le_rfl⟩
  rw [eq, inf_right_comm, inf_eq_right.2 (L.K_le ..)] at near
  exact (Jets.excess_sup_self₈ ..).trans_le ((SteinbergRankThree.Including.excess_image_eq_excess_preimage₄ F ..).trans_le ((excess_mono₃ le_rfl inf_le_right).trans ((excess_le_dist₂ ..).trans near)))

theorem exists_kills (h : v.Has ε w γ (sys ⊤ A)) (lt : 2 * ε < δ) : ∃ Z, v.field Z ∧ rk Z ≤ δ * exc ⊤ A ∧ Kills v Ψ ⊤ (A ⊔ Z) := by
  obtain ⟨L, m, -, f, i⟩ := h.into (ε / 2 + δ / 4) (by linarith)
  obtain ⟨-, a, p⟩ := Sys.over_sys.1 h.over
  obtain ⟨n, small⟩ := exists_nat_one_div_lt (div_pos (mul_pos L.unit_pos (Cell.area_pos.2 h.ne_zero)) p)
  obtain ⟨U, c, o⟩ := exists_on A
  obtain ⟨Q, r, q, oQ⟩ := v.rich.packings.exists_uniform (Fin (n + 1)) c
  have H j : ∃ Y, v.field Y ∧ exc Y A ≤ δ * exc ⊤ A * rk (Q j) ∧ Kills v Ψ (Q j) Y := by
    have e : sys (Q j) A = sys ⊤ A * sys (Q j) ⊥ := by simpa using sys_inf (N := ⊤) (by simp) o (oQ j)
    have eq : exc (Q j) A = exc ⊤ A * rk (Q j) := by simpa using congrArg Sys.rank e
    have z : Q j ≠ ⊥ := fun z => (show 0 < rk (Q j) by rw [r, Fintype.card_fin]; positivity).ne' (rk_eq_zero.2 z)
    rw [mul_assoc, ← eq]
    exact kills_of_small s mar m f (e ▸ (into_mul_const_right (q j) z).2 i) (e ▸ h.over.mul (Sys.over_const (q j) z))
      (by rw [eq, r, ← le_div_iff₀' p]; simpa using small.le) (by linarith)
  choose Y y l k using H
  obtain ⟨B, b, l, k⟩ : ∃ B, v.field B ∧ exc B A ≤ δ * exc ⊤ A * ∑ j, rk (Q j) ∧ Kills v Ψ (Finset.univ.sup Q) B := by
    induction (Finset.univ : Finset (Fin (n + 1))) using Finset.cons_induction with
    | empty => exact ⟨A, a, by simp, Kills.refl.mono bot_le le_rfl⟩
    | cons j t _ ih =>
      obtain ⟨B, b, l', k'⟩ := ih
      rw [Finset.sum_cons, Finset.sup_cons]
      exact ⟨_, v.field.sup (y j) b, by linarith [excess_sup_le₂ (Y j) B A, l j], (k j).sup k'⟩
  obtain ⟨Z, z, -, -, e, r⟩ := v.rich_field.exists_compl_in (auxiliaryOperator_mono v.const_le (v.field_le_overfield_const a)) b
  exact ⟨Z, z, by simpa [r] using l, k.mono Q.sup_eq.ge (e.ge.trans (sup_le_sup_right inf_le_left _))⟩

end SteinbergForms.Variety.Var.Isolation

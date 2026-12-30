import Gln.GaussianModel.SteinbergForms.Descent.Samples.Ranks
import Gln.GaussianModel.SteinbergForms.Descent.Samples.SimpleModuleCube

noncomputable section

namespace SteinbergForms.Descent.Sample
open GaussianFoundations Lin.Sub Finset
open GaussianFoundations.Laurent (Op)

variable {Ω : Lin} {J J' : Type} [Preorder J] [Preorder J'] {B : FreeIntComplex} (T : Oper Ω B J J') {A E : Cx Ω J} (f : A.Hom E) (n : ℤ) (j : J')

theorem sign_mem {j x} (h : x ∈ T.sub j) : (fun a => B.sign a • x a) ∈ T.sub j := T.graded (fun n _ => n.negOnePow) h

theorem bounds_inr {A E : Cx Ω J'} (f : A.Hom E) : (f.cone.bounds n j).comap .inr = (A.cycles n j).map f.mat ⊔ E.bounds n j := by
  refine le_antisymm (fun x k => ?_) (sup_le (map_le_iff.2 fun x h => ?_) (map_le_iff.1 (f.inr.map_bounds n j)))
  · obtain ⟨y, h, e⟩ := Cx.mem_bounds.1 (Lin.Sub.mem_comap.1 k)
    obtain ⟨a, b⟩ := mem_prod.1 h
    simp [funext_iff] at e
    exact mem_sup.2 ⟨_, ⟨_, Cx.mem_cycles.2 ⟨by simpa using a, funext e.1⟩, rfl⟩, _, ⟨_, b, rfl⟩, funext e.2⟩
  · rw [Cx.mem_cycles] at h; exact Cx.mem_bounds.2 ⟨Sum.elim x 0, by simp [h], by simp [h]⟩

theorem kernel_inr : ((T.act f.cone).bounds n j).comap (T.actHom f.inr).mat = ((T.act A).cycles n j).map (T.actHom f).mat ⊔ (T.act E).bounds n j := by
  rw [← bounds_inr]; ext x
  have e : (T.coneIso f).mat.app ((T.actHom f.inr).mat.app x) = Mat.inr.app x := by ext (_ | _) <;> simp [Oper.coneIso, Oper.actHom, Cx.Hom.inr]
  rw [Lin.Sub.mem_comap, Lin.Sub.mem_comap]
  exact ⟨fun h => (T.coneIso f).map_bounds n j ⟨_, h, e⟩, fun h => (T.coneIso f).symm.map_bounds n j ⟨_, h, e ▸ (T.coneIso f).left _⟩⟩

theorem image_ofFibre : ((T.act f.fibre).cycles n j).map (T.actHom f.ofFibre).mat = (T.act A).cycles n j ⊓ ((T.act E).bounds n j).comap (T.actHom f).mat := by
  have e (m : ℤ) : n - m + -1 = n - 1 - m := by ring
  refine le_antisymm (le_inf (Cx.Hom.map_cycles ..) (map_le_iff.2 fun x h => ?_)) fun x ⟨h, y, k, d⟩ => ?_ <;> obtain ⟨h, z⟩ := Cx.mem_cycles.1 h <;>
    obtain ⟨a, b⟩ := (mem_act ..).1 h
  · refine Cx.mem_bounds.2 ⟨fun p => -(B.sign p.2 • x (.inr p.1, p.2)), (mem_act ..).2 ⟨fun i => neg_mem (s := T.sub j) (sign_mem T (a (.inr i))),
      fun c => neg_mem (s := E.sub _ _) (zsmul_mem (e _ ▸ (mem_prod.1 (b c)).2) (B.sign c))⟩, funext fun p => ?_⟩
    have := congrArg (B.sign p.2 • · (.inr p.1, p.2)) z
    simp [Oper.actHom, Cx.Hom.ofFibre, Mat.app_fun_neg, app_smul, FreeIntComplex.d_sign] at this ⊢; grind
  obtain ⟨u, v⟩ := (mem_act ..).1 k
  refine ⟨fun p => p.1.elim (x ⟨·, p.2⟩) fun i => -(B.sign p.2 • y (i, p.2)), Cx.mem_cycles.2 ⟨(mem_act ..).2
    ⟨Sum.forall.2 ⟨a, fun i => neg_mem (s := T.sub j) (sign_mem T (u i))⟩, fun c => mem_prod.2 ⟨by simpa using b c,
      neg_mem (s := E.sub _ _) (zsmul_mem (e _ ▸ v c) (B.sign c))⟩⟩, ?_⟩, by simp [Oper.actHom, Cx.Hom.ofFibre]⟩
  ext ⟨i | i, c⟩
  · simpa using congrFun z (i, c)
  have := congrArg (B.sign c • · (i, c)) d
  simp [Oper.actHom, Mat.app_fun_neg, app_smul, FreeIntComplex.d_sign] at this ⊢; grind

variable [Tensor Ω]

theorem h_act_cone : (T.act f.cone).h n j = (T.act E).h n j - (T.actHom f).rank n j + ((T.act A).h (n + 1) j - (T.actHom f).rank (n + 1) j) := by
  rw [(T.coneIso f).isQuasi.h_eq, Cx.Hom.h_cone]

theorem rank_inr : (T.actHom f.inr).rank n j = (T.act E).h n j - (T.actHom f).rank n j := by
  rw [Cx.Hom.rank, quotRank_map_eq_comap, kernel_inr, excess_of_ge₂ (sup_le (Cx.Hom.map_cycles ..) (Cx.bounds_le ..)), Cx.h_eq, Cx.Hom.rank_eq_sup]; ring

theorem error_le_size : (T.act A).h 0 j + (T.act E).h 0 j - 2 * (T.actHom f).rank 0 j ≤ ∑ m ∈ {-1, 0}, (T.act f.cone).h m j := by
  rw [sum_pair (by simp), h_act_cone, h_act_cone, neg_add_cancel]
  linarith [(T.actHom f).rank_le_target (-1) j, (T.actHom f).rank_le_source (0 + 1) j]

variable [Fintype J'] [DecidableEq J'] {U : J' →o Set Site} {C : Matrix J' J' (Op Ω)}

theorem error_le_off : (T.act A).h 0 j + (T.act f.cone).h 0 j - (T.act E).h 0 j ∈ Set.Icc 0 (off (T.act A) j + off (T.act f.cone) j) := by
  have a := h_le_off (T.act f.cone) j (n := -1) (by simp)
  rw [h_act_cone, neg_add_cancel] at a; rw [h_act_cone]
  constructor <;> linarith [(T.actHom f).rank_le_target (-1) j, (T.actHom f).rank_le_source (0 + 1) j, (T.actHom f).rank_le_source 0 j,
    (T.actHom f).rank_nonneg (0 + 1) j, h_le_off (T.act A) j (n := 0 + 1) (by simp)]

theorem rank_add_le (a : (T.act A).In fun j => On (U j)) (e : (T.act E).In fun j => On (U j)) (c : C ∈ adm U) :
    (T.act A).dg.rank C + (T.act f.cone).dg.rank C ≤ (T.act E).dg.rank C + ((T.act A).dg.total + (T.act f.cone).dg.total - (T.act E).dg.total) := by
  have x := maps_hom (T.actHom f) a e
  have y := maps_hom (T.actHom f.inr) e ((T.coneIso f).symm.isIn (a.cone e _))
  have u := x.through_add_le y (fun {j _} h => (kernel_inr T f 0 j).ge (SetLike.le_def.1 le_sup_left ⟨_, h, rfl⟩)) c
  have v : _ ≤ _ + ∑ j, ((T.act A).h 0 j - (T.actHom f).rank 0 j) * _ := x.left_le (within_top c)
  have w : _ ≤ _ + ∑ j, ((T.act f.cone).h 0 j - (T.actHom f.inr).rank 0 j) * _ := y.right_le (within_top c)
  simp only [rank_inr, rk_top, Nat.card_unique, Nat.cast_one, mul_one, sum_sub_distrib, total_diagram] at v w ⊢
  linarith

end SteinbergForms.Descent.Sample

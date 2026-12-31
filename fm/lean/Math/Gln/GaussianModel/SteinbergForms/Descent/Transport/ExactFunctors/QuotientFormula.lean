import Gln.GaussianModel.SteinbergForms.Descent.Transport.ExactFunctors.CohomologyBounds
import Gln.GaussianModel.SteinbergForms.Descent.Transport.SharedFunctions

noncomputable section

namespace SteinbergForms.Descent.Transport
open GaussianFoundations Lin.Sub Cx Filter Finset

variable {Ω : Lin} [Tensor Ω] {J J' β κ : Type} [Preorder J] [Preorder J'] [Finite β] [Finite κ] {A E A' E' A'' E'' Y : Cx Ω J} {n : ℤ} {B : Ω.Sub Unit}

def Exact (x y z : ℤ → ℝ) (p : Prop) : Prop := ∀ n, x n ≤ y n + z (n - 1) ∧ y n ≤ x n + z n ∧ (p → z n = y n + x (n + 1))

theorem exact_cone (f : A.Hom E) (e : f.cone.h = Y.h) (j) {p : Prop} (z : p → ∀ x : _ → Ω.M, f.mat.app x = 0) :
    Exact (A.below · j) (E.below · j) (Y.below · j) p := fun n => by
  simp only [show Y.below = f.cone.below by unfold below; rw [e], f.below_cone]
  have := E.below_succ (n - 1) j
  simp only [sub_add_cancel] at this ⊢
  exact ⟨by linarith [f.rank_le_target (n - 1) j], by linarith [f.rank_le_source n j, A.below_succ n j],
    fun h => sub_eq_self.2 (excess_eq_zero₂.2 (map_le_iff.2 fun x _ => by simp [z h]))⟩

def IsExact (ρ : ℤ → ∀ {A E : Cx Ω J}, A.Hom E → ℝ) : Prop := ∀ {A E A' E' : Cx Ω J} (f : A.Hom E) (f' : A'.Hom E') (a : A.Hom A') (b : E.Hom E') (e),
  Exact (ρ · f) (ρ · f') (ρ · (a.coneMap b f f' e)) (a.mat = 0 ∧ b.mat = 0)

def transposeIso (f : A.Hom E) (f' : A'.Hom E') (a b e) : (f.coneMap f' a b e).cone.Iso (a.coneMap b f f' fun x => (e x).symm).cone :=
  ⟨f.transpose f' a b e, (a.transpose b f f' fun x => (e x).symm).mat, fun x => by ext ((i | i) | i | i) <;> simp [Cx.Hom.transpose],
    fun x => by ext ((i | i) | i | i) <;> simp [Cx.Hom.transpose], (a.transpose b f f' _).mem⟩

def coneMapIso (f : A.Hom E) (f' : A'.Hom E') (a : A.Iso A') (b : E.Iso E')
    (e : ∀ {M : Type} [AddCommGroup M] (x : A.ι → M), f'.mat.app (a.mat.app x) = b.mat.app (f.mat.app x)) : f.cone.Iso f'.cone :=
  ⟨f.coneMap f' a.toHom b.toHom e, .pair (a.inv.comp .fst) (b.inv.comp .snd), fun x => by ext (i | i) <;> simp [a.left, b.left],
    fun x => by ext (i | i) <;> simp [a.right, b.right], fun h => by simpa using ⟨a.inv_mem (mem_prod.1 h).1, b.inv_mem (mem_prod.1 h).2⟩⟩

variable [Fintype J]

variable (β) in
abbrev level : FreeIntComplex := { κ := β, deg _ := 0, d := 0, dd := by simp, support r := of_row_ne_zero r (fun _ => (0 : ℤ) = 0 + 1) (by simp) }

abbrev stack (Γ : J → Ω.Sub β) : Oper Ω (level (J × β)) J Unit :=
  ⟨fun _ => .pi Γ, fun a _ => a.1, monotone_const, fun _ => monotone_const, fun r => absurd ((level _).support r) (by simp), by simp,
    fun c h => Lin.Sub.mem_pi.2 fun j => zsmul_mem (Lin.Sub.mem_pi.1 h j) (c 0 j)⟩

theorem mem_cycles_stack {Γ : J → Ω.Sub β} {x} : x ∈ ((stack Γ).act Y).cycles n () ↔ ∀ j, (fun p => x (p.2, j, p.1)) ∈ (Γ j).tens (Y.cycles n j) := by
  rw [mem_cycles, Oper.mem_apply]; simp [FreeIntComplex.sign, funext_iff]; aesop

theorem h_stack {Γ : J → Ω.Sub β} (i : ∀ n j, Indep (Y.sub n j) (Γ j)) (n) : ((stack Γ).act Y).h n () = ∑ j, rk (Γ j) * Y.h n j := by
  have r (X : J → Ω.Sub Y.ι) (V : Ω.Sub (Y.ι × J × β)) (i : ∀ j, Indep (X j) (Γ j)) (h : ∀ x, x ∈ V ↔ ∀ j, (fun p => x (p.2, j, p.1)) ∈ (Γ j).tens (X j)) :
      rk V = ∑ j, rk (Γ j) * rk (X j) := by
    rw [show V = (Lin.Sub.pi fun j => (Γ j).tens (X j)).reindex ((Equiv.prodAssoc ..).symm.trans (.prodComm ..)) by ext; simp [h]]
    simp [rk_tens (i _).symm]
  have c (n) := r _ (((stack Γ).act Y).cycles n ()) (fun j => (i n j).inf_left ((Apart _).comap (Class.bot _))) fun _ => mem_cycles_stack
  rw [h_eq_cycles, c, c, r _ _ (i (n - 1)) fun _ => by simp; aesop]
  simp only [h_eq_cycles, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, cycles]

def Supported (Γ : J → Ω.Sub (J × κ)) : Prop := ∀ (p : J × κ) ⦃j x⦄, x ∈ Γ j → ¬j ≤ p.1 → x p = 0

variable {Γ Γ' : J → Ω.Sub (J × κ)} (s : Supported Γ)

include s in
theorem Supported.tens_le {ι : Type} [Finite ι] {X : J → Ω.Sub ι} (m : Monotone X) (j) : (Γ j).tens (X j) ≤ .pi fun p => X p.1 := fun x h =>
  Lin.Sub.mem_pi.2 fun p => by by_cases l : j ≤ p.1; exacts [m l ((mem_tens.1 h).2 p), by simp [fun i => s p ((mem_tens.1 h).1 i) l]]

abbrev collect (p : E.Hom Y) : ((stack Γ).act E).Hom ((stack fun _ => (⊤ : Ω.Sub κ)).act Y) where
  mat := .of (fun x t => (∑ j, p.mat.app fun i => x (i, j, t.2)) t.1) fun g _ _ => by simp [Mat.app_natural]
  comm x := by ext t; simp [FreeIntComplex.sign, -Finset.sum_apply, p.comm]
  mem {n _ x} h := by
    simp only [Oper.mem_apply, Mat.of_app, Lin.Sub.mem_pi] at h ⊢
    exact ⟨by simp, fun a => sum_mem (S := Y.sub _ _) fun j _ => p.mem (Lin.Sub.mem_pi.1
      (s.tens_le (E.mono _) j (x := fun t => x (t.2, j, t.1)) (mem_tens.2 ⟨(h.1 · j), fun b => h.2 (j, b)⟩)) a)⟩

theorem exact_collect (p : A.Hom E) (p' : A'.Hom E') (p'' : A''.Hom E'') (a : A.Hom A') (b : E.Hom E') (e) (u : a.cone.Iso A'') (v : b.cone.Iso E'')
    (c : ∀ {M : Type} [AddCommGroup M] (x : _ → M), p''.mat.app (u.mat.app x) = v.mat.app ((a.coneMap b p p' e).mat.app x)) {q : Prop}
    (z : q → (∀ x : _ → Ω.M, a.mat.app x = 0) ∧ ∀ x : _ → Ω.M, b.mat.app x = 0) :
    Exact ((collect s p).cone.below · ()) ((collect s p').cone.below · ()) ((collect s p'').cone.below · ()) q := by
  refine exact_cone ((collect s p).coneMap (collect s p') (Oper.actHom _ a) (Oper.actHom _ b) fun x => by ext; simp [-Finset.sum_apply, e]) ?_ ()
    fun h x => by ext (i | i) <;> simp [z h]
  refine (Cx.Hom.isQuasi_transpose ..).h_eq.trans <|
    (((stack Γ).coneIso a).symm.isQuasi.coneMap _ (collect s (a.coneMap b p p' e)) (Oper.coneIso _ b).symm.isQuasi fun x => ?_).h_eq.trans
      (((stack Γ).actIso u).isQuasi.coneMap _ _ (Oper.actIso _ v).isQuasi fun x => ?_).h_eq
  · ext ⟨i | i, t⟩ <;> simp [Cx.Iso.symm, Oper.coneIso, FreeIntComplex.sign]
  · ext; simp [Oper.actIso, -Finset.sum_apply, -Cx.Hom.coneMap_mat, c]

theorem isExact_collect {C : FreeIntComplex} (ω : Oper Ω C J' J) : IsExact fun n _ _ f => (collect s (ω.actHom f).inr).cone.below n () := fun f f' a b e => by
  have e' {M : Type} [AddCommGroup M] (x : _ → M) : (ω.actHom f').mat.app ((ω.actHom a).mat.app x) = (ω.actHom b).mat.app ((ω.actHom f).mat.app x) := by ext; simp [e]
  refine exact_collect s _ _ _ (ω.actHom b) (Cx.Hom.coneMap _ _ _ _ e') (fun x => ?_) (ω.coneIso b).symm
    ((transposeIso _ _ _ _ e').trans (coneMapIso _ _ (ω.coneIso a).symm (ω.coneIso b).symm fun x => ?_)) (fun x => ?_) fun h => ?_
  · simp [← Pi.zero_def, -Oper.actHom_mat]
  · ext ⟨i | i, t⟩ <;> simp [Cx.Iso.symm, Oper.coneIso, app_smul]
  · generalize_proofs h₁ h₂; revert h₁ h₂; generalize (ω.coneIso a).symm = u; generalize (ω.coneIso b).symm = v; intros
    simp [Cx.Iso.trans, coneMapIso, transposeIso, Cx.Hom.transpose, Sum.elim_eq_iff]
    exact ⟨by rw [← map_zero u.mat.app]; congr 1; ext (i | i) <;> simp, by congr 1; ext (i | i) <;> simp⟩
  · exact ⟨fun _ => by ext; simp [h], fun _ => by ext (i | i) <;> simp [h]⟩

variable (Γ Y) in
def image : Ω.Sub ((J × κ) × Y.ι) := univ.sup fun j => (Γ j).tens (Y.cycles 0 j)

variable (Γ Y B) in
def rankMod : ℝ := exc (image Y Γ) ((Lin.Sub.pi fun p => Y.bounds 0 p.1) ⊔ B.pow _)

theorem excess_map_eq_comap₂ {ι ι' : Type} [Finite ι] [Finite ι'] (f : Mat ι ι') (X : Ω.Sub ι) (V) : exc (X.map f) V = exc X (V.comap f) := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← map_inf_comap, ← rk_exact f X, ← rk_exact f (X ⊓ V.comap f), inf_assoc, inf_eq_right.2 (comap_mono f bot_le)]; ring

theorem rank_collect (f : A.Hom Y) : (collect s f.inr).rank 0 () = exc (image Y Γ) (.pi fun p => (A.cycles 0 p.1).map f.mat ⊔ Y.bounds 0 p.1) := by
  classical
  let ν : Mat (Y.ι × J × J × κ) ((J × κ) × Y.ι) := .of fun x t => ∑ j, x (t.2, j, t.1)
  have e (x : _ → Ω.M) : ν.app x = ∑ j, fun t => x (t.2, j, t.1) := by ext; simp [ν]
  rw [show image Y Γ = (((stack Γ).act Y).cycles 0 ()).map ν from le_antisymm
    (Finset.sup_le fun j _ x h => ⟨fun t => if t.2.1 = j then x (t.2.2, t.1) else 0, mem_cycles_stack.2 fun k => by by_cases e : k = j <;> simp [e, h, -mem_tens],
      by simp [ν]⟩) (map_le_iff.2 fun x h => Lin.Sub.mem_comap.2 (e x ▸ sum_mem (S := image Y Γ) fun j m => le_sup (f := fun j => (Γ j).tens (Y.cycles 0 j)) m (mem_cycles_stack.1 h j))),
    Cx.Hom.rank, excess_map_eq_comap₂, excess_map_eq_comap₂]
  have a (X : Cx Ω J) (y) : y ∈ ((stack fun _ => (⊤ : Ω.Sub κ)).act X).bounds 0 () ↔ ∀ p, (fun i => y (i, p)) ∈ X.bounds 0 p.1 := by
    rw [mem_bounds]; simp only [Oper.mem_apply, sub_zero]
    refine ⟨fun ⟨x, m, e⟩ p => ⟨_, m.2 p, by simp [← e, FreeIntComplex.sign]⟩, fun h => ?_⟩
    choose x m e using h
    exact ⟨fun t => x t.2 t.1, ⟨by simp, m⟩, by simp [FreeIntComplex.sign, e]⟩
  have b (j y) : f.inr.mat.app y ∈ f.cone.bounds 0 j ↔ y ∈ (A.cycles 0 j).map f.mat ⊔ Y.bounds 0 j := by
    rw [mem_bounds, Lin.Sub.mem_sup]; simp only [f.cone_d]
    simp only [Cx.Hom.inr_mat, Mat.pair_app, Sum.elim_eq_iff, Mat.zero_app, Mat.one_app, neg_eq_zero]
    exact ⟨fun ⟨x, m, d, e⟩ => ⟨_, ⟨_, ⟨(mem_prod.1 m).1, d⟩, rfl⟩, _, ⟨_, (mem_prod.1 m).2, rfl⟩, e⟩,
      fun ⟨_, ⟨u, p, a⟩, _, ⟨v, q, b⟩, e⟩ => ⟨Sum.elim u v, mem_prod.2 ⟨p.1, q⟩, p.2, by rwa [← a, ← b] at e⟩⟩
  congr 1; ext x
  simp only [Lin.Sub.mem_comap, a, Lin.Sub.mem_pi, Mat.of_app, ← map_sum, b, e, Finset.sum_fn]

theorem rank_collect_eq (f : A.Hom Y) (e : ∀ j, (A.cycles 0 j).map f.mat = Y.cycles 0 j ⊓ B.pow _) : (collect s f.inr).rank 0 () = rankMod Y B Γ := by
  have l : image Y Γ ≤ .pi fun p => Y.cycles 0 p.1 := Finset.sup_le fun j _ => s.tens_le (Y.cycles_mono 0) j
  have k : (Lin.Sub.pi fun p : J × κ => Y.bounds 0 p.1) ⊔ B.pow _ = .pi fun p => Y.bounds 0 p.1 ⊔ B.pow _ := by
    rw [show B.pow ((J × κ) × Y.ι) = .pi fun _ => B.pow _ by ext; simp]; first | exact pi_sup .. | exact (pi_sup ..).symm
  rw [rank_collect, rankMod, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, k]; congr 2; ext x
  simp only [Lin.Sub.mem_inf, Lin.Sub.mem_pi, e, inf_sup_assoc_of_le _ (Y.bounds_le ..), sup_comm (B.pow _)]
  exact and_congr_right fun h => forall_congr' fun p => and_iff_right (Lin.Sub.mem_pi.1 (l h) p)

theorem rankMod_eq (i : ∀ n j, Indep (Y.sub n j) B) (k : ∀ j, Indep (Γ j) B) : rankMod Y B Γ = exc (image Y Γ) (.pi fun p => Y.bounds 0 p.1) * (1 - rk B) := by
  have y : Y.In fun _ => Apart B := i
  rw [image, ← excess_sup_pow₂ ((Apart B).finsetSup fun j _ => (Apart B).tens (k j) (y.cycles 0 j)) ((Apart B).pi fun p => y.bounds 0 p.1), rankMod, exc, exc,
    ← sup_sup_distrib_right, sup_assoc]; rfl

include s in
theorem rankMod_le (i : Y.In fun j => Apart (Γ j) ⊓ Apart (Γ' j) ⊓ Apart B) {ε}
    (h : ∀ j, exc (Γ j) (Γ' j ⊔ B.pow _) ≤ ε) : rankMod Y B Γ ≤ rankMod Y B Γ' + ε * ∑ j, Y.h 0 j := by
  set V := (Lin.Sub.pi fun p : J × κ => Y.bounds 0 p.1) ⊔ B.pow _
  have each (j) : exc ((Γ j).tens (Y.cycles 0 j)) (image Y Γ' ⊔ V) ≤ ε * Y.h 0 j := by
    obtain ⟨⟨a, b⟩, c⟩ := i.cycles 0 j
    obtain ⟨⟨a', b'⟩, c'⟩ := i.bounds 0 j
    have d {X : Ω.Sub Y.ι} (a : Indep X (Γ j)) (b : Indep X (Γ' j)) (c : Indep X B) : Indep (Γ j ⊓ (Γ' j ⊔ B.pow _)) X :=
      a.symm.inf_left (b.symm.sup_left ((Apart _).pow c.symm))
    have m {U U' : Ω.Sub (J × κ)} {X X' : Ω.Sub Y.ι} (l : U ≤ U') (k : X ≤ X') : U.tens X ≤ U'.tens X' := fun _ h =>
      mem_tens.2 ⟨fun _ => l ((mem_tens.1 h).1 _), fun _ => k ((mem_tens.1 h).2 _)⟩
    refine (excess_mono₃ le_rfl (sup_le (a := (Γ j ⊓ (Γ' j ⊔ B.pow _)).tens (Y.cycles 0 j)) ((m inf_le_right le_rfl).trans ?_)
      (le_sup_of_le_right (le_sup_of_le_left (s.tens_le (Y.bounds_mono 0) j))))).trans ?_
    · rw [sup_tens (Indep.symm b) ((Apart _).pow (Indep.symm c))]
      exact sup_le_sup (le_sup (f := fun j => (Γ' j).tens _) (mem_univ j)) (le_sup_of_le_right fun x h => mem_pow.2 fun t => mem_pow.1 ((mem_tens.1 h).1 t.2) t.1)
    rw [excess_of_ge₂ (sup_le (m inf_le_left le_rfl) (m le_rfl (Y.bounds_le ..))), rk_tens (Indep.symm a),
      rk_tens_sup_tens (Indep.symm a') (d a b c) (d a' b' c') inf_le_left (Y.bounds_le ..), sub_sub_cancel, ← excess_eq_rank_sub_rank_inf₂, ← h_eq]
    exact mul_le_mul_of_nonneg_right (h j) (h_nonneg ..)
  have all (t : Finset J) : exc (t.sup fun j => (Γ j).tens (Y.cycles 0 j)) (image Y Γ' ⊔ V) ≤ ε * ∑ j ∈ t, Y.h 0 j := by
    induction t using Finset.cons_induction with
    | empty => exact (excess_eq_zero₂.2 bot_le).trans_le (by simp)
    | cons j t _ k => grw [sup_cons, sum_cons, excess_sup_le₂, each, k, mul_add]
  exact (excess_triangle₄ _ (image Y Γ' ⊔ V) _).trans ((add_comm ..).trans_le (add_le_add (by simp only [exc, rankMod, V, sup_right_idem, le_rfl]) (all _)))

end SteinbergForms.Descent.Transport

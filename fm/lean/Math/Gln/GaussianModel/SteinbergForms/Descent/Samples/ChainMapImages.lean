import Gln.GaussianModel.SteinbergForms.Descent.Samples.ApproximateImage
import Gln.GaussianModel.SteinbergForms.Descent.Samples.DirectSum

noncomputable section

namespace SteinbergForms.Descent.Sample
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass SteinbergRankThree.Picard.Slices Finset
open GaussianFoundations.Laurent (Op)

variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {I J α β : Type} [DecidableEq I] [Preorder J] [Finite α] [Finite β] {B : FreeIntComplex} {T : Oper Ω B (Finset I) J} {C : CoinSiteAssignment Ω I} {P : Class Ω}
  {A A' E : Cx Ω (Finset I)} {k m : ℕ}

variable (C P E) in
structure Built (k : ℕ) (A : Cx Ω (Finset I)) : Prop where
  isIn : A.In (C.within P)
  le {φ} : Gauge φ → φ (cl (C.within ⊤) A) ≤ k * φ (cl _ E)

theorem Built.cone (a : Built C P E k A) (b : Built C P E m A') (f : A.Hom A') : Built C P E (k + m) f.cone :=
  ⟨a.isIn.cone b.isIn f, fun g => by push_cast; linarith [g.cone f a.isIn b.isIn, a.le g, b.le g]⟩

theorem Built.unshift (a : Built C P E k A) : Built C P E k (A.shift (-1)) := ⟨a.isIn.shift _, fun g => (g.unshift a.isIn).trans_le (a.le g)⟩

variable (T A) in
abbrev Cycles := ∀ j, (T.act A).cycles 0 j

def flat (z : Cycles T A) (p : J × (A.ι × B.κ)) : Ω.M := (z p.1).1 p.2

variable (T) in
def push (f : A.Hom A') : Cycles T A →+ Cycles T A' :=
  .mk' (fun z j => ⟨_, (T.actHom f).map_cycles 0 j ⟨_, (z j).2, rfl⟩⟩) fun _ _ => funext fun _ => Subtype.ext (map_add ..)

@[simp] theorem push_apply (f : A.Hom A') (z j) : (push T f z j).1 = fun p => f.mat.app (fun i => (z j).1 (i, p.2)) p.1 := Mat.left_app ..

variable (ψ : Cycles T E →+ L.M)

variable (A) in
def induced : AddSubgroup (Cycles T A →+ L.M) := .ofSub {φ | ∃ f : A.Hom E, ψ.comp (push T f) = φ} ⟨_, .zero A E, rfl⟩ <| by
  rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
  refine ⟨⟨f.mat - g.mat, by simp [f.comm, g.comm], fun h => by simpa using sub_mem (f.mem h) (g.mem h)⟩, AddMonoidHom.ext fun z => ?_⟩
  simp only [← sub_eq_add_neg, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, ← map_sub]; congr 1; ext; simp

variable (C P k) in
def Shown (X : Set (α → L.M)) : Prop := ∃ A, Built C P E k A ∧ ∃ φ : α → Cycles T A →+ L.M, (∀ a, φ a ∈ induced A ψ) ∧ ∀ y, y ∈ X ↔ ∃ z, (φ · z) = y

variable {ψ}

theorem comp_mem {φ} (h : φ ∈ induced A' ψ) (g : A.Hom A') : φ.comp (push T g) ∈ induced A ψ := by
  obtain ⟨f, rfl⟩ := h; exact ⟨f.comp g, AddMonoidHom.ext fun z => congrArg ψ (by ext; simp)⟩

theorem push_comp {N : Cx Ω _} (f : N.Hom A) (g : A.Hom A') (z) : push T (g.comp f) z = push T g (push T f z) := by ext; simp

variable (T) in
theorem Built.exists_sum (a : Built C P E k A) (b : Built C P E m A') :
    ∃ (S : _) (f : Cx.Hom S A) (g : S.Hom A'), Built C P E (k + m) S ∧ ∀ z w, ∃ u, push T f u = z ∧ push T g u = w := by
  let S := (Cx.Hom.zero (A.shift (-1)) A').cone
  let f : S.Hom A := ⟨.fst, fun _ => by simp [S], fun h => by simpa using (mem_prod.1 h).1⟩
  let g : S.Hom A' := ⟨.snd, fun _ => by simp [S, Cx.Hom.zero], fun h => by simpa using (mem_prod.1 h).2⟩
  let i : A.Hom S := ⟨.inl, fun _ => by simp [S, Cx.Hom.zero], fun h => by simpa [S]⟩
  refine ⟨S, f, g, a.unshift.cone b _, fun z w => ⟨push T i z + push T (Cx.Hom.inr _) w, ?_, ?_⟩⟩ <;>
    rw [map_add] <;> ext <;> simp only [Pi.add_apply, AddMemClass.coe_add, push_apply] <;> simp [f, g, i, Cx.Hom.inr, S]

theorem Shown.prod {X : Set (α → L.M)} {Y : Set (β → L.M)} :
    Shown C P k ψ X → Shown C P m ψ Y → Shown C P (k + m) ψ {x | (x <| .inl ·) ∈ X ∧ (x <| Sum.inr ·) ∈ Y} := by
  rintro ⟨A, a, φ, p, x⟩ ⟨A', b, χ, q, y⟩
  obtain ⟨S, f, g, s, onto⟩ := a.exists_sum T b
  refine ⟨S, s, Sum.elim (fun a => (φ a).comp (push T f)) fun b => (χ b).comp (push T g),
    Sum.forall.2 ⟨fun a => comp_mem (p a) f, fun b => comp_mem (q b) g⟩, fun u => ⟨fun h => ?_, by rintro ⟨z, rfl⟩; exact ⟨(x _).2 ⟨_, rfl⟩, (y _).2 ⟨_, rfl⟩⟩⟩⟩
  obtain ⟨z, e⟩ := (x _).1 h.1
  obtain ⟨w, k⟩ := (y _).1 h.2
  obtain ⟨u, rfl, rfl⟩ := onto z w
  exact ⟨u, funext (Sum.forall.2 ⟨congrFun e, congrFun k⟩)⟩

theorem Shown.map {X : Set (α → L.M)} (f : Mat α β) {Y} (e : ∀ y, y ∈ Y ↔ ∃ x ∈ X, f.app x = y) : Shown C P k ψ X → Shown C P k ψ Y := fun ⟨A, a, φ, p, x⟩ =>
  have k (z) : (f.app φ · z) = f.app (φ · z) := funext fun b => (f.app_natural (AddMonoidHom.eval z) φ b).symm
  ⟨A, a, f.app φ, f.app_mem p, by simp [e, x, k]⟩

variable (i : E.In (C.within P)) (onto : Function.Surjective ψ) (null : ∀ z, ψ z = 0 ↔ ∀ j, (z j).1 ∈ (T.act E).bounds 0 j)
include i

include null in
theorem Built.exists_kernel (a : Built C P E k A) {φ : β → _} (p : ∀ b, φ b ∈ induced A ψ) :
    ∃ (N : _) (f : Cx.Hom N A), Built C P E (k + Nat.card β) N ∧ ∀ z, (∀ b, φ b z = 0) ↔ ∃ w, push T f w = z := by
  have := Fintype.ofFinite β
  suffices ∀ s : Finset β, ∃ (N : _) (f : Cx.Hom N A), Built C P E (k + #s) N ∧ ∀ z, (∀ b ∈ s, φ b z = 0) ↔ ∃ w, push T f w = z by simpa using this univ
  intro s; induction s using Finset.cons_induction with
  | empty => exact ⟨A, .id A, a, fun z => iff_of_true (by simp) ⟨z, by ext; simp⟩⟩
  | cons b s _ ih =>
    obtain ⟨N, f, a, x⟩ := ih
    obtain ⟨g, e⟩ := comp_mem (p b) f
    have k (z) : φ b (push T f z) = 0 ↔ ∃ w, push T g.ofFibre w = z := by
      refine (Eq.congr_left (DFunLike.congr_fun e z).symm).trans ((null _).trans ⟨fun h => ?_, ?_⟩)
      · choose w m e using fun j => (image_ofFibre T g 0 j).ge ⟨(z j).2, h j⟩
        exact ⟨fun j => ⟨w j, m j⟩, funext fun j => Subtype.ext (e j)⟩
      · rintro ⟨w, rfl⟩ j; exact ((image_ofFibre T g 0 j).le ⟨_, (w j).2, rfl⟩).2
    rw [card_cons]
    refine ⟨_, f.comp g.ofFibre, (a.cone (m := 1) ⟨i, by simp⟩ g).unshift, fun z => ?_⟩
    rw [forall_mem_cons, x]; simp only [push_comp]
    exact ⟨by rintro ⟨h, z, rfl⟩; exact ((k z).1 h).imp fun _ e => by rw [e], by rintro ⟨w, rfl⟩; exact ⟨(k _).2 ⟨w, rfl⟩, _, rfl⟩⟩

include null in
theorem Shown.ker {X : Set (α → L.M)} (f : Mat α β) (H : Shown C P k ψ X) : Shown C P (k + Nat.card β) ψ {x ∈ X | f.app x = 0} := by
  obtain ⟨A, a, φ, p, x⟩ := H
  obtain ⟨N, g, b, e⟩ := a.exists_kernel i null (f.app_mem p)
  have k (z) : f.app (φ · z) = 0 ↔ ∃ w, push T g w = z :=
    funext_iff.trans ((forall_congr' fun b => Eq.congr_left (f.app_natural (AddMonoidHom.eval z) φ b)).trans (e z))
  exact ⟨N, b, _, fun a => comp_mem (p a) g, fun y => (and_congr_left' (x y)).trans
    ⟨by rintro ⟨⟨z, rfl⟩, h⟩; obtain ⟨w, rfl⟩ := (k z).1 h; exact ⟨w, rfl⟩, by rintro ⟨w, rfl⟩; exact ⟨⟨_, rfl⟩, (k _).2 ⟨w, rfl⟩⟩⟩⟩

include onto

theorem shown_top : Shown C P (Nat.card α) ψ (.univ : Set (α → L.M)) := by
  have key (k) : Shown C P k ψ (.univ : Set (Fin k → L.M)) := by
    induction k with
    | zero => exact ⟨_, ⟨.zero, fun g => g.zero.le.trans (by simp)⟩, 0, by simp, by simp [funext_iff]⟩
    | succ k ih =>
      have : Shown C P 1 ψ (.univ : Set (Unit → L.M)) := ⟨E, ⟨i, by simp⟩, fun _ => ψ, fun _ => ⟨.id E, AddMonoidHom.ext fun z => congrArg ψ (by ext; simp)⟩,
        fun y => by simpa [funext_iff, Unique.forall_iff] using onto (y ())⟩
      exact (ih.prod this).map (.pull (Fin.cases (.inr ()) .inl)) fun y => by
        simpa using ⟨Sum.elim (y ·.succ) fun _ => y 0, funext (Fin.cases (by simp) (by simp))⟩
  exact (key _).map (.pull (Finite.equivFin α)) fun y => by simpa using ⟨y ∘ (Finite.equivFin α).symm, by simp⟩

include null

theorem shown_of_depth {R : Set (Op L)} (r : ∀ a ∈ R, Shown C P 1 ψ (a.graph : Set (Unit ⊕ Unit → L.M))) {X : L.Sub α} (d : Depth R k X) :
    Shown C P k ψ (X : Set (α → L.M)) := by
  induction d with
  | graph m => exact r _ m
  | top => exact shown_top i onto
  | map f _ ih => exact ih.map f fun _ => Lin.Sub.mem_map
  | inf _ _ a b =>
    refine ((a.prod b).ker i null (.fst - .snd)).map .fst fun y => ⟨fun h => ⟨Sum.elim y y, by simpa using h⟩, ?_⟩
    rintro ⟨x, h, rfl⟩; simp [sub_eq_zero] at h ⊢; exact ⟨h.1.1, h.2 ▸ h.1.2⟩
  | comap f _ a =>
    rw [add_comm _ (Nat.card _), add_comm _ (Nat.card _), add_comm]
    refine (((shown_top i onto).prod a).ker i null (f.comp .fst - .snd)).map .fst fun y => ⟨fun h => ⟨Sum.elim y (f.app y), by simpa using h⟩, ?_⟩
    rintro ⟨x, h, rfl⟩; simp [sub_eq_zero] at h ⊢; exact h.2 ▸ h.1

omit onto in
theorem Shown.exists_image {X Y : Set (α → L.M)} (x : Shown C P k ψ X) (y : Shown C P m ψ Y) : ∃ (A Q : Cx Ω _) (f : A.Hom Q) (g : α → A.Hom E),
    Built C P E k A ∧ Built C P E (k + m + Nat.card α + k) Q ∧ (∀ y, y ∈ X ↔ ∃ z, (fun a => ψ (push T (g a) z)) = y) ∧
      ∀ z, (fun a => ψ (push T (g a) z)) ∈ Y ↔ ∀ j, (z j).1 ∈ (coimage (T.actHom f)).bot j := by
  obtain ⟨A, a, φ, p, x⟩ := x
  obtain ⟨A', b, χ, q, y⟩ := y
  obtain ⟨S, f, g, s, onto⟩ := a.exists_sum T b
  obtain ⟨N, u, c, ker⟩ := s.exists_kernel i null fun a => sub_mem (comp_mem (p a) f) (comp_mem (q a) g)
  choose r e using p; obtain rfl := funext e
  refine ⟨A, _, (f.comp u).inr, r, a, c.cone a _, x, fun z => ⟨fun h j => ?_, fun h => ?_⟩⟩
  · obtain ⟨w, e⟩ := (y _).1 h
    obtain ⟨v, rfl, rfl⟩ := onto z w
    obtain ⟨v, rfl⟩ := (ker v).1 fun a => sub_eq_zero.2 (congrFun e a).symm
    rw [← push_comp]; exact ⟨Subtype.prop _, (kernel_inr T _ 0 j).ge (SetLike.le_def.1 le_sup_left ⟨_, (v j).2, rfl⟩)⟩
  have k (j) := Lin.Sub.mem_sup.1 ((kernel_inr T _ 0 j).le (h j).2)
  simp only [Lin.Sub.mem_map, exists_exists_and_eq_and] at k
  choose v m w n k using k
  refine (y _).2 ⟨push T g (push T u fun j => ⟨v j, m j⟩), funext fun a => (sub_eq_zero.1 ((ker _).2 ⟨_, rfl⟩ a)).symm.trans (Eq.symm ?_)⟩
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← push_comp u, ← sub_eq_zero, ← map_sub, ← map_sub, null]
  exact fun j => (T.actHom (r a)).map_bounds 0 j ⟨_, n j, congrArg _ (eq_sub_of_add_eq' (k j))⟩

omit i onto null

theorem lipschitz_sum {β : Type} [Fintype β] [Fintype J] [DecidableEq J] (f : β → ℝ) {F : β → Matrix J J (Op Ω)} {U} (a : ∀ t, F t ∈ adm U) :
    Lipschitz U (∑ t, |f t|) fun D => ∑ t, f t * D.rank (F t) := fun D D' m g => by
  grw [← sum_sub_distrib, abs_sum_le_sum_abs, sum_mul]; refine sum_le_sum fun t _ => ?_
  grw [← mul_sub, abs_mul, g.abs_le (within_top (a t))]; simp

open Filter Topology Angle in
theorem IsReal.eventually {h n s d : ℕ} {γ θ N ε : ℝ} {C : CoinSiteAssignment Ω (Coin h n s)} {ν : Type 1} {l : Filter ν} {c η : ν → ℝ} {Z : ν → _} {B : ν → _} {ω : ∀ x, Oper Ω (B x) _ _}
    {E U Φ} (R : IsReal γ θ C P l c E) (S : Slow γ h s d) (mv : ∀ k, Movable (C.sites k) P) (H : ∀ x, CubeSample γ (η x) (Z x) C (ω x)) (z : ∀ x, P ≤ On (Z x)ᶜ)
    (t : Tendsto η l (𝓝 0)) (pc : ∀ x, 0 < c x) (small : |θ| ≤ 1 / 2) (st : Lipschitz U N Φ) (pN : 0 ≤ N)
    (o : ∀ x {G : Cx Ω _}, G.In (C.within P) → ((ω x).act G).In fun j => On (U j))
    (key : ∃ M ≥ 0, ∀ x {G : Cx Ω _}, G.In (C.within P) → Φ ((ω x).act G).dg ≤ M * (dev (base γ C) θ (obj C G) + η x * C.size G)) (m : ℕ) (p : 0 < ε) :
    ∀ᶠ x in l, ∀ {A Q : Cx Ω _} {j k} (f : A.Hom Q), Built C P (E x) j A → Built C P (E x) k Q → j ≤ m → k ≤ m → Φ (coimage ((ω x).actHom f)) ≤ ε * c x := by
  let X := Σ (x : ν) (A Q : {A // ∃ k ≤ m, Built C P (E x) k A}), A.1.Hom Q.1
  have real (A : ∀ x : X, {A // ∃ k ≤ m, Built C P (E x.1) k A}) : IsReal γ θ C P (l.comap Sigma.fst) (c ·.1) fun x => (A x).1 := by
    choose k u b using fun x => (A x).2
    refine ⟨(b · |>.isIn), .mono (.mul (R.bdd.imp fun _ => .imp_right (·.comap _)) m.cast_nonneg) fun x => ((b x).le (gauge_mass _)).trans ?_,
      .mono (.mul (fun ε p => (R.nil ε p).comap _) m.cast_nonneg) fun x => ((b x).le (gauge_angleDeviation ..)).trans ?_⟩ <;>
        refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (u x)) ?_
    exacts [Angles.mass_nonneg .., (Angles.h_nonneg ..).trans (le_angleDeviation _ _ _ 0)]
  filter_upwards [eventually_comap.1 (nil_coimage (ω := fun x : X => ω x.1) S mv (H ·.1) (z ·.1) (t.comp tendsto_comap) (pc ·.1) small st pN (o ·.1)
    (key.imp fun _ => .imp_right fun k x => k x.1) (real (·.2.1)) (real (·.2.2.1)) (·.2.2.2) ε p)] with x u A Q j k f a b v w
  exact abs_of_pos (pc x) ▸ u ⟨x, ⟨A, j, v, a⟩, ⟨Q, k, w, b⟩, f⟩ rfl

end SteinbergForms.Descent.Sample

import Gln.GaussianModel.SteinbergForms.Descent.Complexes.EulerCharacteristic

noncomputable section

namespace SteinbergForms.Descent.Transport
open GaussianFoundations Lin.Sub Cx SteinbergRankThree.Picard.Slices Triangles

variable {Ω : Lin} {J J' : Type} [Preorder J] [Preorder J'] {A B E Q : Cx Ω J} {P : J → Class Ω} {P' : J' → Class Ω}

macro "cx_in" : tactic => `(tactic| repeat' with_reducible first | assumption | apply Cx.In.cone | apply Cx.In.shift)

def Factors (k : A.Hom Q) (f : A.Hom E) (g : E.Hom Q) : Prop := ∀ {M : Type} [AddCommGroup M] (x : A.ι → M), k.mat.app x = g.mat.app (f.mat.app x)

theorem factors_comp (f : A.Hom E) (g : E.Hom Q) : Factors (g.comp f) f g := fun _ => Mat.comp_app ..

theorem isQuasi_coneMap (f : A.Hom E) (f' : B.Hom Q) (a : A.Hom B) (b : E.Hom Q) (e)
    (i : ∀ n j, ∀ x ∈ A.sub n j, f.mat.app x = 0 → x = 0) (i' : ∀ n j, ∀ x ∈ B.sub n j, f'.mat.app x = 0 → x = 0)
    (onto : ∀ n j, ∀ z ∈ Q.sub n j, ∃ x ∈ B.sub n j, ∃ y ∈ E.sub n j, f'.mat.app x + b.mat.app y = z)
    (meet : ∀ n j, ∀ x ∈ B.sub n j, ∀ y ∈ E.sub n j, f'.mat.app x = b.mat.app y → ∃ w ∈ A.sub n j, f.mat.app w = y) :
    (f.coneMap f' a b e).IsQuasi := by
  have cyc {A E : Cx Ω J} (f : A.Hom E) (i : ∀ n j, ∀ x ∈ A.sub n j, f.mat.app x = 0 → x = 0) {n j x y} :
      Sum.elim x y ∈ f.cone.cycles n j ↔ x ∈ A.sub (n + 1) j ∧ y ∈ E.sub n j ∧ f.mat.app x + E.d.app y = 0 := by
    rw [mem_cycles, f.cone_d, ← Sum.elim_zero_zero, Sum.elim_eq_iff, mem_prod]
    refine ⟨fun h => ⟨h.1.1, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, neg_eq_zero.2 (i _ j _ (A.d_mem h.1) ?_), h.2.2⟩⟩
    simpa [f.comm] using congrArg E.d.app h.2.2
  have bd {A E : Cx Ω J} (f : A.Hom E) (i : ∀ n j, ∀ x ∈ A.sub n j, f.mat.app x = 0 → x = 0) {n j x y} (c : Sum.elim x y ∈ f.cone.cycles n j) :
      Sum.elim x y ∈ f.cone.bounds n j ↔ ∃ u ∈ A.sub n j, ∃ v ∈ E.sub (n - 1) j, f.mat.app u + E.d.app v = y := by
    rw [cyc f i] at c
    constructor
    · rintro ⟨z, m, k⟩
      rw [f.cone_d, Sum.elim_eq_iff] at k
      exact ⟨_, by simpa using (mem_prod.1 m).1, _, (mem_prod.1 m).2, k.2⟩
    rintro ⟨u, p, v, q, rfl⟩
    refine ⟨Sum.elim u v, mem_prod.2 ⟨by simpa using p, q⟩, ?_⟩
    rw [f.cone_d, Sum.elim_eq_iff]
    exact ⟨neg_eq_of_add_eq_zero_left (i _ j _ (add_mem c.1 (A.d_mem p)) (by simpa [f.comm] using c.2.2)), rfl⟩
  have app (x : A.ι → Ω.M) (y) : (f.coneMap f' a b e).mat.app (Sum.elim x y) = Sum.elim (a.mat.app x) (b.mat.app y) := by simp
  refine ⟨fun n j z c => ?_, fun n j z ⟨c, m⟩ => ?_⟩ <;> obtain ⟨x, y, rfl⟩ : ∃ x y, Sum.elim x y = z := ⟨_, _, Sum.elim_comp_inl_inr z⟩
  · obtain ⟨p, q, k⟩ := (cyc f' i').1 c
    obtain ⟨u, r, v, s, rfl⟩ := onto _ _ _ q
    obtain ⟨w, t, l⟩ := meet _ j _ (add_mem p (B.d_mem r)) _ (neg_mem (E.d_mem s))
      (by rw [map_neg, eq_neg_iff_add_eq_zero]; simpa [f'.comm, b.comm, add_assoc] using k)
    have c' := (cyc f i).2 ⟨t, s, by simp [l]⟩
    have d := sub_mem c ((f.coneMap f' a b e).map_cycles n j ⟨_, c', rfl⟩)
    refine mem_sup.2 ⟨_, ⟨_, c', rfl⟩, _, ?_, add_sub_cancel _ _⟩
    rw [app, ← Sum.elim_sub_sub] at d ⊢
    exact (bd f' i' d).2 ⟨u, r, 0, zero_mem _, by simp⟩
  · have d := (f.coneMap f' a b e).map_cycles n j ⟨_, c, rfl⟩
    replace m := Lin.Sub.mem_comap.1 m
    rw [app] at d m
    obtain ⟨u, p, v, q, k⟩ := (bd f' i' d).1 m
    obtain ⟨u', r, v, s, rfl⟩ := onto _ _ _ q
    obtain ⟨w, t, l⟩ := meet n j _ (add_mem p (d_mem_pred r)) _ (sub_mem ((cyc f i).1 c).2.1 (d_mem_pred s)) (by simp [← k, f'.comm, b.comm]; abel)
    exact (bd f i c).2 ⟨w, t, v, s, by simp [l]⟩

variable [Ranked Ω]

theorem tri (f : A.Hom E) (a : A.In P := by cx_in) (e : E.In P := by cx_in) : Tri (cl P A) (cl P E) (cl P f.cone) := f.tri a e

theorem tri_square (f : A.Hom E) (f' : B.Hom Q) (u : A.Hom B) (v : E.Hom Q) (k) (a : A.In P := by cx_in) (e : E.In P := by cx_in)
    (b : B.In P := by cx_in) (q : Q.In P := by cx_in) : Tri (cl P u.cone) (cl P v.cone) (cl P (f.coneMap f' u v k).cone) := by
  rw [(f.isQuasi_transpose f' u v k).cl_eq (by cx_in) (by cx_in)]; exact tri _

theorem tri_comp (f : A.Hom E) (g : E.Hom Q) (k : A.Hom Q) (h : Factors k f g) (a : A.In P := by cx_in) (e : E.In P := by cx_in)
    (q : Q.In P := by cx_in) : Tri (cl P f.cone) (cl P k.cone) (cl P g.cone) := by
  have c {M : Type} [AddCommGroup M] (x : A.ι → M) : g.mat.app (f.mat.app x) = k.mat.app ((Cx.Hom.id A).mat.app x) := by simp [h x]
  rw [(Cx.Hom.isQuasi_inr ((Cx.Hom.id A).coneMap g f k c) (Cx.Hom.isQuasi_iff.1 .id)).cl_eq (by cx_in) (by cx_in)]
  exact tri_square _ _ _ _ c

theorem cl_cone_eq_zero {f : A.Hom E} (h : f.IsQuasi) (a : A.In P := by cx_in) (e : E.In P := by cx_in) : cl P f.cone = Triangles.zero :=
  Cx.Hom.IsQuasi.cl_eq (f := .zero _ _) (Cx.Hom.isQuasi_iff.2 fun n j => le_antisymm
    ((Cx.Hom.h_cone_le ..).trans (by rw [Cx.Hom.isQuasi_iff.1 h, h_zero, add_zero])) (h_nonneg ..)) (by cx_in) .zero

variable (σ : Angles (QuasiIsoClass P')) (u : J' → J) (m : Monotone u) (l : ∀ j, P (u j) ≤ P' j)

omit [Ranked Ω] in
include l in
theorem isIn_comap (e : E.In P) : (E.comap u m).In P' := fun n j => l j (e n _)

def faceOf : QuasiIsoClass P → QuasiIsoClass P' :=
  QuasiIsoClass.lift (fun E => cl P' (E.comap u m)) fun _ _ _ a e q => (q.comap u m).cl_eq (isIn_comap u m l a) (isIn_comap u m l e)

theorem faceOf_cl (e : E.In P) : faceOf u m l (cl P E) = cl P' (E.comap u m) := QuasiIsoClass.lift_cl _ _ e

theorem tri_faceOf {X Y Z : QuasiIsoClass P} (t : Tri X Y Z) : Tri (faceOf u m l X) (faceOf u m l Y) (faceOf u m l Z) := by
  obtain ⟨A, E, f, a, e, rfl, rfl, rfl⟩ := QuasiIsoClass.exists_hom t
  rw [faceOf_cl u m l a, faceOf_cl u m l e, faceOf_cl u m l (a.cone e f)]
  exact (f.comap u m).tri (isIn_comap u m l a) (isIn_comap u m l e)

def onFace : Angles (QuasiIsoClass P) where
  Z X := σ.Z (faceOf u m l X)
  χ θ X := σ.χ θ (faceOf u m l X)
  Z_add t := σ.Z_add (tri_faceOf u m l t)
  χ_le t := σ.χ_le (tri_faceOf u m l t)
  χ_zero θ := by rw [zero_eq_cl, faceOf_cl u m l .zero]; exact σ.χ_zero θ
  χ_shift θ X := by
    obtain ⟨E, e, rfl⟩ := X.exists_eq
    rw [shift_cl e, faceOf_cl u m l e, faceOf_cl u m l e.shift, ← σ.χ_shift, shift_cl (isIn_comap u m l e)]
  convex _ := σ.convex _
  χ_atBot _ := σ.χ_atBot _
  χ_atTop _ := σ.χ_atTop _

end SteinbergForms.Descent.Transport

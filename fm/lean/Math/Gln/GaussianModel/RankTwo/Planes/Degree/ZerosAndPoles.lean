import Gln.GaussianModel.Foundations.Sheaves.Reduction.Maps
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Main

namespace RankTwoForms.Planes.Degree
open GaussianFoundations Lin.Sub Reduction Finset
variable {L : Lin} [World L] {ι κ α : Type} [Finite ι] [Finite κ] {U V : L.Div}

theorem lenAt_twisted {D : ι → L.Div} {f : Mat ι κ} {X : L.Sub ι} (d : U ⊓ V = 0) (l : ∀ i, |D i| ≤ U) (b : Bdl X) :
    (ddeg V - ddeg U) * rk (X.map f) ≤ lenAt V f X + deg D (X ⊓ ker f) - deg D X := by
  obtain ⟨p, q⟩ := le_inf_iff.1 d.ge
  have h := deg_exact (.snd (D := D) (E := fun _ : κ => U - V)) (Bdl.map (f := .pair (1 : Mat ι ι) f) b)
  have e := deg_map_eq ((Mat.Integral.refl D).pair (.of_le (E := fun _ => U) f fun i _ => (le_abs_self _).trans (l i))) .fst b (by simp)
  rw [show (X.map (.pair (1 : Mat ι ι) f)).map .snd = X.map f by ext; simp, graph_inf_ker, deg_prod _ _ (by in_class) Bdl.bot,
    deg_bot, deg_const, deg, show Sum.elim D (fun _ : κ => U - V) = Sum.elim D (fun _ => U) + Sum.elim (fun _ => 0) fun _ => -V by
      ext1 (_ | _) <;> simp [sub_eq_add_neg],
    vol_add_of_disjoint (by simp [l, abs_of_nonneg p]) (by simp [q, abs_of_nonneg q]) d, map_sub] at h
  rw [deg] at e
  unfold lenAt; linarith [ht_nonneg (Bdl.map (f := f) b)]

theorem zeros_le_poles [Reductions L] [Fintype α] {u : L.Map ι κ} {K : L.Sub ι} {A : L.Sub κ} {V : α → L.Div} (m : u.Mor 0 fun _ => U)
    (p : 0 ≤ U) (d : ∀ a, U ⊓ V a = 0) (dis : Pairwise fun a b => V a ⊓ V b = 0) (k : Bdl K) (b : Bdl A) :
    ∑ a, ddeg (V a) * (exc (u.image K) A - exc ((red (V a) u.graph).relImage (red (V a) K)) (red (V a) A)) ≤
      ddeg U * exc (u.image K) A + ht K + ht A := by
  have q a : 0 ≤ V a := (le_inf_iff.1 (d a).ge).2
  let Γ := K.comap .fst ⊓ u.graph
  have g : Bdl Γ := Bdl.inf (Bdl.comap k) m.bundle_graph₃
  have h := lenAt_twisted (D := Sum.elim (Sum.elim (0 : ι → L.Div) fun _ : κ => U) fun _ : κ => U) (f := Mat.snd.comp .fst + .snd)
    (inf_sum_eq_zero (s := univ) p fun a _ => d a) (by simp [p, abs_of_nonneg p]) (Bdl.prod g b)
  have r a : lenAt (V a) (Mat.snd.comp .fst + .snd) (Γ.prod A) ≤
      ddeg (V a) * rk ((red (V a) u.graph).relImage (red (V a) K) ⊔ red (V a) A) := by
    rw [← mul_rk_map_red (q a), Lax.map_prod]
    have := divisor_degree_nonneg (q a)
    gcongr
    rintro _ ⟨x, h, rfl⟩
    obtain ⟨h, h'⟩ := mem_prod.1 h
    replace h := Lax.inf_le _ _ _ h
    exact mem_sup.2 ⟨_, ⟨_, ⟨Lax.comap_le _ _ _ h.1, h.2⟩, rfl⟩, _, h', by simp⟩
  have c : Bdl (Γ.prod A ⊓ ker (Mat.snd.comp .fst + .snd)) := by in_class
  rw [lenAt_sum _ _ (fun a _ => q a) (dis.set_pairwise _), map_fibre, deg_prod _ _ g b, (IsMor.restrict m g inf_le_right).deg_eq,
    show Γ.map .fst = K by ext; rw [mem_map_fst]; simpa [Γ, Lin.Sub.Rel, Lin.Map.mem_graph] using fun _ => ⟨_, rfl⟩] at h
  grw [sum_le_sum fun a _ => r a, deg_le_map (Mat.Integral.fst.comp .fst) c ?_] at h
  · have := ht_nonneg (Bdl.map (f := Mat.fst.comp .fst) c)
    simp only [map_sum, deg_zero, deg_const, show Γ.map .snd = u.image K from rfl] at h
    simp only [exc, Spec.rk_eq, sub_sub_sub_cancel_right, mul_sub, sum_sub_distrib, ← sum_mul]
    linarith
  · intro x h e
    have := Lin.Map.mem_graph.1 (mem_prod.1 h.1).1.2
    have := h.2
    simp_all [funext_iff, eq_comm (a := (0 : L.M))]

end RankTwoForms.Planes.Degree

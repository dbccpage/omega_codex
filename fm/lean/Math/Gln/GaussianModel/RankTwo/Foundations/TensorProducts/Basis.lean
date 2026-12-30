import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Multiplication
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.LatticeBasis

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ μ ι' κ' μ' : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ι'] [Finite κ'] [Finite μ'] {S : Set Site}
  {M Y : K.Mod ι} {G H : K.Mod ι'} {E : K.Sub κ} {D : K.Sub κ'}

theorem map_product_map (f : Mat ι' κ') (g : Mat ι κ) (h : Apart G Y := by sites) : (G ⊡ Y).map (f.tens g) = G.map f ⊡ Y.map g := by
  rw [map_product f, product_map g, Lin.Sub.map_map]; rfl

theorem map_tens_map (f : Mat κ' ι') (g : Mat κ ι) (h : Indep D E := by sites) : (D.tens E).map (f.tens g) = (D.map f).tens (E.map g) := by
  simpa only [Hom.map_map span, span_product, span_sub] using congrArg (span ·) (map_product_map (G := sub D) (Y := sub E) f g)

omit [ValuedField K] in
theorem tens_inf_ker_tens (f : Mat κ' ι') (g : Mat κ ι) (h : Indep D E := by sites) :
    D.tens E ⊓ .ker (f.tens g) = (D ⊓ .ker f).tens E ⊔ D.tens (E ⊓ .ker g) := by
  rw [← tens_inf_ker_right, inf_comm _ (Lin.Sub.ker (g.right _)), ← sup_inf_assoc_of_le _ (tens_mono inf_le_left le_rfl), ← Lin.Sub.comap_map,
    ← tens_map (by sites), ← tens_inf_ker_left, tens_map h, comap_inf, Lin.Sub.comap_map, Lin.Sub.comap_comap]
  simp only [Mat.tens, Lin.Sub.ker]; order

theorem comap_product_inf {f : Mat κ' ι'} {g : Mat κ ι} (l : span G ≤ D.map f) (l' : span Y ≤ E.map g) (h : Apart (G.prod (sub D)) (Y.prod (sub E)) := by sites) :
    (G ⊡ Y).comap (f.tens g) ⊓ sub (D.tens E) = (G.comap f ⊓ sub D) ⊡ (Y.comap g ⊓ sub E) ⊔ sub ((D ⊓ .ker f).tens E ⊔ D.tens (E ⊓ .ker g)) := by
  rw [← tens_inf_ker_tens f g, inf_comm (D.tens E), Hom.map_inf, ← sup_inf_assoc_of_le _ (by rw [← span_le_iff, span_product]; gcongr <;> simp),
    Hom.map_comap, Lax.map_bot, ← Lin.Sub.comap_map, map_product_map f g, inf_comm _ (sub D), inf_comm _ (sub E), Lin.Sub.map_inf_comap,
    Lin.Sub.map_inf_comap, ← Hom.map_map, ← Hom.map_map, inf_of_le_right (span_le_iff.1 l), inf_of_le_right (span_le_iff.1 l')]

private theorem image {L : Lin} (X : L.Sub μ) (f : Mat μ ι) (g : Mat μ κ) (Y : L.Sub ι) : (X.map (f.pair g)).relImage Y = (Y.comap f ⊓ X).map g := by
  ext; simp [Lin.Sub.Rel, Sum.elim_eq_iff]; grind

private theorem preimage {L : Lin} (X : L.Sub μ) (f : Mat μ ι) (g : Mat μ κ) (Y : L.Sub κ) : (X.map (f.pair g)).relPreimage Y = (Y.comap g ⊓ X).map f := by
  ext; simp [Lin.Sub.Rel, Sum.elim_eq_iff]; grind

namespace Basis

private theorem injective (b : Basis M E) : (b.rel ⊓ .ker .snd).map .fst = ⊥ := by rw [inf_comm, ← b.kernel, ← relPreimage_bot]; rfl

protected def product (b : Basis H D) (c : Basis M E) (h : Indep b.rel c.rel := by sites) : Basis (H ⊡ M) (D.tens E) where
  rel := (b.rel.tens c.rel).map ((Mat.tens .fst .fst).pair (.tens .snd .snd))
  source := by rw [← relPreimage_top, preimage, comap_top, top_inf_eq, map_tens_map _ _ h, b.source, c.source]
  kernel := by
    rw [← relPreimage_bot, preimage, inf_comm, tens_inf_ker_tens _ _ h, Lin.Sub.map_sup, map_tens_map _ _, map_tens_map _ _, b.injective, c.injective]; simp
  image := by
    have e : (ball 0).comap (Mat.tens .fst .fst) ⊓ sub (b.rel.tens c.rel) =
        (lat (b.rel.map .fst) ⊡ lat (c.rel.map .fst)).comap (.tens .fst .fst) ⊓ sub (b.rel.tens c.rel) := by
      rw [lat_product_lat, ← map_tens_map _ _ h, lat, comap_inf, Hom.map_map, Lin.Sub.comap_map]; order
    have : Apart ((sub b.rel).relImage (ball 0)) ((sub c.rel).relImage (ball 0)) := by sites
    rw [b.image, c.image] at this
    have : Apart (H.prod (sub (core H))) (M.prod (sub (core M))) := this.imp fun _ ⟨u, v⟩ => ⟨by sites [Lies.core u], by sites [Lies.core v]⟩
    rw [Hom.map_map, ValuedField.image, e, comap_product_inf (by simp) (by simp), Lin.Sub.map_sup, map_product_map _ _, b.source, c.source, ← Hom.map_map,
      Lin.Sub.map_sup, map_tens_map _ _, map_tens_map _ _, inf_comm b.rel, inf_comm c.rel, b.iso.target, c.iso.target]
    change b.up _ ⊡ c.up _ ⊔ sub ((b.rel.relImage ⊥).tens _ ⊔ tens _ (c.rel.relImage ⊥)) = _
    rw [up_lat, up_lat, relImage_bot, relImage_bot, sup_eq_left, Hom.map_sup, ← sub_product, ← product_sub]
    exact sup_le (product_mono_left (sub_core_le H)) (product_mono_right (sub_core_le M))

theorem down_product (b : Basis H D) (c : Basis M E) {i} (l : span G ≤ span H) (l' : span Y ≤ span M)
    (h : Apart (G.prod (sub b.rel)) (Y.prod (sub c.rel)) := by sites) : (b.product c i).down (G ⊡ Y) = b.down G ⊡ c.down Y := by
  simp only [down, Basis.product]
  rw [Hom.map_map, preimage, comap_product_inf (b.iso.target ▸ l) (c.iso.target ▸ l'), Lin.Sub.map_sup, map_product_map _ _, ← Hom.map_map, Lin.Sub.map_sup,
    map_tens_map _ _, map_tens_map _ _, b.injective, c.injective]
  simp [relPreimage]

def rename (b : Basis M E) (e : ι ≃ ι') (f : κ ≃ κ') (m : M.reindex e = H) (d : E.reindex f = D) : Basis H D where
  rel := b.rel.comap (.prod (.pull f) (.pull e))
  source := by
    subst d; refine Eq.trans ?_ (congrArg _ b.source)
    ext; rw [mem_reindex, mem_map_fst, mem_map_fst]; exact (e.symm.arrowCongr (.refl _)).exists_congr fun _ => rel_comap_prod.trans (by simp; rfl)
  kernel := by
    refine Eq.trans ?_ ((congrArg (reindex f) b.kernel).trans (by simp))
    ext; rw [mem_reindex, mem_comap_inl, mem_comap_inl]; simp; rfl
  image := by
    subst m; refine Eq.trans ?_ (congrArg _ b.image)
    ext; rw [mem_reindex, ← ball_reindex f, mem_relImage, mem_relImage, Hom.map_comap]
    exact (f.symm.arrowCongr (.refl _)).exists_congr fun _ => and_congr mem_reindex (rel_comap_prod.trans (by simp; rfl))

theorem down_rename (b : Basis M E) {e : ι ≃ ι'} {f : κ ≃ κ'} {m : M.reindex e = H} {d : E.reindex f = D} (Y : K.Mod ι) :
    (b.rename e f m d).down (Y.reindex e) = (b.down Y).reindex f := by
  ext; simp only [down, rename]; rw [mem_reindex, mem_relPreimage, mem_relPreimage, Hom.map_comap]
  exact (e.symm.arrowCongr (.refl _)).exists_congr fun _ => and_congr mem_reindex (rel_comap_prod.trans (by simp; rfl))

variable {I J N N' : K.Mod Unit} {Q Q' A A' : K.Sub Unit}

protected def smul (b : Basis N Q) (c : Basis M E) (h : Indep b.rel c.rel := by sites) : Basis (N • M) (E ⊓ Q.pow κ) :=
  (b.product c).rename _ _ (smul_eq_product N M).symm (reindex_unit_tens Q E)

protected def mul (b : Basis N Q) (c : Basis N' Q') (h : Indep b.rel c.rel := by sites) : Basis (N * N') (Q ⊓ Q') :=
  { b.smul c with source := by rw [(b.smul c).source, pow_unit, inf_comm] }

theorem on_product {b : Basis H D} {c : Basis M E} {i} (u : On S b.rel) (v : On S c.rel) : On S (b.product c i).rel := (On S).map ((On S).tens u v)
theorem on_smul {b : Basis N Q} {c : Basis M E} {i} (u : On S b.rel) (v : On S c.rel) : On S (b.smul c i).rel := (On S).comap (on_product u v)
theorem on_mul {b : Basis N Q} {c : Basis N' Q'} {i} (u : On S b.rel) (v : On S c.rel) : On S (b.mul c i).rel := on_smul (i := i) u v

theorem down_smul (b : Basis N Q) (c : Basis M E) {i} (l : span I ≤ span N) (l' : span Y ≤ span M)
    (h : Apart (I.prod (sub b.rel)) (Y.prod (sub c.rel)) := by sites) : (b.smul c i).down (I • Y) = b.down I • c.down Y := by
  rw [smul_eq_product I, Basis.smul, down_rename, down_product b c l l', ← smul_eq_product]

theorem down_mul (b : Basis N Q) (c : Basis N' Q') {i} (l : span I ≤ span N) (l' : span J ≤ span N')
    (h : Apart (I.prod (sub b.rel)) (J.prod (sub c.rel)) := by sites) : (b.mul c i).down (I * J) = b.down I * c.down J := down_smul (i := i) b c l l'

theorem relPreimage_mul (b : Basis N Q) (c : Basis N' Q') {i} (h : Apart ((sub A).prod (sub b.rel)) ((sub A').prod (sub c.rel)) := by sites) :
    (b.mul c i).rel.relPreimage (A ⊔ A') = b.rel.relPreimage A ⊓ Q' ⊔ Q ⊓ c.rel.relPreimage A' := by
  have k {N : K.Mod Unit} {Q : K.Sub Unit} (b : Basis N Q) (A) : b.rel.relPreimage (A ⊓ span N) = b.rel.relPreimage A := by
    ext x; simp only [mem_relPreimage, mem_inf, b.iso.mem_target]; grind
  have o : Apart ((sub A).prod ((sub b.rel).prod ((sub b.rel).relImage (ball 0)))) ((sub A').prod ((sub c.rel).prod ((sub c.rel).relImage (ball 0)))) := by sites
  rw [b.image, c.image] at o
  have e : (A ⊔ A') ⊓ span (N * N') = A ⊓ span N ⊓ span N' ⊔ span N ⊓ (A' ⊓ span N') := by
    have u := inf_sup_pow (X := A) (X' := span N) (Q := A') (by sites) (by sites)
    have v := inf_sup_pow (X := A') (X' := span N') (Q := A ⊓ span N) (by sites) (by sites)
    rw [pow_unit] at u v
    have w := sup_inf_assoc_of_le (A' ⊓ span N') (inf_le_right (a := A) (b := span N))
    have x := sup_inf_assoc_of_le (x := A' ⊓ span N' ⊓ span N) (z := span N') (A ⊓ span N) (by order)
    rw [span_mul]; order
  rw [← k, e, ← sub_eq_sub_iff_eq, ← down_sub, Hom.map_sup, down_sup _ (by simp; order), ← sub_mul_eq, ← mul_sub_eq (A' ⊓ _),
    down_mul b c (by simp) le_rfl, down_mul b c le_rfl (by simp)]
  simp only [down_sub, k, down_self, sub_mul_eq, mul_sub_eq, span_lat, Hom.map_sup]

end Basis
end RankTwoForms.ValuedField

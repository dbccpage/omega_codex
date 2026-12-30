import Gln.GaussianModel.RationalPoints.Construction.Family.Descent
import Gln.GaussianModel.RationalPoints.Construction.Family.GridPoint
import Gln.GaussianModel.RationalPoints.Construction.Family.SpecialLineBundles
import Gln.GaussianModel.RationalPoints.Construction.Family.Curve.Sections

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Topology Lin.Sub Fam Peel
variable {k : Type} [Field k] [Ground k] {ι β J : Type} [Finite ι] [Fintype β] [Finite J] {L : Lin} [Module k L.M] [Linear k L]
  {w : β → M k → k} {a : ℤ}

theorem IsBasis.exists_values (h : IsBasis w a) {S : Finset (M k)} (l : S.card < a) (v : M k → k) : ∃ e : β → k, ∀ u ∈ S, ∑ b, w b u * e b = v u := by
  obtain ⟨f, m, e⟩ := h.system.interpolates l v
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 m
  exact ⟨c, by simpa [mul_comm] using e⟩

theorem IsBasis.exists_unitAt (h : IsBasis w a) (l : 1 < a) (u : M k) : ∃ e, IsUnitAt w u (⊤ : L.Sub β) e :=
  (h.exists_values (S := {u}) l 1).imp fun _ h => ⟨by simp, by simpa using h⟩

theorem IsBasis.exists_ne (h : IsBasis w a) (l : 1 < a) (u : M k) : ∃ b, w b u ≠ 0 := by
  by_contra! z; simpa [z] using h.exists_values (S := {u}) l 1

omit [Ground k] in
theorem left_scalarKer (u : M k) : (scalarKer (evalRow w u) : L.Sub β).left ι = scalarKer (evalAt ι w u) := by ext; simp [act_evalAt, funext_iff]

variable [Uncountable k] [Ranked L]

theorem general_new : Tendsto (fun p : Option J → M k => p none) (general _) (general _) := Morphism.general (by fun_prop) fun q => ⟨fun _ => q, rfl⟩

def Slices (S : (Fam (Option J → M k) L).Sub ι) (F : M k → (Fam (J → M k) L).Sub ι) : Prop :=
  ∀ᶠ q in general _, ∀ᶠ p in general _, S.fibre (adjoined q p) = (F q).fibre p

namespace Slices
variable {S S' : (Fam (Option J → M k) L).Sub ι} {F F' : M k → (Fam (J → M k) L).Sub ι} (h : Slices S F)
include h

theorem rk_eq : ∀ᶠ q in general _, rk (F q) = rk S := by
  filter_upwards [h, (fibre_rk S).adjoined] with q a b
  obtain ⟨p, a, b, c⟩ := (a.and (b.and (fibre_rk (F q)))).exists; rw [← b, a, c]

theorem le (h' : Slices S' F') (l : ∀ q, F q ≤ F' q) : S ≤ S' := by
  obtain ⟨q, a, b, c⟩ := (h.and (h'.and (eventually_excess_fibre_eq S S').adjoined)).exists
  obtain ⟨p, a, b, c, l⟩ := (a.and (b.and (c.and (le_iff.1 (l q))))).exists
  rwa [← excess_eq_zero₂, ← c, a, b, excess_eq_zero₂]

theorem fibreDeg_eq {B : FibreDeg k L} (m : B.C.fam _ S) : ∀ᶠ q in general _, B.deg (F q) = B.deg S := by
  filter_upwards [h, (B.fibre_deg m).adjoined] with q a b using FibreDeg.deg_eq (by filter_upwards [a, b] with p a b using a ▸ b)

theorem deg_eq [Complete L] (v : J → ℤ) : ∀ᶠ q in general _, Fam.deg v (F q) = Fam.deg (twisted v 0) S := by
  filter_upwards [h, (height_fibre (twisted v 0) S).adjoined] with q a b
  obtain ⟨p, a, b, c⟩ := (a.slide.and (b.and (height_fibre v (F q)))).exists
  rw [Fam.deg, Fam.deg, ← b, ← c, ← Curve.height_congr (a (φ := (move v · p)) (by fun_prop) 0 (by simp))]
  congr! with u; ext (_ | _) <;> simp [move, twisted, adjoined]

end Slices

namespace Fam

variable (L J w) in
def zeroAt : (Fam (Option J → M k) L).Sub β := of fun p => scalarKer (evalRow w (p none))

variable (w) in
def moving (N : (Fam (J → M k) L).Sub (β × ι)) : (Fam (Option J → M k) L).Sub (β × ι) := Fam.lift N ⊓ (zeroAt J L w).left ι

theorem moving_inf (N N' : (Fam (J → M k) L).Sub (β × ι)) : moving w (N ⊓ N') = moving w N ⊓ moving w N' := by
  rw [moving, Hom.map_inf, inf_inf_distrib_right]; rfl

variable (h : IsBasis w a) (l : 1 < a)
include h l

variable (J L) in
theorem fibre_zeroAt : ∀ᶠ p in general _, (zeroAt J L w).fibre p = scalarKer (evalRow w (p none)) := by
  obtain ⟨b, n⟩ := h.exists_ne l 0
  have m b : w b ∈ Submodule.span k (.range w) := Submodule.subset_span ⟨b, rfl⟩
  have n : ∀ᶠ u in general _, w b u ≠ 0 := general_le_cofinite (h.system.eventually_ne_zero (m b) fun z => n (congrFun z 0))
  have f : IsFamily fun q : M k => (scalarKer (evalRow w q) : L.Sub β) :=
    ((IsFamily.const ⊥).isFamily_scalarComap (A := fun q => (w b q)⁻¹ • evalRow w q) (n.mono fun u n _ c => by
      simpa [evalRow, div_eq_inv_mul] using h.system.regularAt (m c) (m b) n)).congr (n.mono fun u n => scalarComap_smul _ _ (inv_ne_zero n))
  exact fibre_of (f.comp (φ := fun p : Option J → M k => p none) (by fun_prop) fun q => ⟨fun _ => q, rfl⟩)

theorem slices_moving (N : (Fam (J → M k) L).Sub (β × ι)) : Slices (moving w N) fun q => N ⊓ scalarKer (evalAt ι w q) := by
  have : ∀ᶠ p in general _, (moving w N).fibre p = N.fibre (p ·) ⊓ scalarKer (evalAt ι w (p none)) := by
    filter_upwards [fibre_inf (Fam.lift N) ((zeroAt J L w).left ι), fibre_left ι (zeroAt J L w), fibre_zeroAt J L h l,
      fibre_pull N restrict_some_surjective (by fun_prop)] with p a b c d
    rw [moving, a, b, c, d, left_scalarKer]
  filter_upwards [this.adjoined] with q a
  filter_upwards [a, fibre_inf N (scalarKer (evalAt ι w q)), fibre_kcomap (⊥ : (Fam (J → M k) L).Sub ι) (evalAt ι w q), fibre_bot (J → M k) ι L] with p a b c d
  rw [a, b, c, d]; rfl

variable [Complete L]

variable (L) in
theorem deg_zeroAt (t : Option J → ℤ) : (Ordinary k L).fam _ (zeroAt J L w) ∧ Fam.Fin t (zeroAt J L w) ∧ Fam.deg t (zeroAt J L w) = -(a * t none ^ 2) :=
  deg_kernel (ℓ := (· none)) (v := 1) h.system (fun b => Submodule.subset_span ⟨b, rfl⟩) (h.exists_ne l) (by simp [move]) (fun _ _ => rfl) <|
    (fibre_zeroAt J L h l).mono fun p e x => by simp [e, funext_iff]

theorem free_top (u : M k) : Free w u (⊤ : (Fam (J → M k) L).Sub β) 0 where
  ordinary := Class.top _
  fin _ := Class.top _
  unit := (fibre_top _ β L).mono fun _ e => e ▸ h.exists_unitAt l u
  deg t := by simpa [-deg_const] using deg_const (k := k) (t := t) (scalarKer (evalRow w u) : L.Sub β)

omit l in
theorem free_zeroAt (l : 2 < a) (u : M k) : Free w u (zeroAt J L w) fun t => t none ^ 2 where
  ordinary := (deg_zeroAt L h (by omega) 0).1
  fin t := (deg_zeroAt L h (by omega) t).2.1
  unit := by
    classical
    filter_upwards [fibre_zeroAt J L h (by omega), general_new.eventually (general_ne u)] with p e n
    obtain ⟨c, v⟩ := h.exists_values (S := {p none, u}) (by simpa [Finset.card_pair n]) (Pi.single u 1)
    exact ⟨c, by simp [e, smul_smul, ← Finset.sum_smul, v, n, funext_iff], by simp [v]⟩
  deg t := by
    obtain ⟨n, w', f, b, m, -, e⟩ := h.exists_vanishing {u}
    obtain ⟨-, fin, d⟩ := deg_zeroAt L h (by omega) t
    have le : zeroAt J L w ⊓ scalarKer (evalRow w u) ≤ scalarMap₂ f ⊤ := fun x m => by
      obtain ⟨y, -, e⟩ := mem_scalarMap.1 ((e (Fam (Option J → M k) L) Unit).ge (x := (x ·.1)) (by simpa [Curve.cut, act_evalAt] using (mem_inf.1 m).2))
      exact mem_scalarMap.2 ⟨fun i => y (i, ()), trivial, by simpa [funext_iff, Unique.forall_iff] using e⟩
    have v (x : Fin n → L.M) q : ∑ b, w b q • act f x b = theta {u} q • ∑ b, w' b q • x b := by
      simpa [act_evalAt] using congrFun (m.act_eq (ι := Unit) q (x ·.1)) ()
    rw [← deg_kcomap (by in_class) le, d, (deg_kernel (ℓ := (· none)) (v := 1) (n := t none) b.system (fun b => Submodule.subset_span ⟨b, rfl⟩)
      (b.exists_ne (by simp; omega)) (by simp [move]) (fun _ _ => rfl) _).2.2]
    · simp; ring
    filter_upwards [fibre_zeroAt J L h (by omega), general_new.eventually (general_ne u), fibre_kcomap (zeroAt J L w ⊓ scalarKer (evalRow w u)) f,
      fibre_inf (zeroAt J L w) (scalarKer (evalRow w u)), fibre_kcomap (⊥ : (Fam (Option J → M k) L).Sub Unit) (evalRow w u),
      fibre_bot (Option J → M k) Unit L] with p a n b c d e x
    simp [a, b, c, d, e, v, funext_iff, n]

end Fam
end GaussianFoundations.Points.Construction

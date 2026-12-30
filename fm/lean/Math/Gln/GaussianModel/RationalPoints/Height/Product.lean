import Gln.GaussianModel.RationalPoints.Height.NearlyExactPoints
import Gln.GaussianModel.RationalPoints.Elliptic.Product
import Gln.GaussianModel.RationalPoints.Scalars.Sheaf
import Gln.GaussianModel.RationalPoints.Scalars.ExtensionsAndLimits
import Gln.GaussianModel.RationalPoints.Scalars.Tensor
import Gln.GaussianModel.Foundations.Sheaves.Main

noncomputable section
namespace GaussianFoundations.Points
open Lin.Sub Sheaf
variable {k : Type} [Field k] {ι κ X Y : Type} [Finite ι] [Finite κ] [Variety k X] [Variety k Y] {L : Lin} [World L] [Module k L.M] [Scalars k L]

namespace Height
variable {I : Type} (e : I → ℝ)

variable (L) in
def small : Null (.product fun _ : I => Core.lin L) where
  le F G := ∃ C, ∀ i, sat (term i F) ≤ sat (term i G) ∧ len (term i F) (term i G) ≤ C * e i
  of_le l := ⟨0, fun i => ⟨sat.mono ((term i).mono l), by simp [len_of_le ((term i).mono l)]⟩⟩
  trans := fun ⟨C, h⟩ ⟨D, h'⟩ => ⟨C + D, fun i => ⟨(h i).1.trans (h' i).1, by linarith [len_triangle (h i).1 (h' i).1, (h i).2, (h' i).2]⟩⟩
  le_inf := fun ⟨C, h⟩ ⟨D, h'⟩ => ⟨C + D, fun i => by
    simp only [Hom.map_inf]; exact ⟨le_inf (h i).1 (h' i).1, by linarith [len_inf_le (h i).1 (h' i).1, (h i).2, (h' i).2]⟩⟩
  map f _ _ := .imp fun _ h i => by simp only [Hom.map_map]; exact ⟨map_mono f (h i).1, (len_map_le f (h i).1).trans (h i).2⟩
  comap f _ _ := .imp fun _ h i => by simp only [Hom.map_comap]; exact ⟨comap_mono f (h i).1, (len_comap_le f (h i).1).trans (h i).2⟩

def germ (A : I → L.Sub ι) : (small L e).Quot.Sub ι := (small L e).proj (family fun i => sheaf (A i))

variable {e} {A B : I → L.Sub ι}

theorem germ_eq {F} (h : ∀ i, sheaf (A i) = term i F) : germ e A = (small L e).proj F := by simp [germ, h]

theorem germ_inf (a : ∀ i, Bdl (A i)) (b : ∀ i, Bdl (B i)) : germ e (fun i => A i ⊓ B i) = germ e A ⊓ germ e B :=
  (germ_eq fun i => by simp [sheaf_inf (a i) (b i)]).trans (Hom.map_inf ..)

theorem germ_kcomap (f : Matrix ι κ k) (a : ∀ i, Bdl (A i)) : germ e (fun i => (A i).scalarComap f) = (germ e A).scalarComap f :=
  (germ_eq fun i => by simp [sheaf_kcomap f (a i)]).trans (Hom.map_kcomap ..)

theorem germ_pow {A : I → L.Sub Unit} (a : ∀ i, Bdl (A i)) : germ e (fun i => (A i).pow ι) = (germ e A).pow ι :=
  (germ_eq fun i => by simp [sheaf_pow (a i)]).trans (Lax.map_pow ..)

theorem germ_tens {B : I → L.Sub κ} (a : ∀ i, Bdl (A i)) (b : ∀ i, Bdl (B i)) : germ e (fun i => (A i).tens (B i)) = (germ e A).tens (germ e B) :=
  (germ_eq (F := (family fun i => sheaf (A i)).tens (family fun i => sheaf (B i))) fun i => by rw [sheaf_tens (a i) (b i)]; simp [tens]).trans
    (by simp [tens, germ])

theorem germ_scalarMap_iff (f : Matrix κ ι k) (a : ∀ i, Bdl (A i)) :
    germ e (fun i => (A i).scalarMap₂ f) = (germ e A).scalarMap₂ f ↔ ∃ C, ∀ i, loss f (A i) ≤ C * e i := by
  have b i : Bdl ((A i).scalarMap₂ f) := Bdl.kmap (a i)
  have l i : len (sheaf ((A i).scalarMap₂ f)) ((sheaf (A i)).scalarMap₂ f) = loss f (A i) := by
    have := height_kexact f (sheaf (A i))
    rw [← sheaf_scalarKer, ← sheaf_inf (a i) (by in_class), height_sheaf (a i), height_sheaf (by in_class)] at this
    rw [len_of_ge (scalarMap_sheaf_le f (a i)), height_sheaf (b i), loss]; linarith
  rw [germ, germ, ← Hom.map_scalarMap, Null.proj_eq_iff]
  simp only [small, Hom.map_scalarMap, term_family, sat_sheaf (a _), sat_sheaf (b _), le_refl, true_and, l, len_of_le (scalarMap_sheaf_le f (a _))]
  exact and_iff_left ⟨0, by simp⟩

variable [Ground k] {P : I → LPoint X L} {Q : I → LPoint Y L}

def germs (h : NearExact P e) : LPoint X (small L e).Quot where
  base := germ e fun i => (P i).base
  pull E := germ e fun i => P i E
  junk b := (germ_eq (F := ⊥) fun i => by simp [(P i).junk b]).trans (by simp)
  top := by simp [germ_pow fun i => (h.bdl i).base]
  inter f E G F a b c q := by
    simp only [LPoint.inter _ f a b c q]
    rw [germ_inf (fun i => (h.bdl i).mem _) fun i => Bdl.kcomap ((h.bdl i).mem _), germ_kcomap f fun i => (h.bdl i).mem _]
  image f E F a b q := by simp only [LPoint.image _ f a b q]; exact (germ_scalarMap_iff f fun i => (h.bdl i).mem _).2 (h.loss_le f a b q)

theorem germs_flat (h : NearExact P e) (b : ∀ i, Bdl (B i)) (d : ∀ i, (P i).In (GaussianFoundations.Apart (B i))) :
    (germs h).toV.Flat ((germ e B).toSubmodule k) := by
  intro α β _ _ f E F hE hF q y hy
  have a {α : Type} [Finite α] (E : X → Submodule k (α → k)) i := (h.bdl i).mem E
  obtain ⟨C, hC⟩ := h.loss_le f hE hF q
  have key := (germ_scalarMap_iff (e := e) (kroneckerOneRight ι f) fun i => Bdl.tens (a E i) (b i)).2 ⟨Nat.card ι * C, fun i => by
    have n : Indep (P i E) (B i) := (d i).mem E
    have z : (P i E).tens (B i) ⊓ scalarKer (kroneckerOneRight ι f) = (P i E ⊓ scalarKer f).tens (B i) := by
      ext; simp only [mem_inf, mem_tens, mem_scalarComap, mem_bot, act_kroneckerOneRight, funext_iff, Prod.forall, Pi.zero_apply]; aesop
    have l := mul_le_mul (rk_le_card (B i)) (hC i) (loss_nonneg f (a E i)) (by simp)
    have := a E i
    rw [loss] at l ⊢
    rw [z, ← scalarMap_tensor n, ht_tens this (b i), ht_tens (by in_class) (b i) (by indep), ht_tens (by in_class) (b i) (by indep), ← rk_kexact f (P i E)]
    linarith⟩
  simp only [← scalarMap_tensor ((d _).mem E), ← LPoint.image _ f hE hF q, germ_tens (a _) b] at key
  obtain ⟨x, m, rfl⟩ := mem_scalarMap.1 (key.le (mem_tens.2 (mem_tensor.1 hy)))
  exact ⟨x, mem_tensor.2 (mem_tens.1 m), by simp⟩

omit [Ground k] in
theorem sheaf_tens_sup {A A' : L.Sub ι} {B B' : L.Sub κ} (a : IsSubbundlePair A' A) (b : IsSubbundlePair B' B) (h : Indep A B) (h₁ : Indep A' B) (h₂ : Indep A B')
    (h₃ : Indep A' B') : sheaf (A'.tens B ⊔ A.tens B') = sheaf (A'.tens B) ⊔ sheaf (A.tens B') := by
  obtain ⟨a', a, l⟩ := a; obtain ⟨b', b, l'⟩ := b
  have := product_inf_sheaf_sup (apart_sheaf h) (apart_sheaf h₂) (apart_sheaf h₁) h₃ a' b'
  rw [inf_eq_right.2 (sheaf_mono a l), inf_eq_right.2 (sheaf_mono b l'), sheaf_product_sheaf h a b, sheaf_product_sheaf h₁ a' b,
    sheaf_product_sheaf h₂ a b'] at this
  refine le_antisymm (this ▸ le_inf (sheaf_mono (by in_class) (sup_le ?_ ?_)) (sheaf_mono (by in_class) (sup_le_sup inf_le_left inf_le_right)))
    (sup_le (sheaf_mono (by in_class) le_sup_left) (sheaf_mono (by in_class) le_sup_right)) <;> gcongr

end Height

open GaussianFoundations.Points.Height in
theorem NearExact.of_isProd [Ground k] {I : Type*} {e : I → ℝ} {P : I → LPoint X L} {Q : I → LPoint Y L} {R : I → LPoint (X × Y) L}
    (hP : NearExact P e) (hQ : NearExact Q e) 
    (d : ∀ i (α β : Type) [Finite α] [Finite β] (E : X → Submodule k (α → k)) (F : Y → Submodule k (β → k)), Indep (P i E) (Q i F))
    (h : ∀ i, (P i).toV.IsProd (Q i).toV (R i).toV) :
    NearExact R e := .of_seq fun u => by
  replace hP := hP.comp u; replace hQ := hQ.comp u
  have ind {α β : Type} [Finite α] [Finite β] {E : X → Submodule k (α → k)} {F : Y → Submodule k (β → k)} {i} : Indep (P i E) (Q i F) := d ..
  have bP {α : Type} [Finite α] (E : X → Submodule k (α → k)) n := (hP.bdl n).mem E
  have bQ {α : Type} [Finite α] (E : Y → Submodule k (α → k)) n := (hQ.bdl n).mem E
  have bP' n := (hP.bdl n).base; have bQ' n := (hQ.bdl n).base
  have pres {L : Lin} [Module k L.M] [Linear k L] {P : LPoint X L} {Q : LPoint Y L} {R} (h : P.toV.IsProd Q.toV R) {α : Type} [Finite α]
      {E : X × Y → Submodule k (α → k)} (b : Subbundle E) (p : Points.Pres E) (x) :
      x ∈ R E ↔ x ∈ (P.base ⊓ Q.base).pow α ⊓ ((P p.E₁).tens (Q fun _ => ⊤) ⊔ (P fun _ => ⊤).tens (Q p.E₂)).scalarComap p.f := by
    simp only [h.mem_pres b p, h.base, Submodule.mem_inf, LPoint.mem_toV_base, Submodule.mem_sup, mem_tensor, LPoint.mem_toV, mem_inf, mem_pow,
      mem_scalarComap, mem_sup, mem_tens]
  obtain ⟨R', hR⟩ := VPoint.Commute.exists_prod (P := (germs hP).toV) (Q := (germs hQ).toV)
    ⟨fun _ => germs_flat hP (bQ _) fun n => ⟨(P _).base_eq ▸ ind, fun _ => ind⟩,
      fun _ => germs_flat hQ (bP _) fun n => ⟨(Q _).base_eq ▸ ind.symm, fun _ => ind.symm⟩⟩
  have bR {α : Type} [Finite α] {E : X × Y → Submodule k (α → k)} (b : Subbundle E) (n) : Bdl (R (u n) E) := by
    rw [Lin.Sub.ext (X := R _ E) (pres (h _) b b.nonempty_pres.some)]; in_class
  have key {α : Type} [Finite α] {E : X × Y → Submodule k (α → k)} (b : Subbundle E) (x) : x ∈ R' E ↔ x ∈ germ (fun n => e (u n)) fun n => R (u n) E := by
    obtain ⟨p⟩ := b.nonempty_pres
    simp only [fun i => Lin.Sub.ext (X := R i E) (pres (h i) b p), pres hR b p]
    rw [germ_inf (fun _ => by in_class) fun _ => by in_class, germ_pow fun _ => by in_class, germ_inf bP' bQ', germ_kcomap _ fun _ => by in_class]
    refine iff_of_eq (congrArg (fun A => x ∈ _ ⊓ scalarComap p.f A) ?_)
    simp only [germs, ← germ_tens (bP _) (bQ _)]
    refine ((germ_eq fun n => ?_).trans (Hom.map_sup ..)).symm
    simp only [Hom.map_sup, term_family]
    exact sheaf_tens_sup ⟨bP _ n, bP _ n, (P _).mono p.bundle₁ (.const _) (by simp)⟩ ⟨bQ _ n, bQ _ n, (Q _).mono p.bundle₂ (.const _) (by simp)⟩ ind ind ind ind
  refine ⟨fun n => ⟨(R _).base_eq ▸ bR (.const _) n, fun j => bR (.lineOf j) n⟩, hP.nonneg, fun f E F a b q => (germ_scalarMap_iff f (bR a)).1 ?_⟩
  ext x; simp [← LPoint.image _ f a b q, ← key a, ← key b, R'.image_eq f a b q]

end GaussianFoundations.Points

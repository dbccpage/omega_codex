import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HullAtDepth
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.LatticeBasis

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P ι κ : Type} [Finite ι] [Finite κ] {M Y : K.Mod ι} {Λ : ℝ}

namespace Weight

variable (w : Weight P)

variable {R : K.Sub (ι ⊕ κ)} {N : K.Sub ι} {E F : K.Sub κ}

theorem lenShare_relImage (h : GraphIso R ⊥ N F E) (i : Y ≤ sub N) (B : P → K.Mod ι) (u : Y ≲ᵤ B := by within_all) :
    w.lenShare (fun z => (sub R).relImage (B z)) ((sub R).relImage Y) = w.lenShare B Y :=
  w.congr fun z => (h.hom sub).len_relImage i (by simp) (u.within z)

theorem lenHull_relImage (h : GraphIso R ⊥ N F E) (Λ : ℝ) (i : M ≤ sub N) (B : P → K.Mod ι) (u : M ≲ᵤ B := by within_all) :
    w.lenHull Λ ((sub R).relImage M) (fun z => (sub R).relImage (B z)) = w.lenHull Λ M B := by
  have k := h.hom sub
  have e : (sub R).relPreimage ((sub R).relImage M) = M := by simp [k.relPreimage_relImage, i]
  refine (Function.Surjective.iInf_congr (fun J : {J // J ≤ M ∧ M ≲ J} => ⟨(sub R).relImage J.1, by gcongr; exact J.2.1, .relImage .rfl J.2.2⟩) ?_
    fun J => ?_).symm
  · rintro ⟨J, j, v⟩
    refine ⟨⟨(sub R).relPreimage J, by rw [← e]; gcongr, e.ge.trans_within (.relPreimage .rfl v)⟩, Subtype.ext ?_⟩
    simp [k.relImage_relPreimage, j.trans k.relImage_le, sub_within_iff.1 (k.le_relImage.trans_within v)]
  · rw [k.len_relImage i (by simp) J.2.2, w.lenShare_relImage h (J.2.1.trans i) B (u.of_within J.2.1.within)]

theorem hullAt_relImage (h : GraphIso R ⊥ N F E) (θ Λ : ℝ) (i : M ≤ sub N) (A : P → K.Sub ι) :
    w.hullAt θ Λ ((sub R).relImage M) (fun z => R.relImage (A z)) = w.hullAt θ Λ M A := by
  have k : GraphIso (sub R) ⊥ (sub N) (sub F) (sub E) := by simpa using h.hom sub
  rw [hullAt, hullAt, ← w.lenHull_relImage h Λ i _]; simp [vanish_def, k.relImage_sup (twist_le_sub.2 i)]

variable (b : Basis M E)

theorem lenShare_down (A : P → K.Sub ι) (m : P → ℝ) (Y) (v : Y ≲ M := by within) :
    w.lenShare (vanish (lat E) (fun z => b.rel.relPreimage (A z)) m) (b.down Y) = w.lenShare (vanish M A m) Y :=
  (w.lenShare_vanish_lat (by simp) (by simp) m).trans <| w.congr fun z => by simpa [vanish, sup_comm] using b.len_down_sup_ball Y (sub (A z)) (m z)

theorem hullAt_down (θ Λ : ℝ) (A : P → K.Sub ι) : w.hullAt θ Λ (lat E) (fun z => b.rel.relPreimage (A z)) = w.hullAt θ Λ M A := by
  rw [← w.hullAt_relImage b.iso θ Λ (lat_le_sub E), ← Basis.up, b.up_lat, ← w.hullAt_inf_kernel θ Λ (le_sub_span M) A, hullAt, hullAt]
  congr 2; funext z
  rw [vanish, b.iso.relImage_relPreimage, Hom.map_sup, sup_left_comm, sup_of_le_left (sub_le_twist.2 (sub_core_le M)), sup_comm, inf_comm, vanish]

theorem down_deep (A : P → K.Sub ι) (m : P → ℝ) (d : Bdd m := by fun_prop) :
    b.down (w.deep M A m) = w.deep (lat E) (fun z => b.rel.relPreimage (A z)) m := by
  refine le_antisymm ((w.le_deep_iff).2 ⟨b.down_self ▸ b.down_mono (w.deep_le ..), by simp [w.lenShare_down b A m _ (w.deep_le ..).within]⟩) ?_
  have i := w.deep_le (lat E) (fun z => b.rel.relPreimage (A z)) m
  have e := (b.down_up _).trans (inf_of_le_left (i.trans (lat_le_sub E)))
  have j := (b.up_mono i).trans_eq b.up_lat
  exact e.ge.trans (b.down_mono ((w.le_deep_iff).2 ⟨j, by rw [← w.lenShare_down b A m _ j.within, e, lenShare_lenKer]⟩))

end Weight
end RankTwoForms

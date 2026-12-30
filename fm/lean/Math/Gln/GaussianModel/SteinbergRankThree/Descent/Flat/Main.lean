import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.GenericJets.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Ultraproduct.Representatives
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Copies.Main

namespace SteinbergRankThree.Descent.Base

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass Hodge

variable {G : HaarGroup} {A E : Base G} {B C F : A.Over} {D : F.SurfaceClass}

theorem Shorter.cl {y : B.SurfaceClass} {D : E.SurfaceClass} (h : Shorter _ _ y D) (f : B.Hom C) : Shorter _ _ (f.cl y) D := fun s c => by
  simpa only [← f.cl_act, ← map_smul, ← map_sum, f.dot_cl] using h s c

theorem Shorter.proj {y : C.SurfaceClass} {D : E.SurfaceClass} (h : Shorter _ _ y D) (t : C.IsTrue y) (f : B.Hom C) : Shorter _ _ (f.proj y) D := fun s c => by
  have p : C.IsTrue (∑ g ∈ s, c g • C.act g y) := C.trueClasses.sum_mem fun g _ => C.trueClasses.smul_mem _ (t.act g)
  simp only [← f.proj_act, ← f.proj.map_smul, ← map_sum]
  grw [h s c]
  generalize ∑ g ∈ s, c g • C.act g y = x at p
  have := C.v.tower.timelike_H.index (x - f.cl (f.proj x))
  simpa [p.prim, (f.isTrue (f.isTrue_proj p)).prim, dot_comm (f.cl _) x, ← f.proj_dot x] using this

theorem Ruling.exists_flat_true (ρ : A.self.Ruling) {T : RankTwoForms.Surf F.k} (c : ρ.surf.IsChange T F.incl.emb) (d : F.IsTrue D)
    (h : Imitated (K := ρ.ground) (F := ⟨F.k, T⟩) ⟨F.incl.emb, c⟩ ((ρ.same F.incl c).cl D).2) :
    ∃ (N : A.Over) (y : N.SurfaceClass), FlatExt N.base ∧ N.IsTrue y ∧ y ≠ 0 ∧ Shorter _ _ y D := by
  obtain ⟨I⟩ := ρ.imitates c d h
  obtain ⟨t⟩ := Flow.nonempty_twist (A := A) ρ.flow I.𝓕
  obtain ⟨Z, S, s, z, ⟨Y, y, e⟩, lt, rat, meets, spread⟩ := I.exists_spread t (ρ.rawHull_le c) d
  obtain ⟨D', d', short, same⟩ := t.exists_class d
  obtain ⟨fin, same⟩ := same Y Z y e (by rwa [← e, t.terms.rk_eq y] at lt) rat
  obtain ⟨N, E, l, r, ξ, flat, ne⟩ := t.exists_flat_class fin (fun n => (z n).1) e s (fun n => (z n).2) spread d' (same ▸ meets)
  refine ⟨N, _, flat, l.isTrue_proj (r.isTrue d'), fun z => ne ?_, (short.cl r).proj (r.isTrue d') l⟩
  rw [dot_comm, ← l.proj_dot]; erw [z]; simp

end SteinbergRankThree.Descent.Base

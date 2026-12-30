import Gln.GaussianModel.RankTwo.Multipliers.Balls.Centre
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.Rulings
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Axioms

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Surf SubsystemClass

variable {K L : Ground}

def Member.index (m : Member) : ℕ := ⌊m.scale 0 - 1⌋₊

def Member.ofIndex (n : ℕ) : Member := .of (n + 1) 1

@[simp] theorem Member.index_ofIndex (n) : (ofIndex n).index = n := by rw [index, ofIndex, of_zero (by positivity)]; simp

structure Origin₃ (K : Ground) where
  ground : Ground
  hom : ground.Hom K
  axioms : SteinbergRankThree.Descent.Tower.Axioms ground

namespace Origin₃
variable (O : Origin₃ K)

abbrev map (f : K.Hom L) : Origin₃ L := { O with hom := f.comp O.hom }

def member (m : Member) : (Fun K.k).Sub Unit := Fun.map O.hom.emb (O.axioms.member m.index)

def prod (s : Multiset Member) : Sys (Fun K.k) := (s.map fun m => sys ⊤ (O.member m)).prod

theorem prod_zero : O.prod 0 = 1 := rfl
theorem prod_cons (m s) : O.prod (m ::ₘ s) = sys ⊤ (O.member m) * O.prod s := by simp [prod]
theorem prod_singleton (m) : O.prod {m} = sys ⊤ (O.member m) := by simp [prod]
theorem prod_add (s t) : O.prod (s + t) = O.prod s * O.prod t := by simp [prod]
theorem size_prod (s) : (O.prod s).size = 1 := by induction s using Multiset.induction <;> simp [prod_zero, prod_cons, *]
theorem member_map (f : K.Hom L) (m) : (O.map f).member m = Fun.map f.emb (O.member m) := by simp only [member, Ground.Hom.comp_emb, Balls.map_comp]; rfl

theorem prod_map (f : K.Hom L) (s) : (O.map f).prod s = (Fun.map f.emb).sysMap (O.prod s) := by
  induction s using Multiset.induction <;> simp [prod_zero, prod_cons, member_map, *]

theorem subsheaf_member (m) : K.S.V.Subsheaf (O.member m) := by
  obtain ⟨e, h⟩ := O.hom.change
  obtain ⟨f, b⟩ := O.axioms.subsheaf m.index
  rw [show O.member m = e.toPartialFieldEmb (O.axioms.member m.index) by rw [h]; rfl]
  exact ⟨e.field f, fun i => (e.bdl i f).2 (b i)⟩

theorem rk_member_lt (m) : rk (O.member m) < 1 := by
  rw [member, Emb.rk_eq]
  exact lt_of_not_ge fun h => O.axioms.ne_top m.index (eq_of_le_of_rk_le le_top (by simpa using h))

theorem fixed_member (m) : K.S.Fixed (sys ⊤ (O.member m)) :=
  fixed_sys.2 ⟨Class.top _, (O.subsheaf_member m).1, by simpa [exc] using O.rk_member_lt m, by simpa using O.subsheaf_member m⟩

theorem fixed_prod (s) : K.S.Fixed (O.prod s) := by
  induction s using Multiset.induction with
  | empty => exact .one
  | cons m s h => rw [prod_cons]; exact (O.fixed_member m).mul h

theorem field_le_of_members {F : SubField (Fun K.k)} (c : K.S.V.const ≤ F) (m : ∀ m, F (O.member m)) : K.S.V.field ≤ F := by
  obtain ⟨e, q⟩ := O.hom.change
  have := O.axioms.generate (F := F.preimage (Fun.map O.hom.emb)) (fun _ _ X x => c (by simpa [q] using e.const x)) fun n => by
    have := m (.ofIndex n)
    rwa [member, Member.index_ofIndex] at this
  refine e.generate c ?_
  intro ι _ X x
  rw [q]; exact this x

theorem exists_share_pos (z : Centre K L) : ∃ m, 0 < (z.vanishing (O.prod {m})).share := by
  by_contra! h
  obtain ⟨e, q⟩ := z.change
  have le : K.S.V.field ≤ L.S.V.const.preimage (Fun.map z.emb) := O.field_le_of_members (fun _ _ X x => by have := e.const x; rwa [q] at this) fun m => by
    have x := z.over_vanishing (O.fixed_prod {m}).isOver
    have h := (h m).antisymm (share_nonneg _)
    have f := (O.subsheaf_member m).1
    rw [prod_singleton, z.vanishing_sys (Class.top _) f, top_inf_eq] at x h
    obtain ⟨c, l, n, a, p⟩ := over_subsystemClassMk.1 x
    rw [share_subsys, div_eq_zero_iff, or_iff_left p.ne', excess_eq_zero₂] at h
    rwa [eq_of_le_of_rk_le h (by rw [Emb.rk_eq, Emb.rk_eq, z.value.rk_eq f])] at c
  obtain ⟨X, x, near⟩ := (nef_rulings K.S zero_le_one).exists_near one_pos
  have o := Sys.over_sys.1 (Balls.over_map z.toHom x.isOver)
  have := (cls_const (S := L.S) (X := (Fun.map z.emb).sysMap X) (Sys.over_sys.2 ⟨o.1, le x.isOver.kernel, o.2.2⟩)).2
  rw [Balls.cls_map _ x] at this
  have : (K.S.cls X).1 = 0 := congr($(this).1)
  simpa [this] using (norm_fst_le _).trans_lt near

end Origin₃
end RankTwoForms

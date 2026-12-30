import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.LiftLength

set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Language GenericFibreTheory.Rational
open FormsAsCovers.Summit.Far.Lift (Support Frac numbers huge charge huge_pos)
open Language.Thick (coh)
open Transport.Frame (irreg)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} [NeZero r]
  {𝔸 : Axes 𝒜 r} {A : Rich 𝔸} (D : Support A) {C C' : Type*} [Category C] [Preadditive C] [Category C'] [Preadditive C'] {M N : GrMod 𝒜 C}

abbrev low : G := (r + 1) • D.h

abbrev high : G := (numbers r).b • D.h

def Inverts (M : GrMod 𝒜 C) : Prop := ∀ c ∈ D.charts, IsIso (M.act (low D - c.u.g) (low D) c.u.x)

open Classical in
def fraction (M : GrMod 𝒜 C) (f : Frac A) : M.obj (low D) ⟶ M.obj (low D) :=
  if h : f.1 ∈ D.charts ∧ Inverts D M then @inv _ _ _ _ _ (h.2 _ h.1) ≫ M.act _ _ (f.1.s f.2).x else 0

structure Pencil (X : Ops (Far.Lift.Sym A) C) (M : GrMod 𝒜 C) where
  fst : X.obj ⟶ M.obj (low D)
  snd : X.obj ⟶ M.obj (high D)
  inl : M.obj (low D) ⟶ X.obj
  inr : M.obj (high D) ⟶ X.obj
  inl_fst : inl ≫ fst = 𝟙 _
  inl_snd : inl ≫ snd = 0
  inr_fst : inr ≫ fst = 0
  inr_snd : inr ≫ snd = 𝟙 _
  inverts : Inverts D M
  row : X.e .row = snd ≫ inr
  sec (x : B) : X.e (.sec x) = fst ≫ M.act _ _ x ≫ inr
  frac (f : Frac A) : X.e (.frac f) = fst ≫ fraction D M f ≫ inl

attribute [reassoc (attr := simp)] Pencil.inl_fst Pencil.inl_snd Pencil.inr_fst Pencil.inr_snd

variable {D} {f : Frac A}

@[reassoc] theorem Inverts.fraction (h : Inverts D M) (m : f.1 ∈ D.charts) : M.act (low D - f.1.u.g) _ f.1.u.x ≫ fraction D M f = M.act _ _ (f.1.s f.2).x := by
  have := h _ m
  simp [Lift.fraction, h, m]

theorem fraction_zero (m : f.1 ∉ D.charts) (M : GrMod 𝒜 C) : fraction D M f = 0 := by simp [fraction, m]

theorem Inverts.map (h : Inverts D M) (F : C ⥤ C') [F.Additive] : Inverts D (M.map F) := fun c m => have := h c m; F.map_isIso (M.act (low D - c.u.g) (low D) c.u.x)

@[reassoc] theorem Inverts.natural (h : Inverts D M) (k : Inverts D N) (u : M ⟶ N) : Lift.fraction D M f ≫ u.app _ = u.app _ ≫ Lift.fraction D N f := by
  by_cases m : f.1 ∈ D.charts; swap; simp [fraction_zero m]
  have := h _ m
  rw [← cancel_epi (M.act (low D - f.1.u.g) _ f.1.u.x), h.fraction_assoc m, u.comm, u.comm_assoc, k.fraction m]

variable (D) in
abbrev ops (b : BinaryBicone (M.obj (low D)) (M.obj (high D))) : Ops (Far.Lift.Sym A) C :=
  ⟨b.pt, fun | .row => b.snd ≫ b.inr | .sec x => b.fst ≫ M.act _ _ x ≫ b.inr | .frac f => b.fst ≫ fraction D M f ≫ b.inl⟩

abbrev Inverts.pencil (h : Inverts D M) (b : BinaryBicone (M.obj (low D)) (M.obj (high D))) : Pencil D (ops D b) M :=
  ⟨b.fst, b.snd, b.inl, b.inr, b.inl_fst, b.inl_snd, b.inr_fst, b.inr_snd, h, rfl, fun _ => rfl, fun _ => rfl⟩

namespace Pencil

section

variable {X Y : Ops (Far.Lift.Sym A) C} (p : Pencil D X M) (q : Pencil D Y N)

def IsTotal : Prop := p.fst ≫ p.inl + p.snd ≫ p.inr = 𝟙 _

set_option backward.isDefEq.respectTransparency false in
def map (F : C ⥤ C') [F.Additive] : Pencil D ⟨F.obj X.obj, fun s => F.map (X.e s)⟩ (M.map F) :=
  have e (f) : F.map (fraction D M f) = fraction D (M.map F) f := by
    by_cases m : f.1 ∈ D.charts; swap; simp [fraction_zero m]
    have := p.inverts.map F _ m
    rw [← cancel_epi ((M.map F).act (low D - f.1.u.g) _ f.1.u.x), (p.inverts.map F).fraction m]
    exact (F.map_comp ..).symm.trans (F.congr_map (p.inverts.fraction m))
  ⟨F.map p.fst, F.map p.snd, F.map p.inl, F.map p.inr, by rw [← F.map_comp, p.inl_fst]; exact F.map_id _, by simp [← F.map_comp], by simp [← F.map_comp],
    by rw [← F.map_comp, p.inr_snd]; exact F.map_id _, p.inverts.map F, (F.congr_map p.row).trans (F.map_comp ..), fun _ => by simp [p.sec], fun _ => by simp [p.frac, e]⟩

theorem IsTotal.map {p : Pencil D X M} (h : p.IsTotal) (F : C ⥤ C') [F.Additive] : (p.map F).IsTotal := by simpa using! F.congr_map h

def hom (u : M ⟶ N) : X ⟶ Y := ⟨p.fst ≫ u.app _ ≫ q.inl + p.snd ≫ u.app _ ≫ q.inr, by
  rintro (_ | x | f)
  · rw [p.row, q.row]; simp
  · simp only [p.sec, q.sec, Preadditive.comp_add, Preadditive.add_comp, Category.assoc, inr_fst_assoc, inr_snd_assoc, inl_fst_assoc, zero_comp, comp_zero, u.comm_assoc]
    exact add_comm ..
  simp [p.frac, q.frac, p.inverts.natural_assoc q.inverts u]⟩

theorem hom_comp {Z} {O : GrMod 𝒜 C} (s : Pencil D Z O) (u : M ⟶ N) (v : N ⟶ O) : p.hom q u ≫ q.hom s v = p.hom s (u ≫ v) := Ops.hom_ext (by simp [hom]; try abel)

end

set_option backward.isDefEq.respectTransparency false

variable {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {X : Ops (Far.Lift.Sym A) (Spaces R)} {M Z : GrMod 𝒜 (Spaces R)} (p : Pencil D X M) {t : 𝔸.Mod R → ℝ} {F : 𝔸.Mod R} {e : ℝ}
  (h : D.IsTest t) (has : D.Has F) (reg : ∀ n ∈ Finset.Icc 1 (numbers r).N, irreg F (n • D.h) ≤ e)
include p h has reg

theorem abs_le (v : M ⟶ coh 0 F) (l : ∀ a ∈ [low D, high D], isoError (v.app a) ≤ e) : |D.length t X - ((charge D.h F).re + t F)| ≤ huge r * e := by
  have : Epi p.fst := epi_of_epi_fac p.inl_fst
  have : Epi p.snd := epi_of_epi_fac p.inr_snd
  have key {a} (m : a ∈ [low D, high D]) (π : X.obj ⟶ M.obj a) [Epi π] : len (cokernel (π ≫ v.app a)) ≤ e := by
    have := l a m
    rw [isoError_eq] at this
    linarith [len_cokernel (π ≫ v.app a), rank_epi_comp π (v.app a), rank_le_src (v.app a)]
  refine Support.Near.abs_le ⟨p.fst ≫ v.app _, p.snd ≫ v.app _, has, reg, by simp [p.row], fun x => by simp [p.sec, v.comm], fun f m => ?_, ⟨key (by simp) _, key (by simp) _⟩, ?_⟩ h
  · have := p.inverts _ m
    have k : fraction D M f ≫ M.act _ (low D + f.1.u.g) f.1.u.x = M.act _ _ (f.1.s f.2).x := by
      rw [← cancel_epi (M.act (low D - f.1.u.g) _ f.1.u.x), p.inverts.fraction_assoc m, M.act_comp (by simpa [f.1.deg] using (f.1.s f.2).mem), M.act_comp (by simpa using f.1.u.mem)]
      exact congrArg _ (Subring.mem_center_iff.1 (f.1.s f.2).cen.2 _)
    simp only [p.frac, Category.assoc, p.inl_fst_assoc, ← v.comm, reassoc_of% k]
  have := l (high D) (by simp)
  rw [isoError_eq] at this
  rw [p.row, rank_epi_comp, rank_epi_comp]
  linarith [rank_le_src p.inr, rank_le_tgt (v.app (high D))]

theorem length_le (total : p.IsTotal) (i : Inverts D Z) (u : Z ⟶ M) (v : Z ⟶ coh 0 F) (l : ∀ a ∈ [low D, high D], isoError (u.app a) ≤ e ∧ isoError (v.app a) ≤ e) :
    D.length t X ≤ (charge D.h F).re + t F + 3 * huge r * e := by
  let q := i.pencil (BinaryBiproduct.bicone ..)
  let π := (cokernel.π (q.hom p u)).f
  have zero : (q.hom p u).f ≫ π = 0 := congr($(cokernel.condition (q.hom p u)).f)
  have : Epi π := (Ops.forget _ _).map_epi (cokernel.π _)
  have key {a} (m : a ∈ [low D, high D]) (x : X.obj ⟶ M.obj a) (y) (z : u.app a ≫ y ≫ π = 0) : rank (x ≫ y ≫ π) ≤ e := by
    have k := (l a m).1
    have s := rank_sylvester (u.app a) (y ≫ π)
    rw [isoError_eq] at k; rw [z, RamanujanBound.rank_zero] at s
    linarith [rank_comp_le_right x (y ≫ π), rank_le_src (u.app a)]
  have small : len (cokernel (q.hom p u)).obj ≤ e + e := by
    rw [← rank_of_epi π, show π = p.fst ≫ p.inl ≫ π + p.snd ≫ p.inr ≫ π by simpa using (total.symm =≫ π)]
    exact (RamanujanBound.rank_add_le ..).trans (add_le_add (key (by simp) _ _ (by simpa [hom] using q.inl ≫= zero)) (key (by simp) _ _ (by simpa [hom] using q.inr ≫= zero)))
  have := huge_pos (r := r)
  grw [h.isSylvester.le_add (q.hom p u), h.length_le (cokernel _), small]
  linarith [le_of_abs_le (q.abs_le h has reg v fun a m => (l a m).2)]

end Pencil

end FormsAsCovers.Summit.Prime.Lift

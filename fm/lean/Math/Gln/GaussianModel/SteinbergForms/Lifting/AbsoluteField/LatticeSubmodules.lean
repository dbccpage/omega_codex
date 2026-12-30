import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.LatticeNumber

noncomputable section

namespace SteinbergForms.Lifting.Field
open Filter Topology Finset CategoryTheory Limits RamanujanBound Degrees Nets IntegralOperators
open GaussianFoundations (Lin Tensor rk exc)
open RankTwoForms (ValuedField)

variable {B J R : Type} [Ring B] [Algebra ℚ B] [Ring R] {A : Degrees B J} {C : Type} [SmallCategory C] [Abelian C] {σ : J → Type} [∀ a, Fintype (σ a)]
  {ρ : Action A σ R} {E : Coef R C} {e f g : J → R} {a b : J} {s : B} {Y : C}

attribute [local simp] Preadditive.sum_comp Preadditive.comp_sum

namespace Action

section
variable [SemiLength C] {N : A.Mod C} (p : ρ.Presents E N) {z w : R}

theorem Presents.rank_out (u : N.obj a ⟶ Y) (h : ∀ x, E.hom z ≫ p.π a x ≫ u = 0) (k : ∀ x, E.hom w ≫ p.π a x ≫ u = p.π a x ≫ u) (e : w * z = z) :
    rank u ≤ Fintype.card (σ a) * (E.rk w - E.rk z) := by
  rw [← Category.id_comp u, ← p.sum, ← nsmul_eq_mul]
  refine (rank_sum_le ..).trans (sum_le_card_nsmul _ _ _ fun x _ => ?_)
  have := rank_frobenius (E.hom z) (E.hom w) (p.π a x ≫ u)
  rw [k, h, E.hom_comp, e, rank_zero] at this
  grw [Category.id_comp, rank_comp_le_right, Coef.rk, Coef.rk]; linarith

theorem Presents.rank_in (u : Y ⟶ N.obj a) (h : ∀ x, u ≫ p.ι a x ≫ E.hom z = 0) (e : z * w = z) :
    rank (∑ x, u ≫ p.ι a x ≫ E.hom w ≫ p.π a x) ≤ Fintype.card (σ a) * (E.rk w - E.rk z) := by
  rw [← nsmul_eq_mul]
  refine (rank_sum_le ..).trans (sum_le_card_nsmul _ _ _ fun x _ => ?_)
  have := rank_frobenius (u ≫ p.ι a x) (E.hom w) (E.hom z)
  have l := rank_comp_le_left (u ≫ p.ι a x ≫ E.hom w) (p.π a x)
  simp only [Category.assoc, E.hom_comp, e, h, rank_zero, Coef.rk] at this l ⊢; linarith

end

variable (ρ e) in
structure Cuts : Prop where
  idem (a : J) : e a * e a = e a
  stable {a b : J} {s : B} : s ∈ A.hom a b → ∀ x y, e b * (ρ.act a b x y s * e a) = ρ.act a b x y s * e a

open Classical in
variable (ρ e) in
def restrict : Action A σ R := if h : ρ.Cuts e then ⟨fun a b x y => (AddMonoidHom.mulRight (e a)).comp (ρ.act a b x y), fun m n x z => by
  simp [← ρ.act_mul m n, sum_mul, mul_assoc, h.stable n]⟩ else ρ

namespace Cuts
variable (h : ρ.Cuts e) (k : ρ.Cuts f)
include h

theorem act (x y) : (ρ.restrict e).act a b x y s = ρ.act a b x y s * e a := by simp [restrict, h]

@[reassoc] theorem ι_hom {N} (p : (ρ.restrict e).Presents E N) (x) : p.ι a x ≫ E.hom (e a) = p.ι a x :=
  p.ext' (by simp [p.π_ι, p.π_ι_assoc, E.hom_comp, h.act, h.stable (A.one_mem a)])

@[reassoc] theorem hom_π {N} (p : (ρ.restrict e).Presents E N) (x) : E.hom (e a) ≫ p.π a x = p.π a x :=
  p.ext (by simp [p.π_ι, E.hom_comp, h.act, mul_assoc, h.idem])

include k

theorem exists_hom {u : E.obj ⟶ E.obj} (c : ∀ a b x y s, u ≫ E.hom (ρ.act a b x y s) = E.hom (ρ.act a b x y s) ≫ u)
    (l : ∀ a, E.hom (e a) ≫ u ≫ E.hom (f a) = E.hom (e a) ≫ u) : ∃ v : (ρ.restrict e).on E ⟶ (ρ.restrict f).on E,
      (∀ a x, v.app a ≫ (frame _ E).ι a x = (frame _ E).ι a x ≫ u) ∧ ∀ a x, (frame _ E).π a x ≫ v.app a = E.hom (e a) ≫ u ≫ (frame _ E).π a x := by
  refine ((frame _ E).exists_hom (frame _ E) u fun a b s m x z => ?_).imp fun v i => ⟨i, fun a x => (frame _ E).ext fun y => ?_⟩
  · rw [h.act, ← ρ.mul_one m, sum_mul, map_sum, Preadditive.sum_comp]
    refine sum_congr rfl fun y _ => ?_
    rw [h.act, k.act, mul_assoc, ← h.stable (A.one_mem a)]; simp [← E.hom_comp, reassoc_of% l, c]
  simp [i, Presents.π_ι, Presents.π_ι_assoc, h.act, k.act, ← E.hom_comp, reassoc_of% l, c]

variable (E) (l : ∀ a, f a * e a = e a)
include l

theorem exists_incl : ∃ v : (ρ.restrict e).on E ⟶ (ρ.restrict f).on E,
    (∀ a x, v.app a ≫ (frame _ E).ι a x = (frame _ E).ι a x) ∧ ∀ a x, (frame _ E).π a x ≫ v.app a = E.hom (e a) ≫ (frame _ E).π a x := by
  simpa using h.exists_hom k (u := 𝟙 E.obj) (by simp) (by simp [E.hom_comp, l])

def incl : (ρ.restrict e).on E ⟶ (ρ.restrict f).on E := (h.exists_incl E k l).choose

@[reassoc (attr := simp)] theorem incl_ι (a x) : (h.incl E k l).app a ≫ (frame _ E).ι a x = (frame _ E).ι a x := (h.exists_incl E k l).choose_spec.1 a x
@[reassoc] theorem π_incl (a x) : (frame _ E).π a x ≫ (h.incl E k l).app a = E.hom (e a) ≫ (frame _ E).π a x := (h.exists_incl E k l).choose_spec.2 a x

instance : Mono ((h.incl E k l).app a) := ⟨fun _ _ e => (frame _ E).ext fun x => by simpa using e =≫ (frame _ E).ι a x⟩
instance : Mono (h.incl E k l) := Mod.mono_of_app _ inferInstance

theorem ranks_congr [SemiLength C] (m : ∀ a, e a * f a = f a) : ((ρ.restrict e).on E).ranks = ((ρ.restrict f).on E).ranks :=
  Mod.ranks_congr ⟨h.incl E k l, k.incl E h m, Mod.hom_ext fun _ => (frame _ E).ext (by simp), Mod.hom_ext fun _ => (frame _ E).ext (by simp)⟩

end Cuts
end Action

variable {K : Lin} [Tensor K] [ValuedField K] {X Z : K.Sub Unit}

namespace IntegralOperators

def proj (X : K.Sub Unit) : IntegralOperators K := (exists_proj X).choose
@[simp] theorem proj_idem : proj X * proj X = proj X := (exists_proj X).choose_spec.1
@[simp] theorem range_proj : (val (proj X)).range = X := (exists_proj X).choose_spec.2
theorem range_mul (a b : IntegralOperators K) : (val (a * b)).range = (val a).image (val b).range := SteinbergRankThree.Bop.range_mul ..
theorem proj_mul (l : X ≤ Z) : proj Z * proj X = proj X := (mul_eq_right proj_idem).2 (by simpa)

theorem rk_compl_mul : (generic K).rk ((1 - proj X) * proj Z) = exc Z X := by
  have : (val (1 - proj X)).ker = (val (proj X)).range := Lin.Sub.ext fun x => by
    rw [mem_range]; simpa [sub_eq_zero] using ⟨fun e => ⟨x, e.symm⟩, fun ⟨y, e⟩ => e ▸ congr(val $(proj_idem (X := X)) y).symm⟩
  rw [rk_generic, range_mul, Lin.Map.rk_image, this, range_proj, range_proj]

end IntegralOperators

namespace Action
variable {ρ : Action A σ (IntegralOperators K)} {P Q : J → K.Sub Unit}

variable (ρ P) in
def Stable : Prop := ∀ ⦃a b s⦄, s ∈ A.hom a b → ∀ x y, (val (ρ.act a b x y s)).image (P a) ≤ P b

variable (ρ P) in
abbrev part : Action A σ (IntegralOperators K) := ρ.restrict fun a => proj (P a)

namespace Stable

theorem top : ρ.Stable ⊤ := fun _ _ _ _ _ _ => le_top
theorem bot : ρ.Stable ⊥ := fun _ _ _ _ _ _ => by simp

variable (h : ρ.Stable P) (k : ρ.Stable Q)
include h

theorem cuts_of {e : J → IntegralOperators K} (i : ∀ a, e a * e a = e a) (r : ∀ a, (val (e a)).range = P a) : ρ.Cuts e :=
  ⟨i, fun m x y => (mul_eq_right (i _)).2 (by rw [range_mul, r, r]; exact h m x y)⟩

theorem cuts : ρ.Cuts fun a => proj (P a) := h.cuts_of (by simp) (by simp)

include k
theorem inf : ρ.Stable (P ⊓ Q) := fun _ _ _ m x y => le_inf ((Lin.Map.image_mono _ inf_le_left).trans (h m x y)) ((Lin.Map.image_mono _ inf_le_right).trans (k m x y))
theorem sup : ρ.Stable (P ⊔ Q) := fun _ _ _ m x y => (Lin.Map.image_sup ..).trans_le (sup_le_sup (h m x y) (k m x y))

variable (E : Coef (IntegralOperators K) C)

abbrev incl (l : P ≤ Q) : (ρ.part P).on E ⟶ (ρ.part Q).on E := h.cuts.incl E k.cuts fun a => proj_mul (l a)

def split : (ρ.part (P ⊓ Q)).on E ⟶ (ρ.part P).on E ⊞ (ρ.part Q).on E := biprod.lift ((h.inf k).incl h E inf_le_left) (-(h.inf k).incl k E inf_le_right)
def join : (ρ.part P).on E ⊞ (ρ.part Q).on E ⟶ (ρ.part (P ⊔ Q)).on E := biprod.desc (h.incl (h.sup k) E le_sup_left) (k.incl (h.sup k) E le_sup_right)

instance : Mono (h.split k E) := mono_of_mono_fac (biprod.lift_fst ..)

theorem split_join : h.split k E ≫ h.join k E = 0 := by rw [split, join, biprod.lift_desc]; exact Mod.hom_ext fun _ => (frame _ E).ext (by simp)

variable [SemiLength C]

theorem rank_incl (l : P ≤ Q) (a) : len (((ρ.part Q).on E).obj a) - rank ((h.incl k E l).app a) ≤ Fintype.card (σ a) * (E.rk (proj (Q a)) - E.rk (proj (P a))) := by
  rw [← len_cokernel, ← rank_of_epi (cokernel.π _)]
  exact (frame _ E).rank_out _ (fun x => by rw [← h.cuts.π_incl_assoc E k.cuts fun a => proj_mul (l a)]; simp) (fun _ => k.cuts.hom_π_assoc ..) (proj_mul (l a))

theorem rank_join (a) : len (((ρ.part (P ⊔ Q)).on E).obj a) - rank ((h.join k E).app a) ≤
    Fintype.card (σ a) * (E.rk ((1 - proj (P a)) * proj ((P ⊔ Q) a)) - E.rk ((1 - proj (P a)) * proj (Q a))) := by
  have z {T} (t : ρ.Stable T) (l : T ≤ P ⊔ Q) {v} (e : v ≫ h.join k E = t.incl (h.sup k) E l) x :
      E.hom (proj (T a)) ≫ (frame _ E).π a x ≫ cokernel.π ((h.join k E).app a) = 0 := by
    rw [← t.cuts.π_incl_assoc E (h.sup k).cuts fun a => proj_mul (l a)]; simp [← e]
  have u := z h le_sup_left (biprod.inl_desc ..)
  rw [← len_cokernel, ← rank_of_epi (cokernel.π _)]
  exact (frame _ E).rank_out _ (by simp [← E.hom_comp, u, z k le_sup_right (biprod.inr_desc ..)])
    (fun _ => by simp [-Pi.sup_apply, ← E.hom_comp, u, (h.sup k).cuts.hom_π_assoc])
    (by simp [sub_mul, mul_sub, mul_assoc, proj_mul, ← mul_assoc (proj _) (proj (P a))])

theorem rank_split (a) : len (((ρ.part P).on E ⊞ (ρ.part Q).on E).obj a) - rank ((h.join k E).app a) - len (((ρ.part (P ⊓ Q)).on E).obj a) ≤
    Fintype.card (σ a) * (E.rk ((1 - proj ((P ⊓ Q) a)) * proj (P a)) - E.rk ((1 - proj (Q a)) * proj (P a))) := by
  obtain ⟨T, u, v, e, r⟩ : ∃ (T : C) (u : T ⟶ ((ρ.part P).on E).obj a) (v : T ⟶ ((ρ.part Q).on E).obj a),
      (∀ x, u ≫ (frame _ E).ι a x = -v ≫ (frame _ E).ι a x) ∧ rank u = len (kernel ((h.join k E).app a)) := by
    obtain ⟨T, i, _, z, e⟩ : ∃ (T : C) (i : T ⟶ _), Mono i ∧ i ≫ (h.join k E).app a = 0 ∧ len T = len (kernel ((h.join k E).app a)) :=
      ⟨_, kernel.ι _, inferInstance, kernel.condition _, rfl⟩
    have w x := z =≫ (frame _ E).ι a x
    simp [join, biprod.desc_eq] at w
    refine ⟨T, i ≫ (biprod.fst : _ ⟶ (ρ.part P).on E).app a, i ≫ (biprod.snd : _ ⟶ (ρ.part Q).on E).app a, by simpa [eq_neg_iff_add_eq_zero], e ▸ @rank_of_mono _ _ _ _ _ _ _ ?_⟩
    refine Preadditive.mono_of_cancel_zero _ fun t p => zero_of_comp_mono i ?_
    have q : t ≫ i ≫ (biprod.snd : _ ⟶ (ρ.part Q).on E).app a = 0 := (frame _ E).ext fun x => by simpa [reassoc_of% p] using t ≫= w x
    simpa [reassoc_of% p, reassoc_of% q, -biprod.total] using (t ≫= i ≫= congr($(biprod.total (X := (ρ.part P).on E) (Y := (ρ.part Q).on E)).app a)).symm
  have p x : u ≫ (frame _ E).ι a x ≫ E.hom (proj (Q a)) = u ≫ (frame _ E).ι a x := by simp [reassoc_of% e, e, k.cuts.ι_hom]
  have le := (frame _ E).rank_in (z := (1 - proj (Q a)) * proj (P a)) (w := (1 - proj ((P ⊓ Q) a)) * proj (P a)) u (by simp [← E.hom_comp, h.cuts.ι_hom, h.cuts.ι_hom_assoc, p])
    (by simp [sub_mul, mul_sub, mul_assoc, proj_mul, ← mul_assoc (proj _) (proj (P a ⊓ Q a))])
  have sum : u = ∑ x, u ≫ (frame _ E).ι a x ≫ E.hom ((1 - proj ((P ⊓ Q) a)) * proj (P a)) ≫ (frame _ E).π a x +
      (∑ x, u ≫ (frame _ E).ι a x ≫ (frame _ E).π a x) ≫ ((h.inf k).incl h E inf_le_left).app a := by
    simp [-Pi.inf_apply, Cuts.π_incl, ← E.hom_comp, h.cuts.ι_hom_assoc, Presents.sum, ← Preadditive.comp_sum _ u, Presents.total, -Preadditive.comp_sum]
  have := (congrArg rank sum).trans_le ((rank_add_le ..).trans (add_le_add le (rank_comp_le_mid ..)))
  rw [r, len_kernel] at this; linarith

end Stable
end Action
end SteinbergForms.Lifting.Field

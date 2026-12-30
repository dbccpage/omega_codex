import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.Formal.StarIsomorphism

noncomputable section
namespace SteinbergForms.Twigs
open GaussianFoundations GaussianFoundations.Galois Maass Set Equiv
open GaussianFoundations.Laurent (Op)

variable {K : Lin} [Tensor K] {G : DimGroup} {ι : Type} [Fintype ι] [DecidableEq ι] {B : Base K G ι} {X Y E : Gen K} {L M N : Gen K × Gen K}
  {a f f' : Op K} {u u' : (Op K)ˣ} {v w : ι → Width} {U : Set Site} {g : Perm Site}

set_option linter.unusedSectionVars false

def support (L : Gen K × Gen K) : Set Site := L.1.sites ∪ L.2.sites

def pair : Gen K →* Gen K × Gen K := .inr ..

theorem countable_support (L : Gen K × Gen K) : (support L).Countable := L.1.countable.union L.2.countable
@[simp] theorem support_mul : support (L * M) = support L ∪ support M := union_union_union_comm ..
@[simp] theorem support_pair : support (pair X) = X.sites := empty_union _
@[simp] theorem support_smul : support (g • L) = g '' support L := (image_union ..).symm
theorem smul_pair : g • pair X = pair (g • X) := Prod.ext (smul_one g) rfl
theorem smul_of_support (h : ∀ s ∈ support L, g s = s) : g • L = L := Prod.ext (Gen.smul_eq fun s m => h s (.inl m)) (Gen.smul_eq fun s m => h s (.inr m))

namespace Base
variable (B)

def Sec (L : Gen K × Gen K) (E : Gen K) (a : Op K) : Prop := ∀ ν ∈ L.1.ops, ν * a ∈ B.cl (L.2 * E).ops

def Maps (L M : Gen K × Gen K) (f : Op K) : Prop :=
  ∀ E w, B.Pos E w → Disjoint (support L ∪ support M) E.sites → On E.sitesᶜ f.graph → ∀ a, B.Sec L E a → B.Sec M E (f * a)

def IsIso (L M : Gen K × Gen K) (u : (Op K)ˣ) : Prop := B.Maps L M u ∧ B.Maps M L u⁻¹.1

structure Valid (L : Gen K × Gen K) (w : ι → Width) : Prop where
  pos : ∃ v, B.Pos L.2 v
  out : ∃ C X v u, B.Pos C v ∧ B.Pos X (w + v) ∧ Disjoint (support L) C.sites ∧ B.IsIso (pair X) (L * pair C) u

variable {B}

theorem sec_pair : B.Sec (pair X) E a ↔ a ∈ B.cl (X * E).ops := by simp [Sec, pair]

theorem sec_smul (g : Perm Site) : B.Sec (g • L) (g • E) (g • a) ↔ B.Sec L E a :=
  forall_mem_image.trans (by simp only [Prod.smul_snd, ← smul_mul', smul_mem_cl]; rfl)

theorem sec_mul (d : Disjoint (support L) (support N)) : B.Sec (L * N) E a ↔ ∀ ν ∈ N.1.ops, B.Sec L (N.2 * E) (ν * a) := by
  simp only [Sec, Prod.fst_mul, Prod.snd_mul, Gen.ops_mul (d.mono subset_union_left subset_union_left), ← image2_mul, forall_mem_image2, mul_assoc]; exact forall₂_comm

namespace Maps

theorem of_fresh (c : U.Countable) (h : ∀ E w, B.Pos E w → Disjoint (support L ∪ support M ∪ U) E.sites → On E.sitesᶜ f.graph → ∀ a, B.Sec L E a → B.Sec M E (f * a)) :
    B.Maps L M f := fun E w p d o a m => by
  obtain ⟨W, l, cw, o⟩ := On.exists_countable o
  obtain ⟨g, e, j⟩ := exists_perm_disjoint (((countable_support L).union (countable_support M)).union cw) E.countable (c.mono sdiff_subset) disjoint_sdiff_left
  have k := (disjoint_image_iff g.injective).2 (d.union_left (subset_compl_iff_disjoint_right.1 l))
  rw [Site.image_of_fix e] at k
  rw [← sec_smul g, smul_of_support fun s m => e s (by simp [m])] at m ⊢
  rw [smul_mul', smul_op (On.inr o) e]
  exact h _ w (p.smul g) (by rw [Gen.sites_smul]; sites) (by rw [Gen.sites_smul]; sites) _ m

theorem const (c : B.const f.graph) (o : On (support L)ᶜ f.graph) : B.Maps L L f := fun E _ _ _ q _ h _ m =>
  (commute (On.inl (L.1.on m)) o).symm.left_comm _ ▸ mul_mem_cl (h _ m) fun _ k =>
    (commute (Gen.on _ k) (On.mono (On.inter o q) (by simp +contextual [subset_def, support]))).eq ▸ mul_const_mem (subset_cl k) c

variable (h : B.Maps L M f)
include h

theorem trans (k : B.Maps M N f') : B.Maps L N (f' * f) :=
  have ⟨_, c, o, o'⟩ := Site.exists_large ((eventually_on f.graph).and (eventually_on f'.graph))
  of_fresh ((countable_support M).union c) fun E w p _ _ a m => (mul_assoc f' f a).symm ▸ k E w p (by sites) (by sites) _ (h E w p (by sites) (by sites) a m)

theorem smul (g : Perm Site) : B.Maps (g • L) (g • M) (g • f) := (MulAction.surjective g).forall.2 fun E w p d o => (MulAction.surjective g).forall.2 fun a => by
  rw [support_smul, support_smul, ← image_union, Gen.sites_smul, disjoint_image_iff g.injective] at d
  rw [Gen.sites_smul, ← g.image_compl] at o
  simpa only [← smul_mul', sec_smul] using h E w (by simpa using p.smul g⁻¹) d (by simpa using o) a

theorem twist (p : ∃ v, B.Pos N.2 v) (d : Disjoint (support L ∪ support M) (support N)) (o : On (support N)ᶜ f.graph) : B.Maps (L * N) (M * N) f := by
  intro E w e j q a m
  obtain ⟨v, p⟩ := p
  have : N.2.sites ⊆ support N := subset_union_right
  simp only [support_mul] at j
  rw [sec_mul (by sites)] at m ⊢
  exact fun ν n => (commute (On.inl (N.1.on n)) o).symm.left_comm a ▸
    h _ _ (p.mul e (by sites)) (by rw [Gen.sites_mul]; sites) (On.mono (On.inter o q) (by rw [Gen.sites_mul]; sites)) _ (m ν n)

end Maps

theorem maps_pair : B.Maps (pair X) (pair Y) f ↔ B.Sends X Y f :=
  ⟨fun h s m => by simpa [sec_pair] using h 1 0 IsStar.one.pos (by simp) (by simp) s (by simpa [sec_pair] using subset_cl m),
    fun h _ _ _ d o _ m => sec_pair.2 (mul_mem_cl (sec_pair.1 m) (cl_twist h o (by simp_all)))⟩

theorem Maps.of_twist (h : B.Maps (L * pair X) (M * pair X) f) (p : B.Pos X w) (q : ∃ v, B.Pos M.2 v) (d : Disjoint (support L ∪ support M) X.sites)
    (o : On X.sitesᶜ f.graph) : B.Maps L M f := .of_fresh X.countable fun E _ e j k a m => by
  obtain ⟨g, fix, same, off⟩ := exists_move (x := fun _ : Unit => f) X.countable (((countable_support L).union (countable_support M)).union E.countable) (by sites)
    (fun _ => o) fun _ : Unit => a
  rw [← sec_smul g, smul_of_support fun s m => fix s (by simp [m]), Gen.smul_eq fun s m => fix s (.inr m)] at m ⊢
  rw [smul_mul', same ()]
  specialize off (); generalize g • a = a at m off
  obtain ⟨v, q⟩ := q
  have dl : Disjoint (support L) (support (pair X)) := by rw [support_pair]; sites
  have dm : Disjoint (support M) (support (pair X)) := by rw [support_pair]; sites
  replace h := h E _ e (by simp only [support_mul, support_pair]; sites) k
  simp only [sec_mul dl, sec_mul dm] at h
  simp only [pair, MonoidHom.inr_apply, Gen.ops_one, mem_singleton_iff, forall_eq, one_mul, Sec, mul_left_comm _ X] at h
  unfold support at d j
  refine fun ν n => (q.mul e (by sites)).depth p (by rw [Gen.sites_mul]; sites) (op_mul (by sites [M.1.on n]) (op_mul o off)) fun s i => ?_
  simpa only [mul_assoc] using h (a * s) (fun μ n => by
    rw [← mul_assoc μ, ← commute (X.on i) (op_mul (x := μ) (by sites [L.1.on n]) off)]
    exact mul_mem_cl (m μ n) fun _ k => subset_cl ⟨by rw [Gen.sites_mul]; sites, mul_mem_mul i k⟩) ν n

theorem Iso.isIso (h : B.Iso X Y u) : B.IsIso (pair X) (pair Y) u := h.imp maps_pair.2 maps_pair.2

namespace IsIso
variable (h : B.IsIso L M u)
include h

theorem symm : B.IsIso M L u⁻¹ := And.symm h

theorem trans (k : B.IsIso M N u') : B.IsIso L N (u' * u) := ⟨h.1.trans k.1, k.2.trans h.2⟩

theorem smul (g : Perm Site) : B.IsIso (g • L) (g • M) (moveUnit g u) := ⟨h.1.smul g, h.2.smul g⟩

theorem twist (p : ∃ v, B.Pos N.2 v) (d : Disjoint (support L ∪ support M) (support N)) (o : On (support N)ᶜ u.1.graph) : B.IsIso (L * N) (M * N) u :=
  ⟨h.1.twist p d o, h.2.twist p (union_comm .. ▸ d) (op_inv o)⟩

end IsIso

theorem Pos.valid (h : B.Pos X w) : B.Valid (pair X) w := ⟨⟨w, h⟩, 1, X, 0, 1, IsStar.one.pos, by simpa, by simp, by simpa using Iso.refl.isIso⟩

namespace Valid
variable (h : B.Valid L w)
include h

theorem smul (g : Perm Site) : B.Valid (g • L) w := have ⟨_, _, _, _, c, x, d, i⟩ := h.out
  ⟨h.pos.imp fun _ p => p.smul g, _, _, _, _, c.smul g, x.smul g, support_smul (L := L) ▸ (disjoint_image_iff g.injective).2 d,
    by simpa only [smul_mul', smul_pair] using i.smul g⟩

theorem exists_off (c : U.Countable) (d : Disjoint U (support L)) : ∃ C X v u, B.Pos C v ∧ IsStar B.twigs X (w + v) ∧ Disjoint (support L) C.sites ∧
    B.IsIso (pair X) (L * pair C) u ∧ Disjoint U (C.sites ∪ X.sites) ∧ On Uᶜ u.1.graph := by
  obtain ⟨C, _, v, u, p, ⟨X, u', x, j⟩, e, i⟩ := h.out
  obtain ⟨W, cw, o⟩ := exists_on (u * u').1.graph
  obtain ⟨g, f, k⟩ := exists_perm_disjoint (countable_support L) ((C.countable.union X.countable).union cw) c d
  rw [image_union, image_union, disjoint_union_right] at k
  exact ⟨_, _, _, moveUnit g (u * u'), p.smul g, x.smul g, Site.image_of_fix f ▸ (disjoint_image_iff g.injective).2 e,
    by simpa only [smul_mul', smul_pair, smul_of_support f] using (j.isIso.trans i).smul g, k.1, 
    (congrArg (On Uᶜ ·) (Op.graph_smul (x := (u * u').1) g)).mpr (On.compl (On.image o g) k.2)⟩

theorem mul (k : B.Valid M v) (d : Disjoint (support L) (support M)) : B.Valid (L * M) (w + v) := by
  obtain ⟨D, Y, b, _, pd, y, dd, j, e, o⟩ := k.exists_off (countable_support L) d
  obtain ⟨W, l, cw, o⟩ := On.exists_countable o
  obtain ⟨C, X, a, _, pc, x, dc, i, f, q⟩ := h.exists_off (((countable_support M).union (D.countable.union Y.countable)).union cw) (by sites)
  obtain ⟨⟨_, pl⟩, _, pm⟩ := And.intro h.pos k.pos
  replace j := j.twist (N := L * pair C) ⟨_, pl.mul pc (dc.mono_left subset_union_right)⟩ (by simp only [support_mul, support_pair]; sites)
    (by simp only [support_mul, support_pair]; sites)
  replace i := i.twist (N := pair Y) ⟨_, y.pos⟩ (by simp only [support_mul, support_pair]; sites) (by simp only [support_pair]; sites)
  rw [mul_comm, mul_comm (M * _), mul_mul_mul_comm] at j
  exact ⟨⟨_, pl.mul pm (d.mono subset_union_right subset_union_right)⟩, _, _, _, _, pc.mul pd (by sites), add_add_add_comm w a v b ▸ (x.mul y (by sites)).pos,
    by rw [support_mul, Gen.sites_mul]; sites, by simpa only [map_mul] using i.trans j⟩

end Valid

theorem exists_inverse {t} (m : t ∈ B.twigs) : ∃ N, B.Valid N (-t.wide) := by
  obtain ⟨g, d⟩ := Site.exists_disjoint t.gen.countable t.gen.countable
  have p := IsStar.isStar_of_mem_twigs m
  obtain ⟨φ, i, -⟩ := p.pos.exists_iso (p.smul g).pos countable_empty (by simp)
  obtain ⟨x, ex⟩ := isUnit_of_norm (B.twig m).2.2.ge
  obtain ⟨W, cw, ow⟩ := exists_on (moveUnit g x * (φ * x)⁻¹).1.graph
  obtain ⟨C, c, dc⟩ := B.exists_star p.nonneg ((g • t.gen).countable.union cw)
  obtain ⟨u, u', o, o', j⟩ := (exch (p.smul g) c (by sites)).exists_off (cw.mono (sdiff_subset (t := (g • t.gen).sites))) (by sites)
  obtain ⟨V, l, cv, ov⟩ := On.exists_countable (S := C.sitesᶜ) (X := (u'⁻¹ * u * (moveUnit g x * (φ * x)⁻¹) * (u'⁻¹ * u)⁻¹).1.graph) (by
    generalize moveUnit g x * (φ * x)⁻¹ = ν at ow
    simpa [mul_assoc, ← (commute (y := u.1) ow (by sites)).left_comm] using op_mul (op_inv (u := u') (by sites)) (op_mul (x := ν.1) (y := u'.1) (by sites) (by sites)))
  generalize u'⁻¹ * u = ψ at j ov
  let N : Gen K := ⟨V, {1, (ψ * (moveUnit g x * (φ * x)⁻¹) * ψ⁻¹).1}, cv, by rintro _ (rfl | rfl); exacts [op_one, ov]⟩
  obtain ⟨Z, z, o₁, o₂⟩ := Site.exists_large ((eventually_on φ.1.graph).and (eventually_on ψ.1.graph))
  have key (E w) (e : B.Pos E w) (k : Disjoint (t.gen.sites ∪ (g • t.gen).sites ∪ C.sites ∪ Z) E.sites) (a) :
      B.Sec ((N, 1) * pair C) E ((ψ * φ * x).1 * a) ↔ B.Sec (pair 1) E a := by
    have iff {X Y u} (h : B.Iso X Y u) (a) : u.1 * a ∈ B.cl Y.ops ↔ a ∈ B.cl X.ops := ⟨fun m => by simpa using mul_mem_cl m h.2, (mul_mem_cl · h.1)⟩
    have up {X : Gen K} {x} (m : x ∈ X.ops) (d : Disjoint X.sites E.sites) (h : a ∈ B.cl E.ops) : x * a ∈ B.cl (X * E).ops :=
      mul_mem_cl h fun _ k => subset_cl ⟨d, mul_mem_mul m k⟩
    suffices x * a ∈ B.cl (t.gen * E).ops ∧ g • x.1 * a ∈ B.cl (g • t.gen * E).ops ↔ a ∈ B.cl E.ops by
      simpa [Sec, pair, N, mul_assoc, iff (j.twist (E := E) (by sites) (by sites)), iff (i.twist (E := E) (by sites) (by sites))]
    rw [ex]
    have u := (B.twig m).2.1
    exact ⟨fun h => e.mem_of_star (t.gen.countable.union (g • t.gen).countable) (by sites) fun P r p e _ k => mem_of_two m (B.smul_mem g m) p d
      (e.mono_left subset_union_left) (e.mono_left subset_union_right) (k _ subset_union_left _ u h.1) (k (g • t.gen) subset_union_right _ ⟨_, u, rfl⟩ h.2),
      fun h => ⟨up u (by sites) h, up (X := g • t.gen) ⟨_, u, rfl⟩ (by sites) h⟩⟩
  have all := ((t.gen.countable.union (g • t.gen).countable).union C.countable).union z
  exact ⟨(N, 1), ⟨_, IsStar.one.pos⟩, C, 1, _, ψ * φ * x, c.pos, by simpa using IsStar.one.pos, by simpa [support, subset_compl_iff_disjoint_right] using l,
    .of_fresh all fun E w e d _ a => (key E w e (d.mono_left subset_union_right) a).2,
    .of_fresh all fun E w e d _ a h => (key E w e (d.mono_left subset_union_right) _).1 (by rwa [Units.mul_inv_cancel_left])⟩

end Base
end SteinbergForms.Twigs

import Gln.GaussianModel.SteinbergForms.Cycles.EulerCharacteristics

noncomputable section
namespace SteinbergForms.Cycle.Joint
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass SteinbergForms.Sheaf
variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {G : DimGroup} {P P' ι ι' κ : Type} [MulAction G P] [MulAction G P'] [Fintype ι] [Fintype ι']
  [Fintype κ] {S : Variety Ω G P} {S' : Variety Ω' G P'} {F : S.Ground} {F' : S'.Ground} {U V : Set Site} {v : ℝ} {B : Sheaf Ω G P ι} {B' : Sheaf Ω G P ι'}
set_option linter.unusedSectionVars false

theorem liesOn_of_move {s} (h : (B.move s).LiesOn U) : B.LiesOn (s ⁻¹' U) := by
  convert h.move s⁻¹; exacts [Sheaf.ext (by ext1; simp) rfl (by simp [← perm_mul, perm_one]), (s.image_symm_eq_preimage _).symm]

theorem poly_mul_move {s t} (h : (B.move s).LiesOn U) (h' : (B'.move t).LiesOn Uᶜ) (π : _ → κ) (g) :
    ((B.move s).mul (B'.move t) h h').poly S π g = (B.box B').poly S π g := by
  suffices ∀ {V r} (k : B.LiesOn V) (k' : (B'.move r).LiesOn Vᶜ), _ = (B.mul _ k k').poly S π g from this _ _
  intro V r k k'
  have e : B'.move t = (B'.move r).move (t * r⁻¹) := Sheaf.ext (by ext1; simp) rfl (by simp [← perm_mul])
  revert h'; rw [e]; generalize B'.move r = C at k'; generalize t * r⁻¹ = t; intro h'
  obtain ⟨A, a, o⟩ := B.exists_liesOn; obtain ⟨A', a', o'⟩ := C.exists_liesOn
  obtain ⟨u, e, e'⟩ := Site.exists_glue₂ (S := A ∩ (V ∩ s ⁻¹' U)) (T := A' ∩ (Vᶜ ∩ t ⁻¹' Uᶜ)) (a.mono Set.inter_subset_left) (a'.mono Set.inter_subset_left) s t
    (Set.disjoint_left.2 fun _ a b => b.2.1 a.2.1) ((disjoint_compl_right (a := U)).mono (Set.image_subset_iff.2 fun _ m => m.2.2) (Set.image_subset_iff.2 fun _ m => m.2.2))
  have congr {ι} [Fintype ι] {B : Sheaf Ω G P ι} {A} {s : Equiv.Perm Site} (o : B.LiesOn A) (e : ∀ a ∈ A, u a = s a) : B.move s = B.move u :=
    (Sheaf.ext (x := B.move u) (y := B.move s) (funext fun i => Frame.move_congr _ fun a m => e a (o.frame i m)) rfl (On.congr o.rel e)).symm
  have x := congr (o.inter (k.inter (liesOn_of_move h))) e; have y := congr (o'.inter (k'.inter (liesOn_of_move h'))) e'
  rw [← poly_move (B.mul C k k') u]; congr 1
  exact Sheaf.ext (funext (Sum.forall.2 ⟨fun i => congr(($x).frame i), fun i => congr(($y).frame i)⟩)) rfl (by rw [mul_rel, x, y]; simp)

theorem poly_box_move (s t) (π : _ → κ) (g) : ((B.move s).box (B'.move t)).poly S π g = (B.box B').poly S π g := by
  suffices ∀ {V r} (k : (B.move s).LiesOn V) (k' : ((B'.move t).move r).LiesOn Vᶜ), ((B.move s).mul _ k k').poly S π g = _ from this _ _
  intro V r k
  rw [show (B'.move t).move r = B'.move (r * t) from Sheaf.ext (by ext1; simp) rfl (by simp [← perm_mul])]; exact fun _ => poly_mul_move ..

variable [IsRich Ω] [IsRich Ω'] [S.Smooth] [S'.Smooth] (f : F.Hom F') (e : S'.bound = S.bound) (n : S'.nhd = S.nhd) (b : B.IsBundle F v)
include e n

theorem isBundle_map : (B.map f b.within.mem).IsBundle F' v := by simpa using b.map f e fun i => by simpa [n] using (b.fits i).small

theorem poly_map (π : ι → κ) (g) : (B.map f b.within.mem).poly S' π g = B.poly S π g := by
  obtain ⟨w, k, -, p⟩ := b.exists_hasPoly κ; obtain ⟨t, -, -, q⟩ := (isBundle_map f e n b).exists_hasPoly κ
  refine poly_ext (max w t) fun x l => ?_
  simp only [max_le_iff] at l
  obtain ⟨A, a, o⟩ := B.exists_liesOn
  obtain ⟨M, m, e, d⟩ := F.exists_tuple a (w := fun k a => x (k, a)) fun _ _ => (l _).1
  have o := o.mono d.subset_compl_right
  have h := b.isOver.number_map f m o (π := π) (fun i => (b.fits_of (m _) (fun a => by rw [e]; exact k.trans (l _).2.1) i).wide) g
  rw [p π g M (fun _ => F.subset (m _)) (by simp [e, l]) o, q _ _ _ (fun _ => F'.subset (f.mem (m _))) (by simp [f.width_eq (m _), e, l])] at h
  · simpa [f.width_eq (m _), e, Function.comp_def] using h
  · rw [Tuple.map_sites]; exact ⟨fun i => (f.sites_eq (b.within.mem i)).trans_subset (o.frame i), Cycle.on_emb _ b.const o.rel⟩

theorem poly_box_map (b' : B'.IsBundle F v) (one : 1 ≤ v) (π : _ → κ) (g) :
    ((B.map f b.within.mem).box (B'.map f b'.within.mem)).poly S' π g = (B.box B').poly S π g := by
  suffices ∀ {V r} (k : B.LiesOn V) (k' : (B'.move r).LiesOn Vᶜ), _ = (B.mul _ k k').poly S π g from this _ _
  intro V r k k'
  have up {ι} [Fintype ι] {B : Sheaf Ω G P ι} {A} (b : B.IsBundle F v) (o : B.LiesOn A) : (B.map f b.within.mem).LiesOn A :=
    ⟨fun i => (f.sites_eq (b.within.mem i)).trans_subset (o.frame i), Cycle.on_emb _ b.const o.rel⟩
  obtain ⟨s, h⟩ := exists_move_mul (up b k) (up (b'.move r) k')
  rw [← poly_map f e n (b.mul (b'.move r) one one k k'), ← poly_box_move 1 r,
    show (B.map f b.within.mem).move 1 = B.map f b.within.mem from (up b k).move_eq fun _ _ => rfl,
    show (B'.map f b'.within.mem).move r = (B'.move r).map f (b'.move r).within.mem from
      Sheaf.ext (funext fun i => (f.frame_move (b'.within.mem i) r).symm) rfl (f.emb.map_perm r b'.const).symm, ← h, poly_move]
  congr 1; refine Sheaf.ext (funext (Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩)) (funext (Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩)) ?_
  have := b.const; have := (b'.move r).const; have := B.const_space b.within.mem; have := Tuple.const_space _ (b'.move r).within.mem
  change _ = f.emb (Sheaf.rel _)
  simp (disch := in_class) only [mul_rel, map_toTuple, Tuple.map_space, PHom.map_sup, PHom.map_inf]; rfl

end SteinbergForms.Cycle.Joint

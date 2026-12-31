import Gln.GaussianModel.Varieties.CycleClasses.ConvolutionClass

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GaussianVarieties.Class
open Filter GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Function CategoryTheory Family
open Fintype (card)

variable {R : Type} {I : Type*} [OpField R] [Algebra Qbar R] {X Y : Variety Qbar}

theorem twist_eq (M : X.Rep R) (a b : X.G) : (M.twist a).twist b = M.twist (b + a) := by
  have : (M.toMod.twist a).twist b = M.toMod.twist (b + a) := by unfold Mod.twist; congr 1; exact funext fun _ => congrArg M.deg (add_assoc ..)
  exact (Variety.Rep.mk.injEq ..).mpr ⟨this, .rfl⟩

theorem bijective_pow (Φ : X.Rep R ⥤ Y.Rep R) [Φ.Additive] (ι : Jets.Idx) (M : X.Rep R) :
    Bijective (Rep.piLift (L := fun _ : ι => Φ.obj M) fun j => Φ.map (Rep.piProj (fun _ : ι => M) j)).hom := by
  let s (M : X.Rep R) (j : ι) : M ⟶ .pi fun _ : ι => M := Rep.piLift (Pi.single (M := fun _ => M ⟶ M) j (𝟙 M))
  have k {X : Variety Qbar} {A M : X.Rep R} {u v : A ⟶ .pi fun _ : ι => M} (h : ∀ j, u ≫ Rep.piProj _ j = v ≫ Rep.piProj _ j) : u = v :=
    Variety.Rep.hom_ext fun m => funext fun j => congr($(h j).hom m)
  have l {X : Variety Qbar} {A M : X.Rep R} (u : ι → (A ⟶ M)) (j) : Rep.piLift u ≫ Rep.piProj _ j = u j := rfl
  refine Rep.bijective_iso ⟨_, ∑ j, Rep.piProj _ j ≫ Φ.map (s M j), ?_, k fun j => ?_⟩
  · simp only [Preadditive.comp_sum, ← Category.assoc, l, ← Φ.map_comp, ← Φ.map_sum, ← Φ.map_id]
    exact congrArg _ (k fun j => by simp only [Preadditive.sum_comp, Category.assoc, s, l]; simp [Pi.single_apply, comp_ite])
  · simp only [Preadditive.sum_comp, Category.assoc, l, ← Φ.map_comp, s]; simp [Pi.single_apply, apply_ite Φ.map, comp_ite]

def pullFunctor (f : Map Y X) [f.Linear] : X.Rep R ⥤ Y.Rep R where
  obj M := M.pull f
  map u := Rep.pullMap u f
  map_id _ := Rep.mod_injective (f.pullFunctor.map_id _)
  map_comp u v := Rep.mod_injective (f.pullFunctor.map_comp u.mod v.mod)

instance (f : Map Y X) [f.Linear] : (pullFunctor (R := R) f).Additive := ⟨Rep.mod_injective f.pullFunctor.map_add⟩

def syzygyFunctor {σ} {x : X.System σ} {tw} (L : Jets.Cx x.scale tw) (p : ℕ) : X.Rep R ⥤ X.Rep R where
  obj M := syz M L p
  map u := syzygyMap L u p
  map_id _ := Variety.Rep.hom_ext (Quot.ind fun _ => rfl)
  map_comp _ _ := Variety.Rep.hom_ext (Quot.ind fun _ => rfl)

instance {σ} {x : X.System σ} {tw} (L : Jets.Cx x.scale tw) (p : ℕ) : (syzygyFunctor (R := R) L p).Additive := ⟨Variety.Rep.hom_ext (Quot.ind fun _ => rfl)⟩

def Order.exact (I : Type*) : Order I :=
  ⟨fun f => ∀ i, f i ≤ 0, fun _ => le_rfl, fun a b i => add_nonpos (a i) (b i), fun p a i => mul_nonpos_of_nonneg_of_nonpos p (a i), fun a l i => (l i).trans (a i)⟩

variable {S : Blocks} [e : Embedded X S] {s : Stages S I} {o : Order I} {M A B C : Family X R I} {N : I → ℝ} {y z t : I → ClassSpace X R} {m n : ℕ} (ι : I → Jets.Idx)

namespace Family

theorem Small.pow (h : M.Small o (s.axes X)) : (M.pow ι).Small (o.times (card <| ι ·)) (s.axes X) := h.mono fun _ h => ⟨_, h, fun _ => (dim_pi ..).trans_le (by simp)⟩

theorem Regular.pow (h : M.Regular o (s.axes X)) : (M.pow ι).Regular (o.times (card <| ι ·)) (s.axes X) := h.mono fun _ h => ⟨_, h, fun _ => defect_pow ..⟩

theorem EventuallyRegularSections.pow (h : M.EventuallyRegularSections (s.axes X)) : (M.pow ι).EventuallyRegularSections (s.axes X) := h.mono fun _ h i => Mod.good_pi.2 fun _ => h i

abbrev powMap (u : ∀ i, A i ⟶ B i) (i) : A.pow ι i ⟶ B.pow ι i := Rep.piLift fun j => Rep.piProj _ j ≫ u i

omit e in
theorem dim_ker_pow (u : ∀ i, A i ⟶ B i) (i g) : dim (Rep.ker (powMap ι u i)) g = card (ι i) * dim (Rep.ker (u i)) g := by
  refine (realModuleDim_congr (Rep.partEquiv (Rep.isoOfBijective (Rep.piLift (L := fun _ : ι i => Rep.ker (u i)) fun j =>
    Variety.Rep.lift (Rep.fromKer (powMap ι u i) ≫ Rep.piProj _ j) fun m => congrFun m.2 j) ?_) g)).trans ((dim_pi ..).trans (by simp))
  exact ⟨fun _ _ h => Subtype.ext (funext fun j => congr(($h j).1)), fun m => ⟨⟨fun j => (m j).1, funext fun j => (m j).2⟩, rfl⟩⟩

theorem Near.pow (h : Near o (s.axes X) A B) : Near (o.times (card <| ι ·)) (s.axes X) (A.pow ι) (B.pow ι) := by
  induction h with
  | symm _ h => exact h.symm
  | trans _ _ a b => exact a.trans b
  | of u a b =>
    refine .of (powMap ι u) (a.mono fun _ h => ⟨_, h, fun i => (dim_ker_pow ..).le⟩) (b.mono fun j h => ⟨_, h, fun i => ?_⟩)
    have := dim_ker_pow ι u i (j • (s.axes X i).deg)
    dsimp only
    rw [dim_ker, dim_ker, dim_pi] at this
    rw [dim_coker, dim_coker, dim_pi]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at this ⊢
    linarith

theorem Res.pow (h : Res o (s.axes X) m M y) : Res (o.times (card <| ι ·)) (s.axes X) m (M.pow ι) fun i => (card (ι i) : ℝ) • y i := by
  have k {M : Family X R I} (h : M.EventuallyRegularSections (s.axes X)) (i) : (M.pow ι i).cl = (card (ι i) : ℝ) • (M i).cl :=
    (ClassSpace.cl_pi fun _ => h.isSheaf s.ample i).trans (by rw [Finset.sum_const, Nat.cast_smul_eq_nsmul]; rfl)
  induction h with
  | zero h => exact (Res.zero (h.pow ι)).cast (k h)
  | succ u v _ b e t ih =>
    exact (Res.succ (powMap ι u) (powMap ι v) ih (b.pow ι) (fun i => ⟨fun m => funext_iff.trans ((forall_congr' fun j => (e i).1 (m j)).trans
      (Classical.skolem.trans (exists_congr fun _ => funext_iff.symm))), (e i).2.comp_left⟩) (t.mono fun _ h => ⟨_, h, fun i => (dim_ker_pow ..).le⟩)).cast fun i => by
        rw [k b, smul_sub]

theorem Res.eq_cl (h : Res (.exact I) (s.axes X) m A y) (n : Near (.exact I) (s.axes X) A M) (i) : (M i).cl = y i := by
  have null {M : Family X R I} (h : M.Small (.exact I) (s.axes X)) : X.Null (M i) :=
    have ⟨j, h⟩ := eventually_atTop.1 h
    Rep.torsion_of_ray (𝟙 (M i)) (s.ample i) (g := j • (s.axes X i).deg) fun n m l =>
      congr($((realDim_eq_zero_iff.1 ((h (j + n) (by omega) i).antisymm (dim_nonneg ..))).elim ⟨m, by simpa [add_smul] using l⟩ 0).val)
  have l := (n.iff (P := fun B => (A i).Like (B i)) fun _ _ _ t => ⟨fun h => have l := (t i).short.like_right (null h); ⟨(·.trans l), (·.trans l.symm)⟩,
    fun h => have l := (t i).short.like_left (null h); ⟨(·.trans l), (·.trans l.symm)⟩⟩).1 ⟨.refl _⟩
  suffices (A i).IsSheaf ∧ (A i).cl = y i from l.cl.symm.trans this.2
  clear n l
  induction h with
  | zero h => exact ⟨h.isSheaf s.ample i, rfl⟩
  | succ u v _ b e t ih =>
    have t := (Rep.Short.of_exact (Rep.fromImage (u i)) (v i) Subtype.val_injective (fun m => ((e i).1 m).trans (Set.ext_iff.1 Subtype.range_val m).symm) (e i).2).congr
      ((seq_image (u i)).short.like_right (null t)).symm ⟨.refl _⟩ ⟨.refl _⟩
    have c := t.isSheaf₃ ih.1 (b.isSheaf s.ample i)
    exact ⟨c, by dsimp only; rw [t.cl ih.1 c, ih.2, add_sub_cancel_left]⟩

end Family

variable (o s) in
def Close (y z : I → ClassSpace X R) : Prop := o fun i => e.norm R (s.u i) (y i - z i)

namespace Close

theorem of_eq (h : ∀ i, y i = z i) : Close s o y z := o.le o.zero (by simp [h])

theorem symm (h : Close s o y z) : Close s o z y := o.le h fun _ => (map_sub_rev ..).le

theorem comb {y' z' t' : I → ClassSpace X R} (a : Close s o y z) (b : Close s o y' z') (h : ∀ i, t i - t' i = y i - z i + (y' i - z' i) := by intro; beta_reduce; abel) :
    Close s o t t' := o.le (o.add a b) fun i => h i ▸ map_add_le_add ..

theorem trans (a : Close s o y z) (b : Close s o z t) : Close s o y t := a.comb b (by simp)

end Close

variable [IsHard (lin R)] [AlgClosed R]

namespace Kernel
variable (K : Kernel X s N)

abbrev rounds (M : Family X R I) (g : ℤ) (i : I) : ClassSpace X R := K.round i (M.twist (s.axes X) g i)

theorem round_small (h : M.Small o (s.axes X)) : ∀ᶠ g in atTop, Close s (o.times N) (K.rounds M g) fun _ => 0 :=
  ((K.res_round h.regular).and (K.small_conv h)).mono fun _ ⟨⟨_, r, n⟩, h⟩ => by simpa [Close] using r.norm (n.small.2 h)

theorem eventually_rounds_eq_app_twist (h : M.EventuallyRegularSections (s.axes X)) : ∀ᶠ g in atTop, ∀ i, K.rounds M g i = CorrespondenceSpace.app (ClassSpace.ord R (K.sheaf i)) (ClassSpace.twist (g • (s.axes X i).deg) (M i).cl) :=
  ((K.res_round (o := .exact I) h.regular).and (K.convolution_of_regular h)).mono fun _ ⟨⟨_, r, n⟩, h⟩ i => by
    have : (Order.exact I).times N = .exact I := Order.ext fun f => ((Order.exact I).times_iff K.pos).trans (forall_congr' fun i => by rw [div_le_iff₀ (K.pos i), zero_mul])
    rw [this] at r n
    exact (r.eq_cl n i).symm.trans (h.2 i)

theorem round_near (h : Near o (s.axes X) M A) (r : M.Regular o (s.axes X)) : ∀ᶠ g in atTop, Close s (o.times N) (K.rounds M g) (K.rounds A g) := by
  refine ((h.iff (P := fun A => A.Regular o (s.axes X) ∧ ∀ᶠ g in atTop, Close s (o.times N) (K.rounds M g) (K.rounds A g)) fun A B C t => ?_).1
    ⟨r, .of_forall fun _ => .of_eq fun _ => rfl⟩).2
  have k {A B : Family X R I} (h : A.Regular o (s.axes X) ↔ B.Regular o (s.axes X)) (l : B.Regular o (s.axes X) → ∀ᶠ g in atTop, Close s (o.times N) (K.rounds A g) (K.rounds B g)) :=
    (and_congr_left' h).trans (and_congr_right fun r => eventually_congr ((l r).mono fun g c => Iff.intro (Close.trans (y := K.rounds M g) · c) (Close.trans · c.symm)))
  exact ⟨fun a => k ⟨.right t a.regular, .middle t a.regular⟩ fun r => ((K.round_add t a.regular r).and (K.round_small a)).mono fun _ h => Close.comb h.1 h.2,
    fun c => k ⟨(.middle t · c.regular), (.left t · c.regular)⟩ fun r =>
      ((K.round_add t (.left t r c.regular) c.regular).and (K.round_small c)).mono fun _ h => (Close.comb h.1 h.2).symm⟩

theorem round_res (h : Res o (s.axes X) m M y) :
    ∀ᶠ g in atTop, Close s (o.times N) (K.rounds M g) fun i => CorrespondenceSpace.app (ClassSpace.ord R (K.sheaf i)) (ClassSpace.twist (g • (s.axes X i).deg) (y i)) := by
  induction h with
  | zero h => exact (K.eventually_rounds_eq_app_twist h).mono fun _ => .of_eq
  | @succ m y A B M u v r b e t ih =>
    have c : Regular o (s.axes X) ⟨fun i => Rep.image (u i)⟩ := .right (fun i => seq_image (u i)) t.regular r.regular
    filter_upwards [ih, K.eventually_rounds_eq_app_twist b, K.round_small t, K.round_add (B := A) (fun i => seq_image (u i)) t.regular c,
      K.round_add (B := B) (fun i => ⟨Rep.fromImage _, v i, Subtype.val_injective, fun m => ((e i).1 m).trans (Set.ext_iff.1 Subtype.range_val m).symm, (e i).2⟩) c
        (r.succ u v b e t).regular] with g ih b t p q
    have : Close s (o.times N) (K.rounds A g) (K.rounds ⟨fun i => Rep.image (u i)⟩ g) := Close.comb p t
    exact (Close.comb q (this.symm.trans ih) fun i => by beta_reduce; rw [map_sub, map_sub, ← b]; abel).symm

end Kernel

theorem Family.Res.unique (a : Res o (s.axes X) m A y) (b : Res o (s.axes X) n B z) (h : Near o (s.axes X) A B) : Close s o y z := by
  obtain ⟨N, K, K', w, mem, N0, eq⟩ := exists_kernels R X s
  have k (K : Kernel X s N) := ((K.round_res a).and ((K.round_near h a.regular).and (K.round_res b))).mono fun _ h => h.1.symm.trans (h.2.1.trans h.2.2)
  obtain ⟨g, a, b⟩ := ((k K).and (k K')).exists
  simp only [Close, ← map_sub] at a b
  exact o.le (small_twist (small_diff mem N0 a b) (-g)) fun i => by rw [eq]; simp

omit [IsHard (lin R)] [AlgClosed R] in
theorem Kernel.near_pow (K : Kernel X s N) (M : Family X R I) : Near o (s.axes X) (K.conv (M.pow ι)) ((K.conv M).pow ι) := by
  have k {Y : Variety Qbar} (f g : Map Y X) [f.Linear] [g.Linear] {σ} {x : Y.System σ} {tw} (L : Jets.Cx x.scale tw) (ι : Jets.Idx) (M : X.Rep R) :
      ∃ u : (syz ((Rep.pi fun _ : ι => M).pull f) L 1).push g ⟶ .pi fun _ : ι => (syz (M.pull f) L 1).push g, Bijective u.hom :=
    ⟨_, bijective_pow (pullFunctor f ⋙ syzygyFunctor L 1 ⋙ Cut.repPushforwardFunctor R g) ι M⟩
  choose u b using fun i => k (X.fst X) (X.snd X) (K.cx i) (ι i) (M i)
  exact .of_bijective u b

theorem Kernel.round_pow (K : Kernel X s N) (h : M.Regular o (s.axes X)) :
    ∀ᶠ g in atTop, Close s ((o.times (card <| ι ·)).times N) (K.rounds (M.pow ι) g) fun i => (card (ι i) : ℝ) • K.rounds M g i := by
  filter_upwards [K.res_round (h.pow ι), K.res_round h] with g ⟨A, a, p⟩ ⟨B, b, q⟩
  replace b := b.pow ι
  replace q := q.pow ι
  rw [Order.times_times _ fun _ => Nat.cast_nonneg _, mul_comm, ← Order.times_times _ fun i => (K.pos i).le] at b q
  exact a.unique b (p.trans (.trans (K.near_pow ι (M.twist (s.axes X) g)) q.symm))

end GaussianVarieties.Class

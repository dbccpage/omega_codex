import Gln.GaussianModel.Varieties.Descent.RegularSmoothing
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2000
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent
open Fintype (card)
variable {F F' R ν ι : Type} [OpField F] [Algebra Qbar F] [OpField F'] [Algebra Qbar F'] [OpField R] [Algebra Qbar R] {S : Blocks} {γ : Germs F R} {γ' : Germs F' R}
  {K : Smoother R S} {v w : Window R S γ.n} {A : Arm γ K v} {E : Extension γ γ'} [Nonempty S.ι] [Fintype ν] [DecidableEq ν] {s : ν → Slot A E}
  {X X' Y : Submodule (UltraPower R γ'.filter) (UltraPower R γ'.filter)}
local notation "𝕌" => UltraPower R γ.filter
local notation "𝕍" => UltraPower R γ'.filter

variable (s w Y) in
structure IsTrial : Prop extends Compatible s where
  two : card ν ≤ 2
  ends : A.Ends w
  finite : Module.Finite 𝕍 Y
  lies : Lies (zones s {3, 4}) Y
  keeps (k) {x} : x ∈ w.actions (zone A.frame {0, 2}) γ.filter → (s k).β x ∈ keeping Y
  reg : Regular (fun k => (s k).var w) Y 1 fun _ => K.high

omit [Nonempty S.ι] [Fintype ν] [DecidableEq ν] in
theorem Compatible.comp (h : Compatible s) {f : ι → ν} (i : f.Injective) : Compatible (s <| f ·) := ⟨h.1.comp_of_injective i, h.2.comp_of_injective i, fun _ _ => h.3 ..⟩

variable (s) in
structure IsTest (V : Submodule 𝕍 𝕍) : Prop extends Compatible s where
  two : card ν ≤ 2
  exists_inner : ∃ Z, (IsModule (fun k => (s k).var A.m) Z (frames s)ᶜᶜ ∧ Regular (fun k => (s k).var A.m) Z (fun _ => 1 + 2 * K.C) (fun _ => K.high - 2 * K.C) ∧
    ∀ k, ∀ x ∈ v.pairRing A.first.sites _ A.m, (s k).β x ∈ keeping Z) ∧
      V = Z ⊓ ((⨅ k, kernel ((s k).β <| A.g ·)) ⊓ (degs (fun k => (s k).var v) (fun _ => K.centre) ⊓ degs (fun k => (s k).var A.m) fun _ => K.centre))

theorem Compatible.isTest (h : Compatible s) (two : card ν ≤ 2) : IsTest s (⨅ k, (s k).main ⊓ ((s k).var A.m).deg K.centre) :=
  have f := h.free (p := fun _ => A.m) (T := (frames s)ᶜᶜ) (fun _ => ⟨A.m_sites, by simp [A.m_a], A.m_L⟩) (by rw [compl_compl]; exact zones_subset)
  ⟨h, two, ⊤, ⟨f.1, f.2.mono (by simp [Pi.le_def]) (by simp [Pi.le_def]), fun _ _ _ _ => id⟩, by simp only [Slot.main, iInf_inf_eq, degs, top_inf_eq]; ac_rfl⟩

namespace IsTrial
variable (h : IsTrial w s Y)
include h

private theorem inner {f g : ν → Option (Fin K.size) → 𝕌} (c : ∀ k, Core γ.filter K.C A.m A.second.sites w (f k) (g k)) :
    letI Z := Y ⊓ ⊤ ⊓ (⨅ k, kernel ((s k).β <| g k ·)) ⊓ degs (fun k => (s k).var w) fun _ => K.centre
    IsModule (fun k => (s k).var A.m) Z (frames s)ᶜᶜ ∧ Regular (fun k => (s k).var A.m) Z (fun _ => 1 + 2 * K.C) (fun _ => K.high - 2 * K.C) ∧
      ∀ k, ∀ x ∈ v.pairRing A.first.sites _ A.m, (s k).β x ∈ keeping Z := by
  have := h.finite
  have mY := h.isModule (p := fun _ => w) h.lies fun k o m => have l := h.ends.sites ▸ w.lies_ops o m; ⟨A.mem_ring l, lies_zones k (l.mono zone_mono), h.keeps k (w.ops_subset m)⟩
  have e (_ : ν) : A.m.sites = _ ∧ (∀ i, K.a ≤ A.m.a i) ∧ _ := ⟨A.m_sites, by simp [A.m_a], A.m_L⟩
  obtain ⟨mm, rm⟩ := h.free (T := (zones s {3, 4})ᶜ) e (Disjoint.subset_compl_right h.zones_disjoint)
  have le : w.pairRing A.second.sites γ.filter A.m ≤ A.ring := (w.pairRing_comm A.m).trans_le h.ends.le
  have j := h.joined (e := id) (p := fun _ => w) (q := fun _ => A.m) (c · |>.symm) (fun _ => le) (fun _ => rfl) mY mm (by simp)
    fun k _ m => ⟨h.keeps k (w.pairRing_le A.m A.second_subset m), fun _ => id⟩
  rw [compl_compl]
  have r := ((j.regular h.reg rm h.two (d := fun _ => K.C) (fun _ => by simp) fun _ => le_rfl).2 (fun _ => K.centre) (by simp [Pi.le_def]; grind only [Smoother.high, Smoother.centre])).1
  have a : Lies (frames s) (⨅ k, kernel ((s k).β <| g k ·)) :=
    lies_iInf fun k => lies_iInf fun r => lies_pre lies_bot ((lies_zones k (h.ends.lies ((c k).link.right r))).mono zones_subset)
  have b : Lies (frames s) (degs (fun k => (s k).var w) fun _ => K.centre) :=
    lies_iInf fun k => lies_span ((mY.ops k (((s k).var w).e K.centre) (.inr ⟨_, rfl⟩)).1.mono zones_subset)
  have mod := j.isModule (lies_inf (lies_inf (lies_inf (h.lies.mono zones_subset) lies_top) a) b) fun k o m => ((h.free e zones_subset).1.ops k o m).1
  refine ⟨mod, r, fun k x m => ?_⟩
  have off : Lies (zones s {3, 4})ᶜ _ := h.first_off k m
  refine keeping_inf (keeping_inf (keeping_inf (keeps_apart (h.lies.apart off disjoint_compl_right)) fun _ => id) (keeps_iInf fun l => ?_))
    (keeps_iInf fun l => keeps_span (commute_lies off (mY.ops l (((s l).var w).e K.centre) (.inr ⟨_, rfl⟩)).1 disjoint_compl_left))
  obtain rfl | n := eq_or_ne k l; · exact h.ends.first_keeps (c k) (s k).hom m
  exact fun y z => mem_kernel.2 fun r => by rw [(h.commute n x (A.first_le m) _ (h.ends.le ((c l).link.right r))).right_comm, mem_kernel.1 z, zero_mul]

theorem isTest : IsTest s (Y ⊓ ⨅ k, (s k).success w) := by
  refine ⟨h.1, h.two, ?_⟩
  obtain ⟨f, g, c⟩ := exists_cores (E := E) fun _ : ν => h.ends
  refine ⟨_, h.inner (c · |>.1), ?_⟩
  rw [iInf_congr fun k => congrArg ((s k).main ⊓ ·) (((c k).2 K.centre (by grind [Smoother.high, Smoother.centre])).2 (s k))]
  simp only [Slot.main, iInf_inf_eq, degs, inf_top_eq]; ac_rfl
end IsTrial

namespace IsTest
variable [Nonempty ν] {V : Submodule (UltraPower R γ'.filter) (UltraPower R γ'.filter)} (h : IsTest s V)
include h

theorem sup (a : ∀ k, (s k).Good X) (b : ∀ k, (s k).Good X') (c : ∀ k, (s k).Good (X ⊓ X')) :
    (∀ k, (s k).Good (X ⊔ X')) ∧ (X ⊔ X') ⊓ V ≤ X ⊓ V ⊔ X' ⊓ V := by
  obtain ⟨Z, ⟨mZ, rZ, kZ⟩, e⟩ := h.exists_inner
  have ma := (h.spins a).1; have mb := (h.spins b).1
  have := ma.finite; have := mb.finite; have := mZ.finite
  have good k : (s k).Good (X ⊔ X') := ⟨inferInstance, lies_sup (a k).2 (b k).2, fun m => keeping_sup ((a k).3 m) ((b k).3 m),
    fun t x y => ((a k).4 t x y).sup ((b k).4 t x y) ((c k).4 t x y) (ma.1.1 k) (ma.ops k · · |>.2) (mb.ops k · · |>.2)⟩
  have j {X} (a : ∀ k, (s k).Good X) := h.joined (e := id) (fun _ => A.smooths.1) (fun _ => A.first_le) (fun _ => rfl) (h.spins a).1 mZ (by simp)
    fun k _ m => ⟨(a k).keeps (A.first_le m), kZ k _ m⟩
  have pure := (((j good).regular (h.spins good).2 rZ h.two (d := fun _ => K.C) (fun _ => by simp) fun _ => le_rfl).2 (fun _ => K.centre)
    (by simp [Pi.le_def]; grind [Smoother.high, Smoother.centre])).2 (fun _ => K.centre) (by simp [Pi.le_def]; grind [Smoother.high, Smoother.centre])
  refine ⟨good, ?_⟩
  simp only [e, ← inf_assoc _ Z]
  rw [sup_inf_apart (mZ.lies.apart ma.lies disjoint_compl_left) (mZ.lies.apart mb.lies disjoint_compl_left)] at pure ⊢
  exact pure.le_sup (j a).ring_keeps (j b).ring_keeps

theorem step (good : ∀ k, (s k).Good X) {u : Slot A E} (c : Compatible (Option.elim · u s)) (g : u.Good X) : u.Good (X ⊓ V) := by
  obtain ⟨Z, ⟨mZ, rZ, kZ⟩, e⟩ := h.exists_inner
  have := g.finite; have := mZ.finite
  have mX := (h.spins good).1
  have own {o} (m : o ∈ (v.var γ.filter).ops) : o ∈ A.ring := le_sup_left (α := Subring _) (v.ops_subset m)
  have com k : ∀ a ∈ A.ring, ∀ b ∈ A.ring, Commute (u.β a) ((s k).β b) := c.commute (Option.some_ne_none k).symm
  have d : Disjoint (frames s) (u.g '' .range A.frame) := Set.disjoint_iUnion_left.2 fun k => c.disjoint (Option.some_ne_none k)
  have home : Disjoint (frames s) u.home := Set.disjoint_iUnion_left.2 fun k => (c.home none k).symm
  have lZ := mZ.lies_deg fun _ => K.centre
  rw [compl_compl] at lZ
  have off k {x} (m : x ∈ A.ring) : Lies (u.g '' .range A.frame)ᶜ ((s k).β x) :=
    ((s k).lies subset_rfl (A.ring_lies m)).mono ((c.home k none).union_left (c.disjoint (Option.some_ne_none k))).subset_compl_right
  rw [e, show ∀ A B D : Submodule 𝕍 𝕍, Z ⊓ (A ⊓ (B ⊓ D)) = A ⊓ B ⊓ (Z ⊓ D) from fun _ _ _ => by ac_rfl]
  refine ⟨inferInstance, lies_inf g.lies (lies_inf (lies_inf (lies_iInf fun k => lies_iInf fun r => lies_pre lies_bot (off k (A.first_le (A.smooths.link.right r))))
    (lies_iInf fun k => lies_span (off k (own (.inr ⟨_, rfl⟩))))) (lZ.mono d.subset_compl_right)), fun {x} m => keeping_inf (g.keeps m) (keeping_inf (keeping_inf
      (keeps_iInf fun k y z => mem_kernel.2 fun r => by rw [(com k x m _ (A.first_le (A.smooths.link.right r))).right_comm, mem_kernel.1 z, zero_mul])
      (keeps_iInf fun k => keeps_span (com k x m _ (own (.inr ⟨_, rfl⟩))))) (keeps_apart (lZ.apart (u.lies subset_rfl (A.ring_lies m)) (home.union_right d)))), fun a lo hi => ?_⟩
  have mod := (c.comp (f := Sum.elim (fun _ : Unit => none) some) (by simp [Function.Injective])).isModule (p := fun _ => v) mX.lies <| Sum.rec
    (fun _ _ m => ⟨own m, (u.lies_home_of_mem_ops m).mono home.subset_compl_left, g.keeps (own m)⟩) fun k o m => ⟨own m, mX.ops k _ ((Var.ops_map ..).superset ⟨o, m, rfl⟩)⟩
  have j := h.joined (e := .inr) (fun _ => A.smooths.1) (fun _ => A.first_le) (fun _ => rfl) mod mZ (Sum.rec (fun _ _ k => by
    rw [Var.ops_map]; exact Set.forall_mem_image.2 fun _ m => com k _ (own m)) (by simp)) fun k _ m => ⟨(good k).keeps (A.first_le m), kZ k _ m⟩
  have r := mod.regular (lo := 1) (hi := fun _ => K.high) (Sum.rec (fun _ a x y => g.exact a x (by simp at y; omega)) fun k a x y => (good k).exact a x (by simp at y; omega))
  refine Acyclic.congr ((j.regular r rZ h.two (d := Sum.elim 0 fun _ => K.C) (by simp [Pi.le_def]) fun _ => le_rfl).1 (fun _ => K.centre) ?_ (.inl ())
    (Sum.elim (fun _ => a) fun _ => K.centre) ?_ ?_) fun k _ => ?_
  iterate 3 (simp [Pi.le_def]; grind only [Smoother.high, Smoother.centre])
  simp only [degs, iInf_sum, iInf_unique, Pi.add_apply, Pi.smul_apply, Sum.elim_inl, Sum.elim_inr, Option.elim, Pi.single_apply, reduceCtorEq, ite_true, ite_false, smul_eq_mul, mul_one,
    mul_zero, add_zero]
  exact (by intros; ac_rfl : ∀ X Z A M U V : Submodule 𝕍 𝕍, X ⊓ Z ⊓ A ⊓ M ⊓ (U ⊓ V) = X ⊓ (A ⊓ V ⊓ (Z ⊓ M)) ⊓ U) _ _ _ _ _ _
end IsTest

theorem Slot.good_bot (s : Slot A E) : s.Good ⊥ :=
  ⟨inferInstance, lies_bot, fun _ => mem_keeping.2 (by simp), fun _ _ _ c m _ => ⟨0, by simp, by rw [map_zero]; exact funext fun T => (m T).1.symm⟩⟩

section
variable [Nonempty ν] {s : ι → ν → Slot A E} {Y : ι → Submodule (UltraPower R γ'.filter) (UltraPower R γ'.filter)} (h : ∀ t, IsTest (s t) (Y t))
  (c : Compatible (Function.uncurry s)) (top : ∀ t k, (s t k).Good ⊤)
include h c

private theorem step_of (r t X) (n : r ≠ t) (a : ∀ k, (s r k).Good X) (b : ∀ k, (s t k).Good X) (k) : (s r k).Good (X ⊓ Y t) :=
  (h t).step b (by convert c.comp (f := (Option.elim · (r, k) (t, ·))) (by simp [Function.Injective, Option.forall, n, n.symm]) with o; cases o <;> rfl) (a k)

include top

theorem distributive_trials : Distributive Y :=
  distributive_of (fun t X => ∀ k, (s t k).Good X) top (fun _ _ => Slot.good_bot _) (step_of h c) fun t _ _ => (h t).sup

theorem good_inf (T : Finset ι) : ∀ t ∉ T, ∀ k, (s t k).Good (T.inf Y) := by
  classical
  induction T using Finset.induction with
  | empty => simp only [Finset.inf_empty, top, implies_true]
  | insert r T n ih => exact fun t m => by rw [Finset.inf_insert, inf_comm]; exact step_of h c _ _ _ (by grind only [Finset.mem_insert]) (ih t (by grind only [Finset.mem_insert])) (ih r n)
end

theorem Arm.Ends.exists_onto (e : A.Ends w) (W : Submodule 𝕌 𝕌) [Module.Finite 𝕌 W] (l : Lies (zone A.frame {3, 4}) W) : ∃ φ : Option (Fin K.size) → 𝕌,
    (∀ r, φ r ∈ A.ring ∧ φ r ∈ (v.var γ.filter).deg K.centre ⊓ A.first.chain _ v.1 A.m.1 ⊓ (W ⊓ A.tail w K.centre)) ∧
    ∀ (s : Slot A E) X, IsTrial w (fun _ : Unit => s) (along (E.copy s.g) W) → s.Good X → X ⊓ (along (E.copy s.g) W ⊓ s.success w) ≤ ⨆ r, img X (s.β (φ r)) := by
  obtain ⟨f, g, c⟩ := exists_cores (E := E) fun _ : Unit => e
  obtain ⟨c, eq⟩ := c ()
  obtain ⟨eq, eq'⟩ := eq K.centre (by grind [Smoother.high, Smoother.centre])
  have lw := e.sites ▸ w.lies_ops (𝒰 := γ.filter) _ (.inr ⟨K.centre, rfl⟩)
  have lg r := ((c.lies r).mono e.subset)
  obtain ⟨p, pr, lp⟩ : ∃ p, Projects p (W ⊓ kernel (g ()) ⊓ (w.var _).deg K.centre) ∧ Lies (.range A.frame) p :=
    exists_projects_zone (z := {0, 2, 3, 4}) (lies_inf (lies_inf (l.mono zone_mono) (lies_iInf fun r => lies_pre lies_bot ((lg r).mono zone_mono))) (lies_span (lw.mono zone_mono)))
  have L := A.smooths.link
  have me : (v.var γ.filter).e K.centre * (A.m.var _).e K.centre ∈ v.pairRing A.first.sites _ A.m := mul_mem (L.2.1 (.inr ⟨_, rfl⟩)) (L.2.2 (.inr ⟨_, rfl⟩))
  have mp : p ∈ A.ring := le_sup_right (α := Subring _) lp
  refine ⟨fun r => p * (A.f r * ((v.var _).e K.centre * (A.m.var _).e K.centre)), fun r => ?_, fun s X h good x m => ?_⟩
  · have mem := mul_mem (L.left r) me
    have a := Ideal.mul_mem_left _ p ((A.smooths.between (A.v_L ▸ K.centre_mem) (A.m_L ▸ K.centre_mem)).2 r)
    have d : Disjoint (zone A.frame {3, 4}) (v.sites ∪ zone A.frame {0, 1}) := .union_right (A.apart.symm.mono_left zone_subset) zone_disjoint
    have b := keeping_inf (keeping_inf (keeps_apart (l.apart (A.first_lies mem) d)) (e.first_keeps c (β := .id _) ⟨rfl, fun _ _ => rfl⟩ mem))
      (keeps_apart (span_apart ((lw.mono zone_mono).apart (A.first_lies mem) d))) p pr.mem
    exact ⟨mul_mem mp (A.first_le mem), ⟨a.1.1, a.2⟩, b.1.1, eq.ge ⟨⟨a.1.2, b.2⟩, b.1.2⟩⟩
  obtain ⟨mZ, rZ, kZ⟩ := h.inner fun _ => c
  have le := (h.joined (e := id) (fun _ => A.smooths.1) (fun _ => A.first_le) (fun _ => rfl) (h.spins fun _ => good).1 mZ (by simp)
    fun k _ m => ⟨good.keeps (A.first_le m), kZ k _ m⟩).le_img (h.spins fun _ => good).2 rZ () (x := fun _ => K.centre) (y := fun _ => K.centre)
    (by simp [Pi.le_def]; grind only [Smoother.high, Smoother.centre]) (by simp [Pi.le_def]; grind only [Smoother.high, Smoother.centre])
  replace pr := pr.along (E.copy s.g)
  simp only [degs, iInf_const, inf_top_eq] at le
  simp only [kernel, along_inf, along_span, along_iInf, along_pre, along_bot, ← s.spect lp, ← s.spect (lw.mono zone_subset), ← s.spect ((lg _).mono zone_subset)] at pr
  obtain ⟨⟨dm, dw⟩, k⟩ := (eq' s).le m.2.2.2
  have fix : x * s.β ((v.var _).e K.centre * (A.m.var _).e K.centre) = x := by
    rw [s.hom.2 (A.first_le (L.2.1 (.inr ⟨_, rfl⟩))) (A.first_le (L.2.2 (.inr ⟨_, rfl⟩))), ← mul_assoc]
    exact (congrArg (· * _) ((((h.spins fun _ => good).1.1.1 ()).projects _).mul m.2.2.1.1)).trans (((mZ.1.1 ()).projects _).mul dm)
  rw [← fix]
  refine le.trans (c := pre (⨆ r, img X (s.β (p * (A.f r * ((v.var _).e K.centre * (A.m.var _).e K.centre))))) _)
    (iSup_le fun r => img_le.2 fun y m => mem_pre.2 <| Submodule.mem_iSup_of_mem r (mem_img.2 ⟨y, m.1, ?_⟩)) ⟨⟨⟨m.1, ⟨m.2.1, k⟩, dw⟩, m.2.2.1.2⟩, m.2.2.1.1, dm⟩
  rw [s.hom.2 mp (A.first_le (mul_mem (L.left r) me)), ← mul_assoc, pr.mul m.2, s.hom.2 (A.first_le (L.left r)) (A.first_le me), ← mul_assoc]
end GaussianVarieties.Descent

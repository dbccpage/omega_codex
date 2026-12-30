import Gln.GaussianModel.Varieties.CycleClasses.Multiplier
import Gln.GaussianModel.Varieties.CycleClasses.ExternalProductDefect
import Gln.GaussianModel.Varieties.CycleClasses.ApproximateResolution
import Gln.GaussianModel.Varieties.Germ.BoundedSections

set_option backward.isDefEq.respectTransparency false

set_option synthInstance.maxSize 512

noncomputable section

namespace GaussianVarieties.Class
open Filter GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Jets Function CategoryTheory Family
open Fintype (card)
open scoped GaussianVarieties.Class.Scalars

variable {R : Type} {I : Type*} [OpField R] [Algebra Qbar R] {X Y : Variety Qbar} {S : Blocks} [e : Embedded X S] {s : Stages S I} {N : I → ℝ}
  {o : Order I} {M : Family X R I}

omit e in
theorem spaced_pull [Y.Projective] (M : X.Rep R) [Spaced M] : Spaced (no_index (M.pull (X.fst Y))) := Boxes.spaced (exists_boxes_pull Y M).choose_spec.1

instance (M : X.Rep R) [Spaced M] : Spaced (no_index (M.pull (X.fst X))) := spaced_pull M

omit e in
theorem bijective_pushMap {A B : X.Rep R} {Y : Variety Qbar} (u : A ⟶ B) (f : Map X Y) [f.Linear] {g} (b : Bijective (u.part (f.deg g))) :
    Bijective ((Rep.pushMap u f).part g) := by
  rw [← (B.pushPart f g).bijective.of_comp_iff']
  convert b.comp (A.pushPart f g).bijective
  exact funext fun m => Rep.Part.ext (f.fromPush_pushMap u.mod m.1)

omit e in
theorem exists_free [Y.Projective] (M : X.Rep R) [Spaced M] (ι : Type) [Fintype ι] (a : (X.prod Y).G) :
    ∃ u : Y.freeOn R (ι → M.Part a.1) (- -a.2) ⟶ (copies (M.pull (X.fst Y)) ι a).push (X.snd Y), Bijective u.hom ∧
      ∀ (c : Y.A) v k, (X.snd Y).fromPush _ (u (c ⊗ₜ v)) k = (X.snd Y).ring c • (X.fst Y).toPull M (v k).1 := by
  obtain ⟨b, B, hb⟩ := exists_boxes_pull Y M
  let E (d d') (h : d + a.2 = d') : ((copies (M.pull (X.fst Y)) ι a).push (X.snd Y)).Part d ≃ₗ[R] ι → (M.pull (X.fst Y)).Part (a.1, d') :=
    Rep.pushPart .. ≪≫ₗ piPart .. ≪≫ₗ .piCongrRight fun _ => Rep.twistPart .. ≪≫ₗ Rep.partCongr _ (Prod.ext (zero_add _) h)
  let f : M.Part a.1 →ₗ[R] (M.pull (X.fst Y)).Part (a.1, 0) :=
    ⟨⟨fun m => ⟨_, (X.fst Y).toPull_mem m.2⟩, fun _ _ => Rep.Part.ext (map_add ..)⟩, fun r m => Rep.Part.ext (M.act_toPull _ r m.1).symm⟩
  let F := (E (-a.2) 0 (neg_add_cancel _)).symm.1 ∘ₗ f.compLeft ι
  have this (d) : Bijective ((Rep.fromFree _ F).part d) := by
    have : Module.Finite Qbar (Y.deg (d + - -a.2)) := Module.Finite.iff_fg.2 (Y.fg_deg _)
    let i := Y.O.timesPart R (ι → M.Part a.1) (d + - -a.2) ≪≫ₗ (Rep.twistPart ..).symm
    let j := E d (d + - -a.2) (by rw [neg_neg])
    have t := isTensor_pi fun _ : ι => B.part a.1 (d + - -a.2)
    have s : Surjective ((Rep.fromFree _ F).part d) := (Surjective.of_comp_iff' j.bijective _).1 <| t.span (j.1 ∘ₗ (Rep.fromFree _ F).part d).range fun v c =>
      ⟨i (v ⊗ₜ ⟨c.1, c.2⟩), funext fun k => Rep.Part.ext <| (congrFun (((X.snd Y).fromPush _).map_smulₛₗ c.1 (F v).1) k).trans <|
        Eq.trans (congrArg ((X.snd Y).ring c.1 • ·) congr(($((E _ _ (neg_add_cancel _)).apply_symm_apply (f.compLeft ι v)) k).val)) (hb ..).symm⟩
    have := Module.Finite.equiv ((Rep.powerEquiv R _ _).symm ≪≫ₗ i)
    have := Module.Projective.of_equiv ((Rep.powerEquiv R _ _).symm ≪≫ₗ i)
    refine ⟨injective_iff_linearMapRealRank.2 ?_, s⟩
    rw [linearMapRealRank_of_surjective s, realModuleDim_congr j, t.realModuleDim_eq_mul]
    rw [← realModuleDim_congr i, realModuleDim_congr (Rep.powerEquiv R _ _), realModuleDim_congr (plainPart _ ≪≫ₗ (Module.finBasis Qbar _).equivFun)]
    simp [mul_comm]
  exact ⟨Rep.fromFree _ F, ⟨(Mod.injective_iff _).2 fun d m h z => congr($((injective_iff_map_eq_zero _).1 (this d).1 ⟨m, h⟩ (Rep.Part.ext z)).val),
    (Mod.surjective_iff _).2 fun d m h => have ⟨n, k⟩ := (this d).2 ⟨m, h⟩; ⟨n.1, congr(($k).val)⟩⟩, fun c v k =>
      (congrFun (((X.snd Y).fromPush _).map_smulₛₗ c (F v).1) k).trans (congrArg ((X.snd Y).ring c • ·) congr(($((E _ _ (neg_add_cancel _)).apply_symm_apply (f.compLeft ι v)) k).val))⟩

omit e in
theorem good_push_copies [Y.Projective] (M : X.Rep R) [Spaced M] (ι : Type) [Fintype ι] {a : (X.prod Y).G} {g b} (h : Y.O.Good (g + b)) (e : a.2 = b) :
    ((copies (M.pull (X.fst Y)) ι a).push (X.snd Y)).Good g := by
  obtain ⟨u, b, -⟩ := exists_free M ι a
  rw [← Mod.good_congr u.mod b, Mod.good_twist, neg_neg, e]
  exact ClassSpace.Line.good_copies _ h

variable (X s N) in
structure Kernel where
  {tw : ℕ → ℤ}
  {c : ℕ}
  pos (i) : 0 < N i
  cx (i : I) : Cx (s.axes₂ X i).scale tw
  split (i n) : (cx i).Split c n
  card_le (p) : ∃ C ≥ 0, ∀ i, card ((cx i).V p) * s.vol i ≤ C * N i
  sheaf : I → (X.prod X).Mod
  bundle (i) : (X.prod X).Bundle (sheaf i)
  presents (i) : ∃ v, (cx i).tail.Presents (sheaf i) v

theorem exists_kernel {c C} {B : I → (X.prod X).Mod} [∀ i, Module.Finite (X.prod X).A (B i)] (C0 : 0 ≤ C) (N0 : ∀ i, 0 < N i) (h : ∀ i, IsBundle (s.axes₂ X i) c (C * (N i / s.vol i)) (B i)) :
    ∃ K : Kernel X s N, K.sheaf = B := by
  obtain ⟨tw, H⟩ := exists_split_complex_presents (Fin ((S.prod S).width + 1)) c
  choose L a b l using fun i => H (h i) (mul_nonneg C0 (div_pos (N0 i) (s.vol_pos i)).le)
  exact ⟨⟨N0, L, a, fun p => ⟨(card (Fin ((S.prod S).width + 1)) + 1) ^ (p + 1) * C, by positivity, fun i => (le_div_iff₀ (s.vol_pos i)).1 ((l i p).trans_eq (by ring))⟩,
    B, fun i => bundle_of (h i), b⟩, rfl⟩

variable (X s) in
theorem eventually_good_structureSheaf : ∀ᶠ j : ℤ in atTop, ∀ i v, X.O.Good (j • (s.axes X i).deg + e.unit v) := by
  rw [← Nat.map_cast_int_atTop]
  exact (eventually_goodFrom X X.O).mono fun a h i v => by rw [natCast_zsmul]; exact h _ (s.pos i) v

variable (X s) in
theorem exists_dim_plain (j : ℤ) : ∃ C ≥ 0, ∀ i, dim (plain X) (j • (s.axes X i).deg) ≤ C * s.vol i := by
  obtain ⟨C, C0, h⟩ := e.exists_finrank_le fun _ => j
  refine ⟨C, C0.le, fun i => le_trans ?_ (h _ (j • fun k => (s.u i k : ℤ)) (s.pos i) (by simp))⟩
  rw [map_zsmul, dim, realModuleDim_congr (plainPart _ ≪≫ₗ (Module.finBasis Qbar _).equivFun)]
  simp; rfl

theorem Family.EventuallyRegularSections.of_cone (h : ∀ᶠ j : ℤ in atTop, ∀ i v, (M i).Good (j • (s.axes X i).deg + e.unit v)) : M.EventuallyRegularSections (s.axes X) :=
  h.mono fun _ h i => by simpa only [unit_zero, add_zero] using h i 0

theorem Family.Regular.window (h : M.Regular o (s.axes X)) (n : ℤ) :
    ∀ᶠ g in atTop, ∀ j, |j| ≤ n → o fun i => defect (M.twist (s.axes X) g i) (s.axes X i).form (j • (s.axes X i).deg) :=
  have ⟨j₀, h⟩ := eventually_atTop.1 h
  (eventually_ge_atTop (j₀ + n)).mono fun g l j b => by simpa [add_smul] using h (j + g) (by grind)

theorem Family.Small.window (h : M.Small o (s.axes X)) (n : ℤ) : ∀ᶠ g in atTop, ∀ j, |j| ≤ n → o fun i => dim (M.twist (s.axes X) g i) (j • (s.axes X i).deg) :=
  have ⟨j₀, h⟩ := eventually_atTop.1 h
  (eventually_ge_atTop (j₀ + n)).mono fun g l j b => by simpa [add_smul] using h (j + g) (by grind)

variable (X R) in
@[irreducible] def margin : ℕ := (exists_defect_box X X R).choose

namespace Kernel
variable (K : Kernel X s N) (M)

abbrev free (p : ℕ) : Family X R I := ⟨fun i => (term ((M i).pull (X.fst X)) (K.cx i) p).push (X.snd X)⟩

abbrev syzygy (p : ℕ) : Family X R I := ⟨fun i => (syz ((M i).pull (X.fst X)) (K.cx i) p).push (X.snd X)⟩

abbrev conv : Family X R I := K.syzygy M 1

abbrev homology (p : ℕ) : Family X R I := ⟨fun i => (Rep.ker (toTerm ((M i).pull (X.fst X)) (K.cx i) p)).push (X.snd X)⟩

variable {M}

theorem times (p : ℕ) {f : I → ℝ} (h : o.times s.vol f) (f0 : ∀ i, 0 ≤ f i) : o.times N fun i => card ((K.cx i).V p) * f i := by
  obtain ⟨C, C0, l⟩ := K.card_le p
  refine ⟨_, o.mul C0 ((o.times_iff s.vol_pos).1 h), fun i => ?_⟩
  exact (mul_le_mul_of_nonneg_right ((le_div_iff₀ (s.vol_pos i)).2 (l i)) (f0 i)).trans_eq (by ring)

omit K in
theorem _root_.GaussianVarieties.Class.times_plain {f : I → ℝ} (h : o f) (f0 : ∀ i, 0 ≤ f i) (j : ℤ) : o.times s.vol fun i => f i * dim (plain X) (j • (s.axes X i).deg) :=
  have ⟨_, C0, l⟩ := exists_dim_plain X s j
  ⟨_, o.mul C0 h, fun i => (mul_le_mul_of_nonneg_left (l i) (f0 i)).trans_eq (by ring)⟩

include K in
theorem pos_le (i) : 0 ≤ N i := (K.pos i).le

theorem small_free_of (p) (h : o fun i => dim (M i) (K.tw p • (s.axes X i).deg)) : (K.free M p).Small (o.times N) (s.axes X) := .of_forall fun j => Order.le _
  (K.times p (times_plain (X := X) h (fun _ => dim_nonneg ..) (j + K.tw p)) fun _ => mul_nonneg (dim_nonneg ..) (dim_nonneg ..)) fun i => le_of_eq <| by
    rw [dim_push, dim_copies]
    exact congrArg _ ((Boxes.dim (exists_boxes_pull X _).choose_spec.1 ..).trans (congrArg₂ _ (congrArg _ (zero_add _)) (congrArg _ (add_smul ..).symm)))

theorem small_free (h : M.Small o (s.axes X)) (p) : ∀ᶠ g in atTop, (K.free (M.twist (s.axes X) g) p).Small (o.times N) (s.axes X) :=
  (h.window |K.tw p|).mono fun _ h => K.small_free_of p (h _ le_rfl)

theorem small_conv (h : M.Small o (s.axes X)) : ∀ᶠ g in atTop, (K.conv (M.twist (s.axes X) g)).Small (o.times N) (s.axes X) :=
  (K.small_free h 1).mono fun _ h => h.of_le fun _ => dim_le_of_surjective (Rep.pushMap (Rep.toCoker _) _) ((X.snd X).pushMap_surjective (Submodule.mkQ_surjective _))

omit K in
theorem _root_.GaussianVarieties.Class.defect_pull {m q : ℤ} (h : ∀ j, |j| ≤ m + margin R X → o fun i => defect (M i) (s.axes X i).form (j • (s.axes X i).deg)) (hq : |q| ≤ m) :
    ∀ᶠ j : ℤ in atTop, o.times s.vol fun i => defect ((M i).pull (X.fst X)) (s.axes₂ X i).form ((X.snd X).deg (j • (s.axes X i).deg) + q • (s.axes₂ X i).deg) := by
    obtain ⟨C, C0, H⟩ := (exists_defect_box X X R).choose_spec
    unfold margin at h
    generalize (exists_defect_box X X R).choose = n at h H
    obtain ⟨j₀, good⟩ := eventually_atTop.1 (eventually_good_structureSheaf X s)
    filter_upwards [eventually_ge_atTop (j₀ + n - q)] with j l
    obtain ⟨ε, small, le⟩ := (o.times s.vol).window (.Icc (-n : ℤ) n ×ˢ .Icc (-n : ℤ) n) (fun _ _ => mul_nonneg (defect_nonneg ..) (dim_nonneg ..)) fun a m =>
      times_plain (X := X) (h (q + a.1) (by simp at m; grind)) (fun _ => defect_nonneg ..) (j + q + a.2)
    refine Order.le _ (Order.mul _ C0 small) fun i => H (exists_boxes_pull X _).choose_spec.1 _ (0 + q • (s.axes X i).deg) (j • (s.axes X i).deg + q • (s.axes X i).deg) _
      fun a b x y => ?_
    have := le i (a, b) (by simp only [Finset.mem_product, Finset.mem_Icc, ← abs_le, x, y, and_self])
    refine ⟨le_of_eq_of_le ?_ this, le_of_eq_of_le ?_ ((mul_nonneg (defect_nonneg ..) (dim_nonneg ..)).trans this)⟩
    · exact congrArg₂ (defect (M i) (s.axes X i).form · * dim (plain X) ·) (show _ + a • (s.axes X i).deg = _ by module) (show _ + b • (s.axes X i).deg = _ by module)
    · refine mul_eq_zero_of_left (defect_of_good (s.axes X i) fun m => ?_) _
      convert good (j + q + b + m) (by grind) i 0 using 1
      rw [unit_zero]; exact show _ + b • (s.axes X i).deg + _ = _ by module

def radius (p : ℕ) : ℤ := card (Fin ((S.prod S).width + 1)) * K.c + ∑ r ∈ .range p, |K.tw r|

theorem exists_error {p} {M : Family (X.prod X) R I} {d : I → (X.prod X).G}
    (h : ∀ q, |q| ≤ K.radius p → o.times s.vol fun i => defect (M i) (s.axes₂ X i).form (d i + q • (s.axes₂ X i).deg)) :
    ∃ ε : I → ℝ, (o.times N fun i => loss (Fin ((S.prod S).width + 1)) K.c * (2 * ε i)) ∧ ∀ i, ∀ r < p, ∀ q : ℤ, |q| ≤ card (Fin ((S.prod S).width + 1)) * K.c →
      card ((K.cx i).V r) * defect (M i) (s.axes₂ X i).form (d i + (q + K.tw r) • (s.axes₂ X i).deg) ≤ ε i := by
  obtain ⟨ε, small, le⟩ := (o.times N).window (.range p ×ˢ .Icc (-K.radius p) (K.radius p)) (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (defect_nonneg ..)) fun a m =>
    K.times a.1 (h a.2 (abs_le.2 (Finset.mem_Icc.1 (Finset.mem_product.1 m).2))) fun _ => defect_nonneg ..
  exact ⟨ε, Order.mul _ (loss_pos K.c).le (Order.mul _ zero_le_two small), fun i r m q l => le i (r, _) (Finset.mem_product.2 ⟨Finset.mem_range.2 m, Finset.mem_Icc.2 <|
    abs_le.1 ((abs_add_le ..).trans (add_le_add l (Finset.single_le_sum (f := (|K.tw ·|)) (by simp) (Finset.mem_range.2 m))))⟩)⟩

theorem small_ker_toTerm {p} {M : Family (X.prod X) R I} {d : I → (X.prod X).G}
    (h : ∀ q, |q| ≤ K.radius (p + 3) → o.times s.vol fun i => defect (M i) (s.axes₂ X i).form (d i + q • (s.axes₂ X i).deg)) :
    o.times N fun i => dim (Rep.ker (toTerm (M i) (K.cx i) p)) (d i) :=
  have ⟨_, small, le⟩ := K.exists_error h
  Order.le _ small fun i => dim_ker_toTerm _ (K.split i) fun r _ => le i r (by grind)

theorem small_window (p) (h : ∀ j, |j| ≤ K.radius (p + 3) + margin R X → o fun i => defect (M i) (s.axes X i).form (j • (s.axes X i).deg)) :
    (K.homology M p).Small (o.times N) (s.axes X) :=
  ((eventually_all_finset (.Icc (-K.radius (p + 3)) _)).2 fun _ l => defect_pull h (abs_le.2 (Finset.mem_Icc.1 l))).mono fun _ h =>
    Order.le _ (K.small_ker_toTerm (p := p) (M := ⟨fun i => (M i).pull (X.fst X)⟩) fun q l => h q (Finset.mem_Icc.2 (abs_le.1 l))) fun _ => (dim_push ..).le

theorem small_homology (h : M.Regular o (s.axes X)) (p) : ∀ᶠ g in atTop, (K.homology (M.twist (s.axes X) g) p).Small (o.times N) (s.axes X) :=
  (h.window _).mono fun _ => K.small_window p

theorem good_free (p) : ∀ᶠ j : ℤ in atTop, ∀ i v, (K.free M p i).Good (j • (s.axes X i).deg + e.unit v) :=
  ((tendsto_atTop_add_const_right _ (K.tw p) tendsto_id).eventually (eventually_good_structureSheaf X s)).mono fun j h i v => by
    have k : X.O.Good (j • (s.axes X i).deg + e.unit v + K.tw p • (s.axes X i).deg) := by rw [add_right_comm, ← add_smul]; exact h i v
    exact good_push_copies (M i) ((K.cx i).V p) (a := K.tw p • (s.axes₂ X i).deg) k rfl

theorem free_honest_axes (p) : (K.free M p).EventuallyRegularSections (s.axes X) := .of_cone (K.good_free p)

theorem convolution_of_regular (h : M.EventuallyRegularSections (s.axes X)) : ∀ᶠ g in atTop, (∀ᶠ j : ℤ in atTop, ∀ i v, (K.conv (M.twist (s.axes X) g) i).Good (j • (s.axes X i).deg + e.unit v)) ∧
    ∀ i, (K.conv (M.twist (s.axes X) g) i).cl = CorrespondenceSpace.app (ClassSpace.ord R (K.sheaf i)) (ClassSpace.twist (g • (s.axes X i).deg) (M i).cl) := by
  filter_upwards [(eventually_all_finset (.Iic (2 + (X.prod X).width))).2 fun p _ => h.twist (K.tw p)] with g hg
  have sh (i) := ClassSpace.Line.pull_fst_cl (Y := X) ((h.isSheaf s.ample i).twist (g • (s.axes X i).deg))
  have key : ∀ᶠ j : ℤ in atTop, ∀ i v, (K.conv (M.twist (s.axes X) g) i).Good (j • (s.axes X i).deg + e.unit v) ∧
      (K.conv (M.twist (s.axes X) g) i).cl = CorrespondenceSpace.app (ClassSpace.ord R (K.sheaf i)) (ClassSpace.twist (g • (s.axes X i).deg) (M i).cl) := by
    filter_upwards [(eventually_all_finset (.Iic (2 + (X.prod X).width))).2 fun p _ =>
      (tendsto_atTop_add_const_right _ (K.tw p) tendsto_id).eventually (eventually_good_structureSheaf X s)] with j hj i v
    let E := syz (((M i).twist (g • (s.axes X i).deg)).pull (X.fst X)) (K.cx i) 1
    have G (n : ℕ) : E.Good ((X.snd X).deg (j • (s.axes X i).deg + e.unit v + n • e.unit (s.u i))) := good_syzygy (K.split i) (sh i).1 fun p l =>
      (ClassSpace.Line.pullBox X _).good (Mod.good_twist.2 (by
        convert Mod.good_twist.1 (hg p (by simpa) i) using 1; exact show 0 + K.tw p • (s.axes X i).deg + _ = _ by abel)) (by
        convert hj p (by simpa) i (v + n • s.u i) using 1
        rw [unit_add, unit_nsmul, id]; exact show j • _ + _ + _ + K.tw p • (s.axes X i).deg = _ by module)
    have r : E.RegularFrom ((X.snd X).deg (e.unit (s.u i))) ((X.snd X).deg (j • (s.axes X i).deg + e.unit v)) := fun n =>
      (Rep.Fine.of_good (G n) inferInstance inferInstance).cast (by rw [map_add, map_nsmul])
    have pol := e.polarises (s.pos i)
    have b (n) := bijective_pushMap E.toH (X.snd X) (Rep.bijective_toCohomology_part (G n))
    refine ⟨(good_of_ray _ pol.ample b).2 (r.push _ pol (generated_unit X _)).1.good, (Rep.like_of_ray _ pol.ample b).cl.trans ?_⟩
    rw [← ClassSpace.push_cl _ (isSheaf_syzygy (K.split i) (sh i).1 1) pol r, CorrespondenceSpace.app_def, ClassSpace.twist_cl, (sh i).2, ← ClassSpace.times_eq_mul (K.bundle i), ClassSpace.times_cl (K.bundle i) (sh i).1]
    exact congrArg _ (syzygy_zero_like_tensor _ (K.presents i).choose_spec).cl
  exact ⟨key.mono fun _ h i v => (h i v).1, fun i => (key.exists.choose_spec i 0).2⟩

theorem eventually_honest_conv_twist (h : M.EventuallyRegularSections (s.axes X)) : ∀ᶠ g in atTop, (K.conv (M.twist (s.axes X) g)).EventuallyRegularSections (s.axes X) :=
  (K.convolution_of_regular h).mono fun _ h => .of_cone h.1

abbrev map {A B : Family X R I} (u : ∀ i, A i ⟶ B i) (g : ℤ) (i) : K.conv (A.twist (s.axes X) g) i ⟶ K.conv (B.twist (s.axes X) g) i :=
  Rep.pushMap (syzygyMap _ (Rep.pullMap (Rep.twistMap (u i) _) _) 1) _

variable {A B C : Family X R I} {u : ∀ i, A i ⟶ B i} {v : ∀ i, B i ⟶ C i} (ex : ∀ i, Exact (u i).hom (v i).hom ∧ Surjective (v i).hom)
include ex

theorem exact (g i) : Exact (K.map u g i).hom (K.map v g i).hom ∧ Surjective (K.map v g i).hom :=
  (syzygyMap_exact (K.cx i) (u := Rep.pullMap (Rep.twistMap (u i) _) _) (v := Rep.pullMap (Rep.twistMap (v i) _) _) ((X.fst X).pullLin_exact (ex i).1 (ex i).2)
    ((X.fst X).pullLin_surjective (ex i).2) 1).imp (X.snd X).pushMap_exact (X.snd X).pushMap_surjective

theorem small_ker (r : A.Regular o (s.axes X)) (h : Small o (s.axes X) ⟨fun i => Rep.ker (u i)⟩) :
    ∀ᶠ g in atTop, Small (o.times N) (s.axes X) ⟨fun i => Rep.ker (K.map u g i)⟩ := by
  filter_upwards [K.small_homology r 0, K.small_free h 0] with g a b
  refine a.of_le_add b fun i d => ?_
  let U := Rep.pullMap (Rep.twistMap (u i) (g • (s.axes X i).deg)) (X.fst X)
  let V := Rep.pullMap (Rep.twistMap (v i) (g • (s.axes X i).deg)) (X.fst X)
  have e₁ : Exact U.hom V.hom := (X.fst X).pullLin_exact (ex i).1 (ex i).2
  have e₂ : Surjective V.hom := (X.fst X).pullLin_surjective (ex i).2
  have D (M : X.Rep R) (a) : dim (M.pull (X.fst X)) a = dim M a.1 * dim (plain X) a.2 := Boxes.dim (exists_boxes_pull X _).choose_spec.1 ..
  have t : dim (K.free (Family.twist (s.axes X) ⟨fun i => Rep.ker (u i)⟩ g) 0 i) d = dim (Rep.ker (termMap (K.cx i) U 0)) ((X.snd X).deg d) := by
    rw [dim_ker_of_exact (termMap_exact _ e₁ e₂ 0), dim_push, dim_copies, dim_copies, dim_copies, dim_copies, D, D, D, D, dim_twist, dim_twist, dim_twist, dim_twist,
      dim_ker_of_exact (ex i)]
    ring
  rw [t, dim_ker_of_exact (K.exact ex g i), dim_push, dim_push, dim_push, dim_push, ← dim_ker_of_exact (syzygyMap_exact _ e₁ e₂ 1), dim_ker, dim_ker, dim_ker]
  generalize (X.snd X).deg d = d
  have c : (termMap (K.cx i) U 0).part d ∘ₗ (toTerm _ _ 0).part d = (toTerm _ _ 0).part d ∘ₗ (syzygyMap (K.cx i) U 1).part d :=
    LinearMap.ext fun m => Rep.Part.ext (Quot.inductionOn (motive := fun m => termMap (K.cx i) U 0 (toTerm _ _ 0 m) = toTerm _ _ 0 (syzygyMap (K.cx i) U 1 m)) m.1
      fun m => (step_termMap _ U m).symm)
  have := linearMapRealRank_frobenius ((termMap (K.cx i) U 0).part d) .id ((toTerm _ _ 0).part d)
  rw [LinearMap.comp_id, LinearMap.id_comp, c, linearMapRealRank_of_injective (f := .id) injective_id] at this
  unfold dim
  linarith [linearMapRealRank_comp_le_right ((toTerm _ _ 0).part d) ((syzygyMap (K.cx i) U 1).part d)]

omit ex in
theorem res {m y} (h : Res o (s.axes X) m M y) : ∀ᶠ g in atTop, Res (o.times N) (s.axes X) m (K.conv (M.twist (s.axes X) g))
    fun i => CorrespondenceSpace.app (ClassSpace.ord R (K.sheaf i)) (ClassSpace.twist (g • (s.axes X i).deg) (y i)) := by
  induction h with
  | zero h => exact ((K.convolution_of_regular h).and (K.eventually_honest_conv_twist h)).mono fun _ h => (Res.zero h.2).cast h.1.2
  | succ u v r b ex t ih =>
    filter_upwards [ih, K.convolution_of_regular b, K.eventually_honest_conv_twist b, K.small_ker ex r.regular t] with g ih c b t
    exact (Res.succ _ _ ih b (K.exact ex g) t).cast fun i => by rw [c.2, map_sub, map_sub]

end Kernel

end GaussianVarieties.Class

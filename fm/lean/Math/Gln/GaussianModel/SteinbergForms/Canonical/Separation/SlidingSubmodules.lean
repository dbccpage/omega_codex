import Gln.GaussianModel.SteinbergForms.Canonical.Separation.ToricDivisorSliding
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Flags.Lelong

noncomputable section
namespace SteinbergForms.Canonical.Labels
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology Filling PairedFactors FunctionFieldWithConstants
open SteinbergRankThree (Bop)
open Filling.Divisor (deg std)
open Cover (Framed)
open Cover.Lengths (Reads value)
open Cover.Points (toric above productValuationModule ray std_toric)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)

variable {K : Lin} [Tensor K] [ValuedField K] {I ι P : Type} [Finite ι]

structure IsNearlyContainedModule (l : Filter I) (ν : I → ℝ) (M N : I → K.Mod ι) : Prop where
  nonneg (i) : 0 ≤ ν i
  within (i) : M i ≲ N i
  small : Small l ν fun i => len (M i) (N i)

namespace IsNearlyContainedModule
variable {l : Filter I} {ν : I → ℝ} {M N M' N' : I → K.Mod ι} (h : IsNearlyContainedModule l ν M N)
include h

theorem mono (a : ∀ i, M' i ≤ M i) (b : ∀ i, N i ≤ N' i) : IsNearlyContainedModule l ν M' N' := ⟨h.1, fun i => (h.2 i).mono (a i) (b i), h.3.mono fun i => len_mono (a i) (b i) (h.2 i)⟩

theorem trans (k : IsNearlyContainedModule l ν N N') : IsNearlyContainedModule l ν M N' := ⟨h.1, fun i => (h.2 i).trans (k.2 i), (h.3.add k.3).mono fun i => len_triangle _ _ _ (h.2 i) (k.2 i)⟩

theorem sup (k : IsNearlyContainedModule l ν M' N') : IsNearlyContainedModule l ν (fun i => M i ⊔ M' i) fun i => N i ⊔ N' i :=
  ⟨h.1, fun i => (h.2 i).sup_sup (k.2 i), (h.3.add k.3).mono fun i => len_sup_sup _ _ _ _ (h.2 i) (k.2 i)⟩

theorem inf (k : IsNearlyContainedModule l ν M' N') : IsNearlyContainedModule l ν (fun i => M i ⊓ M' i) fun i => N i ⊓ N' i :=
  ⟨h.1, fun i => (h.2 i).inf_inf (k.2 i), (h.3.add k.3).mono fun i => len_inf_inf _ _ _ _ (h.2 i) (k.2 i)⟩

theorem same (A : I → K.Mod ι) : IsNearlyContainedModule l ν A A := ⟨h.1, fun _ => .rfl, h.3.mono (by simp [len_nonneg])⟩

end IsNearlyContainedModule

variable {T : Set Site} {θ r : ℝ} [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {w : Fin 2 → ℝ} {D : Filling.Divisor n} {G : DimGroup} [MulAction G P]
  {V : Variety K G P} {pt : Y.Pt → P} {F : Framed Y V pt} {𝓐 : FunctionFieldWithConstants K Y.Pt} {A B : K.Mod (Fin (Y.dim (std n w)))} {A' B' : K.Mod (Fin (Y.dim (std n (w + 1))))}
set_option linter.unusedSectionVars false

@[gcongr] theorem Side.null_mono (σ : Side F w T) {ψ} (l : θ ≤ r) : σ.null r ψ ≤ σ.null θ ψ := lift_mono (sup_le_sup_right (ball_le_ball l) _)

theorem Side.copy_within (σ : Side F w T) (o : Lies Tᶜ A) (b : A ≲ ball 0) (X θ ψ) : σ.copy A ≲ X ⊔ σ.null θ ψ :=
  have ⟨_, k⟩ := within_ball_iff.1 b; torsion (σ.copy_le k o) (le_sup_of_le_right ball_le_lift)

variable (F T) in
structure Slides (A : K.Mod (Fin (Y.dim (std n w)))) (A' : K.Mod (Fin (Y.dim (std n (w + 1))))) : Prop where
  lies : Lies Tᶜ A
  lies' : Lies Tᶜ A'
  bdd : A ≲ ball 0
  bdd' : A' ≲ lat (Y.frame _)
  small {σ : Side F w T} {l} : σ.Good l → ∀ θ ≥ 1, Small l (ν F ·.ψ) fun v => len (σ.copy A) (v.times A' ⊔ σ.null θ v.ψ)

namespace Slides

theorem le (h : Slides T F A A') {σ : Side F w T} {l} (g : σ.Good l) (θ) : IsNearlyContainedModule l (ν F ·.ψ) (fun _ => σ.copy A) fun v => v.times A' ⊔ σ.null θ v.ψ :=
  IsNearlyContainedModule.mono ⟨fun _ => ν_nonneg .., fun _ => σ.copy_within h.lies h.bdd .., h.small g _ (le_max_right θ 1)⟩ (fun _ => le_rfl) fun _ => by gcongr; simp

theorem limit {σ : Side F w T} {l : Filter σ.View} (o : Lies Tᶜ A') (h : ∀ ε > 0, ∃ B, Lies Tᶜ B ∧ B ≲ ball 0 ∧ len B (A' ⊔ ball θ) ≤ ε ∧
      IsNearlyContainedModule l (ν F ·.ψ) (fun _ => σ.copy A) fun v => v.times B ⊔ σ.null θ v.ψ) :
    Small l (ν F ·.ψ) fun v => len (σ.copy A) (v.times A' ⊔ σ.null θ v.ψ) := fun ε p => by
  obtain ⟨B, u, b, e, h⟩ := h _ (half_pos p)
  filter_upwards [h.3 _ (half_pos p)] with v s
  replace b : B ≲ A' ⊔ ball θ := by within
  have k : v.times B ≲ v.times (A' ⊔ ball θ) := by have := v.on; rw [v.times_eq u, v.times_eq (by sites)]; exact .product .rfl b
  have l : v.times (A' ⊔ ball θ) ⊔ σ.null θ v.ψ ≤ v.times A' ⊔ σ.null θ v.ψ := by
    rw [v.times_sup o (by simp), sup_assoc, sup_eq_right.2 (show _ ≤ σ.null θ v.ψ from (v.times_le le_rfl).trans ball_le_lift)]
  grw [len_mono_right _ l ((h.2 v).trans (k.sup_sup .rfl)), len_triangle _ _ _ (h.2 v) (k.sup_sup .rfl), s, len_sup_right _ _ _ k, v.len_times u (by sites) b, e, v.rk_le]
  exacts [by linarith, rk_nonneg _]

theorem sup (h : Slides T F A A') (k : Slides T F B B') : Slides T F (A ⊔ B) (A' ⊔ B') :=
  ⟨Class.sup _ h.1 k.1, Class.sup _ h.2 k.2, h.3.sup k.3, h.4.sup k.4, fun {σ _} g θ _ => (((h.le g θ).sup (k.le g θ)).mono
    (fun _ => by rw [Side.copy, Hom.map_sup, sup_product (σ.apart_copy h.1) (σ.apart_copy k.1)]; rfl) fun v => by rw [v.times_sup h.2 k.2, ← sup_sup_distrib_right]).3⟩

protected theorem twist (h : Slides T F A A') (t) : Slides T F (twist t A) (twist t A') := by
  obtain ⟨_, _, _, _, -⟩ := id h
  refine ⟨by sites, by sites, by within, by within, fun {σ _} g θ _ => (h.le g (-t + θ)).3.mono fun v => ?_⟩
  rw [← len_twist t _ _ ((h.le g (-t + θ)).2 v)]; simp [Side.copy, Side.null]

theorem act (h : Slides T F A A') {a : Bop K} (o : a.On (Y.sites ∪ T)ᶜ) (i : a.lattice ≤ ball 0) :
    Slides T F ((diag _ (Bop.val a)).act A) ((diag _ (Bop.val a)).act A') := by
  have on (ι) [Finite ι] : On (Y.sites ∪ T)ᶜ (diag ι (Bop.val a)).graph := Class.HasMap.comp (.ofMat _) (.comp (.right o) (.ofMat _))
  refine ⟨Lies.act h.1 (On.mono (on _) (by simp)), Lies.act h.2 (On.mono (on _) (by simp)), (h.3.act _).trans_le (diag_act_le o (by simp) i),
    (h.4.act _).trans_le (diag_act_le o (lies_lat.2 (On.inl (Y.on_frame _))) i), fun {σ _} g θ _ => (h.le g θ).3.mono fun v => ?_⟩
  have b := (h.le g θ).2 v
  refine (len_mono ?_ ?_ (b.act _)).trans (len_act_le (diag _ (Bop.val a)) _ _ b)
  · rw [Side.copy, move_act, show (perm σ.g).onMap (diag _ (Bop.val a)) = _ from Lin.Map.graph_injective ((Hom.map_graph ..).symm.trans (On.fixed (on _) σ.fix)),
      ← act_product _ _ _ (lies_img (std_le σ.one_le)) (On.mono (on _) (by simp)) (σ.lies_move h.1)]
    refine le_of_eq ?_; congr 1; ext; simp [diag_apply]
  rw [act_sup]
  refine sup_le_sup (le_inf ((act_mono _ inf_le_left).trans (diag_act_le o (Class.left _ (lies_sub.2 (On.inr v.on))) i)) ((act_mono _ inf_le_right).trans_eq ?_)) (diag_act_le o σ.lies_null i)
  rw [← act_right]; congr 1; ext; simp [diag_apply]

theorem inf (h : Slides T F A A') (k : Slides T F B B') : Slides T F (A ⊓ B) (A' ⊓ B') := by
  obtain ⟨o, _, _, a, -⟩ := id h
  obtain ⟨u, _, _, b, -⟩ := id k
  have := a.trans_le (lat_le_ball _)
  refine ⟨by sites, by sites, by within, by within, fun {σ l} g θ one => limit (by sites) fun ε p => ?_⟩
  obtain ⟨c, big⟩ := a.sup b
  obtain ⟨Θ, small, le, pos⟩ := (((Cover.Flags.tendsto_len_inf A' B' (A' ⊓ B' ⊔ ball θ)).eventually_le_const ((len_of_le le_sup_left).trans_lt p)).and
    ((eventually_ge_atTop θ).and (eventually_gt_atTop (-c)))).exists
  have f : IsNearlyContainedModule l (ν F ·.ψ) (fun v => v.times (twist (-c) (lat (Y.frame _))) ⊓ σ.null Θ v.ψ) fun _ => ball Θ := by
    have i (v : σ.View) : v.times (lat (Y.frame _)) ⊓ σ.null (c + Θ) v.ψ ≤ ball 0 := inf_le_left.trans (v.times_le (lat_le_ball _))
    refine ⟨fun _ => ν_nonneg .., fun v => by simpa [Side.null] using torsion ((twist (-c)).mono (i v) |>.trans (twist_ball ..).le) (le_refl (ball Θ)),
      ((g.basis (c + Θ)).mul (Y.rk_frame_pos (D := std n (w + 1)) (by simpa using Filling.Divisor.ample_std.add_left σ.ample.nonneg))).mono fun v =>
        (v.faithful_null (by linarith)).trans' ?_⟩
    rw [dep_eq (i v), ← len_twist (-c) _ _ (torsion (i v) le_sup_left)]; simp [Side.null]
  refine ⟨_, by sites, by within, small, ((h.le g Θ).inf (k.le g Θ)).mono (fun _ => le_inf (σ.copy_mono inf_le_left (by sites) o) (σ.copy_mono inf_le_right (by sites) u))
    (fun _ => le_rfl) |>.trans ((((f.same (·.times A')).inf ((f.same (·.times B')).sup f)).sup (f.same (σ.null Θ ·.ψ))).mono (fun v => ?_) fun v => sup_le_sup ?_ (σ.null_mono le))⟩
  · have l {X} (l : X ≤ A' ⊔ B') := v.times_mono (l.trans (twist_le_iff.1 big))
    rw [inf_comm _ (σ.null ..), ← sup_inf_assoc_of_le _ (l le_sup_right), sup_comm (v.times A'), sup_inf_assoc_of_le _ le_sup_right, sup_comm]
    exact sup_le_sup_right (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans (l le_sup_left)))) _
  rw [v.times_inf]
  refine le_inf inf_le_left (inf_le_inf inf_le_left (sup_le (inf_le_right.trans (by gcongr; simp)) (by grw [← le_sup_right]; simp)))

variable (h : Untrapped F 𝓐) (d : Disjoint Y.sites T)
include h d

theorem piece (t : D ∈ toric n) (amp : D.Ample) (l : D ≤ std n w) {E} (e : D + std n 1 = E) : Slides T F (img Y D (std n w) 1) (img Y E _ 1) := by
  subst e
  have k : D + std n 1 ≤ std n (w + 1) := by simpa
  have i := (ToricFrameIntegralForm.one (Y := Y) t (std_toric _) l).le_ball
  have o := Lies.compl (lies_img (Y := Y) l) d.symm
  refine ⟨o, Lies.compl (lies_img k) d.symm, i.within, (ToricFrameIntegralForm.one (add_mem t (std_toric _)) (std_toric _) k).le_lat.within, fun {σ _} g θ one => (g.frame h one t amp l).mono fun v => ?_⟩
  rw [dep_eq (σ.copy_le i o), sup_eq_right (a := ball θ).2 (le_sup_of_le_right ball_le_lift)]

protected theorem above {Γ : Type} [Group Γ] (𝒯 : Y.Toric Γ) (amp : (std n w).Ample) (p : 0 ≤ r) (t) : Slides T F (above (ray 𝒯 r) (std n w) t) (above (ray 𝒯 r) _ t) := by
  suffices h : Slides T F (above (ray 𝒯 r) (std n w) 0) (above (ray 𝒯 r) _ 0) by simpa using h.twist t
  have o (D t) : Lies Tᶜ (above (ray 𝒯 r) D t) := by have := (ray 𝒯 r).lies_lattice D; unfold above; sites
  refine ⟨o .., o .., Cover.Points.above_bounded .., .inf (Cover.Points.above_le _).within (Cover.Points.above_bounded ..), fun {σ l} g θ _ => limit (o ..) fun ε e => ?_⟩
  obtain ⟨δ, z, nar, small⟩ := ((eventually_all.2 fun k => eventually_le_nhds (amp k)).and
    (((by fun_prop : Continuous fun δ => 2 * δ * r * rk (Y.frame (std n (w + 1)))).tendsto 0).eventually_le_const (u := ε) (by simpa))).exists_gt
  refine ⟨above (ray 𝒯 r) _ (-(2 * δ * r)), o .., Cover.Points.above_bounded .., (len_mono_right _ le_sup_left (Cover.Points.above_within ..)).trans
    (by rw [Cover.Points.len_above _ (neg_nonpos.2 (by positivity))]; simpa), ?_⟩
  rw [← Y.act_self (Cover.Points.above_le (D := std n w) (ray 𝒯 r))]
  refine (pieces (η := fun _ => δ) (Cover.Points.graded_deep 𝒯 fun _ => r)
    (Q := fun M => Lies Tᶜ M ∧ IsNearlyContainedModule l (ν F ·.ψ) (fun _ => σ.copy M) fun v => v.times (above (ray 𝒯 r) _ (-(2 * δ * r))) ⊔ σ.null θ v.ψ)
    ⟨by simp, (((piece h d (std_toric w) amp le_rfl rfl).le g θ).same ⊥).mono (by simp [Side.copy]) fun _ => bot_le⟩
    (fun A a B b => ⟨Class.sup _ a.1 b.1, (a.2.sup b.2).mono (fun _ => by rw [Side.copy, Hom.map_sup, sup_product (σ.apart_copy a.1) (σ.apart_copy b.1)]; rfl) (by simp)⟩)
    (fun _ => z) (fun D t k e => ?_) (std_toric w) le_rfl nar).2
  have u := Lies.act (o D 0) (On.compl (on_one k) d.symm)
  have s := (piece h d t (by simp [Filling.Divisor.Ample, e, z]) k rfl).twist ((ray 𝒯 r).height D - 2 * δ * r)
  have top : D + std n 1 ≤ std n (w + 1) := by simpa
  refine ⟨u, (s.le g θ).mono (fun _ => σ.copy_mono ?_ u s.1) fun v => sup_le_sup_right (v.times_mono ?_) _⟩
  · rw [img_eq (.one k), ← act_twist, ← above_gauss t, ← Cover.Points.ray_zero 𝒯]
    exact act_mono _ (Cover.Points.above_le_above 𝒯 (e ▸ fun _ => z.le) (by simp [Cover.Points.height_ray 𝒯 t 0, e, p]; linarith))
  replace t := add_mem t (std_toric 1)
  rw [img_eq (.one top), ← act_twist, ← above_gauss t, ← Cover.Points.ray_zero 𝒯]
  exact (act_mono _ (Cover.Points.above_le_ray 𝒯 t (fun _ => by simp [e]; positivity) p (by simp))).trans ((Cover.Points.act_above _ top).trans_le inf_le_right)

variable (Y) in
abbrev loose (D) (E : Y.Pt → K.Sub Unit) := Y.frame D ⊓ (Y.gauss.jet D D).preimage ((value Y E).pow _)

theorem sections {E} (mem : 𝓐.Mem E) (r : Reads Y E (value Y E)) (o : ∀ y, On (Y.sites ∪ T)ᶜ (E y)) :
    Slides T F (lat (Cover.Lengths.sections Y (std n w) E)) (lat (loose Y _ E)) := by
  obtain ⟨U, u, off, o⟩ : ∃ U : Set Site, U.Countable ∧ Disjoint (Y.sites ∪ T) U ∧ ∀ y, On U (E y) :=
    have ⟨U, u, k⟩ := 𝓐.exists_on mem; ⟨_, u.mono Set.inter_subset_left, by grind, fun y => On.inter (k y) (o y)⟩
  have oS := r.on_sections (D := std n w) u o
  have := r.on u o; have := Y.on_frame (std n (w + 1))
  have oj : On Tᶜ (Y.gauss.jet (std n (w + 1)) (std n (w + 1))).graph := On.compl (Y.gauss.on_jet ..) d.symm
  have oL : Lies Tᶜ (lat (loose Y (std n (w + 1)) E)) := lies_lat.2 (Class.inf _ (by sites) (Class.HasMap.preimage oj (by sites)))
  have all := piece (w := w) h d (std_toric w)
  refine ⟨by sites, oL, (lat_le_ball _).within, (lat_mono inf_le_left).within, fun {σ l} g θ one => limit oL fun ε p => ?_⟩
  let j := Y.gauss.jet (std n (w + 1)) (std n (w + 1))
  have int : j.act (ball 0) ≤ ball 0 := (jet_le_lat (std_toric _) _).trans (lat_le_ball _)
  let Z := lat (loose Y (std n (w + 1)) E) ⊔ twist θ (lat (Y.frame _))
  have wi : lat (Y.frame _) ≲ Z := by unfold Z; within
  obtain ⟨Θ, small, le⟩ := (((Cover.Flags.tendsto_len_inf (j.act (lat (Y.frame _))) (sub ((value Y E).pow _)) (j.act Z) (wi.act _)).eventually_le_const
    ((len_of_le (by rw [← act_inf_preact, preact_sub, lat_inf_sub]; exact act_mono _ le_sup_left)).trans_lt p)).and (eventually_ge_atTop θ)).exists
  have Θ₀ := one_pos.trans_le (one.trans le)
  refine ⟨lat (Y.frame _) ⊓ j.submodulePreimage (ball Θ ⊔ sub ((value Y E).pow _)), Class.inf _ (by sites) (lies_preact oj), (inf_le_left.trans (lat_le_ball _)).within, ?_, ?_⟩
  · rw [← act_inf_preact, len_image _ _ _ ((inf_le_left.trans_within wi).act _), sup_comm, ← len_inf_of_le (inf_le_left.trans (lat_le_sub _))] at small
    refine (len_mono_right _ (fun x m => ?_) (.inf (inf_le_left.trans_within (wi.trans_le (act_le_iff.1 le_rfl))) (inf_le_left.trans (lat_le_sub _)).within)).trans small
    obtain ⟨y, k, e⟩ := (mem_act _).1 ((mem_preact _).1 m.1)
    have s : Z ≤ sub (Y.frame _) := sup_le ((lat_le_sub _).trans (sub.mono inf_le_left)) (by grw [lat_le_sub]; simp)
    have : x - y ∈ sub (Y.frame _ ⊓ j.ker) := by rw [Hom.map_inf, ← preact_sub]; exact Lin.Sub.mem_inf.2 ⟨sub_mem m.2 (s k), (mem_preact _).2 (by simp [e])⟩
    obtain rfl : x = y := by simpa [j, Y.gauss.frame_inf_ker, sub_eq_zero] using this
    exact SetLike.le_def.1 (sup_le_sup_left (by grw [lat_le_ball]; simp) _) k
  have fibres : IsNearlyContainedModule l (ν F ·.ψ) (fun _ => σ.copy (lat (Cover.Lengths.sections Y (std n w) E)))
      fun v => lift Y _ (ball Θ ⊔ sub (value Y (σ.Z v.ψ) ⊔ (value Y E).pow _)) := by
    have i := σ.copy_le (lat_le_ball (Cover.Lengths.sections Y (std n w) E)) (by sites)
    refine ⟨fun _ => ν_nonneg .., fun _ => torsion i ball_le_lift, .mono (.mul (fun ε p => ?_) bound_pos) fun v => le_trans (by rw [dep_eq i, (sup_eq_right (b := lift ..)).2 ball_le_lift])
      (dep_lift_le (.const (σ.lies_move (by sites))) ((σ.reads v.ψ).sup r.pow).weighs Θ₀ i (σ.copy_le_lift (by sites)))⟩
    filter_upwards [g.thin.eventually (h.transfer (M := (lat (Cover.Lengths.sections Y (std n w) E)).right Unit) σ.ample (one.trans le) mem r.weighs u (by grind)
      (fun y => ⟨o y, lies_sub.2 (o y)⟩) (Class.right _ (by sites)) (by gcongr; exact inf_le_left) (fun D => by
        grw [act_right, lat_le_sub, act_sub, Lin.Map.image_le_iff.2 (inf_le_of_right_le (iInf_le _ D))]; intro x; simp [Unique.forall_iff])
      (by simpa [dep_of_le (inf_le_left.trans le_sup_right)] using p))] with v k
    refine (Y.gauss.mean.congr fun y => ?_).trans_le k
    rw [show (sub (E y)).left (Fin (Y.dim (std n w))) = ((sub (E y)).pow _).right Unit by ext; simp [Unique.forall_iff], ← right_sup, dep_right, ← dep_move σ.g (lat _)]
    simp [Side.Z, On.fixed (On.compl (o y) off) σ.fix, sup_comm]
  have f : IsNearlyContainedModule l (ν F ·.ψ) (fun v => v.times (ball 0) ⊓ lift Y _ (ball Θ ⊔ sub (value Y (σ.Z v.ψ) ⊔ (value Y E).pow _)))
      fun v => ball Θ ⊔ v.times (j.submodulePreimage (ball Θ ⊔ sub ((value Y E).pow _))) :=
    ⟨fun _ => ν_nonneg .., fun v => torsion (inf_le_left.trans (v.times_le le_rfl)) le_sup_left,
      ((g.basis Θ).mul (Y.rk_frame_pos (D := std n (w + 1)) (by simpa using Filling.Divisor.ample_std.add_left σ.ample.nonneg))).mono fun v =>
        (dep_eq (inf_le_left.trans (v.times_le le_rfl)) _).ge.trans (v.faithful r (fun y => by have := o y; sites) Θ₀)⟩
  replace all := all σ.ample le_rfl (map_add ..).symm
  simp only [img_self] at all
  refine (((all.le g Θ).inf fibres).mono (fun _ => le_inf (σ.copy_mono (M := lat (Cover.Lengths.sections ..)) (lat_mono inf_le_left) (by sites) all.1) le_rfl) fun _ => le_rfl).trans
    ((((f.same (·.times (lat (Y.frame _)))).inf f).sup (f.same (σ.null Θ ·.ψ))).mono (fun v => ?_) fun v => sup_le_sup ?_ (σ.null_mono le))
  · rw [sup_comm, sup_inf_assoc_of_le _ (lift_mono (by gcongr; simp)), sup_comm, ← inf_assoc, inf_of_le_left (b := v.times (ball 0)) (v.times_mono (lat_le_ball _))]
  rw [v.times_inf]
  exact le_inf inf_le_left (inf_le_inf inf_le_left (sup_le (by grw [← le_sup_left, ← act_le_iff.1 (act_ball_le int Θ)]; simp) inf_le_right))

end SteinbergForms.Canonical.Labels.Slides

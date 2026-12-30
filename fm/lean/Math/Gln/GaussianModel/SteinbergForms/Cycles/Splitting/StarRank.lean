import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.MergingWithCoefficients
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.GeneralSection
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.UltraproductRanks
import Gln.GaussianModel.SteinbergForms.Minors.Modules.Flat.RanksOnThinStars

noncomputable section
namespace SteinbergForms.Cycle.Split
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset
open Minors.Modules (hang on_D Fresh)
seal Finset.inf Finset.sup

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P ι n : Type} [MulAction G P] [Fintype ι] [Finite n] {ε : ℝ} {R : Set Site}
  {S : Variety Ω G P} [S.Smooth] {A N : Ω.Sub n} {J : ι → Type} [∀ i, Fintype (J i)] {T U Z : Tuple Ω G P ι} {L : ∀ i, J i → Frame Ω G P} {ψ : ι → Cell G}
  {Q : ι → Set Site}
set_option linter.unusedSectionVars false

theorem excess_pow₅ (X Y : Ω.Sub Unit) : exc (X.pow n) (Y.pow n) = Nat.card n * exc X Y := by simp [excess_eq_rank_sub_rank_inf₂, ← pow_inf', mul_sub]

theorem excess_le_of_onto {f : Ω.Map Unit Unit} {X X' B B' C : Ω.Sub Unit} (r : R.Countable) (a : On R A) (b : On R N) (o : On Rᶜ f.graph) (x : On Rᶜ X) (c : On Rᶜ C) (l : C ≤ B') :
    exc (A ⊓ X'.pow n) (N ⊔ B'.pow n) ≤ exc (A ⊓ X.pow n) (N ⊔ B.pow n) + Nat.card n * (exc X' (f.image X ⊔ C) + exc (f.image B) B') := by
  let g : Ω.Map n n := .comp (.ofMat (.pull (·, ()))) ((f.right n).comp (.ofMat (.pull Prod.fst)))
  have keep {A y} (a : On R A) (m : y ∈ A) : g y ∈ A := by simpa [g] using left_mem (On.indep_compl a o).symm (fun _ => m) ()
  have img {B y} (m : y ∈ pow n B) : g y ∈ (f.image B).pow n := mem_pow.2 fun i => Lin.Map.mem_image.2 ⟨_, mem_pow.1 m i, by simp [g]⟩
  obtain ⟨s, os, into, -, sect⟩ := (roomy_on (not_countable_compl r)).exists_section o x (Class.bot _)
  refine (((nearly (excess_pow₅ X' (f.image X ⊔ C)).le).and (((nearly_subset_quotRank (A ⊓ X.pow n) (N ⊔ B.pow n)).and
    (((nearly (excess_pow₅ (f.image B) B').le).comp g).lift 1 (B.pow n) N)).lift g (A ⊓ X.pow n) (B'.pow n))).le (le_of_eq (by ring))).excess_le_of_nearly fun y h ⟨p, q⟩ => ?_
  obtain ⟨z, i, j⟩ := mem_sup_iff.1 ((inf_pow_sup (On.indep_compl a (Class.HasMap.image o x)) (On.indep_compl a c)).le ⟨h.1, p h.2⟩)
  obtain ⟨u, m, k, p, q⟩ := q (fun a => s (fun _ => (y - z) a) ()) ⟨left_mem (On.indep_compl a os).symm (fun _ => j.1) (), mem_pow.2 fun _ => into _⟩
    (mem_of_eq (pow_mono' l i.2) (funext fun a => by
      have := congrFun (sub_eq_zero.1 (mem_bot.1 (sect _ (inr (mem_pow.1 j.2 a))))) ()
      simpa [g] using (congrArg (y a - ·) this).symm))
  obtain ⟨w, i, j⟩ := mem_sup_iff.1 (p m)
  obtain ⟨w, i, j, q⟩ := q w i j
  exact Lin.Sub.mem_sup.2 ⟨_, keep b j, _, add_mem k (q (img i)), by simp⟩

theorem plain_D (A : Tuple Ω G P ι) {B C : Frame Ω G P} (b : (∃ i, A.frame i = B) ∨ Disjoint B.sites A.sites) (c : (∃ i, A.frame i = C) ∨ Disjoint C.sites A.sites)
    (ψ i) : B.D C ψ ≤ (A.frame i).space ∨ On (A.frame i).sitesᶜ (B.D C ψ) := by
  have key {B : Frame Ω G P} (b : (∃ i, A.frame i = B) ∨ Disjoint B.sites A.sites) (n : A.frame i ≠ B) : Disjoint (A.frame i).sites B.sites := by
    rcases b with ⟨j, rfl⟩ | d; exacts [A.disjoint (ne_of_apply_ne _ n), d.symm.mono_left (A.subset_sites i)]
  by_cases n : A.frame i = B ∨ A.frame i = C
  · rcases n with rfl | rfl <;> simp
  exact .inr (On.compl (B.on_D ..) ((key b (not_or.1 n).1).union_right (key c (not_or.1 n).2)))

theorem thin_star {J : Type} [Fintype J] {T : Frame Ω G P} {L : J → Frame Ω G P} {K} (f : S.IsFamily (Option.elim' T L)) (l : G.vol (T.width + ∑ j, (L j).width) < K) :
    ∀ᶠ α in Filter.pi fun _ : J => G.thin, exc (T.space ⊓ Stars.spaces L) (Stars.starRelations T L α) ≤ K * (T.unit * Stars.jets L α) := by
  have peak (j) := Cell.tendsto_peak_thin.comp (tendsto_eval_pi (fun _ : J => G.thin) j)
  filter_upwards [eventually_pi fun j => S.thin_fits (f.mem (some j)), eventually_all.2 fun a =>
    (tendsto_pi_nhds.1 ((tendsto_finsetSum univ fun j _ => peak j).const_smul S.bound) a).eventually_le_const (by simpa using T.width_pos a),
    ((G.continuous_vol.tendsto _).comp ((tendsto_finsetSum univ fun j _ => ((peak j).const_smul S.bound).const_add (L j).width).const_add
      T.width)).eventually_le_const (u := K) (by simpa)] with α fit w v
  refine (S.star_le ⟨f.mem none, w, fit, fun j => f.sites (Option.some_ne_none j).symm, fun _ _ n => f.sites (Option.some_injective _ |>.ne n)⟩).trans ?_
  rw [mul_right_comm, mul_comm]; exact mul_le_mul_of_nonneg_right v (mul_nonneg (Frame.unit_pos _).le (Stars.jets_nonneg ..))

theorem exists_retract {J : Type} [Fintype J] {T Z W : Frame Ω G P} {L : J → Frame Ω G P} {α ψ} (f : S.IsFamily (Option.elim' T L)) (r : R.Countable)
    (off : ∀ j, Disjoint R (Option.elim' T L j).sites) (z : Z.sites ⊆ R) (m : Minors.Modules.Merged T L S α (fun _ : Unit => Z) (fun _ => ψ) (fun _ => T) ε W)
    (o : On Rᶜ W.space) : ∃ g : Ω.Map Unit Unit, On Rᶜ g.graph ∧ g.range ≤ W.space ∧ exc W.space (g.image (T.space ⊓ Stars.spaces L)) ≤ ε * W.unit ∧
      exc (g.image (T.D Z ψ ⊔ Stars.starRelations T L α)) (W.D Z ψ) ≤ ε * W.unit + ε * W.unit := by
  let A : Tuple Ω G P (Option J) := ⟨_, f.sites⟩
  have top : A.space = T.space ⊓ Stars.spaces L := by ext; simp [A, Tuple.space, Stars.spaces, Option.forall]
  have far : Disjoint R A.sites := Set.disjoint_iUnion_right.2 off
  obtain ⟨e, ze, into, fix, keep⟩ := exists_projection rich_top A (fun _ => trivial) (r.union A.countable)
  obtain ⟨s, os, range, kill, same⟩ := (roomy_on (not_countable_compl r)).exists_section .one o (On.compl (Minors.Modules.on_star A.subset_sites α).2.1 far)
  have near : Nearly (ε * W.unit) fun y => y ∈ W.space → s y = y := ((nearly ((excess_le_rk₂ _ ⊥).trans m.rk_le)).comp (1 - s)).mono fun y p l =>
    (sub_eq_zero.1 (mem_bot.1 (p (Lin.Sub.mem_inf.2 ⟨sub_mem l (range y), same y (inr (by simpa))⟩)))).symm
  refine ⟨s * e, os.comp (On.mono ze.2 (by sites)), Lin.Map.image_le_iff.2 fun _ _ => Lin.Map.mem_preimage.2 (range _),
    near.excess_le_of_nearly fun y l p => Lin.Map.mem_image.2 ⟨y, m.le l, by simp [fix y (top.ge (m.le l)), p l]⟩, ?_⟩
  have zero : (s * e).image (Stars.starRelations T L α) = ⊥ := bot_unique <| Lin.Map.image_le_iff.2 <| Finset.sup_le fun j l y k => by
    simpa using kill _ (mem_of (keep (On.inr (on_D (A.subset_sites none) (A.subset_sites (some j)))) 
      (plain_D A (.inl ⟨none, rfl⟩) (.inl ⟨some j, rfl⟩) _) y k) (le_sup_of_le l le_rfl))
  rw [Lin.Map.image_sup, zero, sup_bot_eq]
  refine (((nearly (m.into ())).and (near.lift 1 (W.D Z ψ) (Stars.starRelations T L α))).comp e).excess_image_le_of_nearly fun y l ⟨p, q⟩ => ?_
  obtain ⟨u, i, j⟩ := mem_sup_iff.1 ((sup_comm (W.D Z ψ) _).le (p ⟨top.le (into y), keep (on_D (le_sup_of_le_right (A.subset_sites none)) (le_sup_of_le_left z))
    (Option.forall.2 ⟨.inl (Frame.D_le_left ..), fun j => .inr (On.compl (T.on_D ..) ((A.disjoint (Option.some_ne_none j)).union_right ((off _).symm.mono_right z)))⟩) y l⟩))
  obtain ⟨u, i, j, q⟩ := q u i j
  exact mem_of_eq i (by simpa [sub_eq_zero, q (Frame.D_le_left _ _ _ i)] using kill _ j)

variable (S T L Q R Z ψ U) in
structure Grove : Prop where
  family (i) : S.IsFamily (Option.elim' (T.frame i) (L i))
  sites (i j) : (Option.elim' (T.frame i) (L i) j).sites ⊆ Q i
  apart : Pairwise fun i j => Disjoint (Q i) (Q j)
  off (i) : (Q i).Countable ∧ Disjoint R (Q i)
  test : R.Countable ∧ Z.sites ⊆ R
  fits (i) : S.Fits (Z.frame i) (ψ i) ∧ S.bound • (ψ i).peak ≤ (T.frame i).width
  fresh : Fresh S R U fun i => (T.frame i).width + ∑ j, (L i j).width

variable (T L) in
def groveTop : Ω.Sub Unit := univ.inf fun i => (T.frame i).space ⊓ Stars.spaces (L i)

variable (T L) in
def starFamilyRelations (α : ∀ i, J i → Cell G) : Ω.Sub Unit := univ.sup fun i => Stars.starRelations (T.frame i) (L i) (α i)

namespace Grove
variable (h : Grove R S T U Z L ψ Q) (a : On R A) (b : On R N)
include h

theorem on (i α) : On (Q i) ((T.frame i).space ⊓ Stars.spaces (L i)) ∧ On (Q i) (Stars.starRelations (T.frame i) (L i) α) :=
  (Minors.Modules.on_star (h.sites i) α).imp_right And.left

theorem on_top : On Rᶜ (groveTop T L) := Class.finsetInf _ fun i _ => On.compl (h.on i 0).1 (h.off i).2
theorem on_compl_starFamilyRelations (α) : On Rᶜ (starFamilyRelations T L α) := Class.finsetSup _ fun i _ => On.compl (h.on i _).2 (h.off i).2

theorem on_all (α) : On (R ∪ ⋃ i, Q i) (groveTop T L) ∧ On (R ∪ ⋃ i, Q i) (hang T Z ψ ⊔ starFamilyRelations T L α) :=
  have l (i) : Q i ⊆ R ∪ ⋃ i, Q i := le_sup_of_le_right (Set.subset_iUnion Q i)
  ⟨Class.finsetInf _ fun i _ => On.mono (h.on i 0).1 (l i), Class.sup _ (Class.finsetSup _ fun i _ => on_D ((h.sites i none).trans (l i))
    (le_sup_of_le_left ((Z.subset_sites i).trans h.test.2))) (Class.finsetSup _ fun i _ => On.mono (h.on i _).2 (l i))⟩

theorem exists_proj {V : Set Site} (v : V.Countable) (l : R ⊆ V) (d : ∀ i, Disjoint V (Q i)) (α) : ∃ e : Ω.Map Unit Unit, On Vᶜ e.graph ∧
    (∀ x, e x ∈ groveTop T L) ∧ (∀ x ∈ groveTop T L, e x = x) ∧ ∀ x ∈ hang T Z ψ ⊔ starFamilyRelations T L α, e x ∈ hang T Z ψ ⊔ starFamilyRelations T L α := by
  let A : Tuple Ω G P (Σ i, Option (J i)) := ⟨fun p => Option.elim' (T.frame p.1) (L p.1) p.2, fun ⟨i, a⟩ ⟨j, b⟩ n => by
    obtain rfl | k := eq_or_ne i j; exacts [(h.family i).sites (by simpa using n), (h.apart k).mono (h.sites ..) (h.sites ..)]⟩
  have top : A.space = groveTop T L := by ext; simp [A, Tuple.space, groveTop, Stars.spaces, Option.forall, Sigma.forall]
  have far : Disjoint V A.sites := Set.disjoint_iUnion_right.2 fun p => (d p.1).mono_right (h.sites ..)
  obtain ⟨e, z, into, fix, keep⟩ := exists_projection rich_top A (fun _ => trivial) (v.union A.countable)
  have key (a ψ) {B : Frame Ω G P} (k : (∃ b, A.frame b = B) ∨ B.sites ⊆ V) := keep (X := (A.frame a).D B ψ)
    (on_D (le_sup_of_le_right (A.subset_sites a)) (k.elim (fun ⟨b, e⟩ => e ▸ le_sup_of_le_right (A.subset_sites b)) le_sup_of_le_left))
    (plain_D A (.inl ⟨a, rfl⟩) (k.imp_right far.mono_left) ψ)
  refine ⟨e, On.mono z.2 (by sites), top ▸ into, top ▸ fix, fun x m => Lin.Map.mem_preimage.1 (mem_of m (sup_le (Finset.sup_le fun i a x m => ?_)
    (Finset.sup_le fun i a => Finset.sup_le fun j b x m => ?_)))⟩ <;> rw [Lin.Map.mem_preimage]
  · exact inl (mem_of (key ⟨i, none⟩ _ (.inr (((Z.subset_sites i).trans h.test.2).trans l)) x m) (le_sup_of_le a le_rfl))
  · exact inr (mem_of (key ⟨i, none⟩ _ (.inl ⟨⟨i, some j⟩, rfl⟩) x m) (le_sup_of_le a (le_sup_of_le b le_rfl)))

theorem zones {H : ι → Set Site} (d : Pairwise fun i j => Disjoint (H i) (H j)) (o : ∀ i, Disjoint R (H i)) :
    Pairwise fun i j => Disjoint (H i ∪ (Z.frame i).sites) (H j ∪ (Z.frame j).sites) := fun i j n =>
  have z (i) := (Z.subset_sites i).trans h.test.2
  ((d n).union_right ((o i).symm.mono_right (z j))).union_left (((o j).mono_left (z i)).union_right (Z.disjoint n))

include a b

set_option maxHeartbeats 400000 in
theorem eventually_mem (pos : 0 < ε) : ∀ᶠ α in Filter.pi fun i => Filter.pi fun _ : J i => G.thin,
    letI x := exc (A ⊓ U.space.pow n) (N ⊔ (hang U Z ψ).pow n) / U.unit
    letI w := ∏ i, (T.frame i).unit * Stars.jets (L i) (α i)
    exc (A ⊓ (groveTop T L).pow n) (N ⊔ (hang T Z ψ ⊔ starFamilyRelations T L α).pow n) ∈ Set.Icc ((x - ε) * w) ((x + ε) * w) := by
  obtain ⟨H, d, room⟩ := Minors.Modules.exists_rooms h.test.1 (h.off · |>.1) h.apart (h.off · |>.2)
  let V (i) := G.vol (U.frame i).width
  obtain ⟨δ, pd, lo, small', small⟩ : ∃ δ > 0, (∀ i, δ ≤ V i) ∧ Nat.card n * (3 * Fintype.card ι * (δ * ∏ i, V i)) < ε ∧
      Nat.card n * (∏ i, (V i + δ) - ∏ i, (V i - δ) + Fintype.card ι * (δ * ∏ i, V i)) < ε :=
    ((eventually_all.2 fun i => eventually_le_nhds (G.vol_pos (U.frame i).width_pos)).and
      (by apply Eventually.and <;> exact (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_lt_const pos)).exists_gt
  have z (i) := (Z.subset_sites i).trans h.test.2
  have size (i) := thin_star (h.family i) (K := V i + δ) (by simpa [V, h.fresh.width])
  filter_upwards [eventually_pi size, eventually_pi fun i => Minors.Modules.thin_merge (h.family i) h.test.1 (fun j => (h.off i).2.mono_right (h.sites i j))
    (Z := fun _ : Unit => Z.frame i) (ψ := fun _ => ψ i) (fun _ => ⟨none, rfl⟩) (fun _ => ⟨⟨⟨1, by simpa using (h.fits i).1⟩, z i⟩, (h.fits i).2⟩) (room i) (h.sites i)
      (lt_min pd (mul_pos pd (pd.trans_le (lo i))))] with α size m
  choose W sites m using m
  let W' : Tuple Ω G P ι := ⟨W, fun i j n => (d n).mono (sites i) (sites j)⟩
  have width (i) := (m i).width.trans (h.fresh.width i).symm
  have copy := Minors.Modules.excess_pow_div_unit_eq (V := W') (Minors.Modules.areCopies h.test.1 h.fresh.off (Set.disjoint_iUnion_right.2 fun i => (room i).off.mono_right (sites i))
    fun i => ⟨h.fresh.mem i, (m i).mem, width i⟩) (.const a) (N := N ⊔ (hang U Z ψ).pow n) (N' := N ⊔ (hang W' Z ψ).pow n)
      (.sup (.const b) (.pow (.finsetSup fun i _ => Minors.Modules.same_D (z i) ..)))
  have ow (i) := On.mono (W i).on_space (sites i)
  choose e oe range fix using fun i => (roomy_on (not_countable_compl h.test.1)).exists_proj (On.compl (ow i) (room i).off)
  obtain ⟨f, zf, -, one, all⟩ := exists_product_off (k := ⊤) (θ := e) (h.zones d (room · |>.off)) (fun i => (room i).countable.union (Frame.countable _)) h.test.1
    (fun i => ⟨trivial, On.mono (oe i) (by simp)⟩) (On.inl <| ow ·) fun i => Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (range i x)
  have same {i X} (l : X ≤ (W i).space) : (e i).image X = X := SetLike.ext fun x => Lin.Map.mem_image.trans
    ⟨fun ⟨y, k, e⟩ => e ▸ (fix i y (l k)).symm ▸ k, fun k => ⟨x, k, fix i x (l k)⟩⟩
  have onto := all (η := 0) (On.inl <| ow ·) (by simp [same le_rfl])
  have rank (i) : rk (W i).space = V i * (W i).unit := by rw [Frame.rk_space, width, mul_comm]
  have o (i) := (h.on i (α i)).imp (On.mono · (room i).subset) (On.mono · (room i).subset)
  have diag := quotRank_image_sup_le fun i => one (η := δ) (on_D (ψ := ψ i) (le_sup_of_le_left (sites i)) le_sup_right)
    (Class.sup _ (on_D (ψ := ψ i) (le_sup_of_le_left ((h.sites i none).trans (room i).subset)) le_sup_right) (On.inl (o i).2))
    (by rw [same (by simp), rank, ← mul_assoc]; exact ((m i).onto ()).trans (mul_le_mul_of_nonneg_right inf_le_right (Frame.unit_pos _).le))
  simp only [← (m _).unit] at size ⊢
  have rest : exc (groveTop T L) (f.image W'.space ⊔ starFamilyRelations T L α) ≤ ∏ i, ((V i + δ) * (W i).unit) - ∏ i, ((V i - δ) * (W i).unit) := by
    refine (excess_mono₃ le_rfl (sup_le_sup_right (excess_eq_zero₂.1 (le_antisymm (by simpa [Tuple.space, W'] using onto) (exc_nonneg ..))) _)).trans
      (le_trans ?_ (sub_le_sub (prod_le_prod₀ (by simp) fun i _ => size i) (prod_le_prod₀ (g := fun i => exc (W i).space (Stars.starRelations (T.frame i) (L i) (α i)))
        (fun i _ => mul_nonneg (sub_nonneg.2 (lo i)) (Frame.unit_pos _).le) fun i _ => ?_)))
    · rw [← quotRank_inf_sup_eq_prod d (o · |>.1) (o · |>.2), ← quotRank_inf_sup_eq_prod d ow (o · |>.2)]
      simp only [exc, groveTop, starFamilyRelations, ← sup_assoc, sup_eq_left.2 (inf_mono_fun fun i _ => (m i).le), sub_sub_sub_cancel_right, le_rfl]
    rw [excess_eq_rank_sub_rank_inf₂, rank, sub_mul]
    exact sub_le_sub_left ((m i).rk_le.trans (mul_le_mul_of_nonneg_right inf_le_left (Frame.unit_pos _).le)) _
  simp only [Option.elim'_none] at diag
  rw [rk_finset d ow, show (univ.sup fun i => _ ⊔ _) = hang T Z ψ ⊔ starFamilyRelations T L α from sup_sup] at diag
  simp only [rank, prod_mul_distrib] at diag rest
  have pos : 0 < ∏ i, (W i).unit := W'.unit_pos
  refine ⟨?_, ?_⟩; swap
  · grw [excess_le_of_onto (X := W'.space) (B := hang W' Z ψ) h.test.1 a b zf.2 (Class.finsetInf _ fun i _ => On.compl (ow i) (room i).off) (h.on_compl_starFamilyRelations α) le_sup_right,
      add_le_add rest (show exc (f.image (hang W' Z ψ)) _ ≤ _ from diag), ← copy, ← small]
    exact le_of_eq (by simp only [Tuple.unit, W']; field_simp)
  choose θ oθ range onto diag using fun i => exists_retract (h.family i) h.test.1 (fun j => (h.off i).2.mono_right (h.sites i j)) (z i) (m i)
    (On.compl (ow i) (room i).off)
  obtain ⟨g, zg, -, one, all⟩ := exists_product_off (k := ⊤) (θ := θ) (h.zones d (room · |>.off)) (fun i => (room i).countable.union (Frame.countable _)) h.test.1
    (fun i => ⟨trivial, On.mono (oθ i) (by simp)⟩) (On.inl <| ow ·) range
  have le (i) : min δ (δ * V i) * (W i).unit ≤ δ * rk (W i).space := by rw [rank, ← mul_assoc]; exact mul_le_mul_of_nonneg_right inf_le_right (Frame.unit_pos _).le
  have x : exc W'.space (g.image (groveTop T L)) ≤ _ := all (On.inl <| o · |>.1) fun i => (onto i).trans (le i)
  have y : exc _ (hang W' Z ψ) ≤ _ := quotRank_image_sup_le fun i => one (η := 2 * δ)
    (Class.sup _ (on_D (ψ := ψ i) (le_sup_of_le_left ((h.sites i none).trans (room i).subset)) le_sup_right) (On.inl (o i).2))
      (on_D (ψ := ψ i) (le_sup_of_le_left (sites i)) le_sup_right) ((diag i).trans (by linarith [le i]))
  simp only [Option.elim'_none] at y
  rw [show (univ.sup fun i => _ ⊔ _) = hang T Z ψ ⊔ starFamilyRelations T L α from sup_sup] at y
  simp only [rk_finset d ow, rank, prod_mul_distrib] at x y
  have key := excess_le_of_onto (X' := W'.space) (B := hang T Z ψ ⊔ starFamilyRelations T L α) (B' := hang W' Z ψ) h.test.1 a b zg.2 h.on_top (Class.bot _) bot_le
  grw [sup_bot_eq, x, y, (div_eq_iff pos.ne').1 copy] at key
  nlinarith

end Grove
end SteinbergForms.Cycle.Split

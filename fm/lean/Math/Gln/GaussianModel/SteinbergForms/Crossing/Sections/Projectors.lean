import Gln.GaussianModel.SteinbergForms.Crossing.Sections.Jets
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.OperatorMatrices
noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms Filter Topology Finset Sections
open SteinbergRankThree (Bop)
open Divisor (std deg)
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {ι : Type} [Fintype ι] {D E : Divisor n}

theorem Divisor.smul_std_le {ε δ : ℝ} (l : ε ≤ δ) : ε • std n 1 ≤ δ • std n 1 := smul_le_smul_of_nonneg_right l (std_nonneg zero_le_one)

namespace Fibre
variable {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {ε δ : ℝ} {u b : Y.Pt → Bop K} {A : ι → Y.Pt → K.Sub Unit} {p : ι → Y.Pt → Bop K} {S T : Set Site}

theorem Narrow.mono (h : Y.Narrow ε u) (l : ε ≤ δ) : Y.Narrow δ u := ⟨Y.forms_mono (Divisor.smul_std_le l) h.mem, by linarith [h.rank]⟩
theorem Narrow.perm (h : Y.Narrow ε u) (g : Equiv.Perm Site) : Y.Narrow ε (g • u) := ⟨Y.perm_mem g h.mem, by simpa using h.rank⟩

theorem Splitting.mono (h : Y.Splitting A D ε u p) (d : D ≤ E) (l : ε ≤ δ) : Y.Splitting A E δ u p :=
  ⟨h.narrow.mono l, fun o => Y.forms_mono (add_le_add d (Divisor.smul_std_le l)) (h.mem o), fun o => (h.into o).trans l, h.fixes.trans l⟩

theorem splits_one : Y.Splits A D 1 :=
  ⟨0, 0, ⟨zero_mem _, by simpa using Y.gauss.rank_nonneg 0⟩, fun _ => zero_mem _, by simp [exc], Weight.le_const _ fun _ => (excess_le_rk₂ ..).trans ((rk_mono le_top).trans (by simp))⟩

theorem Splits.exists_off (h : Y.Splits A D ε) (s : S.Countable) (t : T.Countable) (d : Disjoint S T) (on : ∀ o y, On S (A o y)) :
    ∃ u p, Y.Splitting A D ε u p ∧ Off T u ∧ ∀ o, Off T (p o) := by
  obtain ⟨u, p, h⟩ := h
  obtain ⟨U, c, k⟩ := Y.exists_sites (a := Option.elim' u p) (Option.rec ⟨_, h.narrow.mem⟩ fun o => ⟨_, h.mem o⟩)
  obtain ⟨g, f, e⟩ := exists_perm_disjoint s c t d.symm
  have off (o) : Off T (g • Option.elim' u p o) := fun y => ((k o y).perm g).mono e.subset_compl_left
  have fix (o y) : perm g (A o y) = A o y := On.fixed (on o y) f
  refine ⟨g • u, (g • p ·), ⟨h.narrow.perm g, fun o => Y.perm_mem g (h.mem o), fun o => (Weight.mono _ fun y => ?_).trans (h.into o), (Weight.mono _ fun y => ?_).trans h.fixes⟩,
    off none, fun o => off (some o)⟩
  · rw [← (perm g).excess_hom_eq (Bop.val (p o y)).range, fix]; simp [Bop.val_perm]
  · rw [← (perm g).excess_hom_eq ((Bop.val (u y)).preimage _), show (g • u) y - ∑ o, (g • p o) y = g • (u y - ∑ o, p o y) by simp [smul_sub, smul_sum]]
    generalize u y - _ = b
    simp [Bop.val_perm, fix, Function.comp_def]

end Fibre

variable {Λ : Type} {l : Filter Λ} {K : Λ → Lin} [∀ j, Tensor (K j)] [∀ j, ValuedField (K j)] {Y : ∀ j, Fibre n (K j)} {A : ∀ j, ι → (Y j).Pt → (K j).Sub Unit} {m : Fin 2 → ℝ}

omit [SteinbergRankThree.Datum] in
theorem exists_errors [GaussianFoundations.Unbounded l] {p : Λ → ℝ → Prop} (h : ∀ ε > 0, ∀ᶠ j in l, p j ε) (one : ∀ j, p j 1) : ∃ ε : Λ → ℝ, Tendsto ε l (𝓝 0) ∧ ∀ j, 0 < ε j ∧ p j (ε j) := by
  classical
  obtain ⟨ε, pos, t, k⟩ := exists_slow_pos h
  exact ⟨fun j => if p j (ε j) then ε j else 1, t.congr' (k.mono fun _ h => by simp [h]), fun j => by dsimp; split_ifs <;> simp [*]⟩

end SteinbergForms.Filling

namespace SteinbergForms.Sections
open GaussianFoundations Maass RankTwoForms Filter Topology Asymptotics Finset Filling
open SteinbergRankThree (Bop)
open Divisor (std deg volume)
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {ι Λ : Type} [Fintype ι] {D E : Divisor n} {l : Filter Λ} {K : Λ → Lin} [∀ j, Tensor (K j)] [∀ j, ValuedField (K j)]
  {Y : ∀ j, Fibre n (K j)} {M X Z : ∀ j, (K j).Sub (Fin ((Y j).dim E))} {u b : ∀ j, (Y j).Pt → Bop (K j)} {ε : Λ → ℝ}

variable (l) in
structure Denominators (ε : Λ → ℝ) (u : ∀ j, (Y j).Pt → Bop (K j)) : Prop where
  tendsto : Tendsto ε l (𝓝 0)
  nonneg (j) : 0 ≤ ε j
  narrow (j) : (Y j).Narrow (ε j) (u j)
  off (j) : Off (Y j).sites (u j)

variable (l) in
structure Inverts (u : ∀ j, (Y j).Pt → Bop (K j)) (g : ∀ j, (K j).Map (Fin ((Y j).dim E)) (Fin ((Y j).dim E))) : Prop where
  out : Below l (fun j => (Y j).unit) (img (1 - g * ops E u) fun j => (Y j).gauss.jets E) ⊥

omit [SteinbergRankThree.Datum] [∀ j, Tensor (K j)] [∀ j, ValuedField (K j)] in
theorem img_mul {σ : Λ → Type} [∀ j, Finite (σ j)] (f g : ∀ j, (K j).Map (σ j) (σ j)) (X) : img (f * g) X = img f (img g X) := funext fun _ => Lin.Map.image_comp ..

omit [NeZero n] in
theorem Inverts.below {g} (h : Inverts l u g) (le : Z ≤ fun j => (Y j).gauss.jets E) (k : Below l (fun j => (Y j).unit) X (img (ops E u) Z)) :
    Below l (fun j => (Y j).unit) (img g X) Z := (k.image g).trans <| by
  simpa only [sub_sub_cancel, img_mul] using ((((Below.of_le le).image _).trans h.out).mono le_rfl bot_le).image_compl le_rfl

namespace Denominators
variable (h : Denominators l ε u)
include h

theorem mem (j) : u j ∈ (Y j).ringOff (Y j).sites := ⟨⟨_, (h.narrow j).mem⟩, h.off j⟩

theorem onto (A : ∀ j, (Y j).Pt → (K j).Sub Unit) : Under l A fun j y => (Bop.val (u j y)).image ((Bop.val (u j y)).preimage (A j y)) :=
  .of_mean h.tendsto fun j => (Weight.mono _ (g := fun y => 1 - (u j y).rank) fun y => by
    simpa [Lin.Map.image_preimage, excess_eq_rank_sub_rank_inf₂ ⊤, Bop.rank] using excess_inf_right_le ⊤ (Bop.val (u j y)).range (A j y)).trans (by simpa [add_comm] using! (h.narrow j).rank)

theorem into (A : ∀ j, (Y j).Pt → (K j).Sub Unit) : Under l (fun j y => (Bop.val (u j y)).preimage ((Bop.val (u j y)).image (A j y))) A :=
  .of_mean h.tendsto fun j => (Weight.mono _ (g := fun y => 1 - (u j y).rank) fun y => by
    rw [Lin.Map.preimage_image]; exact (excess_sup_le₂ ..).trans (by simpa [Lin.Map.ker, Lin.Map.rk_preimage, Bop.rank] using excess_le_rk₂ (Bop.val (u j y)).ker (A j y))).trans (by simpa [add_comm] using! (h.narrow j).rank)

theorem ker : Below l (fun j => (Y j).unit) (pre (E := E) u ⊥) ⊥ := Follows.below (by simpa using h.into ⊥) (Follows.bot.preimage h.mem) .bot

variable (E) in
theorem exists_inverts : ∃ g, Inverts (E := E) l u g := by
  choose g _ e using fun j => Twigs.exists_section (k := ⊤) (f := (ops E u j).comp ((Y j).gauss.jet E E)) IsRich.out trivial
  refine ⟨fun j => ((Y j).gauss.jet E E).comp (g j), ⟨h.ker.mono (fun j => Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 ?_) le_rfl⟩⟩
  obtain ⟨z, -, rfl⟩ := Lin.Map.mem_image.1 m
  have := e j _ (Lin.Map.mem_image.2 ⟨z, by simp, rfl⟩)
  exact ⟨sub_mem (H := (Y j).gauss.jets E) m (Lin.Map.mem_image.2 ⟨_, by simp, rfl⟩), by simpa [sub_eq_zero] using this.symm⟩

theorem sections_le_image_narrower (le : deg D ≤ deg E) : Below l (fun j => (Y j).unit) (fun j => secs D E (Y j)) (img (ops E u) fun j => secs (D - ε j • std n 1) E (Y j)) := by
  have t : (fun j => (Y j).unit * (volume D - volume (D - ε j • std n 1))) =o[l] fun j => (Y j).unit := Fibre.isLittleO_unit.2 <| by
    simpa [(Frames.unit_pos _).ne', neg_add_eq_sub] using (((Divisor.continuous_volume (-std n 1) D).tendsto 0).comp h.tendsto).const_sub (volume D)
  refine .below_of_excess_le (t.add (h.ker (E := E))) fun j => ?_
  have a : secs (D - ε j • std n 1) E (Y j) ⊓ (ops E u j).ker ≤ pre u ⊥ j := inf_le_inf_right _ ((Y j).gauss.range_le ..)
  have b := Lifting.rk_image_add (ops E u j) (secs (D - ε j • std n 1) E (Y j))
  rw [rk_frameSections _ ((Divisor.deg_le (by simpa using Divisor.smul_std_le (n := n) (h.nonneg j))).trans le)] at b
  rw [img, excess_eq_rank_sub_rank_inf₂, inf_eq_right.2 (image_sections₂ (.of_mem (h.narrow j).mem (h.off j))), rk_frameSections _ le, Pi.bot_apply, excess_bot₂]
  linarith [rk_mono a]

theorem image_sections₂ (le : deg D + 1 ≤ deg E) : Below l (fun j => (Y j).unit) (img (ops E u) fun j => secs D E (Y j)) fun j => secs D E (Y j) := by
  refine Fibre.isLittleO_unit.2 (squeeze_zero' (.of_forall fun j => div_nonneg (exc_nonneg ..) (Y j).unit_pos.le) ?_
    (by simpa using (((Divisor.continuous_volume (std n 1) D).tendsto 0).comp h.tendsto).sub_const (volume D)))
  filter_upwards [h.tendsto.eventually_le_const one_pos] with j small
  rw [div_le_iff₀' (Y j).unit_pos]
  refine (excess_mono₃ (Sections.image_sections₂ (D' := ε j • std n 1 + D) (.of_mem (h.narrow j).mem (h.off j))) le_rfl).trans ?_
  rw [excess_eq_rank_sub_rank_inf₂, inf_eq_right.2 (sections_mono₃ _ (by simpa using Divisor.smul_std_le (n := n) (h.nonneg j))), rk_frameSections, rk_frameSections, mul_sub]
  all_goals intro k; have := le k; simp at this ⊢; linarith

theorem follows {A : ∀ j, (Y j).Pt → (K j).Sub Unit} (c : ∀ j, (Y j).CutsOut (A j) (ε j) (u j) (b j)) (m : ∀ j, b j ∈ (Y j).ringOff (Y j).sites) :
    Follows l A (img (ops E u) (pre b ⊥)) :=
  have ⟨x, y⟩ := Under.of_dist h.tendsto fun j => (c j).near
  ((Follows.bot.preimage m).image h.mem).congr ((h.onto _).trans (x.image u)) ((y.image u).trans (.of_le fun _ _ => Lin.Map.image_le_iff.2 le_rfl))

end Denominators

variable {A : ∀ j, ι → (Y j).Pt → (K j).Sub Unit} {m : Fin 2 → ℝ}

variable (A) in
def total (j) (y : (Y j).Pt) : (K j).Sub Unit := univ.sup (A j · y)

variable (l) in
def Absorbs (D : Divisor n) (A : ∀ j, (Y j).Pt → (K j).Sub Unit) (N : ∀ j, (K j).Sub (Fin ((Y j).dim E))) : Prop := ∀ (F : Λ → Divisor n) (p : ∀ j, (Y j).Pt → Bop (K j)),
  (∀ j, (Y j).Acts (F j) D (p j)) → Under l (fun j y => (Bop.val (p j y)).range) A → Below l (fun j => (Y j).unit) (img (ops E p) fun j => secs (F j) E (Y j)) N

theorem exists_projector [GaussianFoundations.Unbounded l] (h : Split l Y A m) (f : Follows l (total A) M) (i) : ∃ e : ι → ∀ j, (K j).Map _ _, Below l (fun j => (Y j).unit) (img (1 - ∑ o, e o) M) ⊥ ∧
    ∀ o D, deg D ≤ deg E → Below l (fun j => (Y j).unit) (img (e o) fun j => secs D E (Y j)) (fun j => secs (D + .corner m i) E (Y j)) ∧
      (∀ B N, Under l (A · o) B → Follows l B N → Below l (fun j => (Y j).unit) (img (e o) fun j => secs D E (Y j)) N) ∧
      ∀ N, Absorbs l (D + .corner m i) (A · o) N → Below l (fun j => (Y j).unit) (img (e o) fun j => secs D E (Y j)) N := by
  obtain ⟨ε, t, k⟩ := exists_errors (h.splits i) fun _ => Fibre.splits_one
  choose S c d on using h.off
  choose u p s off off' using fun j => (k j).2.exists_off (c j) (Y j).countable (d j) (on j)
  have den : Denominators l ε u := ⟨t, fun j => (k j).1.le, fun j => (s j).narrow, off⟩
  have mem (o j) : p j o ∈ (Y j).ringOff (Y j).sites := ⟨⟨_, (s j).mem o⟩, off' j o⟩
  obtain ⟨g, inv⟩ := den.exists_inverts E
  refine ⟨fun o => ops E (p · o) * g, ?_, fun o D le => ?_⟩
  · let b (j) := u j - ∑ o, p j o
    have op : ops E b = ops E u - ∑ o, ops E (p · o) := funext fun j => by
      have := map_sub (FilledFibreForms.Rep.jets (Y j).gauss E).op ⟨_, den.mem j⟩ (∑ o, ⟨_, mem o j⟩)
      rw [map_sum] at this
      simpa [FilledFibreForms.Rep.op] using! this
    have a : Below l (fun j => (Y j).unit) M (img (ops E u) (pre b ⊥)) := Follows.below ((den.onto _).trans (.image (.of_mean t fun j => by simpa [b, total] using! (s j).fixes) u)) f
      ((Follows.bot.preimage (a := b) fun j => sub_mem (den.mem j) (sum_mem fun o _ => mem o j)).image den.mem)
    refine (a.image _).trans ?_
    rw [← img_mul, show (1 - ∑ o, ops E (p · o) * g) * ops E u = ops E b + (∑ o, ops E (p · o)) * (1 - g * ops E u) by rw [op, ← sum_mul]; noncomm_ring]
    refine .image_add (.of_le fun j => Lin.Map.image_le_iff.2 inf_le_right) ?_
    rw [img_mul]
    exact ((((Below.of_le fun _ => inf_le_left).image _).trans inv.out).image _).mono le_rfl fun j => (Lin.Map.image_bot _).le
  have a := (inv.below (fun j => (Y j).gauss.range_le ..) (den.sections_le_image_narrower le)).image (ops E (p · o))
  rw [img_mul]
  exact ⟨a.mono le_rfl fun j => image_sections₂ (.of_mem ((s j).mem o) (off' j o)), fun B N le r => (a.trans ((Below.of_le fun j => (Y j).gauss.range_le ..).image _)).trans
    (Follows.below (.trans (.of_mean t fun j => (s j).into o) le) (Follows.top.image (mem o)) r),
    fun N k => a.trans (k _ _ (fun j => .of_mem ((s j).mem o) (off' j o)) (.of_mean t fun j => (s j).into o))⟩

end SteinbergForms.Sections

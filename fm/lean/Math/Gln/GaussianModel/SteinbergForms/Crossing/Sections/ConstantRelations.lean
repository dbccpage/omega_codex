import Gln.GaussianModel.SteinbergForms.Crossing.Sections.CountableGauge
noncomputable section
namespace SteinbergForms.Sections
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Asymptotics Filling Lifting Piece Finset
open Filling.Divisor (hodge std)
open Cover.Lengths (Reads sections value)
open Maass.Reduction.ValuationRanks.Valuations (diag)
variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {n q : ℕ} [n.AtLeastTwo] [NeZero q] {Y : Fibre n K} {Z : Y.Pt → Bool} {S V : Set Site} (G : Gauge Y Z S)
  {D : Filling.Divisor n} {Λ : Type} {l : Filter Λ} {A : Y.Pt → K.Sub Unit} {N C X : K.Sub Unit} {rel : Λ → K.Sub Unit} {f : Λ → K.Map Unit Unit} {m : Fin 2 → ℝ}
set_option linter.unusedSectionVars false

def two (A : Y.Pt → K.Sub Unit) (X : K.Sub Unit) (o : Option Unit) (y : Y.Pt) : K.Sub Unit := o.elim X fun _ => A y

theorem sections_eq (o : On Y.sitesᶜ X) : sections Y D (fun _ => X) = Y.frame D ⊓ X.pow _ :=
  le_antisymm (le_trans (inf_le_inf_left _ (iInf_le_of_le D (by rw [(Reads.const o).value_eq]))) (sections_const o).2) (sections_const o).1

theorem sup_two {α : Type} [SemilatticeSup α] [OrderBot α] (f : Option Unit → α) : univ.sup f = f none ⊔ f (some ()) := by
  rw [show (univ : Finset (Option Unit)) = {none, some ()} by decide]; simp

theorem reads_two (r : Reads Y A (value Y A)) (off : On Y.sitesᶜ X) (o) : Reads Y (two A X o) (value Y (two A X o)) :=
  o.rec ((congrArg _ (Reads.const off).value_eq).mpr (.const off)) fun _ => r

theorem bounded_two (off : ∀ j, On Y.sitesᶜ (rel j)) (o) : Bounded fun j => two A (rel j) o := o.rec (bounded_of_on off) fun _ => bounded_const A

variable (Y) in
abbrev ends (D) (A : Y.Pt → K.Sub Unit) (X C : K.Sub Unit) := Y.frame D ⊓ X.pow _ ⊔ sections Y D A ⊓ C.pow _

variable (S V l A N C rel f m) in
structure Retract : Prop where
  countable : V.Countable
  sub : V ⊆ S \ Y.sites
  space : On V N
  kernel (y) : A y ≤ N ∧ On V (A y)
  reads : Reads Y A (value Y A)
  valid (j) : rel j ≤ C ⊓ N ∧ On (S \ Y.sites) (rel j)
  on (j) : On ((S \ Y.sites) \ V) (f j).graph
  range : Tendsto (fun j => (f j).range) l (𝓝 C)
  split : Split l (fun _ => Y) (fun j => two A (N ⊓ (f j).preimage (rel j))) m

namespace Retract
variable (h : Retract S V l A N C rel f m)
include h

theorem on_rel (j) : On (S \ Y.sites) (N ⊓ (f j).preimage (rel j)) := Class.inf _ (On.mono h.space h.sub) (Class.HasMap.preimage (On.mono (h.on j) Set.sdiff_subset) (h.valid j).2)
theorem off (j) : On Y.sitesᶜ (N ⊓ (f j).preimage (rel j)) := On.mono (h.on_rel j) (Set.sdiff_subset_compl ..)
theorem off_map (j) : On (Y.sites ∪ V)ᶜ (f j).graph := On.mono (h.on j) (by grind)
theorem off_space : On Y.sitesᶜ N := On.mono h.space (h.sub.trans (Set.sdiff_subset_compl ..))

theorem image_eq (j) (o : On (Y.sites ∪ V) X) : (f j).image X = (f j).range ⊓ X := by
  simpa using Twigs.image_inf_pow (B := ⊤) (On.indep_compl o (h.off_map j)).symm .top_left

theorem near : Below l (fun _ => Y.unit) (fun _ => C) (f · |>.range) ∧ Below l (fun _ => Y.unit) (f · |>.range) fun _ => C :=
  have t := (isLittleO_const_iff Y.unit_pos.ne').2 (tendsto_iff_dist_tendsto_zero.1 h.range)
  ⟨.below_of_excess_le t fun _ => (excess_le_dist₂ ..).trans (dist_comm ..).le, .below_of_excess_le t fun _ => excess_le_dist₂ ..⟩

theorem rel_below : Below l (fun _ => Y.unit) rel fun j => (f j).image (N ⊓ (f j).preimage (rel j)) :=
  ((h.near.1.inf (.rfl (X := fun _ => N))).inf .rfl).mono (fun j => le_inf (h.valid j).1 le_rfl) fun j => by
    simp only [Lin.Map.image_inf_preimage, h.image_eq j (On.inr h.space)]; rfl

omit h in
theorem _root_.SteinbergForms.Sections.Below.pow {u} {X X' : Λ → K.Sub Unit} (h : Below l u X X') (κ : Type) [Finite κ] : Below l u (X · |>.pow κ) (X' · |>.pow κ) :=
  .below_of_excess_le (IsLittleO.const_mul_left h _) fun _ => (excess_pow ..).le

theorem image_relations (j) : (diag _ (f j)).image (univ.sup fun o => sections Y D (two A (N ⊓ (f j).preimage (rel j)) o)) =
    ends Y D A ((f j).image (N ⊓ (f j).preimage (rel j))) (f j).range := by
  rw [sup_two, Lin.Map.image_sup]
  refine congrArg₂ _ ((congrArg _ (sections_eq (h.off j))).trans (image_diag (Y.on_frame D) (On.mono (h.off_map j) (by simp)) (h.off j))) ?_
  simpa using! image_diag (X := ⊤) (h.reads.on_sections (D := D) h.countable (h.kernel · |>.2)) (h.off_map j) (Class.top _)

theorem image_below : Below l (fun _ => Y.unit) (fun j => (diag _ (f j)).image (univ.sup fun o => sections Y D (two A (N ⊓ (f j).preimage (rel j)) o)))
    fun j => ends Y D A (rel j) C := by
  simp only [h.image_relations]
  exact (Below.rfl.inf ((Below.of_le fun _ => Lin.Map.image_le_iff.2 inf_le_right).pow _)).sup (Below.rfl.inf (h.near.2.pow _))

variable [Unbounded l] (big : n ^ 3 • m ≤ Divisor.deg D)
include big

omit big h in
theorem _root_.SteinbergForms.Sections.stable_ends (r : Reads Y A (value Y A)) (a : ∀ y, On S (A y)) (x : On (S \ Y.sites) X) (c : On (S \ Y.sites) C) :
    (G.rep D).Stable fun a => ends Y (D + hodge n a) A X C := by
  convert (stable_top G D x).sup ((relations D G (fun _ : Unit => A) (fun _ => r) fun _ => a).stable.inf (stable_top G D c)) using 2
  simp only [Pi.sup_apply, Pi.inf_apply, univ_unique, sup_singleton, ← inf_assoc, inf_eq_left.2 (show sections Y _ A ≤ Y.frame _ from inf_le_left)]

theorem regular [HasRationals K] (count : Sᶜ.Countable) {F : Far G.parts q} (long : F.IsLong) (st : ∀ j, (G.rep D).Stable fun a => ends Y (D + hodge n a) A (rel j) C)
    (reg : Regular (S := fun _ => G.sides) l (fun _ => Y.unit) fun j => relations D G _ (reads_two h.reads (h.off j))
      (Option.rec (fun _ => On.mono (h.on_rel j) Set.sdiff_subset) fun _ y => On.mono (h.kernel y).2 (h.sub.trans Set.sdiff_subset))) :
    Regular (S := fun _ => G.sides) l (fun _ => Y.unit) fun j => ⟨G.adic D, st j⟩ := by
  generalize_proofs _ _ r on at reg
  let φ (j) : (relations D G _ (r j) (on j)).Hom (G.frames D) := ⟨fun _ => diag _ (f j), fun a b t x m _ => by
    obtain ⟨g, -, off, k⟩ := G.exists_form m
    have := diag_comm (On.indep_compl ((k D).2.1.on off) (On.mono (h.on j) (by grind)))
    rw [← (k D).2.2] at this
    exact congr($this.symm x), fun a => (h.image_relations j).trans_le (sup_le inf_le_left (inf_le_left.trans inf_le_left))⟩
  refine (like_of_near (M := fun j => (φ j).image) st fun a => ?_).regular fun W => (reg W).of_abs_le fun j => ?_
  · simp only [dist_eq_excess_add_excess]
    refine .add ?_ h.image_below
    simp only [φ, h.image_relations]
    exact (Below.rfl.inf (h.rel_below.pow _)).sup (Below.rfl.inf (h.near.1.pow _))
  have o : On (S \ Y.sites) (N ⊓ (f j).ker) := Class.inf _ (On.mono h.space h.sub) (Class.HasMap.preimage (On.mono (h.on j) Set.sdiff_subset) (Class.bot _))
  have e : (φ j).kernel = _ := piece_congr G _ (stable_top G D o) fun a => by
    change univ.sup _ ⊓ (diag _ (f j)).preimage ⊥ = _
    rw [sup_two, ← Lin.Sub.pow_bot, preimage_pow]
    erw [sections_eq (h.off j)]
    refine le_antisymm ?_ (le_inf (le_sup_of_le_left (inf_le_inf_left _ (Lin.Sub.pow_mono (inf_le_inf_left _ (Lin.Map.preimage_mono _ bot_le))))) (inf_le_right.trans (by gcongr; exact inf_le_right)))
    rw [top, Lin.Sub.pow_inf _ (f j).ker, ← inf_assoc]
    refine inf_le_inf_right _ (sup_le (by gcongr; exact inf_le_left) ((sections_const h.off_space).2.trans' (inf_le_inf_left _ (iInf_le_of_le (D + hodge n a) ?_))))
    gcongr; exact h.reads.mono (.const h.off_space) (h.kernel · |>.1)
  have := (φ j).defect_le W
  rw [e, (number_top G count long ((nsmul_nonneg h.split.nonneg _).trans big) o).1] at this
  exact (abs_of_nonneg (defect_nonneg ..)).trans_le (this.2.2.trans (zero_add _).le)

end Retract
end SteinbergForms.Sections

import Gln.GaussianModel.Foundations.Galois.Label.Extension
import Gln.GaussianModel.Foundations.Galois.Label.IndependentProducts
import Gln.GaussianModel.Foundations.Flag.Main

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Spectrum
open Set Filter Topology Galois MeasureTheory

theorem rk_split_inf {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {Z Z' W W' : α} (h : ∀ X, rk (X ⊓ Z) + rk (X ⊓ Z') = rk X)
    (k : ∀ X, rk (X ⊓ W) + rk (X ⊓ W') = rk X) (X) : rk (X ⊓ (Z ⊓ W)) + rk (X ⊓ (Z' ⊔ W')) = rk X := by
  have e (X) : rk (X ⊓ (Z ⊓ W)) + rk (X ⊓ (Z ⊓ W')) + rk (X ⊓ Z') = rk X := by rw [← inf_assoc, ← inf_assoc, k, h]
  have p : (Z' ⊔ W') ⊓ (Z ⊓ W') = Z ⊓ W' := inf_eq_right.2 (inf_le_right.trans le_sup_right)
  have q : (Z' ⊔ W') ⊓ Z' = Z' := inf_eq_right.2 le_sup_left
  have a := e (Z' ⊔ W'); have b := e (X ⊓ (Z' ⊔ W')); have c := h W'
  rw [p, q] at a; rw [inf_assoc, inf_assoc, inf_assoc, p, q] at b; rw [inf_comm W', inf_comm W'] at c
  linarith [e X, rk_sup_add_inf Z' W', rk_nonneg (X ⊓ ((Z' ⊔ W') ⊓ (Z ⊓ W))), rk_mono (inf_le_right (a := X) (b := (Z' ⊔ W') ⊓ (Z ⊓ W)))]

variable {L N : Lin} [Sited L] [Sited N] {X Y Z Z' W W' : L.Sub Unit}

structure Split (Z Z' : L.Sub Unit) : Prop where
  left : On ∅ Z
  right : On ∅ Z'
  add (X : L.Sub Unit) : rk (X ⊓ Z) + rk (X ⊓ Z') = rk X

namespace Split
variable (h : Split Z Z')
include h

theorem symm : Split Z' Z := ⟨h.2, h.1, fun X => by linarith [h.add X]⟩

theorem isCompl : IsCompl Z Z' := by
  have a := h.add Z; have b := h.add ⊤; simp at a b
  exact .of_eq a (eq_of_le_of_rk_le le_top (by simpa [a, b] using (rk_sup_add_inf Z Z').ge))

theorem unique (k : IsCompl Z W) : W = Z' :=
  eq_of_le_of_inf_le_of_sup_le (z := Z) (inf_eq_left.1 (eq_of_le_of_rk_le inf_le_left (by simpa [k.symm.inf_eq_bot] using (h.add W).ge)))
    (by simp [h.symm.isCompl.inf_eq_bot]) (by simp [k.symm.sup_eq_top])

theorem inf (k : Split W W') : Split (Z ⊓ W) (Z' ⊔ W') := ⟨(On _).inf h.1 k.1, (On _).sup h.2 k.2, rk_split_inf h.add k.add⟩

theorem distrib (X Y) : (X ⊔ Y) ⊓ Z = X ⊓ Z ⊔ Y ⊓ Z := by
  have p (Z) := rk_sup_add_inf (X ⊓ Z) (Y ⊓ Z); simp only [← inf_inf_distrib_right] at p
  have l (Z) : X ⊓ Z ⊔ Y ⊓ Z ≤ (X ⊔ Y) ⊓ Z := by simp only [inf_comm _ Z, le_inf_sup]
  refine (eq_of_le_of_rk_le (l Z) ?_).symm
  linarith [p Z, p Z', h.add X, h.add Y, h.add (X ⊔ Y), h.add (X ⊓ Y), rk_sup_add_inf X Y, rk_mono (l Z')]

end Split

variable (L) in
def centre : Sublattice (L.Sub Unit) :=
  ⟨{Z | ∃ Z', Split Z Z'}, fun _ ⟨_, h⟩ _ ⟨_, k⟩ => ⟨_, (h.symm.inf k.symm).symm⟩, fun _ ⟨_, h⟩ _ ⟨_, k⟩ => ⟨_, h.inf k⟩⟩

instance : DistribLattice (centre L) := .ofInfSupLe fun ⟨Z, _, h⟩ X Y => show Z ⊓ (X.1 ⊔ Y.1) ≤ Z ⊓ X.1 ⊔ Z ⊓ Y.1 by simp only [inf_comm Z, h.distrib, le_rfl]

instance : BoundedOrder (centre L) := Subtype.boundedOrder ⟨⊤, by simp, by simp, by simp⟩ ⟨⊥, by simp, by simp, by simp⟩

theorem centre_isCompl {Z W : centre L} : IsCompl Z W ↔ IsCompl Z.1 W.1 := by simp only [isCompl_iff, disjoint_iff, codisjoint_iff, Subtype.ext_iff]; rfl

instance : ComplementedLattice (centre L) := ⟨fun ⟨_, _, h⟩ => ⟨⟨_, _, h.symm⟩, centre_isCompl.2 h.isCompl⟩⟩

variable (L) in
def Stone : Type := {x : centre L → Bool | x ⊤ = true ∧ x ⊥ = false ∧ ∀ Z W, x (Z ⊓ W) = (x Z && x W) ∧ x (Z ⊔ W) = (x Z || x W)}
  deriving TopologicalSpace

instance : CompactSpace (Stone L) := isCompact_iff_compactSpace.1 <| IsClosed.isCompact <| by
  have c (f : Bool → Bool → Bool) (Z W : centre L) : Continuous fun x : centre L → Bool => f (x Z) (x W) :=
    (continuous_of_discreteTopology (f := f.uncurry)).comp₂ (continuous_apply Z) (continuous_apply W)
  simp only [ofPred_and, ofPred_forall]
  refine .inter ?_ (.inter ?_ (isClosed_iInter fun _ => isClosed_iInter fun _ => .inter ?_ ?_)) <;> exact isClosed_eq (by fun_prop) (by first | exact c .. | fun_prop)

def basic (Z : centre L) : Set (Stone L) := {x | x.1 Z}

section
variable {Z W : centre L}

@[simp] theorem basic_top : basic (⊤ : centre L) = univ := eq_univ_of_forall fun x => x.2.1
@[simp] theorem basic_bot : basic (⊥ : centre L) = ∅ := Set.ext fun x => by simp [basic, x.2.2.1]
@[simp] theorem basic_inf : basic (Z ⊓ W) = basic Z ∩ basic W := Set.ext fun x => by simp [basic, x.2.2.2]
@[simp] theorem basic_sup : basic (Z ⊔ W) = basic Z ∪ basic W := Set.ext fun x => by simp [basic, x.2.2.2]

theorem le_of_basic (h : basic Z ⊆ basic W) : Z ≤ W := by
  classical
  by_contra n
  obtain ⟨J, p, l, d⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal (F := .principal Z) (I := .principal W)
    (disjoint_left.2 fun _ a b => n (le_trans a b))
  have z : Z ∉ J := disjoint_left.1 d (le_refl Z)
  have i (A B) : A ⊓ B ∈ J ↔ A ∈ J ∨ B ∈ J := ⟨p.mem_or_mem, fun h => h.elim (J.lower inf_le_left) (J.lower inf_le_right)⟩
  exact of_decide_eq_true (@h ⟨fun A => A ∉ J, decide_eq_true fun t => z (J.lower le_top t), by simp, by simp [i]⟩ (decide_eq_true z)) (l (le_refl W))

end

instance : MeasurableSpace (Stone L) := .generateFrom (range basic)

theorem measurable_basic (Z : centre L) : MeasurableSet (basic Z) := .basic _ ⟨Z, rfl⟩

variable [Complete L] [Complete N]

variable (L) in
theorem exists_stone : ∃ u : Label L (Stone L), ∀ Z, u (basic Z) = Z.1 := by
  have e : ∀ Z : centre L, basic.invFun (basic Z) = Z := Function.leftInverse_invFun fun _ _ h => (le_of_basic h.le).antisymm (le_of_basic h.ge)
  refine (Label.exists_of_compact (𝒜 := range (basic (L := L))) ⟨⟨⊥, basic_bot⟩, ?_, ?_⟩ rfl (fun V => (basic.invFun V).1) ?_ ?_ ?_ ?_ ?_).imp
    fun u h Z => by rw [h _ ⟨Z, rfl⟩, e]
  · rintro _ ⟨Z, rfl⟩
    exact (exists_isCompl Z).imp fun W h => (IsCompl.of_eq (by simpa using congrArg basic h.inf_eq_bot) (by simpa using congrArg basic h.sup_eq_top)).compl_eq.symm
  · rintro _ _ ⟨Z, rfl⟩ ⟨W, rfl⟩; exact ⟨_, basic_sup⟩
  · rintro _ ⟨Z, rfl⟩ _ ⟨W, rfl⟩; rw [← basic_sup, e, e, e]; rfl
  · rintro _ ⟨Z, rfl⟩ _ ⟨W, rfl⟩; rw [← basic_inf, e, e, e]; rfl
  · rw [← basic_bot, e]; rfl
  · rw [← basic_top, e]; rfl
  · rintro _ ⟨Z, rfl⟩ ε h
    exact ⟨_, ⟨Z, rfl⟩, isClosed_induced (isClosed_eq (continuous_apply (A := fun _ => Bool) Z) continuous_const), le_rfl, by simpa using h.le⟩

variable (L) in
def stone : Label L (Stone L) := (exists_stone L).choose

@[simp] theorem stone_basic (Z : centre L) : stone L (basic Z) = Z.1 := (exists_stone L).choose_spec Z

theorem split_basic (Z : centre L) : Split (stone L (basic Z)) (stone L (basic Z)ᶜ) := by
  obtain ⟨W, w⟩ := Z.2
  rw [← stone_basic] at w; rwa [w.unique ((stone L).isCompl (measurable_basic Z))]

theorem split_stone {V} (m : MeasurableSet V) : Split (stone L V) (stone L Vᶜ) := by
  refine measurable_induction (P := fun V => Split (stone L V) (stone L Vᶜ)) rfl (forall_mem_range.2 split_basic) (basic_bot (L := L) ▸ split_basic ⊥)
    (fun V _ h => by simpa using h.symm) (fun V W v w h k => ?_) (fun W V w v e h => ?_) m
  · rw [compl_union, Label.union _ v w, Label.inter _ v.compl w.compl]; exact (h.symm.inf k.symm).symm
  have a := (stone L).tendsto w v e; have b := (stone L).tendsto_compl w v e
  exact ⟨On.of_tendsto a (.of_forall fun n => (h n).1), On.of_tendsto b (.of_forall fun n => (h n).2), fun X => tendsto_nhds_unique
    ((Flag.tendsto_rk (tendsto_const_nhds.inf_nhds a)).add (Flag.tendsto_rk (tendsto_const_nhds.inf_nhds b))) (by simp [(h _).add])⟩

theorem stone_on : (stone L).In (On ∅) := Label.in_of_measurable _ fun _ m => (split_stone m).1

theorem stone_inv (X : L.Sub Unit) : (stone L).Inv X := Label.inv_iff.2 fun V m => by
  refine (eq_of_le_of_rk_le (by simp) ?_).ge
  have := rk_sup_add_inf (X ⊓ stone L V) (X ⊓ stone L Vᶜ)
  rw [← inf_inf_distrib_left, ((stone L).isCompl m).inf_eq_bot, (split_stone m).add] at this; simpa [rk_bot] using this.ge

structure IsLevelFunctionOf (θ : Stone L → ℝ) (y : Flag (L.Sub Unit)) : Prop where
  measurable : Measurable θ
  central (t) : y t ∈ centre L
  event (t) : stone L (θ ⁻¹' Ici t) = y t
  near (x) {s t} : s < θ x → θ x < t → ∃ Z, x ∈ basic Z ∧ Z.1 ≤ y s ∧ Disjoint Z.1 (y t)

theorem exists_isLevelFunctionOf {y : Flag (L.Sub Unit)} (c : ∀ t, y t ∈ centre L) {a b} (top : y a = ⊤) (bot : y b = ⊥) : ∃ θ, IsLevelFunctionOf θ y := by
  let Y t : centre L := ⟨y t, c t⟩
  have anti {s t} (l : s ≤ t) : basic (Y t) ⊆ basic (Y s) := by rw [← inf_eq_left.2 (show Y t ≤ Y s from y.step_le l), basic_inf]; simp
  have lub (x : Stone L) := Real.isLUB_sSup (s := {t | x ∈ basic (Y t)}) ⟨a, by simp [show Y a = ⊤ from Subtype.ext top]⟩
    ⟨b, fun t h => le_of_not_ge fun l => by simpa [show Y b = ⊥ from Subtype.ext bot] using anti l h⟩
  let θ (x : Stone L) := sSup {t | x ∈ basic (Y t)}
  have lt {x t} (l : t < θ x) : x ∈ basic (Y t) := let ⟨_, m, k, _⟩ := (lub x).exists_between l; anti k.le m
  have ge {x t} (m : x ∈ basic (Y t)) : t ≤ θ x := (lub x).1 m
  have key (t) : MeasurableSet (θ ⁻¹' Ici t) ∧ stone L (θ ⁻¹' Ici t) = y t := by
    obtain ⟨s, -, l, lim⟩ := exists_seq_strictMono_tendsto t
    have e (x) : ∀ᶠ n in atTop, x ∈ basic (Y (s n)) ↔ x ∈ θ ⁻¹' Ici t := (le_or_gt t (θ x)).elim
      (fun h => .of_forall fun n => iff_of_true (lt ((l n).trans_le h)) h) fun h => (lim.eventually_const_lt h).mono fun n k => iff_of_false (mt ge k.not_ge) h.not_ge
    have m := measurableSet_of_tendsto_indicator atTop (fun _ => measurable_basic _) e
    exact ⟨m, tendsto_nhds_unique ((stone L).tendsto (fun _ => measurable_basic _) m e)
      (by simpa using! (y.tendsto_lt t).comp (tendsto_nhdsWithin_iff.2 ⟨lim, .of_forall l⟩))⟩
  refine ⟨θ, measurable_of_Ici fun t => (key t).1, c, fun t => (key t).2, fun x s t l k => ?_⟩
  obtain ⟨W, h⟩ := exists_isCompl (Y t)
  have : x ∈ basic (Y t ⊔ W) := by simp [h.sup_eq_top]
  rw [basic_sup] at this
  exact ⟨Y s ⊓ W, basic_inf.ge ⟨lt l, this.resolve_left (mt ge k.not_ge)⟩, inf_le_left (α := L.Sub Unit), (centre_isCompl.1 h).1.symm.inf_left' _⟩

theorem IsLevelFunctionOf.image {θ θ'} {y : Flag (L.Sub Unit)} (σ : Emb L N) (h : IsLevelFunctionOf θ y) (k : IsLevelFunctionOf θ' (y.map (.ofEmb σ))) :
    ((stone L).map θ h.1).image σ = (stone N).map θ' k.1 := by
  refine Label.ext_of_generators (borel_eq_generateFrom_Ici ℝ) (forall_mem_range.2 fun t => ?_)
  have m : MeasurableSet (Ici t) := measurableSet_Ici
  obtain ⟨Z, s⟩ := k.central t
  have c (u : Label N ℝ) (e : u (Ici t) = σ (y t)) : u (Ici t)ᶜ = Z := s.unique (by simpa [e] using u.isCompl m)
  rw [c, c] <;> simp [h.event, k.event]

end GaussianFoundations.Nullstellensatz.Spectrum

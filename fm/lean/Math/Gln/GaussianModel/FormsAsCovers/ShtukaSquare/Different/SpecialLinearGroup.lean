import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Different.Main
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.Topology.Algebra.OpenSubgroup

noncomputable section
namespace FormsAsCovers.Blur.Different
open Grand GaussianFoundations GaussianFoundations.Galois 𝔸 Diagonal Hodge Filter Topology
open Matrix hiding vec
open scoped Matrix.Norms.Elementwise Pointwise MatrixGroups

theorem character_eq_one {ι F A : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι] [Field F] [CharZero F] [CommGroup A] (χ : Matrix.SpecialLinearGroup ι F →* A) (g) : χ g = 1 := by
  have val {i j : ι} (h : i ≠ j) (c : F) (z) : (Matrix.SpecialLinearGroup.diag2n h c z).1 = 1 + Matrix.single i i (c - 1) + Matrix.single j j (c⁻¹ - 1) := by
    ext a b; simp only [Matrix.SpecialLinearGroup.diag2n, diagonal_apply, Matrix.add_apply, one_apply, Matrix.single_apply]; grind
  have mul (g h : Matrix.SpecialLinearGroup ι F) : (g * h).1 = g.1 * h.1 := rfl
  have one {i j : ι} (h : i ≠ j) (a : F) : χ (.transvection h a) = 1 := by
    have : Matrix.SpecialLinearGroup.transvection h a * (.transvection h (a / 3) * .diag2n h 2 two_ne_zero) = .diag2n h 2 two_ne_zero * .transvection h (a / 3) := Subtype.ext <| by
      simp only [mul, val]; simp [Matrix.SpecialLinearGroup.transvection, Matrix.transvection, mul_add, add_mul, h, h.symm]
      ext a b; simp only [Matrix.add_apply, Matrix.single_apply]; grind
    simpa [mul_comm (χ (.diag2n ..))] using congrArg χ this
  refine Matrix.SpecialLinearGroup.diagonal_transvection_induction' (χ · = 1) g (fun i j h c z => ?_) (fun _ _ => one) (by simp +contextual)
  have : Matrix.SpecialLinearGroup.diag2n h c z = .transvection h (c - 1) * .transvection h.symm 1 * .transvection h (c⁻¹ - 1) * .transvection h.symm (-c) := Subtype.ext <| by
    simp only [mul, val]; simp [Matrix.SpecialLinearGroup.transvection, Matrix.transvection, mul_add, add_mul, h, h.symm]
    ext a b; simp only [Matrix.add_apply, Matrix.single_apply]; split_ifs <;> grind
  simp [this, one]

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {A B C K : Subgroup G}

structure IsCell (A : Subgroup G) : Prop where
  isOpen : IsOpen (A : Set G)
  compact : IsCompact (A : Set G)

def conjugate (g : G) (A : Subgroup G) : Subgroup G := A.comap (MulAut.conj g⁻¹).toMonoidHom

omit [TopologicalSpace G] [IsTopologicalGroup G] in
@[simp] theorem mem_conjugate {g h : G} : h ∈ conjugate g A ↔ g⁻¹ * h * g ∈ A := by simp [conjugate]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem relIndex_conjugate (g : G) : (conjugate g A).relIndex (conjugate g B) = A.relIndex B := by
  rw [conjugate, Subgroup.relIndex_comap, conjugate, Subgroup.map_comap_eq_self_of_surjective (MulEquiv.surjective _)]

namespace IsCell

theorem of_le (h : IsCell B) (o : IsOpen (A : Set G)) (l : A ≤ B) : IsCell A := ⟨o, h.compact.of_isClosed_subset (A.isClosed_of_isOpen o) l⟩
theorem inf (a : IsCell A) (b : IsCell B) : IsCell (A ⊓ B) := a.of_le (a.isOpen.inter b.isOpen) inf_le_left

theorem conj (h : IsCell A) (g) : IsCell (conjugate g A) :=
  let e := (Homeomorph.mulLeft g⁻¹).trans (.mulRight g⁻¹⁻¹); ⟨e.isOpen_preimage.2 h.isOpen, e.isCompact_preimage.2 h.compact⟩

theorem ne_zero (a : IsCell A) (b : IsCell B) : A.relIndex B ≠ 0 :=
  have : CompactSpace B := isCompact_iff_compactSpace.1 b.compact
  have := (A.subgroupOf B).quotient_finite_of_isOpen (a.isOpen.preimage continuous_subtype_val)
  Subgroup.index_ne_zero_of_finite

theorem exists_cosets (a : IsCell A) (b : IsCell B) : ∃ (k : ℕ) (c : Fin (k + 1) → B), A.relIndex B = k + 1 ∧ ∀ g ∈ B, ∃! i, (c i).1⁻¹ * g ∈ A := by
  obtain ⟨k, e⟩ := Nat.exists_eq_add_one_of_ne_zero (a.ne_zero b)
  let f : B ⧸ A.subgroupOf B ≃ Fin (k + 1) := (Nat.equivFinOfCardPos (a.ne_zero b)).trans (finCongr e)
  refine ⟨k, fun i => (f.symm i).out, e, fun g m => (existsUnique_congr fun i => ?_).1 (f.symm.bijective.existsUnique (QuotientGroup.mk ⟨g, m⟩))⟩
  nth_rw 1 [← QuotientGroup.out_eq' (f.symm i)]; exact QuotientGroup.eq

theorem relIndex_conj (perfect : ∀ (χ : G →* ℚˣ) g, χ g = 1) (k : IsCell K) (a : IsCell A) {g} (l : A ≤ K) (l' : conjugate g A ≤ K) :
    (conjugate g A).relIndex K = A.relIndex K := by
  let vol (A : Subgroup G) : ℚ := (A ⊓ K).relIndex A / (A ⊓ K).relIndex K
  have eq {A B} (a : IsCell A) (b : IsCell B) (l : B ≤ A ⊓ K) : vol A = B.relIndex A / B.relIndex K := by
    rw [← B.relIndex_mul_relIndex _ A l inf_le_left, ← B.relIndex_mul_relIndex _ K l inf_le_right, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_left _ _ (Nat.cast_ne_zero.2 (b.ne_zero (a.inf k)))]
  have mul {A B} (a : IsCell A) (b : IsCell B) (l : B ≤ A) : vol A = B.relIndex A * vol B := by
    rw [eq a (b.inf k) (inf_le_inf_right _ l), ← Subgroup.relIndex_mul_relIndex _ B A inf_le_left l]; push_cast [vol]; ring
  have conj {A} (a : IsCell A) (g) : vol (conjugate g A) = vol (conjugate g K) * vol A := by
    have := (a.inf k).ne_zero k
    rw [mul (a.conj g) ((a.inf k).conj g) (Subgroup.comap_mono inf_le_left), mul (k.conj g) ((a.inf k).conj g) (Subgroup.comap_mono inf_le_right)]
    simp only [relIndex_conjugate, vol]; field_simp
  have one : vol (conjugate g K) = 1 := congrArg Units.val <| perfect (MonoidHom.toHomUnits (M := ℚ) ⟨⟨fun g => vol (conjugate g K), by
    simp [show conjugate 1 K = K by ext; simp, vol]⟩, fun g h => .trans (congrArg vol (by ext; simp [mul_assoc])) (conj (k.conj h) g)⟩) g
  have := conj a g
  rw [one] at this
  simpa [vol, inf_eq_left.2 l, inf_eq_left.2 l'] using this

end IsCell
end

variable {P : Type} [Fintype P] [DecidableEq P] {q : P → ℕ} [∀ p, Fact (q p).Prime] {k m : ℕ}

variable (q k) in
abbrev Special := ∀ p, SL(k, ℚ_[q p])

theorem perfect (two : 2 ≤ k) (χ : Special q k →* ℚˣ) (g) : χ g = 1 :=
  have := Fin.nontrivial_iff_two_le.2 two
  DFunLike.congr_fun (MonoidHom.pi_ext (f := χ) (g := 1) fun p => character_eq_one (ι := Fin k) (F := ℚ_[q p])
    (χ.comp (.mulSingle (fun p => SL(k, ℚ_[q p])) p))) g

variable (q k) in
def level (m : ℕ) : Subgroup (Special q k) where
  carrier := {g | ∀ p, ‖(g p).1 - 1‖ ≤ rad (q p) (m + 1)}
  one_mem' p := by rw [Pi.one_apply, val_one, sub_self, norm_zero]; exact (rad_pos _).le
  mul_mem' {g h} a b p := norm_sub_le_of (by
    rw [Pi.mul_apply, val_mul, ← mul_sub_one]; grw [norm_mul_le, norm_le_one ((a p).trans (rad_lt_one m.succ_pos).le), one_mul, b p]) (a p)
  inv_mem' {g} a p := by
    have := norm_inv_mul ((a p).trans_lt (rad_lt_one m.succ_pos)) ((g p).1 - 1)
    rw [mul_sub_one, ← val_mul, inv_mul_cancel, val_one, norm_sub_rev] at this
    exact this.trans_le (a p)

omit [Fintype P] [DecidableEq P] in
theorem inv_mul_mem_level {g h : Special q k} {m'} (a : g ∈ level q k m) : g⁻¹ * h ∈ level q k m' ↔ ∀ p, ‖(h p).1 - (g p).1‖ ≤ rad (q p) (m' + 1) := forall_congr' fun p => by
  rw [← norm_inv_mul ((a p).trans_lt (rad_lt_one m.succ_pos)) ((h p).1 - _), mul_sub, ← val_mul _ (g p), inv_mul_cancel]; rfl

omit [DecidableEq P] in
theorem isCell_level (m) : IsCell (level q k m) := by
  have : (level q k m : Set (Special q k)) = .pi .univ fun p => {g : SL(k, ℚ_[q p]) | g.1 ∈ Metric.closedBall 1 (rad (q p) (m + 1))} :=
    Set.ext fun _ => by simp only [Set.mem_univ_pi, mem_closedBall_iff_norm]; rfl
  exact ⟨this ▸ isOpen_set_pi Set.finite_univ fun p _ => (IsUltrametricDist.isOpen_closedBall (1 : Mat (q p) k) (rad_pos _).ne').preimage continuous_subtype_val,
    this ▸ isCompact_univ_pi fun p => SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage (isCompact_closedBall (1 : Mat (q p) k) _)⟩

omit [DecidableEq P] in
theorem eventually_level {U} (h : U ∈ 𝓝 (1 : Special q k)) : ∀ᶠ m in atTop, (level q k m : Set _) ⊆ U := by
  rw [nhds_pi, mem_pi'] at h
  obtain ⟨_, V, near, sub⟩ := h
  have this (p) : ∀ᶠ m in atTop, ∀ g : SL(k, ℚ_[q p]), ‖g.1 - 1‖ ≤ rad (q p) (m + 1) → g ∈ V p := by
    obtain ⟨W, w, l⟩ := (mem_nhds_induced Subtype.val _ _).1 (near p)
    obtain ⟨ε, pos, ball⟩ := (Metric.mem_nhds_iff (α := Mat (q p) k) (x := 1)).1 w
    exact ((tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : (q p).Prime).one_lt)).inv_tendsto_atTop.eventually_lt_const pos).mono fun m small g a =>
      l (ball (mem_ball_iff_norm.2 (a.trans_lt ((rad_anti m.lt_succ_self).trans small))))
  exact (eventually_all.2 this).mono fun m l g a => sub fun p _ => l p _ (a p)

variable {n : ℕ} [HasField n] [NeZero n] (ι : ∀ p, Fld n →+* ℚ_[q p]) (inj : q.Injective)

def labels : Special q (frank n) →* Label n := .noncommPiCoprod (fun p => label (ι p)) fun _ _ ne g => commute_away (label_mem_away _ (inj.ne ne.symm) g)

theorem labels_single (p g) : labels ι inj (Pi.mulSingle p g) = label (ι p) g := MonoidHom.noncommPiCoprod_mulSingle ..

theorem labels_mem {H : Subgroup (Label n)} {g : Special q (frank n)} (h : ∀ p, label (ι p) (g p) ∈ H) : labels ι inj g ∈ H :=
  Subgroup.pi_mem_of_mulSingle_mem (H := H.comap (labels ι inj)) g fun p => Subgroup.mem_comap.2 ((labels_single ι inj p _).symm ▸ h p)

theorem labels_mem_away {g : Special q (frank n)} {p} (h : g p = 1) : labels ι inj g ∈ away (ι p) := by
  refine labels_mem ι inj fun p' => ?_
  obtain rfl | ne := eq_or_ne p p'
  exacts [by simp only [h, map_one, one_mem], label_mem_away _ (inj.ne ne) _]

theorem labels_eq (g p) : labels ι inj g = label (ι p) (g p) * labels ι inj (Function.update g p 1) := by
  rw [← labels_single ι inj, ← map_mul]; congr 1; funext p'; obtain rfl | ne := eq_or_ne p' p <;> simp [*]

theorem continuous_labels : Continuous (labels ι inj) := by
  have this (s : Finset P) : Continuous fun g : Special q (frank n) => labels ι inj (s.piecewise g 1) := by
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | insert p s out i =>
      refine (((continuous_label (ι p)).comp (continuous_apply p)).mul i).congr fun g => ?_
      simp only [Pi.mul_apply, Function.comp_apply, ← labels_single ι inj, ← map_mul]
      congr 1; funext p'; obtain rfl | ne := eq_or_ne p' p <;> simp [Finset.piecewise, *]
  simpa using this .univ

end FormsAsCovers.Blur.Different

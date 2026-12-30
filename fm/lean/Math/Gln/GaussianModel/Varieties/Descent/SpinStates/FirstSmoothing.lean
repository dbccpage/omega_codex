import Gln.GaussianModel.Varieties.Descent.SpinStates.WildSquare
import Gln.GaussianModel.Varieties.Descent.Cycle
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2000
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent
open GaussianFoundations (Site)
variable {F F' R : Type} [OpField F] [Algebra Qbar F] [OpField F'] [Algebra Qbar F'] [OpField R] [Algebra Qbar R] {S : Blocks} [Nonempty S.ι] {γ : Germs F R} {γ' : Germs F' R}
  {K : Smoother R S} {v : Window R S γ.n} {Y : Submodule (UltraPower R γ.filter) (UltraPower R γ.filter)}
local notation "𝕌" => UltraPower R γ.filter
local notation "𝕍" => UltraPower R γ'.filter

namespace Arm
variable (A : Arm γ K v)

omit [Nonempty S.ι] in
theorem nodes_subset : ∀ N ∈ List.ofFn A.first.nth ++ [A.m.1], N.sites ⊆ .range A.frame := List.forall_mem_append.2
  ⟨List.forall_mem_ofFn_iff.2 fun k => ((A.first.subset k).trans A.first_sites).trans zone_subset, List.forall_mem_singleton.2 (A.m_sites ▸ zone_subset)⟩

theorem lies_head : Lies (v.sites ∪ .range A.frame) A.head := by
  rw [head, Middle.chain_eq]
  refine lies_inf (lies_span ((v.lies_ops _ (.inr ⟨_, rfl⟩)).mono Set.subset_union_left)) (lies_inf (lies_iInf fun k =>
    ((Model.lies_deg ..).apply _).mono (Set.subset_union_of_subset_right (((A.first.subset k).trans A.first_sites).trans zone_subset) _)) ?_)
  have all : ∀ N ∈ v.1 :: (List.ofFn A.first.nth ++ [A.m.1]), N.sites ⊆ v.sites ∪ .range A.frame :=
    List.forall_mem_cons.2 ⟨Set.subset_union_left, fun N m => (A.nodes_subset N m).trans Set.subset_union_right⟩
  generalize List.ofFn A.first.nth ++ [A.m.1] = L, v.sites ∪ .range A.frame = T at all
  generalize v.1 = N at all
  induction L generalizing N with
  | nil => exact lies_top
  | cons N' L ih =>
    exact lies_inf (lies_iInf fun _ => lies_sup (((N.lies_mark _).apply _).mono (all N (by simp))) (((N'.lies_mark _).apply _).mono (all N' (by simp)))) (ih N' fun _ m => all _ (.tail _ m))

theorem centre_eq : (A.m.var γ.filter).deg K.centre = A.m.deg _ (A.m.a · + (K.centre : ℤ)) := A.m.deg_eq (by rw [A.m_L]; exact K.centre_mem)

set_option maxHeartbeats 800000 in
theorem isRat_head {B : Heart.Bundle R S.width} (P : Probe B γ.n K.len) (A : Arm γ K P.v) (d : Disjoint P.sites (.range A.frame)) {θ : 𝕌ˣ} (o : Lies (.range A.frame : Set Site)ᶜ θ.1)
    (rat : ∀ j, IsRat γ.emb.toOpHom (img (P.marks _ K.centre j) θ.1)) (r : IsRat γ.emb.toOpHom Y) (l : Lies (.range A.frame) Y) (le : Y ≤ (A.m.var _).deg K.centre) :
    IsRat γ.emb.toOpHom (img (P.total _ none ⊓ (A.head ⊓ Y)) θ.1) := by
  have fix {X : Submodule 𝕌 𝕌} [Module.Finite 𝕌 X] (l : Lies (.range A.frame) X) : img X θ.1 = X :=
    (mem_keeping.1 (keeps_apart (l.apart o disjoint_compl_right))).antisymm (le_of_le_of_eq (keeps_apart (l.apart (lies_inv o) disjoint_compl_right)) (img_unit θ).symm)
  have : Module.Finite 𝕌 Y := let ⟨_, _, e⟩ := r; e ▸ inferInstance
  have top := (rat none).inf (r.inf (.iInf fun k => (A.first_rat.copy (A.first.g k)).1))
  rw [← fix (lies_inf l (lies_iInf fun k => ((Model.lies_deg (A.first.nth k) _).apply _).mono (((A.first.subset k).trans A.first_sites).trans zone_subset))), ← img_inf_unit] at top
  generalize e : P.marks γ.filter K.centre none ⊓ _ = Z at top
  rw [show P.total _ none ⊓ (A.head ⊓ Y) = Z ⊓ path (Model.diag _) P.v.1 (.ofFn A.first.nth ++ [A.m.1]) by
    rw [← e, head, Middle.chain_eq, P.marks_eq]; ext; simp only [Submodule.mem_inf]; grind only]
  have all : ∀ N ∈ List.ofFn A.first.nth ++ [A.m.1], ∃ y, N.Rational y (marksAndDuals S) ∧ Z ≤ N.deg _ y := List.forall_mem_append.2
    ⟨List.forall_mem_ofFn_iff.2 fun k => ⟨_, A.first_rat.copy _, e.ge.trans (inf_le_right.trans (inf_le_right.trans (iInf_le _ k)))⟩,
      List.forall_mem_singleton.2 ⟨_, A.m_rat, e.ge.trans (inf_le_right.trans (inf_le_left.trans (le.trans A.centre_eq.le)))⟩⟩
  have dis : (List.ofFn A.first.nth ++ [A.m.1]).Pairwise (Disjoint ·.sites ·.sites) := List.pairwise_append.2 ⟨List.pairwise_ofFn.2 fun _ _ l => A.first.disjoint l.ne, by simp,
    List.forall_mem_ofFn_iff.2 fun k => List.forall_mem_singleton.2 (.mono ((A.first.subset k).trans A.first_sites) A.m_sites.le zone_disjoint)⟩
  have sub := A.nodes_subset
  generalize List.ofFn A.first.nth ++ [A.m.1] = L at all dis sub
  have first : ∃ (D : Submodule 𝕌 𝕌) (T : Set Site), Module.Finite 𝕌 D ∧ Z ≤ D ∧ (∀ N ∈ L, Disjoint T N.sites) ∧ ∀ p : S.Spot,
      Lies T (img D θ.1, img (P.v.mark γ.filter p.mark) θ.1) ∧ IsRat γ.emb.toOpHom (img (D ⊓ P.v.mark γ.filter p.mark) θ.1) :=
    ⟨P.marks _ K.centre none, _, inferInstance, e.ge.trans inf_le_left, fun N m => disjoint_compl_left.mono_right (sub N m), fun p =>
      ⟨lies_prod.2 ⟨lies_img (((P.lies_marks _).apply _).mono d.subset_compl_right) o, lies_img (((P.v.lies_mark _).apply _).mono A.apart.subset_compl_right) o⟩,
        by convert rat p using 2; rw [P.marks_eq, P.marks_eq, P.total_none]; exact inf_right_comm ..⟩⟩
  clear e
  generalize P.v.1 = N at first
  induction L generalizing N with
  | nil => rwa [path, inf_top_eq]
  | cons N' L ih =>
    obtain ⟨D, T, _, le, d, h⟩ := first
    obtain ⟨y, r, le'⟩ := all N' (by simp)
    have a := (N'.lies_deg γ.filter).apply y
    have b := (N'.lies_mark γ.filter).apply
    have fa := fix (a.mono (sub N' (by simp)))
    have fb m := fix ((b m).mono (sub N' (by simp)))
    convert (IsRat.iInf fun p => top.inf_sup (le_inf (img_mono le) ((img_mono le').trans fa.le)) ((h p).1.apart (lies_prod.2 ⟨a, b _⟩) (d N' (by simp)))
      (img_inf_unit D _ ▸ (h p).2) (r.2 _ (.inr ⟨p, rfl⟩))).inf (ih (fun _ m => all _ (.tail _ m)) dis.of_cons (fun _ m => sub _ (.tail _ m)) N'
        ⟨N'.deg _ y, _, inferInstance, le', fun _ => List.rel_of_pairwise_cons dis, fun p => by rw [img_inf_unit, fa, fb]; exact ⟨lies_prod.2 ⟨a, b _⟩, r.2 _ (.inl ⟨p, rfl⟩)⟩⟩) using 1
    have (p : S.Spot) : img (N.mark γ.filter p.mark) θ.1 ⊔ N'.mark _ (p.dual 1) = img (N.mark _ p.mark ⊔ N'.mark _ (p.dual 1)) θ.1 := by rw [img_sup, fb]
    simp only [this]
    ext x; by_cases m : x * θ⁻¹.1 ∈ Z <;> simp only [img_unit, mem_pre, path, Submodule.mem_inf, Submodule.mem_iInf, m, true_and, false_and, and_false]

theorem ops_mem : (v.var γ.filter).ops ⊆ A.ring := fun _ m => le_sup_left (α := Subring _) (v.ops_subset m)

theorem mem_main {β : 𝕌 →+ 𝕍} (h : HomOn A.ring β) {z} (le : Y ≤ (A.m.var _).deg K.centre) (k : ∀ g ∈ A.ring, (∀ x ∈ A.head ⊓ Y, x * g = 0) → z * β g = 0) :
    z ∈ ((v.var γ.filter).map β).deg K.centre ⊓ kernel (β <| A.g ·) :=
  ⟨Ideal.mem_span_singleton'.2 ⟨z, by
    simpa [h.1, mul_sub, sub_eq_zero] using k _ (sub_mem (A.ops_mem (.inr ⟨K.centre, rfl⟩)) (one_mem _)) fun _ m => (v.valid.projects _).eq_pre.le m.1.1⟩,
    mem_kernel.2 fun r => k _ (A.first_le (A.smooths.link.right r)) fun _ m =>
      mem_kernel.1 ((A.smooths.between (A.v_L ▸ K.centre_mem) (A.m_L ▸ K.centre_mem)).1 ⟨⟨m.1.1, le m.2⟩, m.1.2⟩) r⟩

omit [Nonempty S.ι] in
theorem mem_along {E : Extension γ γ'} {β : 𝕌 →+ 𝕍} (h : ∀ {x}, Lies (.range A.frame) x → β x = E.ι x) {z s} [Module.Finite 𝕌 Y] (l : Lies (zone A.frame s) Y)
    (k : ∀ g ∈ A.ring, (∀ x ∈ A.head ⊓ Y, x * g = 0) → z * β g = 0) : z ∈ along E.ι.toRingHom Y := by
  obtain ⟨e, p, l⟩ := exists_projects_zone l
  replace l := (lying 𝕌 _).sub_mem l (one_mem _)
  rw [p.eq_pre, along_pre, along_bot]
  exact (congrArg _ (h l).symm).trans (k _ (le_sup_right (α := Subring _) l) fun _ m => p.eq_pre.le m.2)
end Arm

theorem Slot.head_le {A : Arm γ K v} {E : Extension γ γ'} (s : Slot A E) (d : Disjoint s.home (s.g '' .range A.frame)) (good : s.Good ⊤) {X}
    (h : ∀ x ∈ A.ring, x ∈ A.head ⊓ (A.m.var _).deg K.centre → s.β x ∈ X) : s.head ≤ X := fun x m => by
  have c : Compatible fun _ : Unit => s := ⟨Subsingleton.pairwise, Subsingleton.pairwise, fun _ _ => d⟩
  obtain ⟨mX, rX⟩ := c.spins fun _ => good
  obtain ⟨mm, rm⟩ := c.free (p := fun _ => A.m) (T := (frames fun _ : Unit => s)ᶜᶜ) (fun _ => ⟨A.m_sites, by simp [A.m_a], A.m_L⟩) (by rw [compl_compl]; exact zones_subset)
  have le := (c.joined (e := id) (fun _ => A.smooths.1) (fun _ => A.first_le) (fun _ => rfl) mX mm (by simp) fun _ _ _ => ⟨fun _ => id, fun _ => id⟩).le_img rX rm ()
    (x := fun _ => K.centre) (y := fun _ => K.centre) (by simp [Pi.le_def]; grind only [Smoother.high, Smoother.centre]) (by simp [Pi.le_def]; grind only [Smoother.high, Smoother.centre])
  simp only [degs, iInf_const, top_inf_eq] at le
  have a := A.ops_mem (.inr ⟨K.centre, rfl⟩)
  have b := A.first_le (A.smooths.link.2.2 (.inr ⟨K.centre, rfl⟩))
  rw [← ((mm.1.1 ()).projects _).mul m.2, ← ((mX.1.1 ()).projects _).mul m.1.1, mul_assoc]
  refine le.trans (c := pre X _) (iSup_le fun r => img_le.2 fun y _ => mem_pre.2 (mul_assoc y .. ▸ Ideal.mul_mem_left _ y ?_)) ⟨m.1.2, m.1.1, m.2⟩
  have f := A.first_le (A.smooths.link.left r)
  have k := (A.smooths.between (A.v_L ▸ K.centre_mem) (A.m_L ▸ K.centre_mem)).2 r
  simpa only [s.hom.2 f (mul_mem a b), s.hom.2 a b] using! h _ (mul_mem f (mul_mem a b)) ⟨⟨k.1.1, k.2⟩, k.1.2⟩
end GaussianVarieties.Descent

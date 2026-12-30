import Gln.GaussianModel.Varieties.Descent.SpinStates.Summands
import Gln.GaussianModel.Varieties.Descent.SpinStates.NearlyBalanced
import Gln.GaussianModel.Varieties.Descent.HallTheorem
set_option synthInstance.maxSize 2000
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent Filter Topology
open GaussianFoundations (Site)
open FormsAsCovers.Hall (IsUnits)
open scoped Finset

section
variable {N σ : Type} [OpField N] [LinearOrder σ] [Fintype σ] (v : Var σ N) (E : Finset σ → Finset σ → N) (a : ℤ) {X Y : Submodule N N} {T : Set Site}

def Var.koszul : N := ∑ T, ∑ U, E T U * (v.e (a + #T) * kosMat v.x T U)

def Var.defect (r : N → ℝ) : ℝ := ∑ T : Finset σ, r (v.e (a + #T)) - 2 * (Fintype.card (Finset σ) * r (v.koszul E a))

variable {v E a}

theorem Var.koszul_mem {B : Subring N} (h : v.ops ⊆ B) (k : ∀ T U, E T U ∈ B) : v.koszul E a ∈ B :=
  sum_mem fun _ _ => sum_mem fun _ _ => mul_mem (k ..) (mul_mem (h (.inr ⟨_, rfl⟩)) (kosMat_mem _ (fun j => h (.inl ⟨j, rfl⟩)) ..))

theorem Var.defect_congr {B : Subring N} (h : v.ops ⊆ B) (k : ∀ T U, E T U ∈ B) {r r' : N → ℝ} (e : ∀ x ∈ B, r x = r' x) : v.defect E a r = v.defect E a r' := by
  simp only [defect, e _ (koszul_mem h k), e _ (h (.inr ⟨_, rfl⟩))]

theorem Var.tendsto_defect {I : Type} {l : Filter I} {r : I → N → ℝ} {w : N → ℝ} (h : ∀ x, Tendsto (r · x) l (𝓝 (w x))) :
    Tendsto (v.defect E a <| r ·) l (𝓝 (v.defect E a w)) := (tendsto_finsetSum _ fun _ _ => h _).sub (((h _).const_mul _).const_mul _)

theorem Var.homology_eq (w : v.Valid) (u : IsUnits E) [Module.Finite N X] [Module.Finite N Y] (lE : Lies Tᶜ E) (lv : v.ops ⊆ lying N T) (lX : Lies T X) (lY : Lies T Y)
    (k : ∀ a, v.e a ∈ keeping Y) : homology (act <| v.x ·) (fun k => img X (v.e (a + k))) (fun k => img Y (v.e (a + k))) = v.defect E a fun f => exc (img X f) Y := by
  have cut {V : Type} [AddCommGroup V] [Module N V] {A B C : Submodule N V} (h : ∀ x ∈ A, x ∈ B ↔ x ∈ C) : Marked.exc A B = Marked.exc A C :=
    congrArg (fun Z : Submodule N V => _ - rdim N Z) (Submodule.ext fun x => and_congr_right (h x))
  have deg b : img X (v.e b) ≤ v.deg b := (img_mono le_top).trans img_top.le
  trans homology (act <| v.x ·) (fun k => img X (v.e (a + k))) fun _ => Y
  · simp only [(w.projects _).img_eq (k _)]
    refine congrArg₂ (· - 2 * ·) (Finset.sum_congr rfl fun _ _ => cut fun _ m => and_iff_left (deg _ m)) (cut ?_)
    rintro _ ⟨c, m, rfl⟩
    exact forall₂_congr fun U _ => and_iff_left (kos_mem (D := fun k => v.deg (a + k)) (fun j _ _ m => by simpa [add_assoc] using (w.2 j).mem m) (fun T => deg _ (m T trivial)) U)
  obtain ⟨p, hp, dp⟩ := exists_projects_apart (lX.apart lE disjoint_compl_right)
  obtain ⟨q, hq, dq⟩ := exists_projects_apart (lY.apart lE disjoint_compl_right)
  have cp T U := ((dp.symm.apply T).apply U).symm.commute
  obtain rfl := hp.span
  obtain rfl := hq.eq_pre
  simp only [img_span, Descent.homology_eq, defect, ← relDim_img_eq_relDim_pre, relDim_bot, realDim_span_singleton]
  refine congrArg (_ - 2 * ·) ((Slices.mrank_of_units (.id N) u (.refl _) (.refl _) (.of fun T U => p * v.e (a + #T) * kosMat v.x T U * (q - 1)) fun _ _ W U => ?_).trans ?_)
  · have c {x} (l : x ∈ lying N T) := commute_lies l ((lE.apply W).apply U) disjoint_compl_right
    exact (((cp ..).mul_left (c (lv (.inr ⟨_, rfl⟩)))).mul_left (c (kosMat_mem _ (fun j => lv (.inl ⟨j, rfl⟩)) ..))).mul_left (((dq.symm.apply W).apply U).symm.commute.sub_left (.one_left _))
  · simp [koszul, Finset.mul_sum, Finset.sum_mul, mul_assoc, (cp ..).left_comm]

omit [LinearOrder σ] [Fintype σ] in
theorem Var.sum_rdim_img_eq_rdim (w : v.Valid) (k : ∀ a, v.e a ∈ keeping X) {s : Finset ℕ} (h : ∀ x ∈ X, ∑ a ∈ s, x * v.e a = x) : ∑ a ∈ s, rdim N (img X (v.e a)) = rdim N X := by
  have all (s : Finset ℕ) : ∑ a ∈ s, rdim N (img X (v.e a)) = rdim N (img X (∑ a ∈ s, v.e a)) := by
    simp only [← relDim_bot]
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty, img_zero, relDim_self]
    | insert a s n ih =>
      rw [Finset.sum_insert n, ih, relDim_split_idempotent (A := img X (∑ a ∈ insert a s, v.e a)) (w.projects a).idem (keeping_img (k a) (.sum_right _ _ _ fun _ _ => by
        simp only [commute_iff_eq, w.1]; grind)) (mem_keeping.2 (by simp)), img_img, img_img, mul_one_sub]
      simp only [Finset.sum_mul, w.1, Nat.cast_inj, Finset.sum_ite_eq', Finset.mem_insert_self, ite_true]; rw [Finset.sum_insert n, add_sub_cancel_left]
  simp only [← Finset.mul_sum] at h
  rw [all, le_antisymm (img_le.2 fun x m => (h x m).symm ▸ m) fun x m => mem_img.2 ⟨x, m, h x m⟩]
end

variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {S : Blocks} {γ : Germs F R} {K : Heart.Probes R S.width} {L : ℕ} (P : Rig K γ.n L)
local notation "𝕌" => UltraPower R γ.filter

def nth : ℕ → Option S.Spot := (exists_surjective_nat _).choose
theorem nth_surjective : (nth (S := S)).Surjective := (exists_surjective_nat _).choose_spec

abbrev Rig.family : Fin 3 → Option S.Spot → Submodule 𝕌 𝕌 := ![P.src.marks γ.filter 0, P.tgt.marks γ.filter 0, P.mid.total γ.filter]

structure Rig.Inside (T : Set Site) (μ : Option S.Spot → 𝕌) (u v : Fin 3 → 𝕌) : Prop where
  subset : P.sites ⊆ T
  part (k) : Part (𝕌 ∙ μ ·) (P.family k) (u k) (v k)
  lies (k) : Lies T (u k) ∧ Lies T (v k)
  commute (k j) : Commute (v k * u k) (μ j)
  room : ∃ e : Frame, .range e ⊆ T ∧ e ⫫ (μ, u, v)

namespace Rig.Inside
variable {P} {T D T' : Set Site} {μ : Option S.Spot → UltraPower R γ.filter} {u v} (h : P.Inside T μ u v)
include h

theorem summand (k) : IsSummand T (μ <| nth ·) (v k * u k) := ⟨(lying _ T).mul_mem (h.lies k).2 (h.lies k).1, (h.part k).idem, fun _ => h.commute ..⟩

variable [Nonempty S.ι] {C δ : ℝ} (reg : K.Regularises S L C) (pos : 0 < C) {E : _ → _ → UltraPower R γ.filter} (un : IsUnits (ι := Finset (Fin (S.width + 1))) E)
  (lE : Lies (T \ P.sites) E) {a : ℕ} (lo : 0 < a) (hi : a + S.width + 1 < L) {A B : Submodule (UltraPower R γ.filter) (UltraPower R γ.filter)} [RamanujanBound.IsHard (lin (UltraPower R γ.filter))]
include reg pos un lE lo hi

set_option maxHeartbeats 1000000 in
private theorem of_made {q} (code : IsCode T T' q (μ <| nth ·)) (mA : Made (fun j => 𝕌 ∙ μ (nth j)) (lying 𝕌 (T ∪ T')ᶜ) A) (mB : Made (fun j => 𝕌 ∙ μ (nth j)) (lying 𝕌 (T ∪ T')ᶜ) B)
    (bal : Balanced (Made (fun j => 𝕌 ∙ μ (nth j)) (withQubits q .univ (lying 𝕌 (T ∪ T')ᶜ))) (v 1 * u 1) (v 0 * u 0) (1 / 3) (2 / 3) δ A B) :
    (P.mid.v.var γ.filter).defect E a (fun f => exc (img A (v 2 * f * u 2)) B) ≤
      C * (6 * δ + |exc (img A (v 2 * u 2)) B - exc (img A (v 0 * u 0)) B - exc (img A (v 1 * u 1)) B|) := by
  classical
  obtain ⟨tA, lA, eA, sA, nA⟩ := (mA.trans (m' := (𝕌 ∙ μ ·)) (fun j => .mark (nth j)) le_rfl).exists_flat
  obtain ⟨tB, lB, eB, sB, nB⟩ := (mB.trans (m' := (𝕌 ∙ μ ·)) (fun j => .mark (nth j)) le_rfl).exists_flat
  have own {x : 𝕌} (l : Lies T x) : Lies (T ∪ T')ᶜᶜ x := l.mono (by simp [-Set.compl_union])
  have off : (T ∪ T')ᶜ ⊆ P.sitesᶜ := fun _ m k => m (.inl (h.subset k))
  have lv o (m : o ∈ (P.mid.v.var γ.filter).ops) : Lies P.sites o := (P.mid.v.lies_ops o m).mono fun _ k => .inr (.inl (.inl k))
  have ke a j := P.mid.actions_keep (𝒰 := γ.filter) (T := ∅) (by simp) j (P.mid.v.ops_subset (.inr ⟨a, rfl⟩))
  have mid a : Part (𝕌 ∙ μ ·) (P.mid.marks γ.filter a) (u 2) (v 2 * (P.mid.v.var _).e a) := funext (P.mid.marks_eq a) ▸ (h.part 2).inf (P.mid.v.valid.projects a) (ke a)
  have lm a := own ((lying _ T).mul_mem (h.lies 2).2 ((lv _ (.inr ⟨a, rfl⟩)).mono h.subset))
  have vA k := eA (h.part k) (own (h.lies k).1) (own (h.lies k).2)
  have vB k := eB (h.part k) (own (h.lies k).1) (own (h.lies k).2)
  have rank k {X} (l) := (h.part k).exc (X := X) l (code.keeps mB (h.summand k).1 (h.summand k).3)
  have kp {t : Flat S.Spot 𝕌} (l : Lies (T ∪ T')ᶜ t.coef) a : (P.mid.v.var γ.filter).e a ∈ keeping (t.eval (P.mid.total _)) :=
    mem_keeping.2 (t.img_le (fun k p => commute_lies (((l.mono off).apply k).apply p) (lv _ (.inr ⟨a, rfl⟩)) disjoint_compl_left) fun j => mem_keeping.1 (ke a j))
  have lt {t : Flat S.Spot 𝕌} (l : Lies (T ∪ T')ᶜ t.coef) : Lies (T \ P.sites)ᶜ (t.eval (P.mid.total _)) :=
    (l.mono (Set.compl_subset_compl.2 (Set.sdiff_subset.trans Set.subset_union_left))).of₂ (P.mid.lies_total.mono fun _ m k => k.2 (.inr m)) fun g a b => by
      rw [smul_eq_along, Flat.along_eval]; exact congrArg₂ (Flat.eval ⟨t.mark, ·⟩) a b
  have sum : ∑ a ∈ .range (L + 1), exc (tA.eval (P.mid.marks _ a)) (tB.eval (P.mid.marks _ a)) = exc (tA.eval (P.family 2)) (tB.eval (P.family 2)) := by
    have a := (vA 2).trans_le (h.part 2).img_le_top
    have b := (vB 2).trans_le (h.part 2).img_le_top
    simp only [eA (mid _) (own (h.lies 2).1) (lm _), eB (mid _) (own (h.lies 2).1) (lm _), ← img_img, ← vA, ← vB]
    rw [Finset.sum_congr rfl fun _ _ => by rw [exc, ← img_sup], Finset.sum_sub_distrib]
    exact congrArg₂ _ (Var.sum_rdim_img_eq_rdim P.mid.v.valid (fun _ => keeping_sup (kp lA _) (kp lB _)) fun _ m => P.mid.sum_degrees (sup_le a b m).1)
      (Var.sum_rdim_img_eq_rdim P.mid.v.valid (kp lB) fun _ m => P.mid.sum_degrees (b m).1)
  have hom : homology (act <| (P.mid.v.var γ.filter).x ·) (fun k => tA.eval (P.mid.marks _ (a + k))) (fun k => tB.eval (P.mid.marks _ (a + k))) =
      (P.mid.v.var γ.filter).defect E a fun f => exc (img A (v 2 * f * u 2)) B := by
    simp only [eA (mid _) (own (h.lies 2).1) (lm _), eB (mid _) (own (h.lies 2).1) (lm _), ← img_img, ← vA, ← vB]
    refine (Var.homology_eq (T := (T \ P.sites)ᶜ) P.mid.v.valid un (by rwa [compl_compl]) (fun o m => (lv o m).mono fun _ m k => k.2 m) (lt lA) (lt lB) (kp lB)).trans
      (Var.defect_congr (B := keeping (P.mid.total _ none)) (fun _ m => P.mid.actions_keep (T := ∅) (by simp) _ (P.mid.v.ops_subset m))
        (fun T U => keeps_apart ((P.mid.lies_total.apply _).apart ((lE.apply T).apply U) (Set.disjoint_sdiff_right.mono_left Set.subset_union_right))) fun f k => ?_)
    rw [rank 2 ((img_mono ((vA 2).trans_le (h.part 2).img_le_top)).trans (mem_keeping.1 k)), ← vB]; rfl
  refine le_of_forall_pos_le_add fun ε ε0 => ?_
  obtain ⟨s, η, η0, D⟩ := P.regularises reg (lA.mono off) (lB.mono off) (half_pos ε0)
  have lim (c : ℝ) : Tendsto (c * ·) (𝓝[>] 0) (𝓝 0) := ((continuous_const_mul c).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨θ, (θ0 : 0 < θ), less, small⟩ := (eventually_mem_nhdsWithin.and (((lim 2).eventually_lt_const η0).and
    ((lim (C * (4 + 4 * Fintype.card tA.ι + 4 * Fintype.card tB.ι))).eventually_le_const (half_pos ε0)))).exists
  obtain ⟨G, sub, cG, lG⟩ := (lies_prod.2 ⟨lA, lB⟩ : Lies _ (tA.coef, tB.coef)).exists_countable
  obtain ⟨s', -, es⟩ := (Finset.subset_set_image_iff (s := .univ) (f := nth) (t := s ∪ (sA ∪ sB))).1 (by simp [nth_surjective.range_eq])
  obtain ⟨e, le, de⟩ := h.room
  obtain ⟨Q, uQ, lQ⟩ := exists_units 𝕌 (Fin 2) e
  obtain ⟨g, good, one, two⟩ := code.exists_maps cG (Set.subset_compl_iff_disjoint_left.1 sub) s' θ0 (h.summand 0) (h.summand 1) uQ (fun _ _ => (lQ ..).mono le)
    (fun a b => (lQ a b).apart ((Frame.apart_iff.1 de).of (by simp +contextual [funext_iff])) disjoint_compl_right) mA mB bal
  have near b k : ∀ j ∈ s ∪ (sA ∪ sB), exc (img (𝕌 ∙ μ j) (g b k)) (𝕌 ∙ μ j) ≤ 2 * θ := es ▸ Finset.forall_mem_image.2 (good b k).2
  have away {x : 𝕌} (l : Lies T x) : x ∈ lying 𝕌 Gᶜ := l.mono fun _ m k => sub k (.inl m)
  replace D := D (fun b k => u 0 * g b k * v 1) (Lies.apart (lies_pi.2 fun b => lies_pi.2 fun k => mul_mem (mul_mem (away (h.lies 0).1) (good b k).1) (away (h.lies 1).2)) lG disjoint_compl_left)
    (fun b k => ⟨Ideal.mul_mem_left _ _ (h.part 1).top, fun j m => by
      simp only [← img_img]
      exact (((relDim_mono (img_mono (img_mono ((h.part 0).into j))) ((h.part 1).back j)).trans (relDim_img_le ..)).trans (near b k j (by simp [m]))).trans_lt less⟩) a lo hi
  rw [hom, sum, show tA.eval (P.src.marks _ 0) = _ from vA 0, show tA.eval (P.tgt.marks _ 0) = _ from vA 1, show tB.eval (P.src.marks _ 0) = _ from vB 0,
    show tB.eval (P.tgt.marks _ 0) = _ from vB 1, vA, vB, ← rank 0 (h.part 0).img_le_top, ← rank 1 (h.part 1).img_le_top, ← rank 2 (h.part 2).img_le_top,
    ← rank 0 (inf_le_left.trans (h.part 0).img_le_top)] at D
  replace one := (relDim_img_le _ _ (v 1)).trans one
  simp only [img_sup, img_iSup, img_img, mul_assoc _ (v 1 * u 1), (h.part 1).absorb] at one
  replace two := (relDim_mono (A := img (img A (v 0) ⊓ ⨅ k, pre (img B (v 1)) (u 0 * g false k * v 1)) (u 0)) (img_le.2 fun x m =>
    Submodule.mem_inf.2 ⟨img_img.le (mul_mem_img m.1), (Submodule.mem_iInf _).2 fun k => by
      simpa only [mem_pre, mul_assoc] using mem_keeping.1 (code.keeps mB (h.summand 1).1 (h.summand 1).3)
        (img_img.le (mul_mem_img (mem_pre.1 ((Submodule.mem_iInf _).1 m.2 k))))⟩) le_rfl).trans two
  replace nA k := nA (g := g true k) (by positivity : 0 ≤ 2 * θ) ((good ..).1.apart (lies_prod.1 lG).1 disjoint_compl_left) fun j m => near _ _ j (by simp [m])
  replace nB k := nB (g := g false k) (by positivity : 0 ≤ 2 * θ) ((good ..).1.apart (lies_prod.1 lG).2 disjoint_compl_left) fun j m => near _ _ j (by simp [m])
  simp only [img_img, mul_assoc, Fin.sum_univ_two] at D one two ⊢
  grw [one, two, nA, nA, nB, nB] at D
  linarith

set_option maxHeartbeats 600000 in
theorem defect_le (t : IsTamed T (μ <| nth ·) (v 1 * u 1) (v 0 * u 0) (1 / 3) (2 / 3) δ D A B) :
    (P.mid.v.var γ.filter).defect E a (fun f => exc (img A (v 2 * f * u 2)) B) ≤
      C * (6 * δ + |exc (img A (v 2 * u 2)) B - exc (img A (v 0 * u 0)) B - exc (img A (v 1 * u 1)) B|) := by
  obtain ⟨T', q, code, -, nA, nB, bal⟩ := t
  choose A' mA cA using fun n : ℕ => nA _ (Nat.one_div_pos_of_nat (n := n))
  choose B' mB cB using fun n : ℕ => nB _ (Nat.one_div_pos_of_nat (n := n))
  have z := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have lim f : Tendsto (fun n => exc (img (A' n) f) (B' n)) atTop (𝓝 (exc (img A f) B)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ((cA n).symm.img f).exc (cB n).symm) (by simpa using z.add z))
  refine le_of_tendsto_of_tendsto' (Var.tendsto_defect fun _ => lim _) (.const_mul _ (.add (.const_mul _ (by simpa using (z.const_mul 2).const_add δ : Tendsto
    (fun n : ℕ => δ + 2 * (1 / (n + 1))) _ _)) (((lim _).sub (lim _)).sub (lim _)).abs)) fun n => ?_
  obtain ⟨θ, mem, m⟩ := code.exists_flip (code.countable.mono Set.subset_union_left) (code.countable.mono Set.subset_union_right) code.disjoint code.marks (X := ![A' n, B' n])
    (Fin.forall_fin_two.2 ⟨mA n, mB n⟩)
  have eq {f} (l : f ∈ lying 𝕌 T) X Y : exc (img (pre X θ.1) f) (pre Y θ.1) = exc (img X f) Y := by
    have c : Commute f θ.1 := by
      refine (withQubits_le (B := .centralizer {f}) (fun i _ a b => ?_) fun x k => ?_) mem.1 f rfl <;> rintro _ rfl
      exacts [commute_lies l (code.lies i a b) code.disjoint, commute_lies (Lies.mono l Set.subset_union_left) k disjoint_compl_right]
    rw [← relDim_img_eq_relDim_pre, img_img, c.eq, show pre X θ.1 = _ from (img_unit θ⁻¹).symm, img_img, Units.inv_mul_cancel_left]
  have := h.of_made reg pos un lE lo hi code (m 0) (m 1) fun W w => by
    have e : W = pre (img W θ) θ := by ext; simp
    have := bal.close (cA n) (cB n) (by norm_num) (by norm_num) _ (w.img mem.1)
    have s (X Y : Submodule 𝕌 𝕌) : pre (X ⊔ Y) θ = pre X θ ⊔ pre Y θ := by rw [← inv_inv θ]; simp only [← img_unit, img_sup]
    have i (X Y : Submodule 𝕌 𝕌) : pre (X ⊓ Y) θ = pre X θ ⊓ pre Y θ := rfl
    rwa [Slices.theta, Slices.theta, ← eq (h.summand 1).1, ← eq (h.summand 0).1, ← eq (h.summand 1).1 (_ ⊓ _), ← eq (h.summand 0).1 (_ ⊓ _), s, i, Units.coeHom_apply, ← e] at this
  rwa [eq (h.summand 0).1, eq (h.summand 1).1, eq (h.summand 2).1, Var.defect_congr (B := lying 𝕌 T) (fun o m => (P.mid.v.lies_ops o m).mono fun _ k => h.subset (.inr (.inl (.inl k))))
    (fun T U => ((lE.apply T).apply U).mono Set.sdiff_subset) fun f l => eq (mul_mem (mul_mem (h.lies 2).2 l) (h.lies 2).1) ..] at this
end Rig.Inside
end GaussianVarieties.Descent

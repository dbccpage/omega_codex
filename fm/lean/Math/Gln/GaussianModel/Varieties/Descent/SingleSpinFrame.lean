import Gln.GaussianModel.Varieties.Descent.Defect
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2000
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent Filter
open GaussianFoundations (Site)
variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {S : Blocks} {γ : Germs F R} {l : Frame} {s t : Finset ℕ}

def piece (k : ℕ) (l : Frame) : Frame := ⟨fun n => l (k.pair n), fun _ _ e => by simpa using l.injective e⟩
def zone (l : Frame) (s : Finset ℕ) : Set Site := ⋃ k ∈ s, .range (piece k l)

theorem zone_one (k) : zone l {k} = .range (piece k l) := by simp [zone]
theorem zone_subset : zone l s ⊆ .range l := Set.iUnion₂_subset fun _ _ => Set.range_comp_subset_range _ l
theorem zone_mono (h : s ⊆ t := by decide) : zone l s ⊆ zone l t := Set.biUnion_subset_biUnion_left h
theorem zone_union : zone l s ∪ zone l t = zone l (s ∪ t) := (Finset.set_biUnion_union ..).symm

theorem zone_disjoint (h : Disjoint s t := by decide) : Disjoint (zone l s) (zone l t) := by
  simp only [zone, Set.disjoint_iUnion_left, Set.disjoint_iUnion_right, Set.disjoint_range_iff]
  exact fun _ a _ b _ _ e => h.forall_ne_finset b a (Nat.pair_eq_pair.1 (l.injective e)).1

theorem exists_projects_zone {N : Type} [OpField N] {X : Submodule N N} [Module.Finite N X] {z} (h : Lies (zone l z) X) : ∃ p, Projects p X ∧ Lies (.range l) p := by
  obtain ⟨p, pr⟩ := exists_projects X
  obtain ⟨k, n⟩ := z.exists_notMem
  obtain ⟨g, f, o⟩ := exists_move_into (Nominal.lies p) ((Set.countable_range l).mono zone_subset) (Set.infinite_range_of_injective (piece k l).injective)
    (zone_one k ▸ zone_disjoint (s := z) (by simpa))
  exact ⟨_, h.fixed f ▸ pr.smul g, o.mono (Set.union_subset (Set.inter_subset_right.trans zone_subset) (Set.range_comp_subset_range _ l))⟩

def marksAndDuals (S : Blocks) : Set S.Mark := .range Blocks.Spot.mark ∪ .range (Blocks.Spot.dual 1)

theorem countable_marksAndDuals : (marksAndDuals S).Countable := (Set.countable_range _).union (Set.countable_range _)

theorem Model.Rational.copy {M : Model R S γ.n} {a A} (h : M.Rational a A) (g) : (M.copy g).Rational a A := by
  simp only [Rational, ← copy_deg, ← copy_mark, ← copy_inf]; exact ⟨h.1.smul g, (h.2 · · |>.smul g)⟩

namespace Smoother
variable (K : Smoother R S)

def centre : ℕ := 4 * K.C + 1
def high : ℕ := 2 * K.centre + room (Fin (S.width + 1)) (Fin ((S.prod S).width + 1)) + S.width
def len : ℕ := K.high + S.width + 2 * (S.prod S).width + 4

theorem centre_mem : (K.centre : ℤ) ∈ Finset.Icc (0 : ℤ) K.len := by grind [len, high]
end Smoother

variable (γ) in
structure Arm (K : Smoother R S) (v : Window R S γ.n) where
  frame : Frame
  apart : Disjoint v.sites (.range frame)
  v_L : v.L = K.len
  free (a : S.ι → ℝ) : (∀ k, K.a ≤ a k) → γ.defect (∅ : Problem S F Unit) a = 0
  m : Window R S γ.n
  m_sites : m.sites = zone frame {0}
  m_a : m.a = fun _ => (K.a : ℝ)
  m_L : m.L = K.len
  m_rat : m.Rational (m.a · + (K.centre : ℤ)) (marksAndDuals S)
  (first second : Middle R S γ.n K.a (K.l + 1))
  first_sites : first.sites ⊆ zone frame {1}
  second_sites : second.sites ⊆ zone frame {2}
  first_rat : first.base.Rational (fun _ => (K.a + K.a : ℕ)) (marksAndDuals S)
  second_rat : second.base.Rational (fun _ => (K.a + K.a : ℕ)) (marksAndDuals S)
  (f g : Option (Fin K.size) → UltraPower R γ.filter)
  smooths : GivesSmoothingKernel γ.filter K.C v first m f g

variable {K : Smoother R S} {v w : Window R S γ.n}

theorem exists_smoothedWindowData_frame_eq [RamanujanBound.IsHard (lin F)] [γ.HasSections] (pos : 0 < K.a) (d : Disjoint v.sites (.range l)) (low : ∀ k, K.a ≤ v.a k) (len : v.L = K.len)
    (free : ∀ a : S.ι → ℝ, (∀ k, K.a ≤ a k) → γ.defect (∅ : Problem S F Unit) a = 0) : ∃ A : Arm γ K v, A.frame = l := by
  have middle (l : Frame) : ∃ M : Middle R S γ.n K.a (K.l + 1), M.sites ⊆ .range l ∧ M.base.Rational (fun _ => (K.a + K.a : ℕ)) (marksAndDuals S) := by
    obtain ⟨M, s, a, L, r⟩ := exists_rational γ l (fun _ : S.ι => (K.a + K.a : ℕ)) (L := 0) (s := 0) (by simp) (by simp [pos]) countable_marksAndDuals
    choose g e using fun k : Fin (K.l + 1) => Frame.exists_smul_eq l (piece (k + 1) l)
    replace e k : g k '' M.sites = zone l {k.1 + 1} := by rw [s, Frame.image_range, e, zone_one]
    exact ⟨⟨M, a, L, g, fun _ _ n => by simp only [e]; exact zone_disjoint (by simpa [Fin.ext_iff, eq_comm] using n), piece 0 l,
      Set.disjoint_iUnion_right.2 fun k => by rw [e, ← zone_one]; exact zone_disjoint (by simp)⟩,
      Set.union_subset (Set.iUnion_subset fun k => (e k).subset.trans zone_subset) (Set.range_comp_subset_range _ l), by simpa using r⟩
  obtain ⟨M, a, b⟩ := middle (piece 1 l)
  obtain ⟨M', a', b'⟩ := middle (piece 2 l)
  obtain ⟨m, s, e, L, r⟩ := exists_rational γ (piece 0 l) (fun _ : S.ι => K.a) K.centre_mem (fun _ => by positivity) countable_marksAndDuals
  rw [← zone_one] at a a' s
  obtain ⟨f, g, h⟩ := K.out γ.filter v M m (d.mono_right (s ▸ zone_subset)) (d.mono_right (a.trans zone_subset)) (.mono s.le a zone_disjoint) low (by simp [e])
  exact ⟨⟨l, d, len, free, m, s, e, L, e ▸ r, M, M', a, a', b, b', f, g, h⟩, rfl⟩

variable [Nonempty S.ι]

theorem Window.exact_top (w : Window R S γ.n) {c : ℝ} (free : ∀ a : S.ι → ℝ, (∀ k, c ≤ a k) → γ.defect (∅ : Problem S F Unit) a = 0) (low : ∀ k, c ≤ w.a k) {s : ℤ}
    (lo : 0 ≤ s) (hi : s + S.width < w.L) : (w.var γ.filter).Exact ⊤ s := by
  simpa only [Model.sol, iInf_of_empty] using (w.defect_iff (N := (∅ : Problem S F Unit)) (fun _ => False.elim) lo hi).1 (free _ fun k => le_add_of_le_of_nonneg (low k) (mod_cast lo))

namespace Arm
variable (A : Arm γ K v)
local notation "𝕌" => UltraPower R γ.filter

def ring : Subring 𝕌 := v.actions (.range A.frame) _ ⊔ lying 𝕌 (.range A.frame)

variable (w) in
structure Ends : Prop where
  sites : w.sites = zone A.frame {3}
  low (k) : K.a ≤ w.a k
  len : w.L = K.len

variable (w) in
abbrev tail (t : ℤ) := (A.m.var γ.filter).deg K.centre ⊓ (w.var _).deg t ⊓ A.second.chain _ A.m.1 w.1

theorem first_subset : A.m.sites ∪ A.first.sites ⊆ zone A.frame {0, 1} := (Set.union_subset_union A.m_sites.subset A.first_sites).trans zone_union.subset
theorem second_subset : A.m.sites ∪ A.second.sites ⊆ zone A.frame {0, 2} := (Set.union_subset_union A.m_sites.subset A.second_sites).trans zone_union.subset
theorem mem_ring {x : 𝕌} (h : Lies (zone A.frame s) x) : x ∈ A.ring := le_sup_right (α := Subring _) (h.mono zone_subset)
theorem ring_lies : A.ring ≤ lying 𝕌 (v.sites ∪ .range A.frame) := sup_le v.actions_lies fun _ l => Lies.mono l Set.subset_union_right
theorem first_le : v.pairRing A.first.sites _ A.m ≤ A.ring := (v.pairRing_le _ (A.first_subset.trans zone_subset)).trans le_sup_left
theorem first_lies : v.pairRing A.first.sites _ A.m ≤ lying 𝕌 (v.sites ∪ zone A.frame {0, 1}) := (v.pairRing_le _ A.first_subset).trans v.actions_lies

namespace Ends
variable {A} (h : A.Ends w)
include h

theorem subset : A.m.sites ∪ (w.sites ∪ A.second.sites) ⊆ zone A.frame {3, 0, 2} :=
  Set.union_left_comm .. ▸ (Set.union_subset_union h.sites.subset A.second_subset).trans zone_union.subset

theorem lies : A.m.pairRing A.second.sites _ w ≤ lying 𝕌 (zone A.frame {3, 0, 2}) := fun _ m => Lies.mono (A.m.actions_lies (A.m.pairRing_le _ subset_rfl m)) h.subset
theorem le : A.m.pairRing A.second.sites _ w ≤ A.ring := fun _ m => A.mem_ring (h.lies m)

theorem exists_core : ∃ f g : Option (Fin K.size) → 𝕌, Core γ.filter K.C A.m A.second.sites w f g ∧
    ∀ t ∈ Set.Icc (1 + 2 * K.C : ℤ) (K.high - 2 * K.C), A.tail w t = (A.m.var γ.filter).deg K.centre ⊓ (w.var _).deg t ⊓ kernel g := by
  obtain ⟨f, g, s⟩ := K.out γ.filter A.m A.second w (.mono A.m_sites.le h.sites.le zone_disjoint) (.mono A.m_sites.le A.second_sites zone_disjoint)
    (.mono h.sites.le A.second_sites zone_disjoint) (by simp [A.m_a]) h.low
  refine ⟨f, g, s.1, fun t m => ?_⟩
  obtain ⟨a, b⟩ := s.between (t := t) (A.m_L ▸ K.centre_mem) (by grind [h.len, Smoother.len])
  have mod (w : Window R S γ.n) {T} (l : w.sites ⊆ T) : IsModule (fun _ : Unit => w.var γ.filter) ⊤ T :=
    ⟨⟨fun _ => w.valid, Subsingleton.pairwise⟩, inferInstance, lies_top, fun _ o m => ⟨(w.lies_ops o m).mono l, fun _ => id⟩⟩
  have reg (w : Window R S γ.n) (low : ∀ k, K.a ≤ w.a k) (e : w.L = K.len) := (mod w subset_rfl).regular (lo := 1) (hi := fun _ => K.high) fun _ _ (a : 1 ≤ _) b =>
    w.exact_top A.free low (by omega) (by simp at b; grind [Smoother.len])
  have := Joined.le_img (e := id) ⟨mod A.m subset_rfl, mod w s.disjoint.subset_compl_left, fun _ => s.link, Subsingleton.pairwise, by simp, fun _ => ⟨fun _ _ _ => id, fun _ _ _ => id⟩⟩
    (reg A.m (by simp [A.m_a]) A.m_L) (reg w h.low h.len) () (x := fun _ => K.centre) (y := fun _ => t)
    (by simp [Pi.le_def]; grind [Smoother.high, Smoother.centre]) (by simp [Pi.le_def]; grind)
  simp only [top_inf_eq, degs, iInf_const] at this
  refine le_antisymm (le_inf inf_le_left a) fun x m => ?_
  rw [← (w.valid.projects t).mul m.1.2, ← (A.m.valid.projects _).mul m.1.1, mul_assoc]
  exact this.trans (c := pre _ _) (iSup_le fun k => img_le.2 fun y _ => mem_pre.2 (mul_assoc y .. ▸ Ideal.mul_mem_left _ y (b k))) ⟨m.2, m.1⟩

theorem disjoint : Disjoint (v.sites ∪ A.first.sites) (A.m.sites ∪ (w.sites ∪ A.second.sites)) :=
  .mono_right h.subset (.union_left (A.apart.mono_right zone_subset) (.mono_left A.first_sites zone_disjoint))

variable {N : Type} [OpField N] {β : UltraPower R γ.filter →+ N} {f g : Option (Fin K.size) → UltraPower R γ.filter}
  (c : Core γ.filter K.C A.m A.second.sites w f g) (hom : HomOn A.ring β)
include c hom

theorem first_keeps {x} (m : x ∈ v.pairRing A.first.sites _ A.m) : β x ∈ keeping (kernel (β <| g ·)) :=
  c.keeps hom h.le (v.pairRing_comm _ ▸ A.first_le) (.mono A.m_sites.le A.second_sites zone_disjoint) h.disjoint (v.pairRing_comm _ ▸ m)

theorem second_keeps {x} (m : x ∈ A.m.pairRing A.second.sites _ w) : β x ∈ keeping (kernel (β <| A.g ·)) :=
  A.smooths.symm.keeps hom (v.pairRing_comm _ ▸ A.first_le) h.le (.mono A.m_sites.le A.first_sites zone_disjoint)
    (.union_right (.union_left c.1.symm (.mono A.second_sites A.m_sites.le zone_disjoint)) (h.disjoint.mono_right Set.subset_union_right).symm) m
end Ends
end Arm
end GaussianVarieties.Descent

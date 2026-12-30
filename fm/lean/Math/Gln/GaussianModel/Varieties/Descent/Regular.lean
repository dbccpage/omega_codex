import Gln.GaussianModel.Varieties.Descent.Acyclic
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula Jets GaussianFoundations.Laurent Function
open Fintype (card)
open scoped Finset
variable {N N' σ υ ι κ : Type}

@[ext] structure Var (σ N : Type) where
  x : σ → N
  e : ℤ → N

namespace Var
@[simps] def map (v : Var σ N) (j : N → N') : Var σ N' := ⟨(j <| v.x ·), (j <| v.e ·)⟩
variable [Ring N] [Ring N'] (v : Var σ N)

abbrev deg (a : ℤ) : Submodule N N := N ∙ v.e a
def ops : Set N := .range v.x ∪ .range v.e

structure HasDeg (d : ℤ) (o : N) : Prop where
  shift (a) : v.e a * o = o * v.e (a + d)
  commute (j) : Commute (v.x j) o

structure Valid : Prop where
  mul (a b) : v.e a * v.e b = if a = b then v.e b else 0
  axis (j) : v.HasDeg 1 (v.x j)

variable {v} {d a : ℤ} {o m : N}

theorem HasDeg.mem (h : v.HasDeg d o) (k : m ∈ v.deg a) : m * o ∈ v.deg (a + d) := by
  obtain ⟨m, rfl⟩ := Ideal.mem_span_singleton'.1 k
  exact Ideal.mem_span_singleton'.2 ⟨m * o, by simp only [mul_assoc, h.shift]⟩

theorem hasDeg_zero : v.HasDeg 0 o ↔ ∀ p ∈ v.ops, Commute p o :=
  ⟨by rintro h _ (⟨j, rfl⟩ | ⟨a, rfl⟩); exacts [h.2 j, by simpa using! h.1 a], fun h => ⟨fun a => by simpa using! h _ (.inr ⟨a, rfl⟩), fun j => h _ (.inl ⟨j, rfl⟩)⟩⟩

theorem HasDeg.map (h : v.HasDeg d o) (j : N →+* N') : (v.map j).HasDeg d (j o) := ⟨by simp [← map_mul, h.1], fun a => (h.2 a).map j⟩
theorem Valid.map (h : v.Valid) (j : N →+* N') : (v.map j).Valid := ⟨by simp [← map_mul, h.1, apply_ite j], fun a => (h.2 a).map j⟩
theorem Valid.projects (h : v.Valid) (a) : Projects (v.e a) (v.deg a) := projects_span (by simp [h.1])

variable (v) in
def Exact [LinearOrder σ] (X : Submodule N N) (a : ℤ) : Prop := Acyclic (act <| v.x ·) fun k => X ⊓ v.deg (a + k)

variable [LinearOrder σ] [Fintype σ] {X Y : Submodule N N}

theorem Exact.inf (h : v.Exact X a) (p : Projects o Y) (d : v.HasDeg 0 o) (k : o ∈ keeping X) : v.Exact (X ⊓ Y) a :=
  Acyclic.retract h (act o) (fun j => commute_act (d.2 j).symm) (fun _ m l => ⟨⟨k m l.1, Y.smul_mem m p.mem⟩, by simpa using d.mem l.2⟩)
    fun _ _ l => ⟨⟨l.1.1, l.2⟩, p.mul l.1.2⟩

theorem Exact.sup (h : v.Exact X a) (h' : v.Exact Y a) (k : v.Exact (X ⊓ Y) a) (w : v.Valid) (x : v.ops ⊆ keeping X) (y : v.ops ⊆ keeping Y) : v.Exact (X ⊔ Y) a := by
  have r {X} (x : v.ops ⊆ keeping X) j (k : ℕ) m (l : m ∈ X ⊓ v.deg (a + k)) : m * v.x j ∈ X ⊓ v.deg (a + ↑(k + 1)) :=
    ⟨x (.inl ⟨j, rfl⟩) m l.1, by simpa [add_assoc] using (w.2 j).mem l.2⟩
  refine (Acyclic.sup h h' (Acyclic.congr k fun _ _ => inf_inf_distrib_right ..) (fun i j => commute_act ((w.2 j).2 i)) (r x) (r y)).congr fun k _ => ?_
  have m : v.e (a + k) ∈ v.ops := .inr ⟨_, rfl⟩
  rw [Pi.sup_apply, ← (w.projects _).img_eq (x m), ← (w.projects _).img_eq (y m), ← (w.projects _).img_eq (keeping_sup (x m) (y m)), img_sup]
end Var

variable [OpField N] [LinearOrder σ] [Fintype σ] [LinearOrder υ] [Fintype υ] [DecidableEq ι] (v : ι → Var σ N) (X : Submodule N N)

instance (g : κ → N) : Module.Finite N (kernel g) := by unfold kernel; infer_instance

structure IsVars : Prop where
  valid (i) : (v i).Valid
  commute : Pairwise fun i j => ∀ o ∈ (v j).ops, (v i).HasDeg 0 o

abbrev degs (g : ι → ℤ) : Submodule N N := ⨅ i, (v i).deg (g i)

def ExactAt (i : ι) (g : ι → ℤ) : Prop := Acyclic (act <| (v i).x ·) fun k => X ⊓ degs v (g + (k : ℤ) • Pi.single i 1)

def Regular (lo hi : ι → ℤ) : Prop := ∀ i g, lo ≤ g → g + (card σ : ℤ) • Pi.single i 1 ≤ hi → ExactAt v X i g

variable {v X} {Y : Submodule N N} {g d lo hi : ι → ℤ} {o m : N} {i p q : ι}

theorem Regular.mono (h : Regular v X lo hi) (a : lo ≤ g) (b : d ≤ hi) : Regular v X g d := fun i _ l u => h i _ (a.trans l) (u.trans b)

theorem mul_mem_degs (h : ∀ i, (v i).HasDeg (d i) o) (k : o ∈ keeping X) (l : m ∈ X ⊓ degs v g) {g'} (e : g + d = g') : m * o ∈ X ⊓ degs v g' :=
  e ▸ ⟨k m l.1, (Submodule.mem_iInf _).2 fun i => (h i).mem ((Submodule.mem_iInf _).1 l.2 i)⟩

variable (σ υ) in
def room : ℕ := card υ + 2 * (card σ * card σ) + card σ

namespace IsVars
variable (h : IsVars v)
include h

theorem axis (p j i) : (v i).HasDeg ((Pi.single p 1 : ι → ℤ) i) ((v p).x j) := by
  obtain rfl | n := eq_or_ne i p
  exacts [by simpa using (h.1 i).2 j, by simpa [n] using h.2 n _ (.inl ⟨j, rfl⟩)]

theorem exists_projects (g : ι → ℤ) (s : Finset ι) : ∃ o, Projects o (s.inf fun i => (v i).deg (g i)) ∧ ∀ B : Subring N, (∀ i ∈ s, (v i).e (g i) ∈ B) → o ∈ B := by
  induction s using Finset.induction with
  | empty => exact ⟨1, ⟨trivial, by simp⟩, by simp⟩
  | insert i s n ih =>
    obtain ⟨o, p, m⟩ := ih
    rw [Finset.inf_insert]
    exact ⟨_, ((h.1 i).projects (g i)).inf p
      (m (.centralizer (v i).ops) (fun j k => Var.hasDeg_zero.1 (h.2 (by grind) _ (.inr ⟨_, rfl⟩))) _ (.inr ⟨_, rfl⟩)), fun B k => mul_mem (by grind) (m B (by grind))⟩

theorem exactAt [Fintype ι] (e : (v i).Exact Y (g i)) (k : ∀ j ≠ i, (v j).e (g j) ∈ keeping Y) (le : Y ≤ X) (ge : ∀ m ∈ X, (∀ j ≠ i, m ∈ (v j).deg (g j)) → m ∈ Y) :
    ExactAt v X i g := by
  obtain ⟨o, p, m⟩ := h.exists_projects g {i}ᶜ
  refine Acyclic.congr (e.inf p (Var.hasDeg_zero.2 (m (.centralizer _) fun j k => Var.hasDeg_zero.1 (h.2 (Ne.symm (by simpa using k)) _ (.inr ⟨_, rfl⟩))))
    (m _ (by simpa using k))) fun n _ => Submodule.ext fun m => ?_
  simp only [Submodule.mem_inf, Submodule.mem_finsetInf, Submodule.mem_iInf, Finset.mem_compl, Finset.mem_singleton]
  rw [← and_forall_ne i (p := fun j => m ∈ (v j).deg _)]
  simp +contextual only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, ne_eq, not_false_eq_true, Pi.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero, add_zero]
  exact ⟨fun k => ⟨le k.1.1, k.2, k.1.2⟩, fun k => ⟨⟨ge m k.1 k.2.2, k.2.2⟩, k.2.1⟩⟩

variable [Module.Finite N X] (k : ∀ i j, (v i).x j ∈ keeping X) {s : υ → σ × σ} 
include k

open scoped IsMulCommutative in
theorem segre (onto : ∀ a b, ∃ j, (v p).x (s j).1 = (v p).x a ∧ (v q).x (s j).2 = (v q).x b) (g) :
    letI E g := Acyclic (fun j => act ((v p).x (s j).1 * (v q).x (s j).2)) fun k => X ⊓ degs v (g + (k : ℤ) • (Pi.single p 1 + Pi.single q 1))
    ((∀ a ≤ room σ υ, ∀ b ≤ room σ υ, ∀ i, i = p ∨ i = q → ExactAt v X i (g + (a : ℤ) • Pi.single p 1 + (b : ℤ) • Pi.single q 1)) → E g) ∧
      ∀ i, i = p ∨ i = q → (∀ a ≤ card σ, ∀ b ≤ card υ, E (g + (a : ℤ) • Pi.single i 1 + (b : ℤ) • (Pi.single p 1 + Pi.single q 1))) → ExactAt v X i g := by
  let A := Subring.closure (.range fun a : ι × σ => act (M := N) ((v a.1).x a.2))
  have : IsMulCommutative A := Subring.isMulCommutative_closure (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _; exact commute_act (M := N) ((h.axis ..).2 _))
  let x i j : A := ⟨_, Subring.subset_closure ⟨(i, j), rfl⟩⟩
  let P : GradedSubspaceAction (fun _ : ι → ℤ => (∅ : Set A)) N N := ⟨(X ⊓ degs v ·), A.subtype, by simp, fun _ => FinDim.ne_top⟩
  have r i j : P.Raises (Pi.single i 1) (x i j) := fun _ _ m => mul_mem_degs (h.axis i j) (k i j) m rfl
  have one i g := @acyclic_iff _ _ _ _ _ _ _ _ _ _ _ (P.axial (r i) g) (fun _ => finite_inf ..) 0
  have two g := @acyclic_iff _ _ _ _ _ _ _ _ _ _ _ (P.axial (fun j => (r p (s j).1).mul (r q (s j).2)) g) (fun _ => finite_inf ..) 0
  have e j j' : P.act (x p j * x q j') = act ((v p).x j * (v q).x j') := by rw [mul_comm (x ..)]; exact LinearMap.ext fun _ => mul_assoc ..
  simp only [P.defect_axial] at one two
  simp only [GradedSubspaceAction.axial, zero_add, zero_smul, add_zero, e] at one two
  have r₂ j := (r p (s j).1).mul (r q (s j).2)
  replace onto a b : ∃ j, x p (s j).1 = x p a ∧ x q (s j).2 = x q b := (onto a b).imp fun _ e => by simp only [x, e, and_self]
  refine ⟨fun H => (two g).2 ((P.defect_le (c := 1) (ε := 0) (fun j : σ ×ₗ σ => (r p (ofLex j).1).mul (r q (ofLex j).2)) r₂
    (fun j => (onto (ofLex j).1 (ofLex j).2).imp fun _ e => ⟨1, by simp [GradedSubspaceAction.Raises], by simp only [e, pow_one, mul_one]⟩) fun T c u =>
      (P.defect_segre (ε := 0) (r p) (r q) ofLex.surjective fun a l b l' => ?_).trans (by simp)).trans (by simp)),
    fun i o H => (one i g).2 ((P.defect_le (c := 1) (ε := 0) r₂ (r i) (fun j => ?_)
      fun T b l => (two _).1 (by rw [Finset.sum_const]; exact H _ T.card_le_univ b (by simpa using l))).trans (by simp))⟩
  · simp only [Fintype.card_lex, Fintype.card_prod] at u l l'
    have := T.card_le_univ
    have f i o := (one ..).1 (H (#T + c + a) (by unfold room; omega) (#T + c + b) (by unfold room; omega) i o)
    convert And.intro (f p (.inl rfl)) (f q (.inr rfl)) using 3 <;> rw [Finset.sum_const] <;> module
  obtain rfl | rfl := o
  exacts [⟨_, _, by simpa using r q _, pow_one _⟩, ⟨_, _, by simpa using r p _, (pow_one _).trans (mul_comm ..)⟩]
end IsVars

variable (v) in
def IsKernel (p q : ι) (C : ℕ) (B : Subring N) (Φ : Set N) (K : Submodule N N) : Prop := ∃ (υ κ : Type) (_ : LinearOrder υ) (_ : Fintype υ) (_ : Fintype κ) (s : υ → σ × σ) (c d : ℕ) (f g : κ → N),
  (∀ a b, ∃ j, (v p).x (s j).1 = (v p).x a ∧ (v q).x (s j).2 = (v q).x b) ∧ card υ * c + d + room σ υ + card σ ≤ C ∧ kernel g = K ∧ (∀ i, f i ∈ Φ) ∧
    Splitting (fun e => {o ∈ B | ∀ i, (v i).HasDeg ((e • (Pi.single p 1 + Pi.single q 1) : ι → ℤ) i) o}) (fun j => (v p).x (s j).1 * (v q).x (s j).2) c d f g

def Pure (B : Subring N) (X K : Submodule N N) : Prop := X ⊓ K ≤ ⨆ (o ∈ B) (_ : o ∈ K), img X o

theorem Pure.le_sup {B K} (h : Pure B (X ⊔ Y) K) (a : B ≤ keeping X) (b : B ≤ keeping Y) : (X ⊔ Y) ⊓ K ≤ X ⊓ K ⊔ Y ⊓ K :=
  le_trans h (iSup₂_le fun _ m => iSup_le fun k => img_sup.trans_le
    (sup_le_sup (img_le.2 fun u l => ⟨a m u l, K.smul_mem u k⟩) (img_le.2 fun u l => ⟨b m u l, K.smul_mem u k⟩)))

variable {B B' : Subring N} {K : Submodule N N} {C : ℕ} [Module.Finite N X]

theorem IsKernel.regular {Φ} (ker : IsKernel v p q C B Φ K) (h : IsVars v) (n : p ≠ q) (k : ∀ i j, (v i).x j ∈ keeping X) (kB : B ≤ keeping X) (r : Regular v X lo hi)
    (pos : 0 ≤ d) (dp : C ≤ d p) (dq : C ≤ d q) : Regular v (X ⊓ K) (lo + d) (hi - d) ∧
      ∀ g ∈ Set.Icc (lo + d) (hi - d), ∃ g' ∈ Set.Icc lo hi, X ⊓ K ⊓ degs v g ≤ ⨆ (o ∈ B) (_ : o ∈ Φ ∧ img (degs v g') o ≤ K ⊓ degs v g), img (X ⊓ degs v g') o := by
  obtain ⟨υ, κ, _, _, _, s, c, e, f, f', onto, room, rfl, first, sp⟩ := ker
  have comm (e : ℤ) o (m : o ∈ {o ∈ B | ∀ i, (v i).HasDeg ((e • (Pi.single p 1 + Pi.single q 1) : ι → ℤ) i) o}) j := ((m.2 p).2 (s j).1).mul_left ((m.2 q).2 (s j).2)
  have box (a b : ℤ) (x : -C ≤ a ∧ a ≤ C) (y : -C ≤ b ∧ b ≤ C) : a • Pi.single p 1 + b • Pi.single q 1 ∈ Set.Icc (-d) d := by
    clear * - x y n pos dp dq
    constructor <;> intro j <;> have : 0 ≤ d j := pos j <;> simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul] <;> grind only
  have big : card υ ≤ Descent.room σ υ := by unfold Descent.room; omega
  have seg {g} (l : lo + d ≤ g) (u : g ≤ hi - d) (a : ℤ) (m : |a| ≤ card υ * c + e) :=
    (h.segre k onto (g + a • (Pi.single p 1 + Pi.single q 1))).1 fun x _ y _ i o => by
      rw [abs_le] at m
      refine r _ _ (by convert add_le_add l (box (a + x) (a + y) (by omega) (by omega)).1 using 1 <;> module) ?_
      obtain rfl | rfl := o
      · convert add_le_add u (box (a + x + card σ) (a + y) (by omega) (by omega)).2 using 1 <;> module
      · convert add_le_add u (box (a + x) (a + y + card σ) (by omega) (by omega)).2 using 1 <;> module
  have shift (g s : ι → ℤ) (a b : ℤ) : g + a • s + b • s = g + (a + b) • s := by module
  simp only [shift] at seg
  refine ⟨fun i g l u => ?_, fun g ⟨l, u⟩ => ⟨g + (-e : ℤ) • (Pi.single p 1 + Pi.single q 1), ?_, fun m mem => ?_⟩⟩
  · let P (a : ℤ) (k : ℕ) := X ⊓ degs v (g + (k : ℤ) • Pi.single i 1 + a • (Pi.single p 1 + Pi.single q 1))
    have a := sp.acyclic comm (y := (v i).x) (fun _ _ m => (m.2 i).2) (fun a b => (h.axis i b i).2 a) (P := P)
    replace a := a fun _ _ o _ _ _ m => mul_mem_degs o.2 (kB o.1) m (shift ..)
    replace a := a fun _ j _ _ m => mul_mem_degs (h.axis i j) (k i j) m (by rw [add_right_comm, Nat.cast_succ, ← shift, one_smul])
    refine (a (fun a m k _ => seg (g := g + (k : ℤ) • Pi.single i 1) ?_ ?_ a m)
      fun a m => Acyclic.congr (r i (g + a • (Pi.single p 1 + Pi.single q 1)) ?_ ?_) fun _ _ => by rw [add_right_comm]).congr fun _ _ => by
        simp only [P, zero_smul, add_zero]; exact inf_right_comm ..
    · exact le_add_of_le_of_nonneg l (zsmul_nonneg (by simp) (by simp))
    · exact le_trans (add_le_add le_rfl (zsmul_le_zsmul_left (by simp) (by simpa))) u
    · rw [abs_le] at m; convert add_le_add l (box a a (by omega) (by omega)).1 using 1 <;> module
    · rw [abs_le] at m; convert add_le_add u (box a a (by omega) (by omega)).2 using 1 <;> module
  · obtain ⟨a, b⟩ := box (-e) (-e) (by omega) (by omega)
    exact ⟨by convert add_le_add l a using 1 <;> module, by convert add_le_add u b using 1 <;> module⟩
  obtain ⟨w, mw, rfl⟩ := sp.exact comm (P := fun a => X ⊓ degs v (g + a • (Pi.single p 1 + Pi.single q 1))) (fun _ _ o _ _ m => mul_mem_degs o.2 (kB o.1) m (shift ..)) (seg l u)
    (m := m) ⟨mem.1.1, by simpa only [zero_smul, add_zero] using mem.2⟩ (mem_kernel.1 mem.1.2)
  exact sum_mem fun i _ => Submodule.mem_iSup_of_mem (f i) <| Submodule.mem_iSup_of_mem (sp.2 i).1 <| Submodule.mem_iSup_of_mem
    (.intro (first i) <| img_le.2 fun u m => ⟨by simp [mul_assoc, sp.3], (mul_mem_degs (X := ⊤) (g' := g) (sp.2 i).2 (fun _ => id) ⟨trivial, m⟩ (by rw [shift, neg_add_cancel, zero_smul, add_zero])).2⟩) (mul_mem_img (mw i))

theorem Regular.kernels [Fintype ι] (r : Regular v X lo hi) (h : IsVars v) (kB : B ≤ keeping X) (mem : ∀ i, (v i).ops ⊆ B) {p q : κ → ι} {A : κ → Subring N}
    {K : κ → Submodule N N} [∀ k, Module.Finite N (K k)] {Φ : κ → Set N} (ker : ∀ k, IsKernel v (p k) (q k) C (A k) (Φ k) (K k)) (le : ∀ k, A k ≤ B) (keeps : Pairwise fun k l => A k ≤ keeping (K l))
    (axes : ∀ k i j, (v i).x j ∈ keeping (K k)) (pos : 0 ≤ d) (room : ∀ k, p k ≠ q k ∧ C ≤ d (p k) ∧ C ≤ d (q k)) (s : Finset κ) :
    Regular v (X ⊓ s.inf K) (lo + #s • d) (hi - #s • d) ∧ ∀ g ∈ Set.Icc (lo + #s • d) (hi - #s • d), Pure B X (s.inf K ⊓ degs v g) := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨by simpa, fun g _ m k => ?_⟩
    obtain ⟨o, p, l⟩ := h.exists_projects g .univ
    rw [Finset.inf_univ_eq_iInf] at p
    exact Submodule.mem_iSup_of_mem o <| Submodule.mem_iSup_of_mem (l B fun i _ => mem i (.inr ⟨_, rfl⟩)) <| Submodule.mem_iSup_of_mem ⟨trivial, p.mem⟩ ⟨m, k.1, p.mul k.2.2⟩
  | insert k s n ih =>
    have : Module.Finite N ↥(s.inf K) := by rw [s.inf_eq_iInf, iInf_subtype']; infer_instance
    have kp {o} (m : o ∈ B) (l : ∀ k ∈ s, o ∈ keeping (K k)) : o ∈ keeping (X ⊓ s.inf K) :=
      keeping_inf (kB m) (Finset.inf_induction (p := (o ∈ keeping ·)) (fun _ => id) (fun _ a _ => keeping_inf a) l)
    obtain ⟨a, b⟩ := (ker k).regular h (room k).1 (fun i j => kp (mem i (.inl ⟨j, rfl⟩)) fun k _ => axes k i j)
      (fun _ m => kp (le k m) fun l _ => keeps (by grind) m) ih.1 pos (room k).2.1 (room k).2.2
    rw [Finset.card_insert_of_notMem n, succ_nsmul, ← add_assoc, ← sub_sub, Finset.inf_insert, inf_comm (K k), ← inf_assoc]
    refine ⟨a, fun g m => ?_⟩
    obtain ⟨g', m, l⟩ := b g m
    refine le_trans (by simp only [inf_assoc, le_rfl]) (l.trans (iSup₂_le fun o mo => iSup_le fun into => (img_mono ((inf_assoc ..).trans_le (ih.2 g' m))).trans ?_))
    simp only [img_iSup, img_img]
    refine iSup₂_le fun o' m' => iSup_le fun l => le_iSup₂_of_le (o' * o) (mul_mem m' (le k mo)) (le_iSup_of_le ?_ le_rfl)
    have := into.2 (mul_mem_img l.2)
    exact ⟨⟨Submodule.mem_finsetInf.2 fun j m => keeps (by grind) mo _ (Submodule.mem_finsetInf.1 l.1 j m), this.1⟩, this.2⟩
end GaussianVarieties.Descent

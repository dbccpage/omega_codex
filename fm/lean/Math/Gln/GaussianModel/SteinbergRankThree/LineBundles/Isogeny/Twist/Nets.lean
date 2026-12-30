import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.GradedFamilies
import Mathlib.Tactic.Module
namespace SteinbergRankThree.Isogeny
open Lam
section
variable {E V W G S S' S'' ι κ : Type*} [Ring E] [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W] [AddCommMonoid G]
  [SetLike S V] [SetLike S' V] [SetLike S'' W] [LinearOrder ι] {T : G → S} {f g : E} {q : ι → E} {a b d e μ : G} {s : V}

omit [AddCommGroup V] [AddCommMonoid G] in
theorem regrade (m : s ∈ T a) (e : a = b := by module) : s ∈ T b := e ▸ m

namespace HasDeg

theorem mem (h : HasDeg T f d) (m : s ∈ T a) (e : a + d = b := by module) : f • s ∈ T b := e ▸ h m
theorem cast (h : HasDeg T f d) (k : d = e := by module) : HasDeg T f e := k ▸ h
theorem shift (h : HasDeg T f d) (b) : HasDeg (fun a => T (a + b)) f d := fun _ _ m => h.mem m
theorem one : HasDeg T (1 : E) 0 := fun _ _ m => by simpa
theorem mul (h : HasDeg T f d) (k : HasDeg T g e) : HasDeg T (f * g) (d + e) := fun _ _ m => by rw [mul_smul]; exact h.mem (k m)
theorem const_mul (h : HasDeg T f 0) (k : HasDeg T g e) : HasDeg T (f * g) e := (h.mul k).cast

theorem pow (h : HasDeg T f d) : ∀ n : ℕ, HasDeg T (f ^ n) (n • d)
  | 0 => by simpa using one
  | n + 1 => by simpa [pow_succ, succ_nsmul] using (h.pow n).mul h

variable [AddSubgroupClass S V]
theorem zero : HasDeg T (0 : E) d := fun _ _ _ => by simp
theorem add (h : HasDeg T f d) (k : HasDeg T g d) : HasDeg T (f + g) d := fun _ _ m => by rw [add_smul]; exact add_mem (h m) (k m)
theorem neg (h : HasDeg T f d) : HasDeg T (-f) d := fun _ _ m => by simpa using h m
theorem sub (h : HasDeg T f d) (k : HasDeg T g d) : HasDeg T (f - g) d := sub_eq_add_neg f g ▸ h.add k.neg

end HasDeg

namespace IsNet

theorem shift (h : IsNet T q d) (b) : IsNet (fun a => T (a + b)) q d :=
  ⟨h.commute, fun i => (h.deg i).shift b, fun a => by simpa only [add_right_comm] using h.exact (a + b)⟩

theorem map_kos (φ : V →+ W) (c : ∀ i s, φ (q i • s) = q i • φ s) (x : Finset ι → V) (I) :
    kos (fun i => DistribSMul.toLinearMap ℤ W (q i)) (fun I => φ (x I)) I = φ (kos (fun i => DistribSMul.toLinearMap ℤ V (q i)) x I) :=
  congrFun (kos_comp φ.toIntLinearMap c x) I

theorem commute' (h : IsNet T q d) (i k) : Commute (DistribSMul.toLinearMap ℤ V (q i)) (DistribSMul.toLinearMap ℤ V (q k)) :=
  LinearMap.ext fun s => by simp [← mul_smul, (h.commute i k).eq]

variable [AddSubgroupClass S V]

theorem kos_mem (h : IsNet T q d) {x : Finset ι → V} (m : ∀ I, x I ∈ T (a + I.card • d)) (I) :
    kos (fun i => DistribSMul.toLinearMap ℤ V (q i)) x I ∈ T (a + I.card • d) :=
  Lam.kos_mem fun i k => (h.deg i).mem (m _) (by rw [← Finset.card_erase_add_one k]; module)

def _root_.SteinbergRankThree.Isogeny.vectors (κ : Type*) (T : G → S) (a : G) : AddSubgroup (κ → V) :=
  ⟨⟨⟨{s | ∀ k, s k ∈ T a}, fun p q k => add_mem (p k) (q k)⟩, fun _ => zero_mem _⟩, fun p k => neg_mem (p k)⟩

theorem pi (h : IsNet T q d) (κ) : IsNet (vectors κ T) q d := by
  refine ⟨h.commute, fun i _ _ m k => h.deg i (m k), fun a x m e => ?_⟩
  have c (k) := map_kos (q := q) (Pi.evalAddMonoidHom (fun _ : κ => V) k) fun _ _ => rfl
  choose y n f using fun k => h.exact a (x · k) (m · k) (funext fun I => (c k x I).trans congr($e I k))
  exact ⟨fun I k => y k I, fun I k => n k I, funext₂ fun I k => (c k (fun I k => y k I) I).symm.trans (congrFun (f k) I)⟩

theorem image (h : IsNet T q d) (φ : V →+ W) (c : ∀ i s, φ (q i • s) = q i • φ s) {K : G → S'} [AddSubgroupClass S' V] (n : IsNet K q d)
    (k : ∀ a s, s ∈ K a ↔ s ∈ T a ∧ φ s = 0) {M : G → S''} (o : ∀ a s, s ∈ M a ↔ ∃ r ∈ T a, φ r = s) : IsNet M q d := by
  refine ⟨h.commute, fun i a s m => ?_, fun a x m e => ?_⟩
  · obtain ⟨r, l, rfl⟩ := (o ..).1 m
    exact (o ..).2 ⟨_, h.deg i l, c ..⟩
  choose y l f using fun I => (o ..).1 (m I)
  obtain rfl := funext f
  obtain ⟨w, p, r⟩ := (h.exact a).quot (A := AddSubgroup V) (M := fun I => .ofClass (T (a + I.card • d))) (N := fun I => .ofClass (K (a + I.card • d)))
    (n.exact a) (fun _ _ m => ((k ..).1 m).1) h.commute' l fun I => (k ..).2 ⟨h.kos_mem l I, by rw [← map_kos φ c, e]; rfl⟩
  refine ⟨fun I => φ (w I), fun I => (o ..).2 ⟨_, p I, rfl⟩, funext fun I => ?_⟩
  rw [map_kos φ c, eq_comm, ← sub_eq_zero, ← map_sub]; exact ((k ..).1 (r I)).2

theorem map (h : IsNet T q d) (φ : V →+ W) (c : ∀ i s, φ (q i • s) = q i • φ s) (k : ∀ a, ∀ s ∈ T a, φ s = 0 → s = 0) :
    IsNet (fun a => (AddSubgroup.ofClass (T a)).map φ) q d :=
  h.image φ c (K := fun _ => (⊥ : AddSubgroup V)) ⟨h.commute, fun _ _ _ => by simp +contextual, fun _ x m _ =>
    ⟨0, by simp, by rw [kos_zero]; exact funext fun I => (m I).symm⟩⟩
    (fun a s => ⟨by simp +contextual, fun m => k a s m.1 m.2⟩) fun _ _ => .rfl

theorem ker [Fintype ι] (h : IsNet T q d) (φ : Bool → V →+ V) (c : ∀ b i s, φ b (q i • s) = q i • φ b s)
    (o : ∀ b a s, s ∈ T (a + μ) ∧ φ (!b) s = 0 ↔ ∃ r ∈ T a, φ b r = s) (b) {K : G → S'} (k : ∀ a s, s ∈ K a ↔ s ∈ T a ∧ φ b s = 0) :
    IsNet K q d := by
  refine ⟨h.commute, fun i a s m => ?_, fun a => ?_⟩
  · rw [k] at m ⊢; exact ⟨h.deg i m.1, by simp [c, m.2]⟩
  simp only [KosExact, k]; clear k
  refine KosExact.of_below (N := fun I => AddSubgroup.ofClass (T (a + I.card • d)) ⊓ (φ b).ker) fun n => ?_
  induction n generalizing a b with
  | zero => exact fun x _ z _ => ⟨0, fun _ => zero_mem _, by rw [kos_zero]; exact funext fun I => (z I (by simp)).symm⟩
  | succ n i =>
    intro x m z e
    obtain ⟨y, p, u, rfl⟩ : ∃ y : Finset ι → V, (∀ I, y I ∈ T (a + I.card • d)) ∧ (∀ I, n ≤ I.card → y I = 0) ∧
        kos (fun i => DistribSMul.toLinearMap ℤ V (q i)) y = x := by
      obtain ⟨y, p, f⟩ := h.exact a x (fun I => (m I).1) e
      refine ⟨fun I => if I.card + 1 ≤ n then y I else 0, fun I => ite_mem.2 ⟨fun _ => p I, fun _ => zero_mem _⟩, fun I l => ite_eq_right (by omega),
        funext fun I => ?_⟩
      rw [kos_ite (· ≤ n), f, ite_eq_left_iff]; exact fun l => (z I (by omega)).symm
    obtain ⟨w, r, f⟩ := i (!b) (a + μ) (fun I => φ b (y I)) (fun I => by simp only [add_right_comm a μ]; exact (o ..).2 ⟨_, p I, rfl⟩)
      (fun I l => by simp [u I l]) (funext fun I => (map_kos _ (c b) ..).trans (m I).2)
    choose v l g using fun I => (o b (a + I.card • d) (w I)).1 (by rw [add_right_comm]; exact r I)
    obtain rfl := funext g
    refine ⟨y - kos (fun i => DistribSMul.toLinearMap ℤ V (q i)) v, fun I => ⟨(sub_mem (p I) (h.kos_mem l I) : _ ∈ T _), ?_⟩, ?_⟩
    · simp [← map_kos _ (c b), f]
    · rw [kos_sub, kos_kos h.commute', sub_zero]

end IsNet
end

variable {A V : Type} {R G : Type*} [CommRing A] [Ring R] [AddCommGroup V] [Module A V] [Module R V] [AddCommMonoid G] {T M N : G → Submodule R V}

variable (A) in
structure Inherits (T M : G → Submodule R V) : Prop where
  le (a) : ∃ b, M a ≤ T b
  deg {E : Type} [Ring E] [Module E V] [SMulCommClass A E V] {f : E} {d} : HasDeg T f d → HasDeg M f d
  net {E ι : Type} [Ring E] [Module E V] [SMulCommClass A E V] [LinearOrder ι] [Fintype ι] {q : ι → E} {d} : IsNet T q d → IsNet M q d

namespace Inherits

theorem refl : Inherits A T T := ⟨fun a => ⟨a, le_rfl⟩, id, id⟩

theorem trans (h : Inherits A T M) (k : Inherits A M N) : Inherits A T N :=
  ⟨fun a => let ⟨b, l⟩ := k.le a; (h.le b).imp fun _ => l.trans, fun n => k.deg (h.deg n), fun n => k.net (h.net n)⟩

theorem shift (h : Inherits A T M) (b) : Inherits A T fun a => M (a + b) := h.trans ⟨fun _ => ⟨_, le_rfl⟩, (·.shift b), (·.shift b)⟩

end Inherits
end SteinbergRankThree.Isogeny

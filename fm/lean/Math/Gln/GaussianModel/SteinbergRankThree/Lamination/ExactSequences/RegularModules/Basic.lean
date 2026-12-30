import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.RegularModules.Koszul
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace SteinbergRankThree.Lam.Scalars

open Filter

variable {R V κ : Type*} [Ring R] [AddCommGroup V] [Module R V] {Q : Scalars R V} {M N A : ℝ → Submodule R V} {v w : ℝ} {x : V}

theorem degree_erase [DecidableEq κ] {S : Finset κ} {c} (m : c ∈ S) (v w : ℝ) : v + (S.erase c).card * w + w = v + S.card * w := by
  rw [← Finset.card_erase_add_one m]; push_cast; ring

theorem Graded.congr (h : Q.Graded M) (e : ∀ v ≥ 0, M v = N v) : Q.Graded N := fun v p w o => by
  rw [← e v p, ← e _ (by positivity)]; exact h v p w o

theorem Graded.bot : Q.Graded fun _ => ⊥ := by simp [Graded]

theorem Graded.top : Q.Graded fun _ => ⊤ := by simp [Graded]

theorem Graded.shift (h : Q.Graded M) (p : 0 ≤ w) : Q.Graded fun v => M (w + v) := fun v l u o => by
  simpa only [add_assoc] using h (w + v) (by positivity) u o

theorem Graded.inf (h : Q.Graded M) (k : Q.Graded N) : Q.Graded fun v => M v ⊓ N v :=
  fun v p w o c x m => ⟨h v p w o c x m.1, k v p w o c x m.2⟩

theorem Graded.sup (h : Q.Graded M) (k : Q.Graded N) : Q.Graded fun v => M v ⊔ N v := fun v p w o c x m => by
  obtain ⟨y, a, z, b, rfl⟩ := Submodule.mem_sup.1 m
  exact map_add (Q.q w c) y z ▸ Submodule.add_mem_sup (h v p w o c y a) (k v p w o c z b)

theorem Graded.iInf {κ : Sort*} {M : κ → ℝ → Submodule R V} (h : ∀ k, Q.Graded (M k)) : Q.Graded fun v => ⨅ k, M k v :=
  fun v p w o c x m => (Submodule.mem_iInf _).2 fun k => h k v p w o c x ((Submodule.mem_iInf _).1 m k)

theorem Graded.iSup {κ : Sort*} {M : κ → ℝ → Submodule R V} (h : ∀ k, Q.Graded (M k)) : Q.Graded fun v => ⨆ k, M k v :=
  fun v p w o c => iSup_le (a := (⨆ k, M k (v + w)).comap (Q.q w c)) fun k x m => Submodule.mem_iSup_of_mem k (h k v p w o c x m)

theorem Graded.pi {M : κ → ℝ → Submodule R V} (h : ∀ k, Q.Graded (M k)) : (Q.pi κ).Graded fun v => .pi .univ fun k => M k v :=
  fun v p w o c x m k u => h k v p w o c (x k) (m k u)

theorem Graded.kos_mem (h : Q.Graded M) (p : 0 ≤ v) (o : 0 < w) {f : Finset (Fin Q.m) → V} (m : ∀ S, f S ∈ M (v + S.card * w)) (S) :
    kos (Q.q w) f S ∈ M (v + S.card * w) :=
  Lam.kos_mem fun c k => degree_erase k v w ▸ h _ (by positivity) w o c _ (m _)

theorem Regular.congr (h : Q.Regular M) (e : ∀ v ≥ 0, M v = N v) : Q.Regular N where
  graded := h.graded.congr e
  exact v p w o := by simpa only [fun n : ℕ => e (v + n * w) (by positivity)] using h.exact v p w o

theorem Regular.shift (h : Q.Regular M) (p : 0 ≤ w) : Q.Regular fun v => M (w + v) where
  graded := h.graded.shift p
  exact v l u o := by simpa only [add_assoc] using h.exact (w + v) (by positivity) u o

theorem Regular.bot : Q.Regular fun _ => ⊥ :=
  ⟨.bot, fun _ _ _ _ _ m _ => ⟨0, fun _ => rfl, (kos_zero _).trans (funext m).symm⟩⟩

theorem kos_pi (f : Finset (Fin Q.m) → κ → V) (S k) : kos ((Q.pi κ).q w) f S k = kos (Q.q w) (f · k) S :=
  map_kos (q := (Q.pi κ).q w) (.proj k) fun _ _ => rfl

theorem Regular.pi {M : κ → ℝ → Submodule R V} (h : ∀ k, Q.Regular (M k)) : (Q.pi κ).Regular fun v => .pi .univ fun k => M k v where
  graded := .pi fun k => (h k).graded
  exact v p w o f m z := by
    choose g a b using fun k => (h k).exact v p w o (f · k) (fun S => m S k trivial) (funext fun S => (kos_pi f S k).symm.trans (congr_fun₂ z S k))
    exact ⟨fun S k => g k S, fun S k _ => a k S, funext₂ fun S k => (kos_pi _ S k).trans (congr_fun (b k) S)⟩

theorem kos_single {ι : Type*} [LinearOrder ι] {q : ι → Module.End R V} {N : ℕ → Submodule R V} (h : ∀ c, q c x ∈ N 1) (S) :
    kos q (fun S => if S.card = 0 then x else 0) S ∈ N S.card := kos_mem fun c m => by
  split_ifs with e
  · rw [← Finset.card_erase_add_one m, e]; exact h c
  · simp

theorem Regular.eq_zero (h : Q.Regular M) (p : 0 ≤ v) (o : 0 < w) (m : x ∈ M v) (e : ∀ c, Q.q w c x = 0) : x = 0 := by
  obtain ⟨g, -, k⟩ := h.exact v p w o _ (fun S => by split_ifs with z <;> simp [z, m]) (funext (kos_single (N := fun _ => ⊥) e))
  exact (congr_fun k ∅).symm

theorem Regular.eq_iSup (h : Q.Regular M) (p : 0 ≤ v) (o : 0 < w) (l : (Q.m - 1) * w ≤ v) : M (v + w) = ⨆ c, (M v).map (Q.q w c) := by
  refine le_antisymm (fun x m => ?_) (iSup_le fun c => Submodule.map_le_iff_le_comap.2 (h.graded v p w o c))
  have d : v - (Q.m - 1) * w + (Finset.univ : Finset (Fin Q.m)).card * w = v + w := by rw [Finset.card_fin]; ring
  obtain ⟨g, a, b⟩ := h.exact (v - (Q.m - 1) * w) (sub_nonneg.2 l) w o (fun S => if S = .univ then x else 0)
    (fun S => by split_ifs with e; exacts [by rwa [e, d], zero_mem _])
    (funext fun S => Finset.sum_eq_zero fun c _ => by simp [show S.erase c ≠ .univ from fun e => by simpa using Finset.ext_iff.1 e c])
  rw [← (congr_fun b .univ).trans (ite_eq_left rfl)]
  refine kos_mem fun c k => Submodule.mem_iSup_of_mem c (Submodule.mem_map_of_mem ?_)
  convert a _ using 2
  linarith [degree_erase k (v - (Q.m - 1) * w) w]

theorem Regular.mem (h : Q.Regular M) (a : Q.Regular A) (l : M v ≤ A v) (p : 0 ≤ v) (o : 0 < w) (m : x ∈ A v)
    (e : ∀ c, Q.q w c x ∈ M (v + w)) : x ∈ M v := by
  obtain ⟨g, k, b⟩ := h.exact v p w o _ (kos_single (q := Q.q w) (x := x) (N := fun n => M (v + n * w)) (by simpa using e))
    (kos_kos (Q.commute o) _)
  have k : g ∅ ∈ M v := by simpa using k ∅
  rwa [← sub_eq_zero.1 (a.eq_zero p o (sub_mem (l k) m) fun c => by simpa [sub_eq_zero] using congr_fun b {c})]

theorem Regular.le_of_le (h : Q.Regular M) (a : Q.Regular A) (n : Q.Graded N) (l : M v ≤ A v) (k : N v ≤ A v) (p : 0 ≤ v) (o : v ≤ w)
    (e : N w ≤ M w) : N v ≤ M v := by
  obtain rfl | o := o.eq_or_lt
  · exact e
  obtain ⟨w, u, rfl⟩ := exists_pos_add_of_lt' o
  exact fun x m => h.mem a l p u (k m) fun c => e (n v p w u c x m)

theorem Regular.saturated (h : Q.Regular M) (a : Q.Regular A) (n : Q.Graded N) (l : M v ≤ A v) (k : N v ≤ A v) (p : 0 ≤ v)
    (e : ∃ᶠ w in atTop, N w ≤ M w) : N v ≤ M v :=
  let ⟨_, o, e⟩ := frequently_atTop.1 e v
  h.le_of_le a n l k p o e

end SteinbergRankThree.Lam.Scalars

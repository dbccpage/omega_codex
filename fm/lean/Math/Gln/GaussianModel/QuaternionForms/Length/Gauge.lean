import Mathlib

noncomputable section
namespace QuaternionForms
open Submodule Function
open scoped ENNReal

structure Gauge (Λ : Type) [Ring Λ] where
  of : ∀ {M : Type} [AddCommGroup M] [Module Λ M], Submodule Λ M → Submodule Λ M → ℝ≥0∞
  map_left {M N : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N] (f : M →ₗ[Λ] N) (X : Submodule Λ M) (Y) :
    of (X.map f) Y = of X (Y.comap f)
  sup_left {M : Type} [AddCommGroup M] [Module Λ M] (X X' Y : Submodule Λ M) : of (X ⊔ X') Y = of X Y + of X' (X ⊔ Y)
  eq_zero {M : Type} [AddCommGroup M] [Module Λ M] {X Y : Submodule Λ M} : X ≤ Y → of X Y = 0
  le_of_fg {M : Type} [AddCommGroup M] [Module Λ M] {X Y : Submodule Λ M} {r} : (∀ Z ≤ X, Z.FG → of Z Y ≤ r) → of X Y ≤ r

namespace Gauge
variable {Λ M N : Type} [Ring Λ] [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N] {ι : Type*}

instance : CoeFun (Gauge Λ) fun _ => ∀ {M : Type} [AddCommGroup M] [Module Λ M], Submodule Λ M → Submodule Λ M → ℝ≥0∞ := ⟨@of Λ _⟩

variable (G : Gauge Λ) {X X' Y Y' Z : Submodule Λ M} {r : ℝ≥0∞}

@[simp] theorem self (X : Submodule Λ M) : G X X = 0 := G.eq_zero le_rfl
@[simp] theorem bot_left (Y : Submodule Λ M) : G ⊥ Y = 0 := G.eq_zero bot_le
@[simp] theorem top_right (X : Submodule Λ M) : G X ⊤ = 0 := G.eq_zero le_top
@[simp] theorem sup_self (X Y : Submodule Λ M) : G (X ⊔ Y) Y = G X Y := by rw [G.sup_left, G.eq_zero (X := Y) le_sup_right, add_zero]
@[simp] theorem self_sup (X Y : Submodule Λ M) : G (Y ⊔ X) Y = G X Y := by rw [sup_comm, sup_self]

theorem top_comap_subtype (X Y : Submodule Λ M) : G ⊤ (Y.comap X.subtype) = G X Y := by simp [← G.map_left]

@[simp] theorem self_inf (X Y : Submodule Λ M) : G X (X ⊓ Y) = G X Y := by simp [← G.top_comap_subtype X]
@[simp] theorem inf_self (X Y : Submodule Λ M) : G X (Y ⊓ X) = G X Y := by rw [inf_comm, self_inf]

theorem add_of_le (h : Y ≤ X) (k : Z ≤ Y) : G X Y + G Y Z = G X Z := by simpa [h, k, add_comm] using (G.sup_left Y X Z).symm

theorem inf_right (X Y Y' : Submodule Λ M) : G X (Y ⊓ Y') = G X Y + G (X ⊓ Y) Y' := by
  rw [← G.self_inf X Y, ← G.self_inf (X ⊓ Y), G.add_of_le inf_le_left inf_le_left, inf_assoc, self_inf]

@[gcongr] theorem mono (h : X ≤ X') (k : Y' ≤ Y) : G X Y ≤ G X' Y' :=
  calc G X Y ≤ G (X ⊔ X') Y := by rw [G.sup_left]; exact le_self_add
    _ ≤ G X' (Y ⊓ Y') := by rw [inf_right, sup_eq_right.2 h]; exact le_self_add
    _ = _ := by rw [inf_eq_right.2 k]

theorem mono_left (h : X ≤ X') : G X Y ≤ G X' Y := G.mono h le_rfl
theorem anti_right (h : Y' ≤ Y) : G X Y ≤ G X Y' := G.mono le_rfl h
theorem sup_le_add (X X' Y : Submodule Λ M) : G (X ⊔ X') Y ≤ G X Y + G X' Y := by rw [G.sup_left]; gcongr; exact le_sup_right
theorem inf_le_add (X Y Y' : Submodule Λ M) : G X (Y ⊓ Y') ≤ G X Y + G X Y' := by rw [inf_right]; gcongr; exact inf_le_left

theorem triangle (X Y Z : Submodule Λ M) : G X Z ≤ G X Y + G Y Z :=
  (G.anti_right (inf_le_right (a := Y))).trans (by rw [inf_right]; gcongr; exact inf_le_right)

theorem sup_sup (X X' Y Y' : Submodule Λ M) : G (X ⊔ X') (Y ⊔ Y') ≤ G X Y + G X' Y' := (G.sup_le_add ..).trans (by gcongr <;> simp)
theorem inf_inf (X X' Y Y' : Submodule Λ M) : G (X ⊓ X') (Y ⊓ Y') ≤ G X Y + G X' Y' := (G.inf_le_add ..).trans (by gcongr <;> simp)

theorem sup_add_inf (h : Z ≤ X) : G (X ⊔ Y) Z + G (X ⊓ Y) Z = G X Z + G Y Z := by
  rw [G.sup_left, sup_eq_left.2 h, add_assoc, inf_comm, ← inf_right, inf_eq_right.2 h]

theorem sup_add_inf_right (h : X ≤ Z) : G Z (X ⊔ Y) + G Z (X ⊓ Y) = G Z X + G Z Y := by
  rw [inf_right, inf_eq_right.2 h, add_left_comm, add_comm _ (G X Y), ← G.sup_left, sup_eq_right.2 h]

theorem swap (h : Z ≤ X) (k : Z ≤ Y) : G X Y + G Y Z = G Y X + G X Z := by
  rw [← G.sup_self X Y, ← G.self_sup Y X, G.add_of_le le_sup_right k, G.add_of_le le_sup_left h]

theorem swap_right (h : X ≤ Z) (k : Y ≤ Z) : G Z X + G X Y = G Z Y + G Y X := by
  rw [← G.self_inf X Y, ← G.inf_self Y X, G.add_of_le h inf_le_left, G.add_of_le k inf_le_right]

theorem sum_chain {X : ℕ → Submodule Λ M} (h : Antitone X) (n : ℕ) : ∑ i ∈ .range n, G (X i) (X (i + 1)) = G (X 0) (X n) := by
  induction n with
  | zero => simp
  | succ n e => rw [Finset.sum_range_succ, e, G.add_of_le (h n.zero_le) (h n.le_succ)]

theorem sum_chain' {X : ℕ → Submodule Λ M} (h : Monotone X) (n : ℕ) : ∑ i ∈ .range n, G (X (i + 1)) (X i) = G (X n) (X 0) := by
  induction n with
  | zero => simp
  | succ n e => rw [Finset.sum_range_succ, e, add_comm, G.add_of_le (h n.le_succ) (h n.zero_le)]

theorem le_sum_chain (X : ℕ → Submodule Λ M) (n : ℕ) : G (X 0) (X n) ≤ ∑ i ∈ .range n, G (X i) (X (i + 1)) := by
  induction n with
  | zero => simp
  | succ n e => rw [Finset.sum_range_succ]; exact (G.triangle _ (X n) _).trans (by gcongr)

theorem finsetSup_le (s : Finset ι) (X : ι → Submodule Λ M) (Y) : G (s.sup X) Y ≤ ∑ i ∈ s, G (X i) Y := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ e => rw [Finset.sup_cons, Finset.sum_cons]; exact (G.sup_le_add ..).trans (by gcongr)

theorem finsetInf_le (s : Finset ι) (X) (Y : ι → Submodule Λ M) : G X (s.inf Y) ≤ ∑ i ∈ s, G X (Y i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ e => rw [Finset.inf_cons, Finset.sum_cons]; exact (G.inf_le_add ..).trans (by gcongr)

theorem iSup_le_sum [Fintype ι] (X : ι → Submodule Λ M) (Y) : G (⨆ i, X i) Y ≤ ∑ i, G (X i) Y := Finset.sup_univ_eq_iSup X ▸ G.finsetSup_le ..
theorem iInf_le_sum [Fintype ι] (X) (Y : ι → Submodule Λ M) : G X (⨅ i, Y i) ≤ ∑ i, G X (Y i) := Finset.inf_univ_eq_iInf Y ▸ G.finsetInf_le ..

variable (f : M →ₗ[Λ] N)

theorem range_left (Y) : G f.range Y = G ⊤ (Y.comap f) := by simp [← G.map_left]
theorem map_bot (X : Submodule Λ M) : G (X.map f) ⊥ = G X f.ker := G.map_left ..
theorem map_le (X Y : Submodule Λ M) : G (X.map f) (Y.map f) ≤ G X Y := by rw [G.map_left]; exact G.anti_right (le_comap_map ..)
theorem comap_le (X Y : Submodule Λ N) : G (X.comap f) (Y.comap f) ≤ G X Y := by rw [← G.map_left]; exact G.mono_left (map_comap_le ..)
theorem map_map (X Y : Submodule Λ M) : G (X.map f) (Y.map f) = G X (Y ⊔ f.ker) := by rw [G.map_left, comap_map_eq]
theorem comap_comap (X Y : Submodule Λ N) : G (X.comap f) (Y.comap f) = G (f.range ⊓ X) Y := by rw [← G.map_left, map_comap_eq]

variable {f} in
theorem map_eq (h : Injective f) (X Y : Submodule Λ M) : G (X.map f) (Y.map f) = G X Y := by rw [G.map_left, comap_map_eq_of_injective h]

variable {f} in
theorem comap_eq (h : Surjective f) (X Y : Submodule Λ N) : G (X.comap f) (Y.comap f) = G X Y := by
  rw [← G.map_left, map_comap_eq_of_surjective h]

variable {f} in
theorem top_ker (h : Surjective f) : G ⊤ f.ker = G (⊤ : Submodule Λ N) ⊥ := G.comap_eq h ⊤ ⊥

theorem congr (e : M ≃ₗ[Λ] N) : G (⊤ : Submodule Λ M) ⊥ = G (⊤ : Submodule Λ N) ⊥ := by simpa using G.top_ker (f := e.toLinearMap) e.surjective
@[simp] theorem top_bot_subtype (X : Submodule Λ M) : G (⊤ : Submodule Λ X) ⊥ = G X ⊥ := by simpa using G.top_comap_subtype X ⊥
@[simp] theorem top_bot_quotient (Y : Submodule Λ M) : G (⊤ : Submodule Λ (M ⧸ Y)) ⊥ = G ⊤ Y := by simpa using (G.top_ker Y.mkQ_surjective).symm

theorem map_add_ker (X : Submodule Λ M) : G (X.map f) ⊥ + G (X ⊓ f.ker) ⊥ = G X ⊥ := by rw [map_bot, ← inf_right, inf_bot_eq]

theorem range_add_ker : G f.range ⊥ + G f.ker ⊥ = G (⊤ : Submodule Λ M) ⊥ := by simpa using G.map_add_ker f ⊤

theorem map_add_comap {Y' : Submodule Λ N} (h : Y ≤ Y'.comap f) (X) : G (map f X) Y' + G (X ⊓ Y'.comap f) Y = G X Y := by
  rw [G.map_left, ← inf_right, inf_eq_right.2 h]

theorem top_map (h : Injective f) (Y : Submodule Λ M) : G ⊤ (Y.map f) = G ⊤ f.range + G ⊤ Y := by
  rw [← G.map_eq h ⊤ Y, Submodule.map_top, G.add_of_le le_top LinearMap.map_le_range]

theorem top_map_le (Y : Submodule Λ M) : G ⊤ (Y.map f) ≤ G ⊤ f.range + G ⊤ Y :=
  (G.triangle _ f.range _).trans (add_le_add le_rfl (by simpa using G.map_le f ⊤ Y))

@[simp] theorem prod (X Y : Submodule Λ M) (X' Y' : Submodule Λ N) : G (X.prod X') (Y.prod Y') = G X Y + G X' Y' := by
  rw [← G.self_inf (X.prod X'), prod_inf_prod, ← G.add_of_le (prod_mono inf_le_left le_rfl) (prod_mono (le_refl (X ⊓ Y)) inf_le_left),
    ← G.self_inf X Y, ← G.self_inf X' Y']
  congr 1
  · rw [LinearMap.prod_eq_sup_map X, G.sup_left, G.map_left, prod_comap_inl, G.eq_zero (X := map _ _), add_zero]
    exact le_sup_of_le_right (map_le_iff_le_comap.2 (by simp))
  · rw [LinearMap.prod_eq_sup_map _ X', sup_comm, G.sup_left, G.map_left, prod_comap_inr, G.eq_zero (X := map _ _), add_zero]
    exact le_sup_of_le_right (map_le_iff_le_comap.2 (by simp))

@[simp] theorem pi {ι : Type} [Fintype ι] {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module Λ (M i)] (X Y : ∀ i, Submodule Λ (M i)) :
    G (.pi .univ X) (.pi .univ Y) = ∑ i, G (X i) (Y i) := by
  classical
  rw [← iSup_map_single, ← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => simp
  | cons i s n e =>
    rw [Finset.sup_cons, Finset.sum_cons, sup_comm, G.sup_left, e, G.map_left, add_comm]
    congr 2
    have l : (s.sup fun j => (X j).map (LinearMap.single Λ M j)) ⊔ .pi .univ Y ≤ (Y i).comap (.proj i) :=
      sup_le (Finset.sup_le fun j m => map_le_iff_le_comap.2 fun x _ => by simp [(ne_of_mem_of_not_mem m n).symm]) fun x m => m i trivial
    exact le_antisymm (fun x m => by simpa using l m) fun x m => mem_sup_right (le_comap_single_pi Y m)

theorem add_le_top_comp {N' : Type} [AddCommGroup N'] [Module Λ N'] (a : M →ₗ[Λ] M) (b : N' →ₗ[Λ] M) (h : X.map a ≤ X)
    (fin : G (⊤ : Submodule Λ M) ⊥ ≠ ∞) : G X (X.map a) + G ⊤ (X ⊔ b.range) ≤ G ⊤ (a ∘ₗ b).range := by
  refine le_trans ?_ (G.anti_right (show _ ≤ (X ⊔ b.range).map a by rw [LinearMap.range_comp]; exact map_mono le_sup_right))
  rw [← ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top fin (G.mono le_top bot_le) : G (X ⊔ b.range) X ≠ ∞), add_assoc,
    G.add_of_le le_top le_sup_left, add_comm, G.add_of_le le_top h]
  exact (G.triangle _ _ _).trans (add_le_add le_rfl (G.map_le ..))

theorem self_map_eq {a : M →ₗ[Λ] M} (i : Injective a) (l : Y ≤ X) (h : X.map a ≤ X) (k : Y.map a ≤ Y) (fin : G X Y ≠ ∞) :
    G X (X.map a) = G Y (Y.map a) := by
  have := G.add_of_le h (map_mono l)
  rwa [G.map_eq i, ← G.add_of_le l k, add_comm, ENNReal.add_right_inj fin] at this

theorem iSup_left {X : ι → Submodule Λ M} (d : Directed (· ≤ ·) X) (Y) : G (⨆ i, X i) Y = ⨆ i, G (X i) Y := by
  cases isEmpty_or_nonempty ι
  · simp [iSup_of_empty]
  refine le_antisymm (G.le_of_fg fun Z l g => ?_) (iSup_le fun i => G.mono_left (le_iSup X i))
  obtain ⟨s, h⟩ := ((fg_iff_compact Z).1 g).exists_finset_of_le_iSup X l
  obtain ⟨i, k⟩ := d.finset_le s
  exact le_iSup_of_le i (G.mono_left (h.trans (iSup₂_le k)))

theorem iSup_le_tsum (X : ι → Submodule Λ M) (Y) : G (⨆ i, X i) Y ≤ ∑' i, G (X i) Y := G.le_of_fg fun Z l g => by
  obtain ⟨s, h⟩ := ((fg_iff_compact Z).1 g).exists_finset_of_le_iSup X l
  exact (G.mono_left (s.sup_eq_iSup X ▸ h)).trans ((G.finsetSup_le ..).trans (ENNReal.sum_le_tsum _))

@[simp] theorem iSup_eq_zero {ι : Sort*} {X : ι → Submodule Λ M} : G (⨆ i, X i) Y = 0 ↔ ∀ i, G (X i) Y = 0 :=
  ⟨fun h i => le_zero_iff.1 (h ▸ G.mono_left (le_iSup X i)), fun h => by simpa [h, iSup_plift_down] using G.iSup_le_tsum (fun i : PLift ι => X i.down) Y⟩

theorem span_eq_zero {s : Set M} : G (span Λ s) Y = 0 ↔ ∀ x ∈ s, G (Λ ∙ x) Y = 0 := by rw [span_eq_iSup_of_singleton_spans]; simp

theorem exists_fg_of_lt (h : r < G X Y) : ∃ Z ≤ X, Z.FG ∧ r < G Z Y := by
  contrapose! h; exact G.le_of_fg h

theorem exists_fg_near (fin : G X Y ≠ ∞) {ε : ℝ≥0∞} (p : ε ≠ 0) : ∃ Z ≤ X, Z.FG ∧ G X (Z ⊔ Y) < ε := by
  obtain z | z := eq_or_ne (G X Y) 0
  · exact ⟨⊥, bot_le, fg_bot, by simpa [z, pos_iff_ne_zero]⟩
  obtain ⟨Z, l, g, h⟩ := G.exists_fg_of_lt (ENNReal.sub_lt_self fin z p)
  refine ⟨Z, l, g, not_le.1 fun k => h.not_ge (ENNReal.le_sub_of_add_le_right ?_ ?_)⟩
  · exact ne_top_of_le_ne_top fin (k.trans (G.anti_right le_sup_right))
  · grw [k, ← G.sup_left, sup_eq_right.2 l]

theorem iSup_right {Y : ι → Submodule Λ M} (d : Directed (· ≤ ·) Y) {i} (fin : G X (Y i) ≠ ∞) : G X (⨆ i, Y i) = ⨅ i, G X (Y i) := by
  refine le_antisymm (le_iInf fun i => G.anti_right (le_iSup Y i)) (ENNReal.le_of_forall_pos_le_add fun ε p _ => ?_)
  obtain ⟨Z, l, g, h⟩ := G.exists_fg_near (X := X ⊓ ⨆ i, Y i) (ne_top_of_le_ne_top fin (G.mono_left inf_le_left)) (ε := ε) (by simpa using p.ne')
  obtain ⟨s, m⟩ := ((fg_iff_compact Z).1 g).exists_finset_of_le_iSup Y (l.trans inf_le_right)
  have : Nonempty ι := ⟨i⟩
  classical obtain ⟨j, k⟩ := d.finset_le (insert i s)
  refine iInf_le_of_le j ((G.triangle _ (X ⊓ ⨆ i, Y i) _).trans ?_)
  grw [self_inf, ← h]; gcongr
  exact sup_le (m.trans (iSup₂_le fun a m => k a (by simp [m]))) (k i (by simp))

def Closed (Y : Submodule Λ M) : Prop := ∀ ⦃X⦄, G X Y = 0 → X ≤ Y

def closure (Y : Submodule Λ M) : Submodule Λ M := ⨆ (X) (_ : G X Y = 0), X

@[simp] theorem closure_self (Y : Submodule Λ M) : G (G.closure Y) Y = 0 := by simp [closure]

theorem le_closure_iff : X ≤ G.closure Y ↔ G X Y = 0 :=
  ⟨fun h => by simpa using G.mono_left h (Y := Y), fun h => le_iSup₂_of_le X h le_rfl⟩

theorem le_closure (Y : Submodule Λ M) : Y ≤ G.closure Y := G.le_closure_iff.2 (G.self Y)

@[simp] theorem closure_left (X Y : Submodule Λ M) : G (G.closure X) Y = G X Y :=
  le_antisymm (by simpa using G.triangle (G.closure X) X Y) (G.mono_left (G.le_closure X))

@[simp] theorem closure_right (X Y : Submodule Λ M) : G X (G.closure Y) = G X Y :=
  le_antisymm (G.anti_right (G.le_closure Y)) (by simpa using G.triangle X (G.closure Y) Y)

@[gcongr] theorem closure_mono (h : X ≤ Y) : G.closure X ≤ G.closure Y := by simpa [le_closure_iff] using G.eq_zero h
@[simp] theorem closed_closure (Y : Submodule Λ M) : G.Closed (G.closure Y) := fun X => by simp [le_closure_iff]
@[simp] theorem closed_top : G.Closed (⊤ : Submodule Λ M) := fun _ _ => le_top

theorem closure_comap (Y : Submodule Λ N) : G.closure (Y.comap f) = (G.closure Y).comap f :=
  eq_of_forall_le_iff fun X => by rw [← map_le_iff_le_comap, le_closure_iff, le_closure_iff, G.map_left]

theorem inf_eq_zero : G X (Y ⊓ Y') = 0 ↔ G X Y = 0 ∧ G X Y' = 0 :=
  ⟨fun h => ⟨le_zero_iff.1 (h ▸ G.anti_right inf_le_left), le_zero_iff.1 (h ▸ G.anti_right inf_le_right)⟩,
    fun h => by simpa [h] using G.inf_le_add X Y Y'⟩

theorem closure_inf (X Y : Submodule Λ M) : G.closure (X ⊓ Y) = G.closure X ⊓ G.closure Y :=
  eq_of_forall_le_iff fun Z => by simp [le_closure_iff, inf_eq_zero]

theorem zero_trans (h : G X Y = 0) (k : G Y Z = 0) : G X Z = 0 := by simpa [h, k] using G.triangle X Y Z

variable {G}

namespace Closed

theorem eq_zero_iff (c : G.Closed Y) : G X Y = 0 ↔ X ≤ Y := ⟨(c ·), G.eq_zero⟩
theorem closure_eq (c : G.Closed Y) : G.closure Y = Y := (c (by simp)).antisymm (G.le_closure Y)
theorem inf (c : G.Closed X) (d : G.Closed Y) : G.Closed (X ⊓ Y) := fun _ h => le_inf (c (G.inf_eq_zero.1 h).1) (d (G.inf_eq_zero.1 h).2)
theorem comap {Y : Submodule Λ N} (c : G.Closed Y) (f : M →ₗ[Λ] N) : G.Closed (Y.comap f) := fun _ h => map_le_iff_le_comap.1 (c (by rwa [G.map_left]))

theorem iInf {ι : Sort*} {Y : ι → Submodule Λ M} (c : ∀ i, G.Closed (Y i)) : G.Closed (⨅ i, Y i) :=
  fun _ h => le_iInf fun i => c i (le_zero_iff.1 (h ▸ G.anti_right (iInf_le Y i)))

theorem eq_of_le (c : G.Closed Y) (l : Y ≤ X) (k : Z ≤ Y) (h : G X Z ≤ G Y Z) (fin : G Y Z ≠ ∞) : Y = X :=
  l.antisymm <| c <| by rw [← G.add_of_le l k] at h; exact le_zero_iff.1 ((ENNReal.add_le_add_iff_right fin).1 (by simpa using h))

theorem eq_of_le' (c : G.Closed Y) (l : Y ≤ X) (k : X ≤ Z) (h : G Z Y ≤ G Z X) (fin : G Z X ≠ ∞) : Y = X :=
  l.antisymm <| c <| by rw [← G.add_of_le k l] at h; exact le_zero_iff.1 ((ENNReal.add_le_add_iff_left fin).1 (by simpa using h))

end Closed
end QuaternionForms.Gauge

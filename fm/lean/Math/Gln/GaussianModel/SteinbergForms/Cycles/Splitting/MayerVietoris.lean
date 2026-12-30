import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.KoszulProducts

noncomputable section
namespace SteinbergForms.Cycle.Split
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset

variable {Ω : Lin} {J C : Type} [Fintype J] [LinearOrder J] [DecidableEq C] (col : J → C) (A B : Finset J → Ω.Sub Unit) {ε : ℝ} {I K : Finset C} {a : C}
  {k N : ℕ} {v : Finset J → Ω.M}
set_option linter.unusedSectionVars false

def nil (I : Finset C) (k : ℕ) : Ω.Sub (Finset J) := Cube.sum fun s => if #s = k ∧ s.image col ⊆ I then B s else ⊤

def high (K : Finset C) : Ω.Sub (Finset J) := Cube.sum fun s => if K ⊆ s.image col then A s else ⊥

def closed (I : Finset C) : Ω.Sub Unit := A ∅ ⊓ ({j | col j ∈ I} : Finset J).inf fun j => B {j}

variable {col A B}

theorem mem_nil : v ∈ nil col B I k ↔ ∀ s, #s = k → s.image col ⊆ I → (fun _ => v s) ∈ B s :=
  Cube.mem_sum.trans (forall_congr' fun s => by split_ifs <;> simp_all)

theorem mem_high : v ∈ high col A K ↔ ∀ s, (fun _ => v s) ∈ A s ∧ (¬K ⊆ s.image col → v s = 0) :=
  Cube.mem_sum.trans (forall_congr' fun s => by split_ifs with h <;> simp +contextual [h, funext_iff])

theorem nil_anti (l : K ⊆ I) (h : v ∈ nil col B I k) : v ∈ nil col B K k := mem_nil.2 fun s e m => mem_nil.1 h s e (m.trans l)

theorem high_insert (h : v ∈ high col A (insert a K)) : v ∈ high col A K :=
  mem_high.2 fun s => (mem_high.1 h s).imp_right fun h n => h (by simp [insert_subset_iff, n])

theorem high_nil (h : v ∈ high col A (insert a K)) : v ∈ nil col B (I.erase a) k :=
  mem_nil.2 fun s _ l => by simp [(mem_high.1 h s).2 fun m => by simpa using l (m (mem_insert_self ..))]

theorem mask_high (h : v ∈ high col A K) : (mask (a ∈ image col ·)).app v ∈ high col A (insert a K) := mem_high.2 fun s => by
  rw [mask_app]; split_ifs with e
  exacts [(mem_high.1 h s).imp_right fun h n => h fun l => n (insert_subset e l), by simp]

theorem mask_nil (h : v ∈ nil col B (I.erase a) k) : v - (mask (a ∈ image col ·)).app v ∈ nil col B I k := mem_nil.2 fun s e l => by
  rw [Pi.sub_apply, mask_app]; split_ifs with n
  exacts [by simp, by simpa using mem_nil.1 h s e (subset_erase.2 ⟨l, n⟩)]

theorem d_nil (b : Monotone B) (h : v ∈ nil col B I k) : (cube J).d.app v ∈ nil col B I (k + 1) := mem_nil.2 fun s e l =>
  Along.apply_mem cube_along' fun _ ⟨c, m, q⟩ => q ▸ b (erase_subset ..) (mem_nil.1 h _ (by simp [m, e]) ((image_subset_image (erase_subset ..)).trans l))

theorem d_high (m : Monotone A) : v ∈ high col A K → (cube J).d.app v ∈ high col A K := (isSub_cube fun s t l => by
  by_cases h : K ⊆ s.image col; exacts [by simpa [h, h.trans (image_subset_image l)] using m l, by simp [h]]).d

variable [Tensor Ω] [Complete Ω] [IsRich Ω] (ma : Monotone A) (mb : Monotone B)
  (h : ∀ I, ∀ k < N, Nearly ε fun v => v ∈ Cube.sum A → (cube J).d.app v ∈ nil col B I (k + 2) → ∃ u ∈ Cube.sum A, v - (cube J).d.app u ∈ nil col B I (k + 1))
include ma mb h

theorem high_exact (K I) (l : #K ≤ k) (n : k < N) : Nearly (2 ^ #K * ε) fun v =>
    v ∈ high col A K → (cube J).d.app v ∈ nil col B I (k + 2) → ∃ u ∈ high col A K, v - (cube J).d.app u ∈ nil col B I (k + 1) := by
  induction K using Finset.induction generalizing I k with
  | empty => simpa [high] using h I k n
  | insert a K new ih =>
    rw [card_insert_of_notMem new] at l ⊢
    obtain _ | k := k; · omega
    refine (((ih I (by omega) n).and ((ih (k := k) (I.erase a) (by omega) (by omega)).lift (.ofMat (cube J).d) (high col A K) (nil col B I (k + 2)))).le
      (le_of_eq (by ring))).mono fun v ⟨p, q⟩ x y => ?_
    obtain ⟨u, i, j⟩ := p (high_insert x) y
    obtain ⟨u, i, j, q⟩ := q u i j
    obtain ⟨w, b, c⟩ := q i (by simpa using sub_mem (high_nil x) (nil_anti (erase_subset a I) j))
    exact ⟨_, mask_high (sub_mem i (d_high ma b)), by simpa using add_mem j (d_nil mb (mask_nil c))⟩

theorem exists_connecting (K) (l : #K ≤ N) (e : 0 ≤ ε) : ∃ D : Ω.Map Unit (Finset J), (∀ v ∈ A ∅, D v ∈ high col A K) ∧
    (∀ I, ∀ v ∈ closed col A B (I \ K), (cube J).d.app (D v) ∈ nil col B I (#K + 1)) ∧
    (∀ I, Nearly (2 ^ #K * ε) fun w => w ∈ high col A K → (cube J).d.app w ∈ nil col B I (#K + 1) → ∃ z ∈ closed col A B (I \ K), w - D z ∈ nil col B I #K) ∧
    Nearly (2 ^ #K * ε) fun v => v ∈ A ∅ → D v ∈ nil col B K #K → v ∈ B ∅ ⊔ K.sup fun a => closed col A B {a} := by
  induction K using Finset.induction with
  | empty =>
    have one (v : Finset J → Ω.M) (j) : (cube J).d.app v {j} = v ∅ := by simp [cube, cube_app, filter_singleton]
    refine ⟨.ofMat (.pull fun _ => ()), fun v a => mem_high.2 fun s => by simpa using ma (empty_subset s) a, fun I v a => mem_nil.2 fun s c l => ?_,
      fun I => .of_forall (fun w a b => ⟨fun _ => w ∅, ⟨(mem_high.1 a ∅).1, mem_finsetInf.2 fun j m => ?_⟩, by simp [mem_nil]⟩) (by simpa),
      .of_forall (by simp [mem_nil]) (by simpa)⟩
    · obtain ⟨j, rfl⟩ := card_eq_one.1 c
      simpa [one] using mem_finsetInf.1 a.2 j (by simpa using l)
    · simpa [one] using mem_nil.1 b {j} rfl (by simpa using m)
  | insert a K new ih =>
    rw [card_insert_of_notMem new] at l ⊢
    obtain ⟨D, hi, cyc, onto, inj⟩ := ih (by omega)
    have eq (I : Finset C) : I \ insert a K = I.erase a \ K := by grind
    simp only [eq, show 2 ^ (#K + 1) * ε = 2 ^ #K * ε + 2 ^ #K * ε by ring]
    refine ⟨.comp (.ofMat (mask (a ∈ image col ·))) (.comp (.ofMat (cube J).d) D), fun v x => mask_high (d_high ma (hi v x)),
      fun I v x => by simpa using d_nil mb (mask_nil (cyc _ v x)),
      fun I => ((high_exact ma mb h K I le_rfl l).and ((onto (I.erase a)).lift (.ofMat (cube J).d) (high col A K) (nil col B I (#K + 1)))).mono fun w ⟨p, q⟩ x y => ?_, ?_⟩
    · obtain ⟨u, i, j⟩ := p (high_insert x) y
      obtain ⟨u, i, j, q⟩ := q u i j
      obtain ⟨z, b, c⟩ := q i (by simpa using sub_mem (high_nil x) (nil_anti (erase_subset a I) j))
      have : u - D z ∈ nil col B I #K := mem_nil.2 fun s e l => by
        by_cases m : K ⊆ s.image col
        · exact mem_nil.1 c s e (subset_erase.2 ⟨l, eq_of_subset_of_card_le m (e ▸ card_image_le) ▸ new⟩)
        · simp only [(mem_high.1 (sub_mem i (hi z b.1)) s).2 m, fun_zero_mem]
      exact ⟨z, b, by simpa using add_mem (add_mem j (d_nil mb this)) (mask_nil (cyc _ z b))⟩
    obtain ⟨s, -, x, -, y⟩ := roomy_top.exists_section (f := D) (A := closed col A B {a}) (B := nil col B K #K) trivial trivial trivial
    refine (((onto (insert a K)).comp D).and (inj.comp (1 - s.comp D))).mono fun v ⟨p, q⟩ i j => ?_
    obtain ⟨z, b, c⟩ := p (hi v i) (by simpa using add_mem (mask_nil (a := a) (cyc _ v (by simpa [closed, new]))) j)
    rw [show insert a K \ K = {a} by grind] at b
    have := q (sub_mem i (x _).1) (by simpa using y _ (mem_sup_iff.2 ⟨_, Lin.Map.mem_image.2 ⟨z, b, rfl⟩, nil_anti (subset_insert ..) c⟩))
    rw [sup_insert, sup_left_comm, sup_comm]; exact mem_sup_iff.2 ⟨_, x _, this⟩

theorem quotRank_sup_closed_le [Fintype C] (n : Fintype.card C = N) (e : 0 ≤ ε) {δ} (pos : 0 ≤ δ) (top : ∀ s, #s = N → exc (A s) (B s) ≤ δ) :
    exc (A ∅) (B ∅ ⊔ univ.sup fun a => closed col A B {a}) ≤ 2 ^ N * ε + 2 ^ Fintype.card J * δ := by
  subst n
  obtain ⟨D, hi, -, -, inj⟩ := exists_connecting ma mb h univ le_rfl e
  have : exc (Cube.sum A) (nil col B univ (Fintype.card C)) ≤ 2 ^ Fintype.card J * δ :=
    excess_sum_le.trans ((sum_le_card_nsmul _ _ δ fun s _ => by split_ifs with k; exacts [top s k.1, (excess_eq_zero₂.2 le_top).trans_le pos]).trans (by simp))
  exact (inj.and ((nearly this).comp D)).excess_le_of_nearly fun v a ⟨p, q⟩ => p a (q (Cube.mem_sum.2 fun s => (mem_high.1 (hi v a) s).1))

end SteinbergForms.Cycle.Split

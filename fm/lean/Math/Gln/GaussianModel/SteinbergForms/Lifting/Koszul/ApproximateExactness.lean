import Gln.GaussianModel.SteinbergForms.Lifting.Koszul.NearlyRegularSequences
import Mathlib.Algebra.Order.Sub.Prod

universe u v u₁ v₁

noncomputable section

namespace SteinbergForms.Lifting
open CategoryTheory Limits RamanujanBound Finset Degrees Grid Koszul

variable {κ : Type} [Fintype κ] [DecidableEq κ] {n r m : ℕ}

@[elab_as_elim] theorem degree_induction {p : (κ → ℕ) → Prop} (d) (zero : p 0) (step : ∀ d k, p d → p (d + Pi.single k 1)) : p d := by
  have (e : κ → Fin 1 → ℕ) : p (deg e) := Grid.induction e (by simpa) fun _ k _ h => by simpa using step _ k h
  exact this fun k _ => d k

omit [Fintype κ] [DecidableEq κ] in
theorem exists_pure {e : κ → Fin n → ℕ} (h : ∀ k, n * m < deg e k) : ∃ (i : κ → Fin n) (f : κ → Fin n → ℕ), e = f + fun k => Pi.single (i k) m := by
  choose i _ l using fun k => exists_lt_of_sum_lt (s := univ) (f := fun _ => m) (g := e k) (by simpa [deg_apply] using h k)
  exact ⟨i, e - fun k => Pi.single (i k) m, by ext k j; by_cases z : j = i k <;> simp [z, (l k).le]⟩

theorem prev_comp {C : Type*} [Category* C] [Preadditive C] {X : ℕ → C} {d : ∀ j, X j ⟶ X (j + 1)} (z : ∀ j, d j ≫ d (j + 1) = 0) :
    ∀ j, prev d j ≫ d j = 0
  | 0 => zero_comp
  | j + 1 => z j

section
variable {B J : Type} [Ring B] [Algebra ℚ B] {A : Degrees B J} {C : Type*} [Category* C] [Abelian C] [SemiLength C]

omit [SemiLength C] in
theorem desc_comp_π {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (z : f ≫ g = 0) : cokernel.desc f g z ≫ cokernel.π g = 0 := by ext; simp

theorem Degrees.Mod.shortError_prev {P : ℕ → A.Mod C} {d : ∀ j, P j ⟶ P (j + 1)} (z : ∀ j, d j ≫ d (j + 1) = 0) (j a) :
    shortError ((cokernel.desc _ _ (prev_comp z j)).app a) ((cokernel.π (d j)).app a) = gap (fun j => (d j).app a) j ∧
      len ((kernel (cokernel.desc _ _ (prev_comp z j))).obj a) = gap (fun j => (d j).app a) j := by
  rw [shortError, len_kernel, ← rank_epi_comp ((cokernel.π (prev d j)).app a), ← comp_app, cokernel.π_desc, rank_of_epi ((cokernel.π (d j)).app a)]
  simp only [len_cokernel]
  cases j <;> simp only [gap, prev, zero_app, rank_zero] <;> constructor <;> ring

end

namespace Nets
variable {A : ℕ → Nets κ n} {C : ℕ → Type u} [∀ i, Category.{v} (C i)] [∀ i, Abelian (C i)] [∀ i, SemiLength (C i)] {e : ℕ → ℝ}

theorem Regular.torsion {N : ∀ i, (A i).Mod (C i)} (h : Regular e N) {a} {X : ∀ i, C i} (f : ∀ i, X i ⟶ (N i).obj a)
    (z : ∀ i t, f i ≫ (N i).act a (a + fun _ => m) ((A i).grid.pure m t) = 0) : Tiny e fun i => rank (f i) := by
  suffices ∀ d, (∀ t, deg t = d → Tiny e fun i => rank (f i ≫ (N i).act a (a + d) ((A i).grid.mono t))) → Tiny e fun i => rank (f i) by
    refine this (fun _ => n * m + 1) fun t p => Tiny.zero.congr fun i => ?_
    obtain ⟨t, s, rfl⟩ := exists_pure (m := m) (e := t) (by simp [p])
    have w : _ ∈ (A i).hom (a + fun _ => m) (a + fun _ => n * m + 1) := (A i).grid.shift ((A i).grid.mono_mem a s) (by
      rw [← p, map_add, add_comm]; ext; simp [deg_apply])
    rw [mono_add, ← Grid.pure, (N i).act_mul w ((A i).grid.pure_mem a m t), reassoc_of% z i t, zero_comp, rank_zero]
  intro d
  induction d using degree_induction with
  | zero => exact fun p => (p 0 (map_zero _)).congr fun i => by rw [_root_.add_zero]; simp
  | step d k ih =>
    refine fun p => ih fun t q => .of_le ((Tiny.sum (S := univ) fun j _ => p (Pi.single k (Pi.single j 1) + t) (by simp [q, add_comm])).add (h (a + d) k))
      (by simp) fun i => ?_
    have w : (A i).grid.mono t ∈ (A i).hom a (a + d + Pi.single k 0) := by simpa [q] using (A i).grid.mono_mem a t
    have := (N i).rank_le_sum ((A i).isChain (a + d) k) (f i ≫ (N i).act _ _ ((A i).grid.mono t))
    simp only [Category.assoc, fun j => ((N i).act_mul (((A i).isChain (a + d) k).mem j j.pos) w).symm] at this
    rw [Pi.single_zero, _root_.add_zero, add_assoc a d] at this
    simpa [mono_add] using this

theorem Regular.exact {P : ∀ i, ℕ → (A i).Mod (C i)} {d : ∀ i j, P i j ⟶ P i (j + 1)} (z : ∀ i j, d i j ≫ d i (j + 1) = 0) (h : ∀ j, Regular e (P · j))
    (k : ∀ i j a t, ∃ (p : _ ⟶ (P i j).obj (a + fun _ => m)) (q : (P i j).obj a ⟶ _),
      (P i j).act a _ ((A i).grid.pure m t) = (d i j).app a ≫ p + q ≫ (prev (d i) j).app (a + fun _ => m)) (j a) :
    Tiny e fun i => gap (fun j => (d i j).app a) j := by
  have (j) (r : Regular e fun i => cokernel (prev (d i) j)) (a) : Tiny e fun i => gap (fun j => (d i j).app a) j := by
    refine (r.torsion (m := m) (fun i => (kernel.ι (cokernel.desc _ _ (prev_comp (z i) j))).app a) fun i t => ?_).congr
      fun i => by rw [rank_of_mono, (Mod.shortError_prev (z i) j a).2]
    obtain ⟨p, q, k⟩ := k i j a t
    suffices (cokernel (prev (d i) j)).act a _ ((A i).grid.pure m t) = (cokernel.desc _ _ (prev_comp (z i) j)).app a ≫ p ≫ (cokernel.π (prev (d i) j)).app _ by
      rw [this, ← Category.assoc, ← Mod.comp_app, kernel.condition]; simp
    rw [← cancel_epi ((cokernel.π (prev (d i) j)).app a), ← Mod.Hom.comm _ ((A i).grid.pure_mem a m t), ← Category.assoc, ← Mod.comp_app, cokernel.π_desc]
    simp [k, ← Mod.comp_app]
  refine this j ?_ a
  induction j with
  | zero =>
    exact (nearShort fun i => Mod.isShort_kernel (cokernel.π (prev (d i) 0))).right (Null.regular fun a => Tiny.zero.congr fun i => by
      rw [Mod.len_kernel, rank_of_epi, Mod.len_cokernel]; simp [prev]) (h 0)
  | succ j r =>
    exact NearShort.right (u := fun i => cokernel.desc _ _ (prev_comp (z i) j)) (v := fun i => cokernel.π (d i j))
      ⟨fun i => desc_comp_π (prev_comp (z i) j), fun a => (this j r a).congr fun i => (Mod.shortError_prev (z i) j a).1⟩ r (h _)

end Nets

namespace Degrees.Grid

section
variable {B J : Type} [Ring B] [Algebra ℚ B] {A : Degrees B J} (g : A.Grid κ n) {C : Type*} [Category* C] [Abelian C] (N : A.Mod C)
open Submodule

abbrev nets : Nets κ n where
  B := B
  sec d := span ℚ (g.mono '' {e | deg e = d})
  one_mem := subset_span ⟨0, map_zero deg, g.mono_zero⟩
  mul_mem p q := span_mono (by rintro _ ⟨_, ⟨e, rfl, rfl⟩, _, ⟨f, rfl, rfl⟩, rfl⟩; exact ⟨e + f, map_add deg e f, g.mono_add e f⟩)
    ((span_mul_span ..).le (mul_mem_mul p q))
  x := g.x
  x_mem k i := subset_span ⟨Pi.single k (Pi.single i 1), by simp⟩
  x_comm := g.x_comm
  generates {a} k _ := span_le (p := linearCombinations₂ _ _) |>.2 <| by
      rintro _ ⟨e, h : _ = _, rfl⟩
      obtain ⟨i, -, p⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, e k i ≠ 0 by simp [← deg_apply, h])
      obtain ⟨f, rfl⟩ : ∃ f : κ → Fin n → ℕ, e = Pi.single k (Pi.single i 1) + f := ⟨e - Pi.single k (Pi.single i 1), by
        ext l j; by_cases u : l = k <;> by_cases v : j = i <;> simp [u, v]; omega⟩
      refine ⟨Pi.single i (g.mono f), fun j => ?_, by simp [Pi.single_apply, mono_add]⟩
      rw [Pi.single_apply]; split_ifs
      exacts [subset_span ⟨f, by simpa [add_comm a] using h, rfl⟩, zero_mem _]

theorem nets_hom (a) {d e s} (w : s ∈ g.nets.hom d e) : s ∈ A.hom (g.add a d) (g.add a e) ∧ ∀ t, Commute s t := by
  obtain rfl | ⟨f, rfl, h⟩ := Forms.hom_cases w; · simp
  refine ⟨span_le.2 ?_ h, fun t => Commute.span_left ?_ _ h⟩ <;> rintro _ ⟨e, rfl, rfl⟩
  exacts [g.shift (g.mono_mem a e) rfl, g.mono_comm e t]

variable {a : ℕ → J} {y : Fin r → B}

abbrev term (r j : ℕ) (a : J) : g.nets.Mod C := (N.comap _ (.id B) (g.add a) fun h => (g.nets_hom a h).1).map (copies C (Face r j))

abbrev termDiff (h : A.IsChain a y) (j) : g.term N r j (a j) ⟶ g.term N r (j + 1) (a (j + 1)) where
  app d := N.diff (fun j => g.add (a j) d) y j
  comm m := by
    obtain l | l := le_or_gt r j; · exact (isZero_face (by omega) _).eq_of_tgt ..
    exact (up_comm (fun k => N.act_comm ((g.nets_hom (a j) m).2 _).symm (g.hom_le _ (h.mem k l)) (g.nets_hom _ m).1 (g.nets_hom _ m).1
      (g.hom_le _ (h.mem k l))) j).symm

omit [Fintype κ] in
theorem isChain_add (h : A.IsChain a y) (d) : A.IsChain (fun j => g.add (a j) d) y := ⟨fun k l => g.hom_le d (h.mem k l), h.comm⟩

theorem termDiff_zero (h : A.IsChain a y) (j) : g.termDiff N h j ≫ g.termDiff N h (j + 1) = 0 := Mod.hom_ext fun d => N.diff_diff (g.isChain_add h d) j

theorem gap_term [SemiLength C] (h : A.IsChain a y) (j) : gap (N.diff a y) j = gap (X := fun j => (g.term N r j (a j)).obj 0) (fun j => (g.termDiff N h j).app 0) j :=
  congrArg (fun a => gap (N.diff a y) j) (funext fun j => (g.add_zero (a j)).symm)

theorem defect_term [SemiLength C] (W j a) : g.nets.defect W (g.term N r j a) = r.choose j * g.defect W N a :=
  (g.nets.defect_map W _ (copies C (Face r j))).trans (congrArg (· * g.defect W N a) (by simp))

theorem exists_homotopy (h : g.IsNet m a y) (j d t) : ∃ p q, (g.term N r j (a j)).act d (d + fun _ => m) (g.pure m t) =
    (g.termDiff N h.1 j).app d ≫ p + q ≫ (prev (X := fun j => g.term N r j (a j)) (g.termDiff N h.1) j).app _ := by
  obtain ⟨c, e, o, w⟩ := h.generates t
  have p {j} (l : j < r) (k) := g.shift (e := d) (w k j l) rfl
  have q {j} (l : j < r) (d k) := g.hom_le d (h.mem k l)
  let s (j k) := N.act (g.add (a (j + 1)) d) (g.add (a j) (d + fun _ => m)) (c k)
  let x (d j k) := N.act (g.add (a j) d) (g.add (a (j + 1)) d) (y k)
  obtain _ | j := j
  · refine ⟨down (s 0) 0, 0, ?_⟩
    rw [zero_comp, _root_.add_zero]
    refine .trans (congrArg (biproduct.map fun _ => ·) ?_) (up_down_zero ..).symm
    simp only [e, RingHom.id_apply, ← (o _ _).eq]
    exact (N.act_sum _ fun k => A.mul_mem (p k.pos k) (q k.pos d k)).trans (sum_congr rfl fun k _ => N.act_mul (p k.pos k) (q k.pos d k))
  obtain l | l := le_or_gt r j; · exact ⟨0, 0, (isZero_face (by omega) _).eq_of_tgt ..⟩
  have key {Y} (u : Fin r → (_ ⟶ Y)) (v : Fin r → (Y ⟶ _)) (z : ∀ i k, u i ≫ v k = s j k ≫ x _ j i) :
      (g.term N r (j + 1) (a (j + 1))).act d _ (g.pure m t) = up u (j + 1) ≫ down v (j + 1) + down (s j) j ≫ up (x _ j) j := by
    refine .trans (congrArg (biproduct.map fun _ => ·) ?_) (up_down 0 (by simpa) j).symm
    simp only [e, RingHom.id_apply, smul_zero, _root_.add_zero]
    exact (N.act_sum _ fun k => A.mul_mem (q l _ k) (p l k)).trans (sum_congr rfl fun k _ => N.act_mul (q l _ k) (p l k))
  obtain l' | l' := le_or_gt r (j + 1)
  · refine ⟨0, down (s j) j, (key (fun i => biproduct.lift fun k => s j k ≫ x _ j i) (biproduct.π _) (by simp)).trans (congrArg (· + _) ?_)⟩
    rw [(isZero_face (by omega) _).eq_zero_of_src (down ..), comp_zero, comp_zero]
  · exact ⟨_, _, key (x d (j + 1)) (s (j + 1)) fun i k => N.act_comm (o k i).symm (q l' _ i) (p l' k) (p l k) (q l _ i)⟩

end

theorem homology_le (κ : Type) [Fintype κ] [DecidableEq κ] (n r m : ℕ) : ∃ W : ℕ, ∀ {B J : Type} [Ring B] [Algebra ℚ B] {A : Degrees B J} (g : A.Grid κ n)
    {C : Type u} [Category.{v} C] [Abelian C] [SemiLength C] (N : A.Mod C) {a : ℕ → J} {y : Fin r → B}, g.IsNet m a y →
      N.homology a y ≤ W * ∑ j ∈ range (r + 1), g.defect W N (a j) := by
  by_contra! h
  choose B J _ _ A g C _ _ _ N a y h l using h
  obtain ⟨p, q⟩ := Tiny.of_lt (d := fun i W => ∑ j ∈ range (r + 1), (g i).defect W (N i) (a i j))
    (fun _ _ => sum_nonneg fun _ _ => defect_nonneg ..) (fun _ _ _ l => sum_le_sum fun _ _ => defect_mono _ _ _ l) l
  have k (j) : Nets.Regular (fun i => (N i).homology (a i) (y i)) fun i => (g i).term (N i) r j (a i j) := Nets.regular_iff.2 fun W => by
    refine .congr ?_ fun i => (g i).defect_term (N i) W j (a i j)
    obtain l | l := lt_or_ge r j; · simpa [Nat.choose_eq_zero_of_lt l] using Tiny.zero
    exact .mul ((p W).of_le (fun _ => defect_nonneg ..) fun i => single_le_sum (fun j _ => (g i).defect_nonneg W (N i) (a i j)) (mem_range_succ_iff.2 l)) _
  have := Nets.Regular.exact (m := m) (P := fun i j => (g i).term (N i) r j (a i j)) (fun i => (g i).termDiff_zero (N i) (h i).1) k
    fun i => (g i).exists_homotopy (N i) (h i)
  exact q (.congr (.sum fun j _ => (this j 0).congr fun i => (g i).gap_term (N i) (h i).1 j) fun i => (N i).homology_eq (a i) (y i))

end SteinbergForms.Lifting.Degrees.Grid

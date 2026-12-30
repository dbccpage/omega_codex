import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.CocycleNumber

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Function Finset

variable [Datum] {ι J : Type} {r : ℕ}

variable (ι) in
abbrev Quadric : Type := (ι → G) → Corner ι → Pt ι → Pt ι → ℝ

variable (ι) in
abbrev Link : Type := (ι → G) → Corner ι → Corner ι → Pt ι → Pt ι → ℝ

def Link.d (A : Link ι) (g : ι → G) (u v w : Corner ι) (x y : Pt ι) : ℝ := A g v w x y - A g u w x y + A g u v x y

structure IsLink (A : Link ι) : Prop where
  admissible : Admissible fun g (s : (Corner ι × Corner ι) × Pt ι × Pt ι) => A g s.1.1 s.1.2 s.2.1 s.2.2
  affine (g v w y) : AffineOn (fun x => Together ![v, w] ![x, y]) (A g v w · y)
  anti (g) {u v w x y} : Together ![u, v, w] ![x, y] → A.d g u v w x y = -A.d g u v w y x

theorem IsLink.left {A : Link ι} (h : IsLink A) (g u v w y) : AffineOn (fun x => Together ![u, v, w] ![x, y]) (A.d g u v w · y) := by
  refine .add (.sub ?_ ?_) ?_ <;> exact (h.affine ..).mono fun _ t => t.mono (by simp [Fin.exists_fin_succ]) (by simp)

theorem IsLink.right {A : Link ι} (h : IsLink A) (g u v w x) : AffineOn (fun y => Together ![u, v, w] ![x, y]) (A.d g u v w x) :=
  ((h.left g u v w x).mul (-1)).congr fun _ t => ⟨t.mono (by simp) (by simp), by simp [h.anti g t]⟩

def cup (A : Fin r → Link ι) : Cochain ι (Fin r × Fin 2) (2 * r + 1) := fun g s =>
  ∏ i, (A i).d g (s.1 ⟨2 * i, by omega⟩) (s.1 ⟨2 * i + 1, by omega⟩) (s.1 ⟨2 * i + 2, by omega⟩) (s.2 (i, 0)) (s.2 (i, 1))

theorem isCochain_cup {A : Fin r → Link ι} (h : ∀ i, IsLink (A i)) : IsCochain (cup A) := by
  refine ⟨.prod _ fun i => ?_, fun g v x (i, t) => ?_⟩
  · have k (a b) := (h i).1.comp (fun s : (Fin (2 * r + 1) → Corner ι) × (Fin r × Fin 2 → Pt ι) => ((s.1 a, s.1 b), s.2 (i, 0), s.2 (i, 1))) fun _ _ => rfl
    exact ((k ..).sub (k ..)).add (k ..)
  have a (a b c) : AffineOn (fun y => Together v (update x (i, t) y)) fun y =>
      (A i).d g (v a) (v b) (v c) (update x (i, t) y (i, 0)) (update x (i, t) y (i, 1)) := by
    have m {x : _ × Fin 2 → Pt ι} (t : Together v x) : Together ![v a, v b, v c] ![x (i, 0), x (i, 1)] :=
      t.mono (by simp [Fin.forall_fin_succ]) (Fin.forall_fin_two.2 ⟨⟨_, rfl⟩, _, rfl⟩)
    fin_cases t
    · exact ((h i).left g (v a) (v b) (v c) (x (i, 1))).congr fun y t => by simpa using m t
    · exact ((h i).right g (v a) (v b) (v c) (x (i, 0))).congr fun y t => by simpa using m t
  refine ((a ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ⟨2 * i + 2, by omega⟩).mul
    (∏ j ∈ univ.erase i, (A j).d g (v ⟨2 * j, by omega⟩) (v ⟨2 * j + 1, by omega⟩) (v ⟨2 * j + 2, by omega⟩) (x (j, 0)) (x (j, 1)))).congr fun y t => ⟨t, ?_⟩
  rw [cup, ← prod_erase_mul _ _ (mem_univ i)]; congr 1; exact prod_congr rfl (by simp +contextual)

theorem cup_cocycle (c : Fin r → ℕ → ℕ → ℕ → ℝ) (h : ∀ i u v w t, c i v w t - c i u w t + c i u v t = c i u v w) :
    let f j n := if n < j then n else n + 1
    ∑ j ∈ range (2 * r + 1), (-1) ^ j * ∏ i, c i (f j (2 * i)) (f j (2 * i + 1)) (f j (2 * i + 2)) = ∏ i, c i (2 * i) (2 * i + 1) (2 * i + 2) := by
  intro f
  induction r with
  | zero => simp
  | succ r k =>
    have lo {j n} (l : n < j) : f j n = n := by simp [f, l]
    have hi {j n} (l : j ≤ n) : f j n = n + 1 := by simp [f, l]
    rw [show 2 * (r + 1) + 1 = 2 * r + 1 + 1 + 1 from rfl, sum_range_succ, sum_range_succ]
    simp only [Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last, ← mul_assoc]
    rw [sum_congr rfl fun j m => congrArg _ (show _ = c (.last r) (2 * r + 1) (2 * r + 2) (2 * r + 3) by rw [mem_range] at m; simp (disch := omega) only [hi]),
      ← sum_mul, k (c ·.castSucc) fun _ => h _]
    simp (disch := omega) only [lo, hi]
    rw [← h _ (2 * r) (2 * r + 1) (2 * r + 2) (2 * r + 3)]; simp [pow_succ]; ring

theorem isCocycle_cup (A : Fin r → Link ι) : IsCocycle (cup A) := fun g v x _ => by
  obtain ⟨w, rfl⟩ := Fin.val_injective.surjective_comp_right' (fun _ => v 0) v
  have e (j : Fin (2 * r + 1 + 1)) (k) : (j.succAbove k).1 = if k.1 < j then k.1 else k + 1 := by unfold Fin.succAbove; grind
  have := cup_cocycle (fun i a b c => (A i).d g (w a) (w b) (w c) (x (i, 0)) (x (i, 1))) (by intros; simp only [Link.d]; ring)
  simp only [sum_range] at this
  rw [delta, Fin.sum_univ_castSucc, Fin.succAbove_last]; simp only [cup, comp_apply, e, Fin.val_castSucc, this]; simp [pow_succ]

def slots (r : ℕ) : Fin (2 * r + 1) ≃ Option (Fin r × Fin 2) :=
  (finSuccEquiv _).trans (finProdFinEquiv.trans (finCongr (mul_comm ..))).symm.optionCongr

theorem slots_eq_some {j i t} : slots r j = some (i, t) ↔ j.1 = 2 * i + t + 1 := by
  rw [← Equiv.eq_symm_apply, Fin.ext_iff]; change j.1 = t + 2 * i + 1 ↔ _; omega

def Splits (p : Pt ι → Pt ι → Prop) (E : Pt ι → Pt ι → ℝ) : Prop := ∃ A A' : Pt ι → Pt ι → ℝ,
  (∀ y, AffineOn (p · y) (A · y)) ∧ (∀ x, AffineOn (p x) (A' x)) ∧ ∀ x y, p x y → E x y = A x y + A' x y

variable [Finite ι]

namespace Mesh

variable (M : Mesh ι)

def Joins (v w : Corner ι) (x y : Pt ι) : Prop := ∃ z, v.Sees z ∧ w.Sees z ∧ M.hat x z ≠ 0 ∧ M.hat y z ≠ 0

structure Compatible (F : Quadric ι) : Prop where
  admissible : Admissible fun g (s : Corner ι × Pt ι × Pt ι) => F g s.1 s.2.1 s.2.2
  splits (g v w) : Splits (M.Joins v w) fun x y => F g v x y - F g w x y

structure Links (Θ : Quadric ι) (A : Link ι) : Prop where
  isLink : IsLink A
  admissible : Admissible fun g (s : Corner ι × Pt ι × Pt ι) => Θ g s.1 s.2.1 s.2.2
  eq (g) {v w x y} : M.Joins v w x y → Θ g v x y - Θ g w x y = A g v w x y + A g v w y x

def IsHomologous (F F' : Quadric ι) : Prop :=
  ∃ V : (ι → G) → Pt ι × Pt ι → ℝ, Admissible V ∧ ∀ g v w, Splits (M.Joins v w) fun x y => F g v x y - F' g v x y - V g (x, y)

variable {M} {Θ : Quadric ι} {A : Link ι}

local macro "together" : term => `(fun _ ⟨z, a, b, c, d⟩ =>
  Mesh.together z (by simp [Fin.forall_fin_succ, a, b, Mesh.sees_lead c, Mesh.sees_lead d]) (Fin.forall_fin_two.2 ⟨by assumption, by assumption⟩))

theorem Links.compatible (h : M.Links Θ A) : M.Compatible Θ := ⟨h.admissible, fun g v w =>
  ⟨A g v w, swap (A g v w), fun _ => (h.1.affine ..).mono together, fun _ => (h.1.affine ..).mono together, fun _ _ => h.eq g⟩⟩

theorem compatible_d (h : IsLink A) : M.Compatible fun g v x y => A.d g v (lead x) (lead y) x y := by
  refine ⟨.add (.sub ?_ ?_) ?_, fun g v w => ⟨fun x y => A.d g v w (lead y) x y, fun x y => -1 * A.d g v w (lead x) x y,
    fun _ => (h.left ..).mono together, fun _ => ((h.right ..).mul _).mono together, fun _ _ _ => by simp only [Link.d]; ring⟩⟩
  · exact h.1.comp (fun s : Corner ι × Pt ι × Pt ι => ((lead s.2.1, lead s.2.2), s.2)) (by simp)
  · exact h.1.comp (fun s : Corner ι × Pt ι × Pt ι => ((s.1, lead s.2.2), s.2)) (by simp)
  · exact h.1.comp (fun s : Corner ι × Pt ι × Pt ι => ((s.1, lead s.2.1), s.2)) (by simp)

theorem Links.homologous (h : M.Links Θ A) : M.IsHomologous Θ fun g v x y => A.d g v (lead x) (lead y) x y :=
  ⟨_, (h.admissible.comp (fun s : Pt ι × Pt ι => (lead s.1, s)) (by simp)).sub (h.1.1.comp (fun s => ((lead s.1, lead s.2), s)) (by simp)), fun g v _ =>
    ⟨fun x y => A g v (lead y) x y, fun x y => A g v (lead x) y x, fun _ => (h.1.affine ..).mono together, fun _ => (h.1.affine ..).mono together,
      fun _ _ ⟨z, a, _, c⟩ => by simp only [Link.d]; linarith [h.eq g ⟨z, a, M.sees_lead c.1, c⟩]⟩⟩

end Mesh

def Ignores [DecidableEq J] (P : Kernel ι (J × Fin 2)) (j : J) : Prop := ∀ g v x t y, P g v (update x (j, t) y) = P g v x

namespace Current

variable [LinearOrder J] {M : Mesh ι} (B : Current (J × Fin 2) M) {P : Kernel ι (J × Fin 2)} {F F' : J → Quadric ι}

theorem splits {E : Link ι} (h : ∀ g v w, Splits (M.Joins v w) (E g v w)) {j b} (p : Ignores P j) (n : ∀ t, b ≠ some (j, t)) {K K' : Kernel ι _}
    (e : ∀ g v x, K g v x - K' g v x = P g v x * E g v (place v x b) (x (j, 0)) (x (j, 1))) : B.map K = B.map K' := by
  choose A A' l r h using h
  let T (A : Link ι) : Kernel ι (J × Fin 2) := fun g v x => P g v x * A g v (place v x b) (x (j, 0)) (x (j, 1))
  have k {v x} (s : M.Spans v x) : M.Joins v (place v x b) (x (j, 0)) (x (j, 1)) := s.sees.imp fun _ h => ⟨h.1 none, h.1 b, h.2 _, h.2 _⟩
  have a : B.map (T A) = 0 := B.affine (j, 0) fun g v x => ((l g v (place v x b) (x (j, 1))).mul (P g v x)).congr fun y s => by
    simpa [T, p g, place_update (n _)] using k s
  have a' : B.map (T A') = 0 := B.affine (j, 1) fun g v x => ((r g v (place v x b) (x (j, 0))).mul (P g v x)).congr fun y s => by
    simpa [T, p g, place_update (n _)] using k s
  rw [← sub_eq_zero, ← map_sub, B.congr (F' := T A + T A') fun g v x s => by simp [T, e, h g _ _ _ _ (k s), mul_add], map_add, a, a', add_zero]

theorem rebase (h : ∀ j, M.Compatible (F j)) (s : Finset J) (b : J → Option (J × Fin 2)) (p : ∀ j ∈ s, Ignores P j)
    (n : ∀ j, ∀ i ∈ s, j ≤ i → ∀ t, b j ≠ some (i, t)) : B.map (fun g v x => P g v x * ∏ j ∈ s, F j g v (x (j, 0)) (x (j, 1))) =
      B.map fun g v x => P g v x * ∏ j ∈ s, F j g (place v x (b j)) (x (j, 0)) (x (j, 1)) := by
  induction s using Finset.induction_on_max generalizing P with
  | empty => rfl
  | insert a s l k =>
    have m := mem_insert_self a s
    simp only [prod_insert fun m => (l a m).false, ← mul_assoc]
    rw [k (P := fun g v x => P g v x * F a g v (x (a, 0)) (x (a, 1))) (fun j m g v x t y => by simp [p j (by simp [m]) g, (l j m).ne'])
      fun j i m => n j i (by simp [m])]
    refine B.splits (h a).splits (P := fun g v x => P g v x * ∏ j ∈ s, F j g (place v x (b j)) (x (j, 0)) (x (j, 1))) (fun g v x t y => ?_)
      (n a a m le_rfl) fun _ _ _ => by ring
    exact congrArg₂ _ (p a m ..) (prod_congr rfl fun j k => by simp [place_update (n j a m (l j k).le t), (l j k).ne])

theorem homologous [Fintype J] (h : ∀ j, M.Compatible (F j)) (h' : ∀ j, M.Compatible (F' j)) (k : ∀ j, M.IsHomologous (F j) (F' j)) :
    B.map (fun g v x => ∏ j, F j g v (x (j, 0)) (x (j, 1))) = B.map fun g v x => ∏ j, F' j g v (x (j, 0)) (x (j, 1)) := by
  suffices ∀ s : Finset J, B.map (fun g v x => ∏ j, F j g v (x (j, 0)) (x (j, 1))) =
    B.map fun g v x => ∏ j, s.piecewise F' F j g v (x (j, 0)) (x (j, 1)) by simpa using this univ
  refine Finset.induction (by simp) fun a s n e => ?_
  obtain ⟨V, c, k⟩ := k a
  have d (j) : M.Compatible (s.piecewise F' F j) := piecewise_cases _ _ _ _ (h' j) (h j)
  have := B.rebase d (P := fun g _ x => V g (x (a, 0), x (a, 1))) (univ.erase a) (fun _ => some (a, 0))
    (fun j m _ => by simp [(ne_of_mem_erase m).symm]) fun _ j m => by simp [(ne_of_mem_erase m).symm]
  replace := this.trans <| B.vertical <| (c.comp (fun x : J × Fin 2 → Pt ι => (x (a, 0), x (a, 1))) (by simp)).mul <|
    .prod (univ.erase a) fun j => (d j).1.comp (fun x : J × Fin 2 → Pt ι => (lead (x (a, 0)), x (j, 0), x (j, 1))) (by simp)
  rw [e, ← sub_eq_zero, ← map_sub, ← this]
  refine B.splits k (P := fun g v x => ∏ j ∈ univ.erase a, s.piecewise F' F j g v (x (j, 0)) (x (j, 1))) (j := a) (b := none)
    (fun _ _ _ _ _ => prod_congr rfl (by simp +contextual)) (by simp) fun g v x => ?_
  simp only [Pi.sub_apply, ← prod_erase_mul _ _ (mem_univ a)]
  rw [prod_congr rfl fun j m => show (insert a s).piecewise F' F j g v _ _ = s.piecewise F' F j g v (x (j, 0)) (x (j, 1)) by
    rw [piecewise_insert_of_ne _ _ _ (ne_of_mem_erase m)]]
  simp [n]; ring

theorem descent (B : Current (Fin r × Fin 2) M) {Θ : Fin r → Quadric ι} {A : Fin r → Link ι} (h : ∀ i, M.Links (Θ i) (A i)) :
    B.map (fun g v x => ∏ i, Θ i g v (x (i, 0)) (x (i, 1))) = B.number (cup A) (slots r) := by
  have c (i) := M.compatible_d (h i).1
  have := B.rebase c (P := 1) univ (fun i => slots r ⟨2 * i, by omega⟩) (fun _ _ _ => by simp) (by simp only [Ne, slots_eq_some]; omega)
  simp only [Pi.one_apply, one_mul] at this
  rw [B.homologous (fun i => (h i).compatible) c fun i => (h i).homologous, this]
  refine B.congr fun g v x _ => prod_congr rfl fun i _ => ?_
  simp only [comp_apply]
  rw [(slots_eq_some (j := ⟨2 * i + 1, _⟩) (i := i) (t := 0)).2 rfl, (slots_eq_some (j := ⟨2 * i + 2, _⟩) (i := i) (t := 1)).2 rfl]; rfl

end Current

end SteinbergRankThree.Picard.Minors

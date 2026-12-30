import Gln.GaussianModel.MaassForms.HardSubspace.OrthogonalCopies.NearestSumOfCopies

noncomputable section
namespace Maass.HardSubspace₂.Copies
open GaussianFoundations GaussianFoundations.Flag Lin.Sub Function
variable {L : Lin} {ι S : Type} [DecidableEq S]

def atSite (s : S) (f : Mat ι ι) : Mat (S → ι) (S → ι) := .of (fun x w => f.app (fun j => x (update w s j)) (w s)) fun _ _ _ => f.app_natural ..

@[simp] theorem atSite_app (s : S) (f : Mat ι ι) (x : _ → L.M) : (atSite s f).app x = fun w => f.app (fun j => x (update w s j)) (w s) := by
  simp [atSite]

def exchange (s : S) : Equiv.Perm (ι × (S → ι)) := Involutive.toPerm (fun p => (p.2 s, update p.2 s p.1)) fun _ => by simp

@[simp] theorem exchange_apply (s : S) (p : ι × _) : exchange s p = (p.2 s, update p.2 s p.1) := rfl

variable [Fintype ι]

def ofMatrix (g : Matrix ι ι ℤ) : Mat ι ι := .of fun x i => ∑ j, g i j • x j

@[simp] theorem ofMatrix_app (g : Matrix ι ι ℤ) (x : ι → L.M) : (ofMatrix g).app x = fun i => ∑ j, g i j • x j := by simp [ofMatrix]

variable [Ranked L] [Finite S] (s : S) (y : GaussianFoundations.Flag (L.Sub (S → ι)))

def expose : GaussianFoundations.Flag (L.Sub (ι × (S → ι))) := (y.map (repeats ι)).map (relabel (exchange s))

@[simp] theorem mem_expose {t x} : x ∈ expose s y t ↔ ∀ j, (fun w => x (w s, update w s j)) ∈ y t := by simp [expose]

def Plain : Prop := ∀ f, Lowers (atSite s f) 0 y y

def Tight [DecidableEq ι] (l : ℝ) : Prop := ∀ i j, Lowers (atSite s (ofMatrix (.single i j 1))) l y y

variable {s y} {z : GaussianFoundations.Flag (L.Sub (S → ι))} {f : Mat ι ι} {l : ℝ}

theorem Lowers.expose (h : Lowers (atSite s f) l y y) : Lowers (Subquot.mat _ f) l (expose s y) (expose s y) := fun t x m => by
  simpa using fun j => h t ((mem_expose ..).1 m j)

theorem Tight.le [DecidableEq ι] (h : Tight s y l) : y.map (repeats ι) ≤ (expose s y).shift l ∧ expose s y ≤ (y.map (repeats ι)).shift l := by
  have k : y.map (repeats ι) ≤ (expose s y).shift l := le_def.2 fun t x m => by
    rw [shift_apply, mem_expose]; intro j
    convert sum_mem fun i (_ : i ∈ Finset.univ) => mem_comap.1 (h i j t (mem_right.1 m i))
    simp [Matrix.single_apply, ite_and]
  exact ⟨k, le_def.2 fun t x m => by simpa using le_def.1 k t (x := x ∘ exchange s) (by simpa using m)⟩

theorem Plain.expose_eq (h : Plain s y) : expose s y = y.map (repeats ι) := by
  classical simpa [le_antisymm_iff, and_comm] using Tight.le fun _ _ => h _

variable [Nonempty ι]

theorem d2_expose (s : S) (y z : GaussianFoundations.Flag (L.Sub (S → ι))) : d2 (expose s y) (expose s z) ^ 2 = Nat.card ι * d2 y z ^ 2 := by
  rw [expose, expose, (isEmb_relabel _).d2, d2_repeats]

variable [Complete L]

def project (s : S) (y : GaussianFoundations.Flag (L.Sub (S → ι))) := average (expose s y)

variable (s y) in
theorem plain_project : Plain s (project s y) := fun f => .average fun t x m => by simpa using app_mem f ((mem_expose ..).1 m)

theorem Lowers.project (h : Lowers (atSite s f) l y y) (p : 0 ≤ l) (u : S) : Lowers (atSite s f) l (project u y) (project u y) := by
  obtain rfl | n := eq_or_ne s u
  · exact fun t => (plain_project s y f t).trans (by gcongr)
  · exact .average fun t x m => by simpa [n, n.symm, update_comm n] using fun j => h t ((mem_expose ..).1 m j)

theorem Plain.project (h : Plain s y) (u : S) : Plain s (project u y) := fun f => (h f).project le_rfl u

theorem Plain.obtuse (h : Plain s z) (y) : d2 y (Copies.project s y) ^ 2 + d2 (Copies.project s y) z ^ 2 ≤ d2 y z ^ 2 := by
  have := d2_average (expose s y) z
  rw [← h.expose_eq, ← Copies.project, ← (plain_project s y).expose_eq, d2_expose, d2_expose, ← mul_add] at this
  exact le_of_mul_le_mul_left this (mod_cast Nat.card_pos)

theorem d2_project (s : S) (y z : GaussianFoundations.Flag (L.Sub (S → ι))) : d2 (project s y) (project s z) ^ 2 ≤ d2 y z ^ 2 := by
  have a := (plain_project s z).obtuse y
  have b := (plain_project s y).obtuse z
  have c := quadrilateral y z (project s z) (project s y)
  simp only [d2_comm] at a b c ⊢; linarith

theorem average_le {α : Type} [Finite α] {a b : GaussianFoundations.Flag (L.Sub (ι × α))} (h : a ≤ b.shift l) : average a ≤ (average b).shift l := by
  simpa [Lowers, le_def] using Lowers.average (f := 1) (l := l) (a := a) (b := b) fun t x m => by simpa using le_def.1 h t m

theorem project_le (h : y ≤ z.shift l) (s : S) : project s y ≤ (project s z).shift l :=
  average_le (by simp only [expose, ← map_shift]; gcongr)

theorem Tight.near [DecidableEq ι] (h : Tight s y l) : y ≤ (project s y).shift l ∧ project s y ≤ y.shift l := by
  simpa [project] using h.le.imp average_le average_le

@[simp] theorem project_const (s : S) (c) : project s (.const c : GaussianFoundations.Flag (L.Sub (S → ι))) = .const c := by
  simpa [project, expose] using average_repeats (L := L) (ι := ι) (α := S → ι) (.const c)

theorem project_mem {P : Class L} (c : P.Closed) (h : ∀ t, P (y t)) (s : S) (t) : P (project s y t) :=
  average_mem c (fun t => P.reindex (P.right (h t))) t

variable (s y) in
def defect : ℝ := d2 y (project s y) ^ 2

theorem Plain.defect_le (h : Plain s z) (y) : defect s y ≤ d2 y z ^ 2 := (le_add_of_nonneg_right (sq_nonneg _)).trans (h.obtuse y)

theorem defect_project (s u : S) (y : GaussianFoundations.Flag (L.Sub (S → ι))) : defect s (project u y) ≤ defect s y :=
  (((plain_project s y).project u).defect_le _).trans (d2_project ..)

end Maass.HardSubspace₂.Copies

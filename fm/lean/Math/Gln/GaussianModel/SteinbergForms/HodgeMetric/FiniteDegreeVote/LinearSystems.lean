import Gln.GaussianModel.SteinbergForms.HodgeMetric.FiniteDegreeVote.FillingProperties
import Gln.GaussianModel.SteinbergForms.HodgeMetric.FiniteDegreeVote.GenericPointFamily

noncomputable section

namespace SteinbergForms.HodgeMetricFramesVote

open GaussianFoundations Maass RankTwoForms Filling Filter Lin.Sub
open SteinbergRankThree (Bop)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {P ι κ μ ν : Type} {S : Set Site}

def ev [Finite ι] [Finite κ] (a : Matrix κ ι (P → Bop K)) (y : P) : K.Map ι κ :=
  letI := Fintype.ofFinite ι; letI := Fintype.ofFinite κ; Bop.toMap (a.map (· y))

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem toMap_eq (a : Matrix κ ι (P → Bop K)) (y) : Bop.toMap (a.map (· y)) = ev a y := by unfold ev; congr!

@[simp] theorem ev_apply (a : Matrix κ ι (P → Bop K)) (y x k) : ev a y x k = ∑ i, Bop.val (a k i y) (fun _ => x i) () := by
  rw [← toMap_eq, Bop.toMap_apply]; rfl

theorem ev_mul (a : Matrix μ κ (P → Bop K)) (b : Matrix κ ι (P → Bop K)) (y) : ev (a * b) y = (ev a y).comp (ev b y) := by
  simp only [← toMap_eq, ← Bop.toMap_mul]; exact congrArg _ (Matrix.map_mul (f := Pi.evalRingHom _ y))

theorem on_ev {a : Matrix κ ι (P → Bop K)} {y} : On S (ev a y).graph ↔ ∀ k i, (a k i y).On S := by
  classical
  refine ⟨fun h k i => ?_, fun h => Class.HasMap.comp (P := On S) (.ofMat _) ((Class.HasMap.matrix h).comp (.ofMat _))⟩
  suffices e : Bop.val (a k i y) = (Lin.Map.ofMat (.pull fun _ => k)).comp ((ev a y).comp (.ofMat ⟨Pi.single i (.single () 1)⟩)) by
    rw [Bop.On, e]; exact Class.HasMap.comp (.ofMat _) (.comp h (.ofMat _))
  ext x ⟨⟩
  simp
  rw [Fintype.sum_eq_single i fun j n => by simp [Mat.app, n]]; simp [Mat.app]

variable (Y : Fibre n K)

def all (S : Set Site) : Subring (Y.Pt → Bop K) where
  carrier := {a | (∃ D, a ∈ Y.forms D) ∧ Off S a}
  zero_mem' := ⟨⟨0, zero_mem _⟩, fun _ => Class.HasMap.zero⟩
  one_mem' := ⟨⟨0, Y.const_mem 1⟩, fun _ => Class.HasMap.one⟩
  neg_mem' h := ⟨h.1.imp fun _ => neg_mem, fun y => Class.HasMap.neg (h.2 y)⟩
  add_mem' := fun ⟨⟨_, a⟩, h⟩ ⟨⟨_, b⟩, k⟩ => ⟨⟨_, add_mem (Y.forms_mono le_sup_left a) (Y.forms_mono le_sup_right b)⟩, fun y => Class.HasMap.add (h y) (k y)⟩
  mul_mem' := fun ⟨⟨_, a⟩, h⟩ ⟨⟨_, b⟩, k⟩ => ⟨⟨_, Y.mul_mem a b⟩, fun y => Class.HasMap.comp (h y) (k y)⟩

structure Formula (S : Set Site) (ι : Type) where
  (κ μ : Type)
  [hidden : Fintype κ]
  [rows : Fintype μ]
  f : Matrix μ ι (Y.Pt → Bop K)
  h : Matrix μ κ (Y.Pt → Bop K)
  f_mem (m i) : f m i ∈ all Y S
  h_mem (m k) : h m k ∈ all Y S

attribute [instance] Formula.hidden Formula.rows

variable {Y}

theorem eventually_mem {a} (m : a ∈ all Y S) (D) : ∀ᶠ F in atTop, a ∈ Y.forms (F - D) :=
  m.1.elim fun E m => (eventually_ge_atTop (E + D)).mono fun _ l => Y.forms_mono (le_sub_iff_add_le.2 l) m

theorem mem_all {a D} (m : a ∈ Y.forms D) : a ∈ all Y ∅ := ⟨⟨D, m⟩, fun _ => by simp [Bop.On]⟩

namespace Formula

variable (Φ : Formula Y S ι) (Ψ : Formula Y S κ) {V N : Type} [AddCommGroup N] {p : (Y.Pt → Bop K) → V → N} {g : Matrix κ ι (Y.Pt → Bop K)}

def Holds (p : (Y.Pt → Bop K) → V → N) (x : ι → V) : Prop := ∃ w : Φ.κ → V, ∀ m, ∑ i, p (Φ.f m i) (x i) + ∑ k, p (Φ.h m k) (w k) = 0

def top : Formula Y S ι := ⟨Empty, Empty, 0, 0, nofun, nofun⟩

open Classical in
def bot : Formula Y S ι := ⟨Empty, ι, 1, 0, by simp [Matrix.one_apply, ite_mem], nofun⟩

def link (a : ν → μ → Y.Pt → Bop K) (b : ν → ι → Y.Pt → Bop K) (c : ν → κ → Y.Pt → Bop K)
    (m : ∀ r, (∀ i, a r i ∈ all Y S) ∧ (∀ i, b r i ∈ all Y S) ∧ ∀ i, c r i ∈ all Y S) : Formula Y S μ where
  κ := (ι ⊕ Φ.κ) ⊕ κ ⊕ Ψ.κ
  μ := Φ.μ ⊕ Ψ.μ ⊕ ν
  f := .of (Sum.elim 0 (Sum.elim 0 a))
  h := .of (Sum.elim (fun r => Sum.elim (Sum.elim (Φ.f r) (Φ.h r)) 0) (Sum.elim (fun r => Sum.elim 0 (Sum.elim (Ψ.f r) (Ψ.h r)))
    fun r => Sum.elim (Sum.elim (b r) 0) (Sum.elim (c r) 0)))
  f_mem := by simp [m]
  h_mem := by simp [m, f_mem, h_mem]

theorem holds_link (z : ∀ v, p 0 v = 0) {a : ν → μ → _} {b c m x} : (Φ.link Ψ a b c m).Holds p x ↔
    ∃ u v, Φ.Holds p u ∧ Ψ.Holds p v ∧ ∀ r, ∑ i, p (a r i) (x i) + (∑ i, p (b r i) (u i) + ∑ k, p (c r k) (v k)) = 0 := by
  unfold Holds; dsimp +instances only [link]
  simp only [Sum.forall, Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, z, Finset.sum_const_zero, zero_add, add_zero]
  exact ⟨fun ⟨_, a, b, c⟩ => ⟨_, _, ⟨_, a⟩, ⟨_, b⟩, c⟩, fun ⟨u, v, ⟨s, a⟩, ⟨t, b⟩, c⟩ => ⟨Sum.elim (Sum.elim u s) (Sum.elim v t), a, b, c⟩⟩

open Classical in
def pull (m : ∀ k i, g k i ∈ all Y S) : Formula Y S ι := Φ.link Ψ (ν := ι ⊕ κ) (Sum.elim (Pi.single · 1) 0) (Sum.elim (Pi.single · (-1)) (g · ·))
  (Sum.elim 0 (Pi.single · (-1))) (by simp [m, Pi.single_apply, ite_mem])

open Classical in
def push (m : ∀ k i, g k i ∈ all Y S) : Formula Y S κ := Φ.link Ψ (ν := κ) (Pi.single · (-1)) (g · ·) (Pi.single · 1) (by simp [m, Pi.single_apply, ite_mem])

theorem sum_single {_ : DecidableEq ι} (z : ∀ v, p 0 v = 0) (j a) (x : ι → V) : ∑ i, p ((Pi.single j a : ι → _) i) (x i) = p a (x j) := by
  rw [Fintype.sum_eq_single j fun i n => by simp [n, z], Pi.single_eq_same]

theorem holds_pull (z : ∀ v, p 0 v = 0) {m x} : (Φ.pull Ψ (g := g) m).Holds p x ↔
    ∃ u v, Φ.Holds p u ∧ Ψ.Holds p v ∧ (∀ i, p 1 (x i) + p (-1) (u i) = 0) ∧ ∀ k, ∑ i, p (g k i) (u i) + p (-1) (v k) = 0 := by
  simp [pull, holds_link _ _ z, sum_single z, z]

theorem holds_push (z : ∀ v, p 0 v = 0) {m x} : (Φ.push Ψ (g := g) m).Holds p x ↔
    ∃ u v, Φ.Holds p u ∧ Ψ.Holds p v ∧ ∀ k, p (-1) (x k) + (∑ i, p (g k i) (u i) + p 1 (v k)) = 0 := by
  simp [push, holds_link _ _ z, sum_single z]

def sub (y : Y.Pt) : K.Sub ι := (ev Φ.f y).preimage (ev Φ.h y).range

theorem mem_sub {y x} : x ∈ Φ.sub y ↔ Φ.Holds (fun a v => Bop.val (a y) (fun _ => v) ()) x := by
  rw [sub, Lin.Map.mem_preimage, ← neg_mem_iff]
  simp only [Lin.Map.mem_image, Lin.Sub.mem_top, true_and, eq_neg_iff_add_eq_zero, funext_iff, Pi.add_apply, ev_apply, Holds, add_comm, Pi.zero_apply]

@[simp] theorem sub_top (y) : (top : Formula Y S ι).sub y = ⊤ := top_unique fun _ _ => (mem_sub _).2 ⟨0, nofun⟩

@[simp] theorem sub_bot (y) : (bot : Formula Y S ι).sub y = ⊥ := bot_unique fun x m => funext fun i => by
  classical
  obtain ⟨w, h⟩ := (mem_sub _).1 m
  have : ∑ j, Bop.val ((1 : Matrix ι ι (Y.Pt → Bop K)) i j y) (fun _ => x j) () + 0 = 0 := h i
  rw [Fintype.sum_eq_single i fun j n => by simp [n.symm]] at this
  simpa

@[simp] theorem sub_pull (m y) : (Φ.pull Ψ (g := g) m).sub y = Φ.sub y ⊓ (ev g y).preimage (Ψ.sub y) := by
  ext x; rw [mem_sub, holds_pull _ _ (by simp)]
  simp [-ev_apply, ← mem_sub, add_neg_eq_zero, ← ev_apply, ← funext_iff]

@[simp] theorem sub_push (m y) : (Φ.push Ψ (g := g) m).sub y = Ψ.sub y ⊔ (ev g y).image (Φ.sub y) := by
  ext x; rw [mem_sub, holds_push _ _ (by simp), sup_comm, Lin.Sub.mem_sup]
  simp only [Lin.Map.mem_image, exists_exists_and_eq_and]
  simp [← mem_sub, neg_add_eq_zero, funext_iff, eq_comm (a := x _)]

theorem exists_weight : ∃ D, (∀ m i, Φ.f m i ∈ Y.forms D) ∧ ∀ m k, Φ.h m k ∈ Y.forms D := by
  simpa using ((eventually_all.2 fun m => eventually_all.2 fun i => eventually_mem (Φ.f_mem m i) 0).and
    (eventually_all.2 fun m => eventually_all.2 fun i => eventually_mem (Φ.h_mem m i) 0)).exists

end Formula

def Definable (A : Y.Pt → K.Sub ι) : Prop := ∃ Φ : Formula Y ∅ ι, ∀ y, Φ.sub y = A y

namespace Definable

variable {A B : Y.Pt → K.Sub ι} {C : Y.Pt → K.Sub κ} {g : Matrix κ ι (Y.Pt → Bop K)}

theorem top : Definable (Y := Y) (ι := ι) fun _ => ⊤ := ⟨.top, by simp⟩
theorem bot : Definable (Y := Y) (ι := ι) fun _ => ⊥ := ⟨.bot, by simp⟩

theorem exists_one (ι) [Fintype ι] (Y : Fibre n K) (S) : ∃ g : Matrix ι ι (Y.Pt → Bop K), (∀ k i, g k i ∈ Y.forms 0 ∧ Off S (g k i)) ∧ ∀ y, ev g y = 1 := by
  classical
  refine ⟨1, fun k i => ?_, fun y => ?_⟩
  · rw [Matrix.one_apply]; split
    exacts [⟨Y.const_mem 1, (all Y S).one_mem.2⟩, ⟨zero_mem _, (all Y S).zero_mem.2⟩]
  · ext x i; rw [ev_apply, Fintype.sum_eq_single i fun j n => by simp [n.symm]]; simp

theorem inf : Definable A → Definable B → Definable fun y => A y ⊓ B y := fun ⟨Φ, a⟩ ⟨Ψ, b⟩ =>
  have ⟨_, m, e⟩ := exists_one ι Y ∅; ⟨Φ.pull Ψ fun k i => mem_all (m k i).1, by simp [a, b, e]⟩

theorem sup : Definable A → Definable B → Definable fun y => A y ⊔ B y := fun ⟨Φ, a⟩ ⟨Ψ, b⟩ =>
  have ⟨_, m, e⟩ := exists_one ι Y ∅; ⟨Ψ.push Φ fun k i => mem_all (m k i).1, by simp [a, b, e]⟩

theorem preimage (m : ∀ k i, g k i ∈ all Y ∅) : Definable C → Definable fun y => (ev g y).preimage (C y) := fun ⟨Φ, a⟩ => ⟨.pull .top Φ m, by simp [a]⟩

theorem range (m : ∀ k i, g k i ∈ all Y ∅) : Definable fun y => (ev g y).range := ⟨.push .top .bot m, by simp⟩

theorem mean_move {G : Type} [Group G] (T : Y.Toric G) (h : Definable A) (u) :
    Y.gauss.mean (fun y => rk (A (T.move u y))) = Y.gauss.mean fun y => rk (A y) := by
  obtain ⟨Φ, e⟩ := h
  obtain ⟨D, f, h⟩ := Φ.exists_weight
  have a := mean_rk_move Y T h u
  have b := mean_rk_move Y T (a := .fromCols Φ.f Φ.h) (fun m => Sum.forall.2 ⟨f m, h m⟩) u
  have c (y) : (ev (.fromCols Φ.f Φ.h) y).range = (ev Φ.f y).range ⊔ (ev Φ.h y).range := by rw [← range_copair]; congr 1; ext; simp
  simp only [toMap_eq, c] at a b
  simp only [← e, Formula.sub, Lin.Map.rk_preimage, exc, Weight.map_sub, a, b]

end Definable

end SteinbergForms.HodgeMetricFramesVote

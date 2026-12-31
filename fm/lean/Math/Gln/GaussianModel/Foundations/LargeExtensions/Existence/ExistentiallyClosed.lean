import Gln.GaussianModel.Foundations.Ultralimits.Diagonal

noncomputable section
namespace GaussianFoundations.Large
open Set Function Filter

class Str (R : outParam (ℕ → Type)) (E : Type) where
  Holds {n : ℕ} : R n → (Fin n → E) → Prop

export Str (Holds)

section
variable {R : ℕ → Type} {E F K : Type} [Str R E] [Str R F] {s : Set E}

def Keeps (s : Set E) (g : E → F) : Prop := ∀ ⦃n⦄ (r : R n) (x : Fin n → E), (∀ i, x i ∈ s) → Holds r x → Holds r fun i => g (x i)

theorem keeps_of_eq {g : E → E} (h : ∀ a ∈ s, g a = a) : Keeps s g := fun _ r x m k => by simpa only [h _ (m _)]

def Rich (t : Set E) : Prop := ∀ s : Set E, s.Countable → ∃ g : E → E, Keeps s g ∧ (∀ a, g a ∈ t) ∧ ∀ a ∈ s, a ∈ t → g a = a

abbrev Cond (R : ℕ → Type) (K : Type) := Set (Σ n, R n × (Fin n → K))

def Cond.Sat (c : Cond R K) (z : K → E) : Prop := ∀ a ∈ c, Holds a.2.1 fun i => z (a.2.2 i)

def diagram (s : Set E) (ρ : E → K) : Cond R K := {a | ∃ x, (∀ i, x i ∈ s) ∧ Holds a.2.1 x ∧ a.2.2 = fun i => ρ (x i)}

theorem sat_diagram {ρ : E → K} {z : K → F} : (diagram s ρ).Sat z ↔ Keeps s fun a => z (ρ a) :=
  ⟨fun h n r x m k => h ⟨n, r, _⟩ ⟨x, m, k, rfl⟩, fun h _ ⟨x, m, k, e⟩ => e ▸ h _ x m k⟩

inductive Skolem (R : ℕ → Type)
  | leaf (n : ℕ)
  | node (c : Cond R ℕ) (S : Set ℕ) (p : ℕ → Skolem R) (n : ℕ)

instance : Nonempty (Skolem R) := ⟨.leaf 0⟩

def Skolem.eval [Nonempty E] (x : ℕ → E) : Skolem R → E
  | leaf n => x n
  | node c S p n => Classical.epsilon (fun z : ℕ → E => c.Sat z ∧ ∀ k ∈ S, z k = (p k).eval x) n

theorem exists_hull [Nonempty E] (c : s.Countable) : ∃ y : Skolem R → E, s ⊆ range y ∧ Rich (range y) := by
  obtain ⟨x₀, h⟩ := countable_iff_exists_subset_range.1 c
  let y : Skolem R → E := Skolem.eval x₀
  refine ⟨y, h.trans (range_subset_iff.2 fun n => ⟨.leaf n, rfl⟩), fun s c => ?_⟩
  obtain ⟨x, h⟩ := countable_iff_exists_subset_range.1 c
  have e a (m : a ∈ s) : x (invFun x a) = a := invFun_eq (h m)
  obtain ⟨k, f⟩ := Classical.epsilon_spec (p := fun z : ℕ → E => (diagram s (invFun x)).Sat z ∧ ∀ k ∈ x ⁻¹' range y, z k = y (invFun y (x k)))
    ⟨x, sat_diagram.2 (keeps_of_eq e), fun k m => (invFun_eq m).symm⟩
  refine ⟨_, sat_diagram.1 k, fun a => ⟨.node _ _ (fun k => invFun y (x k)) _, rfl⟩, fun a m t => (f _ (by rwa [mem_preimage, e a m])).trans ?_⟩
  rw [e a m, invFun_eq t]

end

theorem exists_greedy {T : Type} [LinearOrder T] [WellFoundedLT T] (P : Set T → Prop) (mono : ∀ s t, s ⊆ t → P t → P s) (empty : P ∅) :
    ∃ A : Set T, (∀ s : Finset T, P (s ∩ A)) ∧ ∀ t, P (insert t (A ∩ Iio t)) → t ∈ A := by
  obtain ⟨A, h⟩ : ∃ A : T → Prop, ∀ t, A t = P (insert t {s | ∃ _ : s < t, A s}) :=
    ⟨_, WellFoundedLT.fix_eq fun t A => P (insert t {s | ∃ h, A s h})⟩
  refine ⟨{t | A t}, fun s => ?_, fun t p => (h t).mpr (mono _ _ (by grind) p)⟩
  obtain e | n := (↑s ∩ {t | A t} : Set T).eq_empty_or_nonempty
  · rwa [e]
  obtain ⟨t, m, l⟩ := exists_max_image _ id (s.finite_toSet.inter_of_left _) n
  refine mono _ _ (fun u k => ?_) ((h t).mp m.2)
  exact (l u k).eq_or_lt.imp id (⟨·, k.2⟩)

inductive Task (C K : Type)
  | mk (c : C) (S : Set K) (p : S → Task C K) (q : S → K)

namespace Task
variable {C K : Type}

def cond : Task C K → C | ⟨c, _, _, _⟩ => c

open Classical in
def var : Task C K → K → Task C K × K | ⟨c, S, p, q⟩, k => if h : k ∈ S then (p ⟨k, h⟩, q ⟨k, h⟩) else (⟨c, S, p, q⟩, k)

theorem exists_order (C K : Type) : ∃ _ : LinearOrder (Task C K), WellFoundedLT (Task C K) ∧ ∀ c S p q k, p k < (⟨c, S, p, q⟩ : Task C K) := by
  let r (s : Task C K) : Task C K → Prop | ⟨_, _, p, _⟩ => s ∈ range p
  have : WellFounded r := ⟨fun t => by induction t with | mk c S p q h => exact ⟨_, by rintro _ ⟨k, rfl⟩; exact h k⟩⟩
  obtain ⟨s, l, w⟩ := WellFounded.exists_well_order_ge r
  exact ⟨IsWellOrder.linearOrder s, w.wf, fun c S p q k => l _ _ ⟨k, rfl⟩⟩

end Task

variable {M : Type 1} [Nonempty M] (E : M → Type) [∀ m, Nonempty (E m)]

theorem exists_generic {C K : Type} (H : ∀ m, C → (K → E m) → Prop)
    (limits : ∀ (I : Type) (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] (m : I → M), ∃ (m' : M) (lim : (∀ i, E (m i)) → E m'),
      ∀ c (x : ∀ i, K → E (m i)), (∀ᶠ i in 𝒰, H _ c (x i)) → H _ c fun k => lim (x · k)) :
    ∃ (m : M) (A : Set (E m)), ∀ m' (f : E m → E m'), (∀ c x, (∀ k, x k ∈ A) → H _ c x → H _ c fun k => f (x k)) →
      ∀ c y, H m' c y → ∃ z, H m c z ∧ (∀ k, z k ∈ A) ∧ ∀ k, y k ∈ f '' A → f (z k) = y k := by
  obtain ⟨_, _, lt⟩ := Task.exists_order C K
  have le (t : Task C K) k : (t.var k).1 ≤ t := by cases t; simp only [Task.var]; split; exacts [(lt ..).le, le_rfl]
  obtain ⟨A, fin, max⟩ := exists_greedy (fun s : Set (Task C K) => ∃ (m : M) (v : _ → E m), ∀ t ∈ s, H m t.cond fun k => v (t.var k))
    (fun _ _ l ⟨m, v, h⟩ => ⟨m, v, fun t k => h t (l k)⟩) ⟨Classical.arbitrary _, Classical.arbitrary _, nofun⟩
  choose m v h using fin
  have : Unbounded (atTop : Filter (Finset (Task C K) × ℕ)) := ⟨Prod.snd, by rw [← prod_atTop_atTop_eq]; exact tendsto_snd⟩
  obtain ⟨n, lim, l⟩ := limits (Finset (Task C K) × ℕ) (.of atTop) (m ·.1)
  let w u := lim fun i => v i.1 u
  have sat t (a : t ∈ A) : H n t.cond fun k => w (t.var k) := l _ (fun i k => v i.1 (t.var k)) <|
    ((eventually_ge_atTop ({t}, 0)).filter_mono (Ultrafilter.of_le _)).mono fun i g => h _ t ⟨g.1 (Finset.mem_singleton_self t), a⟩
  refine ⟨n, range w, fun m' f keep c y hy => ?_⟩
  let S := {k | ∃ u, f (w u) = y k}
  choose u e using fun k : S => k.2
  let t : Task C K := ⟨c, S, fun k => (u k).1, fun k => (u k).2⟩
  refine ⟨_, sat t (max t ⟨m', fun u => if u.1 < t then f (w u) else y u.2, forall_mem_insert.2 ⟨?_, fun s k => ?_⟩⟩), by simp, fun k m => ?_⟩
  · change H m' c _
    convert hy using 2 with k
    by_cases m : k ∈ S
    · have : (u ⟨k, m⟩).1 < t := lt c S (fun k => (u k).1) _ _
      simp [show t.var k = u ⟨k, m⟩ by simp [t, Task.var, m], this, e]
    · simp [t, Task.var, m]
  · simpa [(le s _).trans_lt k.2] using keep _ _ (by simp) (sat s k.1)
  · replace m : k ∈ S := by simpa [S] using m
    simp [t, Task.var, m, e]

variable {R : ℕ → Type} [∀ m, Str R (E m)]

variable {E} in
def Generic {m : M} (A : Set (E m)) : Prop :=
  ∀ m' (f : E m → E m'), Keeps A f → ∀ s : Set (E m'), s.Countable →
    ∃ (t : Set (E m')) (g : E m' → E m), s ⊆ t ∧ Rich t ∧ Keeps t g ∧ (∀ a, g a ∈ A) ∧ ∀ a ∈ t, a ∈ f '' A → f (g a) = a

omit [Nonempty M] [∀ m, Nonempty (E m)] in
variable {E} in
theorem Generic.rich {m : M} {A : Set (E m)} (h : Generic A) : Rich A := fun s c =>
  let ⟨_, g, l, _, k, a, e⟩ := h m id (keeps_of_eq fun _ _ => rfl) s c
  ⟨g, fun _ r x m => k r x fun i => l (m i), a, fun a m n => e a (l m) ⟨a, n, rfl⟩⟩

theorem Generic.exists
    (limits : ∀ (I : Type) (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] (m : I → M), ∃ (m' : M) (lim : (∀ i, E (m i)) → E m'),
      ∀ m₀ (t : Set (E m₀)) (g : ∀ i, E m₀ → E (m i)), Rich t → (∀ᶠ i in 𝒰, Keeps t (g i)) → Keeps t fun a => lim (g · a)) :
    ∃ (m : M) (A : Set (E m)), Generic A := by
  let C := {c : Cond R (Skolem R) // ∃ (m : M) (t : Set (E m)) (ρ : _), Rich t ∧ c = diagram t ρ}
  obtain ⟨m, A, h⟩ := exists_generic E (fun _ (c : C) => c.1.Sat) fun I 𝒰 _ m => by
    obtain ⟨m', lim, h⟩ := limits I 𝒰 m
    refine ⟨m', lim, ?_⟩
    rintro ⟨_, m₀, t, ρ, r, rfl⟩ x s
    exact sat_diagram.2 (h m₀ t _ r (s.mono fun _ => sat_diagram.1))
  refine ⟨m, A, fun m' f k s c => ?_⟩
  obtain ⟨y, l, r⟩ := exists_hull c
  obtain ⟨z, sat, a, e⟩ := h m' f (fun c x m s a n => k _ _ (fun _ => m _) (s a n)) ⟨_, m', _, invFun y, r, rfl⟩ y
    (sat_diagram.2 (keeps_of_eq fun _ => invFun_eq))
  exact ⟨_, _, l, r, sat_diagram.1 sat, fun _ => a _, fun a m => by simpa only [invFun_eq m] using e (invFun y a)⟩

end GaussianFoundations.Large

import Gln.GaussianModel.SteinbergForms.Minors.VerticalCochain

noncomputable section
namespace SteinbergForms.Unitary.Flow
open Minors Filter Finsupp

variable {C E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] {V : Submodule ℝ E}
  {z w : List C → E} {l : List C} {f g : C → C} {K : Set (List C)} {x : List C →₀ ℝ}

theorem delta_mem (h : ∀ k ⊆ l, k.length + 1 = l.length → z k ∈ V) : delta z l ∈ V := by
  induction l generalizing z with
  | nil => exact zero_mem _
  | cons t l i => rw [delta_cons]; exact sub_mem (h l (by simp) rfl) (i fun k s e => h _ (List.cons_subset_cons _ s) (by simp [e]))

theorem delta_eq (h : ∀ k ⊆ l, k.length + 1 = l.length → z k = w k) : delta z l = delta w l := by
  simpa [sub_eq_zero] using delta_mem (V := ⊥) (z := z - w) (l := l) (by simpa [sub_eq_zero] using h)

def prism (f g : C → C) (z : List C → E) : List C → E
  | [] => 0
  | t :: l => z (f t :: g t :: l.map g) - prism f g (fun l => z (f t :: l)) l

theorem map_prism (L : E →ₗ[ℝ] F) : L (prism f g z l) = prism f g (fun l => L (z l)) l := by
  induction l generalizing z <;> simp [prism, *]

theorem prism_sub : prism f g (fun l => z l - w l) l = prism f g z l - prism f g w l := by
  induction l generalizing z w <;> simp only [prism, *] <;> abel

theorem prism_mem (h : ∀ k ⊆ l.map f ++ l.map g, z k ∈ V) : prism f g z l ∈ V := by
  induction l generalizing z with
  | nil => exact zero_mem _
  | cons t l i => exact sub_mem (h _ (by grind)) (i fun k s => h _ (by grind))

theorem delta_prism : delta (prism f g z) l = z (l.map g) - z (l.map f) - prism f g (delta z) l := by
  induction l generalizing z with
  | nil => simp [prism]
  | cons t l i =>
    rw [delta_cons, show (fun l => prism f g z (t :: l)) = (fun l => z (f t :: g t :: l.map g)) - prism f g (fun l => z (f t :: l)) from rfl]
    simp only [map_sub, Pi.sub_apply, i, prism, delta_cons, prism_sub, delta_map, List.map_cons]; abel

def gen (l : List C) : List C →₀ ℝ := single l 1

def ev : (List C → E) →ₗ[ℝ] (List C →₀ ℝ) →ₗ[ℝ] E := bilinearCombination ℝ ℝ

@[simp] theorem ev_gen : ev z (gen l) = z l := by simp [ev, gen]

theorem ev_self : ev gen x = x := by simp [ev, gen, linearCombination_apply]

theorem map_ev (L : E →ₗ[ℝ] F) : L (ev z x) = ev (fun l => L (z l)) x := apply_linearCombination ..

theorem ev_mem (h : ∀ l ∈ x.support, z l ∈ V) : ev z x ∈ V := V.sum_mem fun l m => V.smul_mem _ (h l m)

def bd : Module.End ℝ (List C →₀ ℝ) := ev (delta gen)

theorem ev_bd : ev z (bd x) = ev (delta z) x := by simp only [bd, map_ev, map_delta, ev_gen]

@[simp] theorem bd_gen : bd (gen l) = delta gen l := ev_gen

def move (f : C → C) : Module.End ℝ (List C →₀ ℝ) := ev fun l => gen (l.map f)

@[simp] theorem move_gen : move f (gen l) = gen (l.map f) := ev_gen

theorem ev_move : ev z (move f x) = ev (fun l => z (l.map f)) x := by simp only [move, map_ev, ev_gen]

theorem move_move : move f (move g x) = move (f ∘ g) x := ev_move.trans (by simp [move])

theorem bd_move : bd (move f x) = move f (bd x) := ev_move.trans (.trans (by simp only [delta_map]) ev_bd.symm)

def Fills (K : Set (List C)) : Prop := ∀ x ∈ supported ℝ ℝ K, bd x = 0 → x ∈ (supported ℝ ℝ K).map bd

theorem fills_of_sweep (f : ℤ → C → C) (o : ℤ → C) (top : ∀ l ∈ K, ∀ᶠ t in atTop, l.map (f t) = l) (bot : ∀ l ∈ K, ∀ᶠ t in atBot, o t :: l.map (f t) ∈ K)
    (step : ∀ t, ∀ l ∈ K, ∀ k ⊆ l.map (f t) ++ l.map (f (t + 1)), k ∈ K) : Fills K := fun x m c => by
  have zero (z : List C → List C →₀ ℝ) : ev (delta z) x = 0 := by rw [← ev_bd, c, map_zero]
  obtain ⟨s, a⟩ := (x.support.eventually_all.2 fun l n => bot l (m n)).exists
  obtain ⟨t, b, le⟩ := ((x.support.eventually_all.2 fun l n => top l (m n)).and (eventually_ge_atTop s)).exists
  rw [← show move (f t) x = x from .trans (Finset.sum_congr rfl fun l n => by simp [b l n]) ev_self]; clear b
  induction t, le using Int.leInduction with
  | base =>
    refine ⟨ev (fun l => gen (o s :: l.map (f s))) x, ev_mem fun l n => single_mem_supported _ _ (a l n), ?_⟩
    simp only [map_ev, bd_gen, delta_cons, delta_map]
    rw [← Pi.sub_def, map_sub, LinearMap.sub_apply, zero, sub_zero, move]
  | succ t _ i =>
    refine (Submodule.sub_mem_iff_left _ i).1 ⟨ev (prism (f t) (f (t + 1)) gen) x,
      ev_mem fun l n => prism_mem fun k s => single_mem_supported _ _ (step t l (m n) k s), ?_⟩
    have := zero (prism (f t) (f (t + 1)) gen)
    rw [show delta (prism (f t) (f (t + 1)) gen) = (fun l => gen (l.map (f (t + 1)))) - (fun l => gen (l.map (f t))) - prism (f t) (f (t + 1)) (delta gen) from
      funext fun _ => delta_prism, map_sub, map_sub] at this
    simp only [map_ev, map_prism, bd_gen]
    exact (sub_eq_zero.1 this).symm

theorem exists_homotopy (θ : ℤ → C → C) (ht : C → ℤ) (zero : θ 0 = id) (add : ∀ a b, θ a ∘ θ b = θ (a + b)) (high : ∀ a v, ht (θ a v) = a + ht v)
    (K : List C → Set (List C)) (mono : ∀ {k l}, k ⊆ l → K k ⊆ K l) (map : ∀ a l, ∀ k ∈ K l, k.map (θ a) ∈ K (l.map (θ a))) (fills : ∀ t l, Fills (K (t :: l))) (N : ℤ) :
    ∃ H : List C → List C →₀ ℝ, H [] = 0 ∧ (∀ a l, H (l.map (θ a)) = move (θ a) (H l)) ∧ (∀ l, H l ∈ supported ℝ ℝ (K l)) ∧
      ∀ l, (∀ k ⊆ l, k ∈ K k ∧ k.map (θ N) ∈ K k) → bd (H l) + delta H l = gen (l.map (θ N)) - gen l := by
  have mem (a) {l x} (h : x ∈ supported ℝ ℝ (K l)) : move (θ a) x ∈ supported ℝ ℝ (K (l.map (θ a))) :=
    ev_mem fun k n => single_mem_supported _ _ (map a l k (h n))
  obtain ⟨F, equi, supp, fill⟩ : ∃ F : List C → (List C →₀ ℝ) → List C →₀ ℝ, (∀ a l x, F (l.map (θ a)) (move (θ a) x) = move (θ a) (F l x)) ∧
      (∀ l x, F l x ∈ supported ℝ ℝ (K l)) ∧ ∀ t l, ∀ x ∈ supported ℝ ℝ (K (t :: l)), bd x = 0 → bd (F (t :: l) x) = x := by
    choose! G m e using fun l x (h : x ∈ (supported ℝ ℝ (K l)).map bd) => Submodule.mem_map.1 h
    have this (l x) : ∃ y ∈ supported ℝ ℝ (K l), x ∈ (supported ℝ ℝ (K l)).map bd → bd y = x := by
      by_cases h : x ∈ (supported ℝ ℝ (K l)).map bd
      exacts [⟨_, m l x h, e l x⟩, ⟨0, zero_mem _, (absurd · h)⟩]
    clear! G; choose G m e using this
    refine ⟨fun l x => l.head?.elim 0 fun t => move (θ (ht t)) (G (l.map (θ (-ht t))) (move (θ (-ht t)) x)), fun a l x => ?_, fun l x => ?_, fun t l x s c => ?_⟩
    · cases l
      · simp
      simp only [List.head?_map, List.head?_cons, Option.map_some, Option.elim, high, move_move, List.map_map, add, neg_add_rev, neg_add_cancel_right]
    · obtain _ | ⟨t, l⟩ := l
      · exact zero_mem _
      simpa [-List.map_cons, add, zero] using mem (ht t) (m ((t :: l).map (θ (-ht t))) _)
    · simp only [List.head?_cons, Option.elim, List.map_cons]
      rw [bd_move, e _ _ (fills _ _ _ (mem (-ht t) s) (by simp [bd_move, c])), move_move]; simp [add, zero, move, ev_self]
  obtain ⟨f, hf⟩ : ∃ f : List C → _, f = (fun l => gen (l.map (θ N))) - gen := ⟨_, rfl⟩
  obtain ⟨G, start, next⟩ : ∃ G : ℕ → List C → List C →₀ ℝ, G 0 = 0 ∧ ∀ i l, G (i + 1) l = F l (f l - delta (G i) l) :=
    ⟨Nat.rec 0 fun _ G l => F l (f l - delta G l), rfl, fun _ _ => rfl⟩
  have m (i l) : G i l ∈ supported ℝ ℝ (K l) := by cases i <;> simp [start, next, supp]
  refine ⟨fun l => G l.length l, by simp [start], fun a l => ?_, fun _ => m .., fun l => ?_⟩
  · simp only [List.length_map]; generalize l.length = i
    induction i generalizing l with
    | zero => simp [start]
    | succ i h => simp [next, ← equi, delta_map, h, map_delta, hf, add, add_comm a]
  induction hn : l.length generalizing l with
  | zero => simp [List.length_eq_zero_iff.1 hn, start]
  | succ i h =>
    intro s
    obtain ⟨t, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hn
    beta_reduce; rw [hn, next, delta_congr (z := G i) (w := fun l => G l.length l) (by grind), fill]
    · simp [hf]
    · refine sub_mem ?_ (delta_mem fun k s _ => supported_mono (mono s) (m ..))
      rw [hf]; exact sub_mem (single_mem_supported _ _ (s _ (by simp)).2) (single_mem_supported _ _ (s _ (by simp)).1)
    rw [map_sub, map_delta, delta_eq (l := t :: l) (w := f - delta fun l => G l.length l) fun k u e =>
      eq_sub_of_add_eq ((h k (by omega) fun j v => s j (List.Subset.trans v u)).trans (by rw [hf]; rfl))]
    simp [-List.map_cons, hf, delta_map]

end SteinbergForms.Unitary.Flow

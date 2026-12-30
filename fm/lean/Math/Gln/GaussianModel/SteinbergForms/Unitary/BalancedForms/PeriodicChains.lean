import Gln.GaussianModel.SteinbergForms.Unitary.BalancedForms.AcyclicCarriers
import Gln.GaussianModel.SteinbergForms.Unitary.BalancedForms.Staircases

namespace SteinbergForms.Unitary.Flow
open Minors Filter

variable {n : ℕ} (P : Shape n)

def Clique (l : List (Bool → ℤ)) : Prop := ∀ v ∈ l, ∀ w ∈ l, ∀ j : ℤ, v false + j * P false < w false → v true + j * P true ≤ w true

def carrier (l : List (Bool → ℤ)) : Set (List (Bool → ℤ)) := {k | Clique P k ∧ ∀ v ∈ k, ∀ c, ∃ w ∈ l, w c ≡ v c [ZMOD P c]}

def deck (a : ℤ) (v : Bool → ℤ) (c : Bool) : ℤ := v c + if c then a else -a

variable {P} {l : List (Bool → ℤ)}

theorem Stair.map_shift (γ : Stair P) (a) (s : List ℤ) : (s.map γ.val).map (deck a) = s.map (γ.shift a).val := List.map_map

theorem Stair.clique (γ : Stair P) (s : List ℤ) : Clique P (s.map γ.val) := by
  simp only [Clique, List.forall_mem_map, ← γ.period]
  exact fun _ _ _ _ _ h => γ.mono _ (le_of_not_ge fun le => (γ.mono _ le).not_gt h)

theorem Clique.exists_stair (h : Clique P l) (ne : l ≠ []) : ∃ (γ : Stair P) (s : List ℤ), s.map γ.val = l := by
  obtain ⟨o, m⟩ := List.exists_mem_of_ne_nil l ne
  have this (k : ℤ) := Int.exists_greatest_of_bdd (P := fun r => ∃ v ∈ l, ∃ j : ℤ, r ≤ v true + j * P true ∧ r ≤ k - (v false + j * P false))
    ⟨max (o true) (k - o false), fun r ⟨v, n, j, _⟩ => by have := h v n o m j; omega⟩ ⟨_, o, m, 0, min_le_left .., min_le_right ..⟩
  choose f ex le using this
  have turn (k a : ℤ) : f k + a * P true ≤ f (k + a * n) := by
    obtain ⟨v, m, j, _, _⟩ := ex k
    exact le _ _ ⟨v, m, j + a, by linarith, by rw [← P.sum true, Bool.not_true]; linarith⟩
  obtain ⟨γ, e⟩ := Stair.exists_eq (P := P) true f
    (fun k => ⟨let ⟨v, m, j, _⟩ := ex k; le _ _ ⟨v, m, j, by omega⟩, let ⟨v, m, j, _⟩ := ex (k + 1); sub_le_iff_le_add.1 (le _ _ ⟨v, m, j, by omega⟩)⟩)
    fun k a => le_antisymm (by simpa using turn (k + a * n) (-a)) (turn k a)
  refine ⟨γ, l.map fun v => v true + v false, List.map_map.trans ((List.map_congr_left fun w n => ?_).trans l.map_id)⟩
  obtain ⟨v, m, j, _⟩ := ex (w true + w false)
  have := h v m w n j; have := le (w true + w false) (w true) ⟨w, n, 0, by omega⟩; have := e (w true + w false); have := γ.sum (w true + w false) true
  ext c; cases c <;> simp only [Function.comp, id, Bool.not_true] at * <;> omega

theorem fills_carrier (o l) : Fills (carrier P (o :: l)) := by
  obtain ⟨ρ, mono, period, label⟩ : ∃ ρ : ℤ → ℤ, Monotone ρ ∧ (∀ x j, ρ (x + j * P false) = ρ x + j * P true) ∧ ∀ x, o true ≡ ρ x [ZMOD P true] :=
    ⟨fun x => o true + x / P false * P true, fun x y h => by have := P.pos true; have := Int.ediv_le_ediv (P.pos false) h; dsimp; nlinarith,
      fun x j => by simp only [Int.add_mul_ediv_right _ _ (P.pos _).ne']; ring, fun x => by simp [Int.ModEq]⟩
  have le {x y j} (h : x + j * P false ≤ y) : ρ x + j * P true ≤ ρ y := period x j ▸ mono h
  have big (r) : |r| ≤ |r| * P true := le_mul_of_one_le_right (abs_nonneg _) (P.pos _)
  let f (t : ℤ) (v : Bool → ℤ) (c : Bool) := if c then min (v true) (ρ (t + v false)) else v false
  have lab (t v) (h : ∀ c, ∃ w ∈ o :: l, w c ≡ v c [ZMOD P c]) (c) : ∃ w ∈ o :: l, w c ≡ f t v c [ZMOD P c] := by
    cases c
    · exact h _
    obtain e | e : f t v true = _ ∨ f t v true = _ := min_choice (v true) (ρ (t + v false)) <;> rw [e]
    exacts [h _, ⟨o, by simp, label _⟩]
  refine fills_of_sweep f (fun t c => if c then ρ (t + o false) else o false) (fun k _ => ?_) (fun k h => ?_) fun t k h u s => ?_
  · filter_upwards [k.finite_toSet.eventually_all.2 fun v _ => eventually_ge_atTop (|v true - ρ 0| * P false - v false)] with t h
    refine (List.map_congr_left fun v m => funext fun c => ?_).trans k.map_id
    have := @le 0 (t + v false) |v true - ρ 0| (by linarith [h v m])
    cases c; exacts [rfl, min_eq_left (by linarith [abs_le.1 (big (v true - ρ 0))])]
  · filter_upwards [k.finite_toSet.eventually_all.2 fun v _ => eventually_le_atBot (-|v true - ρ 0| * P false - v false)] with t low
    have e : ∀ v ∈ (fun c : Bool => if c then ρ (t + o false) else o false) :: k.map (f t), v true = ρ (t + v false) :=
      List.forall_mem_cons.2 ⟨rfl, List.forall_mem_map.2 fun v m => min_eq_right (by
        linarith [abs_le.1 (big (v true - ρ 0)), @le (t + v false) 0 |v true - ρ 0| (by linarith [low v m])])⟩
    exact ⟨fun v m w n j lt => by rw [e v m, e w n]; exact le (by omega),
      List.forall_mem_cons.2 ⟨fun c => ⟨o, by simp, by cases c; exacts [rfl, label _]⟩, List.forall_mem_map.2 fun v m => lab t v (h.2 v m)⟩⟩
  have ex (x) (m : x ∈ u) : ∃ v ∈ k, ∃ s, (s = t ∨ s = t + 1) ∧ f s v = x := by
    obtain m | m := List.mem_append.1 (s m) <;> obtain ⟨v, n, rfl⟩ := List.mem_map.1 m <;> exact ⟨v, n, _, by simp, rfl⟩
  refine ⟨fun x m y n j => ?_, fun x m => ?_⟩ <;> obtain ⟨v, a, i, _, rfl⟩ := ex x m
  · obtain ⟨w, b, s, _, rfl⟩ := ex y n
    have := h.1 v a w b j; have := @le (i + v false) (s + w false) j
    simp only [f, ↓reduceIte, Bool.false_eq_true]; omega
  · exact lab i v (h.2 v a)

theorem modEq_deck (v : Bool → ℤ) (c) : v c ≡ deck (P true * P false) v c [ZMOD P c] := Int.modEq_of_dvd (by cases c <;> simp [deck])

theorem Clique.map (h : Clique P l) (a) : Clique P (l.map (deck a)) := by
  simp only [Clique, List.forall_mem_map, deck, ↓reduceIte, Bool.false_eq_true]
  intro v m w n j; have := h v m w n j; omega

variable (P) in
theorem exists_flow : ∃ H : List (Bool → ℤ) → List (Bool → ℤ) →₀ ℝ, H [] = 0 ∧ (∀ a l, H (l.map (deck a)) = move (deck a) (H l)) ∧
    (∀ l, ∀ k ∈ (H l).support, k ∈ carrier P l) ∧ ∀ l, Clique P l → bd (H l) + delta H l = gen (l.map (deck (P true * P false))) - gen l := by
  obtain ⟨H, zero, map, mem, eq⟩ := exists_homotopy deck (· true) (by ext; simp [deck]) (fun a b => by ext v c; cases c <;> simp [deck] <;> omega)
    (by simp [deck, add_comm]) (carrier P) (fun s _ h => ⟨h.1, fun v m c => (h.2 v m c).imp fun _ => .imp_left (@s _)⟩)
    (fun a l k h => ⟨h.1.map a, List.forall_mem_map.2 fun v m c => let ⟨w, n, e⟩ := h.2 v m c; ⟨_, List.mem_map_of_mem n, e.add_right _⟩⟩) fills_carrier (P true * P false)
  refine ⟨H, zero, map, mem, fun l h => eq l fun k s => ?_⟩
  have h : Clique P k := fun v m w n => h v (s m) w (s n)
  exact ⟨⟨h, fun v m _ => ⟨v, m, rfl⟩⟩, h.map _, List.forall_mem_map.2 fun v m c => ⟨v, m, modEq_deck v c⟩⟩

end SteinbergForms.Unitary.Flow

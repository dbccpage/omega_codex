import Gln.GaussianModel.Ramanujan.Descent.LineDescent

noncomputable section

namespace RamanujanBound.Descent

open CategoryTheory Limits Set

@[ext] structure Cube (s : ℕ) where
  side : Fin s → Option Bool

namespace Cube

variable {s : ℕ}

instance : Preorder (Cube s) where
  le u v := ∀ i b, u.side i = some b → v.side i = some b
  le_refl _ _ _ := id
  le_trans _ _ _ h k i b e := k i b (h i b e)

theorem le_def {u v : Cube s} : u ≤ v ↔ ∀ i b, u.side i = some b → v.side i = some b := .rfl

def corner : Cube s := ⟨fun _ => some true⟩

structure Step (i : Fin s) (u v : Cube s) : Prop where
  zero : u.side i = none
  later : ∀ j > i, u.side j = some true
  update : ∃ b, v.side = Function.update u.side i (some b)

theorem Step.le {i : Fin s} {u v : Cube s} (h : Step i u v) : u ≤ v := fun j b e => by
  obtain ⟨z, -, _, k⟩ := h
  rwa [k, Function.update_of_ne (by grind)]

abbrev cons (a : Option Bool) (v : Cube s) : Cube (s + 1) := ⟨Fin.cons a v.side⟩

abbrev face (a : Option Bool) : Cube s ⥤ Cube (s + 1) where
  obj := cons a
  map f := homOfLE (Fin.cases (fun _ => id) f.le)

def edge (b : Bool) : face (s := s) none ⟶ face (some b) where
  app _ := homOfLE (Fin.cases (by simp) fun _ _ => id)

theorem cons_corner : cons (some true) (corner : Cube s) = corner := Cube.ext (funext (Fin.cases rfl fun _ => rfl))

theorem step_zero (b : Bool) : Step 0 (cons none (corner : Cube s)) (cons (some b) corner) :=
  ⟨rfl, Fin.cases (by simp) fun _ _ => rfl, b, by simp⟩

theorem Step.cons {i : Fin s} {u v : Cube s} (h : Step i u v) (a : Option Bool) : Step i.succ (cons a u) (cons a v) :=
  ⟨h.zero, Fin.cases (by simp) fun j l => h.later j (by simpa using l), h.update.imp fun b e => by simp [e]⟩

end Cube

open Cube

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D] {σ : Stability D} {s : ℕ}

def Tight (σ : Stability D) (X : Cube s ⥤ D) (η : Fin s → ℝ) : Prop := ∀ i u v (f : u ⟶ v), Step i u v → σ.mass (cone (X.map f)) ≤ η i

def weight (c : ℝ) : ℕ → ℝ → ℕ → ℝ
  | 0, δ, _ => 1 / δ
  | s + 1, δ, R => (Finset.range (R + 1)).sup' (by simp) fun r =>
    (1 + 96 / δ) * max 20 (39 * (13 * c + 1) ^ r * (1 + c) * weight c s (δ / (4 * (1 + c) * (r + 1))) R)

theorem weight_pos (c : ℝ) (s : ℕ) {δ : ℝ} (h : 0 < δ) (R : ℕ) : 0 < weight c s δ R := by
  cases s with
  | zero => rw [weight]; positivity
  | succ s => rw [weight, Finset.lt_sup'_iff]; exact ⟨0, by simp, by positivity⟩

theorem descent {c δ a : ℝ} (hc : 0 ≤ c) (hδ : δ ∈ Ioc 0 1) (ha : 0 ≤ a) (L : Fin s → Line σ c) (R : Fin s → ℕ) (ρ : ℕ → ℕ)
    (hρ : ∀ (j : Fin s) (i : ℕ), j < i → R j ≤ ρ i) (S : Fin s → Bool → D → Prop) (hS : ∀ i b, Hereditary σ (S i b))
    (up : ∀ i b j E, S i b E → S i b ((L j).up.obj E)) (sep : ∀ i A B, S i true A → S i false B → (L i).Apart (R i) A B)
    (ζ : ℕ → D → ℝ) (add : TriAdditive (ζ 0)) (next : ∀ (i : Fin s) E, ζ (i + 1) E = ζ i E - ζ i ((L i).up.obj E))
    (first : ∀ E, |ζ 0 E| ≤ a * σ.mass E) (last : ∀ E, weight c s δ (ρ s) * ζ s E ≤ a * σ.mass E) :
    ∃ G, IsWeightedConeMassSumCost σ G ∧ (∀ X η, 0 ≤ η → Tight σ X η → G X ≤ a * ∑ i : Fin s, weight c s δ (ρ i) * η i) ∧
      ∀ X : Cube s ⥤ D, (∀ v i b, v.side i = some b → S i b (X.obj v)) → ζ 0 (X.obj corner) ≤ a * δ * σ.mass (X.obj corner) + G X := by
  induction s generalizing δ a ρ ζ with
  | zero =>
    refine ⟨_, .zero, by simp, fun X _ => ?_⟩
    have := last (X.obj corner)
    rw [weight, one_div, inv_mul_le_iff₀ hδ.1] at this; linarith
  | succ s ih =>
    obtain ⟨δ0, δ1⟩ := hδ
    let δ' := δ / (4 * (1 + c) * (R 0 + 1))
    have r0 := (R 0).cast_nonneg (α := ℝ)
    have pos : 0 < δ' := by positivity
    have k1 : 1 ≤ (13 * c + 1) ^ R 0 := one_le_pow₀ (by linarith)
    have big i (h : 0 < i) : (1 + 96 / δ) * (39 * (13 * c + 1) ^ R 0 * (1 + c) * weight c s δ' (ρ i)) ≤ weight c (s + 1) δ (ρ i) := by
      rw [weight]
      exact (Finset.le_sup'_iff _).2 ⟨R 0, Finset.mem_range_succ_iff.2 (hρ 0 i h), mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)⟩
    have big0 : (1 + 96 / δ) * 20 ≤ weight c (s + 1) δ (ρ 0) := by
      rw [weight]
      exact Finset.le_sup'_of_le _ (b := 0) (by simp) (mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity))
    have z1 : ∀ E, ζ 1 E = ζ 0 E - ζ 0 ((L 0).up.obj E) := next 0
    obtain ⟨G, cost, small, H⟩ := ih (δ := δ') (a := (1 + c) * a) ⟨pos, div_le_one_of_le₀ (by nlinarith [mul_nonneg hc r0]) (by positivity)⟩
      (by positivity) (fun i => L i.succ) (fun i => R i.succ) (fun i => ρ (i + 1)) (fun j i l => hρ _ _ (by simpa)) (fun i => S i.succ)
      (fun _ => hS _) (fun _ _ _ => up _ _ _) (fun _ => sep _) (fun i => ζ (i + 1)) (funext z1 ▸ add.sub (add.comp (L 0).up))
      (fun i => next i.succ) (fun E => by
        rw [z1]; linarith [abs_sub (ζ 0 E) (ζ 0 ((L 0).up.obj E)), first E, first ((L 0).up.obj E), mul_le_mul_of_nonneg_left ((L 0).mass_le E) ha])
      fun E => by
        have p := weight_pos c s pos (ρ (s + 1))
        have m := σ.mass_nonneg E
        obtain n | n := le_total (ζ (s + 1) E) 0
        · exact (mul_nonpos_of_nonneg_of_nonpos p.le n).trans (by positivity)
        have : 1 * (1 * 1 * 1 * weight c s δ' (ρ (s + 1))) ≤ _ := le_trans (by gcongr <;> simp <;> positivity) (big (s + 1) s.succ_pos)
        linarith [last E, mul_le_mul_of_nonneg_right this n, mul_nonneg hc (mul_nonneg ha m)]
    let l := (1 + c) * a * δ'
    have hl : 2 * R 0 * l ≤ a * δ / 2 := calc
      _ ≤ 2 * (R 0 + 1) * l := by gcongr; simp
      _ = _ := by simp only [l, δ']; field_simp; ring
    have B : Bounds (L 0) (fun (v : Cube s) E => ∀ i b, v.side i = some b → S i.succ b E) corner G (ζ 0) a l :=
      ⟨hc, ha, by positivity, cost, fun _ => .forall fun _ => .forall fun _ => .forall fun _ => hS _ _, fun _ _ h i b e => up _ _ _ _ (h i b e),
        add, first, fun Y h => z1 _ ▸ H Y h⟩
    refine ⟨_, ((((IsWeightedConeMassSumCost.single ((edge true).app corner)).add (.single ((edge false).app corner))).mul (w := 9 * a + 2 * R 0 * l) (by positivity)).add
      ((((cost.comp (face none)).add (cost.comp (face (some true)))).add (cost.comp (face (some false)))).mul (w := 13 * (13 * c + 1) ^ R 0)
        (by positivity))).mul (w := 1 + 12 / (δ / 8)) (by positivity), fun X η p t => ?_, fun X h => ?_⟩
    · have f e := small (face e ⋙ X) (fun i => η i.succ) (fun _ => p _) fun i u v f k => t _ _ _ _ (k.cons e)
      have e b := t 0 _ _ ((edge b).app corner) (step_zero b)
      have p0 : 0 ≤ η 0 := p 0
      calc _ ≤ (1 + 12 / (δ / 8)) * (10 * a * (η 0 + η 0) + 13 * (13 * c + 1) ^ R 0 *
            (3 * ((1 + c) * a * ∑ i : Fin s, weight c s δ' (ρ (i + 1)) * η i.succ))) := by
            gcongr _ * (?_ * ?_ + _ * ?_)
            exacts [add_nonneg (σ.mass_nonneg _) (σ.mass_nonneg _), by nlinarith, add_le_add (e _) (e _), by linarith [f none, f (some true), f (some false)]]
        _ = a * ((1 + 96 / δ) * 20 * η 0 + ∑ i : Fin s, (1 + 96 / δ) * (39 * (13 * c + 1) ^ R 0 * (1 + c) * weight c s δ' (ρ (i + 1))) * η i.succ) := by
            simp only [mul_assoc, ← Finset.mul_sum]; field_simp; ring
        _ ≤ _ := by
            rw [Fin.sum_univ_succ]
            gcongr _ * (?_ * _ + ∑ i, ?_ * _) with i
            exacts [big0, p _, big _ i.1.succ_pos]
    · rw [← cons_corner]
      refine (B.roof (edge true) (edge false) (S' := fun v E => ∀ i b, v.side i = some b → S i b E)
        (fun _ => .forall fun _ => .forall fun _ => .forall fun _ => hS _ _) (fun _ _ h i => h i.succ) (fun _ _ h i => h i.succ)
        (fun _ _ h i => h i.succ) (w := δ / 8) ⟨by positivity, by linarith⟩ (fun _ _ h k => sep 0 _ _ (h 0 _ rfl) (k 0 _ rfl)) X h).trans ?_
      gcongr ?_ * _ + _
      exacts [σ.mass_nonneg _, by linarith]

end RamanujanBound.Descent

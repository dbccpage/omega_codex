import Gln.GaussianModel.Ramanujan.Pigeonhole.Defs

noncomputable section
namespace RamanujanBound
open GaussianFoundations Lin.Sub

variable {L : Lin} {ι κ μ γ : Type} [Finite ι] [Finite κ] [Finite μ] [Finite γ]

@[simp] theorem axes_univ : (axes .univ : L.Sub ι) = ⊤ := by ext; simp
@[simp] theorem axes_empty : (axes ∅ : L.Sub ι) = ⊥ := by ext; simp [funext_iff]

@[gcongr] theorem axes_mono {A B : Set ι} (l : A ⊆ B) : (axes A : L.Sub ι) ≤ axes B :=
  fun _ h => mem_axes.2 fun i n => mem_axes.1 h i fun k => n (l k)

theorem axes_inter (A B : Set ι) : (axes (A ∩ B) : L.Sub ι) = axes A ⊓ axes B := by
  ext; simp only [mem_axes, mem_inf]; grind

theorem axes_mem (P : Class L) (A : Set ι) : P (axes A) := P.comap P.bot

def diag (X : ι → L.Sub Unit) : L.Sub ι := inter fun i => (X i).comap (.pull fun _ => i)

@[simp] theorem mem_diag {X : ι → L.Sub Unit} {x} : x ∈ diag X ↔ ∀ i, (fun _ => x i) ∈ X i := by simp [diag]

theorem diag_mem (P : Class L) {X : ι → L.Sub Unit} (h : ∀ i, P (X i)) : P (diag X) := P.inter fun i => P.comap (h i)

theorem axes_eq_diag (A : Set ι) [DecidablePred (· ∈ A)] : (axes A : L.Sub ι) = diag fun i => if i ∈ A then ⊤ else ⊥ := by
  ext x; rw [mem_axes, mem_diag]; exact forall_congr' fun i => by split <;> simp [*, funext_iff]

variable [Ranked L] (x y z : GaussianFoundations.Flag (L.Sub ι))

@[simp] theorem normalisedDist_nonneg : 0 ≤ normalisedDist y z := div_nonneg (by simp) (by positivity)
@[simp] theorem normalisedDist_self : normalisedDist y y = 0 := by simp [normalisedDist]
theorem normalisedDist_comm : normalisedDist y z = normalisedDist z y := by rw [normalisedDist, Flag.d2_comm, normalisedDist]
theorem normalisedDist_sq : normalisedDist y z ^ 2 = y.d2 z ^ 2 / Nat.card ι := by rw [normalisedDist, div_pow, Real.sq_sqrt (by positivity)]

theorem normalisedDist_triangle : normalisedDist x z ≤ normalisedDist x y + normalisedDist y z := by
  simp only [normalisedDist, ← add_div]; gcongr; exact Flag.d2_triangle ..

theorem normalisedDist_le_normalisedDist {y z y' z' : GaussianFoundations.Flag (L.Sub ι)} (h : y.d2 z ≤ y'.d2 z') : normalisedDist y z ≤ normalisedDist y' z' := by
  unfold normalisedDist; gcongr

theorem d2_eq_normalisedDist [Nonempty ι] : y.d2 z = √(Nat.card ι) * normalisedDist y z := by
  have := Nat.card_pos (α := ι)
  rw [normalisedDist, mul_div_cancel₀]; positivity

theorem normalisedDist_map {g : Flag.Map (L.Sub ι) (L.Sub ι)} (h : g.IsEmb) : normalisedDist (y.map g) (z.map g) = normalisedDist y z := by
  rw [normalisedDist, h.d2, normalisedDist]

theorem isEmb_moveMap (e : ι ≃ κ) : (moveMap (L := L) e).IsEmb := ⟨⟨rk_reindex e⟩, fun _ _ => rfl⟩

@[simp] theorem moveMap_apply (e : ι ≃ κ) (X : L.Sub ι) : moveMap e X = X.reindex e := rfl
@[simp] theorem repMap_apply (X : L.Sub ι) : repMap κ X = X.right κ := rfl

@[simp] theorem normalisedDist_move (e : ι ≃ κ) : normalisedDist (move e y) (move e z) = normalisedDist y z := by
  rw [normalisedDist, move, move, (isEmb_moveMap e).d2, ← Nat.card_congr e, normalisedDist]

@[simp] theorem mean_move (e : ι ≃ κ) : (move e y).mean = y.mean := (isEmb_moveMap e).mean y
@[simp] theorem pair_move (e : ι ≃ κ) : (move e y).pair (move e z) = y.pair z := (isEmb_moveMap e).pair y z
@[simp] theorem move_refl : move (.refl ι) y = y := by ext; simp
theorem move_move (e : ι ≃ κ) (e' : κ ≃ μ) : move e' (move e y) = move (e.trans e') y := by ext; simp
@[simp] theorem move_zero (e : ι ≃ κ) : move (L := L) e 0 = 0 := Flag.map_zero _
@[simp] theorem rep_zero : rep κ (0 : GaussianFoundations.Flag (L.Sub ι)) = 0 := Flag.map_zero _

theorem move_observable (e : ι ≃ κ) (f : κ → ℝ) : move (L := L) e (obs fun i => f (e i)) = obs f := by
  ext; simp [e.surjective.forall]

theorem repeat_observable (f : ι → ℝ) : rep (L := L) κ (obs f) = obs fun p => f p.2 := by ext; simp

theorem move_rep (ρ : κ ≃ γ) (e : ι ≃ μ) : move (ρ.prodCongr e) (rep κ y) = rep γ (move e y) := by
  ext; simp [ρ.surjective.forall]

theorem rep_rep : rep κ (rep γ y) = move (.prodAssoc ..) (rep (κ × γ) y) := by ext; simp

theorem scales_repMap [Nonempty κ] : (repMap κ : Flag.Map (L.Sub ι) _).Scales (Nat.card κ) := ⟨mod_cast Nat.card_pos, rk_right⟩

theorem repMap_inf (X Y : L.Sub ι) : repMap κ (X ⊓ Y) = repMap κ X ⊓ repMap κ Y := by ext; simp [forall_and]

theorem mean_rep [Nonempty κ] : (rep κ y).mean = Nat.card κ * y.mean := scales_repMap.mean y

theorem pair_rep [Nonempty κ] : (rep κ y).pair (rep κ z) = Nat.card κ * y.pair z := scales_repMap.pair_eq fun _ _ => repMap_inf ..

@[simp] theorem normalisedDist_rep [Nonempty κ] : normalisedDist (rep κ y) (rep κ z) = normalisedDist y z := by
  have := Nat.card_pos (α := κ)
  rw [← sq_eq_sq₀ (by simp) (by simp), normalisedDist_sq, normalisedDist_sq, rep, rep, scales_repMap.d2_sq_eq fun _ _ => repMap_inf .., Nat.card_prod,
    Nat.cast_mul, mul_div_mul_left]
  positivity

variable {y}

theorem isBdd_iff : IsBdd y ↔ ∃ a b, .const a ≤ y ∧ y ≤ .const b := by
  refine ⟨fun ⟨B, h, k⟩ => ⟨-B, B, fun t => ?_, fun t => ?_⟩, fun ⟨a, b, h, k⟩ => ⟨|a| + |b| + 1, ?_, ?_⟩⟩
  · simp only [Flag.const_apply]; split
    exacts [h ▸ y.antitone ‹_›, bot_le]
  · simp only [Flag.const_apply]; split
    exacts [le_top, k ▸ y.antitone (by linarith)]
  · simpa [Flag.const_apply, show -1 + (-|b| + -|a|) ≤ a by grind] using h (-(|a| + |b| + 1))
  · simpa [Flag.const_apply, show ¬|a| + |b| + 1 ≤ b by grind] using k (|a| + |b| + 1)

theorem IsBdd.map {L' : Lin} [Ranked L'] (h : IsBdd y) (f : Flag.Map (L.Sub ι) (L'.Sub κ)) : IsBdd (y.map f) :=
  h.imp fun _ h => by simp [h]

end RamanujanBound

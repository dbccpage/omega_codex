import Gln.GaussianModel.SteinbergForms.Local.AbsoluteValueTubes

noncomputable section
namespace SteinbergForms.Local
open SteinbergRankThree SteinbergRankThree.Half Filter Topology Set
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf SteinbergForms.Leaf.Roots
variable {S T : Type} {Y : Set S} {C D K L : ℝ}

section
variable {U V W : ℝ → Set T}

variable (C K U V) in
def Shift : Prop := ∀ s ∈ Icc 0 K, U (s + C) ⊆ V s

variable (C K U V) in
def Alike : Prop := Shift C K U V ∧ Shift C K V U

theorem Shift.refl (h : Antitone U) (p : 0 ≤ C) : Shift C K U U := fun _ _ => h (by linarith)
theorem Shift.mono (h : Shift C K U V) (a : Antitone U) (l : C ≤ D) : Shift D K U V := fun s m => (a (by linarith)).trans (h s m)
theorem Shift.of_le (h : Shift C K U V) (l : L ≤ K) : Shift C L U V := fun s m => h s ⟨m.1, m.2.trans l⟩

theorem Shift.trans (a : Shift C (K + D) U V) (b : Shift D K V W) (p : 0 ≤ D) : Shift (D + C) K U W := fun s m =>
  add_assoc s D C ▸ (a _ ⟨by linarith [m.1], by linarith [m.2]⟩).trans (b s m)

theorem Alike.trans (a : Alike C (K + D) U V) (b : Alike D (K + C) V W) (p : 0 ≤ C) (q : 0 ≤ D) : Alike (C + D) K U W :=
  ⟨add_comm D C ▸ a.1.trans (b.1.of_le (by linarith)) q, b.2.trans (a.2.of_le (by linarith)) p⟩

theorem Alike.mono (h : Alike C K U V) (a : Antitone U) (b : Antitone V) (l : C ≤ D) : Alike D K U V := ⟨h.1.mono a l, h.2.mono b l⟩

theorem Alike.image (h : Alike C K U V) (f : T → S) : Alike C K (f '' U ·) (f '' V ·) := ⟨fun s m => image_mono (h.1 s m), fun s m => image_mono (h.2 s m)⟩

end

variable [SteinbergRankThree.Datum] {n : ℕ} {U : S → ℝ → Set (Pt (Fin n))}

variable (Y U C) in
structure Steady : Prop where
  anti : ∀ y ∈ Y, Antitone (U y)
  bdd : ∀ y ∈ Y, ∃ r < 1, ∀ x ∈ U y C, ‖x‖ ≤ r
  periodic (K : ℝ) : ∀ᶠ k in atTop, ∀ y ∈ Y, ∀ s ≤ K, Periodic k (U y s)

theorem Steady.mono (h : Steady Y C U) (l : C ≤ D) : Steady Y D U :=
  { h with bdd y m := (h.bdd y m).imp fun _ => .imp_right fun k x i => k x (h.anti y m l i) }

theorem IsCut.bdd {α} {u : α → S → Cl} (h : IsCut Y u U C) : ∀ y ∈ Y, ∃ r < 1, ∀ x ∈ U y (C + C), ‖x‖ ≤ r := fun y m =>
  let ⟨_, _, _, _, _, _, _, R, l, H⟩ := h; ⟨R, l, fun x i => (((H y m C le_rfl x).1 i).elim (H y m C le_rfl x).2).2.1⟩

theorem apply_eq_of_coordAt {ι} {x y : Pt ι} {k} (e : coordAt k y = coordAt k x) {a : ℚ_[ℓ]} (l : ‖a‖ ≤ (ℓ : ℝ) ^ k) (i) : y i a = x i a := by
  have := apply_le (y i - x i) (a := a) (b := (ℓ : ℚ_[ℓ])⁻¹ ^ k) (by simpa)
  rwa [norm_sub_apply, norm_sub_apply, sub_left_inj.1 (congrFun e i), sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at this

theorem eventually_level (a : ℚ_[ℓ]) : ∀ᶠ k : ℕ in atTop, ‖a‖ ≤ (ℓ : ℝ) ^ k := (tendsto_pow_atTop_atTop_of_one_lt one_lt_p).eventually_ge_atTop _

theorem Steady.image (h : Steady Y C U) (b : GL (Fin n) ℚ_[ℓ]) : Steady Y C fun y s => act b.1 '' U y s where
  anti y m _ _ l := image_mono (h.anti y m l)
  bdd y m := let ⟨_, l, k⟩ := h.bdd y m; (exists_act_bdd b.1 l).imp fun _ => .imp_right fun H => forall_mem_image.2 fun x i => H x (k x i)
  periodic K := by
    obtain ⟨k, H⟩ := (h.periodic K).exists
    filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => eventually_level (b⁻¹.1 i j * (ℓ : ℚ_[ℓ])⁻¹ ^ k)] with t l y m s o
    rw [image_act]
    exact fun x i z e => H y m s o _ i _ (funext fun i => by simp only [coordAt, act_apply, Roots.sum_apply, Roots.smul_apply, apply_eq_of_coordAt e (l i _)])

theorem le_of_apply_le {x : Roots ℂ_[ℓ]} {s : ℝ} (l : 1 ≤ s) (h : ‖x 1 - 1‖ ≤ (ℓ : ℝ) ^ (-s)) : ‖x‖ ≤ (ℓ : ℝ)⁻¹ := by
  simpa using (apply_le_iff le_rfl).1 (h.trans (by rw [← Real.rpow_neg_one, p_rpow_le]; linarith))

theorem steady_far (b : GL (Fin n) ℚ_[ℓ]) (o) {r} (p : 0 < r) (l : 1 ≤ C) (k : r ≤ C) : Steady Y C fun _ => farTube b.1 o r := by
  refine Steady.image (U := fun _ s => {x | ‖x o 1 - 1‖ ≤ (ℓ : ℝ) ^ (-(s / r)) ∧ ∀ i ≠ o, ‖x i 1 - 1‖ ≤ (ℓ : ℝ) ^ (-s)})
    ⟨fun _ _ s t l x m => ⟨le_trans m.1 (by simpa [div_le_div_iff_of_pos_right p]), fun i e => (m.2 i e).trans (by simpa)⟩,
    fun _ _ => ⟨_, inv_p_lt, fun x m => (pi_norm_le_iff_of_nonneg inv_p_pos.le).2 fun i => ?_⟩, fun _ => ?_⟩ b
  · obtain rfl | e := eq_or_ne i o; exacts [le_of_apply_le ((one_le_div p).2 k) m.1, le_of_apply_le l (m.2 i e)]
  · filter_upwards [eventually_level 1] with k l _ _ s _ x m y e; simpa only [mem_ofPred, apply_eq_of_coordAt e l] using m

end SteinbergForms.Local

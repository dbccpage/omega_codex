import Gln.GaussianModel.Foundations.Lines.Frobenius.Lift

namespace GaussianFoundations.Lines.Frobenius
open Set

section
variable {Λ L : Type} [CompleteLattice L] [Legs Λ L] {i j : Λ} {X Y C K V : L} {s δ : ℝ}

theorem le_of_disjoint (S : Set Λ) (d : Disjoint C X) (c : Y ≤ C ⊔ V) (x : Y ≤ X ⊔ V) (hC : Lies S C := by legs)
    (hX : Lies S X := by legs) (hV : Lies Sᶜ V := by legs) : Y ≤ V := by
  have := le_inf c x
  rwa [← Exact.inf_sup S hC hX hV, d.eq_bot, bot_sup_eq] at this

theorem disjoint_strip (G : Graded L i) (H : Graded L j) (h : i ≠ j) (d : ∀ a b, b - a ≤ δ → Disjoint (H.deg b ⊓ H.x a) K)
    (hK : Lies {i}ᶜ K := by legs) : Disjoint (G.strip H s (s + δ)) K := by
  set V : ℕ → Set (ℝ × ℝ) := fun n => {p | s ≤ p.1 + p.2 ∧ p.1 + p.2 + 1 / (n + 1) < s + δ}
  have mV (n) : MeasurableSet (V n) := by unfold V; borel
  have cover : G.strip H s (s + δ) ≤ ⨆ n, G.plane H h (V n) := by
    rw [← G.plane_strip H h, ← Grading.iUnion]
    refine Grading.mono _ fun p m => ?_
    obtain ⟨n, l⟩ := exists_nat_one_div_lt (sub_pos.2 m.2)
    exact mem_iUnion.2 ⟨n, m.1, by linarith⟩
  have mono : Monotone fun n => G.plane H h (V n) := fun m n l => Grading.mono _ fun p m => ⟨m.1, lt_of_le_of_lt (by gcongr) m.2⟩
  refine Disjoint.mono_left cover (Disjoint.symm ?_)
  rw [disjoint_iff, inf_iSup_directed _ mono.directed_le, iSup_eq_bot]
  intro n
  set γ : ℝ := 1 / (n + 1)
  have hom := ((G.plane_fst H h).respects_of_lies K).inf ((G.plane H h).respects_part Prod.fst (V n))
  have e := Grading.Splits.inf_iUnion fun m : ℤ => hom.splits (Ico (m • γ) ((m + 1) • γ))
  rw [← preimage_iUnion, iUnion_Ico_zsmul (by positivity), preimage_univ, Grading.univ, inf_top_eq] at e
  rw [e, iSup_eq_bot]
  intro m
  rw [inf_assoc, ← Grading.inter _ _ _]
  refine ((d (s - (m + 1) * γ) (s + δ - (m + 1) * γ) (by linarith)).mono_left ?_).symm.eq_bot
  rw [← H.grading_Ico, (G.plane_snd H h).eq _]
  refine Grading.mono _ fun p ⟨⟨a, b⟩, c, d⟩ => ?_
  simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one] at c d
  constructor <;> linarith

end

variable {N L : Type} [CompleteLattice L] [Legs (N × Fin 8) L] {r : N} (A : Line L r) {k l : Fin 8} {Y : L} {u v c w : ℝ}

noncomputable abbrev pl := (A.tripod 0).plane (A.tripod 1).1

theorem mk_zero_ne_mk_one : (r, (0 : Fin 8)) ≠ (r, 1) := by simp

theorem le_sup_iff {I J : Set ℝ} (hI : IsClosed I) (hJ : IsClosed J) :
    Y ≤ (A.tripod 0).grading I ⊔ (A.tripod 1).grading J ↔ ∀ p ∈ (pl A).terms Y, p.1 ∈ I ∨ p.2 ∈ J := by
  rw [((A.tripod 0).plane_fst (A.tripod 1).1 mk_zero_ne_mk_one).eq I, ((A.tripod 0).plane_snd (A.tripod 1).1 mk_zero_ne_mk_one).eq J, ← Grading.union,
    ← Grading.terms_subset_iff _ ((hI.preimage continuous_fst).union (hJ.preimage continuous_snd))]
  rfl

theorem le_deg_sup_deg : Y ≤ (A.tripod 0).deg u ⊔ (A.tripod 1).deg v ↔ ∀ p ∈ (pl A).terms Y, p.1 ≤ u ∨ p.2 ≤ v := by
  simpa using le_sup_iff A (Y := Y) (isClosed_Iic (a := u)) (isClosed_Iic (a := v))

theorem le_x_sup_deg : Y ≤ (A.tripod 0).x u ⊔ (A.tripod 1).deg v ↔ ∀ p ∈ (pl A).terms Y, u ≤ p.1 ∨ p.2 ≤ v := by
  simpa using le_sup_iff A (Y := Y) (isClosed_Ici (a := u)) (isClosed_Iic (a := v))

variable {A} {a b : A.Point}

theorem le_total_iff (h : k ≠ l) : Y ≤ total (a.step k) (b.step l) c ↔ ∀ u, Y ≤ a.step k u ⊔ b.step l (c - u) := by
  rw [← le_iInf_iff]
  exact iff_of_eq (congrArg _ ((a.graded k).total_x_eq_iInf (b.graded l) (by legs) c))

theorem le_sup_of_total (h : Y ≤ total (a.step k) (b.step l) c) (u v : ℝ) (m : u + v ≤ c := by linarith) : Y ≤ a.step k u ⊔ b.step l v :=
  h.trans (total_le_sup (a.flag k).anti (b.flag l).anti m)

theorem le_total_of_total (h : Y ≤ total (a.step k) (b.step l) c) (m : u ≤ c := by linarith) : Y ≤ total (a.step k) (b.step l) u :=
  h.trans (((a.flag k).total (b.flag l)).anti m)

theorem disjoint_steps (h : a ≠ b) (l : w - u ≤ v := by linarith) : Disjoint ((A.tripod k).deg w ⊓ a.step k u) (b.step k v) :=
  ((A.about a b h).tripod k).disjoint_piece l

variable [Infinite A.Point]

theorem exists_translate (k l : Fin 8) (β : A.Point) (Y : L) (h : k ≠ l := by decide) : ∃ Z, Lies {(r, k), (r, l)} Z ∧
    ∀ V, Lies {(r, l)} V → (∀ t, Z ≤ (A.tripod k).deg t ⊔ V ↔ Y ≤ (A.tripod k).deg t ⊔ V) ∧
      ∀ (a : A.Point) c, Z ≤ (a + β).step k c ⊔ V ↔ Y ≤ a.step k c ⊔ V := by
  obtain ⟨g, e⟩ := Line.exists_symmetry one_ne_zero β k {(r, l)}
  refine ⟨g.image Y, g.lies_image Y, fun V m => ⟨fun t => ?_, fun a c => ?_⟩⟩
  · exact g.image_le_iff e.top le_top (g.sup (e.deg t) (g.passive e.top V))
  · simpa using g.image_le_iff e.top (le_top (a := Y)) (g.sup (e.step a c) (g.passive e.top V))

theorem exists_reverse (hw : Y ≤ (A.tripod 1).deg w) : ∃ Z, Lies {(r, 0), (r, 1)} Z ∧ (Z = ⊥ ↔ Y = ⊥) ∧
    (∀ p ∈ (pl A).terms Z, (p.1, w - p.2) ∈ (pl A).terms Y) ∧
    ∀ (a b : A.Point) c, b ≠ 0 → Y ≤ total (a.step 0) (b.step 1) c → Z ≤ total (a.step 0) (b⁻¹.step 1) c := by
  obtain ⟨g, e, inv⟩ := A.exists_reversal w 1 {(r, 0)}
  have key {X X' : L} (V : L) (m : g ((A.tripod 1).deg w ⊓ X) ((A.tripod 1).deg w ⊓ X')) (_ : Lies {(r, 1)} X) (_ : Lies {(r, 1)} X')
      (_ : Lies {(r, 0)} V) (l : Y ≤ V ⊔ X) : g.image Y ≤ V ⊔ X' := by
    rw [sup_comm] at l ⊢
    exact (g.image_le_iff_of_inf e.whole hw (g.sup_passive e.whole m V)).2 l
  refine ⟨g.image Y, by legs, g.image_eq_bot_iff e.whole hw, fun p m => ?_, fun a b c n l => ?_⟩
  · rw [Graded.mem_terms] at m ⊢
    refine fun δ pos l => m δ pos (key _ ?_ (by legs) (by legs) (by legs) l)
    have d (a b) : (A.tripod 1).deg w ⊓ ((A.tripod 1).deg a ⊔ (A.tripod 1).x b) =
        (A.tripod 1).deg w ⊓ (A.tripod 1).deg a ⊔ (A.tripod 1).deg w ⊓ (A.tripod 1).x b := by
      simpa [Grading.union] using ((A.tripod 1).grading.splits_part (Iio a) (Iio w)).inf_union (Ici b)
    rw [d, d, sup_comm]
    convert g.sup (e.x (w - p.2 + δ)) (e.deg (w - p.2 - δ)) using 4 <;> ring
  · rw [le_total_iff (by decide)] at l ⊢
    exact fun u => key _ (inv b n _) (by legs) (by legs) (by legs) (l u)

end GaussianFoundations.Lines.Frobenius

import Gln.Motives.AbelianVarieties.Shtukas.Positivity.GraphAtEveryDepth
open scoped FiniteCoverTheory.Flags

set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Positive.Flags
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Topology Fibre Index
variable [NoisesExist] [StateTheory] [HeightAverageLaws] {W : HeightedPlaceSystem} {I : Index} {m : Motive}
  {D : Flags W I m} {p τ : ℕ} {φ : W.Fibre I} {s s' : I → ℝ} {c : I → ℤ} {y y' : φ.E D.X} {a a' : I → Fin D.k → ℝ}

variable (D φ) in
def lin (w : I → Fin D.k → ℤ) := φ.hom fun i => ∑ l, w i l • D.yr l i

theorem lin_eq (w : I → Fin D.k → ℤ) (y) : D.lin φ w y = ∑ l, times φ (w · l) (φ.hom (D.yr l) y) := by
  rw [lin, hom_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [times, hom_hom]; rfl

theorem lin_add (w w' : I → Fin D.k → ℤ) (y) : D.lin φ (w + w') y = D.lin φ w y + D.lin φ w' y := by
  simp only [lin, ← hom_add]
  exact hom_ext (by simp [add_smul, Finset.sum_add_distrib]) _

theorem times_lin (b : I → ℤ) (w : I → Fin D.k → ℤ) (y) :
    times φ b (D.lin φ w y) = D.lin φ (fun i l => b i * w i l) y := by
  simp only [lin, times, hom_hom]
  exact hom_ext (by simp [mul_smul, Finset.smul_sum, mul_left_comm]) _

variable (D φ) in
structure Ann (c : I → ℤ) (τ : ℕ) (y : φ.E D.X) (a : I → Fin D.k → ℝ) : Prop where
  le : τ + 24 ≤ 4 * D.top
  size : I.IntSize c 12
  real : y ∈ D.real φ (τ + 3)
  small (l) : I.Negligible (a · l)
  mem : D.lin φ (fun i l => round (c i * a i l)) y ∈ φ.N (D.β (τ + 12))

theorem round_error (b : I → ℝ) : I.Negligible fun i => round (b i) - b i :=
  (SizeLE.const (1 / 2)).of_le (.of_forall fun i => by rw [abs_sub_comm]; exact abs_sub_round _)

theorem orthogonal_small {Θ : I → Matrix (Fin D.k) (Fin D.k) ℝ} (o : ∀ i, (Θ i).transpose * Θ i = 1) (l l') :
    I.Negligible (Θ · l l') := (SizeLE.const 1).of_le <| .of_forall fun i => by
  have := congrFun₂ (o i) l' l'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at this
  rw [abs_le_one_iff_mul_self_le_one, ← this]
  exact Finset.single_le_sum (f := fun l => Θ i l l' * Θ i l l') (fun _ _ => mul_self_nonneg _) (Finset.mem_univ l)

theorem Ann.sub (k : D.Ann φ c τ y a) (k' : D.Ann φ c τ y' a) : D.Ann φ c τ (y - y') a :=
  ⟨k.le, k.size, sub_mem k.real k'.real, k.small, by rw [map_sub]; exact sub_mem k.mem k'.mem⟩

theorem Ann.congr (k : D.Ann φ c τ y a) (e : ∀ᶠ i in I.𝒰, ∀ l, a i l = a' i l) : D.Ann φ c τ y a' := by
  refine ⟨k.le, k.size, k.real, fun l => (k.small l).congr (e.mono fun _ e => e l), ?_⟩
  convert k.mem using 2
  exact hom_congr (e.mono fun _ e => by simp only [e])

namespace Basic
variable (h : D.Basic p)
include h

theorem lin_mem {w : I → Fin D.k → ℤ} {b : ℕ} (hy : y ∈ D.real φ τ) (le : τ + b ≤ 4 * D.top)
    (sz : ∀ l, I.SizeLE (fun i => w i l) b) : D.lin φ w y ∈ φ.N (D.β (τ + b)) := by
  rw [lin_eq]
  exact sum_mem fun l _ => h.times_β φ le (sz l) _ (mem_real.1 hy l)

theorem lin_near {w w' : I → Fin D.k → ℤ} (b : ℕ) (hy : y ∈ D.real φ (τ + 3)) (le : τ + 3 + b ≤ 4 * D.top)
    (k : D.lin φ w y ∈ φ.N (D.β (τ + 3 + b))) (sz : ∀ l, I.SizeLE (fun i => (w' i l : ℝ) - w i l) b) :
    D.lin φ w' y ∈ φ.N (D.β (τ + 3 + b)) := by
  rw [← sub_add_cancel w' w, lin_add]
  exact add_mem (h.lin_mem hy le (by simpa using sz)) k

theorem ann_of {w : I → Fin D.k → ℤ} (le : τ + 24 ≤ 4 * D.top) (hc : I.IntSize c 12) (hy : y ∈ D.real φ (τ + 3))
    (small : ∀ l, I.Negligible (a · l)) (k : D.lin φ w y ∈ φ.N (D.β (τ + 12)))
    (sz : ∀ l, I.Negligible fun i => w i l - c i * a i l) : D.Ann φ c τ y a :=
  ⟨le, hc, hy, small, h.lin_near 9 hy (by omega) k fun l =>
    ((round_error fun i => c i * a i l).sub (sz l)).cast (fun i => by ring) (by norm_num)⟩

theorem ann_add (k : D.Ann φ c τ y a) (k' : D.Ann φ c τ y a') : D.Ann φ c τ y fun i l => a i l + a' i l :=
  h.ann_of (w := (fun i l => round (c i * a i l)) + fun i l => round (c i * a' i l)) k.le k.size k.real
    (fun l => (k.small l).add (k'.small l)) (by rw [lin_add]; exact add_mem k.mem k'.mem) fun l =>
    ((round_error fun i => c i * a i l).add (round_error fun i => c i * a' i l)).cast (fun i => by simp; ring) le_rfl

theorem ann_mul (k : D.Ann φ c τ y a) {b : I → ℝ} (hb : I.Negligible b) : D.Ann φ c τ y fun i l => b i * a i l := by
  have le := k.le
  have sc := k.size.int_sizeLE
  have rd {b : I → ℝ} (hb : I.Negligible b) : I.SizeLE (fun i => round (c i * b i)) (12 : ℕ) :=
    (((round_error fun i => c i * b i).mono (by norm_num)).add (sc.mul_negligible hb)).cast (fun i => by ring) (by norm_num)
  refine ⟨le, k.size, k.real, fun l => hb.mul (k.small l), h.cancel_β φ (b := 12) (by omega) (by omega)
    (by simpa using k.size) _ (h.lin_mem (b := 12) k.real (by omega) fun l => rd (hb.mul (k.small l))) ?_⟩
  have := h.times_β φ (by omega) (rd hb) _ k.mem
  rw [times_lin] at this ⊢
  refine h.lin_near 21 k.real (by omega) this fun l => ?_
  exact ((((sc.mono (by norm_num)).mul_negligible (round_error fun i => c i * (b i * a i l))).sub
    ((rd hb).mul_negligible (round_error fun i => c i * a i l))).sub
    (((sc.mono (by norm_num)).mul_negligible (k.small l)).mul_negligible (round_error fun i => c i * b i))).cast
    (fun i => by push_cast; ring) (by norm_num)

theorem ann_sum {κ : Type} (t : Finset κ) {b : κ → I → ℝ} {a : κ → I → Fin D.k → ℝ} (le : τ + 24 ≤ 4 * D.top)
    (hc : I.IntSize c 12) (hy : y ∈ D.real φ (τ + 3)) (k : ∀ j, D.Ann φ c τ y (a j)) (hb : ∀ j, I.Negligible (b j)) :
    D.Ann φ c τ y fun i l => ∑ j ∈ t, b j i * a j i l := by
  classical
  induction t using Finset.induction with
  | empty => exact ⟨le, hc, hy, fun _ => .zero 0, by simp [lin]⟩
  | insert j t n ih => simpa only [Finset.sum_insert n] using h.ann_add (h.ann_mul (k j) (hb j)) ih

theorem real_of_ann {Θ : I → Matrix (Fin D.k) (Fin D.k) ℝ} (o : ∀ i, (Θ i).transpose * Θ i = 1)
    (k : ∀ l, D.Ann φ c τ y (Θ · l)) : y ∈ D.real φ τ := mem_real.2 fun l => by
  have le := (k l).le
  have e : D.Ann φ c τ y fun _ l' => if l = l' then 1 else 0 :=
    (h.ann_sum .univ le (k l).size (k l).real k fun j => orthogonal_small o j l).congr
      (.of_forall fun i l' => congrFun₂ (o i) l l')
  refine h.cancel_β φ (b := 12) (c := c) (by omega) (by omega) (by simpa using e.size) _ (mem_real.1 e.real l) ?_
  convert e.mem using 1
  rw [times, hom_hom]
  exact hom_ext (by simp [apply_ite round]) _

variable {g : I → GalQ} {Θ : I → Matrix (Fin D.k) (Fin D.k) ℝ}

theorem graph_of_turns (t : D.Turns φ c g Θ s' s) (hs' : ∀ i, 0 < s' i) (hc : I.IntSize c 12)
    (o : ∀ i, (Θ i).transpose * Θ i = 1) (le : τ ≤ 3 * D.top) (gr : D.Graph φ (τ + 12) (φ.N (D.P s (τ + 12)))) :
    D.Graph φ τ (φ.N (D.P s' τ)) := fun y hy e => by
  have := D.le_top
  obtain ⟨z, hz, e₂, er⟩ := t.both τ le y hy
  refine h.real_of_ann o fun l => ⟨by omega, hc, h.le_real φ hs' (by omega) hy, orthogonal_small o l, ?_⟩
  rw [lin_eq, ← er]
  exact mem_real.1 (gr z hz (by rw [e₂, e, map_zero, map_zero])) l

theorem ann_iff (t : D.Turns φ c g Θ s' s) (hs : ∀ i, 0 < s i) (hs' : ∀ i, 0 < s' i) (hc : I.IntSize c 12)
    (o : ∀ i, (Θ i).transpose * Θ i = 1) (le : τ ≤ 3 * D.top) (gr : D.Graph φ (τ + 12) (φ.N (D.P s (τ + 12))))
    (hy : y ∈ φ.N (D.P s τ)) (hy' : y' ∈ φ.N (D.P s' τ)) (e : φ.hom (D.conj g) (φ.hom D.y₂ y') = φ.hom D.y₂ y) (l) :
    D.Ann φ c τ y (fun i => (Θ i - 1) l) ↔ D.Ann φ c τ (y' - y) (Θ · l) := by
  have := D.le_top
  obtain ⟨z, hz, e₂, er⟩ := t.both τ le y' hy'
  have k := mem_real.1 (gr _ (sub_mem hz (h.times_P φ (b := 12) hs (by omega) (by simpa using hc.int_sizeLE) y hy))
    (by rw [map_sub, e₂, e, hom_times, sub_self])) l
  have r := h.le_real φ hs (by omega) hy
  have eq : φ.hom (D.yr l) (z - times φ c y) = D.lin φ (fun i l' => round (c i * Θ i l l')) (y' - y) +
      D.lin φ (fun i l' => round (c i * (Θ i - 1) l l')) y := by
    rw [map_sub, er, ← lin_eq (fun i l' => round (c i * Θ i l l')), map_sub, sub_add, sub_right_inj, times, hom_hom,
      lin, lin, ← hom_sub]
    refine hom_ext (fun i x => ?_) _
    have (l' : Fin D.k) : round (c i * (Θ i - 1) l l') = round (c i * Θ i l l') - if l = l' then c i else 0 := by
      rw [← round_sub_intCast]; simp [mul_sub, Matrix.one_apply]
    simp only [this]
    simp [sub_smul]
  rw [eq] at k
  exact ⟨fun a => ⟨a.le, hc, sub_mem (h.le_real φ hs' (by omega) hy') r, orthogonal_small o l,
      (add_mem_cancel_right a.mem).1 k⟩,
    fun a => ⟨a.le, hc, r, fun l' => (orthogonal_small o l l').sub (.const _), (add_mem_cancel_left a.mem).1 k⟩⟩

theorem ann_of_turns (t : D.Turns φ c g Θ s' s) (hs : ∀ i, 0 < s i) (hs' : ∀ i, 0 < s' i) (hc : I.IntSize c 12)
    (o : ∀ i, (Θ i).transpose * Θ i = 1) (le : τ ≤ 3 * D.top) (gr : D.Graph φ (τ + 12) (φ.N (D.P s (τ + 12))))
    (hy : y ∈ φ.N (D.P s τ)) (hy' : y ∈ φ.N (D.P s' τ)) (e : φ.hom (D.conj g) (φ.hom D.y₂ y) = φ.hom D.y₂ y) (l) :
    D.Ann φ c τ y fun i => (Θ i - 1) l :=
  (h.ann_iff t hs hs' hc o le gr hy hy' e l).2 ⟨by have := D.le_top; omega, hc, by simp, orthogonal_small o l, by simp⟩

theorem mem_iff_of_turns (t : D.Turns φ c g Θ s' s) {Θ'} (t' : D.Turns φ c g⁻¹ Θ' s s') (hs : ∀ i, 0 < s i)
    (hs' : ∀ i, 0 < s' i) (hc : I.IntSize c 12) (o : ∀ i, (Θ i).transpose * Θ i = 1) (le : τ ≤ D.top)
    (gr : D.Graph φ (τ + 12) (φ.N (D.P s (τ + 12))))
    (e : φ.hom (D.conj g) (φ.hom D.y₂ y) = φ.hom D.y₂ y) (e' : φ.hom (D.conj g⁻¹) (φ.hom D.y₂ y) = φ.hom D.y₂ y)
    (ann : ∀ z ∈ φ.N (D.P s τ), φ.hom D.y₂ z = φ.hom D.y₂ y → ∀ l, D.Ann φ c τ z fun i => (Θ i - 1) l) :
    y ∈ φ.N (D.P s' τ) ↔ y ∈ φ.N (D.P s τ) := by
  have := D.le_top
  have τ3 : τ ≤ 3 * D.top := by omega
  have τ4 : τ ≤ 4 * D.top := by omega
  have key {z z'} (hz : z ∈ φ.N (D.P s τ)) (hz' : z' ∈ φ.N (D.P s' τ)) (a : φ.hom D.y₂ z = φ.hom D.y₂ y)
      (a' : φ.hom D.y₂ z' = φ.hom D.y₂ y) : z' - z ∈ D.real φ τ ⊓ (φ.hom D.y₂).ker :=
    ⟨h.real_of_ann o fun l => (h.ann_iff t hs hs' hc o τ3 gr hz hz' (by rw [a', a, e]) l).1 (ann z hz a l),
      by simp [a, a']⟩
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · obtain ⟨z, hz, a⟩ := (h.onto hs τ4 (h.graph_mono hs (by omega) (by omega) gr)).ge
      (t.adic τ τ3 _ (h.Map_secondCoordinate_le φ hs' τ4 ⟨y, hy, rfl⟩))
    simpa using AddSubgroup.add_mem _ (h.real_le φ hs τ4 (key hz hy (a.trans e) rfl)) hz
  · obtain ⟨z, hz, a⟩ := (h.onto hs' τ4 (h.graph_of_turns t hs' hc o τ3 gr)).ge
      (t'.adic τ τ3 _ (h.Map_secondCoordinate_le φ hs τ4 ⟨y, hy, rfl⟩))
    simpa using AddSubgroup.sub_mem _ hz (h.real_le φ hs' τ4 (key hy hz rfl (a.trans e')))

end Basic

theorem conj_zpow {g : I → GalQ} (mem : ∀ᶠ i in I.𝒰, g i ∈ m.V.G) (j : I → ℤ) {z}
    (e : φ.hom (D.conj g) z = z) : φ.hom (D.conj fun i => g i ^ j i) z = z := by
  have eq (g : I → GalQ) : φ.hom (D.conj g) z = z ↔ φ.hom (fun i => D.conj g i - .id _) z = 0 := by
    rw [hom_sub, hom_id, sub_eq_zero]
  rw [eq] at e ⊢
  refine hom_eq_zero_of_ker (mem.mono fun i mem x e => ?_) e
  have mul {a b} (ha : a ∈ m.V.G) (hb : b ∈ m.V.G) (x) : Res.map (D.n i) (m.V.conj (a * b)) x =
      Res.map (D.n i) (m.V.conj a) (Res.map (D.n i) (m.V.conj b) x) := by
    obtain ⟨x⟩ := x
    exact congrArg Submodule.Quotient.mk (by simp [m.V.map_mul _ ha _ hb, m.V.map_mul _ (inv_mem hb) _ (inv_mem ha), mul_assoc])
  have one (x) : Res.map (D.n i) (m.V.conj 1) x = x := by
    obtain ⟨x⟩ := x
    exact congrArg Submodule.Quotient.mk (by simp [m.V.map_one])
  let H : Subgroup GalQ :=
    { carrier := {a | a ∈ m.V.G ∧ Res.map (D.n i) (m.V.conj a) x = x}
      one_mem' := ⟨one_mem _, one x⟩
      mul_mem' := fun a b => ⟨mul_mem a.1 b.1, by rw [mul a.1 b.1, b.2, a.2]⟩
      inv_mem' := fun a => ⟨inv_mem a.1, by simpa [a.2, one] using (mul (inv_mem a.1) a.1 x).symm⟩ }
  exact sub_eq_zero.2 (H.zpow_mem (x := g i) ⟨mem, sub_eq_zero.1 e⟩ (j i)).2

end ShtukaTheory.Positive.Flags

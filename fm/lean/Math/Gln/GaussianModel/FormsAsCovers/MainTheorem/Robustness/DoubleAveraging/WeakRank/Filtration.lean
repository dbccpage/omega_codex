import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.WeakRank.Calculus
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.Graded.LayerRanks

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Second.IsWeak
open GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set Grading
open FormsAsCovers.Blur.ModuleRanks.Layer hiding lies_inv
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal

variable {Λ Ω J κ K : Type} [Ring Λ] [Fintype Ω] [Fintype κ] [OpField K] {d k : ℕ} [NeZero d] {G : Gauge Λ} {a b t u w : ℚ} {X : Polarised K Unit d} {M : Presentation X.Lim Λ k}
  {𝓓 : Finset ℚ} {ρ : Formal X.Lim k → ℝ} {B T : Set (Row X.Lim k Ω)} (h : IsWeak M G 𝓓 u ρ) (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞)
set_option maxHeartbeats 800000

theorem fits_carried {A} {v : κ → Ω → X.Lim} (a : Rows A) (low : ∀ x ∈ A, w + Row.deg x ≤ u) (pw : 0 ≤ w) (mem : ∀ i ω, v i ω ∈ (sections _).sec w) (t : Rows T) :
    (Formal.mk 0 (carried w v A) T).Fits (sections _) u := Formal.fits_iff.2 ⟨a.carried pw mem, t, by
  rintro _ ⟨_, ⟨i, rfl⟩, x, m, rfl⟩; exact ⟨by simpa using add_nonneg pw (a.2 x m).1, by simpa using low x m⟩⟩

include h

theorem peel (p : (Formal.mk 0 B T).Fits (sections _) u) {A C} (a : (Formal.mk w A C).Fits (sections _) u) (pw : 0 ≤ w) {v : κ → Ω → X.Lim}
    (mem : ∀ i ω, v i ω ∈ (sections _).sec w) (inside : Within M (carried w v A) B) (sub : carried w v C ⊆ T) :
    ρ ⟨0, B, T⟩ ≤ Fintype.card κ * ρ ⟨w, A, C⟩ + ρ ⟨0, B, carried w v A ∪ T⟩ := by
  classical
  suffices ∀ s : Finset κ, ρ ⟨0, B, T⟩ ≤ s.card * ρ ⟨w, A, C⟩ + ρ ⟨0, B, (⋃ j ∈ s, (·.mul w fun ω _ => v j ω) '' A) ∪ T⟩ by
    simpa only [carried, Finset.mem_univ, iUnion_true, Finset.card_univ] using this .univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert j s n k =>
    rw [Finset.card_insert_of_notMem n, Finset.set_biUnion_insert, union_assoc, Nat.cast_succ]
    have r (j) : Rows ((·.mul w fun ω _ => v j ω) '' A) := a.gen.mul pw fun ω _ => mem j ω
    have t := rows_union.2 ⟨rows_iUnion fun j => rows_iUnion fun _ : j ∈ s => r j, p.rel⟩
    have q := (Formal.fits_iff (P := ⟨0, B ∪ (·.mul w fun ω _ => v j ω) '' A, (⋃ j ∈ s, (·.mul w fun ω _ => v j ω) '' A) ∪ T⟩) (w := u)).2
      ⟨rows_union.2 ⟨p.gen, r j⟩, t, by rintro _ (m | ⟨x, m, rfl⟩); exacts [p.low m, by simpa using a.low m]⟩
    have part : Within M ((·.mul w fun ω _ => v j ω) '' A) B := Eventually.mono inside fun _ l t => (spans_mono (B := carried w v A) (subset_iUnion_of_subset j subset_rfl)).trans (l t)
    have one := h.within (A' := B) q (p.change subset_rfl t) (((within_of_subset (subset_refl B)).union part).mono subset_union_left)
      (within_of_subset (subset_union_left.trans subset_union_left)) (within_of_subset subset_rfl)
    have two := h.onto (P := ⟨w, A, C⟩) (P' := ⟨0, (·.mul w fun ω _ => v j ω) '' A, (⋃ j ∈ s, (·.mul w fun ω _ => v j ω) '' A) ∪ T⟩)
      ⟨fun ω _ => v j ω, pw, by simpa using mem j, by simp only [sub_zero, subset_rfl], by
        simpa only [sub_zero] using (iUnion_subset_iff.1 sub j).trans subset_union_right⟩ a (q.change subset_union_right t) (by simp only [sub_zero, subset_rfl])
    linarith [h.ext q]

theorem layers [Fintype J] [LinearOrder J] {β : J → Type} [∀ j, Fintype (β j)] (p : (Formal.mk 0 B T).Fits (sections _) u) {A C : J → _} {O}
    (a : ∀ j, (Formal.mk w (A j) (C j)).Fits (sections _) u) (low : ∀ j, ∀ x ∈ C j, w + Row.deg x ≤ u) (o : Rows O) (low' : ∀ x ∈ O, w + Row.deg x ≤ u) (pw : 0 ≤ w)
    {v : ∀ j, β j → Ω → X.Lim} (mem : ∀ j i ω, v j i ω ∈ (sections _).sec w) (inside : ∀ j S, Rows S → Within M (carried w (v j) S) B) :
    let Z (s : Set J) := T ∪ ⋃ j ∈ s, carried w (v j) O
    ρ ⟨0, B, T⟩ ≤ ∑ j, Fintype.card (β j) * ρ ⟨w, A j, C j⟩ + 2 * ∑ t ∈ 𝓓, (∑ j, ((Formal.mk 0 (carried w (v j) (C j)) (Z (Ioi j))).len M G t +
      (Formal.mk 0 (carried w (v j) O) (carried w (v j) (A j) ∪ Z (Ioi j))).len M G t) + (Formal.mk 0 B (Z univ)).len M G t) := by
  intro Z
  have z (s) : Rows (Z s) := rows_union.2 ⟨p.rel, rows_iUnion fun j => rows_iUnion fun _ => o.carried pw (mem j)⟩
  have fits {T} (t : Rows T) := p.change subset_rfl t
  rw [Finset.sum_add_distrib, Finset.sum_comm, mul_add, ← add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine le_trans (le_trans (by simp [Z]) (telescope (fun s => ρ ⟨0, B, Z s⟩) fun j => ?_)) (add_le_add le_rfl (h.le (fits (z univ))))
  have ra : Rows (carried w (v j) (A j)) := (a j).gen.carried pw (mem j); have rc : Rows (carried w (v j) (C j)) := (a j).rel.carried pw (mem j)
  have ro := o.carried pw (mem j); have za := rows_union.2 ⟨ra, z (Ioi j)⟩; have zc := rows_union.2 ⟨rc, z (Ioi j)⟩
  rw [Finset.sum_add_distrib]
  have x := fits_carried (a j).rel (low j) pw (mem j) (z (Ioi j)); have y := fits_carried o low' pw (mem j) za
  have x' := h.le x; have y' := h.le y
  have one := h.more (fits (z (Ioi j))) x ((inside j _ (a j).rel).mono subset_union_left)
  dsimp only [Formal.mass] at x' y' one
  linarith [peel h (fits zc) (a j) pw (mem j) (inside j _ (a j).gen) subset_union_left, h.more (fits za) y ((inside j _ o).mono subset_union_left),
    h.anti (fits za) (rows_union.2 ⟨ra, zc⟩) (union_subset_union_right _ subset_union_right),
    h.anti (fits (z (insert j (Ioi j)))) (rows_union.2 ⟨ro, za⟩) (by simp only [Z, biUnion_insert]; intro x; simp only [mem_union]; tauto)]

theorem source {D : Fin k → ℚ} {q : Fin k → Fin k → X.Lim} {ϑ} (θ : (consts X.Lim)ˣ) (pD : ∀ r, 0 ≤ D r) (mq : ∀ r i, q r i ∈ (sections _).sec (D r)) (pa : 0 ≤ a)
    (m : ϑ ∈ (sections _).sec a) (c : IsScalar ϑ) (l : w + a ∈ Icc 0 u) :
    let P := Formal.mk w {plain a ϑ} (relRows D fun r i => moveHom (odd.trans paritySiteEmbedding) (od θ.1.1 * q r i))
    P.Fits (sections _) u ∧ ρ P ≤ ρ ⟨w, {plain a ϑ}, relRows D q⟩ := by
  have left {a s} (m : s ∈ (sections X.Lim).sec a) : od θ.1.1 * s ∈ (sections _).sec a := const_mul_mem (moveConsts odd θ.1).2 m
  have r₁ := rows_rel pD mq; have r₂ := rows_rel pD (left <| mq · ·)
  have fits {C : Set (Row X.Lim k Unit)} (r : Rows C) := fits_plain pa m l r
  have one := h.move_le (J := .refl _) (J' := odd.trans paritySiteEmbedding) (fun _ => rfl) paritySiteEmbedding_shared (fits r₂)
  obtain ⟨g, eq⟩ := QuaternionForms.exists_move_eq (odd.trans paritySiteEmbedding) ϑ
  rw [Formal.along_refl, along_plain, QuaternionForms.moveHom_apply, eq, c.fixed] at one
  refine ⟨fits (rows_rel pD fun r i => Image.move_mem _ (left (mq r i))), one.trans ?_⟩
  have const (c : consts X.Lim) (a) : od c.1 ∈ (sections X.Lim).sec (a - a) := by simpa [sections] using! const_mem (moveConsts odd c).2
  refine (h.within (fits_plain pa (left m) l r₂) (fits r₂)
    (((rows_plain pa (left m)).within (rows_plain pa m) ?_).mono subset_union_left) (((rows_plain pa m).within (rows_plain pa (left m)) ?_).mono subset_union_left)
    (within_of_subset subset_rfl)).trans (h.onto (P := ⟨w, {plain a ϑ}, relRows D q⟩) (P' := ⟨w, {plain a (od θ.1.1 * ϑ)}, relRows D fun r i => od θ.1.1 * q r i⟩)
      ⟨fun _ _ => od θ.1.1, le_rfl, fun _ _ => const θ w, by simp [Row.mul], by simp [Row.mul, ← range_comp, Function.comp_def, relRows]⟩
      (fits r₁) (fits_plain pa (left m) l r₂) (by simp [Row.mul])) <;> rintro _ rfl
  · exact ⟨_, rfl, _, const θ a, .inl rfl, fun _ _ => (c.commute _).symm⟩
  · refine ⟨_, rfl, _, const θ⁻¹.1 a, .inl rfl, fun _ _ => ?_⟩
    dsimp only; rw [← c.commute _, mul_assoc, ← map_mul od, ← Subring.coe_mul]; simp

theorem exists_source [NeZero k] {μ : ScaledLengthModel X} (g : X.Lim → X.Lim) (c : (consts X.Lim)ˣ) {e : Fin k → ℚ} {N : Fin k → X.Lim} {top K θ ϑ s x} {m ζ : ℝ≥0}
    (size : ∀ r, .ofReal X.tower.v⁻¹ * G (Robustness.coeffs M r) ⊥ ≤ m) (mD : ∀ r, M.deg r ∈ Icc 0 b) (ma : a ∈ Icc 0 b) (lu : 3 * b ≤ u) (mt : ∀ t ∈ 𝓓, t ∈ Icc (3 * b) top)
    (slim : ∀ r : Fin k, Layer.IsSlim X.geometry.toSpace b top ζ (e r) ∧ N r ∈ μ.𝓡.sec (e r) ∧ IsUnit (N r : X.Lim)) (mq : ∀ r i, g (M.q r i) ∈ μ.𝓡.sec (M.deg r))
    (mθ : g θ ∈ μ.𝓡.sec a) (ms : s ∈ μ.𝓡.sec (K - a)) (eq : ϑ = g θ * s) (cθ : IsScalar (g θ)) (cϑ : IsScalar ϑ) (bound : ρ (((Formal.image M a θ).along g).twist (2 * b + a)) ≤ x) :
    ∃ Z, (∃ A C, (Formal.mk (2 * b) A C).Fits (sections _) u ∧ (∀ x ∈ C, 2 * b + Row.deg x ≤ u) ∧ (∀ x ∈ A ∪ C, Row.In x μ.𝓡) ∧ ρ ⟨2 * b, A, C⟩ ≤ x ∧
      prods (constAction M) (evens μ.π) {(K, ϑ)} ⊤ ≤ line M μ.π A ∧ line M μ.π C ≤ Z) ∧ ∀ t ∈ 𝓓,
      G (Z (t - 2 * b)) (rel (constAction M) μ.π (fun r => M.deg r + e r) (fun r i => od c.1.1 * g (M.q r i) * od (N r)) (Robustness.coeffs M) (t - 2 * b)) ≤ .ofReal (μ.ν * (m * (k * ζ))) := by
  have secs {a s} (m : s ∈ μ.𝓡.sec a) := Graded.mem_of_le μ.is.le m
  have mem (r i) : od c.1.1 * g (M.q r i) ∈ μ.𝓡.sec (M.deg r) := zero_add (M.deg r) ▸ μ.𝓡.mul_mem (μ.full _ (moveConsts odd c.1).2) (mq r i)
  obtain ⟨fits, le⟩ := source (w := 2 * b) h c (mD · |>.1) (secs <| mq · ·) ma.1 (secs mθ) cθ (by constructor <;> linarith [ma.1, ma.2])
  refine ⟨_, ⟨_, _, fits, by rintro _ ⟨r, rfl⟩; dsimp only; linarith [(mD r).2], by rintro _ (rfl | ⟨r, rfl⟩) _ i; exacts [mθ, μ.full.move _ (mem r i)],
    le.trans (le_trans (le_of_eq (congrArg _ ?_)) bound), prods_line μ mθ ms eq cϑ, (line_constAction μ mem).le⟩, fun t i => ?_⟩
  · rw [Formal.image, along_plain]; simp [Formal.twist]
  refine (rel_narrow (m := μ.ν.toNNReal * m) (U := Robustness.coeffs M) μ.is μ.full (isShut_constAction_coeffs M) mem (fun r => ?_) (slim · |>.2.1) _).trans
    ((mul_le_mul_right (Finset.sum_le_card_nsmul _ _ (ζ : ℝ≥0∞) fun r _ => (slim r).1.onto _ ?_ _ (secs (slim r).2.1) (slim r).2.2) _).trans_eq ?_)
  · rw [div_eq_mul_inv, ENNReal.ofReal_mul μ.pos.le, mul_assoc]; exact mul_le_mul_right (size r) _
  · constructor <;> linarith [(mt t i).1, (mt t i).2, (mD r).1, (mD r).2]
  rw [ENNReal.ofReal_mul μ.pos.le, ENNReal.coe_mul, mul_assoc]; exact congrArg _ (by simp)

include fin

theorem filtered [NeZero k] (μ : ScaledLengthModel X) {θ T N} {r e c : ℝ} (p : (Formal.mk 0 {plain 0 θ} T).Fits (sections _) u) (mθ : θ ∈ μ.𝓡.sec 0) (mT : ∀ x ∈ T, Row.In x μ.𝓡)
    (pw : w ∈ Icc 0 u) (pr : 0 ≤ r) (pe : 0 ≤ e) (pc : 0 ≤ c) (top : ∀ t ∈ 𝓓, t ≤ μ.τ)
    (f : Filtered G (constAction M) μ.π μ.𝓡 𝓓 w (fun Y Z => ∃ A C, (Formal.mk w A C).Fits (sections _) u ∧ (∀ x ∈ C, w + Row.deg x ≤ u) ∧
      (∀ x ∈ A ∪ C, Row.In x μ.𝓡) ∧ ρ ⟨w, A, C⟩ ≤ c ∧
      Y ≤ line M μ.π A ∧ line M μ.π C ≤ Z) (fun t => (line M μ.π T t).comap (M.const (μ.π t t (od θ)))) N (.ofReal r) (.ofReal (μ.ν * e))) :
    N * ρ ⟨0, {plain 0 θ}, T⟩ ≤ r * c + 2 * (𝓓.card * e) := by
  classical
  obtain ⟨I, J, _, _, _, _, β, _, v, Y, Z, good, mem, card, small⟩ := f
  choose A C fits low mA le lY lZ using good
  have secs {a s} (m : s ∈ μ.𝓡.sec a) := Graded.mem_of_le μ.is.le m
  have q : (Formal.pi 0 (fun _ : I × Fin N => {plain 0 θ}) fun _ => T).Fits (sections _) u :=
    Formal.fits_iff.2 ⟨rows_iUnion p.gen.single, rows_iUnion p.rel.single, by rintro _ ⟨_, ⟨ω, rfl⟩, x, m, rfl⟩; exact p.low (x := x) m⟩
  have gen (μ : ScaledLengthModel X) (t) : spans M μ.π (⋃ ω : I × Fin N, Row.single ω '' {plain 0 θ}) t = .map ((M.const (μ.π t t (od θ))).compLeft _) ⊤ := by
    rw [spans_single μ.is.isRep, line_plain, sub_zero, Submodule.map_top, Submodule.map_top, LinearMap.range_compLeft]
  have o := rows_plain (k := k) le_rfl (sections X.Lim).one_mem
  have mv (j i ω) : θ * moveHom paritySiteEmbedding (ev (v j i ω)) ∈ μ.𝓡.sec w := zero_add w ▸ μ.𝓡.mul_mem mθ (μ.full.move paritySiteEmbedding (μ.full.move even (mem j i ω)))
  have key := layers h q fits low o (by simpa using pw.2) pw.1 (secs <| mv · · ·) fun j S s => by
    filter_upwards [s.eventually, scaledLengthModels_ring (Graded.eventually_mem (secs mθ)),
      scaledLengthModels_ring (eventually_all.2 fun i => eventually_all.2 fun ω => Graded.eventually_mem (secs (mem j i ω)))] with μ a b c t
    rw [gen, spans_images μ a b c]; exact Submodule.map_mono le_top
  have pν := μ.pos
  replace card : ∑ j, (Fintype.card (β j) : ℝ) ≤ Fintype.card I * r := by simpa [ENNReal.toReal_sum, pr] using ENNReal.toReal_mono (by finiteness) card
  refine le_of_mul_le_mul_left (a := (Fintype.card I : ℝ)) (le_trans ?_ (key.trans ((add_le_add (((Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le j) (Nat.cast_nonneg _)).trans
    (Finset.sum_mul ..).ge).trans (mul_le_mul_of_nonneg_right card pc)) (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ (Fintype.card I * e) fun t mt => ?_) zero_le_two)).trans
      (le_of_eq (by rw [nsmul_eq_mul]; ring))))) (by simpa using Fintype.card_pos)
  · exact le_trans (by simp [mul_assoc]) (h.pi fin fun _ : I × Fin N => p).ge
  let ok (S : Set (Row X.Lim k (I × Fin N))) := S.Countable ∧ ∀ x ∈ S, x.In μ.𝓡
  have un {S T} (a : ok S) (b : ok T) : ok (S ∪ T) := ⟨a.1.union b.1, fun x => Or.rec (a.2 x) (b.2 x)⟩
  have all {ι : Type} [Finite ι] {S : ι → _} (a : ∀ i, ok (S i)) : ok (⋃ i, S i) := ⟨countable_iUnion (a · |>.1), fun x m => (mem_iUnion.1 m).elim fun i => (a i).2 x⟩
  have one {S} (a : Rows S) (b : ∀ x ∈ S, Row.In x μ.𝓡) : ok (⋃ ω, Row.single ω '' S) := all fun ω => ⟨a.1.countable.image _, forall_mem_image.2 fun x m ω' j => by
    by_cases e : ω' = ω <;> simp [e, b x m () j]⟩
  have two (j) {S} (a : Rows S) (b : ∀ x ∈ S, Row.In x μ.𝓡) : ok (carried w (fun i ω => θ * moveHom paritySiteEmbedding (ev (v j i ω))) S) :=
    all fun l => ⟨a.1.countable.image _, forall_mem_image.2 fun x m ω c => (μ.𝓡.sec (w + x.deg)).sum_mem (t := .univ) fun e _ => μ.𝓡.mul_mem (mv j l ω) (b x m e c)⟩
  have mo : ∀ x ∈ ({plain 0 1} : Set (Row X.Lim k Unit)), x.In μ.𝓡 := fun _ e _ _ => e ▸ μ.𝓡.one_mem
  have three (s : Set J) := un (one p.rel mT) (all fun j : s => two j o mo)
  simp only [iUnion_coe_set] at three
  have len {S T} (a : ok S) (b : ok T) {Y Z} (y : spans M μ.π S t ≤ .map ((M.const (μ.π t t (od θ))).compLeft _) Y) (z : .map ((M.const (μ.π t t (od θ))).compLeft _) Z ≤ spans M μ.π T t) :
      (Formal.mk 0 S T).len M G t ≤ (G Y Z).toReal / μ.ν := by
    rw [le_div_iff₀' pν, ← ENNReal.ofReal_le_iff_le_toReal (gauge_ne_top fin Y Z), ← Formal.gauge_eq fin (un a b).1 μ (un a b).2 ((sub_zero t).trans_le (top t mt))]
    dsimp only; rw [sub_zero]; exact (G.mono y z).trans (G.map_le ..)
  have whole (j) : images (constAction M) μ.π w (v j) (line M μ.π {plain 0 1}) t = images (constAction M) μ.π w (v j) ⊤ t := iSup_congr fun l => by
    have := constAction_eq (M := M) μ (μ.𝓡.one_mem' (t - w))
    rw [map_one (moveHom paritySiteEmbedding)] at this
    rw [line_plain, sub_zero, ← this, ← Submodule.map_comp, LinearMap.pi_comp]
    simp only [Pi.top_apply, ← Module.End.mul_eq_comp, ← map_mul, fun ω => μ.is.isRep.mul_one (s := ev _) (μ.full.move even (Graded.mem_sub (p := (w, _)) (mem j l ω) t))]
  have tail (s : Set J) : .map ((M.const (μ.π t t (od θ))).compLeft _) ((Submodule.pi univ fun _ => (line M μ.π T t).comap (M.const (μ.π t t (od θ)))) ⊔ ⨆ j ∈ s, images (constAction M) μ.π w (v j) ⊤ t) ≤
      spans M μ.π ((⋃ ω, Row.single ω '' T) ∪ ⋃ j ∈ s, carried w (fun i ω => θ * moveHom paritySiteEmbedding (ev (v j i ω))) {plain 0 1}) t := by
    rw [spans_union, spans_single μ.is.isRep, Submodule.map_sup]
    refine sup_le_sup (Submodule.map_le_iff_le_comap.2 fun _ => id) ?_
    simp only [Submodule.map_iSup, ← whole, ← spans_images μ mo mθ (mem _)]
    exact iSup₂_le fun j m => spans_mono (subset_iUnion₂_of_subset j m subset_rfl)
  have ma (j x m) := mA j x (.inl m); have mc (j x m) := mA j x (.inr m)
  refine (add_le_add (Finset.sum_le_sum fun j _ => add_le_add
    (len (two j (fits j).rel (mc j)) (three _) (Y := images (constAction M) μ.π w (v j) (Z j) t) ((spans_images μ (mc j) mθ (mem j)).trans_le
      (Submodule.map_mono (iSup_mono fun _ => Submodule.map_mono (lZ j _)))) (tail _))
    (len (two j o mo) (un (two j (fits j).gen (ma j)) (three _)) (Z := images (constAction M) μ.π w (v j) (Y j) t ⊔ _) (whole j ▸ spans_images μ mo mθ (mem j)).le
      ((Submodule.map_sup ..).trans_le ((sup_le_sup ((Submodule.map_mono (iSup_mono fun _ => Submodule.map_mono (lY j _))).trans (spans_images μ (ma j) mθ (mem j)).ge) (tail _)).trans
        spans_union.ge)))) (len (one p.gen fun _ e _ _ => e ▸ mθ) (three _) (gen μ t).le (tail _))).trans ?_
  have := ENNReal.toReal_mono (by finiteness) (small t mt)
  simp only [defect, ENNReal.toReal_add, ENNReal.toReal_sum, ne_eq, ENNReal.sum_eq_top, ENNReal.add_eq_top, gauge_ne_top fin, or_self, and_false, exists_false, not_false_eq_true,
    implies_true, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (mul_nonneg pν.le pe)] at this
  simp only [← add_div, ← Finset.sum_div]
  exact (div_le_iff₀' pν).2 (this.trans_eq (by ring))

end FormsAsCovers.Summit.Robustness.Second.IsWeak

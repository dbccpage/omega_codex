import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Descent.Main

noncomputable section
namespace FormsAsCovers.Summit.Transport
open CategoryTheory Limits Real Set Filter RamanujanBound RamanujanBound.Slicing ZeroObject FormsAsCovers.Rate.Fast
open RamanujanBound.Descent hiding Pencil

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D} {P : Pencil D} {T : D → Prop} {E N M V : D} {ψ β γ B Λ : ℝ} {n : ℕ} {τ g : D → ℝ}

variable (σ P) in
structure IsKept (T : D → Prop) : Prop extends Tests.IsTriClass T where
  cut {A E B : D} {θ : ℝ} : IsExt A E B → σ.below (θ + 2 * π / 3) A → σ.above θ B → T E → T A
  tw {E : D} (a : ℤ) : T E → T (P.tw a E)

namespace IsKept
variable (h : IsKept σ P T)
include h
omit [IsTriangulated D]

theorem lo (θ) : T E → T (σ.lo θ E) := h.cut (σ.isExt θ E) (σ.below_lo θ E).mono (σ.above_hi θ E)

theorem hi (θ) (k : T E) : T (σ.hi θ E) := h.ext₃ (σ.isExt θ E) (h.lo θ k) k

end IsKept

theorem isExt_twist_fibres (P : Pencil D) {l : List ℕ} (d : l.Nodup) {a b : ℤ} (e : a + l.length = b) (E : D) : IsExt (P.tw a E) (P.tw b E) (P.fibs E l) := by
  subst e
  induction l with
  | nil => simpa using! .id_zero _ (isZero_zero D)
  | cons j l ih =>
    obtain ⟨m, d⟩ := List.nodup_cons.1 d
    obtain ⟨Y, u, _, _, w, v⟩ := (ih d).assoc (P.ext j (b := a + (l.length + 1 : ℕ)) (by push_cast; ring) E)
    have p : Perp (P.fib j E) ((P.fibs E l)⟦(1 : ℤ)⟧) := P.fibre_sum_induction (Q := fun Y => Perp _ (Y⟦(1 : ℤ)⟧))
      (.zero_right (Functor.map_isZero _ (isZero_zero D))) (fun A B => ((IsExt.biprod A B).shift 1).perp_right)
      fun i n => P.perp (ne_of_mem_of_not_mem n m).symm _ _
    obtain ⟨e, -⟩ := Pretriangulated.exists_iso_binaryBiproduct_of_distTriang _ v (p w)
    exact u.iso₃ e

omit [IsTriangulated D] in
theorem map_fibres_eq_sum (P : Pencil D) (μ : D → ℝ) (z : μ 0 = 0) (s : ∀ A B, μ (A ⊞ B) = μ A + μ B) (j : ℕ → ℕ) (n E) :
    μ (P.fibs E ((List.range n).map j)) = ∑ i ∈ .range n, μ (P.fib (j i) E) := by
  have (l : List ℕ) : μ (P.fibs E l) = (l.map fun j => μ (P.fib j E)).sum := by induction l <;> simp [Pencil.fibs, *, add_comm]
  rw [this, List.map_map]; rfl

theorem map_hi_fibres_eq_sum (P : Pencil D) (h : TriAdditive τ) (ψ j n E) : τ (σ.hi ψ (P.fibs E ((List.range n).map j))) = ∑ i ∈ .range n, τ (σ.hi ψ (P.fib (j i) E)) :=
  map_fibres_eq_sum P (fun E => τ (σ.hi ψ E)) (h.zero (isZero_hi.2 (.zero (isZero_zero D)))) (fun A B => by
    linarith [h (σ.isExt ψ A), h (σ.isExt ψ B), h (σ.isExt ψ (A ⊞ B)), h.biprod A B, h.iso (σ.nonempty_lo_biprod ψ A B).some,
      h.biprod (σ.lo ψ A) (σ.lo ψ B)]) ..

theorem abs_slope_le (P : Pencil D) (θ E) : |P.slope (σ.proj θ) E| ≤ P.vert σ E := by
  simpa [Pencil.slope] using P.test_tw (Shear.isTest_proj σ θ) zero_le_one 1 E

theorem fib_hi (t : P.Gentle σ) (β0 : 0 < β) (β1 : β ≤ π / 2) (j : ℕ) (y : ℤ) (V) : letI R := σ.lo ψ (P.fib j (σ.hi ψ (P.tw y V)))
    IsExt R (P.fib j (σ.hi ψ (P.tw y V))) (σ.hi ψ (P.fib j V)) ∧ 0 ≤ σ.proj (ψ - π / 2) R ∧
    σ.mass R ≤ 2 * σ.mass (σ.slice (ψ - β) ψ (P.fib j V)) + (1 + 2 * (sin β)⁻¹) * σ.proj (ψ - π / 2) R - σ.proj ψ R := by
  obtain ⟨c, e, u⟩ := nine (σ.isTri ψ (P.tw y V)) ((σ.isTri ψ (P.tw y V)).map (P.T 1)) (P.natural j _)
  have up := Turns.above t (σ.above_hi ψ (P.tw y V))
  obtain rfl : c = P.x j _ := by
    obtain ⟨_, r⟩ := (σ.isTri ψ (P.tw y V)).rot
    obtain ⟨k, h⟩ := r.desc (c - P.x j _) (by rw [Preadditive.comp_sub, e, P.natural j, sub_self])
    rwa [((σ.below_lo ψ (P.tw y V)).shift (θ := ψ - π) 1).perp up (by angles) k, comp_zero, eq_comm, sub_eq_zero] at h
  replace u := u.of_iso (.refl _) (P.fib_tw ..).some (.refl _)
  have lo := (ext_cone (P.x j _)).below₃ (σ.below_lo ψ (P.tw y V)) (t.below_tw 1 (σ.below_lo ψ _))
  obtain ⟨v, ⟨i⟩⟩ := u.lo_of_below lo
  have b := ((ext_cone (P.x j _)).above₃ (θ := ψ - π) (σ.above_hi ψ (P.tw y V)) up.mono).between_lo ψ
  refine ⟨(σ.isExt ψ _).iso₃ i.symm, σ.proj_nonneg b.mono, ?_⟩
  generalize σ.lo ψ (P.fib j (σ.hi ψ (P.tw y V))) = R at *
  have s := σ.cuts (ψ - π / 2) R
  have s0 := sin_pos_of_pos_of_lt_pi β0 (by angles)
  have c0 := cos_nonneg_of_mem_Icc (x := β) ⟨by angles, β1⟩
  have turn E : σ.proj (ψ - β + π / 2) E = sin β * σ.proj ψ E - cos β * σ.proj (ψ - π / 2) E := by
    simp only [Stability.proj, cos_add_pi_div_two, sin_add_pi_div_two, cos_sub_pi_div_two, sin_sub_pi_div_two]
    rw [sin_sub, cos_sub]; ring
  have k := (σ.rk_hi_le _ (ψ - π / 2) R).trans (σ.rk_le₃ v (ψ - β + π / 2))
  have b' := b.below.between_hi (ψ - π / 2)
  generalize σ.hi (ψ - π / 2) R = U at *
  rw [σ.rk_of_below lo, zero_add, ← σ.rk_hi (a := ψ - β) U, ← σ.rk_hi (a := ψ - β) (σ.lo ψ _), σ.rk_eq_proj (b'.below.between_hi (ψ - β)).mono,
    σ.rk_eq_proj (σ.between_slice (ψ - β) ψ _).mono, turn (σ.slice ..)] at k
  have n := σ.proj_nonneg (θ := ψ - β + π / 2 - π) (b'.above.between_lo (ψ - β)).mono
  rw [σ.proj_sub_pi] at n
  have top : σ.proj ψ U - σ.mass (σ.slice (ψ - β) ψ (P.fib j V)) ≤ (sin β)⁻¹ * σ.proj (ψ - π / 2) R := by
    rw [le_inv_mul_iff₀ s0]
    linarith [turn U, σ.proj_additive (ψ - β + π / 2) (σ.isExt (ψ - β) U), mul_le_of_le_one_left (σ.proj_nonneg (θ := ψ - π / 2) b'.mono) (cos_le_one β),
      mul_nonneg c0 (σ.proj_nonneg (θ := ψ - π / 2) (σ.between_slice (ψ - β) ψ (P.fib j V)).mono), σ.proj_additive (ψ - π / 2) s.1,
      mul_le_mul_of_nonneg_left (Shear.proj_le_mass σ ψ (σ.slice (ψ - β) ψ (P.fib j V))) s0.le, σ.proj_nonneg (θ := ψ - π / 2) (b.above.between_lo (ψ - π / 2)).mono]
  linarith only [top, σ.mass_cuts s, σ.proj_additive ψ s.1, σ.proj_additive (ψ - π / 2) s.1, mass_le_quadrant σ (b.above.between_lo (ψ - π / 2)) (by ring),
    mass_le_quadrant σ b' (by ring), σ.proj_sub_pi (θ := ψ) (E := σ.lo (ψ - π / 2) R)]

theorem isZero_fib_lo (t : P.Gentle σ) {j : ℕ} (pos : 0 < j) (ψ E) : IsZero (P.fib 0 (σ.lo ψ (P.fib j E))) := by
  have := P.far pos.ne E
  have i : IsIso (σ.loMap ψ (P.x 0 (P.fib j E))) := (σ.loFunctor ψ).map_isIso _
  exact σ.isZero_of_mass (by simpa [σ.mass_zero ((tri_cone _).isIso_left.1 i)] using t.fib_lo 0 ψ (P.fib j E))

variable (σ P) in
structure OnSlopes (T : D → Prop) (τ : D → ℝ) (Λ B : ℝ) : Prop where
  turns : σ.Turns σ.toSlicing (P.T 1).obj (π / 12)
  slow (E : D) : P.vert σ E ≤ σ.mass E
  kept : IsKept σ P T
  additive : TriAdditive τ
  nonneg : 0 ≤ Λ ∧ 0 ≤ B
  bound {E : D} {j : ℕ} (ψ : ℝ) : 0 < j → T E → |τ (σ.lo ψ (P.fib j E))| ≤ Λ * σ.mass (σ.lo ψ (P.fib j E))
  slope {E : D} : T E → P.slope τ E ≤ B * P.vert σ E

namespace OnSlopes
variable (h : OnSlopes σ P T τ Λ B)
include h

theorem sum_le (thick : T V) (β0 : 0 < β) (β1 : β ≤ π / 2) {j : ℕ → ℕ} (pos : ∀ y, 0 < j y) (small : ∀ y, σ.mass (P.fib (j y) V) ≤ γ) {C : ℝ}
    (t : IsExt V (P.tw n V) (P.fibs V ((List.range n).map j))) (u : P.tw n V ⟶ P.fibs V ((List.range n).map j)) (typ : σ.mass (cone (σ.loMap ψ u)) ≤ C) :
    ∑ y ∈ .range n, τ (σ.hi ψ (P.fib (j y) V)) ≤ n * (B * γ) + 2 * (B + Λ) * ∑ y ∈ .range n, σ.mass (σ.slice (ψ - β) ψ (P.fib (j y) V)) +
      (B + Λ) * (2 + 2 * (sin β)⁻¹) * (C + 3 * σ.mass V + γ) := by
  obtain ⟨Λ0, B0⟩ := h.nonneg
  have κ0 : 0 ≤ (sin β)⁻¹ := inv_nonneg.2 (sin_pos_of_pos_of_lt_pi β0 (by angles)).le
  have gentle := gentle_of_turns h.turns
  have pr θ E := abs_le.1 (abs_proj σ θ E)
  have p := σ.proj_additive ψ
  have q := σ.proj_additive (ψ - π / 2)
  let W (y : ℕ) := σ.hi ψ (P.tw y V)
  let Δ (ζ : D → ℝ) (y : ℕ) := ζ (W y) - ζ (W 0) - ∑ i ∈ .range y, ζ (σ.hi ψ (P.fib (j i) V))
  have all y : ∑ i ∈ .range y, τ (σ.hi ψ (P.fib (j i) V)) ≤ y * (B * γ) + (B + Λ) * (2 * ∑ i ∈ .range y, σ.mass (σ.slice (ψ - β) ψ (P.fib (j i) V)) -
      Δ (σ.proj ψ) y + (1 + 2 * (sin β)⁻¹) * (Δ (σ.proj (ψ - π / 2)) y + P.slope (σ.proj (ψ - π / 2)) (W 0) - P.slope (σ.proj (ψ - π / 2)) (W y))) := by
    induction y with
    | zero => simp [Δ]
    | succ y ih =>
      obtain ⟨tR, -, mR⟩ := fib_hi (ψ := ψ) gentle β0 β1 (j y) y V
      have τR := abs_le.1 (h.bound ψ (pos y) (h.kept.hi ψ (h.kept.tw y thick)))
      generalize σ.lo ψ (P.fib (j y) (σ.hi ψ (P.tw y V))) = R at tR mR τR
      have tD : IsExt (σ.lo ψ (P.tw 1 (W y))) (P.tw 1 (W y)) (W (y + 1)) := (σ.isExt ψ _).iso₃
        ((((σ.isExt ψ (P.tw y V)).map (P.T 1)).lo_of_below (gentle.below_tw 1 (σ.below_lo ..))).2.some.symm ≪≫ (σ.hiFunctor ψ).mapIso (P.add rfl V))
      have bD := (Turns.above gentle (σ.above_hi ψ (P.tw y V))).between_lo ψ
      have k : T (W y) := h.kept.hi ψ (h.kept.tw y thick)
      change σ.Between _ _ (σ.lo ψ (P.tw 1 (W y))) at bD
      generalize σ.lo ψ (P.tw 1 (W y)) = E at *
      have back (E) : P.tw 1 (P.tw (-1) E) ≅ E := P.add (neg_add_cancel 1) E ≪≫ P.zero E
      have tE := (tD.map (P.T (-1))).of_iso (.refl _) (P.add (add_neg_cancel 1) _ ≪≫ P.zero _) (.refl _)
      have high := σ.proj_nonneg (θ := ψ - π / 2 + π) ⟨(tE.above₁ (σ.above_hi ψ _) (gentle.above_down (b := 0) (by simp)
        ((σ.above_hi ψ _).of_iso (P.zero _).symm))).mono, (gentle.below_of_up (bD.below.of_iso (back E).symm)).mono⟩
      have e := q (P.ext 0 (neg_add_cancel 1) (W (y + 1)))
      rw [q.iso (P.zero _), P.additive_fib q] at e
      rw [σ.proj_add_pi] at high
      have d {ζ : D → ℝ} (z : TriAdditive ζ) : Δ ζ (y + 1) = Δ ζ y + (ζ R - ζ E) := by
        have := (P.additive_fib z _ _).symm.trans (z tR)
        simp only [Δ, Finset.sum_range_succ, Pencil.slope] at this ⊢; linarith [z tD]
      have uD : σ.proj (ψ - π / 2) E ≤ P.slope (σ.proj (ψ - π / 2)) (W y) - P.slope (σ.proj (ψ - π / 2)) (W (y + 1)) := by
        rw [Pencil.slope]; linarith [q tD, q tE]
      have s := h.slope k
      grw [P.vert_le σ (j y), σ.isNorm.le_add tR, σ.mass_hi_le, small y, ← P.additive_fib h.additive (j y), h.additive tR] at s
      rw [d p, d q, Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add_one (R := ℝ)]
      have z := add_nonneg B0 Λ0
      linarith only [ih, s, τR, mul_le_mul_of_nonneg_left mR z, mul_le_mul_of_nonneg_left uD (by positivity : 0 ≤ (B + Λ) * (1 + 2 * (sin β)⁻¹)),
        mul_nonneg z (σ.proj_nonneg (θ := ψ) bD.mono)]
  have m0 : σ.mass (W 0) ≤ σ.mass V := (σ.mass_hi_le ..).trans (σ.mass_iso (P.zero V)).le
  have near' θ := abs_le.1 <| show |Δ (σ.proj θ) n| ≤ C + 2 * σ.mass V by
    have z := σ.proj_additive θ
    have e : Δ (σ.proj θ) n = σ.proj θ V + σ.proj θ (cone (σ.loMap ψ u)) - σ.proj θ (W 0) := by
      simp only [Δ, ← map_hi_fibres_eq_sum P z]
      linarith [z t, z (σ.isExt ψ (P.tw n V)), z (σ.isExt ψ (P.fibs V ((List.range n).map j))), z (ext_cone (σ.loMap ψ u))]
    grw [e, abs_sub, abs_add_le, abs_proj, abs_proj, abs_proj, typ, m0]
    linarith
  obtain ⟨tR, uR, -⟩ := fib_hi (ψ := ψ) gentle β0 β1 (j 0) n V
  have γ0 := (σ.mass_nonneg _).trans (small 0)
  have V0 := σ.mass_nonneg V
  have e : Δ (σ.proj (ψ - π / 2)) n + P.slope (σ.proj (ψ - π / 2)) (W 0) - P.slope (σ.proj (ψ - π / 2)) (W n) ≤ C + 3 * σ.mass V + γ := by
    linarith [near' (ψ - π / 2), abs_le.1 (abs_slope_le (σ := σ) P (ψ - π / 2) (W 0)), h.slow (W 0), (P.additive_fib q _ (W n)).symm.trans (q tR),
      pr (ψ - π / 2) (σ.hi ψ (P.fib (j 0) V)), σ.mass_hi_le ψ (P.fib (j 0) V), small 0]
  linarith only [all n, mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (B + Λ) * (1 + 2 * (sin β)⁻¹)),
    mul_le_mul_of_nonneg_left (near' ψ).1 (add_nonneg B0 Λ0), show 0 ≤ (B + Λ) * (σ.mass V + γ) by positivity]

theorem exists_block (thick : T V) {Q : ℕ → Prop} (often : ∃ᶠ j in atTop, Q j ∧ σ.mass (P.fib j V) ≤ γ) {e w : ℝ} (e0 : 0 < e) (w0 : 0 < w) (w1 : w ≤ π / 2)
    (a : ℝ) (d : ℕ) : ∃ ψ ∈ Icc a (a + w), ∃ l : List ℕ, l.Nodup ∧ l.length = d ∧ (∀ j ∈ l, Q j) ∧ τ (σ.hi ψ (P.fibs V l)) ≤ d * (B * γ) + 2 * e := by
  obtain ⟨j, mono, both⟩ := extraction_of_frequently_atTop (often.and_eventually (eventually_gt_atTop 0))
  obtain ⟨hj, pos⟩ := forall_and.1 both
  have Λ0 := add_nonneg h.nonneg.2 h.nonneg.1
  have big (x : ℝ) : ∃ n : ℕ, 0 < n ∧ x ≤ n * e := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const e0).eventually_ge_atTop x)).exists
  obtain ⟨K, K0, hK⟩ := big (2 * (B + Λ) * (d * γ))
  obtain ⟨β, β0, rfl⟩ : ∃ β > 0, w = (K + 1) * β := ⟨w / (K + 1), by positivity, by field_simp⟩
  obtain ⟨M, M0, hM⟩ := big ((B + Λ) * (2 + 2 * (sin β)⁻¹) * ((1 + 6 / β * Fintype.card Unit) * (σ.mass V + 1) + 3 * σ.mass V + γ))
  have t : IsExt V (P.tw (M * d : ℕ) V) (P.fibs V ((List.range (M * d)).map j)) :=
    (isExt_twist_fibres P (List.nodup_range.map mono.injective) (by simp) V).iso₁ (P.zero V)
  obtain ⟨_, u, tri⟩ := id t
  obtain ⟨s, ⟨s₀, s₁⟩, typ⟩ := exists_cuts σ (fun _ : Unit => u) (c := fun _ => σ.mass V + 1) (fun _ => by linarith [σ.mass_nonneg V])
    (fun _ => by rw [σ.mass_iso tri.coneIso', σ.isNorm.shift]; simp) β0 a K
  obtain ⟨k, -, lt, thin⟩ := exists_typical (fun k => ∑ y ∈ .range (M * d), σ.mass (σ.lo (s + k * β) (P.fib (j y) V))) 0 K0
  rw [zero_add] at lt
  have main := h.sum_le thick β0 (by nlinarith [K.cast_nonneg (α := ℝ)]) pos (fun y => (hj y).2) t u (typ (k + 1) lt ())
  have m : s + (k + 1 : ℕ) * β ∈ Icc a (a + (K + 1) * β) := ⟨by nlinarith [(k + 1).cast_nonneg (α := ℝ)], by nlinarith [(Nat.cast_le (α := ℝ)).2 (Nat.succ_le_of_lt lt)]⟩
  have eq : s + k * β = s + (k + 1 : ℕ) * β - β := by push_cast; ring
  rw [eq] at thin
  generalize s + (k + 1 : ℕ) * β = ψ at *
  replace thin : K * ∑ y ∈ .range (M * d), σ.mass (σ.slice (ψ - β) ψ (P.fib (j y) V)) ≤ M * d * γ := by
    simp only [σ.mass_slice (sub_le_self ψ β0.le), Finset.sum_sub_distrib]
    refine thin.trans ((sub_le_self _ (Finset.sum_nonneg fun _ _ => σ.mass_nonneg _)).trans ?_)
    exact (Finset.sum_le_card_nsmul _ _ γ fun y _ => (σ.mass_lo_le ..).trans (hj y).2).trans (by simp)
  obtain ⟨i, -, -, block⟩ := exists_typical (fun i => ∑ y ∈ .range (i * d), τ (σ.hi ψ (P.fib (j y) V))) 0 M0
  simp only [add_one_mul i, Finset.sum_range_add, add_sub_cancel_left, zero_add, zero_mul, Finset.sum_range_zero, sub_zero] at block
  refine ⟨ψ, m, (List.range d).map fun y => j (i * d + y), List.nodup_range.map (mono.injective.comp (add_right_injective _)), by simp,
    by simp [(hj _).1], ?_⟩
  have : 2 * (B + Λ) * ∑ y ∈ .range (M * d), σ.mass (σ.slice (ψ - β) ψ (P.fib (j y) V)) ≤ M * e := le_of_mul_le_mul_left (a := (K : ℝ))
    (by linarith only [mul_le_mul_of_nonneg_left thin Λ0, mul_le_mul_of_nonneg_left hK M.cast_nonneg]) (mod_cast K0)
  rw [map_hi_fibres_eq_sum P h.additive]
  rw [Nat.cast_mul] at main
  exact le_of_mul_le_mul_left (a := (M : ℝ)) (by linarith only [block, main, this, hM]) (mod_cast M0)

theorem fibred (thick : T N) (g0 : ∀ E, 0 ≤ g E) (b : σ.above (-(2 * π / 3)) M) (v : 144 * n * P.vert σ N < γ) : Fibred σ P M N τ g n B γ := by
  intro φ Z H y z small le top t hi lo made e e0
  obtain ⟨_, _⟩ := abs_le.1 small
  obtain ⟨d, rfl⟩ := le.dest
  have gentle := gentle_of_turns h.turns
  have B0 := h.nonneg.2
  obtain ⟨ε, ε0, s⟩ := exists_pos_mul_lt e0 (d * B + 2)
  obtain ⟨δ, δ0, s'⟩ := exists_pos_mul_lt (sub_pos.2 v) (144 * n)
  have k := h.kept.tw (-(y + d : ℕ)) (h.kept.cut (θ := φ - π / 2) (t.map _) lo.mono hi (h.kept.tw _ thick))
  obtain ⟨ψ, m, l, nd, rfl, q, test⟩ := h.exists_block (h.kept.iso (P.add (add_neg_cancel _) Z ≪≫ P.zero Z) k)
    ((P.eventually_le (lt_add_of_pos_right (P.vert σ N) δ0)).and (P.eventually_le (lt_add_of_pos_right (P.vert σ Z) ε0))).frequently ε0
    (w := π / 12) (by angles) (by angles) (φ - π / 6) d
  refine ⟨_, ψ, ⟨m.1, by linarith [m.2]⟩, isExt_twist_fibres P nd (by simp) Z, P.fibre_sum_induction (.zero b) (fun _ _ => .sum) fun j _ => ?_, ?_, ?_⟩
  · exact ((made.tw h.turns lo.mono 1).iso (P.add rfl Z)).quot (P.ext j rfl Z) lo.mono
  · have := (P.isSemi σ).nonneg N
    refine (P.fibre_sum_le_length_mul (low σ _) (c := 144 * (P.vert σ N + δ)) (low_eq_zero (.zero (isZero_zero D)) _ le_rfl) (fun _ _ => (low_biprod ..).le)
      fun j m => ?_).trans (by grw [show l.length ≤ n by omega]; linarith)
    obtain ⟨K, u, a⟩ := exists_fib_above gentle j hi t
    linarith [low_ext σ u (φ - 7 * π / 12) (φ - π / 2), low_eq_zero a _ le_rfl, low_le σ (φ - π / 2) (P.fib j N), q j m]
  · have := P.fibre_sum_le_length_mul (E := Z) (l := l) (-σ.mass ·) (c := -P.vert σ Z) (by simp [σ.mass_zero (isZero_zero D)]) (by simp) fun j _ => neg_le_neg (P.vert_le σ j Z)
    linarith [mul_le_mul_of_nonneg_left this B0, g0 (σ.hi ψ (P.fibs Z l))]

end OnSlopes

end FormsAsCovers.Summit.Transport

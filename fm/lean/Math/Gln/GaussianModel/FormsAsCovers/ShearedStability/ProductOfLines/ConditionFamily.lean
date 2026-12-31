import Gln.GaussianModel.FormsAsCovers.ShearedStability.ProductOfLines.PartialProduct

noncomputable section

namespace FormsAsCovers.Shear.Lines
open CategoryTheory Limits Finset Real Filter Topology RamanujanBound RamanujanBound.Axes RamanujanBound.Lines RamanujanBound.Slicing
open scoped UpperHalfPlane

variable {r : ℕ} {R : Type} [Ring R] [BigLength R] {S : Stable (Val R)} {I : Finset (Fin r)} {j : Fin r}
  {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {T : Type*} [Category T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

variable (S) in
structure IsFamily (I : Finset (Fin r)) (ι : D → (lines r).Large R) (σ : (Fin r → ℍ) → Stability D) : Prop where
  Z (z E) : (σ z).Z E = charge S I z (ι E)
  mass (z E) : (σ z).mass E ≤ massBound I z * total S (ι E) ∧ total S (ι E) ≤ massBound I z * (σ z).mass E
  of_below {z θ E} : (σ z).below θ E → Rows (S.below (θ - ∑ i ∈ I, low (z i))) (ι E)
  of_above {z θ E} : (σ z).above θ E → Rows (S.above (θ - ∑ i ∈ I, top (z i))) (ι E)
  below {z θ E} : Rows (S.below (θ - ∑ i ∈ I, top (z i))) (ι E) → (σ z).below θ E
  cont (z) : ∀ ε > 0, ∀ᶠ z' in 𝓝 z, (σ z).Turns (σ z') id ε
  congr {z z'} : (∀ i ∈ I, z i = z' i) → σ z = σ z'

namespace IsFamily
variable {ι : D → (lines r).Large R} {κ : T → (lines r).Large R} {σ σ' : (Fin r → ℍ) → Stability D} {τ : (Fin r → ℍ) → Stability T}

theorem unique (h : IsFamily S univ ι σ) (k : IsFamily S univ ι σ') : σ = σ' := by
  have eq (z) (t : (σ z).Turns (σ' z) id π) : σ z = σ' z := Stability.eq_of_turns t (funext fun E => (h.Z z E).trans (k.Z z E).symm)
  have loc : IsLocallyConstant fun z => σ z = σ' z := (IsLocallyConstant.iff_eventually_eq _).2 fun z => by
    filter_upwards [h.cont z _ pi_div_two_pos, k.cont z _ pi_div_two_pos] with z' a b
    exact propext ⟨fun e => eq _ (a.symm.comp (e ▸ b)).mono, fun e => eq _ (a.comp (e ▸ b.symm)).mono⟩ |>.symm
  obtain ⟨w, l⟩ := exists_short r
  have l θ : θ - ∑ _ : Fin r, low w ≤ θ + π - ∑ _ : Fin r, top w := by simp only [sum_const, card_fin, nsmul_eq_mul]; linarith
  exact funext fun z => (loc.apply_eq_of_preconnectedSpace (fun _ => w) z).mp <| eq _
    ⟨fun θ _ b => k.below fun a m => (h.of_below b a m).mono (l θ), raises_id_iff.1 fun θ _ b => h.below fun a m => (k.of_below b a m).mono (l θ)⟩

variable [IsTriangulated D] [IsTriangulated T]

theorem add {U : D ⥤ T} {s : D ⥤ D} (h : IsFamily S (I.erase j) κ τ) (m : j ∈ I) (P : ∀ E, Splits j (ι E) (κ (U.obj (s.obj E))) (κ (U.obj E)))
    (a : ∀ z, (σ z).Adds (τ z) U s (z j)) (c : ∀ {z z'}, (∀ i ∈ I, z i = z' i) → σ z = σ z') : IsFamily S I ι σ := by
  have Z (z E) : (σ z).Z E = charge S I z (ι E) := by rw [(a z).charge, h.Z, h.Z, (P E).charge_eq S m]
  have mass (z E) : (σ z).mass E ≤ massBound I z * total S (ι E) ∧ total S (ι E) ≤ massBound I z * (σ z).mass E := by
    have e : massBound I z = factor (z j) * massBound (I.erase j) z := by rw [massBound, ← mul_prod_erase _ _ m, mul_assoc]; rfl
    have := factor_pos (z j)
    have := massBound_pos (I.erase j) z
    have p := h.mass z (U.obj (s.obj E))
    have q := h.mass z (U.obj E)
    rw [e, (P E).total_eq]
    exact ⟨by linear_combination (a z).mass_le_factor E + factor (z j) * (p.1 + q.1),
      by linear_combination massBound (I.erase j) z * (a z).le_factor_mass E + p.2 + q.2⟩
  refine ⟨Z, mass, @fun z θ E b => ?_, @fun z θ E b => ?_, @fun z θ E b => ?_, fun z ε p => ?_, c⟩
  · rw [← add_sum_erase _ _ m, ← sub_sub]
    exact ((P E).below_iff S).2 (((a z).of_below b).imp h.of_below h.of_below)
  · rw [← add_sum_erase _ _ m, ← sub_sub]
    exact ((P E).above_iff S).2 (((a z).of_above b).imp h.of_above h.of_above)
  · rw [← add_sum_erase _ _ m, ← sub_sub, (P E).below_iff] at b
    exact (a z).below (h.below fun e m => (b.1 e m).mono (by linarith [low_neg (z j), top_nonneg (z j)])) (h.below b.2)
  obtain ⟨β, b, η, q, near⟩ := Stability.Adds.near U s (z j)
  obtain ⟨δ, d, l⟩ := _root_.exists_between (lt_min (Stability.rigidBound_pos b.1 b.2) (half_pos p))
  rw [lt_min_iff] at l
  have k := massBound_pos I z
  filter_upwards [((continuous_apply j).tendsto z).eventually near, h.cont z η q, eventually_charge S I z (div_pos d k)] with z' n t w
  refine (Stability.rigid (n (a z) (a z') t) (fun E => ?_) b.2 d.le l.1).mono (by linarith [l.2])
  rw [Z, Z]
  refine (w _).trans ((mul_le_mul_of_nonneg_left (mass z E).2 (div_pos d k).le).trans (le_of_eq ?_))
  field_simp

theorem step {i : T ⥤ Part S I} {U : Part S I ⥤ T} {s : Part S I ⥤ Part S I} [i.Full] [i.Faithful] [U.CommShift ℤ] [U.IsTriangulated]
    [s.CommShift ℤ] [s.IsTriangulated] [s.IsEquivalence] (h : IsFamily S (I.erase j) κ τ) (m : j ∈ I) (L : IsLine i U s)
    (P : ∀ E, Splits j E.obj (κ (U.obj (s.obj E))) (κ (U.obj E))) : ∃ σ, IsFamily S I (·.obj) σ ∧ Twists j s.obj σ := by
  have ex (ρ : Set.range τ) (w : ℍ) : ∃ σ : Stability (Part S I), σ.Adds ρ.1 U s w := by
    obtain ⟨_, z, rfl⟩ := ρ
    have c := Converges.complete (ρ := L.glue (τ z)) (isNorm_total S I) fun a b => ⟨_, converges_along S I _ _, fun E p q =>
      ⟨E.2, ((P E).above_iff S).2 ⟨h.of_above p.1, h.of_above p.2⟩, ((P E).below_iff S).2 ⟨h.of_below q.1, h.of_below q.2⟩⟩⟩
    have n := (τ z).isNorm
    have N : IsNorm fun E => (τ z).mass ((s ⋙ U).obj E) + (τ z).mass (U.obj E) := by
      refine ⟨fun t => by linarith [n.le_add (t.map (s ⋙ U)), n.le_add (t.map U)], fun A => ?_, ?_⟩
      · exact congrArg₂ _ ((n.iso (((s ⋙ U).commShiftIso (1 : ℤ)).app A)).trans (n.shift_one _))
          ((n.iso ((U.commShiftIso (1 : ℤ)).app A)).trans (n.shift_one _))
      · intro A
        rw [add_eq_zero_iff_of_nonneg (n.nonneg _) (n.nonneg _), n.eq_zero, n.eq_zero]
        exact ⟨fun h => L.isZero h.1 h.2, fun h => ⟨(s ⋙ U).map_isZero h, U.map_isZero h⟩⟩
    refine (Slicing.pair (L.turns₀ _) (L.turns₁ _) (c.of_le (c := massBound (I.erase j) z) (c' := massBound (I.erase j) z) N
      (fun E => ?_) fun E => ?_) (w.im_pos.trans_le (im_le_norm' w)) (w.im_pos.trans_le (im_le_norm w))
      ((low_neg w).le.trans (top_nonneg w)) (top_lt w)).imp fun _ h => h.1 <;> rw [Functor.comp_obj, (P E).total_eq]
    · linear_combination (h.mass z (U.obj (s.obj E))).2 + (h.mass z (U.obj E)).2
    · linear_combination (h.mass z (U.obj (s.obj E))).1 + (h.mass z (U.obj E)).1
  choose σ a using ex
  refine ⟨fun z => σ ⟨τ z, z, rfl⟩ (z j), h.add m P (fun z => a ⟨τ z, z, rfl⟩ _) fun e => ?_, fun z => ?_⟩
  · simp only [e j m, h.congr fun i m => e i (mem_of_mem_erase m)]
  have e : τ (Function.update z j ((1 : ℝ) +ᵥ z j)) = τ z := h.congr fun i m => Function.update_of_ne (ne_of_mem_erase m) ..
  simp only [e, Function.update_self]
  exact ⟨fun θ E => by rw [(a _ (z j)).eq_comap L (a _ _)]; rfl, Stability.Adds.turns_vadd (a _) _⟩

end IsFamily

theorem exists_family_step (m : j ∈ I) {τ : (Fin r → ℍ) → Stability (Part S (I.erase j))} (h : IsFamily S (I.erase j) (·.obj) τ) :
    ∃ σ : (Fin r → ℍ) → Stability (Part S I), IsFamily S I (·.obj) σ ∧ Twists j (Part.lower S m).obj σ :=
  have ⟨_, _, _, L, P⟩ := Part.exists_line S m; h.step m L P

variable (S)

theorem isFamily_empty : IsFamily S ∅ (·.obj) fun _ => S.σ.comap (Part.value r S) := by
  have one : 1 ∈ RamanujanBound.Lines.box r 0 := mem_box.2 fun _ => .inr rfl
  have z (E : Part S (∅ : Finset (Fin r))) {a} := isZero_rowAt (a := a) (E.2.2 · (by simp))
  refine ⟨fun _ E => ?_, fun _ E => ?_, @fun _ θ E b a m => ?_, @fun _ θ E b a m => ?_, fun b => (b 1 one).snd.mono (by simp),
    fun _ _ p => .of_forall fun _ => (Turns.refl _).mono, fun _ => rfl⟩
  · rw [charge, sum_eq_single_of_mem 1 one fun a m n => by rw [S.Z_zero (z E m n), mul_zero], prod_empty, one_mul]
    exact (S.Z_eq (E.2.1 1)).symm
  · have e : S.σ.mass ((Part.value r S).obj E) = total S E.obj :=
      ((sum_eq_single_of_mem 1 one fun a m n => S.mass_zero (z E m n)).trans (S.mass_eq (E.2.1 1))).symm
    simp only [Stability.mass_comap, e, massBound, prod_empty, and_self]
    linarith [total_nonneg S E.obj]
  · obtain rfl | n := eq_or_ne a 1
    exacts [Cond.below.mono (a := θ) ⟨E.2.1 1, b⟩ (by simp), .zero (z E m n)]
  · obtain rfl | n := eq_or_ne a 1
    exacts [Cond.above.mono (a := θ) ⟨E.2.1 1, b⟩ (by simp), .zero (z E m n)]

theorem exists_family (I : Finset (Fin r)) : ∃ σ : (Fin r → ℍ) → Stability (Part S I), IsFamily S I (·.obj) σ := by
  induction I using Finset.eraseInduction with | H I h
  obtain rfl | ⟨j, m⟩ := I.eq_empty_or_nonempty
  · exact ⟨_, isFamily_empty S⟩
  · exact (exists_family_step m (h j m).choose_spec).imp fun _ h => h.1

end FormsAsCovers.Shear.Lines

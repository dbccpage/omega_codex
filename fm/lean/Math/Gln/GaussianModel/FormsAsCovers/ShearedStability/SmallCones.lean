import Gln.GaussianModel.FormsAsCovers.ShearedStability.Defs

noncomputable section
namespace FormsAsCovers.Shear
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D] {σ τ : Stability D} {up : D → D} {κ κ' β C : ℝ}

theorem Slight.mono (h : Slight σ up κ) (l : κ ≤ κ') : Slight σ up κ' :=
  fun E => (h E).imp fun _ k => k.mono (mul_le_mul_of_nonneg_right l (σ.mass_nonneg E))

theorem Slight.of_comparable (h : Slight σ up κ) (c : Comparable σ τ C) (p : 0 ≤ C) (q : 0 ≤ κ) : Slight τ up (C ^ 2 * κ) :=
  fun E => (h E).imp fun _ k => (k.of_le p c.le).mono (by grw [c.ge E]; linarith)

theorem Slight.mass_le (h : Slight σ up κ) (E : D) : σ.mass (up E) ≤ (1 + κ) * σ.mass E := by
  linarith [neg_le_of_abs_le (σ.isNorm.abs_sub_le (h E).choose_spec)]

theorem Slight.le_mass (h : Slight σ up κ) (E : D) : (1 - κ) * σ.mass E ≤ σ.mass (up E) := by
  linarith [le_of_abs_le (σ.isNorm.abs_sub_le (h E).choose_spec)]

theorem Slight.norm_sub_le (h : Slight σ up κ) (E : D) : ‖σ.Z (up E) - σ.Z E‖ ≤ κ * σ.mass E := by
  obtain ⟨_, C, _, t, l⟩ := h E
  rw [σ.additive t.isExt, add_sub_cancel_left]; exact (σ.norm_Z_le C).trans l

variable {F : D ⥤ D} [F.IsEquivalence]

theorem Slight.turns (h : Slight σ F.obj κ) (l : β ∈ Icc 0 π) (p : κ ∈ Icc 0 (1 / 3)) (k : 4 * κ < 1 - cos β) : σ.Turns σ.toSlicing F.obj β := by
  obtain ⟨p, p'⟩ := p
  have key {A X Q : D} (e : F.obj X ≅ Q) (a : (1 - cos β) * σ.mass A ≤ 2 * (κ * σ.mass X)) (b : σ.mass Q ≤ σ.mass (F.obj A)) : IsZero Q := by
    have x := σ.mass_nonneg X; have y := σ.mass_nonneg A
    have u : σ.mass X ≤ 2 * σ.mass A := by nlinarith [h.le_mass X, h.mass_le A, σ.mass_iso e]
    have : σ.mass A ≤ 0 := by nlinarith
    exact σ.isZero_of_mass (by nlinarith [h.mass_le A])
  refine ⟨fun θ E b => isZero_hi.1 ?_, fun θ E a => isZero_lo.1 ?_⟩
  · obtain ⟨X, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage F (σ.hi (θ + β) (F.obj E))
    obtain ⟨g, eg⟩ := F.map_surjective (σ.hiπ (θ + β) (F.obj E) ≫ e.inv)
    obtain ⟨_, K, _, t, c⟩ := h X
    refine key (A := σ.lo θ X) e ?_ ((σ.mass_retract ⟨σ.hiMap (θ + β) (F.map (b.lift g)),
      (σ.above_hi ..).desc (F.map (σ.loι θ X) ≫ e.hom), (σ.above_hi ..).hom_ext ?_⟩).trans (σ.mass_hi_le ..))
    · linarith [σ.mass_lo_ext (b := θ) (a := θ + β) t.isExt.inv l, σ.mass_lo_eq_zero.2 ((σ.above_hi ..).of_iso e.symm),
        σ.mass_lo_le (θ + β) (K⟦(-1 : ℤ)⟧), σ.mass_shift K (-1)]
    · simp [← F.map_comp_assoc, eg]
  · obtain ⟨X, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage F (σ.lo (θ - β) (F.obj E))
    obtain ⟨g, eg⟩ := F.map_surjective (e.hom ≫ σ.loι (θ - β) (F.obj E))
    obtain ⟨_, K, _, t, c⟩ := h X
    refine key (A := σ.hi θ X) e ?_ ((σ.mass_retract ⟨(σ.below_lo ..).lift (e.inv ≫ F.map (σ.hiπ θ X)),
      σ.loMap (θ - β) (F.map (a.desc g)), (σ.below_lo ..).hom_ext ?_⟩).trans (σ.mass_lo_le ..))
    · linarith [σ.mass_hi_ext (b := θ) (a := θ - β) t.isExt.inv l, σ.mass_hi_eq_zero.2 ((σ.below_lo ..).of_iso e.symm),
        σ.mass_hi_le (θ - β) (K⟦(-1 : ℤ)⟧), σ.mass_shift K (-1)]
    · simp [← F.map_comp, eg]

theorem Slight.gentle (h : Slight σ F.obj (1 / 32)) : σ.Turns σ.toSlicing F.obj (π / 6) := by
  refine h.turns ⟨by angles, by angles⟩ (by norm_num) ?_
  have : √3 < 7 / 4 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  rw [cos_pi_div_six]; linarith

theorem sum_mass_le {E K : ℕ → D} (t : ∀ j, IsExt (E j) (E (j + 1)) (K j)) (p : ∀ i j, i < j → Perp (K j) ((K i)⟦(1 : ℤ)⟧)) (n : ℕ) :
    ∑ j ∈ .range n, σ.mass (K j) ≤ σ.mass (E 0) + σ.mass (E n) := by
  suffices ∃ Q, IsExt (E 0) (E n) Q ∧ σ.mass Q = ∑ j ∈ .range n, σ.mass (K j) ∧ ∀ j ≥ n, Perp (K j) (Q⟦(1 : ℤ)⟧) by
    obtain ⟨Q, t, e, -⟩ := this
    exact e ▸ σ.isNorm.le₃ t
  induction n with
  | zero =>
    exact ⟨_, .id_zero _ (isZero_zero D), by simp [σ.mass_zero (isZero_zero D)], fun _ _ => .zero_right (Functor.map_isZero _ (isZero_zero D))⟩
  | succ n ih =>
    obtain ⟨Q, s, e, q⟩ := ih
    obtain ⟨W, u, v⟩ := s.assoc (t n)
    refine ⟨W, u, ?_, fun j l => (v.shift 1).perp_right (q j (by omega)) (p n j l)⟩
    obtain ⟨f, g, h, d⟩ := v
    obtain ⟨i, -⟩ := Pretriangulated.exists_iso_binaryBiproduct_of_distTriang _ d (q n le_rfl h)
    rw [Finset.sum_range_succ, ← e]; exact (σ.mass_iso i).trans (σ.mass_biprod ..)

theorem slight_of_sum {n : ℕ} (p : 0 < n) (h : ∀ E, ∃ K : ℕ → D, (∀ j, IsExt E (up E) (K j)) ∧ ∑ j ∈ .range n, σ.mass (K j) ≤ C * σ.mass E) :
    Slight σ up (C / n) := fun E => by
  obtain ⟨K, t, l⟩ := h E
  obtain ⟨j, -, k⟩ := Finset.exists_le_of_sum_le (s := .range n) (g := fun _ => C / n * σ.mass E) ⟨0, by simpa⟩ (l.trans (by simp; field_simp; rfl))
  obtain ⟨f, g, s⟩ := t j
  exact ⟨f, _, g, s, k⟩

theorem slight_of_pencil (x : ℕ → ∀ E, E ⟶ up E) (koszul : ∀ j E, Nonempty (cone (x j (up E)) ≅ cone (x j E)))
    (perp : ∀ i j, i < j → ∀ A B, Perp (cone (x j A)) ((cone (x i B))⟦(1 : ℤ)⟧)) {n : ℕ} (p : 0 < n) (h : ∀ E, σ.mass (up^[n] E) ≤ C * σ.mass E) :
    Slight σ up ((1 + C) / n) := by
  refine slight_of_sum p fun E => ⟨fun j => cone (x j E), fun _ => ext_cone _, ?_⟩
  have e j k : σ.mass (cone (x j (up^[k] E))) = σ.mass (cone (x j E)) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', σ.mass_iso (koszul ..).some, ih]
  have := sum_mass_le (σ := σ) (E := fun j => up^[j] E) (K := fun j => cone (x j (up^[j] E)))
    (fun j => by simp only [Function.iterate_succ_apply']; exact ext_cone _) (fun i j l => perp i j l _ _) n
  simp only [e, Function.iterate_zero_apply] at this
  linarith [h E]

end FormsAsCovers.Shear

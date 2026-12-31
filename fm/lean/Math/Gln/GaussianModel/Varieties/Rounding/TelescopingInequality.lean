import Gln.GaussianModel.Ramanujan.Stability.Mass

noncomputable section
namespace GaussianVarieties.Round
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Slicing RamanujanBound.Stability MeasureTheory
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  (σ : Stability D) (θ : ℝ) {A B C G : D} {f : A ⟶ B} {g : B ⟶ C}

def error (E : D) : ℝ := σ.mass (σ.slice (θ - 2 * π) θ E)

def potential (E : D) : ℝ := σ.proj θ (σ.slice (θ - π / 2) θ E)

theorem potential_le (E : D) : |potential σ θ E| ≤ error σ θ E := ((σ.abs_proj_le ..).trans (σ.norm_Z_le _)).trans <|
  (le_add_of_nonneg_left (σ.mass_nonneg _)).trans (σ.mass_cuts (σ.cuts_slice (a := θ - 2 * π) (by angles) (by angles) E)).ge

theorem cone_hi (t : IsTri f g) {p : σ.hi θ B ⟶ G} (c : IsTri (σ.hiMap θ f) p) : (∃ (Y : D) (i : Y ⟶ G) (q : G ⟶ σ.hi θ C), σ.IsCut θ i q ∧ p ≫ q = σ.hiMap θ g) ∧
    σ.mass (σ.lo θ G) ≤ 5 * error σ θ C + potential σ θ B - potential σ θ A := by
  obtain ⟨Z, z, tz⟩ := IsTri.cone (f ≫ σ.hiπ θ B)
  obtain ⟨_, a⟩ := (σ.isTri θ A).rot; obtain ⟨_, b⟩ := (σ.isTri θ B).rot
  obtain ⟨u, _, t₁, e₁, -⟩ := t.exists_octahedron b tz
  obtain ⟨_, v, t₂, -, e₂⟩ := a.exists_octahedron c (σ.π_hiMap θ f ▸ tz)
  have iso {X Y W : D} {u : X ⟶ Y} {w : Y ⟶ W⟦(1 : ℤ)⟧} (t : IsTri u w) (l : σ.below θ W) : IsIso (σ.hiMap θ u) := by
    obtain ⟨_, t⟩ := t.inv
    obtain ⟨F, _, k⟩ := IsTri.cocone (u ≫ σ.hiπ θ Y)
    obtain ⟨_, _, o, -⟩ := t.octahedral_cocone (σ.isTri θ Y) k
    obtain ⟨e, h⟩ := (σ.isCut θ X).unique_hi ⟨k, o.isExt.below₂ ((l.shift (θ := θ - π) 1).shift (-1)) (σ.below_lo ..), σ.above_hi ..⟩
    exact (σ.above_hi θ Y).hom_ext (h.trans (σ.π_hiMap θ u).symm) ▸ e.isIso_hom
  have := iso t₁ (σ.below_lo ..); have := iso t₂.rot.choose_spec ((σ.below_lo θ A).shift 1)
  let e := asIso (σ.hiMap θ u ≫ σ.hiMap θ v)
  refine ⟨⟨_, _, _, ⟨(σ.isTri θ G).comp_iso e.inv, σ.below_lo .., σ.above_hi ..⟩,
    (σ.above_hi θ C).hom_ext ((cancel_mono e.hom).1 (by simp [e, reassoc_of% e₁, reassoc_of% e₂]))⟩, ?_⟩
  have err (α) (l : θ - π ≤ α) : σ.rk α (σ.lo θ C) ≤ error σ θ C := (σ.rk_hi (a := θ - 2 * π) _).ge.trans (σ.rk_le_mass ..)
  have top (α) (l : θ - π / 2 ≤ α) : σ.rk α (σ.lo θ G) ≤ error σ θ C := by
    linarith [σ.rk_le₂ t₁.isExt α, σ.rk_le₃ t₂.isExt α, σ.rk_of_below (θ := α) ((σ.below_lo θ B).shift (θ := θ - π) 1), σ.rk_iso (θ := α) e, err α (by angles),
      σ.rk_of_below (θ := α + π) ((σ.below_lo θ A).shift (θ := θ - π) 1), σ.rk_cuts (θ := α) (σ.cuts θ G), σ.rk_cuts (θ := α) (σ.cuts θ C)]
  have h : σ.Between (θ - π) θ (σ.lo θ G) := (c.isExt.above₃ (σ.above_hi θ A) (σ.above_hi θ B).mono).between_lo θ
  obtain ⟨I, P, -, i, s, s', -⟩ := σ.exists_defect t.isExt (θ - π / 2)
  have low : -σ.proj θ I ≤ error σ θ C := by
    grw [← σ.proj_sub_pi, ← σ.rk_eq_proj i.mono, σ.rk_le₃ s', σ.rk_of_below (s.below₃ (σ.below_lo ..) (σ.below_lo ..)), zero_add, σ.rk_lo C, ← σ.rk_lo (a := θ) C, err _ le_rfl]
  have mass : σ.mass (σ.lo θ G) + σ.proj θ (σ.lo θ G) ≤ σ.proj (θ - π / 2) (σ.lo θ G) + 2 * σ.rk θ (σ.lo θ G) := by
    have int {f : ℝ → ℝ} (h : Continuous f := by fun_prop) := σ.integrable h (σ.lo θ G)
    rw [← le_sub_iff_add_le, proj_eq_integral, proj_eq_integral, rk, ← integral_const_mul, ← integral_add (int) (int), ← integral_sub (int) (int), ← mul_one (σ.mass _)]
    refine σ.mass_mul_le_integral (int) ((σ.ae_of_between h).mono fun t ⟨l, k⟩ => ?_)
    rw [show t - (θ - π / 2) = π / 2 - (θ - t) by ring, cos_pi_div_two_sub, ← cos_neg, neg_sub, arch_sub_comm]
    have := sin_nonneg_of_nonneg_of_le_pi (x := θ - t) (by angles) (by angles); have := sin_sq_add_cos_sq (θ - t)
    obtain m | m := le_total (θ - t) (π / 2)
    · rw [arch_of_le (by rwa [abs_of_nonneg (by angles)])]; nlinarith [cos_nonneg_of_mem_Icc ⟨by angles, m⟩]
    · nlinarith [arch_nonneg (θ - t), cos_nonpos_of_pi_div_two_le_of_le m (by angles), sin_le_one (θ - t), neg_one_le_cos (θ - t)]
  have add := σ.proj_additive θ
  have cut (E) := add (σ.isExt θ E); have cut' (E) := add (σ.cuts_lo (a := θ - π / 2) (b := θ) (by angles) E).1
  have := (abs_le.1 (potential_le σ θ C)).1
  unfold potential at *
  linarith [add s, add s', add t.isExt, add c.isExt, cut A, cut B, cut C, cut G, cut' A, cut' B, cut' C, add.iso e, top θ (by angles), top _ le_rfl,
    σ.rk_eq_proj (θ := θ - π / 2) h.mono]

end GaussianVarieties.Round

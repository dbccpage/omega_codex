import Gln.GaussianModel.Ramanujan.Descent.DiagramMassCost

noncomputable section

namespace RamanujanBound.Descent

open CategoryTheory Limits Real Set Slicing

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D] {σ : Stability D} {J J' : Type*} [Category J] [Category J'] {G : (J ⥤ D) → ℝ} {S : J → D → Prop} {o : J}
  {a c l w θ φ η : ℝ} {ζ : D → ℝ} {A B T : D} {L : Line σ c}

theorem rk_retract (r : Retract A B) : σ.rk θ A ≤ σ.rk θ B := by
  obtain ⟨C, ⟨e⟩⟩ := exists_biprod_of_retract r
  let F := σ.sliceFunctor (θ - π / 2) (θ + π / 2)
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  have : σ.rk θ B = σ.rk θ A + σ.rk θ C := by
    simp only [σ.rk_eq_slice]; exact ((σ.proj_additive θ).iso (F.mapIso e ≪≫ F.mapBiprod A C)).trans ((σ.proj_additive θ).biprod ..)
  linarith [σ.rk_nonneg θ C]

theorem mass_le_two_proj (h : σ.Between (θ - π / 3) (θ + π / 3) A) : σ.mass A ≤ 2 * σ.proj θ A := by
  have := σ.mass_mul_cos_le h (by angles)
  rw [cos_pi_div_three] at this; linarith

structure Bounds (L : Line σ c) (S : J → D → Prop) (o : J) (G : (J ⥤ D) → ℝ) (ζ : D → ℝ) (a l : ℝ) : Prop where
  c_nonneg : 0 ≤ c
  a_nonneg : 0 ≤ a
  l_nonneg : 0 ≤ l
  cost : IsWeightedConeMassSumCost σ G
  hereditary (j) : Hereditary σ (S j)
  up (j E) : S j E → S j (L.up.obj E)
  additive : TriAdditive ζ
  bound (E) : |ζ E| ≤ a * σ.mass E
  fibre (Y : J ⥤ D) : (∀ j, S j (Y.obj j)) → ζ (Y.obj o) - ζ (L.up.obj (Y.obj o)) ≤ l * σ.mass (Y.obj o) + G Y

namespace Bounds

variable (H : Bounds L S o G ζ a l)
include H

theorem le (h : σ.mass A ≤ η) : ζ A ≤ a * η := (le_of_abs_le (H.bound A)).trans (mul_le_mul_of_nonneg_left h H.a_nonneg)

theorem iterate (n : ℕ) (B : J ⥤ D) (s : ∀ j, S j (B.obj j)) (b : σ.Between (φ - π / 2) φ (B.obj o))
    (f : σ.below (φ - π) (L.fib (B.obj o))) (e : T ⟶ B.obj o) (k : L.Kills n e) (r : σ.rk (φ - π / 3) (cone e) ≤ η) :
    ζ (B.obj o) ≤ 2 * a * (σ.proj (φ - π / 2) (B.obj o) + η) + 2 * n * l * σ.proj (φ - π / 3) (B.obj o) + (13 * c + 1) ^ n * G B := by
  have := H.c_nonneg; have := H.a_nonneg; have := H.l_nonneg
  have pos {θ E} (h : σ.Between (θ - π / 2) (θ + π / 2) E) : 0 ≤ σ.proj θ E := σ.rk_eq_proj h ▸ σ.rk_nonneg ..
  induction n generalizing B with
  | zero =>
    obtain ⟨u, hu⟩ := (tri_cone e).desc (𝟙 _) ((Category.comp_id e).trans k)
    have := H.le (A := B.obj o) (η := 2 * η) (by
      linarith [rk_retract (σ := σ) (θ := φ - π / 3) ⟨_, u, hu⟩, σ.rk_eq_proj (θ := φ - π / 3) b.mono, mass_le_two_proj (θ := φ - π / 3) b.mono])
    simp only [Nat.cast_zero, pow_zero]
    linarith [H.cost.nonneg B, mul_nonneg H.a_nonneg (pos (θ := φ - π / 2) b.mono)]
  | succ n ih =>
    obtain ⟨θ, l₁, l₂, g⟩ := H.cost.exists_hi (B ⋙ L.up) φ
    replace g := g.trans (mul_le_mul_of_nonneg_left (H.cost.up_le L B) (by simp))
    let A := L.up.obj (B.obj o)
    have bA : σ.Between (φ - 2 * π / 3) φ A := ⟨(L.turns.above b.above).mono, (ext_cone _).below₂ b.below f.mono⟩
    have bW := bA.above.between_lo θ
    have bC : σ.below (φ - π) (cone (σ.hiπ θ A)) := ((σ.below_lo θ A).shift 1).of_iso (σ.isTri θ A).coneIso'.symm
    have bF : σ.Between (φ - π / 2) φ ((L.fib (B.obj o))⟦(-1 : ℤ)⟧) := ⟨(L.above_fib b.above).shift _, f.shift _⟩
    have z t : σ.proj t (B.obj o) = σ.proj t ((L.fib (B.obj o))⟦(-1 : ℤ)⟧) + (σ.proj t (σ.lo θ A) + σ.proj t (σ.hi θ A)) := by
      rw [← σ.proj_additive t (σ.isExt θ A)]; exact σ.proj_additive t (ext_cone _).inv
    have h₁ : ζ (σ.hi θ A) ≤ 2 * a * (σ.proj (φ - π / 2) (σ.hi θ A) + η) + 2 * n * l * σ.proj (φ - π / 3) (σ.hi θ A) + _ :=
      ih ((B ⋙ L.up) ⋙ σ.hiFunctor θ) (fun j => (H.hereditary j).hi θ (H.up j _ (s j))) (bA.below.between_hi θ).mono
        (L.below_fib_of_map (σ.hiπ θ A) (f.of_iso (L.koszul _).some.symm) bC) ((e ≫ L.x _) ≫ σ.hiπ θ A) (Line.Kills.comp (n := n) (e := e ≫ L.x _) k _)
        ((σ.rk_le₂ (ext_comp (Category.assoc e (L.x _) (σ.hiπ θ A)).symm) _).trans (by
          rw [σ.rk_of_below ((ext_comp rfl).below₂ f bC)]; linarith))
    have h₂ : ζ (σ.hi θ A) ≤ 2 * a * (σ.proj (φ - π / 2) (B.obj o) - σ.proj (φ - π / 2) (σ.lo θ A) + η) +
        2 * n * l * σ.proj (φ - π / 3) (B.obj o) + (13 * c + 1) ^ n * (13 * (c * G B)) := by
      refine h₁.trans ?_
      gcongr
      · linarith [z (φ - π / 2), pos (θ := φ - π / 2) bF.mono]
      · linarith [z (φ - π / 3), pos (θ := φ - π / 3) bF.mono, pos (θ := φ - π / 3) bW.mono]
    have h₃ : G B ≤ (13 * c + 1) ^ n * G B := le_mul_of_one_le_left (H.cost.nonneg B) (one_le_pow₀ (by linarith))
    rw [pow_succ]; push_cast
    linarith [H.fibre B s, H.additive (σ.isExt θ A), H.le (mass_le_two_proj (θ := φ - π / 2) bW.mono),
      mul_le_mul_of_nonneg_left (mass_le_two_proj (θ := φ - π / 3) b.mono) H.l_nonneg]

theorem narrow {O P N : J ⥤ D} (p : O ⟶ P) (n : O ⟶ N) (sO : ∀ j, S j (O.obj j)) (sP : ∀ j, S j (P.obj j)) (sN : ∀ j, S j (N.obj j))
    (hw : w ∈ Icc 0 1) (bO : ∀ j, σ.Between (φ - w) φ (O.obj j)) (bP : σ.Between (φ - w) φ (P.obj o)) (bN : σ.Between (φ - w) φ (N.obj o))
    {R : ℕ} (sep : L.Apart R (P.obj o) (N.obj o)) :
    ζ (P.obj o) ≤ (4 * a * w + 2 * R * l) * σ.mass (P.obj o) +
      ((9 * a + 2 * R * l) * (σ.mass (cone (p.app o)) + σ.mass (cone (n.app o))) + 13 * (13 * c + 1) ^ R * (G O + G P + G N)) := by
  have := H.c_nonneg; have := H.a_nonneg; have := H.l_nonneg; have := hw.1; have := hw.2; have := pi_gt_three
  let g : O ⟶ both P N := { app j := biprod.lift (p.app j) (-n.app j) }
  obtain ⟨θ, l₁, l₂, cost⟩ := H.cost.exists_cokernels g φ
  have low j : σ.below (θ + π) (O.obj j) := (bO j).below.mono
  let f := biprod.lift (p.app o) (-n.app o)
  let u := biprod.inl ≫ toCone f
  generalize hη : σ.mass (cone (p.app o)) + σ.mass (cone (n.app o)) = η
  have mu : σ.mass (cone u) = σ.mass (cone (n.app o)) := by
    rw [σ.mass_iso (cross (tri_cone f) (.biprod _ _)).some, biprod.lift_snd, σ.mass_iso (coneNeg _)]
  have lu : σ.mass (cone u) ≤ η := by linarith [σ.mass_nonneg (cone (p.app o))]
  have bA : σ.Between (φ - w - π) φ (cone f) :=
    ⟨(ext_cone f).above₃ (bO o).above (bP.biprod bN).above.mono, (ext_cone f).below₃ (bO o).below (bP.biprod bN).below⟩
  have bC : σ.below (φ - π) (cone (σ.hiπ θ (cone f))) := ((σ.below_lo θ _).shift 1).of_iso (σ.isTri θ _).coneIso'.symm
  have bF : σ.below (φ - π) (L.fib (cone f)) := L.below_fib_of_map (toCone f) (.zero (L.isIso_iff.1 (L.avoids_biprod sep.left sep.right)))
    (((bO o).below.shift 1).of_iso (tri_cone f).coneIso'.symm)
  have k := sep.kills (p.app o) u (n.app o) (biprod.inr ≫ toCone f) (by
    have := (congrArg (· ≫ toCone f) biprod.lift_eq).symm.trans (tri_cone f).zero
    simpa [add_neg_eq_zero] using this)
  have h₁ : ζ (σ.hi θ (cone f)) ≤ 2 * a * (σ.proj (φ - π / 2) (σ.hi θ (cone f)) + η) + 2 * R * l * σ.proj (φ - π / 3) (σ.hi θ (cone f)) + _ :=
    H.iterate R (cokernels g low) (fun j => (H.hereditary j).push (g.app j) (low j) (sO j) (sP j) (sN j)) (bA.below.between_hi θ).mono
      (L.below_fib_of_map _ bF bC) ((p.app o ≫ u) ≫ σ.hiπ θ _) (k.comp _) ((σ.rk_le₂ (ext_comp (g := σ.hiπ θ (cone f)) rfl) _).trans (by
        rw [σ.rk_of_below bC]
        linarith [σ.rk_le_mass (φ - π / 3) (cone (p.app o ≫ u)), σ.isNorm.le_add (ext_comp (f := p.app o) (g := u) rfl)]))
  have pm t E := abs_le.1 ((σ.abs_proj_le t E).trans (σ.norm_Z_le E))
  have mA := (σ.mass_lo_add_hi θ _).trans_le (σ.isNorm.le_add (ext_cone u))
  have mW : σ.mass (σ.lo θ (cone f)) ≤ 2 * w * σ.mass (P.obj o) + 4 * η := by
    have h₁ := σ.mass_mul_cos_le (θ := φ - π) (w := π - π / 3) (bA.above.between_lo θ).mono (by angles)
    rw [cos_pi_sub, cos_pi_div_three, proj_sub_pi] at h₁
    have h₂ : 1 - w ≤ cos w := by nlinarith [one_sub_sq_div_two_le_cos (x := w)]
    linarith [σ.mass_mul_cos_le (θ := φ) (w := w) bP.mono (by angles), mul_le_mul_of_nonneg_left h₂ (σ.mass_nonneg (P.obj o)),
      σ.proj_additive φ (ext_cone u), σ.proj_additive φ (σ.isExt θ (cone f)), (pm φ (cone u)).1, (pm φ (σ.hi θ (cone f))).2]
  have h₂ : ζ (σ.hi θ (cone f)) ≤ 2 * a * (w * σ.mass (P.obj o) + η + η) + 2 * R * l * (σ.mass (P.obj o) + η) +
      (13 * c + 1) ^ R * (13 * (G O + G P + G N)) := by
    refine h₁.trans ?_
    gcongr
    · have h₁ := σ.mass_mul_cos_le (θ := φ - π / 2 + π) (w := w + π / 2) bP.mono (by angles)
      have h₂ := proj_sub_pi σ (φ - π / 2 + π) (P.obj o)
      rw [cos_add_pi_div_two] at h₁; rw [add_sub_cancel_right] at h₂
      linarith [σ.rk_eq_proj (θ := φ - π / 2) (bA.below.between_hi θ).mono, σ.rk_eq_proj (θ := φ - π / 2) bP.mono,
        σ.rk_le₂ (ext_cone (σ.hiπ θ (cone f))) (φ - π / 2), σ.rk_of_below (θ := φ - π / 2) bC, σ.rk_le₂ (ext_cone u) (φ - π / 2),
        σ.rk_le_mass (φ - π / 2) (cone u), mul_le_mul_of_nonneg_left (sin_le hw.1) (σ.mass_nonneg (P.obj o))]
    · linarith [(pm (φ - π / 3) (σ.hi θ (cone f))).2, σ.mass_nonneg (σ.lo θ (cone f))]
    · linarith [cost low, H.cost.both_le P N]
  linarith [H.le mW, H.additive (ext_cone u), H.additive (σ.isExt θ (cone f)), neg_le_of_abs_le (H.bound (cone u)),
    mul_le_mul_of_nonneg_left lu H.a_nonneg]

theorem roof {O P N : J ⥤ J'} (p : O ⟶ P) (n : O ⟶ N) {S' : J' → D → Prop} (hS : ∀ j, Hereditary σ (S' j))
    (sO : ∀ j E, S' (O.obj j) E → S j E) (sP : ∀ j E, S' (P.obj j) E → S j E) (sN : ∀ j E, S' (N.obj j) E → S j E) (hw : w ∈ Ioc 0 1)
    {R : ℕ} (sep : ∀ X Y, S' (P.obj o) X → S' (N.obj o) Y → L.Apart R X Y) (X : J' ⥤ D) (s : ∀ j, S' j (X.obj j)) :
    ζ (X.obj (P.obj o)) ≤ (4 * a * w + 2 * R * l) * σ.mass (X.obj (P.obj o)) + (1 + 12 / w) *
      ((9 * a + 2 * R * l) * (σ.mass (cone (X.map (p.app o))) + σ.mass (cone (X.map (n.app o)))) +
        13 * (13 * c + 1) ^ R * (G (O ⋙ X) + G (P ⋙ X) + G (N ⋙ X))) :=
  have := H.c_nonneg; have := H.a_nonneg; have := H.l_nonneg
  ((((IsWeightedConeMassSumCost.single (p.app o)).add (.single (n.app o))).mul (w := 9 * a + 2 * R * l) (by positivity)).add
    ((((H.cost.comp O).add (H.cost.comp P)).add (H.cost.comp N)).mul (w := 13 * (13 * c + 1) ^ R) (by positivity))).of_narrow hS H.additive hw.1
    (fun _ X s b => H.narrow (Functor.whiskerRight p X) (Functor.whiskerRight n X) (fun _ => sO _ _ (s _)) (fun _ => sP _ _ (s _))
      (fun _ => sN _ _ (s _)) (Ioc_subset_Icc_self hw) (fun _ => b _) (b _) (b _) (sep _ _ (s _) (s _))) X s

end Bounds

end RamanujanBound.Descent

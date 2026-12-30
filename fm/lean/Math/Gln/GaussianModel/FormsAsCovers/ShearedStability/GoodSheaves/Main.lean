import Gln.GaussianModel.FormsAsCovers.ShearedStability.GoodSheaves.SlopeInterval
import Gln.GaussianModel.FormsAsCovers.ShearedStability.GoodSheaves.SectionSpan

noncomputable section
namespace FormsAsCovers.Shear.Good
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D] {σ : Stability D} {up : D ⥤ D} [up.CommShift ℤ] [up.IsTriangulated] [up.Faithful] {x y : ∀ E, E ⟶ up.obj E}
  {C C' : Type*} [Category C] [Abelian C] [Category C'] [Abelian C'] {F : C ⥤ D} [F.Additive] {δ : C → ℝ} {δ' : C' → ℝ} {E O S T X : C} {ξ c e z : End E}
  {n : ℕ} {β A s m ρ η κ τ w Λ : ℝ}

structure IsValue (σ : Stability D) (F : C ⥤ D) : Prop where
  heart (X : C) : InHeart σ (F.obj X)
  tri {S : ShortComplex C} : S.ShortExact → IsTri (F.map S.f) (F.map S.g)

theorem isValue (F : C ⥤ σ.Heart (-(π / 2))) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    IsValue σ (F ⋙ ObjectProperty.ι _) := ⟨fun X => Between.mono (F.obj X).2, fun h => Heart.shortExact_iff.1 (h.map_of_exact F)⟩

structure IsGentle (σ : Stability D) (up : D ⥤ D) (β : ℝ) : Prop where
  mem : β ∈ Ioc 0 1
  raises : σ.Raises σ.toSlicing up.obj 0
  lowers : σ.Lowers σ.toSlicing up.obj (β / 4)
  mass (X : D) : σ.mass (up.obj X) ≤ 2 * σ.mass X

theorem IsSpan.meet {ι : X ⟶ E} [Mono ι] [IsIso z] {p q : X ⟶ S} {j} (h : IsSpan ι (𝟙 E) z p q j) (v : IsValue σ F) (g : IsGentle σ up β)
    (L : IsPencil up x y) [IsIso (x (F.obj E))] (ratio : F.map z ≫ x _ = y _) : Meet σ (13 / β * (σ.mass (σ.hi (π / 2 - β) (F.obj (cokernel p))) +
      σ.mass (σ.hi (π / 2 - β) (F.obj (cokernel q))) + 8 / β * σ.mass (σ.lo (-(π / 2) + β) (F.obj (cokernel ι)))))
        (F.obj (cokernel q)) (cone (y (F.obj X))) := by
  have := h.mono; have := mono_of_mono_fac h.left; have := mono_of_mono_fac h.right; have := g.mem.1
  have t {A B} (f : A ⟶ B) [Mono f] : IsTri (F.map f) (F.map (cokernel.π f)) := v.tri (shortExact_cokernel f)
  refine ((L.meet g.lowers g.mem (v.heart X).2 (g.raises (v.heart X).2).mono ((v.heart E).1.of_iso (asIso (x _))) (p := F.map p) (q := F.map q)
    (j := F.map j ≫ x _) ((t ι).map up) ?_ ?_ ?_ fun f a p₀ q₀ => ?_).of_iso (t q).coneIso (.refl _)).mono ?_
  · rw [← F.map_comp_assoc, h.left, Category.comp_id, L.left.comm]
  · rw [← F.map_comp_assoc, h.right, F.map_comp_assoc, ratio, L.right.comm]
  · exact (v.heart _).1.of_iso (coneCongr (.refl _) (asIso (x _)) (by simp) ≪≫ (t j).coneIso).symm
  · have : Epi (biprod.desc p q) := Preadditive.epi_of_cancel_zero _ fun t e => h.epi t (by simpa using biprod.inl ≫= e) (by simpa using biprod.inr ≫= e)
    exact (v.tri (shortExact_kernel (biprod.desc p q))).cancel_right (((v.heart _).2.shift (θ := -(π / 2)) 1).perp a) (by simp [biprod.desc_eq, p₀, q₀])
  gcongr
  · exact (σ.mass_iso ((σ.hiFunctor _).mapIso (t p).coneIso)).le
  · exact (σ.mass_iso ((σ.hiFunctor _).mapIso (t q).coneIso)).le
  rw [div_mul_eq_mul_div, le_div_iff₀ g.mem.1]
  linarith [mass_lo_up_le g.lowers (Ioc_subset_Icc_self g.mem) (v.heart (cokernel ι)).1, g.mass (σ.lo (-(π / 2) + β) (F.obj (cokernel ι)))]

variable [SemiLength C] [SemiLength C']

structure SeesEdges (σ : Stability D) (F : C ⥤ D) (δ : C → ℝ) (β s A : ℝ) : Prop where
  top {X : C} {c : ℝ} : Ceil δ c X → σ.mass (σ.hi (π / 2 - β) (F.obj X)) ≤ A * c
  bottom {X : C} {b : ℝ} : High δ (-(2 * s)) b X → σ.mass (σ.lo (-(π / 2) + β) (F.obj X)) ≤ A * b

theorem IsStart.meet {f : E ⟶ T} (h : IsStart δ ξ e f n s ρ κ) (add : IsAdditive δ) (hs : 0 < s) (hρ : ρ ≤ m) (hκ : 4 ^ n * κ ≤ s * ρ)
    (win : Window δ s (s * ρ) m E) (k : IsBasis ξ (𝟙 E) z) {S : ℕ → C} {p q : ∀ l, kernel (orbit ξ f l) ⟶ S l} {j : ∀ l, S l ⟶ E}
    (sp : ∀ l, IsSpan (kernel.ι (orbit ξ f l)) (𝟙 E) z (p l) (q l) (j l)) (v : IsValue σ F) (g : IsGentle σ up β) (e : SeesEdges σ F δ β s A)
    (hA : 0 ≤ A) (L : IsPencil up x y) [IsIso (x (F.obj E))] (ratio : F.map z ≫ x _ = y _) :
    Meet σ (260 * A / β ^ 2 * (s * m)) (F.obj (sumTo (cokernel <| q ·) n)) (cone (y (F.obj (sumTo (kernel <| orbit ξ f ·) n)))) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  have := preservesBinaryBiproducts_of_preservesBiproducts up
  have := k.right; have pβ := g.mem.1; have pκ := h.nonneg add
  have step (l) : Meet σ (13 / β * (σ.mass (σ.hi (π / 2 - β) (F.obj (sumTo (cokernel <| p ·) l))) +
      σ.mass (σ.hi (π / 2 - β) (F.obj (sumTo (cokernel <| q ·) l))) + 8 / β * (A * (2 ^ l * κ))))
        (F.obj (sumTo (cokernel <| q ·) l)) (cone (y (F.obj (sumTo (kernel <| orbit ξ f ·) l)))) := by
    induction l with
    | zero =>
      have a := F.map_isZero (isZero_zero C)
      have b := (ext_cone (y _)).rot.isZero (up.map_isZero a) (Functor.map_isZero _ a)
      refine ⟨_, _, _, .id_zero _ a, .zero_id b _, ?_⟩
      have := σ.mass_nonneg (σ.hi (π / 2 - β) (F.obj (sumTo (cokernel <| p ·) 0)))
      simp only [sumTo, σ.mass_zero a, add_zero] at this ⊢; positivity
    | succ l ih =>
      refine ((ih.biprod ((sp l).meet v g L ratio)).of_iso (F.mapBiprod _ _).symm ((isTri_biprod_map (tri_cone _) (tri_cone _)).coneIso.symm ≪≫
        (coneCongr (F.mapBiprod _ _).symm ((up.mapBiprod _ _).symm ≪≫ up.mapIso (F.mapBiprod _ _).symm) ?_).symm)).mono ?_
      · refine .trans ?_ (L.right.comm _).symm
        rw [Iso.trans_hom, ← Category.assoc, Iso.symm_hom, Functor.mapBiprod_inv]
        congr 1
        apply biprod.hom_ext'
        · rw [biprod.inl_map_assoc, biprod.inl_desc, L.right.comm]
        · rw [biprod.inr_map_assoc, biprod.inr_desc, L.right.comm]
      rw [sumTo, sumTo, mass_hi_biprod σ _ (F.mapBiprod _ _), mass_hi_biprod σ _ (F.mapBiprod _ _)]
      linear_combination 13 / β * (8 / β) * e.bottom ((h.high.copies (add.tilt _) l).sub (Abelian.factorThruCoimage (orbit ξ f l)))
  refine (step n).mono ?_
  have l : 2 ^ n * κ ≤ s * m := (h.small add hκ).2.1.trans (by gcongr)
  have o : 0 ≤ s * m := .trans (by positivity) l
  grw [e.top (h.layers add hs hρ hκ win k sp).2.2, e.top (h.layers add hs hρ hκ win k.symm (sp · |>.symm)).2.2, l]
  have : 0 ≤ 156 * A / β * (s * m) := by positivity
  linear_combination mul_le_mul_of_nonneg_left ((one_le_inv₀ pβ).2 g.mem.2) this

theorem IsRoof.exists_fibre {ι : O ⟶ E} (R : IsRoof ι ξ c e n η κ) (add : IsAdditive δ) (hi : High δ (-Λ) (s * ρ) E) (lo : Low δ Λ (s * ρ) E)
    (d : 2 * δ O ≤ δ E + s * ρ) (win : Window δ s (s * ρ) m E) (hs : 0 < s) (hΛ : 2 * s ≤ Λ) (hρ : ρ ∈ Ioc 0 m) (hη : Λ * η ≤ s * ρ) (hκ : 2 ^ n * κ ≤ η)
    (v : IsValue σ F) (g : IsGentle σ up β) (edges : SeesEdges σ F δ β s A) (hA : 0 ≤ A)
    (Φ : C ⥤ C') [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ] (add' : IsAdditive δ') (same : ∀ X, δ' (Φ.obj X) = δ X)
    (ranks : ∀ X, len (Φ.obj X) = len X) (hw : 0 ≤ w) :
    ∃ M, ∀ z, IsBasis ξ (𝟙 E) z → ∃ V, (len V ≤ m ∧ Floor δ (3 * s * m) V ∧ Ceil δ (6 * s * m) V) ∧
      (∀ x y, IsPencil up x y → IsIso (x (F.obj E)) → F.map z ≫ x _ = y _ → Meet σ (260 * A / β ^ 2 * (s * m)) (F.obj V) (cone (y (F.obj M)))) ∧
      ∀ b, Floor δ' b (Φ.obj V) → ∀ P, IsPiece δ s (s * ρ) E P → High δ' (-w) (s * ρ) (Φ.obj P) → Low δ' w (s * ρ) (Φ.obj P) →
        Floor δ' (2 * b + 40 * w * ρ + 200 * s * m) (Φ.obj P) := by
  have pos := mul_pos hs hρ.1
  obtain ⟨T, f, h⟩ := R.exists_start add hi lo d hs hΛ hη hκ (τ := s * ρ / 4 ^ n) ⟨by positivity, div_le_self pos.le (one_le_pow₀ (by norm_num))⟩
  have l : 4 ^ n * (s * ρ / 4 ^ n) ≤ s * ρ := (mul_div_cancel₀ _ (by positivity)).le
  refine ⟨sumTo (kernel <| orbit ξ f ·) n, fun z k => ?_⟩
  choose S p q j sp using fun l => exists_span (kernel.ι (orbit ξ f l)) (𝟙 E) z
  exact ⟨_, h.layers add hs hρ.2 l win k sp, fun x y L _ => h.meet add hs hρ.2 l win k sp v g edges hA L,
    fun b floor P piece high low => h.transfer Φ add hs hρ.2 l win k sp add' same ranks piece hw high low floor⟩

end FormsAsCovers.Shear.Good

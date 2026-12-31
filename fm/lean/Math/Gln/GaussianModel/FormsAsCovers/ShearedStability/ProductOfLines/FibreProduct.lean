import Gln.GaussianModel.FormsAsCovers.ShearedStability.ProductOfLines.Main

noncomputable section

namespace FormsAsCovers.Shear
open CategoryTheory Limits Finset Real Filter Topology RamanujanBound RamanujanBound.Axes RamanujanBound.Slicing
open scoped UpperHalfPlane

variable {M : Type*} [Category M] [Preadditive M] [HasZeroObject M] [HasShift M ℤ] [∀ n : ℤ, (shiftFunctor M n).Additive] [Pretriangulated M]

structure Cond.Near (S T : Cond M) (η : ℝ) (X Y : M) : Prop where
  below {θ} : S.below θ X → T.below (θ + η) Y
  below' {θ} : T.below θ Y → S.below (θ + η) X
  Z : ‖S.Z X - T.Z Y‖ ≤ η * S.mass X

theorem Cond.Near.mem {S : Cond M} {η : ℝ} {X Y : M} (h : S.Near S η X Y) : S.P X ↔ S.P Y :=
  ⟨fun p => (h.below ⟨p, (S.σ.exists_below _).choose_spec⟩).fst, fun p => (h.below' ⟨p, (S.σ.exists_below _).choose_spec⟩).fst⟩

namespace Lines
open RamanujanBound.Lines

theorem continuous_factor : Continuous factor :=
  .max (by fun_prop) (.inv₀ (by fun_prop) fun z => (mul_pos z.im_pos (cos_half_pos z)).ne')

theorem exists_turns (r : ℕ) (z : ℍ) {ε : ℝ} (p : 0 < ε) : ∃ η > 0, ∀ {R : Type} [Ring R] [BigLength R] {S T : Stable (Val R)}
    {ι : Whole r S → _} {τ}, IsFamily T univ ι τ → (∀ E a, S.Near T.toCond η (rowAt a E.obj) (rowAt a (ι E))) →
    (family S fun _ => z).Turns (τ fun _ => z).toSlicing id ε := by
  obtain ⟨w, l⟩ := exists_short r
  obtain ⟨β, l, b⟩ := _root_.exists_between (max_lt l (by linarith [pi_gt_three] : 2 < π))
  rw [max_lt_iff] at l
  obtain ⟨δ, d, k⟩ := _root_.exists_between (lt_min (Stability.rigidBound_pos (by linarith [l.2]) b) (lt_min (half_pos p) one_half_pos))
  simp only [lt_min_iff] at k
  let γ := PathConnectedSpace.somePath w z
  let W (u : ℍ) := ∑ a ∈ RamanujanBound.Lines.box r 0, ‖weight (fun _ => u) a‖
  have : Continuous W := continuous_finsetSum _ fun a _ => ((continuous_weight univ a).comp (continuous_pi fun _ => continuous_id)).norm
  have := continuous_factor
  obtain ⟨B, hB⟩ := (isCompact_range (f := fun t => W (γ t) * massBound univ fun _ : Fin r => γ t) (by unfold massBound; fun_prop)).bddAbove
  obtain ⟨η, q, e₁, e₂⟩ := ((((continuous_mul_const B).tendsto' 0 0 (zero_mul _)).eventually_le_const d).and
    (eventually_le_nhds (sub_pos.2 l.1))).exists_gt
  refine ⟨η, q, @fun _ _ _ S T ι τ h' n => ?_⟩
  have h := isFamily (r := r) S
  let P t := (family S fun _ : Fin r => γ t).Turns (τ fun _ => γ t).toSlicing id
  have better t (u : P t β) : P t (2 * δ) := Stability.rigid u (fun E => by
    have m := (h.mass (fun _ => γ t) E).2
    have := Stability.mass_nonneg (family S fun _ : Fin r => γ t) E
    grw [← e₁, ← hB ⟨t, rfl⟩]
    change _ ≤ η * (W _ * _) * _
    rw [h.Z, h'.Z, charge, charge, ← sum_sub_distrib, mul_left_comm, mul_assoc, mul_assoc, sum_mul]
    refine norm_sum_le_of_le _ fun a i => ?_
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left ((n E a).Z.trans (mul_le_mul_of_nonneg_left
      ((single_le_sum (f := fun a => S.mass (rowAt a E.obj)) (by simp) i).trans m) q.le)) (norm_nonneg _)) b d.le k.1
  have loc : IsLocallyConstant fun t => P t β := (IsLocallyConstant.iff_eventually_eq _).2 fun t => by
    have c := (continuous_pi fun _ : Fin r => γ.continuous).tendsto t
    filter_upwards [c.eventually (h.cont _ _ one_half_pos), c.eventually (h'.cont _ _ one_half_pos)] with t' a a'
    exact propext ⟨fun u => ((a.comp (better _ u)).comp a'.symm).mono (by linarith [l.2, k.2.2]),
      fun u => ((a.symm.comp (better _ u)).comp a').mono (by linarith [l.2, k.2.2])⟩
  have l θ : θ - ∑ _ : Fin r, low (γ 0) + η ≤ θ + β - ∑ _ : Fin r, top (γ 0) := by
    simp only [sum_const, card_fin, nsmul_eq_mul, γ.source]; linarith
  rw [← γ.target]
  exact Turns.mono (better 1 <| (loc.apply_eq_of_preconnectedSpace 0 1).mp
    ⟨fun θ E b => h'.below fun a m => ((n E a).below (h.of_below b a m)).mono (l θ),
      raises_id_iff.1 fun θ E b => h.below fun a m => ((n E a).below' (h'.of_below b a m)).mono (l θ)⟩) (by linarith [k.2.1])

variable {r : ℕ} {R : Type} [Ring R] [BigLength R]

theorem isFamily_comap {S : Stable (Val R)} (T : Stable (Val R)) (F : Whole r S ⥤ Whole r T) [F.CommShift ℤ] [F.IsTriangulated] [F.IsEquivalence] :
    IsFamily T univ (fun E => (F.obj E).obj) fun z => (family T z).comap F :=
  have h := isFamily (r := r) T
  ⟨fun z _ => h.Z z _, fun z E => by rw [Stability.mass_comap]; exact h.mass .., h.of_below, h.of_above, h.below,
    fun z ε p => (h.cont z ε p).mono fun _ t => ⟨fun _ _ b => t.1 b, fun _ _ b => t.2 b⟩, fun e => by rw [h.congr e]⟩

structure NearIdentityEquivalence (r : ℕ) (S : Stable (Val R)) (η : ℝ) where
  F : (lines r).Large R ⥤ (lines r).Large R
  [commShift : F.CommShift ℤ]
  [triangulated : F.IsTriangulated]
  [equivalence : F.IsEquivalence]
  near (X a) : S.Near S.toCond η (rowAt a X) (rowAt a (F.obj X))

attribute [instance] NearIdentityEquivalence.commShift NearIdentityEquivalence.triangulated NearIdentityEquivalence.equivalence

theorem NearIdentityEquivalence.along {S : Stable (Val R)} {η : ℝ} (Φ : NearIdentityEquivalence r S η) {X} : along S univ X ↔ along S univ (Φ.F.obj X) :=
  and_congr (forall_congr' fun a => (Φ.near X a).mem) (by simp)

theorem exists_nudge (r : ℕ) (z : ℍ) {ε : ℝ} (p : 0 < ε) : ∃ η > 0, ∀ {R : Type} [Ring R] [BigLength R] (S : Stable (Val R)) (Φ : NearIdentityEquivalence r S η)
    (θ X), (stable r S z).below θ X → (stable r S z).below (θ + ε) (Φ.F.obj X) := by
  obtain ⟨η, q, h⟩ := exists_turns r z p
  refine ⟨η, q, fun S Φ θ X b => ?_⟩
  have m (E : Whole r S) : along S univ (((along S univ).ι ⋙ Φ.F).obj E) := Φ.along.1 E.2
  have : ((along S univ).lift _ m).IsEquivalence := { essSurj := ⟨fun E => have e := Φ.F.objObjPreimageIso E.obj
    ⟨⟨_, Φ.along.2 ((along S univ).prop_of_iso e.symm E.2)⟩, ⟨ObjectProperty.isoMk _ e⟩⟩⟩ }
  exact ⟨_, (h (isFamily_comap S ((along S univ).lift _ m)) fun E => Φ.near E.obj).1 b.snd⟩

theorem exists_fibre_product.{u, w} (r v : ℕ) [NeZero r] : ∃ k : Constants, ∃ η > 0, ∀ {R : Type} [Ring R] [BigLength R] (S : Stable (Val R))
    {M : Type u} [Category.{w} M] [Preadditive M] [HasZeroObject M] [HasShift M ℤ] [∀ n : ℤ, (shiftFunctor M n).Additive] [Pretriangulated M]
    [IsTriangulated M] [HasCoproducts.{0} M] [HasProductsOfShape ℕ M] {G : M ⥤ (space r).Large R} {F} [G.CommShift ℤ] [G.IsTriangulated]
    [∀ ι : Type, PreservesColimitsOfShape (Discrete ι) G], (F ⊣ G) → (∀ X, IsZero (G.obj X) → IsZero X) →
    (∀ B, Generated (fun X => ∃ (n : ℤ) (Φ : NearIdentityEquivalence r S η), |n| ≤ v ∧ X = ((space r).twist R n).obj (((lines r).toSpace.push R).obj (Φ.F.obj B)))
      (G.obj (F.obj (((lines r).toSpace.push R).obj B)))) →
    ∃ T : Stable M, IsProduct k T.toCond S.toCond fun n X => (row _ R n).obj (G.obj X) := by
  obtain ⟨η, q, h⟩ := exists_nudge r (point r v) (ε := 1 / 20) (by norm_num)
  refine ⟨constants r (point r v), η, q, ?_⟩
  intro R _ _ S M _ _ _ _ _ _ _ _ _ G F _ _ _ j zero gen
  exact (exists_induced S v j zero fun θ B b => (gen B).trans fun _ ⟨n, Φ, l, e⟩ => .of ⟨n, _, l, h S Φ θ B b, e⟩).imp fun _ => isProduct

end Lines
end FormsAsCovers.Shear

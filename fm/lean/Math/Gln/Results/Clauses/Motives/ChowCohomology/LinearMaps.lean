import Gln.Results.Clauses.Motives.Correspondences.CohomologicalSteps
import Gln.Reciprocity.AllWeights.Schemes.Bertini.ProjectiveSpace

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Matrix ReciprocityAllWeights.EtaleCohomologyOfVarieties Polynomial
open UnitarySimilitudeShimura (Sp spectrumMap₂)
open EtaleCohomologyTheory (EtaleHypercohomology done puL DerivedArrowOver Coef IsQuasiCompactSeparated)

namespace MainClauses.ArithmeticGeometry.Chow

namespace JoinLeaf

section geometry

variable {R : Type} [CommRing R] {T T' : Scheme.{0}} {n N K : ℕ}

def Lin (M : Matrix (Fin (N + 1)) (Fin (n + 1)) R) (f : T ⟶ Space R n) (k : T ⟶ Space R N) : Prop :=
  k ≫ Space.π R N = f ≫ Space.π R n ∧ ∀ (L : Type) [Field L] (ρ : R →+* L) (s : Sp L ⟶ T) (a : Fin (n + 1) → L),
    s ≫ f ≫ Space.π R n = spectrumMap₂ ρ → HasCoords (B := .of L) (s ≫ f) a → HasCoords (B := .of L) (s ≫ k) (M.map ρ *ᵥ a)

theorem specMap_ringHom_comp₃ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (φ : A →+* B) (ψ : B →+* C) :
    spectrumMap₂ ψ ≫ spectrumMap₂ φ = spectrumMap₂ (ψ.comp φ) := by
  show Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  rfl

theorem coords_ne {L : Type} [Field L] {g : Sp L ⟶ Space R n} {a : Fin (n + 1) → L} (h : HasCoords (B := .of L) g a) : a ≠ 0 := by
  obtain ⟨i, hi⟩ := h.unit
  rintro rfl
  exact (hi : IsUnit (0 : L)).ne_zero rfl

theorem base (L : Type) [Field L] (s : Sp L ⟶ Sp R) : ∃ ρ : R →+* L, s = spectrumMap₂ ρ :=
  ⟨(Spec.preimage s).hom, (Spec.map_preimage s).symm⟩

theorem exists_point (f : T ⟶ Space R n) (x : T) : ∃ (L : Type) (_ : Field L) (ρ : R →+* L) (s : Sp L ⟶ T) (a : Fin (n + 1) → L),
    x ∈ Set.range s ∧ s ≫ f ≫ Space.π R n = spectrumMap₂ ρ ∧ HasCoords (B := .of L) (s ≫ f) a := by
  let s : Sp (T.residueField x) ⟶ T := T.fromSpecResidueField x
  obtain ⟨ρ, hρ⟩ := base _ (s ≫ f ≫ Space.π R n)
  obtain ⟨a, ha⟩ := exists_coords_field (s ≫ f)
  exact ⟨_, inferInstance, ρ, s, a, (T.range_fromSpecResidueField x).ge rfl, hρ, ha⟩

variable {M : Matrix (Fin (N + 1)) (Fin (n + 1)) R} {f : T ⟶ Space R n} {k k' : T ⟶ Space R N}

theorem Lin.of_by (h : IsLinearBy M f k) : Lin M f k := ⟨h.1, fun L _ ρ s a => h.2 L ρ s a⟩

theorem Lin.pre (h : Lin M f k) (g : T' ⟶ T) : Lin M (g ≫ f) (g ≫ k) := by
  refine ⟨by rw [Category.assoc, Category.assoc, h.1], fun L _ ρ s a hs ha => ?_⟩
  rw [← Category.assoc] at ha ⊢
  exact h.2 L ρ (s ≫ g) a (by simpa only [Category.assoc] using hs) ha

theorem lin_one (f : T ⟶ Space R n) : Lin 1 f f := by
  refine ⟨rfl, fun L _ ρ s a _ ha => ?_⟩
  rwa [Matrix.map_one _ (map_zero ρ) (map_one ρ), Matrix.one_mulVec]

theorem exists_lin (maps : St_maps) (h : ∀ (L : Type) [Field L] (ρ : R →+* L) (s : Sp L ⟶ T) (a : Fin (n + 1) → L),
    s ≫ f ≫ Space.π R n = spectrumMap₂ ρ → HasCoords (B := .of L) (s ≫ f) a → M.map ρ *ᵥ a ≠ 0) : ∃ k, Lin M f k := by
  obtain ⟨U, -, -, hU, e⟩ := (maps R).1 T n N M f
  obtain ⟨k, hk, -⟩ := e (top_le_iff.1 fun x _ => by
    obtain ⟨L, _, ρ, s, a, hx, hs, ha⟩ := exists_point f x
    exact (hU L ρ s a hs ha).2 (h L ρ s a hs ha) hx)
  exact ⟨k, .of_by hk⟩

theorem separated (R : Type) [CommRing R] (n : ℕ) : (Space R n).IsSeparated := by
  have := Space.isProper R n
  exact (EtaleCohomologyTheory.IsQuasiCompactSeparated.of_hom (Space.π R n)).sep

theorem Lin.unique (vanish : St_vanish) (h : Lin M f k) (h' : Lin M f k') (Λ : Type) [CommRing Λ] (a : ℤ) : puL Λ k a = puL Λ k' a := by
  have := separated R N
  refine (vanish.2 _ _ k k' fun L _ s => ?_).1 Λ a
  obtain ⟨ρ, hρ⟩ := base _ (s ≫ f ≫ Space.π R n)
  obtain ⟨c, hc⟩ := exists_coords_field (s ≫ f)
  exact (h.2 L ρ s c hρ hc).ext (h'.2 L ρ s c hρ hc) (by rw [Category.assoc, Category.assoc, h.1, h'.1])

def pad {B : Type} [Zero B] (K : ℕ) (a : Fin (n + 1) → B) : Fin (K + 1) → B := fun l => if h : l.1 < n + 1 then a ⟨l, h⟩ else 0

def Pad (ι : Space R n ⟶ Space R K) : Prop := ι ≫ Space.π R K = Space.π R n ∧
  ∀ (B : CommRingCat.{0}) (s : Spec B ⟶ Space R n) a, HasCoords s a → HasCoords (s ≫ ι) (pad K a)

theorem exists_pad (maps : St_maps) (Q : ∀ K, (Space R n ⟶ Space R K) → Prop) (h0 : Q n (𝟙 _))
    (step : ∀ K ι j, n ≤ K → IsStandard j → Q K ι → Q (K + 1) (ι ≫ j)) (K : ℕ) (hK : n ≤ K) : ∃ ι, Pad ι ∧ Q K ι := by
  induction K, hK using Nat.le_induction with
  | base =>
    refine ⟨𝟙 _, ⟨Category.id_comp _, fun B s a ha => ?_⟩, h0⟩
    have e : pad n a = a := funext fun l => dif_pos l.2
    rwa [Category.comp_id, e]
  | succ K hK ih =>
    obtain ⟨ι, hι, hQ⟩ := ih
    obtain ⟨j, hj⟩ := (maps R).2.2.2 K
    refine ⟨ι ≫ j, ⟨by rw [Category.assoc, hj.1, hι.1], fun B s a ha => ?_⟩, step K ι j hK hj hQ⟩
    have e : pad (K + 1) a = Fin.snoc (α := fun _ => B) (pad K a) 0 := by
      funext l
      refine Fin.lastCases ?_ (fun l => ?_) l
      · rw [Fin.snoc_last]
        exact dif_neg (by rw [Fin.val_last]; omega)
      · rw [Fin.snoc_castSucc]
        rfl
    rw [← Category.assoc, e]
    exact hj.2 B _ _ (hι.2 B s a ha)

theorem Lin.pad (h : Lin M f k) {ι : Space R N ⟶ Space R K} (hι : Pad ι) : Lin (Matrix.of (pad K fun l => M l)) f (k ≫ ι) := by
  refine ⟨by rw [Category.assoc, hι.1, h.1], fun L _ ρ s a hs ha => ?_⟩
  have e : (Matrix.of (JoinLeaf.pad K fun l => M l)).map ρ *ᵥ a = JoinLeaf.pad K (M.map ρ *ᵥ a) := by
    funext l
    by_cases hl : l.1 < N + 1 <;> simp [JoinLeaf.pad, hl, mulVec, dotProduct]
  rw [← Category.assoc, e]
  exact hι.2 _ _ _ (h.2 L ρ s a hs ha)

def linearHomotopyMatrix (m : ℕ) (M : Matrix (Fin (N + 1)) (Fin (n + 1)) R) : Matrix (Fin (m + n + 1)) (Fin (n + 1)) R[X] :=
  Matrix.of fun l i => if h : l.1 < N + 1 then (1 - X) * C (M ⟨l, h⟩ i) else if l.1 = m + i then X else 0

theorem path_zero (m : ℕ) : (linearHomotopyMatrix m M).map (evalRingHom 0) = Matrix.of (pad (m + n) fun l => M l) := by
  ext l i
  by_cases hl : l.1 < N + 1 <;> by_cases h : l.1 = m + i <;> simp only [linearHomotopyMatrix, pad, Matrix.map_apply, Matrix.of_apply, dif_pos, dif_neg, hl, not_false_eq_true] <;> simp [h]

theorem path_one {m : ℕ} (hm : N < m) : (linearHomotopyMatrix m M).map (evalRingHom 1) = Matrix.of fun l i => if l.1 = m + i.1 then 1 else 0 := by
  ext l i
  simp only [linearHomotopyMatrix, Matrix.map_apply, Matrix.of_apply]
  split_ifs with h h'
  · omega
  all_goals simp

theorem path_ne {m : ℕ} (hm : N < m) {L : Type} [Field L] (τ : R[X] →+* L) {a : Fin (n + 1) → L}
    (h : M.map (τ.comp (algebraMap R R[X])) *ᵥ a ≠ 0) : (linearHomotopyMatrix m M).map τ *ᵥ a ≠ 0 := by
  intro e
  by_cases hX : τ X = 0
  · refine h (funext fun l => ?_)
    have := congrFun e ⟨l, by omega⟩
    simp only [linearHomotopyMatrix, mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, dif_pos l.2, map_mul, map_sub, map_one, hX, sub_zero, one_mul] at this
    exact this
  · have : a = 0 := funext fun i => by
      have := congrFun e ⟨m + i, by omega⟩
      have h' : ¬ m + i.1 < N + 1 := by omega
      simp only [linearHomotopyMatrix, mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, dif_neg h', Nat.add_left_cancel_iff, Fin.val_inj] at this
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg hj.symm, map_zero, zero_mul]) (by simp), if_pos rfl] at this
      exact (mul_eq_zero.1 this).resolve_left hX
    exact h (by rw [this, mulVec_zero])

end geometry

variable {Λ : Type} [CommRing Λ] {l e : ℕ} [hΛ : Coef Λ l e] {κ : Type} [Field κ] {T : Scheme.{0}} {n N : ℕ}

include hΛ

theorem homotopy (maps : St_maps) (hl : (l : κ) ≠ 0) [IsQuasiCompactSeparated T] (f : T ⟶ Space κ n) (M : Matrix (Fin (N + 1)) (Fin (n + 1)) κ[X])
    (h : ∀ (L : Type) [Field L] (τ : κ[X] →+* L) (s : Sp L ⟶ T) (a : Fin (n + 1) → L),
      s ≫ f ≫ Space.π κ n = spectrumMap₂ (τ.comp (algebraMap κ κ[X])) → HasCoords (B := .of L) (s ≫ f) a → M.map τ *ᵥ a ≠ 0) :
    ∃ k : κ → (T ⟶ Space κ N), (∀ c, Lin (M.map (evalRingHom c)) f (k c)) ∧ ∀ c c' a x, puL Λ (k c) a x = puL Λ (k c') a x := by
  obtain ⟨A, t, p, sq⟩ : ∃ (A : Scheme.{0}) (t : A ⟶ Sp κ[X]) (p : A ⟶ T), IsPullback t p (spectrumMap₂ (algebraMap κ κ[X])) (f ≫ Space.π κ n) :=
    ⟨_, _, _, .of_hasPullback _ _⟩
  have line : EtaleCohomologyTheory.IsAffineLineOver p _ := EtaleCohomologyTheory.IsAff.bc (EtaleCohomologyTheory.isA1_spec κ) sq
  have push : (DerivedArrowOver.u p : DerivedArrowOver p 0 (done Λ A) _).IsPush :=
    line.isPush (EtaleCohomologyTheory.Loc.inv_of hl (f ≫ Space.π κ n)) (EtaleCohomologyTheory.Loc.isCart_unit p) (EtaleCohomologyTheory.Loc.bdd_one T)
  obtain ⟨μ, hμ, cμ⟩ := ProjectiveSpaceGluing.exists_keep (p ≫ f) t
  obtain ⟨G, hG⟩ := exists_lin (M := M) (f := μ) maps fun L _ τ s a hs ha => by
    obtain ⟨b, hb⟩ := exists_coords_field (s ≫ p ≫ f)
    obtain ⟨u, hu, hab⟩ := (cμ _ s b hb).exists_unit ha
    refine h L τ (s ≫ p) a ?_ ?_
    · rw [hμ] at hs
      rw [Category.assoc, ← sq.w, ← Category.assoc, hs, specMap_ringHom_comp₃]
    · rw [Category.assoc, funext hab]
      exact hb.scale hu
  obtain ⟨H, hH, cH⟩ := ProjectiveSpaceGluing.exists_keep G (p ≫ f ≫ Space.π κ n)
  have sec : ∀ c : κ, ∃ σ : T ⟶ A, σ ≫ t = (f ≫ Space.π κ n) ≫ spectrumMap₂ (evalRingHom c) ∧ σ ≫ p = 𝟙 T := fun c => by
    have w : ((f ≫ Space.π κ n) ≫ spectrumMap₂ (evalRingHom c)) ≫ spectrumMap₂ (algebraMap κ κ[X]) = 𝟙 T ≫ f ≫ Space.π κ n := by
      have : (evalRingHom c).comp (algebraMap κ κ[X]) = RingHom.id κ := by ext; simp
      rw [Category.assoc, specMap_ringHom_comp₃, this, Category.id_comp]
      exact (congrArg _ (Spec.map_id _)).trans (Category.comp_id _)
    exact ⟨sq.lift _ _ w, sq.lift_fst _ _ _, sq.lift_snd _ _ _⟩
  choose σ ht hp using sec
  refine ⟨fun c => σ c ≫ H, fun c => ⟨by rw [Category.assoc, hH, ← Category.assoc, hp, Category.id_comp], fun L _ ρ s a hs ha => ?_⟩, fun c c' a x => ?_⟩
  · rw [← Category.assoc]
    refine cH _ _ _ (hG.2 L (ρ.comp (evalRingHom c)) (s ≫ σ c) a ?_ (cμ _ _ _ ?_))
    · rw [hμ, Category.assoc, ht, ← Category.assoc, hs, specMap_ringHom_comp₃]
    · rwa [Category.assoc, ← Category.assoc (σ c), hp, Category.id_comp]
  · obtain ⟨w, hw⟩ : ∃ w, puL Λ p a w = puL Λ H a x := push.wtSurj a _
    rw [EtaleCohomologyTheory.puL_comp, EtaleCohomologyTheory.puL_comp, ← hw, ← EtaleCohomologyTheory.puL_comp, ← EtaleCohomologyTheory.puL_comp, hp, hp]

theorem shift (maps : St_maps) (vanish : St_vanish) (hl : (l : κ) ≠ 0) [IsQuasiCompactSeparated T] {M : Matrix (Fin (N + 1)) (Fin (n + 1)) κ} {f : T ⟶ Space κ n}
    {k : T ⟶ Space κ N} (h : Lin M f k) {m : ℕ} (hm : N < m) {ι : Space κ N ⟶ Space κ (m + n)} (hι : Pad ι) :
    ∃ k', Lin (Matrix.of fun l i => if l.1 = m + i.1 then 1 else 0) f k' ∧ ∀ a x, puL Λ (k ≫ ι) a x = puL Λ k' a x := by
  obtain ⟨g, hg, eg⟩ := homotopy (Λ := Λ) maps hl f (linearHomotopyMatrix m M) fun L _ τ s a hs ha => path_ne hm τ (coords_ne (h.2 L _ s a hs ha))
  refine ⟨g 1, path_one (M := M) hm ▸ hg 1, fun a x => ?_⟩
  rw [(h.pad hι).unique vanish (path_zero (M := M) m ▸ hg 0), eg 0 1]

theorem core (maps : St_maps) (vanish : St_vanish) (hl : (l : κ) ≠ 0) {f : T ⟶ Space κ n} {k : T ⟶ Space κ N} (h : IsLinear f k)
    {ι : Space κ n ⟶ Space κ (N + n + 1 + n)} {ι' : Space κ N ⟶ Space κ (N + n + 1 + n)} (hι : Pad ι) (hι' : Pad ι') (a : ℤ) (x) :
    puL Λ k a (puL Λ ι' a x) = puL Λ f a (puL Λ ι a x) := by
  obtain ⟨h₀, M, hM⟩ := h
  have h : Lin M f k := ⟨h₀, hM⟩
  obtain ⟨U, u, hu, hU, -⟩ := (maps κ).1 _ n N M (𝟙 _)
  rw [Category.comp_id] at hu
  have sub : Set.range f ⊆ Set.range U.ι := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨L, _, ρ, s, c, ⟨z, rfl⟩, hs, hc⟩ := exists_point f y
    rw [Scheme.Opens.range_ι]
    exact (hU L ρ (s ≫ f) c (by rw [Category.id_comp, Category.assoc, hs]) (by rwa [Category.comp_id])).2
      (coords_ne (hM L ρ s c hs hc)) ⟨z, Scheme.Hom.comp_apply _ _ _⟩
  obtain ⟨g, rfl⟩ : ∃ g, g ≫ U.ι = f := ⟨_, IsOpenImmersion.lift_fac U.ι f sub⟩
  have := Space.isProper κ n
  have : IsLocallyNoetherian (Space κ n) := LocallyOfFiniteType.isLocallyNoetherian (Space.π κ n)
  have : IsQuasiCompactSeparated (Space κ n) := .of_hom (Space.π κ n)
  have : IsQuasiCompactSeparated U.toScheme := .of_hom U.ι
  obtain ⟨k₁, h₁, e₁⟩ := shift (Λ := Λ) maps vanish hl (.of_by hu) (by omega) hι'
  obtain ⟨k₂, h₂, e₂⟩ := shift (Λ := Λ) maps vanish hl (lin_one U.ι) (by omega) hι
  rw [h.unique vanish ((Lin.of_by hu).pre g), EtaleCohomologyTheory.puL_comp, EtaleCohomologyTheory.puL_comp, ← EtaleCohomologyTheory.puL_comp u, ← EtaleCohomologyTheory.puL_comp U.ι, e₁, e₂, h₁.unique vanish h₂]

end JoinLeaf

open JoinLeaf in
theorem st_join (maps : St_maps) (vanish : St_vanish) (space : All SpaceLevel) : All LinearMapsPreserveStableClasses := by
  intro Λ _ l e _ κ _ _ hl
  refine ⟨fun a x hx T n N f k h => ?_, fun d g h a x => ?_⟩
  · have key : ∀ n K, n ≤ K → ∃ ι : Space κ n ⟶ Space κ K, Pad ι ∧ puL Λ ι a (x K) = x n := fun n =>
      exists_pad maps (fun K ι => puL Λ ι a (x K) = x n) (EtaleCohomologyTheory.puL_id _ _) fun K ι j _ hj hQ => by rw [EtaleCohomologyTheory.puL_comp, hx K j hj, hQ]
    obtain ⟨ι, hι, e₁⟩ := key n (N + n + 1 + n) (by omega)
    obtain ⟨ι', hι', e₂⟩ := key N (N + n + 1 + n) (by omega)
    rw [← e₁, ← e₂]
    exact core maps vanish hl h hι hι' a _
  · rcases le_or_gt a (2 * d) with ha | ha
    · obtain ⟨ι, hι, y, rfl⟩ := exists_pad maps (fun K (ι : Space κ d ⟶ Space κ K) => ∃ y, puL Λ ι a y = x) ⟨x, EtaleCohomologyTheory.puL_id _ _⟩
        (fun K ι j hK hj ⟨y, hy⟩ => by
          obtain ⟨z, rfl⟩ := ((space Λ l e κ hl K).2.2.2.1 j hj a (by omega)).2 y
          exact ⟨z, by rw [EtaleCohomologyTheory.puL_comp, hy]⟩) (d + d + 1 + d) (by omega)
      rw [core maps vanish hl h hι hι, EtaleCohomologyTheory.puL_id]
    · have := (space Λ l e κ hl d).2.1 a (.inr (.inr ha))
      exact Subsingleton.elim _ _

end MainClauses.ArithmeticGeometry.Chow

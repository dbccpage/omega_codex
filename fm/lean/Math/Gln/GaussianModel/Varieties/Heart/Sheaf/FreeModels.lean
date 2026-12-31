import Gln.GaussianModel.Varieties.Heart.Sheaf.Free
import Gln.GaussianModel.Varieties.Heart.StabilityCondition.EqualRanks

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Heart
open CategoryTheory Limits Pretriangulated RamanujanBound RamanujanBound.Variety GaussianCohomology GaussianCohomology.Cx GaussianCohomology.Cut
open FormsAsCovers.Hall.Angles (RankFn)
open Jets (Idx)
variable {X : Variety Qbar} [X.Projective] {R ι : Type} [Ring R] [Norm R] [Neumann R] [Algebra Qbar R] [Fintype ι] {r : ℕ} (P : Polar X r) (m : ℕ) {b c : ℤ} {A Z : FiniteComplexes X R}

theorem hrank_le {E F : Cx X R} (f : E ⟶ F) (a j) : hrank f a j ≤ E.hl a j := moduleLength_le_of_surjective _ (LinearMap.surjective_rangeRestrict _)

theorem hl_cone_eq_zero {E F G : Cx X R} {f : E ⟶ F} {g : F ⟶ G} {a j} (t : IsTri f g) (h : hrank g a j = 0) (k : Derived.hl (E⟦(1 : ℤ)⟧) a j = 0) : G.hl a j = 0 := by
  rw [cohomologyLength_eq_rank_add_rank (f := g) ⟨_, rot_of_distTriang _ t.choose_spec⟩, h, zero_add]
  exact nonpos_iff_eq_zero.1 ((moduleLength_submodule_le _).trans_eq k)

def Top (c : ℤ) (Z : FiniteComplexes X R) : Prop := ∀ t ≥ c, ∀ j > 0, Z.obj.hl (t • P.deg) j = 0

variable {P} in
theorem Top.generated (h : Top P (c - r) Z) {g : Z ⟶ A} (z : hrank g.hom (c • P.deg) 0 = 0) (n : ℕ) : hrank g.hom ((c + n) • P.deg) 0 = 0 := by
  let φ := P.map
  have : φ.Affine := ⟨(Ideal.map_mono Free.irr_space.le).trans <| Ideal.map_le_iff_le_comap.2 <| Ideal.span_le.2 <| Set.range_subset_iff.2 fun i =>
    (congrArg (· ∈ X.irr.radical) (MvPolynomial.aeval_X (R := Qbar) P.val i)).mpr (P.polarises.mem_radical (P.mem i))⟩
  let S : Polar (space Qbar (Fin (r + 1))) r := ⟨Free.coordinates Qbar _, (ordinary_space Qbar _).polarises⟩
  have hl (t : ℤ) (j) : ((push R φ).obj Z.obj).hl t j = Z.obj.hl (t • P.deg) j := cohomologyLength_push ..
  have f := (hl c 0).trans_ne (cohomologyLength_ne_top Z.2 _ _)
  obtain ⟨_, _⟩ := space_H f
  obtain ⟨C, u, T⟩ := IsTri.cone (Derived.fromCover _ f)
  obtain ⟨v, e⟩ := T.desc ((push R φ).map g.hom) ((fromCover_comp ..).2 ((hrank_push ..).trans z))
  have le := (Axes.Large.hrank_comp_le_right ((S.toLarge R).map u) ((S.toLarge R).map v) (c + n : ℤ) 0).trans (Axes.Large.hrank_le_src ..)
  rw [← Functor.map_comp, e, S.hrank_toLarge, hrank_push, S.cohomologyDim_toLarge] at le
  have deg (i : ℕ) : i • S.deg = (i : ℤ) := nsmul_one (A := ℤ) i
  refine nonpos_iff_eq_zero.1 (le.trans (deg n ▸ S.mumford (a := c) (fun i => ?_) n).le)
  rw [deg]
  refine hl_cone_eq_zero T ?_ ((cohomologyLength_shift ..).trans ((cohomologyLength_shift ..).trans ?_))
  · obtain rfl | p := i.eq_zero_or_pos
    · exact (congrArg (hrank u · 0) (Int.sub_zero c)).trans ((fromCover_comp ..).1 T.zero)
    refine nonpos_iff_eq_zero.1 ((hrank_le ..).trans (le_of_eq ?_))
    obtain q | q := le_or_gt i r
    · exact (hl (c - i) _).trans (h _ (by omega) _ (by omega))
    · exact S.cohomologyLength_eq_zero_of_exactAt (fun j _ _ => exactAt_of_cohomologyLength_eq_zero (a := c) S.polarises (.of_forall fun t => deg t ▸ (hl (c + t) _).trans (h _ (by omega) j (by omega)))) _
  obtain q | q := le_or_gt i r
  · exact (cohomologyDim_of_fine (fine_freeOn _ (space_good (n := c - i + -c) Qbar (Fin (r + 1)) (by simp; omega))) (0 + i + 1 + -0)).trans (ite_eq_right (by omega))
  · exact S.cohomologyLength_eq_zero_of_exactAt (j := 0 + i + 1 + -0) (fun j _ _ => Derived.exactAt_of _ (by omega)) _

structure Cover (Z : FiniteComplexes X R) (P : Polar X r) (m : ℕ) (b : ℤ) where
  V : Idx
  Y : FiniteComplexes X R
  i : Y ⟶ sheaf R V (b • P.deg)
  p : sheaf R V (b • P.deg) ⟶ Z
  w : Z ⟶ Y⟦(1 : ℤ)⟧
  tri : Triangle.mk i p w ∈ distTriang _
  top : Top P (m - b) Y

variable (R) in
structure Chain where
  V : ℕ → Idx
  tw : ℕ → ℤ
  d (q : ℕ) : Matrix (V q) (V (q + 1)) (Forms X R)
  maps (q) : Maps (formed X R) (tw q • P.deg) (tw (q + 1) • P.deg) (d q)
  d_d (q) : d q * d (q + 1) = 0

structure Flat (b : ℤ) (F : RankFn (FiniteComplexes X R)) : Prop where
  neg (V : Idx) (g : X.G) : ∀ j < (0 : ℤ), F.dim (sheaf R V g⟦j⟧) = 0
  pos {Z : FiniteComplexes X R} : Top P (m - b) Z → ∀ j > (0 : ℤ), F.dim (Z⟦j⟧) = 0

structure Tower (A : FiniteComplexes X R) (P : Polar X r) (m : ℕ) (b : ℤ) (l : ℕ) extends Chain R P where
  tw_eq (q) : tw q = b + q * (m + r)
  ends : ∀ q ≥ l, IsEmpty (V q)
  Z : FiniteComplexes X R
  top : Top P (m - b) Z
  α : A ⟶ Z
  cells : ∃ (C : _) (π : Z ⟶ C), IsTri α π ∧ ∀ Q : FiniteComplexes X R → Prop, (∀ E, IsZero E → Q E) → (∀ A B C, IsExt A B C → Q A → Q C → Q B) →
    (∀ (V : Idx), ∀ t ≤ b + l * (m + r), ∀ j < (0 : ℤ), Q (sheaf R V (t • P.deg)⟦j⟧)) → ∀ j < (0 : ℤ), Q (C⟦j⟧)
  i : Z ⟶ sheaf R (V 0) (tw 0 • P.deg)
  α_i : α ≫ i = 0
  i_d : i ≫ matrix _ (maps 0) = 0
  ranks (F) : Flat P m b F → F.r α = F.dim A ∧ F.dim A + F.r i = F.dim Z ∧ F.r i + F.r (matrix _ (maps 0)) + F.dim (A⟦(1 : ℤ)⟧) = F.dim (sheaf R (V 0) (tw 0 • P.deg)) ∧
    ∀ q, F.r (matrix _ (maps q)) + F.r (matrix _ (maps (q + 1))) + F.dim (A⟦(q + 2 : ℤ)⟧) = F.dim (sheaf R (V (q + 1)) (tw (q + 1) • P.deg))

variable {P m} {l : ℕ}

theorem iso_tri {B C} {f : A ⟶ Z} {g : Z ⟶ C} (t : IsTri f g) (e : B ≅ A) : IsTri (e.hom ≫ f) g := t.of_iso e.symm (.refl _) (.refl _) (by simp) (by simp)

theorem Flat.mono {F : RankFn (FiniteComplexes X R)} (h : Flat P m b F) (l : b ≤ c) : Flat P m c F := ⟨h.1, fun k => h.2 fun t _ => k t (by omega)⟩

def Tower.Maps (T : Tower A P m b l) (U : Tower A P m c l) (u : T.Z ⟶ U.Z) : Prop := ∃ (ψ : ∀ q, Matrix (T.V q) (U.V q) _)
  (h : ∀ q, Heart.Maps (formed X R) (T.tw q • P.deg) (U.tw q • P.deg) (ψ q)), T.α ≫ u = U.α ∧ T.i ≫ matrix _ (h 0) = u ≫ U.i ∧ ∀ q, T.d q * ψ (q + 1) = ψ q * U.d q

variable (good : ∀ t : ℤ, m ≤ t → X.O.Good (t • P.deg))
include good

theorem good_sub (l : b + m ≤ c) : X.O.Good (-(b • P.deg) + c • P.deg) := by rw [← neg_smul, ← add_smul]; exact good _ (by omega)

theorem hl_sheaf_eq_zero (l : m ≤ c + b) {j} (n : j ≠ 0) : (sheaf R ι (b • P.deg)).obj.hl (c • P.deg) j = 0 :=
  (cohomologyLength_of_good (good_free (add_smul c b P.deg ▸ good _ l)) j).trans (ite_eq_right n)

theorem Top.cover (h : Top P (-b - r) Z) : Nonempty (Cover Z P m b) := by
  obtain ⟨n, p, onto⟩ := exists_sections Z (b • P.deg)
  obtain ⟨Y, i, t⟩ := IsTri.cocone p
  refine t.elim fun w T => ⟨⟨Fin n⟩, Y, i, p, w, T, fun t l j pos => ?_⟩
  have s := FinPart.isTri_iff.1 (show IsTri p w from ⟨_, rot_of_distTriang _ T⟩)
  rw [← sub_add_cancel j 1, ← cohomologyLength_shift]
  refine (cohomologyLength_congr (((isFin _).ι.commShiftIso (1 : ℤ)).app Y) ..).symm.trans (hl_cone_eq_zero s ?_ ((cohomologyLength_shift ..).trans (hl_sheaf_eq_zero good (by omega) (by omega))))
  obtain rfl | _ := eq_or_ne j 1
  · obtain ⟨k, rfl⟩ := Int.le.dest (show -b ≤ t by omega)
    exact h.generated (neg_smul b P.deg ▸ onto w (comp_distTriang_mor_zero₂₃ _ T)) k
  · exact nonpos_iff_eq_zero.1 ((hrank_le ..).trans (h _ (by omega) _ (by omega)).le)

namespace Tower
variable (T : Tower A P m (b + (m + r)) l) (C : Cover T.Z P m b)

theorem exists_first : ∃ d h, matrix d h = C.p ≫ T.i := exists_rows (good_sub good (by simp [T.tw_eq])) _

abbrev longer : Chain R P where
  V q := q.casesOn C.V T.V
  tw q := q.casesOn b T.tw
  d q := q.casesOn (T.exists_first good C).choose T.d
  maps q := q.casesOn (T.exists_first good C).choose_spec.1 T.maps
  d_d q := q.casesOn (matrix_inj (q := fun _ _ => zero_mem _) (good_sub good (b := b) (c := T.tw 1) (by simp [T.tw_eq]; omega))
    ((matrix_comp (T.exists_first good C).choose_spec.1 (T.maps 0)).symm.trans (by rw [(T.exists_first good C).choose_spec.2, Category.assoc, T.i_d, comp_zero, matrix_zero]))) T.d_d

theorem first : matrix _ ((T.longer good C).maps 0) = C.p ≫ T.i := (T.exists_first good C).choose_spec.2

def cons {B} (e : B ≅ A⟦(-1 : ℤ)⟧) : Tower B P m b (l + 1) :=
  have t : IsTri (Triangle.mk C.i C.p C.w).invRotate.mor₁ C.i := ⟨_, inv_rot_of_distTriang _ C.tri⟩
  have s : IsTri C.i C.p := ⟨_, C.tri⟩
  { toChain := T.longer good C, Z := C.Y, top := C.top, i := C.i, α := (e.hom ≫ T.α⟦-1⟧') ≫ (Triangle.mk C.i C.p C.w).invRotate.mor₁
    tw_eq := by rintro (_ | q); simp; exact (T.tw_eq q).trans (by push_cast; ring)
    ends := by rintro (_ | q) h; omega; exact T.ends q (by omega)
    α_i := by rw [Category.assoc, t.zero, comp_zero]
    i_d := by rw [first, s.zero_assoc, zero_comp]
    cells := by
      obtain ⟨D, π, u, h⟩ := T.cells
      obtain ⟨E, p, v⟩ := IsTri.cone ((e.hom ≫ T.α⟦-1⟧') ≫ (Triangle.mk C.i C.p C.w).invRotate.mor₁)
      obtain ⟨_, _, w, -⟩ := (iso_tri (u.shift (-1)) e).exists_octahedron t v
      refine ⟨E, p, v, fun Q zero ext free j n => ext _ _ _ ((w.isExt.shift j).of_iso ((shiftFunctorAdd _ (-1) j).app D).symm (.refl _) (.refl _))
        (h Q zero ext (fun V t l => free V t (by push_cast; linarith)) _ (by omega)) (free _ _ (le_add_of_nonneg_right (by positivity)) j n)⟩
    ranks F flat := by
      obtain ⟨r₁, r₂, r₃, r₄⟩ := T.ranks F (flat.mono (by omega))
      obtain ⟨D, π, u, h⟩ := T.cells
      replace h := h (F.dim · = 0) (fun _ => F.dim_zero) (fun _ _ _ t p q => (F.dim_nonneg _).antisymm' (by linarith [F.dim_le t])) fun V _ _ => flat.neg V _
      have shift (j k : ℤ) (h : -1 + j = k) : F.dim (B⟦j⟧) = F.dim (A⟦k⟧) := F.dim_iso ((shiftFunctor _ j).mapIso e ≪≫ ((shiftFunctorAdd' _ _ _ _ h).app A).symm)
      have onto := F.onto (u.shift (-1)) (h _ (by simp))
      have inj := F.inj' (u.shift (-1)) ((F.dim_iso ((shiftFunctorAdd _ (-1) (-1 : ℤ)).app D)).symm.trans (h _ (by simp)))
      have δ := F.inj' t (flat.neg _ _ _ (by simp))
      have p := F.onto' s (flat.pos C.top _ one_pos)
      have d : F.r (matrix _ ((T.longer good C).maps 0)) = F.r T.i := by rw [first, F.onto_comp p]
      replace δ := δ.trans (onto.symm.trans (inj.trans (F.dim_iso e).symm))
      refine ⟨by rw [Category.assoc, F.iso_comp, F.onto_comp onto, δ], δ ▸ F.exact t, ?_, (·.casesOn ?_ fun q => ?_)⟩
      · rw [d, shift 1 0 rfl, F.dim_iso ((shiftFunctorZero _ ℤ).app A), add_assoc, add_comm (F.r T.i)]; exact r₂ ▸ p ▸ F.exact s
      · exact congr($d + _ + $(shift 2 1 rfl)).trans r₃
      · rw [shift _ (q + 2) (by omega)]; exact r₄ q }

variable {T} in
theorem Maps.cons {U : Tower A P m (c + (m + r)) l} {u} (h : T.Maps U u) (C : Cover T.Z P m b) (D : Cover U.Z P m c) (le : b + m ≤ c) :
    ∃ (ψ : ∀ q, Matrix ((T.longer good C).V q) ((U.longer good D).V q) _) (k : ∀ q, Heart.Maps (formed X R) ((T.longer good C).tw q • P.deg) ((U.longer good D).tw q • P.deg) (ψ q)),
      C.p ≫ u = matrix _ (k 0) ≫ D.p ∧ ∀ q, (T.longer good C).d q * ψ (q + 1) = ψ q * (U.longer good D).d q := by
  obtain ⟨ψ, maps, -, i, d⟩ := h
  obtain ⟨f, e⟩ := Triangle.coyoneda_exact₃ _ D.tri (C.p ≫ u) (comp_eq_zero _ (nonpos_iff_eq_zero.1 ((moduleLength_submodule_le _).trans_eq
    ((cohomologyLength_congr (((isFin _).ι.commShiftIso (1 : ℤ)).app D.Y) ..).trans ((cohomologyLength_shift ..).trans (neg_smul b P.deg ▸ D.top _ (by omega) _ (by simp)))))))
  obtain ⟨f, k, rfl⟩ := exists_rows (κ := D.V) (good_sub good le) f
  suffices (T.exists_first good C).choose * ψ 0 = f * (U.exists_first good D).choose from ⟨fun | 0 => f | q + 1 => ψ q, fun | 0 => k | q + 1 => maps q, e, fun | 0 => this | q + 1 => d q⟩
  refine matrix_inj (good_sub good (b := b) (c := U.tw 0) (by simp [U.tw_eq]; omega))
    ((matrix_comp ((T.longer good C).maps 0) (maps 0)).symm.trans (.trans ?_ (matrix_comp k ((U.longer good D).maps 0))))
  rw [first, first, Category.assoc, i, reassoc_of% e]; rfl

end Tower

theorem exists_towers (l : ℕ) : ∀ (A : FiniteComplexes X R) (b c : ℤ), b + m ≤ c → (∀ t : ℤ, ∀ j > (l : ℤ), A.obj.hl (t • P.deg) j = 0) →
    ∃ (T : Tower A P m b l) (U : Tower A P m c l) (u : _), T.Maps U u := by
  induction l with
  | zero =>
    intro A b c _ h
    have z (g) : IsZero (sheaf (X := X) R Empty g) := (IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ (sheaf_ext nofun))
    let T (b) : Tower A P m b 0 :=
      { V _ := ⟨Empty⟩, tw := _, d := 0, maps _ := nofun, d_d := by simp, tw_eq _ := rfl, ends _ _ := Empty.instIsEmpty, Z := A, top t _ := h t, α := 𝟙 _, i := 0
        cells := ⟨_, _, ⟨_, contractible_distinguished A⟩, fun _ z _ _ _ _ => z _ (Functor.map_isZero _ (isZero_zero _))⟩, α_i := by simp, i_d := by simp
        ranks F flat := by
          have p := flat.pos fun t _ => h t
          simpa [F.dim_zero (z _), (z _).eq_zero_of_src, p] using fun q : ℕ => p (q + 2) (by omega) }
    exact ⟨T b, T c, 𝟙 _, 0, fun _ => nofun, by simp [T], by simp [T], by simp⟩
  | succ l ih =>
    intro A b c le h
    obtain ⟨T, U, u, k⟩ := ih (A⟦(1 : ℤ)⟧) (b + (m + r)) (c + (m + r)) (by omega) fun t j _ =>
      (cohomologyLength_congr (((isFin _).ι.commShiftIso (1 : ℤ)).app A) ..).trans ((cohomologyLength_shift ..).trans (h t _ (by omega)))
    obtain ⟨C⟩ := Top.cover good (b := b) fun t _ => T.top t (by omega)
    obtain ⟨D⟩ := Top.cover good (b := c) fun t _ => U.top t (by omega)
    obtain ⟨ψ, maps, p, d⟩ := Tower.Maps.cons (b := b) (c := c) good k C D le
    obtain ⟨v, i, w⟩ := complete_distinguished_triangle_morphism₁ _ _ C.tri D.tri _ _ p
    have δ := ((invRotate _).map (Triangle.homMk _ _ _ _ _ i p w)).comm₁
    refine ⟨T.cons good C (shiftShiftNeg A 1).symm, U.cons good D (shiftShiftNeg A 1).symm, v, ψ, maps, (Category.assoc ..).trans ((_ ≫= δ).trans ?_), i, d⟩
    obtain ⟨-, -, a, -⟩ := k
    simp only [Tower.cons, ← a, Functor.map_comp, Category.assoc]; rfl

omit good in
theorem alike_of_exact {F : RankFn (FiniteComplexes X R)} {B C D E} {α : A ⟶ Z} {i : Z ⟶ B} {p : C ⟶ Z} {z : D ⟶ C} (h : F.IsExact α i) (onto : F.r p = F.dim Z) (k : F.IsExact z (p ≫ i))
    (o : Z ⟶ E) : Alike F (α ≫ o) (z ≫ p ≫ o) := fun _ u => by
  have a := h.ghost (z ≫ p) (o ≫ u); have b := k.ghost (𝟙 _) p; have c := F.sylvester (z ≫ p) i
  simp only [Category.assoc, k.zero, F.zero, Category.id_comp, F.onto_comp onto i] at a b c ⊢
  have x : F.IsExact (z ≫ p) i := ⟨by simp [k.zero], by linarith⟩
  exact le_antisymm (by simpa [h.zero] using x.ghost α (o ≫ u)) (by linarith)

variable (P m) in
structure Model (e : A ⟶ sheaf R ι (c • P.deg)) (b b' : ℤ) (l : ℕ) where
  (low high : Chain R P)
  tw (q) : low.tw q = b + q * (m + r) ∧ high.tw q = b' + q * (m + r)
  ends : IsEmpty (low.V (l + 1))
  ψ (q) : Matrix (low.V q) (high.V q) (Forms X R)
  maps (q) : Maps (formed X R) (low.tw q • P.deg) (high.tw q • P.deg) (ψ q)
  comm (q) : low.d q * ψ (q + 1) = ψ q * high.d q
  out : Matrix (high.V 0) ι (Forms X R)
  out_maps : Maps (formed X R) (high.tw 0 • P.deg) (c • P.deg) out
  W : Idx
  rel : Matrix W (high.V 0) (Forms X R)
  rel_maps : Maps (formed X R) ((b' - (m + r)) • P.deg) (high.tw 0 • P.deg) rel
  rel_d : rel * high.d 0 = 0
  rel_out : rel * out = 0
  ranks (F) : Flat P m b F → (∃ (Z : _) (z : Z ⟶ _), F.IsExact z (matrix _ (low.maps 0)) ∧ Alike F e (z ≫ matrix _ ((maps 0).mul out_maps))) ∧
    (∃ (Z : _) (z : Z ⟶ _), F.IsExact z (matrix _ (high.maps 0)) ∧ Alike F e (z ≫ matrix _ out_maps)) ∧
    F.r (matrix _ rel_maps) + F.r (matrix _ (high.maps 0)) + F.dim A = F.dim (sheaf R (high.V 0) (high.tw 0 • P.deg))
  homology (F) : Flat P m b' F → ∀ q,
    F.r (matrix _ (high.maps q)) + F.r (matrix _ (high.maps (q + 1))) + F.dim (A⟦(q + 1 : ℤ)⟧) = F.dim (sheaf R (high.V (q + 1)) (high.tw (q + 1) • P.deg))

theorem nonempty_model (e : A ⟶ sheaf R ι (c • P.deg)) {b'} (le : b + (m + r) ≤ b') (far : b' + (l + 2) * (m + r) ≤ c)
    (h : ∀ t : ℤ, ∀ j > (l : ℤ), A.obj.hl (t • P.deg) j = 0) : Nonempty (Model P m e b b' l) := by
  obtain ⟨T, U, u, k⟩ := exists_towers good l A (b + (m + r)) (b' + (m + r)) (by omega) h
  obtain ⟨C⟩ := Top.cover good (b := b) fun t _ => T.top t (by omega)
  obtain ⟨D⟩ := Top.cover good (b := b') fun t _ => U.top t (by omega)
  obtain ⟨E⟩ := Top.cover good (b := b' - (m + r)) fun t _ => D.top t (by omega)
  obtain ⟨ψ, maps, p, d⟩ := Tower.Maps.cons (b := b) (c := b') good k C D (by omega)
  obtain ⟨-, -, a, -⟩ := k
  obtain ⟨_, _, t, cells⟩ := U.cells
  have := l.cast_nonneg (α := ℤ); have := m.cast_nonneg (α := ℤ); have := r.cast_nonneg (α := ℤ)
  obtain ⟨o, rfl⟩ : ∃ o, e = U.α ≫ o := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ t.choose_spec) e <| cells (fun E => ∀ f : E ⟶ sheaf R ι (c • P.deg), f = 0)
    (fun _ => IsZero.eq_zero_of_src) (fun _ _ _ ⟨_, _, t⟩ p q f => have ⟨g, e⟩ := t.desc f (p _); by simp [← e, q g]) (fun V t le j n f => by
      refine (shiftFunctor _ (-j)).map_injective ((cancel_epi (shiftShiftNeg _ j).inv).1 ((Category.comp_id _).symm.trans ((comp_eq_zero _ ?_).trans (by simp))))
      exact (hrank_id ..).trans ((cohomologyLength_congr (((isFin _).ι.commShiftIso (-j)).app _) ..).trans ((cohomologyLength_shift ..).trans
        (neg_smul t P.deg ▸ hl_sheaf_eq_zero good (by linarith) (by omega))))) (-1) (by simp) _
  obtain ⟨out, om, oe⟩ := exists_rows (good_sub good (by nlinarith)) (D.p ≫ o)
  obtain ⟨rel, rm, re⟩ := exists_rows (good_sub good (by omega)) (E.p ≫ D.i)
  have s : IsTri D.i D.p := ⟨_, D.tri⟩
  have zero {κ : Type} [Fintype κ] {t} (le : b' ≤ t) {f : Matrix D.V κ _} {k : Maps _ _ (t • P.deg) f} {g} (e : matrix f k = D.p ≫ g) : rel * f = 0 :=
    matrix_inj (q := fun _ _ => zero_mem _) (good_sub good (c := t) (by omega)) ((matrix_comp rm k).symm.trans (by simp [re, e, s.zero_assoc, matrix_zero]))
  refine ⟨T.longer good C, U.longer good D, fun q => ⟨(T.cons good C (.refl _)).tw_eq q, (U.cons good D (.refl _)).tw_eq q⟩, T.ends l le_rfl, ψ, maps, d, out, om, _, rel, rm,
    zero (t := U.tw 0) (by simp [U.tw_eq]; omega) (U.first good D), zero (by nlinarith) oe, fun F flat => ?_, fun F flat => ?_⟩
  · obtain ⟨t₁, t₂, -⟩ := T.ranks F (flat.mono (by omega))
    obtain ⟨u₁, u₂, -⟩ := U.ranks F (flat.mono (by omega))
    have onto {Z t} (C : Cover Z P m t) (l : b ≤ t) := F.onto' ⟨_, C.tri⟩ ((flat.mono l).pos C.top _ one_pos)
    obtain ⟨_, y, x⟩ := IsTri.cocone (C.p ≫ T.i)
    obtain ⟨_, z, w⟩ := IsTri.cocone (D.p ≫ U.i)
    rw [Tower.first, Tower.first]
    refine ⟨⟨_, y, F.isExact x, ?_⟩, ⟨_, z, F.isExact w, oe ▸ alike_of_exact ⟨U.α_i, by linarith⟩ (onto D (by omega)) (F.isExact w) o⟩, ?_⟩
    · rw [← matrix_comp (maps 0) om, oe, ← reassoc_of% p, ← a, Category.assoc]
      exact alike_of_exact ⟨T.α_i, by linarith⟩ (onto C le_rfl) (F.isExact x) _
    rw [re, F.onto_comp (onto E (by omega)), F.onto_comp (onto D (by omega))]
    exact .trans (by linarith [onto D (by omega)]) (F.exact s)
  obtain ⟨-, -, u₃, u₄⟩ := U.ranks F (flat.mono (by omega))
  exact (·.casesOn (by rw [Tower.first, F.onto_comp (F.onto' s (flat.pos D.top _ one_pos))]; exact u₃) u₄)

end GaussianVarieties.Heart

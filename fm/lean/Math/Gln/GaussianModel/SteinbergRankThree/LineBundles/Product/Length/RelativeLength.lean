import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Length.Additivity

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms ValuedField Lam MulOpposite
open scoped ENNReal

variable [Datum] {K : Lin} [Tensor K] [ValuedField K] {M M' J : Type*} [AddCommGroup M] [Module (UnitBallSubring₆ K) M] [AddCommGroup M'] [Module (UnitBallSubring₆ K) M']
  {A B C D : Submodule (UnitBallSubring₆ K) M}

theorem length_map_le (f : M →ₗ[UnitBallSubring₆ K] M') (A) : length (Submodule.map f A) ≤ length A := length_map_add f A ▸ le_self_add

theorem length_map_eq {f : M →ₗ[UnitBallSubring₆ K] M'} (h : ∀ x ∈ A, f x = 0 → x = 0) : length (A.map f) = length A := by
  rw [← length_map_add f A, (Submodule.eq_bot_iff (A ⊓ _)).2 fun x m => h x m.1 m.2, length_bot, add_zero]

@[simp] theorem length_top (A : Submodule (UnitBallSubring₆ K) M) : length (⊤ : Submodule (UnitBallSubring₆ K) A) = length A := by
  rw [← length_map_eq (f := A.subtype) (by simp), Submodule.map_subtype_top]

theorem relLength_ker (f : M →ₗ[UnitBallSubring₆ K] M') (A) : relLength A (LinearMap.ker f) = length (A.map f) := by
  rw [relLength, ← length_map_eq (f := (LinearMap.ker f).liftQ f le_rfl) (by simp), ← Submodule.map_comp]; rfl

theorem relLength_map (f : M →ₗ[UnitBallSubring₆ K] M') (A B) : relLength (Submodule.map f A) B = relLength A (B.comap f) := by
  rw [relLength, ← Submodule.map_comp, ← relLength_ker, LinearMap.ker_comp, Submodule.ker_mkQ]

theorem length_quot (A B : Submodule (UnitBallSubring₆ K) M) : length (⊤ : Submodule (UnitBallSubring₆ K) (A ⧸ B.comap A.subtype)) = relLength A B := by
  rw [← Submodule.range_mkQ, ← Submodule.map_top, ← relLength, ← relLength_map, Submodule.map_subtype_top]

theorem relLength_add_length (A B : Submodule (UnitBallSubring₆ K) M) : relLength A B + length (A ⊓ B) = length A := by
  simpa [relLength] using length_map_add B.mkQ A

@[simp] theorem relLength_bot (A : Submodule (UnitBallSubring₆ K) M) : relLength A ⊥ = length A := by simpa using relLength_add_length A ⊥

@[simp] theorem relLength_sup (A B : Submodule (UnitBallSubring₆ K) M) : relLength (A ⊔ B) B = relLength A B := by simp [relLength]

theorem relLength_of_le (h : A ≤ B) : relLength A B = 0 := by rw [← relLength_sup, sup_eq_right.2 h]; simp [relLength]

@[simp] theorem relLength_self (A : Submodule (UnitBallSubring₆ K) M) : relLength A A = 0 := relLength_of_le le_rfl

theorem relLength_sup_eq (A B C : Submodule (UnitBallSubring₆ K) M) : relLength (A ⊔ B) C = relLength A (B ⊔ C) + relLength B C := by
  rw [relLength, ← relLength_add_length _ (B.map C.mkQ), Submodule.map_sup, relLength_sup, inf_eq_right.2 le_sup_right, relLength_map,
    Submodule.comap_map_mkQ, sup_comm]; rfl

theorem relLength_add (h : C ≤ B) (k : B ≤ A) : relLength A B + relLength B C = relLength A C := by
  simpa only [sup_eq_left.2 h, sup_eq_left.2 k] using (relLength_sup_eq A B C).symm

@[simp] theorem relLength_inf (A B : Submodule (UnitBallSubring₆ K) M) : relLength A (A ⊓ B) = relLength A B := by
  have e B := A.map_subtype_top ▸ relLength_map A.subtype ⊤ B
  rw [e, e, Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]

theorem relLength_inf_eq (A B C : Submodule (UnitBallSubring₆ K) M) : relLength A (B ⊓ C) = relLength A B + relLength (A ⊓ B) C := by
  rw [← relLength_inf, ← inf_assoc, ← relLength_add inf_le_left inf_le_left, relLength_inf, relLength_inf]

@[gcongr] theorem relLength_mono (h : A ≤ B) (k : D ≤ C) : relLength A C ≤ relLength B D := by
  rw [← inf_eq_right.2 k, relLength_inf_eq]; exact le_add_right (length_mono (Submodule.map_mono h))

theorem relLength_triangle (A B C : Submodule (UnitBallSubring₆ K) M) : relLength A C ≤ relLength A B + relLength B C :=
  (relLength_mono le_sup_left le_rfl).trans ((relLength_sup_eq A B C).trans_le (add_le_add (relLength_mono le_rfl le_sup_left) le_rfl))

theorem relLength_sup_le (A B C : Submodule (UnitBallSubring₆ K) M) : relLength (A ⊔ B) C ≤ relLength A C + relLength B C :=
  (relLength_sup_eq ..).trans_le (add_le_add (relLength_mono le_rfl le_sup_right) le_rfl)

theorem relLength_inf_le (A B C : Submodule (UnitBallSubring₆ K) M) : relLength A (B ⊓ C) ≤ relLength A B + relLength A C :=
  (relLength_inf_eq ..).trans_le (add_le_add le_rfl (relLength_mono inf_le_left le_rfl))

theorem relLength_finsetSup_le (s : Finset J) (A : J → Submodule (UnitBallSubring₆ K) M) (B) : relLength (s.sup A) B ≤ ∑ a ∈ s, relLength (A a) B := by
  induction s using Finset.cons_induction with
  | empty => exact (relLength_of_le bot_le).le
  | cons a s n h => grw [Finset.sup_cons, Finset.sum_cons, relLength_sup_le, h]

theorem relLength_iSup_le [Fintype J] (A : J → Submodule (UnitBallSubring₆ K) M) (B) : relLength (⨆ a, A a) B ≤ ∑ a, relLength (A a) B :=
  Finset.sup_univ_eq_iSup A ▸ relLength_finsetSup_le _ A B

theorem relLength_iSup_of_directed {A : J → Submodule (UnitBallSubring₆ K) M} (h : Directed (· ≤ ·) A) (B) : relLength (⨆ a, A a) B = ⨆ a, relLength (A a) B :=
  length_iSup_map h _

theorem relLength_map_le (f : M →ₗ[UnitBallSubring₆ K] M') (A B) : relLength (Submodule.map f A) (.map f B) ≤ relLength A B :=
  (relLength_map ..).trans_le (relLength_mono le_rfl (Submodule.le_comap_map ..))

theorem relLength_comap_le (f : M' →ₗ[UnitBallSubring₆ K] M) (A B) : relLength (Submodule.comap f A) (.comap f B) ≤ relLength A B :=
  (relLength_map ..).ge.trans (relLength_mono (Submodule.map_comap_le ..) le_rfl)

theorem relLength_map_eq {f : M →ₗ[UnitBallSubring₆ K] M'} (i : Function.Injective f) (A B) : relLength (Submodule.map f A) (.map f B) = relLength A B := by
  rw [relLength_map, Submodule.comap_map_eq_of_injective i]

theorem relLength_congr {f : M →ₗ[UnitBallSubring₆ K] M'} {A' B'} (h : A.map f ⊔ B' = A') (k : A ⊓ B'.comap f = B) : relLength A B = relLength A' B' := by
  rw [← h, ← k, relLength_inf, relLength_sup, relLength_map]

theorem relLength_exact (f : M →ₗ[UnitBallSubring₆ K] M') (h : B ≤ A) : relLength (A.map f) (B.map f) + relLength (A ⊓ LinearMap.ker f) B = relLength A B := by
  rw [relLength_map, Submodule.comap_map_eq, ← relLength_sup _ B, inf_sup_assoc_of_le _ h, sup_comm, ← relLength_inf_eq, inf_eq_right.2 le_sup_right]

theorem length_sup_add_inf (A B : Submodule (UnitBallSubring₆ K) M) : length (A ⊔ B) + length (A ⊓ B) = length A + length B := by
  rw [← relLength_bot, relLength_sup_eq, sup_bot_eq, add_right_comm, relLength_add_length, relLength_bot]

theorem length_sup_of_disjoint (h : Disjoint A B) : length (A ⊔ B) = length A + length B := by simp [← length_sup_add_inf A B, h.eq_bot]

theorem length_iSup_of_indep [Fintype J] {A : J → Submodule (UnitBallSubring₆ K) M} (h : iSupIndep A) : length (⨆ a, A a) = ∑ a, length (A a) := by
  rw [← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset J) using Finset.cons_induction with
  | empty => simp
  | cons a s n e => rw [Finset.sup_cons, Finset.sum_cons, length_sup_of_disjoint (h.supIndep' .univ s.subset_univ (Finset.mem_univ a) n), e]

theorem length_prod (A : Submodule (UnitBallSubring₆ K) M) (B : Submodule (UnitBallSubring₆ K) M') : length (A.prod B) = length A + length B := by
  rw [LinearMap.prod_eq_sup_map, length_sup_of_disjoint (LinearMap.disjoint_inl_inr.mono LinearMap.map_le_range LinearMap.map_le_range),
    length_map_eq (by simp), length_map_eq (by simp)]

theorem relLength_prod (A B : Submodule (UnitBallSubring₆ K) M) (A' B' : Submodule (UnitBallSubring₆ K) M') : relLength (A.prod A') (B.prod B') = relLength A B + relLength A' B' := by
  have := relLength_ker (B.mkQ.prodMap B'.mkQ) (A.prod A')
  rwa [LinearMap.ker_prodMap, Submodule.ker_mkQ, Submodule.ker_mkQ, LinearMap.prodMap_map_prod, length_prod] at this

theorem length_pi [Fintype J] {M : J → Type*} [∀ a, AddCommGroup (M a)] [∀ a, Module (UnitBallSubring₆ K) (M a)] (A : ∀ a, Submodule (UnitBallSubring₆ K) (M a)) :
    length (Submodule.pi .univ A) = ∑ a, length (A a) := by
  classical
  rw [← Submodule.iSup_map_single, length_iSup_of_indep]
  · exact Finset.sum_congr rfl fun a _ => length_map_eq (by simp)
  refine iSupIndep.mono (fun a => ?_) fun a => LinearMap.map_le_range
  simpa using LinearMap.disjoint_single_single (UnitBallSubring₆ K) M {a} {a}ᶜ disjoint_compl_right

theorem relLength_pi [Fintype J] {M : J → Type*} [∀ a, AddCommGroup (M a)] [∀ a, Module (UnitBallSubring₆ K) (M a)] (A B : ∀ a, Submodule (UnitBallSubring₆ K) (M a)) :
    relLength (.pi .univ A) (.pi .univ B) = ∑ a, relLength (A a) (B a) := by
  refine Eq.trans ?_ (length_pi fun a => (A a).map (B a).mkQ)
  convert relLength_ker (LinearMap.piMap fun a => (B a).mkQ) (.pi .univ A) using 2
  · ext; simp [funext_iff]
  · exact SetLike.coe_injective (Set.piMap_image_univ_pi (fun a => (B a).mkQ) _).symm

theorem relLength_span (a b : Bop K) : relLength (.span (UnitBallSubring₆ K) {a}) (.span _ {b}) = extendedLength a.lattice b.lattice := by
  have e (a : Bop K) : (Submodule.span (UnitBallSubring₆ K) {a}).map (LinearMap.pi fun _ : Unit => .id) = cols a.lattice := by
    convert span_eq_cols (fun _ _ : Unit => a) using 1
    · rw [Submodule.map_span, Set.image_singleton, Set.range_const]; rfl
    · rw [Bop.lattice]; congr 2; ext; simp [matMap]
  rw [← relLength_cols a.lattice_within, ← e, ← e, relLength_map_eq fun _ _ e => congrFun e ()]

theorem realLength_nonneg (A B : Submodule (UnitBallSubring₆ K) M) : 0 ≤ rlen A B := ENNReal.toReal_nonneg

theorem ofReal_realRelLength (f : relLength A B ≠ ⊤) : .ofReal (rlen A B) = relLength A B := ENNReal.ofReal_toReal f

theorem realRelLength_of_le (h : A ≤ B) : rlen A B = 0 := by simp [rlen, relLength_of_le h]

@[simp] theorem realRelLength_self (A : Submodule (UnitBallSubring₆ K) M) : rlen A A = 0 := realRelLength_of_le le_rfl

@[simp] theorem realRelLength_sup (A B : Submodule (UnitBallSubring₆ K) M) : rlen (A ⊔ B) B = rlen A B := by simp [rlen]

@[simp] theorem realRelLength_inf (A B : Submodule (UnitBallSubring₆ K) M) : rlen A (A ⊓ B) = rlen A B := by simp [rlen]

theorem relLength_ne_top (f : relLength B D ≠ ⊤) (h : A ≤ B) (k : D ≤ C) : relLength A C ≠ ⊤ := ne_top_of_le_ne_top f (relLength_mono h k)

theorem relLength_ne_top_trans (f : relLength A B ≠ ⊤) (g : relLength B C ≠ ⊤) : relLength A C ≠ ⊤ :=
  ne_top_of_le_ne_top (by finiteness) (relLength_triangle A B C)

theorem realLength_mono (h : A ≤ B) (k : D ≤ C) (f : relLength B D ≠ ⊤) : rlen A C ≤ rlen B D := ENNReal.toReal_mono f (relLength_mono h k)

private theorem real {a b c : ℝ≥0∞} (e : a + b = c) (f : c ≠ ⊤) : a.toReal + b.toReal = c.toReal := by
  subst e; rw [ENNReal.add_ne_top] at f; exact (ENNReal.toReal_add f.1 f.2).symm

theorem realRelLength_add (h : C ≤ B) (k : B ≤ A) (f : relLength A C ≠ ⊤) : rlen A B + rlen B C = rlen A C := real (relLength_add h k) f

theorem realRelLength_triangle (f : relLength A B ≠ ⊤) (g : relLength B C ≠ ⊤) : rlen A C ≤ rlen A B + rlen B C :=
  ENNReal.toReal_le_add (relLength_triangle A B C) f g

theorem realRelLength_sup_eq (f : relLength (A ⊔ B) C ≠ ⊤) : rlen (A ⊔ B) C = rlen A (B ⊔ C) + rlen B C := (real (relLength_sup_eq ..).symm f).symm

theorem realRelLength_inf_eq (f : relLength A (B ⊓ C) ≠ ⊤) : rlen A (B ⊓ C) = rlen A B + rlen (A ⊓ B) C := (real (relLength_inf_eq ..).symm f).symm

theorem realLength_map (f : M →ₗ[UnitBallSubring₆ K] M') (A B) : rlen (Submodule.map f A) B = rlen A (B.comap f) := congrArg _ (relLength_map f A B)

theorem realRelLength_congr {f : M →ₗ[UnitBallSubring₆ K] M'} {A' B'} (h : A.map f ⊔ B' = A') (k : A ⊓ B'.comap f = B) : rlen A B = rlen A' B' := congrArg _ (relLength_congr h k)

theorem realRelLength_map_add_inf_ker (f : M →ₗ[UnitBallSubring₆ K] M') (h : B ≤ A) (n : relLength A B ≠ ⊤) : rlen (A.map f) (B.map f) + rlen (A ⊓ LinearMap.ker f) B = rlen A B :=
  real (relLength_exact f h) n

theorem realLength_pi [Fintype J] {M : J → Type*} [∀ a, AddCommGroup (M a)] [∀ a, Module (UnitBallSubring₆ K) (M a)] {A B : ∀ a, Submodule (UnitBallSubring₆ K) (M a)}
    (f : ∀ a, relLength (A a) (B a) ≠ ⊤) : rlen (.pi .univ A) (.pi .univ B) = ∑ a, rlen (A a) (B a) := by
  rw [rlen, relLength_pi]; exact ENNReal.toReal_sum fun a _ => f a

theorem realRelLength_cols {ι : Type} [Fintype ι] {Y Z : K.Mod ι} (b : Y ≲ ball 0 := by within) (w : Y ≲ Z := by within) : rlen (cols Y) (cols Z) = len Y Z := by
  rw [rlen, relLength_cols b, extLength_eq w, ENNReal.toReal_ofReal (len_nonneg ..)]

end SteinbergRankThree.Bundles

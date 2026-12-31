import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.Base

noncomputable section
namespace SteinbergForms.Twigs
open GaussianFoundations GaussianFoundations.Galois Maass Set
open Matrix hiding row
open GaussianFoundations.Laurent (Op)
open scoped Classical

variable {K : Lin} [Tensor K] {k : SubField K} {a b c : Type} [Fintype a] [Fintype b] [Fintype c]

set_option linter.unusedSectionVars false

theorem isUnit_of_norm {x : Op K} (h : 1 ≤ ‖x‖) : IsUnit x := Op.isUnit_iff_bijective.2
  ⟨Op.ker_eq_bot.1 (rk_eq_zero.1 (le_antisymm (by rwa [Op.rk_ker, sub_nonpos]) (rk_nonneg _))),
    fun z => Op.mem_range.1 ((eq_of_le_of_rk_le (le_top (a := x.range)) (by simpa)).ge (x := fun _ => z) trivial)⟩

def cols (f : Matrix a b (Op K)) : Set (a → Op K) := range fun q p => f p q

theorem cols_mul (g : Matrix c a (Op K)) (f : Matrix a b (Op K)) : cols (g * f) = (g *ᵥ ·) '' cols f := range_comp (g *ᵥ ·) _

theorem exists_cols {S : Set (a → Op K)} (h : S.Finite) : ∃ (n : ℕ) (f : Matrix a (Fin n) (Op K)), cols f = S := have ⟨n, f, e⟩ := h.fin_embedding; ⟨n, fun p q => f q p, e⟩

namespace Length
variable (ℓ : Length k) {S T A B C : Set (a → Op K)} {r : ℝ}

theorem submatrix_le (f : Matrix a b (Op K)) (e : c → b) : ℓ (f.submatrix id e) ≤ ℓ f := by
  convert ℓ.mul_le f (g := .of fun p q => if p = e q then 1 else 0) fun _ _ => by dsimp; split <;> simp
  ext1; simp [mul_apply]

theorem le_of_cols {f : Matrix a b (Op K)} {g : Matrix a c (Op K)} (h : cols f ⊆ cols g) : ℓ f ≤ ℓ g :=
  have ⟨e, h⟩ := range_subset_range_iff_exists_comp.1 h
  le_of_eq_of_le (congrArg ℓ.toFun (congrArg transpose h)) (ℓ.submatrix_le g e)

def lengths (S : Set (a → Op K)) : Set ℝ := {r | ∃ (b : Type) (_ : Fintype b) (f : Matrix a b (Op K)), cols f ⊆ S ∧ ℓ f = r}

def size (S : Set (a → Op K)) : ℝ := sSup (ℓ.lengths S)

def Bdd (S : Set (a → Op K)) : Prop := BddAbove (ℓ.lengths S)

variable {ℓ}

theorem Bdd.le (h : ℓ.Bdd S) {f : Matrix a b (Op K)} (l : cols f ⊆ S) : ℓ f ≤ ℓ.size S := le_csSup h ⟨b, _, f, l, rfl⟩

theorem size_le (h : ∀ {b : Type} [Fintype b] (f : Matrix a b (Op K)), cols f ⊆ S → ℓ f ≤ r) : ℓ.Bdd S ∧ ℓ.size S ≤ r :=
  have k : r ∈ upperBounds (ℓ.lengths S) := fun _ ⟨_, _, f, l, e⟩ => e ▸ h f l
  ⟨⟨r, k⟩, csSup_le ⟨_, Empty, inferInstance, 0, range_subset_iff.2 nofun, rfl⟩ k⟩

theorem bdd_cols (f : Matrix a b (Op K)) : ℓ.Bdd (cols f) := (size_le fun _ => ℓ.le_of_cols).1

theorem size_cols (f : Matrix a b (Op K)) : ℓ.size (cols f) = ℓ f := (size_le fun _ => ℓ.le_of_cols).2.antisymm ((bdd_cols f).le le_rfl)

theorem bdd (h : S.Finite) : ℓ.Bdd S := have ⟨_, f, e⟩ := exists_cols h; e ▸ bdd_cols f

theorem Bdd.subset (h : ℓ.Bdd T) (l : S ⊆ T) : ℓ.Bdd S ∧ ℓ.size S ≤ ℓ.size T := size_le fun _ k => h.le (k.trans l)

theorem le_of_finite (h : ∀ T ⊆ S, T.Finite → ℓ.size T ≤ r) : ℓ.Bdd S ∧ ℓ.size S ≤ r := size_le fun f l => size_cols f ▸ h _ l (finite_range _)

theorem size_zero (h : S ⊆ {0}) : ℓ.size S = 0 :=
  have k := size_le fun f l => ((congrArg ℓ.toFun (Matrix.ext fun p q => congrFun (h (l ⟨q, rfl⟩)) p)).trans ℓ.zero).le
  k.2.antisymm (ℓ.zero.ge.trans (k.1.le (b := Empty) (range_subset_iff.2 nofun)))

theorem Bdd.nonneg (h : ℓ.Bdd S) : 0 ≤ ℓ.size S := (size_zero (empty_subset _)).ge.trans (h.subset (empty_subset _)).2

private theorem submodular' (g : Matrix c a (Op K)) (h : ℓ.Bdd A) (k : ℓ.Bdd ((g *ᵥ ·) '' B)) (l : C ⊆ A) (m : C ⊆ B) :
    ℓ.Bdd ((g *ᵥ ·) '' (A ∪ B)) ∧ ℓ.size ((g *ᵥ ·) '' (A ∪ B)) ≤ ℓ.size A + ℓ.size ((g *ᵥ ·) '' B) - ℓ.size C := by
  refine size_le fun {b} _ f s => le_sub_comm.1 (size_le fun {d} _ e t => ?_).2
  choose v s using range_subset_iff.1 s
  let w := Sum.elim v fun q p => e p q
  have := ℓ.submodular (.of fun p q => w q p) g (e₀ := Sum.inr) (e₁ := Subtype.val (p := (w · ∈ A))) (e₂ := Subtype.val (p := (w · ∈ B)))
    (range_subset_iff.2 fun q => by simpa [w] using And.intro (l (t ⟨q, rfl⟩)) (m (t ⟨q, rfl⟩)))
    (by simpa [w] using And.intro (s · |>.1) fun q => Or.inl (b := _ ∈ B) (l (t ⟨q, rfl⟩)))
  grw [h.le (f := submatrix _ _ Subtype.val) (range_subset_iff.2 (·.2)), k.le (f := submatrix _ _ _) (range_subset_iff.2 fun q => ⟨_, q.2, rfl⟩),
    ← ℓ.le_of_cols (f := f) (g := g * _) (range_subset_iff.2 fun q => ⟨.inl q, (s q).2⟩)] at this
  exact le_sub_iff_add_le'.2 this

theorem Bdd.image (h : ℓ.Bdd S) (g : Matrix c a (Op K)) : ℓ.Bdd ((g *ᵥ ·) '' S) ∧ ℓ.size ((g *ᵥ ·) '' S) ≤ ℓ.size S := by
  simpa [size_zero] using submodular' (B := ∅) g h (bdd (by simp)) (empty_subset _) le_rfl

theorem Bdd.union (h : ℓ.Bdd A) (k : ℓ.Bdd B) : ℓ.Bdd (A ∪ B) := by simpa using (submodular' (B := B) (1 : Matrix a a _) h (by simpa) (empty_subset _) (empty_subset _)).1

theorem Bdd.submodular (h : ℓ.Bdd A) (k : ℓ.Bdd B) (g : Matrix c a (Op K)) (l : C ⊆ A) (m : C ⊆ B) :
    ℓ.size ((g *ᵥ ·) '' (A ∪ B)) + ℓ.size C ≤ ℓ.size A + ℓ.size ((g *ᵥ ·) '' B) := le_sub_iff_add_le.1 (submodular' g h (k.image g).1 l m).2

theorem Bdd.union_le (h : ℓ.Bdd A) (k : ℓ.Bdd B) (l : C ⊆ A) (m : C ⊆ B) : ℓ.size (A ∪ B) + ℓ.size C ≤ ℓ.size A + ℓ.size B := by simpa using h.submodular k (1 : Matrix a a _) l m

theorem Bdd.kernel (h : ℓ.Bdd A) (l : B ⊆ A) (g : Matrix c a (Op K)) : ℓ.size ((g *ᵥ ·) '' A) + ℓ.size B ≤ ℓ.size A + ℓ.size ((g *ᵥ ·) '' B) := by
  simpa [union_eq_left.2 l] using h.submodular (h.subset l).1 g l le_rfl

variable (ℓ) in
def cl (S : Set (a → Op K)) : Set (a → Op K) := {v | ∃ T ⊆ S, T.Finite ∧ ℓ.size (insert v T) ≤ ℓ.size T}

theorem subset_cl : S ⊆ ℓ.cl S := fun v m => ⟨{v}, by simpa⟩

theorem exists_finite (f : A.Finite) (h : A ⊆ ℓ.cl S) : ∃ T ⊆ S, T.Finite ∧ ℓ.size (A ∪ T) ≤ ℓ.size T := by
  induction A, f using Finite.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | @insert v A _ f i =>
    obtain ⟨⟨T, s, t, l⟩, T', s', t', l'⟩ := (insert_subset_iff.1 h).imp_right i
    have p := (ℓ.bdd (f.union t')).union_le (bdd (t.union t')) subset_union_right subset_union_right
    have q := (ℓ.bdd (t.insert v)).union_le (bdd ((f.union t').union (t.union t'))) (subset_insert ..) (by grind)
    exact ⟨_, union_subset s s', t.union t', by rw [show insert v A ∪ (T ∪ T') = insert v T ∪ (A ∪ T' ∪ (T ∪ T')) by grind]; linarith⟩

theorem Bdd.of_cl (h : ℓ.Bdd T) (l : S ⊆ ℓ.cl T) : ℓ.Bdd S ∧ ℓ.size S ≤ ℓ.size T := le_of_finite fun _ s f =>
  have ⟨_, s, t, l⟩ := exists_finite f (s.trans l)
  ((bdd (f.union t)).subset subset_union_left).2.trans (l.trans (h.subset s).2)

theorem cl_subset (h : S ⊆ ℓ.cl T) : ℓ.cl S ⊆ ℓ.cl T := fun v ⟨A, s, f, l⟩ => by
  obtain ⟨B, s, t, m⟩ := exists_finite f (s.trans h)
  have p := (ℓ.bdd (f.insert v)).union_le (bdd (f.union t)) (subset_insert ..) subset_union_left
  exact ⟨B, s, t, by linarith [((ℓ.bdd ((f.insert v).union (f.union t))).subset (S := insert v B) (by grind)).2]⟩

@[gcongr] theorem cl_mono (h : S ⊆ T) : ℓ.cl S ⊆ ℓ.cl T := cl_subset (h.trans subset_cl)

theorem image_cl (g : Matrix c a (Op K)) (h : S ⊆ ℓ.cl T) : (g *ᵥ ·) '' S ⊆ ℓ.cl ((g *ᵥ ·) '' T) := image_subset_iff.2 fun v m =>
  have ⟨_, s, f, l⟩ := h m
  ⟨_, image_mono s, f.image _, by have := (ℓ.bdd (f.insert v)).kernel (subset_insert ..) g; rw [image_insert_eq] at this; linarith⟩

theorem size_congr (h : S ⊆ ℓ.cl T) (l : T ⊆ ℓ.cl S) : ℓ.size S = ℓ.size T := by
  by_cases b : ℓ.Bdd T
  exacts [(b.of_cl h).2.antisymm ((b.of_cl h).1.of_cl l).2, (Real.sSup_of_not_bddAbove fun k => b (Bdd.of_cl k l).1).trans (Real.sSup_of_not_bddAbove b).symm]

theorem mulVec_mem {f : Matrix a b (Op K)} {z : b → Op K} (h : cols f ⊆ ℓ.cl S) (c : ∀ q, k (z q).graph) : f *ᵥ z ∈ ℓ.cl S := by
  refine cl_subset h ⟨_, le_rfl, finite_range _, ?_⟩
  have := ℓ.mul_le f (g := .of fun p => Option.elim' (z p) (if p = · then 1 else 0)) fun p => Option.rec (c p) fun _ => by dsimp; split <;> simp
  rw [← size_cols, ← size_cols f, cols, Option.range_eq] at this
  simpa [mul_apply, Function.comp_def] using! this

theorem sum_mem_cl {v : b → a → Op K} (h : ∀ q, v q ∈ ℓ.cl S) : ∑ q, v q ∈ ℓ.cl S := by
  convert mulVec_mem (f := .of fun p q => v q p) (z := 1) (range_subset_iff.2 h) fun _ => op_one; ext1; simp [mulVec, dotProduct]

theorem size_image {φ : (a → Op K) → a → Op K} (p : 0 ≤ r)
    (h : ∀ {b : Type} [Fintype b] (f : Matrix a b (Op K)), cols f ⊆ S → ℓ (.of fun p q => φ (f · q) p) = r * ℓ f) : ℓ.size (φ '' S) = r * ℓ.size S := by
  rw [size, size, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg p]
  refine congrArg _ (Subset.antisymm ?_ ?_)
  · rintro _ ⟨b, _, f, l, rfl⟩
    choose v m e using range_subset_iff.1 l
    exact ⟨_, ⟨b, _, .of fun p q => v q p, range_subset_iff.2 m, rfl⟩, (h _ (range_subset_iff.2 m)).symm.trans (congrArg ℓ.toFun (Matrix.ext fun p q => congrFun (e q) p))⟩
  rintro _ ⟨_, ⟨b, _, f, l, rfl⟩, rfl⟩
  exact ⟨b, _, _, range_subset_iff.2 fun q => ⟨_, l ⟨q, rfl⟩, rfl⟩, h f l⟩

end Length

def ones (S : Set (Op K)) : Set (Unit → Op K) := {v | v () ∈ S}

def axes (S : b → Set (Op K)) : Set (b → Op K) := ⋃ j, Pi.single j '' S j

theorem cols_row (y : b → Op K) : cols (row y) = ones (range y) := by ext; simp [cols, ones, Laurent.unit_fun_eq]

theorem image_ones (g : Matrix a Unit (Op K)) (S) : (g *ᵥ ·) '' ones S = (fun x p => g p () * x) '' S := by
  ext; simp [ones, Laurent.exists_unit_fun, funext_iff, mulVec, dotProduct]

open scoped Pointwise in
theorem ones_smul (x : Op K) (S : Set (Op K)) : ones (x • S) = (row (fun _ : Unit => x) *ᵥ ·) '' ones S := by
  rw [image_ones]; ext; simp [ones, mem_smul_set, Laurent.unit_fun_eq]

theorem image_single (j : b) (S) : Pi.single j '' S = (Matrix.of (fun p (_ : Unit) => if p = j then (1 : Op K) else 0) *ᵥ ·) '' ones S := by
  rw [image_ones]; congr; ext : 2; simp [Pi.single_apply]

namespace Length
variable {ℓ : Length k} {S : b → Set (Op K)}

theorem mem_cl_axes {v : b → Op K} (h : ∀ j, (fun _ => v j) ∈ ℓ.cl (ones (S j))) : v ∈ ℓ.cl (axes S) := Finset.univ_sum_single v ▸ sum_mem_cl fun j =>
  cl_mono (subset_iUnion_of_subset j (image_single j _).ge) (image_cl _ le_rfl ⟨_, h j, by ext1; simp [mulVec, dotProduct, Pi.single_apply]⟩)

theorem size_axes (h : ∀ j, ℓ.Bdd (ones (S j))) : ℓ.Bdd (axes S) ∧ ℓ.size (axes S) = ∑ j, ℓ.size (ones (S j)) := by
  suffices ∀ s : Finset b, ℓ.Bdd (⋃ j ∈ s, Pi.single j '' S j) ∧ ℓ.size (a := b) (⋃ j ∈ s, Pi.single j '' S j) = ∑ j ∈ s, ℓ.size (ones (S j)) by simpa using! this .univ
  intro s
  induction s using Finset.induction with
  | empty => simp [bdd, size_zero]
  | insert j s n i =>
    obtain ⟨x, l⟩ := image_single j (S j) ▸ (h j).image _
    have p := x.union_le i.1 (empty_subset _) (empty_subset _)
    have q := (x.union i.1).kernel subset_union_right (row (Pi.single j 1))
    grw [size_zero (S := _ '' ⋃ _, _) (image_subset_iff.2 (iUnion₂_subset fun p m => image_subset_iff.2 fun _ _ =>
        funext (by simp [mulVec, ne_of_mem_of_not_mem m n]))),
      ← (((x.union i.1).image _).1.subset (S := ones (S j)) fun v m => ⟨_, .inl ⟨_, m, rfl⟩, by ext1; simp [mulVec]⟩).2] at q
    rw [size_zero (empty_subset _)] at p
    rw [Finset.set_biUnion_insert, Finset.sum_insert n]
    exact ⟨x.union i.1, by linarith [i.2]⟩

theorem le_of_forall (ℓ : Length k) {x : a → Op K} {y : b → Op K} (h : ∀ q, ℓ (row (Sum.elim x fun _ : Unit => y q)) ≤ ℓ (row x)) :
    ℓ (row (Sum.elim x y)) ≤ ℓ (row x) := by
  simp only [← size_cols (ℓ := ℓ)] at h ⊢
  exact ((bdd_cols _).of_cl (range_subset_iff.2 (Sum.rec (fun q => subset_cl ⟨q, rfl⟩) fun q => ⟨_, le_rfl, finite_range _,
    ((bdd_cols _).subset (by exact insert_subset ⟨.inr (), rfl⟩ (range_subset_iff.2 fun p => ⟨.inl p, rfl⟩))).2.trans (h q)⟩))).2

end Length
end SteinbergForms.Twigs

import Gln.GaussianModel.Ramanujan.LengthCategory.Ultraproduct
import Mathlib.CategoryTheory.Abelian.Exact

noncomputable section

namespace FormsAsCovers.Sheaf.Fibre

open CategoryTheory Limits RamanujanBound Filter Topology

variable {C D : Type*} [Category C] [Abelian C] [SemiLength C] [Category D] [Abelian D] {U X Y Z : C} {ε θ : ℝ}

def exc (j : X ⟶ Z) (h : Y ⟶ Z) : ℝ := rank (h ≫ cokernel.π j)

theorem excess_hom_nonneg (j : X ⟶ Z) (h : Y ⟶ Z) : 0 ≤ exc j h := rank_nonneg _

@[simp] theorem rank_π (j : X ⟶ Z) : rank (cokernel.π j) = len Z - rank j := by rw [rank_of_epi, len_cokernel]
@[simp] theorem rank_ι (j : X ⟶ Z) : rank (kernel.ι j) = len X - rank j := by rw [rank_of_mono, len_kernel]

theorem rank_comp_le_exc_add_rank_comp (j : X ⟶ Z) (h : Y ⟶ Z) (g : Z ⟶ U) : rank (h ≫ g) ≤ exc j h + rank (j ≫ g) := by
  have a := rank_comp_le_right (kernel.lift (cokernel.π j) (kernel.ι (h ≫ cokernel.π j) ≫ h) (by simp)) (Abelian.image.ι j ≫ g)
  rw [kernel.lift_ι_assoc, ← rank_epi_comp (Abelian.factorThruImage j), kernel.lift_ι_assoc, Category.assoc] at a
  unfold exc
  linarith [rank_sylvester (kernel.ι (h ≫ cokernel.π j)) (h ≫ g), rank_ι (h ≫ cokernel.π j)]

theorem rank_le_exc_add_rank (j : X ⟶ Z) (h : Y ⟶ Z) : rank h ≤ exc j h + rank j := by simpa using rank_comp_le_exc_add_rank_comp j h (𝟙 Z)

@[simp] theorem exc_comp_self (j : X ⟶ Z) (c : Y ⟶ X) : exc j (c ≫ j) = 0 := by simp [exc]

theorem rank_desc (j : X ⟶ Z) (h : Y ⟶ Z) : rank (biprod.desc j h) = rank j + exc j h := by
  have e : exc j (biprod.desc j h) = exc j h := by simp [exc, biprod.desc_eq]
  have := rank_frobenius biprod.inl (biprod.desc j h) (cokernel.π j)
  simp only [biprod.inl_desc, biprod.inl_desc_assoc, cokernel.condition, rank_zero] at this
  linarith [rank_le_exc_add_rank j (biprod.desc j h), show exc j (biprod.desc j h) = rank (biprod.desc j h ≫ cokernel.π j) from rfl]

theorem rank_add_exc_comm (j : X ⟶ Z) (h : Y ⟶ Z) : rank j + exc j h = rank h + exc h j := by
  rw [← rank_desc, ← rank_desc, ← rank_epi_comp (biprod.braiding Y X).hom]; congr 1; ext <;> simp

theorem rank_map_π (F : D ⥤ C) [F.Additive] [PreservesFiniteColimits F] {X Y Z : D} (j : X ⟶ Z) (h : Y ⟶ Z) :
    rank (F.map (h ≫ cokernel.π j)) = exc (F.map j) (F.map h) := by
  rw [← rank_comp_mono _ (PreservesCokernel.iso F j).hom, F.map_comp, Category.assoc, PreservesCokernel.π_iso_hom, exc]

theorem tendsto_excess₂ {I : Type*} {𝒰 : Ultrafilter I} {X Y Z : BddFamily 𝒰 fun _ => C} (j : X ⟶ Z) (h : Y ⟶ Z) :
    Tendsto (fun i => exc (j.hom i) (h.hom i)) 𝒰 (𝓝 (exc ((NullSerreQuotient.Q _).map j) ((NullSerreQuotient.Q _).map h))) := by
  rw [← rank_map_π, NullSerreQuotient.rank_map]
  exact (BddFamily.tendsto_rank _).congr fun i => rank_map_π (BddFamily.eval 𝒰 _ i) j h

variable (C) in
def CharZero : Prop := ∀ ⦃n : ℤ⦄, n ≠ 0 → ∀ X : C, Epi (n • 𝟙 X)

theorem sum_drop_le (z : CharZero C) (s : Finset ℤ) (f g : X ⟶ Y) : ∑ c ∈ s, (rank f - rank (c • f + g)) ≤ rank f := by
  induction s using Finset.induction_on generalizing Y with
  | empty => simp
  | insert a s n ih =>
    obtain ⟨K, i, e, r, _⟩ : ∃ K, ∃ i : K ⟶ X, i ≫ (a • f + g) = 0 ∧ rank i = len X - rank (a • f + g) ∧ True := ⟨_, _, kernel.condition _, rank_ι _, trivial⟩
    have u := rank_frobenius i f (cokernel.π (i ≫ f))
    rw [← Category.assoc, cokernel.condition, rank_zero] at u
    have l := (Finset.sum_le_sum (f := fun c => rank f - rank (c • f + g)) fun c (m : c ∈ s) => by
      have := z (sub_ne_zero.2 (ne_of_mem_of_not_mem m n)) K
      have w : i ≫ (c • f + g) = ((c - a) • 𝟙 K) ≫ i ≫ f := by rw [← sub_zero (i ≫ _), ← e]; simp [sub_smul]
      have v := rank_frobenius i (c • f + g) (cokernel.π (i ≫ f))
      rw [← Category.assoc, w, Category.assoc, cokernel.condition, rank_epi_comp, comp_zero, rank_zero, Preadditive.add_comp, Preadditive.zsmul_comp] at v
      linarith [rank_le_exc_add_rank (i ≫ f) f, show exc (i ≫ f) f = rank (f ≫ cokernel.π (i ≫ f)) from rfl]).trans
        (ih (f ≫ cokernel.π (i ≫ f)) (g ≫ cokernel.π (i ≫ f)))
    rw [Finset.sum_insert n]
    linarith [rank_sylvester i f]

theorem exists_gain (z : CharZero C) (f g : X ⟶ Y) (pos : 0 < ε) : ∃ c : ℤ, rank f + exc f (kernel.ι f ≫ g) ≤ rank (c • f + g) + ε := by
  set u := kernel.ι (g ≫ cokernel.π f) with hu
  obtain ⟨n, l⟩ := exists_lt_nsmul pos (rank (u ≫ f))
  obtain ⟨c, -, h⟩ := Finset.exists_lt_of_sum_lt (g := fun _ => ε) ((sum_drop_le z (.Ico 0 n) (u ≫ f) (u ≫ g)).trans_lt (by simpa using l))
  have a := rank_frobenius u (c • f + g) (cokernel.π f)
  have b := rank_add_rank_le (f := kernel.lift f (kernel.ι (u ≫ f) ≫ u) (by simp)) (g := (kernel.ι f ≫ g) ≫ cokernel.π f) (by simp [hu])
  rw [rank_of_mono (kernel.lift ..), len_kernel, len_kernel, len_kernel] at b
  rw [show (c • f + g) ≫ cokernel.π f = g ≫ cokernel.π f by simp, kernel.condition, rank_zero, Preadditive.comp_add, Preadditive.comp_zsmul] at a
  exact ⟨c, by unfold exc; linarith⟩

theorem exists_near_max {S : Type*} [Nonempty S] (r : S → ℝ) (h : ∀ f, r f ≤ θ) (pos : 0 < ε) : ∃ f, ∀ g, r g ≤ r f + ε :=
  let ⟨f, l⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ f, r f) pos)
  ⟨f, fun g => by linarith [le_ciSup (f := r) ⟨θ, Set.forall_mem_range.2 h⟩ g]⟩

variable {P : Type*} [Category P] [Preadditive P]

variable (P) in
structure Line where
  τ : P ⥤ P
  [additive : τ.Additive]
  S : Type
  [group : AddCommGroup S]
  sec (V : P) : S →+ (V ⟶ τ.obj V)
  natural {U V : P} (k : U ⟶ V) (f) : k ≫ sec V f = sec U f ≫ τ.map k
  (x y : S)
  comm (V) : sec V x ≫ sec _ y = sec V y ≫ sec _ x

attribute [instance] Line.additive Line.group

namespace Line

variable (L : Line P) (W : P ⥤ C) [W.Additive]

def Spans (s : Finset L.S) (V : P) : Prop := ∀ ⦃Z⦄ (u : _ ⟶ Z), (∀ f ∈ s, W.map (L.sec V f) ≫ u = 0) → u = 0

structure Thick : Prop where
  charZero : CharZero C
  out (V : P) {U Z} (g : W.obj U ⟶ Z) : ∀ ε > 0, ∃ s, ∀ f : V ⟶ U,
    ∃ (N : P) (k : N ⟶ V), L.Spans W s N ∧ W.map k ≫ W.map f ≫ g = 0 ∧ len (W.obj V) ≤ rank (W.map k) + rank (W.map f ≫ g) + ε

variable {L W}

omit [W.Additive] in
theorem Thick.dense (h : L.Thick W) {V : P} (g : W.obj V ⟶ Z) (pos : 0 < ε) :
    ∃ (s : _) (N : P) (k : N ⟶ V), L.Spans W s N ∧ W.map k ≫ g = 0 ∧ len (W.obj V) ≤ rank (W.map k) + rank g + ε :=
  (h.out V g ε pos).imp fun _ h => by simpa using h (𝟙 V)

omit [W.Additive] in
theorem Spans.rank_le {s V} (h : L.Spans W s V) (u : _ ⟶ Z) : rank u ≤ ∑ f ∈ s, rank (W.map (L.sec V f) ≫ u) := by
  have := Abelian.hasFiniteBiproducts (C := C)
  have : Epi (biproduct.desc fun f : s => W.map (L.sec V f)) :=
    Preadditive.epi_of_cancel_zero _ fun u e => h u fun f m => by simpa using biproduct.ι _ ⟨f, m⟩ ≫= e
  rw [← rank_epi_comp (biproduct.desc fun f : s => W.map (L.sec V f)), biproduct.desc_eq, Preadditive.sum_comp, ← s.sum_coe_sort]
  exact (rank_sum_le ..).trans (Finset.sum_le_sum fun _ _ => by rw [Category.assoc]; exact rank_comp_le_right ..)

theorem Thick.tight (h : L.Thick W) {V : P} (g : W.obj (L.τ.obj V) ⟶ Z) (l : ∀ f, rank (W.map (L.sec V f) ≫ g) ≤ θ) (pos : 0 < ε) :
    ∃ (N : P) (k : N ⟶ V), len (W.obj V) ≤ rank (W.map k) + θ + ε ∧ rank (W.map (L.τ.map k) ≫ g) ≤ θ + ε := by
  obtain ⟨s, ex⟩ := h.out V g ε pos
  obtain ⟨δ, p, small⟩ := exists_pos_mul_lt pos (s.card * 2)
  obtain ⟨f, max⟩ := exists_near_max _ l p
  set F := W.map (L.sec V f) ≫ g with hF
  obtain ⟨N, k, span, z, near⟩ := ex (L.sec V f)
  refine ⟨N, k, by linarith [l f], ?_⟩
  have := (span.rank_le ((W.map (L.τ.map k) ≫ g) ≫ cokernel.π F)).trans <| Finset.sum_le_card_nsmul _ _ (2 * δ) fun t _ => by
    obtain ⟨c, a⟩ := exists_gain h.charZero F (W.map (L.sec V t) ≫ g) p
    have b := rank_comp_le_right (kernel.lift F _ z) ((kernel.ι F ≫ W.map (L.sec V t) ≫ g) ≫ cokernel.π F)
    have m : rank (c • F + W.map (L.sec V t) ≫ g) ≤ rank F + δ := by simpa [hF] using max (c • f + t)
    simp only [exc, Category.assoc, kernel.lift_ι_assoc] at a b ⊢
    rw [← W.map_comp_assoc, ← L.natural, W.map_comp_assoc]
    linarith
  rw [nsmul_eq_mul] at this
  linarith [rank_le_exc_add_rank F (W.map (L.τ.map k) ≫ g), l f, show exc F (W.map (L.τ.map k) ≫ g) ≤ _ from this]

end Line

end FormsAsCovers.Sheaf.Fibre

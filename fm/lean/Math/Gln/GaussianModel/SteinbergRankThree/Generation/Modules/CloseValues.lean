import Gln.GaussianModel.SteinbergRankThree.Generation.Modules.Subquotients
noncomputable section
namespace SteinbergRankThree.CoordinateGeneration.Modules
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter

variable {Ω N : Lin} [Sited Ω] [Sited N] {ι : Type} [Finite ι] {I : Type*} {l : Filter I} {𝒜 ℬ : Class N} {F : SubField Ω} {A B : N.Sub ι}

def excessOnPiece (Y Y' : N.Sub Unit) (A B : N.Sub ι) : ℝ := exc (A ⊓ Y.pow ι) (B ⊔ Y'.pow ι)

theorem excessOnPiece_triangle {Y Y' : N.Sub Unit} (l : Y' ≤ Y) (A B C : N.Sub ι) : excessOnPiece Y Y' A C ≤ excessOnPiece Y Y' A B + excessOnPiece Y Y' B C := by
  refine (excess_triangle₄ _ ((B ⊔ Y'.pow ι) ⊓ Y.pow ι) _).trans (add_le_add ?_ ?_)
  · grw [excess_inf_le₂, excess_eq_zero₂.2 (inf_le_right (a := A)), add_zero, excessOnPiece]
  · grw [sup_comm B, sup_inf_assoc_of_le _ (Lin.Sub.pow_mono l), excess_sup_le₂, excess_eq_zero₂.2 (le_sup_right (a := C)), zero_add, excessOnPiece]

variable {Y Y' : I → N.Sub Unit}

variable (l Y Y') in
def Fresh : Prop := ∀ R : Set Site, R.Countable → ∀ᶠ i in l, Y' i ≤ Y i ∧ On Rᶜ (Y i) ∧ On Rᶜ (Y' i)

variable (l Y Y' A B) in
def Near : Prop := ∀ ε > 0, ∀ᶠ i in l, excessOnPiece (Y i) (Y' i) A B ≤ ε * exc (Y i) (Y' i)

theorem near_self : Near l A A Y Y' := fun ε p => .of_forall fun i =>
  (excess_eq_zero₂.2 (inf_le_left.trans le_sup_left)).trans_le (mul_nonneg p.le (exc_nonneg ..))

namespace Fresh
variable (f : Fresh l Y Y')
include f

theorem indep (A : N.Sub ι) : ∀ᶠ i in l, Y' i ≤ Y i ∧ Indep A (Y i) ∧ Indep A (Y' i) :=
  let ⟨R, c, o⟩ := exists_on A; (f R c).mono fun _ h => ⟨h.1, ⟨R, o, h.2.1⟩, R, o, h.2.2⟩

theorem le_of_near (h : IsFree 𝒜) (a : 𝒜 A) (b : 𝒜 B) (n : ¬A ≤ B) (k : Near l A B Y Y') : ∀ᶠ i in l, Y i ≤ Y' i := by
  have p := (exc_nonneg A B).lt_of_ne' (by simpa)
  filter_upwards [k _ (half_pos p), f.indep A, f.indep B] with i e ⟨_, _, _⟩ ⟨_, _, _⟩
  rw [excessOnPiece, h.excess_mul_left_of_indep a b (by sites)] at e
  exact excess_eq_zero₂.1 (le_antisymm (by nlinarith) (exc_nonneg ..))

variable (σ τ : PartialFieldEmb F N) (ha : IsFree 𝒜) (hb : IsFree ℬ) (a : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄, F X → 𝒜 (σ X))
  (b : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄, F X → ℬ (τ X))

def nearClass : Class Ω where
  Mem X := F X ∧ Near l (σ X) (τ X) Y Y'
  top := ⟨F.top, by simpa using near_self⟩
  inf := fun {ι _ X X'} ⟨x, h⟩ ⟨x', h'⟩ => ⟨F.inf x x', fun ε p => by
    filter_upwards [h _ (half_pos p), h' _ (half_pos p), f.indep (τ X), f.indep (τ X')] with i e e' d d'
    unfold excessOnPiece at *
    grw [σ.map_inf x x', τ.map_inf x x', hb.sup_inf (b x) (b x') d.2.2 d'.2.2, inf_inf_distrib_right, excess_inf_inf]
    linarith⟩
  map := fun {ι κ _ _ g X} ⟨x, h⟩ => ⟨F.map x, fun ε p => by
    filter_upwards [h ε p, f.indep (σ X)] with i e d
    rw [excessOnPiece, σ.map_map g x, τ.map_map g x, ← ha.map_inf (a x) d.2.1]
    refine le_trans (excess_mono₃ le_rfl ?_) ((excess_map_le₃ g ..).trans e)
    rw [Lin.Sub.map_sup]; exact sup_le_sup_left (map_le_iff.2 (pow_le_comap ..)) _⟩
  comap := fun {ι κ _ _ g X} ⟨x, h⟩ => ⟨F.comap x, fun ε p => by
    filter_upwards [h ε p, f.indep (τ X)] with i e d
    rw [excessOnPiece, σ.map_comap g x, τ.map_comap g x, hb.comap_sup (b x) d.2.2, comap_inf_pow]
    exact le_trans (excess_mono₃ inf_le_left le_rfl) ((excess_comap_le₄ g ..).trans e)⟩

theorem closed : (f.nearClass σ τ ha hb a b).Closed := fun ι _ => closure_subset_iff_isClosed.1 fun X h => by
  have x : F X := closure_minimal (fun _ => And.left) (F.closed ι) h
  refine ⟨x, fun ε p => ?_⟩
  obtain ⟨Z, ⟨z, k⟩, d⟩ := Metric.mem_closure_iff.1 h _ (half_pos p)
  filter_upwards [k _ (half_pos p), f.indep (σ X), f.indep (σ Z), f.indep (τ X), f.indep (τ Z)] with i e ⟨o, _, _⟩ ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨_, _, _⟩
  grw [excessOnPiece_triangle o _ (σ Z), excessOnPiece_triangle o (σ Z) (τ Z) (τ X), e]
  rw [excessOnPiece, excessOnPiece, ha.excess_mul_left_of_indep (a x) (a z) (by sites), hb.excess_mul_left_of_indep (b z) (b x) (by sites), σ.exc_apply_apply x z, τ.exc_apply_apply z x]
  rw [dist_eq_excess_add_excess] at d
  linarith [mul_le_mul_of_nonneg_right d.le (exc_nonneg (Y i) (Y' i))]

end Fresh

def core (𝒞 : Class Ω) (c : 𝒞.Closed) : SubField Ω where
  toClass := ⨅ g, 𝒞.preimage (perm g).toHom
  closed := Class.closed_iInf fun g => c.preimage (perm g)
  perm_mem g X h := Class.iInf_apply.2 fun k => show 𝒞 (perm k (perm g X)) from perm_mul k g X ▸ Class.iInf_apply.1 h (k * g)

theorem core_apply {𝒞 : Class Ω} {c} {X : Ω.Sub ι} : core 𝒞 c X ↔ ∀ g, 𝒞 (perm g X) := Class.iInf_apply

end SteinbergRankThree.CoordinateGeneration.Modules

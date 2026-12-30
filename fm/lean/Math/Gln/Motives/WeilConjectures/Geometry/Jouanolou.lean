import Gln.Motives.WeilConjectures.Classical.Points
import Gln.Motives.WeilConjectures.Cohomology.Axioms

open AlgebraicGeometry CategoryTheory IsLocalization MvPolynomial Sum

universe u
namespace Weil
variable {k : Type u} [CommRing k] {Y : Over (Spec (.of k))} {E : Type u} [Field E] [Algebra k E]
  {d : ℕ} {κ : Type} [Finite κ]

section Overlap
variable {U T : Chart Y d}

variable (U T) in
structure Overlap where
  {n : ℕ}
  u : Fin n → U.A
  s : Fin n → T.A
  one ⦃E : Type u⦄ [Field E] [Algebra k E] {ψ : U.A →ₐ[k] E} {φ} :
    U.π.map ψ = T.π.map φ → ∑ l, ψ (u l) * φ (s l) = 1
  θ l : U.A →ₐ[k] Localization.Away (s l)
  inside l : U.π.map (θ l) = T.π.map (IsScalarTower.toAlgHom ..)

open Limits PrimeSpectrum TensorProduct Algebra.TensorProduct in
theorem nonempty_overlap [IsSeparated Y.hom] : Nonempty (Overlap U T) := by
  obtain ⟨S, hS⟩ :=
    (isClosed_iff_zeroLocus_ideal _).1 (T.π.left ⁻¹ᵁ U.π.left.opensRange).isOpen.isClosed_compl
  let x : Points Y (U.A ⊗[k] T.A) := U.π.map includeLeft
  let y := T.π.map (includeRight (A := U.A))
  obtain ⟨I, hI⟩ :=
    (isClosed_iff_zeroLocus_ideal _).1 (equalizer.ι x y).left.isClosedEmbedding.isClosed_range
  have top : I ⊔ S.map includeRight = ⊤ := by
    rw [← zeroLocus_empty_iff_eq_top, zeroLocus_sup, ← hI]
    by_contra! ⟨_, ⟨q, rfl⟩, outside⟩
    exact hS.ge (S.le_comap_of_map_le outside) ⟨_, congr($(equalizer.condition x y).left q)⟩
  obtain ⟨α, hα, _, mem, one⟩ := Submodule.mem_sup.1 (top.ge (x := 1) trivial)
  obtain ⟨β, rfl⟩ := S.map_includeRight_eq.le mem
  obtain ⟨n, u, s, rfl⟩ := exists_sum_tmul_eq β
  refine ⟨u, (s ·), fun E _ _ ψ φ same ↦ ?_, _,
    fun l ↦ (U.π.exists_map_eq fun q _ ↦ ?_).choose_spec⟩
  ·
    let χ := productMap ψ φ
    obtain ⟨g, hg⟩ := equalizer.lift' (f := x) _ (show x.map χ = y.map χ by simpa [x, y, χ])
    have zero : χ α = 0 := hI.le ⟨_, congr($(hg).left (⊥ : PrimeSpectrum E))⟩ hα
    simpa [zero, χ] using congr(χ $one)
  ·
    by_contra outside
    exact (localization_away_comap_range _ _).le ⟨q, rfl⟩ (hS.le outside (s l).2)

variable (o : Overlap U T) (φ : T.A →ₐ[k] E)

theorem Overlap.map_lift {l} (ne : φ (o.s l) ≠ 0) :
    U.π.map ((Away.liftAlgHom _ ne.isUnit).comp (o.θ l)) = T.π.map φ := by
  rw [← Points.map_map, o.inside, Points.map_map, liftAlgHom_comp]

theorem Overlap.forall_eq_zero : (∀ l, φ (o.s l) = 0) ↔ ∀ ψ, U.π.map ψ ≠ T.π.map φ :=
  ⟨fun zero ψ same ↦ by simpa [zero] using o.one same,
    fun outside l ↦ by_contra (outside _ <| o.map_lift φ ·)⟩

theorem Overlap.extend (e : κ → U.A) (l) : ∃ t : Option κ → T.A,
    ∀ ⦃E : Type u⦄ [Field E] [Algebra k E] (φ : T.A →ₐ[k] E),
      (φ (t none) = 0 ↔ φ (o.s l) = 0) ∧
        ∀ ψ, U.π.map ψ = T.π.map φ → ∀ i, φ (t (some i)) = φ (t none) * ψ (e i) := by
  obtain ⟨n, t, ht⟩ := exists_clear k (o.θ l ∘ (Option.elim · 1 e))
  refine ⟨o.s l • t, fun E _ _ φ ↦ ?_⟩
  obtain zero | ne := eq_or_ne (φ (o.s l)) 0
  · simp [zero]
  simp [ht φ ne, ne, ← o.map_lift φ ne, U.π.map_injective.eq_iff, mul_assoc]

end Overlap

variable (Y d)

structure Model where
  [proper : IsProper Y.hom]
  {N : ℕ}
  U : Fin N → Chart Y d
  cover {E : Type u} [CommRing E] [IsLocalRing E] [Algebra k E] (x : Points Y E) :
    ∃ a ψ, (U a).π.map ψ = x
  overlap a b : Overlap (U a) (U b)

theorem nonempty_model [SmoothOfRelativeDimension d Y.hom] [IsProper Y.hom] :
    Nonempty (Model Y d) :=
  have ⟨_, U, cover⟩ := exists_finite_charts Y d
  ⟨⟨U, cover, fun _ _ ↦ nonempty_overlap.some⟩⟩

namespace Model
variable {Y d} (𝓜 : Model Y d) (a : Fin 𝓜.N)

theorem integral {ω : Type} (z : Point k ω) (x) :
    ∃ a ψ, (∀ v, ψ v ∈ z.O) ∧ (𝓜.U a).π.map ψ = x := by
  let O : Subalgebra k z.E := ⟨z.O.toSubring.toSubsemiring, z.algebraMap_mem⟩
  have : IsLocalRing O := z.O.isLocalRing
  obtain ⟨y, rfl⟩ : ∃ y : Points Y O, y.map O.val = x := by
    have criterion : ValuativeCriterion.Existence Y.hom :=
      (UniversallyClosed.eq_valuativeCriterion.le _ _ _ 𝓜.proper.toUniversallyClosed).1
    obtain ⟨y, restrict, hy⟩ :=
      criterion { R := z.O, commSq := ⟨x.w.trans (Points.map O.val (𝟙 _)).w.symm⟩, .. }
    exact ⟨Over.homMk y hy, Over.OverMorphism.ext restrict⟩
  obtain ⟨a, ψ, rfl⟩ := 𝓜.cover y
  exact ⟨a, O.val.comp ψ, fun v ↦ (ψ v).2, (Points.map_map ..).symm⟩

inductive Name
  | one
  | val (i : Fin 2 ⊕ Fin d)
  | u (b) (l : Fin (𝓜.overlap a b).n)
  | t (b) (l : Fin (𝓜.overlap b a).n) (i : Option (Fin 2 ⊕ Fin d))

instance : Fintype (𝓜.Name a) := derive_fintype% _

open Name

noncomputable def fn : 𝓜.Name a → (𝓜.U a).A
  | one => 1
  | val i => (𝓜.U a).P.val i
  | u b l => (𝓜.overlap a b).u l
  | t b l i => ((𝓜.overlap b a).extend (𝓜.U b).P.val l).choose i

abbrev Index := Σ a, 𝓜.Name a

def Lies (z : 𝓜.Index → E) (x : Points Y E) : Prop := ∑ a, z ⟨a, one⟩ = 1 ∧
  ∀ a, ((∀ φ, (𝓜.U a).π.map φ ≠ x) → z ⟨a, one⟩ = 0) ∧
    ∀ φ, (𝓜.U a).π.map φ = x → ∀ j, z ⟨a, j⟩ = z ⟨a, one⟩ * φ (𝓜.fn a j)

def variety : Set (Point k 𝓜.Index) := {z | ∃ x, 𝓜.Lies z.val x}

def pairs : Set (Point k ((Fin 2 ⊕ Fin d) ⊕ 𝓜.Index)) := {y | ∃ φ : _ →ₐ[k] _,
  φ ∘ (𝓜.U a).P.val = y.val ∘ inl ∧ 𝓜.Lies (y.val ∘ inr) ((𝓜.U a).π.map φ)}

theorem linear : ∃ (κ : Type) (_ : Fintype κ) (c : κ → _) (M : κ → _),
    (zeros fun i ↦ lagrange (c i) (M i)) = 𝓜.pairs a := by
  classical
  choose r multiple using fun b ↦ (𝓜.overlap b a).extend (𝓜.fn b)
  let row : Option (Σ b, Option _) → 𝓜.Index → (𝓜.U a).A
    | none => ∑ b, Pi.single ⟨b, one⟩ 1
    | some ⟨b, none⟩ => Pi.single ⟨b, one⟩ 1 - ∑ l, Pi.single ⟨b, u a l⟩ ((𝓜.overlap b a).s l)
    | some ⟨b, some (l, j)⟩ => Pi.single ⟨b, j⟩ (r b l none) - Pi.single ⟨b, one⟩ (r b l (some j))
  set P := (𝓜.U a).P
  refine ⟨_ ⊕ _, inferInstance, Sum.elim P.relation (Option.elim · (-1) 0),
    Sum.elim 0 (P.σ ∘ row ·), Set.ext fun y ↦ ?_⟩
  rw [mem_zeros, Sum.forall, show (∀ _, _) ↔ ∃ φ : _ →ₐ[k] _, φ ∘ P.val = y.val ∘ inl by
    simpa using P.forall_aeval_relation, ← exists_and_right]
  refine exists_congr fun φ ↦ and_congr_right fun hφ ↦ ?_
  set z := y.val ∘ inr
  trans ∑ b, z ⟨b, one⟩ = 1 ∧ ∀ b, z ⟨b, one⟩ = ∑ l, z ⟨b, u a l⟩ * φ ((𝓜.overlap b a).s l) ∧
    ∀ l j, z ⟨b, j⟩ * φ (r b l none) = z ⟨b, one⟩ * φ (r b l (some j))
  · simp [z, row, ← hφ, Option.forall, Sigma.forall, Pi.single_apply, apply_ite φ, Finset.mul_sum,
      mul_sub, neg_add_eq_sub, sub_eq_zero, Finset.sum_comm (γ := 𝓜.Index), -Finset.sum_boole]
  refine and_congr_right' (forall_congr' fun b ↦ ?_)
  have zero := (𝓜.overlap b a).forall_eq_zero φ
  by_cases! outside : ∀ ψ, (𝓜.U b).π.map ψ ≠ (𝓜.U a).π.map φ
  ·
    simp +contextual [outside, multiple, zero.2 outside]
  obtain ⟨ψ, same⟩ := outside
  refine ⟨fun ⟨_, rows⟩ ↦ ?_, fun ⟨_, lies⟩ ↦ ⟨?_, fun l j ↦ ?_⟩⟩
  ·
    obtain ⟨l, ne⟩ : ∃ l, φ (r b l none) ≠ 0 := by grind
    grind
  ·
    simp [lies ψ same (u ..), fn, mul_assoc, ← Finset.mul_sum, Overlap.one _ same]
  ·
    rw [lies ψ same j, (multiple b l φ).2 ψ same, mul_right_comm, mul_assoc]

theorem slice : ∃ b, ∀ ⦃E : Type u⦄ [Field E] [Algebra k E] (φ : _ →ₐ[k] E),
    𝓜.Lies (φ ∘ b) ((𝓜.U a).π.map φ) := by
  refine ⟨fun j ↦ if e : j.1 = a then 𝓜.fn a (e ▸ j.2) else 0,
    fun E _ _ φ ↦ ⟨by simp [apply_dite φ, fn], fun b ↦ ?_⟩⟩
  obtain rfl | ne := eq_or_ne b a
  · simp [fn, (Points.map_injective _).eq_iff]
  · simp [ne]

variable {𝓜} {z : 𝓜.Index → E} {x x' : Points Y E}

theorem Lies.ratio (hx : 𝓜.Lies z x) (ne : z ⟨a, one⟩ ≠ 0) : ∃ φ, (𝓜.U a).π.map φ = x ∧
    φ ∘ (𝓜.U a).P.val = fun i ↦ z ⟨a, val i⟩ / z ⟨a, one⟩ := by
  obtain ⟨φ, hφ⟩ : ∃ φ, (𝓜.U a).π.map φ = x := by grind [hx.2 a]
  exact ⟨φ, hφ, funext <| by simp [(hx.2 a).2 φ hφ (val _), ne, fn]⟩

theorem Lies.unique (hx : 𝓜.Lies z x) (hx' : 𝓜.Lies z x') : x = x' := by
  obtain ⟨a, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hx.1.trans_ne one_ne_zero)
  grind [hx.ratio a ne, hx'.ratio a ne, (𝓜.U a).P.comp_val_injective.eq_iff]

variable (𝓜)

theorem exists_equations : ∃ (ι : Type) (_ : Fintype ι) (f : ι → _), zeros f = 𝓜.variety := by
  choose κ _ c M linear using 𝓜.linear
  let s b : MvPolynomial 𝓜.Index k := X ⟨b, one⟩
  let ι b := algebraMap (MvPolynomial 𝓜.Index k) (Localization.Away (s b)) ∘ X
  choose n q hq using fun b ↦ exists_clear k fun i ↦
    aeval (Sum.elim (ι b ⟨b, val ·⟩ /ₚ (Away.algebraMap_isUnit (s b)).unit) (ι b))
      (lagrange (c b i) (M b i))
  refine ⟨_, inferInstance, (Option.elim · (∑ b, s b - 1) (Sigma.uncurry fun b ↦ s b • q b)),
    Set.ext fun z ↦ ?_⟩
  trans ∑ b, z.val ⟨b, one⟩ = 1 ∧ ∀ b, z.val ⟨b, one⟩ ≠ 0 → { z with
    val := Sum.elim (fun i ↦ z.val ⟨b, val i⟩ / z.val ⟨b, one⟩) z.val } ∈ 𝓜.pairs b
  ·
    simp +contextual [s, ι, Option.forall, Sigma.forall, Sigma.uncurry, sub_eq_zero, hq, ← linear,
      or_iff_not_imp_left, forall_comm (β := ¬_), ↓comp_aeval_apply, divp, div_eq_mul_inv,
      Function.comp_def]
  refine ⟨fun ⟨sum, below⟩ ↦ ?_, fun ⟨x, lies⟩ ↦ ⟨lies.1, fun b ne ↦ ?_⟩⟩
  ·
    obtain ⟨b, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (sum.trans_ne one_ne_zero)
    exact ⟨_, (below b ne).choose_spec.2⟩
  ·
    obtain ⟨φ, rfl, hφ⟩ := lies.ratio b ne
    exact ⟨φ, hφ, lies⟩

noncomputable def frame (i) (r : Σ b, Fin (𝓜.overlap a b).n) :=
  (X ⟨r.1, one⟩ * X ⟨r.1, t a r.2 i⟩ : MvPolynomial 𝓜.Index k)

variable {𝓜}

theorem mem_zeros_frame (z : Point k _) {x} (hz : 𝓜.Lies z.val x) :
    z ∈ zeros (𝓜.frame a none) ↔ ∀ ψ, (𝓜.U a).π.map ψ ≠ x := by
  have each b (ne : z.val ⟨b, one⟩ ≠ 0) :
      (∀ l, z.val ⟨b, t a l none⟩ = 0) ↔ ∀ ψ, (𝓜.U a).π.map ψ ≠ x := by
    obtain ⟨φ, rfl, -⟩ := hz.ratio b ne
    simp [(hz.2 b).2 φ rfl (t ..), ne, fn, (Overlap.extend ..).choose_spec, Overlap.forall_eq_zero]
  obtain ⟨b, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hz.1.trans_ne one_ne_zero)
  trans ∀ b l, z.val ⟨b, one⟩ = 0 ∨ z.val ⟨b, t a l none⟩ = 0
  · simp [frame, Sigma.forall]
  · grind

theorem val_eq (y : Point k (_ ⊕ _)) {ψ} (lies : 𝓜.Lies (y.val ∘ inl) ((𝓜.U a).π.map ψ))
    (first : y ∈ zeros ![lagrange (-1) (𝓜.frame a none)]) :
    ψ ∘ (𝓜.U a).P.val = aeval y.val ∘ lagrange 0 ∘ 𝓜.frame a ∘ some := by
  have multiple r i : aeval (y.val ∘ inl) (𝓜.frame a (some i) r) =
      aeval (y.val ∘ inl) (𝓜.frame a none r) * ψ ((𝓜.U a).P.val i) := by
    have spec := ((𝓜.overlap a r.1).extend (𝓜.U a).P.val r.2).choose_spec (E := y.E)
    grind [lies.2 r.1, fn, frame, aeval_X]
  replace first : ∑ r, y.val (inr r) * aeval (y.val ∘ inl) (𝓜.frame a none r) = 1 := by
    simpa [neg_add_eq_sub, sub_eq_zero] using first
  simp [_root_.funext_iff, multiple, ← mul_assoc, ← Finset.sum_mul, first]

end Model
end Weil

import Gln.Motives.WeilConjectures.CompactSupport.DefinableSets

open Finset Function MvPolynomial Sum

universe u
namespace Weil.Rules
open Point Weil.System Classical
variable {k : Type u} [CommRing k] {σ ω ι G : Type} [Fintype σ] [Fintype ω] [Fintype ι]
  [CommGroup G] {δ 𝕃 : G} (𝓗 : Rules k δ 𝕃) (a : Line) (f : MvPolynomial σ k)
  (S : Set (Point k σ)) [System S] (c : ι → MvPolynomial σ k) (M : ι → ω → MvPolynomial σ k)

attribute [local simp] proj comp_def aeval_rename lagrange Set.ext_iff Bijective Injective
  Surjective ValuationSubring.mem_nonunits_iff Set.subset_def neg_add_eq_sub sub_eq_zero

theorem homotopy :
    𝓗.Hc (f.rename inl) (times S disc ∩ zeros (lagrange 0 ∘ M)) = 𝓗.Hc f S := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih => simpa [Line.null, e.surjective.forall] using ih (M ∘ e)
  | h_empty =>
    simpa [Line.null] using 𝓗.Hc_lagrange 𝔻 f S 0
  | h_option ih =>
    rw [← ih (M ∘ some), eq_comm, (𝓗.localisation 𝔸 _ _ (lagrange 0 (M none))).eq_right]
    ·
      congr 1
      simp [Option.forall]
      tauto
    have T : System (atOne S) := inferInstance
    let U := (T.comap (Sum.map inl id) (.range (inl ∘ inr))).inter
      (one 𝔸 (rename inl ∘ lagrange 0 ∘ M) (· ≠ none))
    rw [𝓗.Hc_eq U, SystemCohomology,
      𝓗.euler (Sum.elim (Sum.elim (Sum.elim 0 1) 0) (Sum.elim 0 (-1))), smul_zero]
    ·
      simp [U, mul_sum, sum_sigma']
      exact .add ((isWeightedHomogeneous_X ..).mul (.rename_zero _)) <| .add
        (.sum _ _ _ fun _ _ ↦ (isWeightedHomogeneous_X ..).mul (.rename_zero _))
        (.sum _ _ _ fun _ _ ↦ (isWeightedHomogeneous_X ..).mul <|
          (isWeightedHomogeneous_X ..).mul (.rename_zero _))
    ·
      intro I a mem
      simp [Box.mem_def] at mem
      have signs : (∀ w, 0 ≤ a (inl (inl (inr w)))) ∧ ∀ i, a (inr (inr i)) ≤ 0 := by grind [level]
      have negative : a (inr (inr none)) < 0 := by grind [level]
      exact (sum_pos' (by simpa) ⟨inr (inr none), by simpa⟩).ne'
    ·
      simp [Option.forall]
      tauto

theorem fourier (u : ω → MvPolynomial σ k) :
    𝓗.Hc (lagrange f u) (times S a.space ∩ zeros fun i ↦ lagrange (c i) (M i)) =
      (a.pick 𝕃 1 ^ Fintype.card ω / 𝕃 ^ Fintype.card ι) •
        𝓗.Hc (lagrange f c) (times S 𝔸.space ∩ a.null fun w ↦ lagrange (u w) (M · w)) := by
  rw [div_eq_inv_mul, mul_smul, eq_inv_smul_iff, ← 𝓗.Hc_lagrange, ← 𝓗.Hc_lagrange 𝔸,
    ← 𝓗.rename_eq _ _ (Sum.elim (Sum.map inl id) (inl ∘ inr))]
  congr 1
  ·
    simp [mul_add, mul_sum, sum_add_distrib, sum_comm (γ := ι), mul_left_comm]
    ring
  ·
    simp

theorem _root_.Valuation.map_dotProduct_lt {R Γ} [CommRing R] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation R Γ) {z h : ω → R} {γ} (pos : 0 < γ) (le : ∀ w, v (z w) ≤ γ)
    (lt : ∀ w, v (h w) < 1) : v (z ⬝ᵥ h) < γ :=
  v.map_sum_lt' pos fun w _ ↦ by grw [map_mul, le, lt, mul_one]

theorem fibres : let Z (c : ι → _) := times S a.space ∩ zeros fun i ↦ lagrange (c i) (M i)
    (solve : ∀ x ∈ S, ∃ z, { x with val := Sum.elim x.val z } ∈ Z c) →
    (bounded : Z 0 ⊆ times S disc) → 𝓗.Hc (f.rename inl) (Z c) = 𝓗.Hc f S := by
  intro Z solve bounded
  have cone : times S disc ∩ zeros (lagrange 0 ∘ M) = Z 0 := subset_antisymm
    (by cases a <;> simp +contextual [Z]) (Set.subset_inter bounded Set.inter_subset_right)
  rw [← 𝓗.homotopy f S M, cone, show f.rename inl = lagrange f (0 : ω → _) by simp, 𝓗.fourier,
    𝓗.fourier, 𝓗.small]
  rintro y ⟨⟨hy, -⟩, null⟩
  obtain ⟨z, ⟨-, mem⟩, eq⟩ := solve _ hy
  calc _ = y.O.valuation (z ⬝ᵥ fun w ↦ aeval y.val (lagrange 0 (M · w))) := by
        simp_all [add_eq_zero_iff_eq_neg, mul_sum, sum_comm (γ := ι), mul_left_comm, dotProduct]
    _ < 1 := y.O.nonunits_le_nonunits.2 (by cases a <;> simp)
        ((a.ring y).valuation.map_dotProduct_lt one_pos (by simpa using! mem) null)

attribute [local simp] Pi.single_apply in
theorem isomorphism {g} {S' : Set (Point k ω)} [System S'] (b : ω → MvPolynomial σ k)
    (b' : σ → MvPolynomial ω k) (hb : ∀ x ∈ S, let y := aeval x.val ∘ b
      { x with val := y } ∈ S' ∧ ∀ v, x.val v = aeval y (b' v))
    (hb' : ∀ y ∈ S', let x := aeval y.val ∘ b'
      { y with val := x } ∈ S ∧ ∀ w, y.val w = aeval x (b w)) :
    𝓗.Hc g S' = 𝓗.Hc (aeval b g) S := by
  have graph {σ ω} [Fintype σ] [Fintype ω] f S [System S] (b : ω → MvPolynomial σ k) :
      𝓗.Hc (f.rename inl) (times S 𝔸.space ∩ zeros fun w ↦ lagrange (-b w) (Pi.single w 1)) =
        𝓗.Hc f S :=
    𝓗.fibres 𝔸 f S _ _ (fun x _ ↦ ⟨aeval x.val ∘ b, by simpa⟩) (by simp +contextual)
  rw [← graph _ S b, ← graph g S' b', ← 𝓗.rename_eq _ _ Sum.swap]
  refine .trans (congrArg (𝓗.Hc _ ·) ?_) (𝓗.small ?_)
  ·
    ext x
    constructor
    · simpa using! fun hy eq ↦ by simpa [← eq] using hb' _ hy
    · simpa using! fun hx eq ↦ by simpa [← eq] using hb _ hx
  ·
    simp +contextual [aeval_bind₁]

theorem rabinowitsch (h : ω → MvPolynomial σ k) (integral : S ⊆ a.space) :
    let t := a.pick 𝕃 1
    let rest R := (t / t ^ Fintype.card ω) • 𝓗.Hc 0 (times R a.space ∩ zeros ![lagrange (-1) h])
    Triangle (a.pick δ δ⁻¹) (rest S) (𝓗.Hc 0 S) (𝓗.Hc 0 (S ∩ a.null h)) := by
  intro t rest
  let y : MvPolynomial (σ ⊕ Fin 1) k := 𝓉
  let H D := (t / 𝕃) • 𝓗.Hc (-y) D
  let dual R := times R 𝔸.space ∩ a.null fun w ↦ y * rename inl (h w)
  let b R := dual R ∩ (a.null ![y])ᶜ
  have cut (R) [System R] (sub : R ⊆ S) :
      Triangle (a.pick δ δ⁻¹) (rest R) (𝓗.Hc 0 R) ((a.pick δ δ⁻¹)⁻¹ • H (b R)) := by
    have whole : rest R = H (dual R) := by
      simpa [smul_smul, t, rest, dual, Matrix.cons_fin_one] using!
        congr((t / t ^ Fintype.card ω) • $(𝓗.fourier a 0 R ![-1] ![h] 0))
    have part : dual R ∩ a.null ![y] = times R 𝔸.space ∩ a.null ![y] := by
      simpa [dual, Line.null] using fun x hy hx _ ↦
        mul_lt_of_lt_of_le_one hy (by simpa using a.aeval_mem (integral (sub hx)) _)
    have null : 𝓗.Hc 0 R = H (dual R ∩ a.null ![y]) := by
      rw [part]
      convert 𝓗.fourier a 0 R ![-1] ![![1]] 0 using 1
      ·
        rw [𝓗.isomorphism R (Sum.elim X 1) (X ∘ inl)] <;>
          simp +contextual [Line.space]
      · simp [H, y, t, Matrix.cons_fin_one]
    simpa [whole, null] using ((𝓗.localisation a _ (dual R) y).smul _).symm.rotate.symm
  let U := S ∩ a.null h
  have zero : rest U = 0 := smul_eq_zero_of_right _ <| 𝓗.Hc_empty
    fun x ⟨⟨⟨_, small⟩, mem⟩, eq⟩ ↦
      ((a.ring x).valuation.map_dotProduct_lt one_pos (by simpa using! mem) small).ne <| by
        simp_all [dotProduct]
  have same : b S = b U := by
    simpa [b, dual, U, Line.null] using fun x hy small _ w ↦
      (le_mul_of_one_le_left' hy).trans_lt (small w)
  rw [(cut U Set.inter_subset_left).eq_right zero, ← same]
  exact cut S subset_rfl

attribute [local simp] Fin.forall_fin_succ Fin.exists_fin_succ Fin.sum_univ_succ _root_.funext_iff

theorem Hc_sum {n} (p : Fin (n + 1) → MvPolynomial σ k) :
    𝓗.Hc (∑ j, p j) .univ = 𝓗.SystemCohomology (one 𝔸 (1 - X ∘ inr)) (lagrange 0 p) := by
  let t j : MvPolynomial (σ ⊕ Fin (n + 1)) k := X (inr j)
  let g := lagrange (p 0) fun _ : Fin n ↦ 1
  let h (j : Fin n) := (p j.succ).rename inl - X (inr j)
  let eqs := Fin.cons 1 (fun _ ↦ t 0) - t
  calc _ = 𝓗.Hc g (zeros h) := by
        rw [𝓗.isomorphism 𝔸.space (Sum.elim X (p ∘ .succ)) (X ∘ inl)] <;>
          simp +contextual [g, h, bind₁_rename]
    _ = _ • 𝓗.forms 𝔸.box (pinned g h) := 𝓗.Hc_null 𝔸 g h
    _ = 𝓗.SystemCohomology (one 𝔸 eqs) (lagrange 0 p) := by
        apply 𝓗.forms_rename <| Sum.elim
          (Sum.elim (inl ∘ inl ∘ inl) (Fin.cons (inl (inr 0)) (inr ∘ inr)))
          (Fin.cons (inr (inl 0)) (inl ∘ inl ∘ inr))
        ·
          simp [mul_div]
          group
        ·
          simp
        ·
          simp +zetaDelta [mul_sub, mul_add, mul_sum]
          grind
    _ = _ := 𝓗.systemCohomology_congr <| by
        simp [eqs, t]
        grind

theorem thom_sebastiani (n : ℕ) : 𝓗.Hc (∑ j : Fin (n + 1), f.rename (j, ·)) .univ =
    (δ ^ (Nat.card σ + 2) / 𝕃) ^ (n + 1) •
      𝓗.forms 𝔸.box (∑ j : Fin (n + 1), (pinned f ![]).rename (j, ·)) := by
  rw [𝓗.Hc_sum]
  apply 𝓗.forms_rename fun (j, v) ↦ v.map (Sum.map (j, ·) fun _ ↦ j) fun _ ↦ j
  ·
    simp [mul_div, div_pow]
    group
  ·
    simp
  ·
    simp [sum_add_distrib]

end Weil.Rules

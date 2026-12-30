import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.SeparatedEigenvalues.Minor
import Gln.Motives.AbelianVarieties.Weights.SatoTate.ZariskiClosureKernel

noncomputable section
namespace ShtukaTheory.Abelian.Reference.Separated
open Filter Topology MeasureTheory Weights.SatoTate
open AbelianMotives.Polar (ev continuous_ev substitute ev_substitute exists_polar)
open scoped Pointwise

def Irred {Γ ι L : Type} [Field L] (x : Γ → ι → L) : Prop := ∀ P Q : MvPolynomial ι L,
  (∀ σ, (P * Q).eval (x σ) = 0) → (∀ σ, P.eval (x σ) = 0) ∨ ∀ σ, Q.eval (x σ) = 0

theorem irred_of_connected {Γ ι k L : Type} [TopologicalSpace Γ] [NormedField k] [Field L] (j : k →+* L) {x : Γ → ι → k}
    (cont : Continuous x) (h : ∀ (P : MvPolynomial ι k) (U : Set Γ), IsOpen U → U.Nonempty →
      (∀ σ ∈ U, P.eval (x σ) = 0) → ∀ σ, P.eval (x σ) = 0) : Irred fun σ i => j (x σ i) := by
  let _ := j.toAlgebra
  have down (P : MvPolynomial ι L) (φ : Module.Dual k L) :
      ∃ P' : MvPolynomial ι k, ∀ y : ι → k, P'.eval y = φ (P.eval fun i => j (y i)) := by
    induction P using MvPolynomial.induction_on with
    | C a => exact ⟨.C (φ a), by simp⟩
    | add P Q a b => exact ⟨a.choose + b.choose, fun y => by simp only [map_add, a.choose_spec, b.choose_spec]⟩
    | mul_X P i a =>
      obtain ⟨P', a⟩ := a
      refine ⟨.X i * P', fun y => ?_⟩
      simp only [mul_comm P, map_mul, MvPolynomial.eval_X, a]
      exact (φ.map_smul _ _).symm
  refine fun P Q hPQ => or_iff_not_imp_left.2 fun n τ => (Module.forall_dual_apply_eq_zero_iff k _).1 fun ψ => ?_
  obtain ⟨σ, n⟩ := not_forall.1 n
  obtain ⟨φ, n⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff k _).1 n)
  obtain ⟨P', hP⟩ := down P φ
  obtain ⟨Q', hQ⟩ := down Q ψ
  refine (hQ _).symm.trans (h Q' {σ | P'.eval (x σ) ≠ 0} (isOpen_ne_fun (P'.continuous_eval.comp cont) continuous_const)
    ⟨σ, (hP _).trans_ne n⟩ (fun σ hσ => ?_) τ)
  rw [hQ, (mul_eq_zero.1 ((map_mul _ _ _).symm.trans (hPQ σ))).resolve_left fun z => hσ (by rw [hP, z, map_zero]), map_zero]

theorem Irred.exists_forall {Γ ι L α : Type} [Nonempty Γ] [Field L] {x : Γ → ι → L} (h : Irred x) (P : α → MvPolynomial ι L)
    (t : Finset α) (ht : ∀ σ, (∏ a ∈ t, P a).eval (x σ) = 0) : ∃ a, ∀ σ, (P a).eval (x σ) = 0 := by
  induction t using Finset.cons_induction with
  | empty => simp at ht
  | cons a t _ ih =>
    rw [Finset.prod_cons] at ht
    exact (h _ _ ht).elim (⟨a, ·⟩) ih

variable {n : Type} [Fintype n] [DecidableEq n] {H : Subgroup (GL n ℂ)} [CompactSpace H] {r : ℕ} (e : Fin r → n × n)

open Polynomial in
theorem apart_of_minor (h : H) (ne : minor e h.1.1 ≠ 0) : Apart r 0 h.1.1.charpoly := by
  obtain ⟨x, -, hx⟩ := conj_polar (G := ⊤) (fun g _ => (exists_polar g).imp fun P h => ⟨h.1, fun _ => trivial, h.2⟩)
    isClosed_univ (isCompact_iff_compactSpace.2 ‹_›) le_top
  let s := h.1.1.charpoly.roots.toFinset
  have mem {z} : z ∈ s ↔ h.1.1.charpoly.IsRoot z := Multiset.mem_toFinset.trans (mem_roots (Matrix.charpoly_monic _).ne_zero)
  have zero := aeval_unitary (hx h h.2) (q := ∏ z ∈ s, (X - C z)) fun z hz => by
    rw [Units.val_mul, Matrix.charpoly_mul_comm, ← Units.val_mul, inv_mul_cancel_left] at hz
    exact (isRoot_prod _ _ _).2 ⟨z, mem.2 hz, by simp⟩
  let f := MulSemiringAction.toAlgEquiv ℂ (Matrix n n ℂ) (ConjAct.toConjAct x)
  have le := le_natDegree e ne (monic_prod_X_sub_C (fun z => z) s).ne_zero
    ((map_eq_zero_iff f f.injective).1 ((aeval_algHom_apply f _ _).symm.trans zero))
  rw [natDegree_finsetProd_X_sub_C_eq_card] at le
  obtain ⟨y, hy⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin r) (s := s) (by simpa using le)
  exact ⟨y, fun i => mem.1 (hy ⟨i, rfl⟩), fun i k ne => norm_sub_pos_iff.2 (y.injective.ne ne)⟩

variable [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure]

theorem exists_cover (p : Reg n) (pos : μ {h | ev h.1 p = 0} ≠ 0) : ∃ t : Finset H, ∀ h : H, ∃ a ∈ t, ev (a * h).1 p = 0 := by
  let Z (I : Ideal (Reg n)) : Set H := {h | I ≤ RingHom.ker (ev h.1)}
  obtain ⟨I, ⟨hp, pos⟩, max⟩ := set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherianRing (Reg n))
    {I | p ∈ I ∧ μ (Z I) ≠ 0} ⟨Ideal.span {p}, Ideal.mem_span_singleton_self p, by
      simpa only [Z, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker] using pos⟩
  have cl : IsClosed (Z I) := by
    convert isClosed_biInter (s := (I : Set (Reg n))) fun q _ =>
      isClosed_eq ((continuous_ev q).comp (continuous_subtype_val (p := (· ∈ H)))) (continuous_const (y := 0))
    ext h
    exact (Set.mem_iInter₂ (s := fun q (_ : q ∈ (I : Set (Reg n))) => {h : H | ev h.1 q = 0})).symm
  obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero pos
  have near : ∀ᶠ g : H in 𝓝 1, ev (g * y).1 p = 0 := by
    filter_upwards [eventually_nhds_one_measure_smul_sdiff_lt (G := H) (μ := μ) cl.isCompact cl pos] with g hg
    let q := substitute g.1 1 p
    have hq (h : H) : ev h.1 q = ev (g * h).1 p := by rw [ev_substitute, mul_one]; rfl
    refine (hq y).symm.trans (hy (by_contra fun n => max (I ⊔ Ideal.span {q}) ⟨Ideal.mem_sup_left hp, fun z => ?_⟩
      (left_lt_sup.2 (mt (Ideal.span_singleton_le_iff_mem _).1 n))))
    refine hg.not_ge ?_
    rw [← measure_sdiff_null (s := Z I) z, ← measure_smul μ g]
    refine measure_mono ?_
    rintro _ ⟨h, hh, rfl⟩
    exact ⟨⟨h, hh.1, rfl⟩, fun m => hh.2 (sup_le (c := RingHom.ker (ev h.1)) hh.1
      ((Ideal.span_singleton_le_iff_mem _).2 ((hq h).trans (m hp))))⟩
  rw [← eventually_map (m := (· * y)) (P := fun h : H => ev h.1 p = 0), map_mul_right_nhds_one] at near
  obtain ⟨t, ht⟩ := compact_covered_by_mul_left_translates isCompact_univ ⟨y, mem_interior_iff_mem_nhds.2 near⟩
  exact ⟨t, fun h => let ⟨a, ha, m⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ h)); ⟨a, ha, m⟩⟩

attribute [local irreducible] minor in
theorem ae_apart {Γ : Type} [Group Γ] {π : Γ →* Matrix n n ℂ} {c : Γ →* ℂ} (irr : Irred fun σ (i : n × n) => π σ i.1 i.2)
    (le : ∀ h ∈ H, ∀ P : MvPolynomial (Option (n × n)) ℂ, (∀ σ, P.eval (coords (π σ) (c σ)) = 0) → P.eval (coords h.1 1) = 0)
    (dense : rescaled π c 1 ≤ zariskiClosureSubgroup H) {σ : Γ} (ne : minor e (π σ) ≠ 0) : ∀ᵐ h ∂μ, Apart r 0 h.1.1.charpoly := by
  choose p hp using exists_poly (R := ℂ) e (Sum.inl (β := n × n))
  replace hp (a) (g : GL n ℂ) : ev g (p a) = minor e (a * g.1) := hp a (AbelianMotives.Polar.point g)
  have up (t : Finset H) (ht : ∀ h : H, ∃ a ∈ t, minor e (a.1.1 * h.1.1) = 0) (σ) : ∃ a ∈ t, minor e (a.1.1 * π σ) = 0 := by
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (c σ) two_pos
    obtain ⟨g, hg⟩ := exists_rescale π 1 σ (root_ne_zero hs)
    have := dense ⟨σ, s, hs, hg⟩ (∏ a ∈ t, p a.1.1)
    simp only [map_prod, Finset.prod_eq_zero_iff, hp] at this
    obtain ⟨a, ha, z⟩ := this fun h hh => ht ⟨h, hh⟩
    exact ⟨a, ha, by rw [hg, Matrix.mul_smul, minor_smul, z, mul_zero]⟩
  suffices z : μ {h | ev h.1 (p 1) = 0} = 0 from
    (measure_eq_zero_iff_ae_notMem.1 z).mono fun h hh => apart_of_minor e h (by simpa [hp] using hh)
  by_contra pos
  obtain ⟨t, ht⟩ := exists_cover μ _ pos
  simp only [hp, one_mul] at ht
  choose P hP using exists_poly (R := ℂ) e id
  obtain ⟨a, ha⟩ := irr.exists_forall (fun a : H => P a.1.1) t fun σ => by
    simp only [map_prod, Finset.prod_eq_zero_iff, hP]
    exact up t ht σ
  obtain ⟨Q, hQ⟩ := exists_poly e some a.1.1
  have all (h : H) : minor e (a * h).1.1 = 0 :=
    (hQ (coords h.1.1 1)).symm.trans (le h h.2 Q fun σ => by have := ha σ; rw [hP] at this; rw [hQ]; exact this)
  exact ne (by simpa using up {1} (fun h => by simpa using all (a⁻¹ * h)) σ)

end ShtukaTheory.Abelian.Reference.Separated

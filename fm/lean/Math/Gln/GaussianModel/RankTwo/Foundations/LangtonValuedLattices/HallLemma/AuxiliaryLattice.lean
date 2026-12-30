import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Packing
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Monoid
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.LatticeBasis

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField.Hall

variable {K : Lin} [Tensor K] [ValuedField K] {ι μ : Type} [Finite ι] [Finite μ] {I Z : K.Mod Unit} {Y : K.Mod ι} {S U : Set Site}

theorem Hall.product_pow (a : Apart I Y := by sites) : Y ⊡ I.pow μ = (I • Y).left μ := by
  classical
  have := Fintype.ofFinite μ
  ext x
  have key (s : Finset μ) : (x ∈ Y ⊡ s.inf fun k => I.comap (.pull fun _ => k)) ↔ x ∈ (sub (span Y)).left μ ∧ ∀ k ∈ s, (fun i => x (i, k)) ∈ I • Y := by
    induction s using Finset.induction with
    | empty => simp
    | insert k s _ ih =>
      rw [Finset.inf_insert, product_inf, mem_inf, ih, product_comap _]
      simp [smul_eq_product']; tauto
  rw [show I.pow μ = Finset.univ.inf fun k => I.comap (.pull fun _ => k) by ext; simp [mem_pow], key]
  simpa using fun h k => smul_le_span I Y (h k)

structure Spectator (Z : K.Mod Unit) (S U : Set Site) where
  down {ι : Type} [Finite ι] : K.Mod ι → K.Mod ι
  mono {ι : Type} [Finite ι] {X Y : K.Mod ι} : X ≤ Y → down X ≤ down Y
  within {ι : Type} [Finite ι] {X Y : K.Mod ι} : X ≲ Y → down X ≲ down Y
  off {ι : Type} [Finite ι] {X : K.Mod ι} {R} : R ⊆ S → Lies Rᶜ X → Lies Rᶜ (down X)
  cancel {ι : Type} [Finite ι] {Y : K.Mod ι} : Lies S Y → down (Z • Y) = Y
  down_smul {ι : Type} [Finite ι] {X : K.Mod ι} {I : K.Mod Unit} : Lies S I → Apart I X → down (I • X) = I • down X
  len_down {ι : Type} [Finite ι] {X Y : K.Mod ι} : Lies U X → Lies U Y → X ≤ (sub (span Z)).pow ι → X ≲ Y → rk (span Z) * len (down X) (down Y) = len X Y

theorem nonempty_spectator (n : Z ≠ ⊥) (cS : S.Countable) (cU : U.Countable) (z : Lies Sᶜ Z := by sites) (w : Z ≲ ball 0 := by within) :
    Nonempty (Spectator Z S U) := by
  have d : 0 < rk (span Z) := (rk_nonneg _).lt_of_ne' (by rwa [Ne, rk_eq_zero, span_eq_bot])
  obtain ⟨n, l⟩ := exists_nat_ge (1 / rk (span Z))
  have pos : (0 : ℝ) < n := l.trans_lt' (by positivity)
  obtain ⟨T, t, cT, o⟩ := Lies.exists_countable z
  obtain ⟨Q, -, q, r⟩ := (const_isRich (K := K)).ample.exists_rk (t := (n * rk (span Z))⁻¹) (cS.union (cU.union cT)) (by positivity)
    (inv_le_one_of_one_le₀ ((div_le_iff₀ d).1 l))
  have v : (Z ⊓ sub Q).pow (Fin n) ≲ ball 0 := by within
  obtain ⟨b, off⟩ := exists_basis_off (E := (⊤ : K.Sub Unit)) (M := (Z ⊓ sub Q).pow (Fin n)) (A := S)
    (by rw [freeRk_eq _ v, Lax.map_pow, rk_pow, Hom.map_inf, span_sub, Indep.rk_inf (by sites), r]; simp; field_simp) cS (by sites) (by sites)
  have i := b.iso.symm
  have im := b.image
  rw [← relPreimage_relSymm, ← Hom.map_relSymm] at im
  rw [core_eq_bot v, Lax.map_pow, Hom.map_inf, span_sub] at i
  apply Class.relSymm at off
  generalize b.rel.relSymm = Φ at i im off
  have p : IsPacking Φ := ⟨⟨_, i.source⟩, i.target,
    rk_eq_zero.1 (by have := rk_map_fst_add Φ; rw [i.slack, rk_bot] at this; linarith [rk_exact .fst Φ]),
    rk_eq_zero.1 (by have := rk_map_snd_add Φ; rw [i.kernel, rk_bot] at this; linarith [rk_exact .snd Φ])⟩
  have := p.nonempty
  have base : packBase Φ = span Z ⊓ Q := by ext; rw [packBase, i.source]; simp [mem_pow]
  refine ⟨fun X => packed Φ (X.left _), fun l => packed_mono (left_mono l), fun w => packed_within w.left, fun _ _ => lies_packed (by sites) (by sites),
    fun {ι _ Y} y => ?_, fun {ι _ X I} o a => ?_, fun {ι _ X Y} x y l w => ?_⟩
  · refine .trans ?_ (packed_product (Γ := (ball 0).comap .snd ⊓ sub Φ) p inf_le_right
      (by rw [inf_comm, Lin.Sub.map_inf_comap, ← Hom.map_map, p.target]; simp))
    rw [← relPreimage, im, product_pow, inf_sub_smul, packed, ← ((p.hom sub).along ι).pack_inf_base, ← Hom.map_packBase, base]
    have := smul_le_span_pow Z Y
    congr 1; ext; simp only [SetLike.le_def, mem_inf, mem_left, mem_pow, Hom.map_inf, Prod.forall] at this ⊢
    exact ⟨fun h k => ⟨h.1 k, fun i => (h.2 i k).2⟩, fun h => ⟨fun k => (h k).1, fun i k => ⟨this (h k).1 i, (h k).2 i⟩⟩⟩
  · have e : pack (packAlong ι Φ) ((span I).pow _) = (span I).pow ι := (p.along ι).pack_pow (On.indep_compl (Lies.span o) (Class.packAlong _ off)).symm
    rw [packed_eq (X.left _), smul_relImage (by sites) (by sites [Class.packAlong (κ := ι) _ off]), ← packed_eq, ← smul_left_eq, left_eq_inf]
    exact (packed_mono (smul_le_span_pow _ _)).trans (by simpa [packed] using congr(sub $e).le)
  · have : X.left (Fin n) ⊓ (sub (packBase Φ)).pow _ = (X ⊓ (sub Q).pow ι).left _ := by
      ext; simp only [base, SetLike.le_def, mem_inf, mem_left, mem_pow, Hom.map_inf, Prod.forall] at l ⊢
      exact ⟨fun h k => ⟨h.1 k, fun i => (h.2 i k).2⟩, fun h => ⟨fun k => (h k).1, fun i k => ⟨l (h k).1 i, (h k).2 i⟩⟩⟩
    rw [len_packed' p _ _ w.left, this, len_left .., len_inf_pow .., r, Nat.card_fin]; field_simp

end RankTwoForms.ValuedField

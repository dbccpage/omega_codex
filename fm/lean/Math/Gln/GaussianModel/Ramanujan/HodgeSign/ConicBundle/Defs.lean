import Gln.GaussianModel.Ramanujan.HodgeSign.ConicBundle.Ring
import Gln.GaussianModel.Ramanujan.Variety.Constructions

namespace RamanujanBound.Sign

open MvPolynomial Variety

noncomputable section

variable {k : Type} [Field k] (W : Variety k)

section

variable {σ G : Type} [AddCommGroup G] [DecidableEq G] [IsAddTorsionFree G] (e : W.G →+ G) (w : σ → G)

def polyDeg (l : G) : Submodule k (MvPolynomial σ W.A) :=
  .span k {p | ∃ d g, ∃ a ∈ W.deg g, e g + Finsupp.weight w d = l ∧ monomial d a = p}

theorem polyDeg_graded : SetLike.GradedMonoid (polyDeg W e w) ∧ DirectSum.IsInternal (polyDeg W e w) := by
  classical
  refine ⟨{ one_mem := Submodule.subset_span ⟨0, 0, 1, W.one_mem, by simp, rfl⟩, mul_mem := fun l l' p q hp hq => ?_ },
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun l => Submodule.disjoint_def.2 fun p a b => ?_) (eq_top_iff.2 ?_)⟩
  · have m := Submodule.mul_mem_mul hp hq
    rw [polyDeg, polyDeg, Submodule.span_mul_span] at m
    refine Submodule.span_mono ?_ m
    rintro _ ⟨_, ⟨d, g, a, ha, rfl, rfl⟩, _, ⟨d', g', a', ha', rfl, rfl⟩, rfl⟩
    exact ⟨d + d', g + g', a * a', W.mul_mem ha ha', by simp; abel, by simp⟩
  · ext d
    have key (g : W.G) (l : G) (n : e g + Finsupp.weight w d ≠ l) : polyDeg W e w l ≤ (W.O.proj g ∘ₗ (lcoeff W.A d).restrictScalars k).ker := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨d', g', a, ha, rfl, rfl⟩
      by_cases h : d' = d
      · simpa [h] using W.O.proj_of_ne ha (by rintro rfl; simp [h] at n)
      · simp [h]
    refine W.O.mem_of_proj_mem (S := ⊥) fun g => ?_
    by_cases h : e g + Finsupp.weight w d = l
    · exact iSup₂_le (fun l' n => key g l' (h ▸ Ne.symm n)) b
    · exact key g l h a
  · rintro p -
    induction p using induction_on' with
    | add p q => exact add_mem ‹_› ‹_›
    | monomial d a =>
      induction a using W.O.induction with
      | mem g a h => exact Submodule.mem_iSup_of_mem _ (Submodule.subset_span ⟨d, g, a, h, rfl, rfl⟩)
      | add a b => rw [map_add]; exact add_mem ‹_› ‹_›

@[instance_reducible] def poly : Variety k where
  G := G
  A := MvPolynomial σ W.A
  deg := polyDeg W e w
  graded := gradedOf (polyDeg_graded W e w)
  irr := ⊥
  irr_fg := Submodule.fg_bot
  irr_homog := letI := gradedOf (polyDeg_graded W e w); .bot _

end

variable {W} {M : ℕ}

structure Conic (y : Fin M → W.Form) where
  V : Variety k
  π : Map V W
  [linear : π.Linear]
  (u v : Fin (M + 1) → V.Form)
  e : V.G ≃+ W.G × (Fin (M + 1) → ℤ)
  e_deg (g) : e (π.deg g) = (g, 0)
  e_u (i) : e (u i).deg = (0, Pi.single i 1)
  e_zero : e (v 0).deg = (0, 1)
  rel (j : Fin M) : u j.castSucc * v j.succ = π.form (y j)
  irr_le (P : Ideal V.A) [P.IsPrime] : V.irr ≤ P ↔ W.irr.map π.ring ≤ P ∨ ∃ i, ∃ l ≤ i, (u i).val ∈ P ∧ (v l).val ∈ P
  ev : MvPolynomial (Conic.Var M) W.A →+* V.A
  ev_C (a) : ev (C a) = π.ring a
  ev_X (s) : ev (X s) = (s.elim u v).val
  surjective : Function.Surjective ev
  ker : RingHom.ker ev = Conic.rels fun j => (y j).val

attribute [instance] Conic.linear

attribute [simp] Conic.e_deg Conic.e_u Conic.e_zero Conic.ev_C Conic.ev_X

theorem exists_irr {Q : Variety k} (f : Map Q W) (u v : Fin (M + 1) → Q.Form) : ∃ J ≤ W.irr.map f.ring, Q.Homog J ∧
    ∀ P : Ideal Q.A, P.IsPrime → (J ≤ P ↔ W.irr.map f.ring ≤ P ∨ ∃ i, ∃ l ≤ i, (u i).val ∈ P ∧ (v l).val ∈ P) := by
  refine ⟨W.irr.map f.ring ⊓ ⨅ q : {q : Fin (M + 1) × Fin (M + 1) // q.2 ≤ q.1}, .span {(u q.1.1).val} ⊔ .span {(v q.1.2).val},
    inf_le_left, inferInstance, fun P hp => ?_⟩
  simp only [hp.inf_le, ← Finset.inf_univ_eq_iInf, hp.inf_le', sup_le_iff, Ideal.span_singleton_le_iff_mem, Finset.mem_univ, true_and,
    Subtype.exists, Prod.exists, exists_prop]

instance [W.Projective] (y : Fin M → W.Form) : Nonempty (Conic y) := by
  let w : Conic.Var M → W.G × (Fin (M + 1) → ℤ) :=
    Sum.elim (fun i => (0, Pi.single i 1)) (Fin.cons (0, 1) fun j => ((y j).deg, -Pi.single j.castSucc 1))
  have hw (j : Fin M) : w (.inl j.castSucc) + w (.inr j.succ) = ((y j).deg, 0) := by simp [w]
  let P := poly W (.inl ..) w
  have hC {g a} (h : a ∈ W.deg g) : C a ∈ P.deg (g, 0) := Submodule.subset_span ⟨0, g, a, h, by simp, rfl⟩
  have hX s : X s ∈ P.deg (w s) := Submodule.subset_span ⟨.single s 1, 0, 1, W.one_mem, by simp [Finsupp.weight_single], rfl⟩
  let I : Ideal P.A := Conic.rels fun j => (y j).val
  have : P.Homog I := P.homog_span (Set.forall_mem_range.2 fun j => ⟨_, sub_mem (P.mul_mem (hX _) (hX _) (hw j)) (hC (y j).mem)⟩)
  let Q := P.cut I
  let t (s : Conic.Var M) : Q.Form := (P.cutMap I).form ⟨_, _, hX s⟩
  let f : Map Q W := (⟨C, .inl .., hC, bot_le⟩ : Map P W).comp (P.cutMap I)
  obtain ⟨J, le, hJ, prime⟩ := exists_irr f (t ∘ .inl) (t ∘ .inr)
  have fg (J : Ideal (MvPolynomial (Conic.Var M) W.A ⧸ Conic.rels fun j => (y j).val)) : J.FG := IsNoetherian.noetherian _
  let V : Variety k := { Q with irr := J, irr_fg := fg _, irr_homog := hJ.out }
  exact ⟨{
    V, π := ⟨f.ring, f.deg, f.map_mem, le.trans Ideal.le_radical⟩, linear := ⟨fun _ => rfl⟩
    u := fun i => ⟨_, _, (t (.inl i)).mem⟩, v := fun i => ⟨_, _, (t (.inr i)).mem⟩, e := .refl _, e_deg := fun _ => rfl, e_u := fun _ => rfl
    e_zero := rfl, rel := fun j => Form.ext (hw j) (Ideal.Quotient.eq.2 (Ideal.subset_span ⟨j, rfl⟩)), irr_le := prime
    ev := Ideal.Quotient.mk I, ev_C := fun _ => rfl, ev_X := by rintro (i | i) <;> rfl
    surjective := Ideal.Quotient.mk_surjective, ker := Ideal.mk_ker }⟩

end

end RamanujanBound.Sign

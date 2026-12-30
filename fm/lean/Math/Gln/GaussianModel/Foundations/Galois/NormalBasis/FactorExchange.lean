import Gln.GaussianModel.Foundations.Galois.NormalBasis.TameElements
import Gln.GaussianModel.Foundations.Galois.ConstantFieldAxioms

noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology Set
variable {L : Lin} [Tensor L] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {Θ : L.Sub (Unit ⊕ Unit)} {P : L.Sub κ} {B : L.Sub ι}

theorem unpack_turn (h : IsPacking Θ) (X : L.Sub ι) : unpack (packAlong ι Θ) (turn Θ X) = X.left Unit := by
  simp [turn, (h.along ι).unpack_pack, show packBase Θ = ⊤ from rk_eq_card.1 (by simp [h.rk_base])]

theorem rk_turn (h : IsPacking Θ) (X : L.Sub ι) : rk (turn Θ X) = rk X := by rw [← (h.along ι).rk_unpack, unpack_turn h]; simp

theorem dist_turn (h : IsPacking Θ) (X Y : L.Sub ι) : dist (turn Θ X) (turn Θ Y) = dist X Y := by
  rw [← (h.along ι).dist_unpack, unpack_turn h, unpack_turn h]; simp

theorem tens_turn_le (h : IsPacking Θ) (i : Indep P Θ) : P.tens (turn Θ B) ≤ turn Θ (P.tens B) := fun y m => by
  choose x b e using fun k => mem_turn.1 ((mem_tens.1 m).2 k)
  refine mem_turn.2 ⟨fun p => x p.1 p.2, mem_tens.2 ⟨fun j => ?_, b⟩, fun _ => e ..⟩
  have := (h.along κ).mem_pack_iff (X := P.left Unit) (x := fun p => x p.1 j) (y := fun k => y (k, j)) (mem_packAlong.2 fun _ => e ..)
  rw [h.pack_left i] at this
  exact mem_left.1 (this.1 ((mem_tens.1 m).1 j)) ()

namespace Action
variable [Complete L] {G : Type*} [Group G] [TopologicalSpace G] (ρ : Action G L) {V O : Set G} {S : Set Site} {η : ℝ}

section
variable {t : L.Sub κ → L.Sub ι → L.Sub μ} (p : IsProduct Indep t) (e : ∀ g X Y, ρ g (t X Y) = t (ρ g X) (ρ g Y)) (i : Indep P B)
include p e i

theorem le_rk_span_product : rk (ρ.span V P) * rk B ≤ rk (ρ.span V (t P B)) := by
  obtain ⟨S, oP, oB⟩ := i
  refine ρ.span_of_finset (p := (rk · * rk B ≤ _)) (isClosed_le (by fun_prop) continuous_const) fun s l =>
    le_trans ?_ (rk_mono (Finset.sup_le (s := s) fun g m => ρ.le_span (l m)))
  clear l
  induction s using Finset.cons_induction with
  | empty => simp
  | cons g s _ h =>
    have := excess_mono₃ (le_refl (ρ g (t P B))) (show s.sup (ρ · (t P B)) ≤ t (s.sup (ρ · P)) ⊤ from
      Finset.sup_le fun g m => e .. ▸ p.mono (Finset.le_sup (f := (ρ · P)) m) le_top)
    rw [excess_eq_rank_sub_rank_inf₂, e, p.inf, inf_top_eq, p.rk_eq ⟨S, (ρ g).on oP, (ρ g).on oB⟩,
      p.rk_eq ⟨S, (On S).inf ((ρ g).on oP) ((On S).finsetSup fun g _ => (ρ g).on oP), (ρ g).on oB⟩, ← sub_mul, ← excess_eq_rank_sub_rank_inf₂, ← e] at this
    simp only [exc, Emb.rk_eq, Finset.sup_cons] at this ⊢; linarith

theorem rk_span_product_le : rk (ρ.span V (t P B)) ≤ rk (ρ.span V P) * rk (ρ.span V B) :=
  (rk_mono (ρ.span_le_iff.2 fun _ m => e .. ▸ p.mono (ρ.le_span m) (ρ.le_span m))).trans_eq
    (p.rk_eq (i.imp fun _ o => ⟨ρ.on_span o.1, ρ.on_span o.2⟩))

end

variable [IsTopologicalGroup G] [CompactSpace G]

theorem exists_spreader (h : O ∈ 𝓝 1) (c : S.Countable) (p : 0 < η) : ∃ (κ : Type) (_ : Finite κ) (P : L.Sub κ), On Sᶜ P ∧ 0 < rk (ρ.span univ P) ∧
    ∀ B : L.Sub ι, Indep P B → rk (ρ.span univ (P.tens B)) ≤ (1 + η) * rk (ρ.span univ P) * rk (ρ.span O B) := by
  let good (r : ℝ) := ∀ (κ : Type) [Finite κ] (P : L.Sub κ), rk (ρ.span univ P) ≤ r * rk (ρ.span O P)
  have one r (h : good r) : 1 ≤ r := by simpa [top_unique (ρ.self_le_span _), mem_of_mem_nhds ‹O ∈ _›] using h Unit ⊤
  obtain ⟨n, e⟩ := ρ.exists_rk_span_le h
  have ne : Set.Nonempty {r | good r} := ⟨n, fun _ _ => e⟩
  obtain ⟨r, g, l⟩ := exists_lt_of_csInf_lt ne (lt_mul_of_one_lt_right (one_pos.trans_le (le_csInf ne one)) (lt_add_of_pos_right 1 p))
  have bad : ¬good (r / (1 + η)) := notMem_of_lt_csInf ((div_lt_iff₀ (by linarith)).2 l) ⟨1, one⟩
  simp only [good, not_forall, not_le] at bad
  obtain ⟨κ, _, P, l⟩ := bad
  obtain ⟨π, o⟩ := exists_on_compl c P
  have r0 := one_pos.trans_le (one r g)
  refine ⟨κ, _, perm π P, o, ?_, fun B i => ?_⟩
  · rw [span_perm, Emb.rk_eq]; exact l.trans_le' (mul_nonneg (by positivity) (rk_nonneg _))
  · rw [div_mul_eq_mul_div, div_lt_iff₀' (by linarith)] at l
    grw [g _ ((perm π P).tens B), ρ.rk_span_product_le isProduct_tens (by simp [tens]) i]
    simp only [span_perm, Emb.rk_eq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right l.le (rk_nonneg _)

theorem swaps {k : SubField L} (l : k ≤ ρ.fixed) (h : k.Swaps ρ.fixed) : k.Swaps ⊤ := by
  intro π R cR f ι _ X _ ε p
  obtain ⟨S, cS, oX⟩ := exists_on X
  obtain ⟨A, t, oA, d⟩ := ρ.exists_tame oX (by positivity : 0 < ε / 4)
  obtain ⟨η, q, small⟩ := (show ∀ᶠ η in 𝓝 (0 : ℝ), (1 + η) * (rk A + η) + η < rk A + ε / 4 from
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)).exists_gt
  obtain ⟨O, m, r⟩ := t.exists_nhds q
  obtain ⟨κ, _, P, o, pos, up⟩ := ρ.exists_spreader (ι := ι) m ((cS.union cR).union ((cS.union cR).image π)) q
  obtain ⟨T, s, cT, oP⟩ := On.exists_countable o
  obtain ⟨d₁, d₂⟩ := disjoint_union_left.1 (subset_compl_iff_disjoint_left.1 s)
  obtain ⟨σ, e, e'⟩ := Site.exists_glue₂ (cS.union cR) cT π 1 d₁ (by simpa using d₂)
  have iA : Indep P A := On.indep oP (On.inl oA) d₁.symm
  obtain ⟨Θ, mem, o, pk, near⟩ := h σ _ (cR.union cT) (fun s m => m.elim (fun m => (e s (.inr m)).trans (f s m)) (e' s))
    (ρ.fixed_span (A := P.tens A)) _ (mul_pos q pos)
  refine ⟨Θ, mem, On.mono o (by simp), pk, ?_⟩
  have iΘ : Indep P Θ := On.indep_compl (On.inr oP) o
  have i₁ : Indep P (turn Θ A) := Indep.symm ((Apart P).pack ((Apart P).packAlong iΘ.symm) ((Apart P).left iA.symm))
  have i₂ : Indep P (perm π A) := On.indep oP (On.image (On.inl oA) π) d₂.symm
  set Y := ρ.span univ (P.tens A)
  have le : P.tens (turn Θ A ⊔ perm π A) ≤ turn Θ Y ⊔ perm σ Y := by
    rw [tens_sup i₁ i₂]
    refine sup_le_sup ((tens_turn_le pk iΘ).trans (pack_mono (left_mono (ρ.self_le_span trivial)))) ?_
    simpa only [perm_tens, On.fixed oP e', On.congr (On.inl oA) e] using (perm σ).mono (ρ.self_le_span (A := P.tens A) (mem_univ _))
  replace le := rk_mono ((ρ.span_le_iff (V := univ)).2 fun g _ => ((ρ g).mono le).trans_eq <| show _ = turn Θ Y ⊔ perm σ Y by
    simp [Y, ρ.fixed_apply.1 (l mem), ρ.fixed_apply.1 ρ.fixed_span])
  have : rk (turn Θ A ⊔ perm π A) ≤ (1 + η) * (rk A + η) + η := le_of_mul_le_mul_left (by
    have a := (excess_le_dist₂ ..).trans near.le
    have b := up A iA
    grw [r] at b
    rw [exc, Emb.rk_eq] at a
    linarith [ρ.le_rk_span_product (V := univ) isProduct_tens (by simp [tens]) (i₁.sup_right i₂)]) pos
  rw [rk_sup_eq_dist, rk_turn pk, Emb.rk_eq] at this
  linarith [dist_triangle4 (turn Θ X) (turn Θ A) (perm π A) (perm π X), dist_turn pk X A, (perm π).dist_eq A X, dist_comm A X]

theorem rich {F : SubField L} (h : ρ.fixed.Rich) (l : ρ.fixed ≤ F) : F.Rich := ⟨h.1.mono l, (ρ.swaps le_rfl h.2).mono l le_top⟩

end Action
end GaussianFoundations.Galois

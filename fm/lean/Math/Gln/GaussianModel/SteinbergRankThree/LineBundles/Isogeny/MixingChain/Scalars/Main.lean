import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.Scalars.RationalMatrixAction
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.Scalars.StableComplement
import Mathlib.RingTheory.Jacobson.Ring
noncomputable section
namespace SteinbergRankThree.Isogeny
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter

namespace Scalars

theorem exists_extension {K : Lin} [Ranked K] (h : ∀ (n : ℕ) (v : K.M), n ≠ 0 → n • v = 0 → v = 0)
    (F : Type) [Field F] [a : Algebra ℚ F] [@Module.Finite ℚ F _ _ Algebra.toModule] :
    ∃ (L : Lin) (_ : Ranked L) (σ : F →+* Op L) (_ : Emb K L), Derived K L ∧ (∀ c, Keeps (σ c)) ∧
      ((∀ (ι : Type) [Finite ι], ComplementedLattice (K.Sub ι)) → ∀ (ι : Type) [Finite ι] (X : L.Sub ι), ∃ Y, IsCompl X Y) := by
  have := algebraRat.charZero F
  obtain rfl : a = DivisionRing.toRatAlgebra := Subsingleton.elim ..
  have b := Module.finBasis ℚ F
  generalize Module.finrank ℚ F = n at b
  have := b.index_nonempty
  obtain ⟨q, k⟩ := exists_rat h
  obtain ⟨μ, e⟩ := exists_matrixHom (K := K) (α := Fin n)
  let ρ := μ.comp (q.mapMatrix.comp (Algebra.leftMulMatrix b).toRingHom)
  obtain ⟨σ, s⟩ := exists_action ρ
  let φ := wholeEmb K (Fin n)
  have m {ι : Type} [Finite ι] (X : K.Sub ι) : stable ρ (φ X) := fun c v m => mem_lax.2 fun a => by
    simpa [ρ, e, Finset.sum_fn] using sum_mem (t := .univ) fun j _ => k ι X (Algebra.leftMulMatrix b c a j) _ (mem_lax.1 m j)
  refine ⟨_, inferInstance, σ, ⟨.mk' (fun X => (stable ρ).toLin _ (m X)) ?_ ?_ ?_, φ.rk_eq⟩,
    (Derived.refl.subquot _).emb (stable ρ).emb, s, fun c ι _ X => ?_⟩
  iterate 3 intros; rw [← Class.incl_eq_iff]; simp
  let S := whole K (Fin n)
  obtain ⟨Y, c⟩ := (c _).exists_isCompl (S.lift ((stable ρ).incl X))
  have l : S.lift (S.induce Y) = Y := by simp [Subquot.lift_induce, S, right_top, right_bot]
  obtain ⟨Z, z, c⟩ := exists_stable_compl ρ ((stable ρ).incl_mem X) (Y := S.induce Y) <| .of_eq
    (by rw [← S.lift_inj, S.lift_inf, l, c.inf_eq_bot, S.lift_bot, right_bot])
    (by rw [← S.lift_inj, S.lift_sup, l, c.sup_eq_top, S.lift_top, right_top])
  exact ⟨(stable ρ).toLin Z z, .of_le c.inf_eq_bot.le c.sup_eq_top.ge⟩

theorem exists_limit {I : Type} {𝒰 : Ultrafilter I} {L : I → Lin} [∀ i, Ranked (L i)] {K : Lin} [Ranked K] (Λ : Ultra 𝒰 L K) :
    ∃ f : (∀ i, Op (L i)) →+* Op K, ∀ x, (f x).graph = Λ.lim fun i => (x i).graph := by
  have (x : ∀ i, Op (L i)) : ∃ y : Op K, y.graph = Λ.lim fun i => (x i).graph :=
    Op.exists_graph.2 (by rw [← Λ.lim_map _ trivial, ← Λ.lim_comap _ trivial]; simp)
  choose f e using this
  exact ⟨.mk' ⟨⟨f, Op.graph_inj.1 (by simp [e, Op.graph_one, relOfMat])⟩, fun _ _ => Op.graph_inj.1 (by simp [e, Op.graph_mul, relComp, relSymm])⟩
    fun _ _ => Op.graph_inj.1 (by simp [e, Op.graph_add, relComp, relSymm, relProd, relOfMat]), e⟩

theorem keeps_iff {L : Lin} {x : Op L} : Keeps x ↔ ∀ (ι : Type) [Finite ι] (X : L.Sub ι), Galois.turn x.graph X ≤ X := by
  simp [Keeps, SetLike.le_def, Op.mem_turn_graph]

end Scalars
open Scalars

theorem exists_scalars (K : Lin) [Ranked K] (h : ∀ (n : ℕ) (v : K.M), n ≠ 0 → n • v = 0 → v = 0) :
    ∃ (L : Lin) (_ : Ranked L) (_ : Complete L) (_ : Scalars L), Derived K L ∧ Nonempty (Emb K L) ∧
      ((∀ (ι : Type) [Finite ι], ComplementedLattice (K.Sub ι)) → ∀ (ι : Type) [Finite ι], ComplementedLattice (L.Sub ι)) := by
  classical
  let A (s : Finset ℂ) := Algebra.adjoin ℚ (s : Set ℂ)
  have (s : Finset ℂ) : ∃ (F : Type) (_ : Field F) (_ : Algebra ℚ F) (_ : A s →+* F), Module.Finite ℚ F := by
    obtain ⟨m, _⟩ := Ideal.exists_maximal (A s)
    let _ := Ideal.Quotient.field m
    have : Algebra.FiniteType ℚ (A s) := .adjoin_of_finite s.finite_toSet
    exact ⟨A s ⧸ m, _, Ideal.Quotient.algebra ℚ, Ideal.Quotient.mk m, finite_of_finite_type_of_isJacobsonRing ..⟩
  choose F _ _ p _ using this
  choose L _ σ φ d k c using fun s => exists_extension h (F s)
  let 𝒰 : Ultrafilter (Finset ℂ) := .of atTop
  have : Unbounded (atTop : Filter (Finset ℂ)) := ⟨_, tendsto_card_atTop_atTop⟩
  have Λ := ultra 𝒰 L
  obtain ⟨f, e⟩ := exists_limit Λ
  let x (z : ℂ) (s) : Op (L s) := σ s (p s (if m : z ∈ A s then ⟨z, m⟩ else 0))
  have val {s} (z : A s) : x z s = σ s (p s z) := by simp [x]
  have near (z w : ℂ) {u v} (h : ∀ s (a b : A s), a = z → b = w → u s = v s) : f u = f v := by
    rw [← Op.graph_inj, e, e]
    exact Λ.lim_congr <| Ultrafilter.of_le _ <| (eventually_ge_atTop {z, w}).mono fun s l => congrArg _ <|
      h s ⟨z, Algebra.subset_adjoin (l (by simp))⟩ ⟨w, Algebra.subset_adjoin (l (by simp))⟩ rfl rfl
  refine ⟨_, _, Λ.complete, ⟨.mk' ⟨⟨fun z => f (x z), ?_⟩, fun z w => ?_⟩ fun z w => ?_, fun X z => ?_⟩, .ultra d Λ,
    ⟨Λ.limEmb φ fun _ => trivial⟩, fun h ι _ => ⟨fun X => ?_⟩⟩
  · exact (near 0 0 fun s _ _ _ _ => (val 1).trans (by simp)).trans f.map_one
  · exact (near z w (by rintro s a b rfl rfl; exact (val (a * b)).trans (by simp [val]))).trans (f.map_mul ..)
  · exact (near z w (by rintro s a b rfl rfl; exact (val (a + b)).trans (by simp [val]))).trans (f.map_add ..)
  · refine (keeps_iff (x := f (x z))).2 (fun ι _ X => ?_) _ X _
    obtain ⟨X, rfl⟩ := Λ.surjective X
    simpa [e, Galois.turn, pack, packAlong] using Λ.lim_mono (.of_forall fun s => (keeps_iff (x := x z s)).1 (k s _) ι (X s))
  · obtain ⟨X, rfl⟩ := Λ.surjective X
    choose Y c using fun s => c s h ι (X s)
    exact ⟨Λ.lim Y, .of_eq (by rw [← Λ.lim_inf trivial trivial]; simp [(c _).inf_eq_bot])
      (by rw [← Λ.lim_sup trivial trivial]; simp [(c _).sup_eq_top])⟩

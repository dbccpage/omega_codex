import Gln.GaussianModel.Ramanujan.Variety.Dimension.Basic
import Gln.GaussianModel.Ramanujan.Variety.LocalProperties
import Gln.GaussianModel.Ramanujan.Variety.Points.LargeDegrees
import Gln.GaussianModel.Ramanujan.Variety.Points.LocalExactness

noncomputable section
namespace RamanujanBound.Dim
open TensorProduct Module Submodule Variety

section
variable {A M ι : Type} [CommRing A] [AddCommGroup M] [Module A M] [Fintype ι] (p : Ideal A) [p.IsPrime] (v : ι → M)

def rankAt : ℕ := finrank p.ResidueField (span p.ResidueField (.range fun i => (1 : p.ResidueField) ⊗ₜ[A] v i))

variable [FinitePresentation A M]

theorem independent_nearby (h : LinearIndependent p.ResidueField fun i => (1 : p.ResidueField) ⊗ₜ[A] v i) :
    ∃ a ∉ p, ∀ (q : Ideal A) [q.IsPrime], p ≤ q → a ∉ q → LinearIndependent q.ResidueField fun i => (1 : q.ResidueField) ⊗ₜ[A] v i := by
  classical
  obtain ⟨ψ, e⟩ := LinearMap.exists_leftInverse_of_injective _ (linearIndependent_iff_ker.1 h)
  have e (i) : ψ (1 ⊗ₜ v i) = .single i 1 := by simpa using congr($e (.single i 1))
  have : IsLocalization (Algebra.algebraMapSubmonoid (A ⧸ p) p.primeCompl) p.ResidueField := by
    rw [show Algebra.algebraMapSubmonoid (A ⧸ p) p.primeCompl = nonZeroDivisors _ from Submonoid.ext <| Ideal.Quotient.mk_surjective.forall.2 fun a =>
      .trans ⟨fun ⟨_, n, e⟩ => e ▸ Ideal.Quotient.eq_zero_iff_mem.not.2 n, fun n => ⟨a, Ideal.Quotient.eq_zero_iff_mem.not.1 n, rfl⟩⟩
        mem_nonZeroDivisors_iff_ne_zero.symm]
    infer_instance
  choose φ b hφ using fun j => FinitePresentation.exists_lift_of_isLocalizedModule p.primeCompl
    (IsScalarTower.toAlgHom A (A ⧸ p) p.ResidueField).toLinearMap ((Finsupp.lapply j ∘ₗ ψ).restrictScalars A ∘ₗ TensorProduct.mk A _ M 1)
  have hφ (i j) : φ j (v i) = Submodule.Quotient.mk (if i = j then (b j).1 else 0) :=
    IsFractionRing.injective (A ⧸ p) p.ResidueField ((congr($(hφ j) (v i))).trans (by split_ifs <;> simp [*, Submonoid.smul_def, Algebra.smul_def]))
  refine ⟨∏ j, b j, p.primeCompl.prod_mem fun j _ => (b j).2, fun q _ l n => Fintype.linearIndependent_iff.2 fun c z j => ?_⟩
  have n : (b j).1 ∉ q := fun m => n (q.prod_mem (Finset.mem_univ j) m)
  have := congr(LinearMap.liftBaseChange q.ResidueField (p.liftQ (Algebra.linearMap A q.ResidueField) (fun _ m => by simpa using l m) ∘ₗ φ j) $z)
  simp only [map_sum, map_smul, LinearMap.liftBaseChange_one_tmul, LinearMap.comp_apply, hφ, liftQ_apply] at this
  simpa [apply_ite (algebraMap A _), n] using this

theorem rankAt_nearby : ∃ a ∉ p, ∀ (q : Ideal A) [q.IsPrime], p ≤ q → a ∉ q → rankAt p v ≤ rankAt q v := by
  obtain ⟨σ, e, inj, sp, h⟩ := exists_linearIndependent' p.ResidueField fun i => (1 : p.ResidueField) ⊗ₜ[A] v i
  have := Fintype.ofInjective e inj
  refine (independent_nearby p (v ∘ e) h).imp fun a => And.imp_right fun H q _ l n => ?_
  rw [rankAt, ← sp, finrank_span_eq_card h, ← finrank_span_eq_card (H q l n)]
  exact finrank_mono (span_mono (Set.range_subset_iff.2 fun i => ⟨e i, rfl⟩))

end

section
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] {n : ℕ} (v : Fin (n + 1) → E)

theorem span_le_shift (t : K) : span K (.range v) ≤ span K (.range fun i : Fin n => v i.succ - t ^ (i.1 + 1) • v 0) ⊔ span K {v 0} :=
  span_le.2 <| Set.range_subset_iff.2 <| Fin.cases (mem_sup_right (mem_span_singleton_self _)) fun i =>
    mem_sup.2 ⟨_, subset_span ⟨i, rfl⟩, _, smul_mem _ _ (mem_span_singleton_self _), sub_add_cancel ..⟩

theorem eventually_span_le (h : ¬ LinearIndependent K v) :
    ∀ᶠ t : K in .cofinite, span K (.range v) ≤ span K (.range fun i : Fin n => v i.succ - t ^ (i.1 + 1) • v 0) := by
  classical
  obtain ⟨c, z, i, hi⟩ := Fintype.not_linearIndependent_iff.1 h
  have : Polynomial.ofFn (n + 1) c ≠ 0 := (map_ne_zero_iff _ (Polynomial.injective_ofFn _)).2 (Function.ne_iff.2 ⟨i, hi⟩)
  refine (Polynomial.eventually_cofinite_not_isRoot this).mono fun t ht => (span_le_shift v t).trans (sup_le le_rfl ?_)
  have ht : ∑ i, c i * t ^ i.1 ≠ 0 := by simpa [Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum] using ht
  rw [span_singleton_le_iff_mem, ← smul_mem_iff _ ht, ← Submodule.neg_mem_iff, ← zero_sub, ← z, Finset.sum_smul, ← Finset.sum_sub_distrib]
  simp only [mul_smul, ← smul_sub]
  exact sum_mem fun i _ => smul_mem _ _ (i.cases (by simp) fun i => subset_span ⟨i, rfl⟩)

end

variable {k : Type} [Field k] {X : Variety k} [X.Projective] {Z S : Set X.Point}

theorem finite_of_isolated (hZ : IsClosed Z) (l : S ⊆ Z) (h : ∀ y ∈ Z, ∃ a ∉ y.ideal, ∀ x ∈ S, y < x → a ∈ x.ideal) : S.Finite := by
  have glue {Z : Set X.Point} (hZ : IsClosed Z) (h : ∀ y ∈ Z, (S ∩ .Ici y).Finite) : (S ∩ Z).Finite := by
    obtain ⟨t, e⟩ := exists_finset_generic hZ
    exact (t.finite_toSet.biUnion fun y m => h y ((e y).2 ⟨y, m, le_rfl⟩)).subset fun x m =>
      ((e x).1 m.2).elim fun y c => Set.mem_biUnion c.1 ⟨m.1, c.2⟩
  refine (glue hZ fun y m => ?_).subset (Set.subset_inter le_rfl l)
  induction y using WellFoundedGT.induction with | _ y ih =>
  obtain ⟨a, n, H⟩ := h y m
  refine ((glue ((isClosed_Ici (a := y)).inter (isClosed_zeros (.span {a}))) fun z c => ?_).insert y).subset fun x c => ?_
  · exact ih z (lt_of_le_of_ne c.1 fun e => n (by simpa [e] using c.2)) (Point.mem_of_isClosed hZ m c.1)
  · exact (eq_or_lt_of_le' c.2).imp_right fun l => ⟨c.1, c.2, by simpa using H x c.1 l⟩

theorem exists_of_rankAt [Infinite k] (M : X.Mod) [Module.Finite X.A M] {V : Submodule k M} (hZ : IsClosed Z) {n : ℕ} (v : Fin (n + 1) → M)
    (hv : ∀ i, v i ∈ V) (H : ∀ x ∈ Z, min n x.dim < rankAt x.ideal v) : ∃ v ∈ V, ∀ x ∈ Z, (1 : x.ideal.ResidueField) ⊗ₜ[X.A] v ≠ 0 := by
  have := finitePresentation_of_finite X.A M
  induction n with
  | zero =>
    refine ⟨v 0, hv 0, fun x m z => (H x m).ne_bot (finrank_eq_zero.2 (span_eq_bot.2 (Set.forall_mem_range.2 (Fin.forall_fin_one.2 z))))⟩
  | succ n ih =>
    have fin : {x ∈ Z | rankAt x.ideal v ≤ min n x.dim + 1}.Finite := finite_of_isolated hZ (fun _ => And.left) fun y m =>
      (rankAt_nearby y.ideal v).imp fun a => And.imp_right fun h x ⟨_, _⟩ l => by_contra fun c => by
        have := h x.ideal l.le c
        have := H y m
        have := Point.dim_lt l
        omega
    obtain ⟨t, ht⟩ := (fin.eventually_all.2 fun x m => (algebraMap k x.ideal.ResidueField).injective.tendsto_cofinite.eventually <|
      eventually_span_le (fun i => (1 : x.ideal.ResidueField) ⊗ₜ[X.A] v i) fun h => by
        have := m.2
        rw [rankAt, finrank_span_eq_card h, Fintype.card_fin] at this
        omega).exists
    refine ih (fun i => v i.succ - t ^ (i.1 + 1) • v 0) (fun i => sub_mem (hv _) (V.smul_mem _ (hv _))) fun x m => ?_
    have e (i : Fin (n + 1)) : (1 : x.ideal.ResidueField) ⊗ₜ[X.A] (v i.succ - t ^ (i.1 + 1) • v 0) =
        1 ⊗ₜ v i.succ - algebraMap k x.ideal.ResidueField t ^ (i.1 + 1) • 1 ⊗ₜ v 0 := by rw [tmul_sub, tmul_smul, ← map_pow, algebraMap_smul]
    rw [rankAt, funext e]
    obtain l | l := le_or_gt (rankAt x.ideal v) (min n x.dim + 1)
    · exact lt_of_le_of_lt (by omega) ((H x m).trans_le (finrank_mono (ht x ⟨m, l⟩)))
    refine Nat.lt_of_add_lt_add_right (l.trans_le ((finrank_mono (span_le_shift _ (algebraMap k _ t))).trans ?_))
    exact (finrank_add_le_finrank_add_finrank ..).trans (Nat.add_le_add_left ((finrank_span_le_card {_}).trans (by simp)) _)

end RamanujanBound.Dim

namespace RamanujanBound.Variety
open TensorProduct
variable {k : Type} [Field k] [Infinite k] {X : Variety k} [X.Projective] {Z : Set X.Point}

theorem Mod.exists_nowhere_zero (M : X.Mod) [Module.Finite X.A M] {g : X.G} {V : Submodule k M} (hV : V ≤ M.deg g) (hZ : IsClosed Z)
    (H : ∀ x ∈ Z, x.dim < Module.finrank x.ideal.ResidueField
      (Submodule.span x.ideal.ResidueField (TensorProduct.mk X.A x.ideal.ResidueField M 1 '' V))) :
    ∃ v ∈ V, ∀ x ∈ Z, (1 : x.ideal.ResidueField) ⊗ₜ[X.A] v ≠ 0 := by
  obtain ⟨n, v, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 ((M.fg_deg g).of_le hV)
  refine Dim.exists_of_rankAt M hZ (Fin.cons 0 v) (Fin.cases (zero_mem _) fun i => Submodule.subset_span ⟨i, rfl⟩) fun x m =>
    min_lt_of_right_lt <| (H x m).trans_le (Submodule.finrank_mono (Submodule.span_le.2 (Set.image_subset_iff.2 fun w h => ?_)))
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 h
  simp only [Set.mem_preimage, map_sum, LinearMap.map_smul_of_tower]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i.succ, rfl⟩)

theorem Mod.exists_unimodular (M : X.Mod) [Module.Finite X.A M] {g : X.G} {V : Submodule k M} (hV : V ≤ M.deg g) (hZ : IsClosed Z)
    (flat : X.FlatOn Z M) (gen : X.SurjOn Z (Submodule.span X.A (V : Set M)).subtype) (H : ∀ x ∈ Z, x.dim < Module.finrank x.Ring (x.Stalk M)) :
    ∃ v ∈ V, ∀ x ∈ Z, ∃ φ : M →ₗ[X.A] X.A, φ v ∉ x.ideal := by
  have := Module.finitePresentation_of_finite X.A M
  let E (x : X.Point) : x.ideal.ResidueField ⊗[X.A] M ≃ₗ[x.ideal.ResidueField] x.ideal.ResidueField ⊗[x.Ring] x.Stalk M :=
    (AlgebraTensorModule.cancelBaseChange X.A x.Ring _ _ M).symm ≪≫ₗ
      (IsLocalizedModule.isBaseChange x.ideal.primeCompl x.Ring (LocalizedModule.mkLinearMap x.ideal.primeCompl M)).equiv.baseChange ..
  refine (M.exists_nowhere_zero hV hZ fun x m => ?_).imp fun v => And.imp_right fun h x m => ?_
  all_goals
    have := flat x m
    have : Module.Free x.Ring (x.Stalk M) := Module.free_of_flat_of_isLocalRing
  · rw [(Submodule.eq_top_iff' (p := .span _ _)).2, finrank_top, (E x).finrank_eq, Module.finrank_baseChange]
    · exact H x m
    intro z
    refine (Submodule.baseChange_span ..).le ?_
    induction z with
    | tmul c w =>
      obtain ⟨a, n, u, e⟩ := Variety.surjOn_iff.1 gen x m w
      rw [← Submodule.smul_mem_iff _ (x.ideal.algebraMap_residueField_eq_zero.not.2 n), algebraMap_smul, ← tmul_smul, ← e]
      exact Submodule.tmul_mem_baseChange_of_mem _ u.2
    | _ => first | exact zero_mem _ | exact add_mem ‹_› ‹_›
  let b := Module.Free.chooseBasis x.Ring (x.Stalk M)
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 ((E x ≪≫ₗ (b.baseChange _).repr).map_ne_zero_iff.2 (h x m))
  obtain ⟨φ, s, e⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule x.ideal.primeCompl (Algebra.linearMap X.A x.Ring)
    ((b.coord i).restrictScalars X.A ∘ₗ LocalizedModule.mkLinearMap _ M)
  refine ⟨φ, (IsLocalization.AtPrime.isUnit_to_map_iff x.Ring x.ideal _).1 ?_⟩
  rw [show algebraMap X.A x.Ring (φ v) = s.1 • b.repr (.mk v 1) i from congr($e v), Algebra.smul_def]
  exact (IsLocalization.map_units _ s).mul (by simpa [E, Algebra.smul_def] using hi)

end RamanujanBound.Variety

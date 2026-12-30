import Gln.GaussianModel.Ramanujan.Variety.Grading

noncomputable section
namespace RamanujanBound.Variety
variable {k : Type} [CommRing k] {X : Variety k} {R κ : Type*} [CommRing R] {φ : R →+* X.A} {σ : κ → X.Form} {g : X.G}

def SumsOf (φ : R →+* X.A) (σ : κ → X.Form) : Prop := ∀ r, φ r ∈ AddSubmonoid.closure (.range fun j => (σ j).val)

namespace SumsOf
variable (H : SumsOf φ σ)
include H

theorem proj_mem {V : Submodule k X.A} (h : ∀ j, (σ j).deg = g → (σ j).val ∈ V) (r : R) : X.O.proj g (φ r) ∈ V := by
  refine AddSubmonoid.closure_le (S := (V.comap (X.O.proj g)).toAddSubmonoid) |>.2 (Set.range_subset_iff.2 fun j => ?_) (H r)
  change X.O.proj g _ ∈ V
  rw [X.O.proj_eq_ite (σ j).mem]
  split_ifs with e
  exacts [h j e, zero_mem _]

theorem mem_radical (int : φ.IsIntegral) {J : Ideal X.A} (h : ∀ j, ∀ n : ℕ, 0 < n → (σ j).deg = n • g → (σ j).val ∈ J.radical) {b : X.A}
    (hb : b ∈ X.deg g) : b ∈ J.radical := by
  obtain ⟨p, monic, z⟩ := int b
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, monic.coeff_natDegree, map_one, one_mul] at z
  refine Ideal.mem_radical_of_pow_mem (m := p.natDegree) ?_
  rw [← X.O.proj_of_mem (X.pow_mem hb _), eq_neg_of_add_eq_zero_right z, map_neg, map_sum]
  refine neg_mem (sum_mem fun i hi => ?_)
  have hi := Finset.mem_range.1 hi
  rw [← smul_eq_mul, X.O.proj_smul_right (X.pow_mem hb i)]
  exact Ideal.mul_mem_right _ _ <| H.proj_mem (V := J.radical.restrictScalars k)
    (fun j e => h j (p.natDegree - i) (by omega) (by rw [e, sub_nsmul _ hi.le, sub_eq_add_neg])) _

theorem fg_deg [IsNoetherianRing k] (fin : φ.Finite) (h : ∀ g, ∃ V : Submodule k X.A, V.FG ∧ ∀ j, (σ j).deg = g → (σ j).val ∈ V) (g : X.G) :
    (X.deg g).FG := by
  choose V fg hV using h
  let := φ.toAlgebra
  have : Module.Finite R X.A := fin
  obtain ⟨n, m, e⟩ := Module.Finite.exists_fin (R := R) (M := X.A)
  refine (Submodule.fg_iSup _ fun p : Σ i, X.O.degrees (m i) => (fg (g - p.2)).map (LinearMap.mulRight k (X.O.proj p.2 (m p.1)))).of_le fun a ha => ?_
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (e.ge (Submodule.mem_top (x := a)))
  rw [← X.O.proj_of_mem ha, map_sum]
  refine sum_mem fun i _ => ?_
  rw [← X.O.sum_proj (m i), Finset.smul_sum, map_sum]
  exact sum_mem fun l hl => Submodule.mem_iSup_of_mem ⟨i, l, hl⟩
    ⟨_, H.proj_mem (hV _) (c i), (X.O.proj_smul_right (X.O.proj_mem l (m i)) g (φ (c i))).symm⟩

theorem eval₂ {ι : Type*} [Fintype ι] (t : ι → X.Form) :
    SumsOf (MvPolynomial.eval₂Hom φ fun i => (t i).val) fun p : κ × (ι → ℕ) => σ p.1 * ∏ i, t i ^ p.2 i := fun p => by
  induction p using MvPolynomial.induction_on' with
  | add p q a b => rw [map_add]; exact add_mem a b
  | monomial α r =>
    rw [MvPolynomial.eval₂Hom_monomial]
    refine AddSubmonoid.closure_induction (Set.forall_mem_range.2 fun j => ?_) (by simp) (fun _ _ _ _ a b => ?_) (H r)
    · exact AddSubmonoid.subset_closure ⟨(j, α), by simp⟩
    · rw [add_mul]; exact add_mem a b

end SumsOf

theorem Map.sumsOf {k' : Type} [CommRing k'] {Y : Variety k'} (f : Map Y X) : SumsOf f.ring f.form :=
  X.O.induction (fun g a ha => AddSubmonoid.subset_closure ⟨⟨g, a, ha⟩, rfl⟩) fun _ _ a b => by rw [map_add]; exact add_mem a b

theorem sumsOf_algebraMap : SumsOf (algebraMap k X.A) fun c => ⟨0, algebraMap k X.A c, SetLike.algebraMap_mem_graded ..⟩ :=
  fun c => AddSubmonoid.subset_closure ⟨c, rfl⟩

end RamanujanBound.Variety

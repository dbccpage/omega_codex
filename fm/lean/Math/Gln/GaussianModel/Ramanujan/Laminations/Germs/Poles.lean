import Gln.GaussianModel.Ramanujan.Laminations.Germs.Restriction
import Gln.GaussianModel.Ramanujan.Laminations.Germs.Coefficients
import Gln.GaussianModel.Ramanujan.Laminations.Germs.Frobenius
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularAlong

namespace RamanujanBound.Variety.Covering

open TensorProduct Filter

variable {k : Type} [Field k] {X : Variety k} [X.Projective] {Γ : Type} [Group Γ] (C : X.Covering Γ) (J : Ideal X.A) [X.Homog J]

def Clears (a : X.A) (h g : X.G) : Prop := ∀ T : C.Piece, X.zeros J ⊆ T.base → ∀ (V : Type) [AddCommGroup V] [Module k V],
  ∀ φ ∈ C.formal (X.const V) g, ∃ m ∈ X.constDeg V (h + g), a • φ - C.toGerms m ∈ C.vanish _ T J

theorem clears_of {a : X.A} {h g : X.G} (ha : a ∈ X.deg h) (r : ∀ c ∈ ((X.O.modIdeal J).H 0).deg g, a • c ∈ (sectionMod J).range) :
    C.Clears J a h g := by
  classical
  intro T base V _ _ φ hφ
  set B := X.constBasis V
  obtain ⟨n, s, e, cover⟩ := exists_forms_of_closed isClosed_univ fun x _ => exists_numerator_at flatOn_of_flat base hφ x
  choose m _ e using e
  have this i : ∃ b, a • C.mapGerms (B.coord i) φ - C.toGerms b ∈ C.vanish X.A T J :=
    have f := mapGerms_hom_mem (M := X.const V) (N := X.O) ⟨B.coord i, coord_mem i⟩ hφ
    (r _ (res_mem flatOn_of_flat base f)).imp fun _ e => (smul_res_eq_iff flatOn_of_flat base f).1 e.symm
  choose b v using this
  let F := Finset.univ.biUnion fun j => (B.repr (m j)).support
  let P : Module.End X.A (C.Germs (X.A ⊗[k] V)) := ∑ i ∈ F, C.mapGerms (.toSpanSingleton X.A _ (B i)) ∘ₗ C.mapGerms (B.coord i)
  have fix j : P (C.toGerms (m j)) = C.toGerms (m j) := by
    simp only [P, LinearMap.sum_apply, LinearMap.comp_apply, mapGerms_toGerms, ← map_sum]
    exact congrArg _ ((Finsupp.sum_of_support_subset (B.repr (m j)) (Finset.subset_biUnion_of_mem (fun j => (B.repr (m j)).support)
      (Finset.mem_univ j)) (fun i c => c • B i) (by simp)).symm.trans (B.linearCombination_repr _))
  have near : φ - P φ ∈ C.vanish _ T J := mem_vanish_of_forms fun x _ => by
    obtain ⟨j, hj⟩ := cover x trivial
    have : P ((s j).val • φ - C.toGerms (m j)) ∈ C.vanish _ T J := by
      rw [LinearMap.sum_apply]; exact sum_mem fun i _ => mapGerms_mem_vanish _ (mapGerms_mem_vanish _ (e j))
    rw [map_sub, map_smul, fix] at this
    exact ⟨_, hj, by simpa only [sub_sub_sub_cancel_right, smul_sub] using sub_mem (e j) this⟩
  refine ⟨_, (X.const V).proj_mem _ (∑ i ∈ F, b i • B i), numerator_proj flatOn_of_flat base hφ ha ?_⟩
  rw [← sub_add_sub_cancel _ (a • P φ), ← smul_sub a φ, LinearMap.sum_apply (b := φ), Finset.smul_sum (N := C.Germs _) (r := a), map_sum, ← Finset.sum_sub_distrib,
    ← LinearMap.sum_apply]
  refine add_mem (Submodule.smul_mem _ _ near) (sum_mem fun i _ => ?_)
  have := mapGerms_mem_vanish (.toSpanSingleton X.A _ (B i)) (v i)
  rwa [map_sub, map_smul] at this

theorem exists_clears (g : X.G) : ∃ N : ℕ, ∀ s : X.Form, s.val ∈ X.irr ^ N → C.Clears J s.val s.deg g :=
  (exists_pow_sectionMod J g).imp fun _ h s m => C.clears_of J s.mem (h _ m)

theorem exists_denominator [C.Small] (y : X.Point) (n : ℕ) (g : X.G) : ∃ s : X.Form, s.val ∉ y.ideal ∧
    ∀ γ (V : Type) [AddCommGroup V] [Module k V], ∀ φ ∈ C.formal (X.const V) g,
      ∃ m ∈ X.constDeg V (g + s.deg), C.Agree y n γ (s.val • φ) (C.toGerms m) := by
  obtain ⟨T, a⟩ := Small.out (C := C) y 1
  obtain ⟨J, _, base, -, t, ht, kill⟩ := a.exists_ideal n
  obtain ⟨N, h⟩ := C.exists_clears J g
  obtain ⟨u, i, hu⟩ := y.exists_form
  refine ⟨t * u ^ N, y.isPrime.mul_notMem ht (mt (y.isPrime.mem_of_pow_mem _) hu), fun γ V _ _ φ hφ => ?_⟩
  obtain ⟨m, hm, v⟩ := h (u ^ N) (Ideal.pow_mem_pow i N) (γ • T) (by simpa) V φ hφ
  refine ⟨t.val • m, (X.const V).smul_mem' t.mem hm (by rw [Form.deg_mul]; abel), fun x z l j le δ e => ?_⟩
  have := (Submodule.smul_le (P := (LinearMap.lsmul X.A _ t.val).ker)).2
    (fun a h w _ => (mul_smul t.val a w).symm.trans (Point.smul_germ (Ideal.pow_le_pow_right le (kill a h)) w))
    (mem_vanish.1 v x δ (a.smul γ x z l δ (by simpa)) j)
  rw [Form.val_mul, mul_smul, map_smul]
  exact sub_eq_zero.1 ((smul_sub ..).symm.trans this)

variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k] (smooth : X.SmoothAlong C.I)
include smooth

theorem exists_clears_frobenius (z : X.zeros J ⊆ C.Z) (l : X.G) : ∃ N : ℕ, ∀ g, ∀ᶠ e in atTop, ∀ s : X.Form, s.val ∈ X.irr ^ N →
    C.Clears (J.map (X.frobenius p e).ring) (s.val ^ p ^ e) (p ^ e • s.deg) (p ^ e • l + g) :=
  (exists_pow_range_frobenius J p (fun x h => smooth.regular x (z h)) l).imp fun _ h g =>
    (h g).mono fun _ r s m => C.clears_of _ (X.pow_mem s.mem _) (r _ m)

theorem exists_torsion_frobenius (z : X.zeros J ⊆ C.Z) : ∃ N : ℕ, ∀ e, ∀ a ∈ X.irr ^ N, ∀ T : C.Piece, X.zeros J ⊆ T.base →
    ∀ (V : Type) [AddCommGroup V] [Module k V] (m : X.A ⊗[k] V), C.toGerms m ∈ C.vanish _ T (J.map (X.frobenius p e).ring) →
      a ^ p ^ e • m ∈ (J.map (X.frobenius p e).ring • ⊤ : Submodule X.A _) :=
  (exists_pow_ker_frobenius J p fun x h => smooth.regular x (z h)).imp fun _ h e a ha T base V _ _ m v => mem_smul_of_coord fun i => by
    rw [map_smul]
    exact h a ha e _ (toH_eq_zero.2 ((toGerms_mem_vanish_iff (by simpa)).1 (mapGerms_mem_vanish ((X.constBasis V).coord i) v)))

end RamanujanBound.Variety.Covering

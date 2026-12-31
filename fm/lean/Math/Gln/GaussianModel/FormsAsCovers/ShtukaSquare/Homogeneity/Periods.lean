import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Homogeneity.Chains

noncomputable section
namespace FormsAsCovers.Blur.Homog
open Grand Chain 𝔸 MeasureTheory Set Filter Topology NumberField Hodge
open Matrix hiding vec
open GaussianFoundations.Ideles (Adele Place)
open scoped Pointwise

variable {n : ℕ} [HasField n] {v : Place (Fld n)} {Λ L : Set (Vectors v)} {φ : Test (Fin n) ℝ}

theorem exists_isAt (y : Vectors v) : ∃ x, IsAt v x ∧ component v x = y := by
  classical
  have ex (t : v.adicCompletion (Fld n)) : ∃ z : Adele (Fld n), GaussianFoundations.Ideles.arch z = 0 ∧
      ∀ w, GaussianFoundations.Ideles.ev w z = Pi.single (M := fun w : Place (Fld n) => w.adicCompletion (Fld n)) v t w :=
    ⟨(0, RestrictedProduct.single (fun w : Place (Fld n) => w.adicCompletionIntegers (Fld n)) v t), map_zero (InfiniteAdeleRing.ringEquiv_mixedSpace (Fld n)), fun _ => rfl⟩
  choose z arch ev using ex
  exact ⟨adelicCoordinates n fun j => z (y j), ⟨by simp [real_adelicCoordinates, arch, ← Pi.zero_def], fun w o => by simp [component_acoord, ev, o, Pi.zero_def]⟩, by simp [component_acoord, ev]⟩

theorem IsCell.exists_larger (f : IsCell Λ φ) (l : IsLattice Λ) (k : IsLattice L) (sub : Λ ⊆ L) {T : Submodule ℝ (Test (Fin n) ℝ)}
    (t : ∀ u, real u = 0 → Test.translate u φ ∈ T) : ∃ ψ ∈ T, IsCell L ψ := by
  obtain ⟨H, rfl⟩ := l.group
  obtain ⟨K, rfl⟩ := k.group
  let Q := K ⧸ H.addSubgroupOf K
  have : CompactSpace K := isCompact_iff_compactSpace.1 k.isCompact
  have : Finite Q := AddSubgroup.quotient_finite_of_isOpen _ (l.isOpen.preimage continuous_subtype_val)
  have := Fintype.ofFinite Q
  choose u at_ e using fun q : Q => exists_isAt q.out.1
  have mem (y : K) (q : Q) : y.1 - component v (u q) ∈ H ↔ (y : Q) = q := by
    rw [e]; conv_rhs => rw [← q.out_eq', QuotientAddGroup.eq_iff_sub_mem]
    rfl
  let ψ := ∑ q, Test.translate (u q) φ
  have app (x) : ψ x = ∑ q, φ (x - u q) := by simp [ψ]
  have ind (x) (m : IsAt v x) : ψ x = (K : Set _).indicator 1 (component v x) := by
    simp only [app, f.apply (isAt_sub m (at_ _)), map_sub]
    by_cases p : component v x ∈ K
    · rw [Fintype.sum_eq_single ((⟨_, p⟩ : K) : Q) fun q o => indicator_of_notMem (mt (mem ⟨_, p⟩ q).1 o.symm) _,
        indicator_of_mem (SetLike.mem_coe.2 ((mem ⟨_, p⟩ _).2 rfl)), indicator_of_mem p]; rfl
    · rw [indicator_of_notMem p]
      exact Finset.sum_eq_zero fun q _ => indicator_of_notMem (fun o => p (by simpa [e] using K.add_mem (sub o) q.out.2)) _
  have per {x} (m : IsAt v x) (p : component v x ∈ K) : Function.Periodic ψ x := fun y => by
    rw [app, app]
    refine (Fintype.sum_equiv (Equiv.addRight ((⟨_, p⟩ : K) : Q)) _ _ fun q => ?_).symm
    rw [← f.periodic (isAt_sub (isAt_add (at_ q) m) (at_ (q + (⟨_, p⟩ : K))))
      (by rw [map_sub, map_add, e q]; exact (mem (q.out + ⟨_, p⟩) (q + (⟨_, p⟩ : K))).2 (by simp [Q])) (y - u q)]
    congr 1; simp; abel
  have zero : ψ 0 = 1 := by simpa using ind 0 ⟨rfl, by simp⟩
  refine ⟨ψ, sum_mem fun q _ => t _ (at_ q).1, zero, fun x m => by rw [ind x m, zero, one_mul], fun η => ?_, per⟩
  by_contra! neg
  refine neg.not_ge ?_
  simp only [ψ, map_sum, Test.sum_apply]
  refine Finset.sum_nonneg fun q _ => (f.nonneg η).trans (mirror_translate_of_psi ?_ φ).ge
  have p := per (at_ q) (e q ▸ q.out.2)
  have := mirror_wave_eq_mul (u := u q) (φ := ψ) η
  rw [show secondDifference₃ (u q) ψ = 0 by ext y; rw [secondDifference_apply, p y, p.sub_eq, Test.zero_apply]; ring, map_zero] at this
  have re := sub_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_right neg.ne)
  exact Circle.ext (Complex.ext re.symm (Complex.abs_re_eq_norm.1 (by simp [← re])))

variable (good : (latticeDenominator n : 𝓞 (Fld n)) ∉ v.asIdeal)
include good

theorem exists_cell_mem (l : IsLattice L) {T : Submodule ℝ (Test (Fin n) ℝ)} (t : ∀ (g : GL (Fin n) 𝔸) u, real u = 0 → Test.translate u (g • bell n) ∈ T) :
    ∃ φ ∈ T, IsCell L φ := by
  obtain ⟨ε, p, ball⟩ := Metric.isOpen_iff.1 l.isOpen 0 (by obtain ⟨H, rfl⟩ := l.group; exact zero_mem H)
  obtain ⟨a, small⟩ : ∃ a : (Fld n)ˣ, ‖FinitePlace.embedding v a.1‖ < ε := by
    obtain ⟨a, m, z⟩ := (Submodule.ne_bot_iff _).1 v.ne_bot
    obtain ⟨j, l⟩ := exists_pow_lt_of_lt_one p ((FinitePlace.norm_lt_one_iff_mem (Fld n) v a).2 m)
    exact ⟨.mk0 ((a : Fld n) ^ j) (by simp [z]), by rwa [Units.val_mk0, map_pow, norm_pow]⟩
  have f := (widen_one (bell n) ▸ hasFactor_bell good one_ne_zero).mult a
  have zero : (multGL n a • bell n) 0 = 1 := by rw [Test.act_apply, mulVec_zero, bell_zero]
  refine IsCell.exists_larger ⟨zero, f, (isTheta_bell.act _).mirror_nonneg, fun {x} m k y => ?_⟩
    ((latticeOf_one (v := v) ▸ isLattice_of 1).smul ((map_ne_zero _).2 a.ne_zero)) l (smul_set_subset_iff.2 fun y m => ball ?_) (t _)
  · have e := f x m
    rw [zero, indicator_of_mem k, Test.act_apply, bell_apply] at e
    have : finite ((multGL n a)⁻¹.1 *ᵥ x) ∈ lattice (Fin n) 1 := by_contra fun o => by simp only [o, ↓reduceIte] at e; simp at e
    simp only [Test.act_apply, bell_apply, mulVec_add, map_add, (real_mulVec_eq_zero _).2 m.1, add_zero]
    classical exact if_congr (by rw [map_add]; exact add_mem_cancel_right this) rfl rfl
  · rw [mem_ball_zero_iff, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) m).trans_lt small

theorem exists_cell (l : IsLattice L) : ∃ φ, IsCell L φ := (exists_cell_mem good l (T := ⊤) fun _ _ _ => trivial).imp fun _ => And.right

theorem exists_period (l : IsStable L) {a : (Fld n)ˣ} {ξ y} (m : y ∈ L) (e : ξ ⬝ᵥ y = (FinitePlace.embedding v a.1)⁻¹) : ∃ ψ, IsPeriod a L ξ ψ := by
  obtain ⟨φ, f⟩ := exists_cell good (l.isStable_integralSublattice ξ).1
  obtain ⟨u, k, rfl⟩ := exists_isAt y
  exact ⟨_, φ, u, f, k, m, e, rfl⟩

end FormsAsCovers.Blur.Homog

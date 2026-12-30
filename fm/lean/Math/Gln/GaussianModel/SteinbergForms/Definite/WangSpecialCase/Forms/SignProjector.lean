import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Forms.TraceModuli
import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Forms.TestFunction
import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Forms.NormSurjectivity
namespace SteinbergForms.Definite.Wang.Signs
open Crossing Filter Topology GaussianFoundations.Ideles MeasureTheory Module Forms ComplexConjugate
variable [Datum] {U : Wide} {V₀ W V : Subgroup (Full D)ˣ} {e : LeafGroup → ℝ} {a : Place F → ℂ} {φ ψ : auto} {k : (Full D)ˣ} {N : ℕ} {S T : Finset (Place F)}

theorem exists_nest (U : Wide) {p : (Full D)ˣ → Prop} (d : ∀ᶠ h in deeply, p h) : ∃ V, Nest U.group V ∧ ∀ h ∈ V, p h := by
  obtain ⟨M, pos, all⟩ := deeply_iff.1 (d.and (deeply_iff.2 U.level))
  have := U.finite pos
  obtain ⟨V, mem⟩ : ∃ V : Subgroup (Full D)ˣ, ∀ {h}, h ∈ V ↔ ∀ w ∈ U.group, w⁻¹ * h * w ∈ steady M :=
    ⟨⨅ w ∈ U.group, (steady M).comap (MulAut.conj w).symm.toMonoidHom, by simp⟩
  replace all (h) (m : h ∈ V) := @all h (by simpa using mem.1 m 1 (one_mem _))
  refine ⟨V, ⟨fun h m => (all h m).2, fun a b => mem.2 fun w c => by simpa [mul_assoc] using mem.1 b _ (mul_mem a c), ?_⟩, fun h m => (all h m).1⟩
  filter_upwards [eventually_all.2 fun q : U.group ⧸ (steady M).subgroupOf U.group => (tendsto_conj q.out.1⁻¹).eventually (deeply_steady pos)] with h all
  refine mem.2 fun w m => ?_
  obtain ⟨s, o⟩ := QuotientGroup.mk_out_eq_mul ((steady M).subgroupOf U.group) ⟨w, m⟩
  have k : s.1.1 ∈ steady M := s.2
  simpa only [o, Subgroup.coe_mul, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]
    using mul_mem (mul_mem k (all (QuotientGroup.mk ⟨w, m⟩))) (inv_mem k)

theorem deeply_powers : ∀ᶠ h in deeply, h ∈ powers := by
  refine deeply_of (((eventually_all_finset primesOverEll).2 fun v _ => ?_).mono fun k (m : k ∈ powers) _ z _ => mul_mem (fun v _ => ⟨Away.fin v (Finset.notMem_empty v) z, by simp⟩) m)
  have : CharZero (v.adicCompletion F) := charZero_of_injective_algebraMap (algebraMap F _).injective
  exact (Continuous.tendsto' (f := fun h : (Full D)ˣ => Away.fin v (Finset.notMem_empty v) (unitReducedNorm h).1) (by fun_prop) 1 _ (by simp))
    (((hasStrictDerivAt_pow n (1 : v.adicCompletion F)).map_nhds_eq (mul_ne_zero (Nat.cast_ne_zero.2 n_ne_zero) (by simp))).ge range_mem_map)

theorem above_le (ell : ∀ v ∈ T, v ∉ primesOverEll) (spare : U.P.place ∉ T) : above T ≤ averagingAdeleSubgroup U ⊓ powers := Finset.sup_le fun v m => by
  rintro _ ⟨g, rfl⟩
  have one (w) (l : w ∈ primesOverEll) : Away.fin w (Finset.notMem_empty w) (unitReducedNorm (Addr.unitAt v (Finset.notMem_empty v) g)).1 = 1 := by
    rw [val_unitNrd, ← Addr.reducedNorm_finiteComponent, Addr.fin_unitAt_ne _ _ (ne_of_mem_of_not_mem l (ell v m)), map_one]
  refine ⟨⟨⟨fun w l => by rw [one w l, norm_one], flat_of ?_⟩, MonoidHom.ker_le_comap _ _ (Units.ext (.trans ((U.P.isAt_split _).mat_eq_iff.2 ?_) (map_one _)))⟩,
    fun w l => ⟨1, by rw [one w l, one_pow]⟩⟩
  · rw [Addr.val_unitAt, map_add, realMat_eq_zero.2 (Addr.single_mem_finite ..)]; simp
  · rw [Addr.fin_unitAt_ne _ _ (ne_of_mem_of_not_mem m spare).symm, map_one]

theorem exists_above {ι : Type} [Finite ι] {g : ι → (Full D)ˣ} (m : ∀ i, g i ∈ ⨆ v ∉ S, (Addr.unitAt v (Finset.notMem_empty v)).range) :
    ∃ T, (∀ v ∈ T, v ∉ S) ∧ ∀ i, g i ∈ above T := by
  classical
  let H : Subgroup (Full D)ˣ := ⟨⟨⟨{g | ∀ᶠ T in atTop, g ∈ above (T \ S)}, fun a b => (Eventually.and a b).mono fun _ h => mul_mem h.1 h.2⟩,
    Eventually.of_forall fun _ => one_mem _⟩, fun a => Eventually.mono a fun _ => inv_mem⟩
  obtain ⟨T, h⟩ := (eventually_all.2 fun i => iSup₂_le (a := H) (fun v o g m => (eventually_ge_atTop {v}).mono fun T l =>
    Finset.le_sup (f := fun v => (Addr.unitAt (B := D) v (Finset.notMem_empty v)).range) (Finset.mem_sdiff.2 ⟨Finset.singleton_subset_iff.1 l, o⟩) m) (m i)).exists
  exact ⟨_, fun _ m => (Finset.mem_sdiff.1 m).2, h⟩

theorem exists_op (t : IsTest U e) (pos : N ≠ 0) (sub : Adelic.level D ∅ N ≤ U.group) (m : op e φ ∈ ofLevel N) : ∃ ψ ∈ ofLevel N, op e ψ = op e φ := by
  have := finite_forms t pos
  rw [← op_eq t] at this
  have onto {X : Type} [AddCommGroup X] [Module ℂ X] (L : End ℂ X) (W : Submodule ℂ X) [FiniteDimensional ℂ W] (mem : ∀ x ∈ W, L x ∈ W) (inj : ∀ x ∈ W, L x = 0 → x = 0) :
      Set.SurjOn L W W := (LinearMap.injOn_iff_surjOn mem).1 (LinearMap.disjoint_ker_iff_injOn.1 (LinearMap.disjoint_ker.2 inj))
  refine (onto (X := auto) (op e) ((op e).range ⊓ ofLevel N) (fun φ m => ⟨⟨φ, rfl⟩, mem_ofLevel.2 (op_mem t sub (mem_ofLevel.1 m.2))⟩) ?_ ⟨⟨φ, rfl⟩, m⟩).imp fun _ m => ⟨m.1.2, m.2⟩
  rintro _ ⟨⟨φ, rfl⟩, -⟩ z
  exact eq_zero_of_dot (by rw [op_dot t, z, map_zero])

namespace Stage
variable (A : Stage N a U.group V₀ W V S T) (le : W ≤ averagingAdeleSubgroup U) (t : IsTest U e)

@[reducible] noncomputable def wide : Wide where
  group := W
  le_units _ m := (le m).1.1
  level := deeply_iff.1 (A.level.mono fun _ m => A.le m)
  finite pos := ⟨Subgroup.relIndex_ne_zero_trans (U.finite pos).1 A.finite⟩
  onto c := let ⟨_, m, e⟩ := U.onto c; (A.norms m).imp fun _ => .imp_right fun o => (congrArg (fun z => (QuotientGroup.mk (Away.idele z) : Class F)) o).trans e
  real r m := Coordinates.conj_incl (plain_of_mem_averagingSubgroup (le m)) r
  p := U.p
  P := U.P
  iwahori m := (le m).2.elim fun c i => ⟨c.1, i⟩

include A t

theorem op_level (sub : Adelic.level D ∅ N ≤ U.group) (keeps : ∀ h ∈ Adelic.level D ∅ N, Keeps e h) (f : φ ∈ fixedBy V) : op e φ ∈ ofLevel N := mem_ofLevel.2 fun k m => by
  obtain ⟨v, l, eq⟩ := A.levels m
  rw [← div_mul_cancel k v, shift_mul, shift_op t (sub l.2), f v l.1]
  exact shift_period t ((keeps _ (div_mem m l.2)).2 ⟨k / v, (MonoidHom.div_mem_ker_iff _).2 eq.symm⟩ rfl) φ

include le

theorem exists_seen (f : IsForm a φ.1) (sub : V₀ ≤ U.group) (fix : φ ∈ fixedBy V₀) (ne : op e φ ≠ 0)
    (swap : ∀ h ∈ averagingAdeleSubgroup U, ∀ ψ, dot (op e ψ) (op e (shift h φ)) = dot (op e ψ) (shift h (op e φ))) :
    ∃ ψ ∈ translates φ ⊓ fixedBy V, ∃ χ ∈ fixedBy V, dot χ (op e ψ) ≠ 0 := by
  obtain ⟨ι, _, h, inside, mean⟩ := A.mean
  obtain ⟨inv, zero⟩ := mean _ (op_mem t sub fix)
  replace swap (ψ) : dot (op e ψ) (op e (∑ i, shift (h i) φ)) = dot (op e ψ) (∑ i, shift (h i) (op e φ)) := by simp only [map_sum, swap _ (le (A.le (inside _)))]
  refine ⟨_, ⟨sum_mem fun _ _ => shift_mem _, (mean φ fix).1⟩, _, inv, fun z => ne (zero (val_op t.isFinite.integrable φ ▸ isForm_act t f) (eq_zero_of_dot ?_))⟩
  replace z := eq_zero_of_dot ((swap _).trans (by rw [← conj_dot, z, map_zero]))
  rw [map_sum dot, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [dot_shift, inv _ (inv_mem (inside i)), ← swap, z, map_zero]

theorem exists_gives {ι : Type} [Fintype ι] {c : ι → ℝ} {g : ι → (Full D)ˣ} (mem : ∀ i, g i ∈ above T ⊓ averagingAdeleSubgroup U)
    (hecke : ∀ φ ∈ fixedBy V, ∑ i, (c i : ℂ) • shift (g i) (op e φ) = shift k (op e φ)) : ∃ f, Gives U e V (fun φ ψ => dot φ (op e ψ + shift k (op e ψ))) f := by
  have i := t.isFinite.integrable
  have this (j) : ∃ s : NormOneGroup D FullAdeleRing, s.1 ∈ averagingAdeleSubgroup U ∧ ∀ φ ∈ fixedBy V, ∀ ψ, dot φ (shift s.1 ψ) = dot φ (shift (g j) ψ) :=
    let ⟨v, m, e⟩ := A.full (mem j).1
    ⟨⟨v⁻¹ * g j, (MonoidHom.eq_iff _).1 e.symm⟩, mul_mem (inv_mem (le (A.le m))) (mem j).2, fun φ f ψ => by rw [shift_mul, ← dot_shift, f v m]⟩
  choose s calm eq using this
  have int (j) := (i.comp_mul_left (Full.toGc (s j))⁻¹).smul (c j)
  refine ⟨e + ∑ j, c j • fun u => e ((Full.toGc (s j))⁻¹ * u), add_mem self_mem_moves (sum_mem fun j _ => Submodule.smul_mem _ _ ?_), 1, one_pos, fun φ f ψ f' => ?_⟩
  · convert moves_flip t (moves_right self_mem_moves (calm j)) using 2; rw [← t.symm]; simp
  rw [op_add i (integrable_finsetSum' _ fun j _ => int j), op_sum int, ← hecke ψ f']
  simp only [op_smul (i.comp_mul_left _), LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, op_left i, map_add, map_sum, map_smul, eq _ φ f,
    Complex.ofReal_one, one_mul]

theorem exists_isSignSelectingTest (s : k ∈ quiet) (square : ∀ φ : auto, Fixed φ.1 → shift k (shift k φ) = φ) (sign : ∀ φ, shift k φ = φ → Unsigned φ.1) {f}
    (G : Gives U e V (fun φ ψ => dot φ (op e ψ + shift k (op e ψ))) f) :
    ∃ f, IsSignSelectingTest (A.wide le) V f ∧ ∀ φ ∈ fixedBy V, ∀ ψ ∈ fixedBy V, shift k ψ = ψ → op f ψ = 0 → dot φ (op e ψ) = 0 := by
  have self {φ : auto} (f : Fixed φ.1) (ψ) : dot φ (shift k ψ) = dot (shift k φ) ψ := by
    conv_lhs => rw [← square φ f, dot_shift, ← shift_mul, inv_mul_cancel, map_one]
    rfl
  obtain ⟨f, ⟨⟨mem, c, pos, eq⟩, per, symm⟩, keeps⟩ := G.exists_mean t A.1 le (fun pos => ((A.wide le).finite pos).1)
    (fun φ ψ => by rw [conj_dot, map_add, LinearMap.add_apply, ← self (fixed_op t ψ), op_dot t, op_dot t, shift_op_comm t s, map_add]) fun h m φ f ψ f' => by
      obtain ⟨v, i, u⟩ := A.factor m
      rw [← A.shift_mem m f _ (inv_mem i), ← A.shift_mem m f' _ (inv_mem i), ← shift_mul, ← shift_mul, ← shift_op t u, shift_comm (fixed_op t ψ) s, ← map_add,
        dot_shift, ← shift_mul, inv_mul_cancel, map_one]; rfl
  have r := isRough t mem
  have test : IsTest (A.wide le) f := ⟨r.1.1, r.1.2, r.finite, symm, fun u m => keeps ⟨_, m⟩ u, r.twist, r.central,
    (level_of r.smooth).imp fun _ => .imp_right fun l u g m => (l m).2 g rfl u, r.support, r.iwahori_support, r.iwahori_level⟩
  refine ⟨f, ⟨test, per, fun {φ} m => sign _ (sub_eq_zero.1 (eq_zero_of_dot ?_))⟩, fun φ x ψ y fix z => ?_⟩
  · have x := op_mem test A.le m
    have y : shift k (op f φ) ∈ fixedBy V := fun v m => by rw [← shift_comm (fixed_op test φ) s, x v m]
    have : dot (shift k (op f φ)) (op f φ) = dot (op f φ) (op f φ) := by
      rw [eq _ x _ m, eq _ y _ m]; beta_reduce
      rw [← self (fixed_op test φ), map_add (shift k), square _ (fixed_op t φ), add_comm]
    simp only [map_sub, LinearMap.sub_apply, self (fixed_op test φ), ← self (fixed_op test φ) (shift k _), square _ (fixed_op test φ), this, sub_self]
  · simpa [z, shift_op_comm t s, fix, pos.ne'] using eq φ x ψ y

end Stage
end SteinbergForms.Definite.Wang.Signs

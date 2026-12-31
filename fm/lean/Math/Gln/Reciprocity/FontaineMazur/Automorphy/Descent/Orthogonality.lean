import Gln.Reciprocity.FontaineMazur.Automorphy.Completion.DirichletMeans
import Gln.Reciprocity.FontaineMazur.Automorphy.CuspForms.AdelicModels
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Main

noncomputable section

open NumberField Filter Topology
open scoped ComplexConjugate

namespace FontaineMazurTheory.Automorphy.Completion.Descent

open Character Character.Euler

variable {F : Type} [Field F] [NumberField F]

def satake (f : RamanujanSelberg.Form F) : System F := fun v => Classical.epsilon (RamanujanSelberg.Sat v f.φ)

def trace (f : RamanujanSelberg.Form F) (v : Place F) : ℂ := (satake f v).sum

def HasInner (x y : Place F → ℂ) (m : ℝ) : Prop :=
  PrimeMean (fun p => (∑ v ∈ primesAbove F {p} with residueDegree v = 1, x v * conj (y v)).re) m

variable {f g : RamanujanSelberg.Form F} {v : Place F} {a : Multiset ℂ} {x y y' : Place F → ℂ} {m : ℝ}

theorem satake_eq (h : RamanujanSelberg.Sat v f.φ a) : satake f v = a := by
  obtain ⟨π, α, -, sat⟩ := Bridges.exists_cusp f.pos f.cusp
  exact (sat v _ (Classical.epsilon_spec ⟨a, h⟩)).2.symm.trans (sat v a h).2

theorem eventually_sat (h : f.IsTemperedAtAlmostAllPlaces) : ∀ᶠ v in cofinite, RamanujanSelberg.Sat v f.φ (satake f v) ∧ ∀ z ∈ satake f v, ‖z‖ = 1 :=
  Eventually.mono h fun _ ⟨_, k⟩ => (satake_eq k.1).symm ▸ k

namespace HasInner

theorem symm (h : HasInner x y m) : HasInner y x m := PrimeMean.congr h (.of_forall fun p _ => by simp [mul_comm])

theorem congr (h : HasInner x y m) (eq : ∀ᶠ v in cofinite, residueDegree v = 1 → y v = y' v) : HasInner x y' m :=
  PrimeMean.congr h ((eventually_above eq).mono fun p k _ => congrArg _ (Finset.sum_congr rfl fun v hv => by
    rw [Finset.mem_filter, mem_primesAbove_singleton] at hv
    rw [k v hv.1 hv.2]))

theorem sum {ι : Type} [Fintype ι] {y : ι → Place F → ℂ} {m : ι → ℝ} (h : ∀ i, HasInner x (y i) (m i)) :
    HasInner x (fun v => ∑ i, y i v) (∑ i, m i) :=
  (PrimeMean.sum .univ fun i _ => h i).congr (.of_forall fun p _ => by
    rw [← Complex.re_sum, Finset.sum_comm]; simp only [map_sum, Finset.mul_sum])

theorem const_mul (h : HasInner x y m) (c : ℝ) : HasInner x (fun v => c * y v) (c * m) :=
  (PrimeMean.const_mul h c).congr (.of_forall fun p _ => by
    simp only [← Complex.re_ofReal_mul, Finset.mul_sum, map_mul, Complex.conj_ofReal, mul_left_comm])

end HasInner

private def Has {n : ℕ} (π : AutomorphicRepresentationsGL.Cusp F (Fin n)) (α : Place F → Fin n → ℂ) (Z : System F) : Prop :=
  0 < n ∧ π.Unitary ∧ ∀ᶠ v in cofinite, AutomorphicRepresentationsGL.HeckeM (π.loc v) (α v) ∧ AutomorphicRepresentationsGL.ms (α v) = Z v ∧ ∀ z ∈ Z v, ‖z‖ = 1

private theorem exists_has (h : f.IsTemperedAtAlmostAllPlaces) : ∃ (π : AutomorphicRepresentationsGL.Cusp F (Fin f.n)) (α : _), Has π α (satake f) := by
  obtain ⟨π, α, unitary, sat⟩ := Bridges.exists_cusp f.pos f.cusp
  exact ⟨π, α, f.pos, unitary, (eventually_sat h).mono fun v k => ⟨(sat v _ k.1).1, (sat v _ k.1).2, k.2⟩⟩

private theorem multisetOf_inv {n : ℕ} (α : Fin n → ℂ) : AutomorphicRepresentationsGL.ms α⁻¹ = (AutomorphicRepresentationsGL.ms α).map (·⁻¹) := (Multiset.map_map (·⁻¹) α _).symm

private theorem inner_aux {n n' : ℕ} {π : AutomorphicRepresentationsGL.Cusp F (Fin n)} {π' : AutomorphicRepresentationsGL.Cusp F (Fin n')} {α α'} {Z Z' : System F} (h : Has π α Z)
    (h' : Has π' α' Z') : (RankinSelbergTheory.Du π π'.dual 0 → Z =ᶠ[cofinite] Z' ∧ HasInner (fun v => (Z v).sum) (fun v => (Z' v).sum) 1) ∧
      (¬RankinSelbergTheory.Du π π'.dual 0 → HasInner (fun v => (Z v).sum) (fun v => (Z' v).sum) 0) := by
  classical
  obtain ⟨S, hS⟩ := (eventually_cofinite.1 (h.2.2.and h'.2.2)).exists_finset
  have good (v) (hv : v ∉ S) := not_not.1 (mt (hS v).2 hv)
  have sat : RankinSelbergTheory.Sat π S α := fun v hv => (good v hv).1.1
  obtain ⟨γ, dual, hγ⟩ := RankinSelbergTheory.HeckeEigenvalueBound.sat_dual (π := π') (S := S) (α := α') fun v hv => (good v hv).2.1
  let cut (Z : System F) : System F := fun v => if v ∈ S then 0 else Z v
  have bounded {n} {α : Place F → Fin n → ℂ} {Z : System F} (k : ∀ v ∉ S, AutomorphicRepresentationsGL.ms (α v) = Z v ∧ ∀ z ∈ Z v, ‖z‖ = 1) : IsBounded n (cut Z) := by
    constructor <;> intro v <;> simp only [cut] <;> split_ifs with hv
    exacts [n.zero_le, by simp [← (k v hv).1, AutomorphicRepresentationsGL.ms], by simp, fun z hz => ((k v hv).2 z hz).le]
  replace bounded := (bounded fun v hv => (good v hv).1.2).product (bounded fun v hv => (good v hv).2.2).conjugate
  have key {L G : ℂ → ℂ} (m : ℕ) (euler : RankinSelbergTheory.IsPartialRankinSelbergL S α γ L) (cont : ContinuousAt G 1) (ne : G 1 ≠ 0)
      (eq : ∀ s : ℂ, 1 < s.re → G s = (s - 1) ^ m * L s) : HasInner (fun v => (Z v).sum) (fun v => (Z' v).sum) m := by
    have order : HasOrder (product (cut Z) (conjugate (cut Z'))) m := by
      refine primeMean_of_tendsto bounded.sumsLE ne (((cont.tendsto.comp (Complex.continuous_ofReal.tendsto 1)).mono_left
        nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall fun s hs => (eq s hs).trans (congrArg _ ((euler s hs).unique ?_))))
      refine (((Subtype.val_injective (p := (· ∉ S))).hasProd_iff fun v hv => ?_).2
        (hasProd_fieldSums (s := s) bounded.1 bounded.2 hs)).congr_fun fun ⟨v, hv⟩ => ?_
      · simp [product, cut, show v ∈ S by simpa using hv]
      have e : conjugate (cut Z') v = AutomorphicRepresentationsGL.ms (γ v) := by
        rw [conjugate, show cut Z' v = Z' v from if_neg hv, hγ v hv, multisetOf_inv, (good v hv).2.2.1]
        exact Multiset.map_congr rfl fun z hz => (Complex.inv_eq_conj ((good v hv).2.2.2 z hz)).symm
      simp only [Function.comp_apply, product, e]
      simp only [cut, if_neg hv, ← (good v hv).1.2.1, AutomorphicRepresentationsGL.ms, Multiset.map_bind,
        Multiset.prod_bind, Multiset.map_map, RankinSelbergTheory.eul, ← Finset.prod_inv_distrib]
      rfl
    refine PrimeMean.congr (order.congr (Z' := product Z (conjugate Z'))
      (S.eventually_cofinite_notMem.mono fun v hv => by simp only [product, conjugate, cut, if_neg hv])) (.of_forall fun p _ => ?_)
    rw [fieldSums_one]
    congr 2; ext v
    simp [product, conjugate, Multiset.sum_map_mul_left, Multiset.sum_map_mul_right, map_multiset_sum]
  obtain ⟨entire, pole⟩ := RankinSelbergTheory.Main.part F n n' π π'.dual S α γ h.1 h'.1 h.2.1 (RankinSelbergTheory.EqualRankIntegral.dual_unit h'.2.1) sat dual
  refine ⟨fun du => ⟨?_, ?_⟩, fun no => ?_⟩
  · obtain ⟨rfl, e⟩ := du
    obtain ⟨δ, dual', hδ⟩ := RankinSelbergTheory.HeckeEigenvalueBound.sat_dual sat
    rw [show π'.dual = π.dual by simpa [AutomorphicRepresentationsGL.twAbs_zero] using e] at dual
    filter_upwards [S.eventually_cofinite_notMem] with v hv
    have := RankinSelbergTheory.GammaVerticalStrips.ms_eq_of_heckeM (dual' v hv) (dual v hv)
    rw [hδ v hv, hγ v hv, multisetOf_inv, multisetOf_inv, (good v hv).1.2.1, (good v hv).2.2.1] at this
    exact Multiset.map_injective inv_injective this
  · obtain ⟨G, L, diff, -, euler, ne, eq⟩ := pole 0 du
    exact mod_cast key 1 euler (diff 1).continuousAt (ne 1 le_rfl) (by simpa using eq)
  by_cases! twist : ∃ t, RankinSelbergTheory.Du π π'.dual t
  · obtain ⟨t, du⟩ := twist
    have t0 : t ≠ 0 := fun e => no (e ▸ du)
    obtain ⟨G, L, diff, -, euler, ne, eq⟩ := pole t du
    exact mod_cast key (G := fun s => G s / (s - 1 - t * .I)) 0 euler ((diff 1).continuousAt.div (by fun_prop) (by simpa))
      (div_ne_zero (ne 1 le_rfl) (by simpa)) fun s hs => by
        rw [eq s hs, mul_div_cancel_left₀ _ (Complex.ne_zero_of_re_pos (by simpa)), pow_zero, one_mul]
  · obtain ⟨L, diff, -, euler, ne⟩ := entire twist
    exact mod_cast key 0 euler (diff 1).continuousAt (ne 1 le_rfl) (by simp)

theorem hasInner_self (hf : f.IsTemperedAtAlmostAllPlaces) : HasInner (trace f) (trace f) 1 :=
  let ⟨_, _, h⟩ := exists_has hf
  ((inner_aux h h).1 ⟨rfl, by simp [AutomorphicRepresentationsGL.twAbs_zero]⟩).2

theorem exists_hasInner (hf : f.IsTemperedAtAlmostAllPlaces) (hg : g.IsTemperedAtAlmostAllPlaces) :
    ∃ m ≥ 0, HasInner (trace f) (trace g) m ∧ (m ≠ 0 → satake f =ᶠ[cofinite] satake g) := by
  obtain ⟨π, α, h⟩ := exists_has hf
  obtain ⟨π', α', h'⟩ := exists_has hg
  by_cases du : RankinSelbergTheory.Du π π'.dual 0
  · exact ⟨1, zero_le_one, ((inner_aux h h').1 du).2, fun _ => ((inner_aux h h').1 du).1⟩
  · exact ⟨0, le_rfl, (inner_aux h h').2 du, by simp⟩

end FontaineMazurTheory.Automorphy.Completion.Descent

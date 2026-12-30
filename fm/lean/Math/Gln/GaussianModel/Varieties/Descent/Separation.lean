import Gln.GaussianModel.Varieties.Descent.SmoothingInjectivity
import Gln.GaussianModel.Varieties.Descent.EulerCharacteristic
import Gln.GaussianModel.Varieties.Descent.FiniteFunctorFamily
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2000
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent Filter
open GaussianFoundations (Site)
variable {F R ι : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {S : Blocks} [Nonempty S.ι] {γ : Germs F R} {K : Smoother R S} {B : Heart.Bundle R S.width}
  (P : Probe B γ.n K.len) (A : Arm γ K P.v) {l : Frame} (d : Disjoint P.sites (.range l)) (off : Disjoint (P.sites ∪ .range l) (.range A.frame))
local notation "𝕌" => UltraPower R γ.filter

include d off in
theorem Probe.fits {a₀ W} (w : IsWild γ a₀ l W) (e : ∀ a : ℤ, 1 ≤ a → a + S.width < K.high → (P.v.var γ.filter).Exact (P.wild W) a) : A.Fits (P.sites ∪ .range l) (P.wild W) := by
  have sub : P.v.sites ⊆ P.sites := fun _ m => .inl (.inl m)
  have lies : Lies (P.sites ∪ .range l) (P.wild W) := lies_inf ((lies_of_keeps P.countable fun _ o => let ⟨_, e, l⟩ := exists_lift P.countable o
    e ▸ keeps_lim fun i => (P.off_keeps (l i)).1).mono Set.subset_union_left)
      (lies_meet (γ' := γ.all) w.1 (fun c => ((P.v.lies_mark _).apply c).mono (sub.trans Set.subset_union_left)) fun c m a => (w.lies c m a).mono Set.subset_union_right)
  refine ⟨sub.trans Set.subset_union_left, off, inferInstance, lies, sup_le (fun x m => keeping_inf ?_ (keeps_meet (γ' := γ.all) (P.v.actions_keep A.apart · m) w.lies (P.v.actions_lies m)
    ((d.mono_left sub).union_left (off.mono_left le_sup_right).symm))) fun _ o => keeps_apart (lies.apart o off), e⟩
  refine sup_le (α := Subring 𝕌) (limRing_le _ (fun i => Set.union_subset P.forms_keep fun _ o => (P.off_keeps (Lies.mono o (off.mono_left le_sup_left).subset_compl_left)).1)
    fun _ => keeps_lim) (Subring.closure_le.2 ?_) m
  rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩); exacts [keeps_lim fun _ => P.forms_keep ⟨1, _, axis_mem .., rfl⟩, keeps_lim fun _ => P.e_keeps]

variable [RamanujanBound.IsHard (lin R)] [AlgClosed R] [RamanujanBound.IsHard (lin F)] [γ.HasSections] {Z : RamanujanBound.Variety Qbar} [Embedded Z S]

variable (γ Z) in
omit [Nonempty S.ι] in
theorem exists_wild_basis : ∃ (n : ℕ) (V : Fin n → Problem S 𝕌 Unit), (∀ k, γ.all.Smooth (V k)) ∧ Submodule.span ℝ (.range (γ.all.cl Z <| V ·)) = ⊤ := by
  simpa only [γ.all.span_smooth Z, show γ.all.rational Z = ⊤ from γ.all.span_cl Z Function.surjective_id] using! exists_spanning (γ.all.cl Z) {V : Problem S 𝕌 Unit | γ.all.Smooth V}

omit P A in
theorem Arm.Fits.class_bot {v} {A : Arm γ K v} {H X} (f : A.Fits H X) {x} (c : HasClass γ.all Z (K.a + K.centre) dual ((f.slot 1).data ((1 : Sym) • X)) x) (z : X = ⊥) : x = 0 := by
  obtain ⟨n, V, sV, all⟩ := exists_wild_basis γ Z
  obtain ⟨g, lV⟩ := exists_placed (sV · |>.countable) (piece 4 A.frame)
  obtain ⟨b, lb, mV⟩ := ((eventually_ge_atTop (K.a + K.centre)).and (eventually_all.2 fun k => (sV k).eventually_dim Z (K.a + K.centre))).exists
  obtain ⟨w, ends, deg⟩ := A.exists_ends (a := fun _ => b) fun _ => Nat.cast_le.2 lb
  refine (isUnit_line Z b).mul_right_eq_zero.1 (Λ.eq_zero_of_dot fun y => (Submodule.span_le (p := (Λ.dot (γ := γ.all) _).toLinearMap.ker)).2 (Set.range_subset_iff.2 fun k =>
    dot_mul.trans ((f.dim ends deg c (fun h _ _ a b => by rw [map_smul_smul]; exact fun c => (mV k _ _ _ a b c).1) le_rfl (zone_one 4 ▸ lV k)).symm.trans ?_)) (all.ge trivial))
  rw [z, bot_inf_eq, bot_inf_eq]; simp

set_option maxHeartbeats 1600000 in
include d off in
theorem exists_dot_ne {a₀ a₁ a₂ : ℕ} (steps : ∀ (ν : Type) [Fintype ν], Steps ν γ Z K a₁ a₂) (big : a₁ + a₂ ≤ K.a) (le : K.a ≤ a₀) (tw : ∀ p, a₀ ≤ B.tw p)
    (rank : ∀ p, B.tw (p + 2) = B.tw (p + 1) → ∀ m : Matrix _ _ R, m.map (· ⊗ₜ 1) = B.cx.d (p + 1) → 0 < ∑ q ∈ .range p, (-1) ^ q * (Fintype.card (B.cx.V (q + 2)) : ℝ) + (-1) ^ p * mrank m)
    {E : ι → Problem S 𝕌 Unit} (wild : ∀ k, IsWild γ a₀ l (E k))
    (meets : ∀ k, ∀ b ≥ a₀, ∀ N, γ.all.RegularFrom a₁ N → Problem.LiesOn N (Set.range l)ᶜ →
      γ.all.dim (N ∪ E k) (fun _ => b) = Λ.dot (γ.all.cl Z N) (twisted γ.all Z b (E k)) ∧ γ.all.defect (N ∪ E k) (fun _ => b) = 0)
    (f : ∀ k, A.Fits (P.sites ∪ .range l) (P.wild (E k))) {x : ι → Λ Z γ}
    (cl : ∀ k, HasClass γ.all Z (K.a + K.centre) dual (((f k).slot 1).data ((1 : Sym) • P.wild (E k))) (Λ.cast γ γ.all (x k)))
    {ξ : Λ Z γ} (perp : ∀ y ∈ γ.rational Z, Λ.dot ξ y = 0) (ne : ξ ≠ 0) : ∃ η ≠ 0, ∀ k, Λ.dot (x k) ξ = Λ.dot η (Λ.cast γ.all γ (γ.all.cl Z (E k))) := by
  obtain ⟨n, V, sV, all⟩ := exists_wild_basis γ Z
  obtain ⟨g, lV⟩ := exists_placed (sV · |>.countable) (piece 4 A.frame)
  rw [← zone_one] at lV
  obtain ⟨r, reg⟩ := (eventually_all.2 fun k => regular_of_flat (sV k).flat).exists
  obtain ⟨b, lb, mV⟩ := ((eventually_ge_atTop (r + a₂ + K.a + K.centre)).and (eventually_all.2 fun k => (sV k).eventually_dim Z (K.a + K.centre))).exists
  obtain ⟨w, ends, deg⟩ := A.exists_ends (a := fun _ => b) fun _ => Nat.cast_le.2 (by omega)
  obtain ⟨ξ, rfl⟩ := (isUnit_line (γ := γ) Z b).dvd (a := ξ)
  obtain ⟨c, rfl⟩ : ∃ c : _ → ℝ, ∑ k, c k • Λ.cast γ.all γ (γ.all.cl Z (V k)) = ξ := (Submodule.mem_span_range_iff_exists_fun _).1 (all.ge (Submodule.mem_top (x := Λ.cast γ γ.all ξ)))
  let D z := P.sites ∪ .range l ∪ zone A.frame z
  have cD z : (D z).Countable := (P.countable.union (Set.countable_range _)).union ((Set.countable_range _).mono zone_subset)
  have into {T z z'} (h : T ⊆ zone A.frame z) (s : z ⊆ z') : T ⊆ D z' := h.trans ((zone_mono s).trans Set.subset_union_right)
  have out {T z z'} (h : T ⊆ zone A.frame z) (s : Disjoint z z') : Disjoint T (D z') := .mono_left h ((off.symm.mono_left zone_subset).union_right (zone_disjoint s))
  have mdeg : (A.m.a · + (K.centre : ℤ)) = fun _ => ((K.a + K.centre : ℕ) : ℝ) := by simp [A.m_a]
  have start : Hidden w.1 (D {0, 1, 2, 3}) (fun _ => b) Z c (fun k => w.sol id ((V k).map (g • ·))) r :=
    ⟨_, fun k => ⟨(regular_smul (X := Z) (reg k) g).1, fun c m a => (lV k c m a).mono (out subset_rfl (by decide)).subset_compl_right, rfl⟩, by
      simp only [(regular_smul (reg _) g).2]
      refine ⟨right_ne_zero_of_mul ne, fun y m => ?_⟩
      obtain ⟨y, k, rfl⟩ := (map_line Z b).ge m
      exact dot_mul.symm.trans (perp y k)⟩
  have has := mdeg ▸ A.m.has (A.m_L ▸ K.centre_mem)
  obtain ⟨N, p, ne, -⟩ := Steps.chain (steps _) big A.first (D' := D ∅) (Steps.chain (steps _) big A.second (D' := D {0, 1}) start (by omega) (by omega) (by simp) (deg ▸ w.has (ends.len ▸ K.centre_mem)) has
    (Set.union_subset (into ends.sites.subset (by decide)) (Set.union_subset (into A.second_sites (by decide)) (Set.union_subset_union_right _ zone_mono))) (cD _)
    (.union_right (.mono ends.sites.le A.second_sites zone_disjoint) (out ends.sites.subset (by decide))) (out A.second_sites (by decide)) (into A.m_sites.subset (by decide)))
    (by omega) (by omega) (fun _ => by have := tw 1; simp only [P.a_eq]; exact mod_cast by omega) has (P.v.has (P.L_eq.symm ▸ K.centre_mem))
    (Set.union_subset (into A.m_sites.subset (by decide)) (Set.union_subset (into A.first_sites (by decide)) (Set.union_subset_union_right _ zone_mono))) (cD _)
    (.union_right (.mono A.m_sites.le A.first_sites zone_disjoint) (out A.m_sites.subset (by decide))) (out A.first_sites (by decide)) fun _ m => .inl (.inl (.inl (.inl m)))
  obtain ⟨q, same⟩ := B.finite
  obtain ⟨m, e⟩ : ∃ m : Matrix _ _ R, m.map (· ⊗ₜ 1) = B.cx.d (q + 1) := by
    choose m e using fun i j => show ∃ c : R, c ⊗ₜ 1 = B.cx.d (q + 1) i j from Marked.toric_induction (B.cx.maps (q + 1) i j) ⟨0, by simp⟩
      (by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, TensorProduct.add_tmul ..⟩) fun c ν z => ⟨c, by
        rw [same, sub_self, Nat.cast_eq_zero, Finset.sum_eq_zero_iff] at z; simp [z]⟩
    exact ⟨m, funext₂ e⟩
  let κ (u : ℤ → Λ Z γ) := ∑ j ∈ .range q, ((-1) ^ j * Fintype.card (B.cx.V (j + 2)) : ℝ) • u (B.tw (j + 2) + K.centre) + ((-1) ^ q * mrank m) • u (B.tw (q + 2) + K.centre)
  have unit : IsUnit (κ fun t => Λ.line Z γ fun _ => t) := by
    convert (show IsNilpotent (κ fun t => Λ.line Z γ (fun _ => t) - 1) from (Commute.all ..).isNilpotent_add (isNilpotent_sum fun _ _ => (isNilpotent_line Z _).smul _)
      ((isNilpotent_line Z _).smul _)).isUnit_add_right_of_commute ((rank q same m e).ne'.isUnit.map (algebraMap ℝ _)) (.all ..) using 1
    simp only [κ, Algebra.algebraMap_eq_smul_one, add_smul, Finset.sum_smul, smul_sub, Finset.sum_sub_distrib]; abel
  have C : (P.v.C * P.C : ℝ) ≠ 0 := mul_ne_zero (by simp [P.v.pos.ne']) (Nat.cast_ne_zero.2 fun z => by
    have := Fintype.card_eq_zero_iff.1 ((P.q 0).card.trans (by simp [z])); simpa using (P.q 0).sum)
  refine ⟨_, smul_ne_zero (div_ne_zero (Nat.cast_ne_zero.2 w.pos.ne') C) (unit.mul_right_eq_zero.not.2 ne), fun j => ?_⟩
  have val k i (t : ℕ) : γ.all.dim (N k ∪ E j) (fun _ => (B.tw i + t : ℤ)) = Λ.dot (Λ.line Z γ (fun _ => (B.tw i + t : ℤ)) * Λ.cast γ.all γ (γ.all.cl Z (N k))) (Λ.cast γ.all γ (γ.all.cl Z (E j))) ∧
      γ.all.defect (N k ∪ E j) (fun _ => (B.tw i + t : ℤ)) = 0 := by
    have := tw i
    obtain ⟨s, e⟩ := Int.eq_ofNat_of_zero_le (a := B.tw i + t) (by omega)
    rw [e, dot_mul, ← γ.toAll.cast_dot, γ.toAll.cast_mul, γ.toAll.cast_line]
    exact meets j s (by omega) _ (p k).1 fun c m a => ((p k).2.1 c m a).mono (Set.compl_subset_compl.2 fun _ m => .inl (.inr m))
  have each k : P.v.C * P.C * Λ.dot (x j) (Λ.line Z γ (fun _ => b) * Λ.cast γ.all γ (γ.all.cl Z (V k))) =
      w.C * Λ.dot (κ (fun t => Λ.line Z γ fun _ => t) * Λ.cast γ.all γ (γ.all.cl Z (N k))) (Λ.cast γ.all γ (γ.all.cl Z (E j))) := by
    rw [← γ.toAll.cast_dot, γ.toAll.cast_mul, γ.toAll.cast_line]
    refine (congrArg _ ((f j).dim ends deg (cl j) (fun h _ _ a b => by rw [map_smul_smul]; exact fun c => (mV k _ _ _ a b c).1) le_rfl (lV k)).symm).trans ((mul_left_comm ..).trans (congrArg _ ?_))
    refine .trans (congrArg (fun X : Submodule 𝕌 𝕌 => _ * rdim 𝕌 X) ?_) ((P.euler_eq K.centre_mem e (W := N k ∪ E j) (fun c m a => m.elim
      (fun m => ((p k).2.1 c m a).mono (Set.compl_subset_compl.2 fun _ m => .inl (.inl m))) fun m => ((wild j).lies c m a).mono d.subset_compl_left) fun i t => (val k i (K.centre + t)).2).trans ?_)
    · have eq := (p k).2.2
      rw [← mdeg, ← deg, ← A.m.deg_eq (s := K.centre) (by rw [A.m_L]; exact K.centre_mem), ← w.deg_eq (s := K.centre)
        (ends.len ▸ K.centre_mem), ← P.v.deg_eq (s := K.centre) (by rw [P.L_eq]; exact K.centre_mem)] at eq
      have top i : (P.v.real i).cond (Probe.spot (γ.n i) none) = ⊤ := eq_top_iff.2 fun _ _ => (Real.mem_cond _).2 fun _ => trivial
      rw [Model.sol_union, show P.marks γ.filter K.centre none = lim γ.filter P.totalAt ⊓ (P.v.var _).deg K.centre by
        unfold Probe.marks Probe.marksAt; simp only [top, inf_top_eq]; exact lim_inf.trans (congrArg _ lim_span)]
      have ac {T E D N a m b w V : Submodule 𝕌 𝕌} (h : D ⊓ N = D ⊓ (a ⊓ (m ⊓ (b ⊓ (w ⊓ V))))) : T ⊓ E ⊓ (D ⊓ a) ⊓ (V ⊓ (m ⊓ w ⊓ b)) = T ⊓ D ⊓ (N ⊓ E) := by
        rw [inf_assoc T D, ← inf_assoc D N, h]; ac_rfl
      exact ac eq
    · simp only [Omega.euler, (val ..).1, κ, add_mul, Finset.sum_mul, smul_mul_assoc, map_add, map_sum, map_smul, FunLike.coe_add, FunLike.coe_sum, FunLike.coe_smul, Pi.add_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Λ.dot.map_smul₂, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff C, mul_comm _ (P.v.C * P.C : ℝ)]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, each]
end GaussianVarieties.Descent

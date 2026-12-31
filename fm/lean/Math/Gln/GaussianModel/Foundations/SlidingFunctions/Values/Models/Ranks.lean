import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Models.Defs
import Gln.GaussianModel.Foundations.Motives.PolynomialValues.ExactBound
import Gln.GaussianModel.Foundations.Motives.ClassicalTheorems.Main

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Motives.Values (surplus)
open Rules (IsOpenProfile mass comass)
variable {L : Lin} [World L]

theorem corank_stack {m : L.SubspaceFlag} {k : ℝ → L.Sub Unit} {B c η : ℝ} {n : ℕ} (hc : 0 ≤ c) (p : 0 ≤ η) (e : n * η = 2 * B) (sc : m.LawSupportedIn (Icc (-B) B))
    (z : m.mean = 0) (i : ∀ s t, Indep (m s) (k t)) (hk : ∀ t ∈ Icc (-B) B, rk (k t) = 1 - c * (B - t)) :
    c * (B - η) ≤ 1 - rk ((Finset.range (n + 1)).inf fun j => m (-B + j * η) ⊔ k (-B + j * η)) := by
  have key (l : ℕ) (h : l ≤ n) : c * ((B - (-B + l * η) - η) * (1 - rk (m (-B + l * η))) + (-B + l * η) + surplus m (-B + l * η)) ≤
      1 - rk ((Finset.range (l + 1)).inf fun j => m (-B + j * η) ⊔ k (-B + j * η)) := by
    induction l with
    | zero => simp [(lawSupportedIn_Icc_iff.1 sc).1, Motives.Values.surplus_of_le (sc.mono Icc_subset_Ici_self), z]
    | succ l ih =>
      specialize ih (by omega)
      have le : -B + l * η ≤ -B + (l + 1 : ℕ) * η := by gcongr; simp
      have a : m (-B + l * η) ≤ (Finset.range (l + 1)).inf fun j => m (-B + j * η) ⊔ k (-B + j * η) :=
        Finset.le_inf fun j h => le_sup_of_le_left (by have := Finset.mem_range_succ_iff.1 h; gcongr)
      have b := excess_mono₃ a (le_refl (m (-B + (l + 1 : ℕ) * η) ⊔ k (-B + (l + 1 : ℕ) * η)))
      rw [exc, excess_eq_rank_sub_rank_inf₂, ← sup_assoc, sup_of_le_left (m.antitone le), (i ..).rk_sup, (i ..).rk_sup,
        hk _ ⟨le_add_of_nonneg_right (by positivity), by grw [h]; linarith⟩] at b
      rw [Finset.range_add_one (n := l + 1), Finset.inf_insert, inf_comm]
      have := mul_le_mul_of_nonneg_left (Motives.Values.le_surplus_sub m le) hc
      push_cast at *; linarith
  refine le_trans ?_ (key n le_rfl)
  rw [show -B + n * η = B by linarith]
  gcongr; linarith [Motives.Values.surplus_nonneg m B, mul_nonneg p (rk_nonneg (m B))]

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z Z' : Flow} {C : Motives.Curve D Z} {w : ℕ} (B : Background C w)

def conditions (n : ℕ) (i : B.I) : L.Sub Unit := (Finset.range (n + 1)).inf fun j =>
  B.mark i (-B.bound + j * (2 * B.bound / n)) ⊔ C.K w ((B.bound - (-B.bound + j * (2 * B.bound / n))) • B.ψ i)

theorem grid_mem {n j : ℕ} (h : j ∈ Finset.range (n + 1)) : -B.bound + j * (2 * B.bound / n) ∈ Icc (-B.bound) B.bound := by
  have := B.bound_pos
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  grw [Finset.mem_range_succ_iff.1 h, mul_div_left_comm, div_self_le_one]; linarith

theorem tendsto_conditions : Tendsto (fun n => Finset.univ.inf (conditions B n)) atTop (𝓝 B.sections) := by
  have p := B.bound_pos; have hw := B.width_pos; have o := B.profiles.1
  have P : C.Profiles fun i => (2 * B.bound) • B.ψ i := ⟨fun i => (o i).smul (by positivity),
    fun i => C.energy_const_smul (o i) (h := 2 * B.bound) (by positivity) ▸ ENNReal.mul_ne_top (by simp) (B.profiles.2 i),
    fun a b => B.profiles.3 (pos_of_mul_pos_right a (by positivity)) (pos_of_mul_pos_right b (by positivity))⟩
  have fits (s : Finset B.I) : ∑ i ∈ s, mass ((2 * B.bound) • B.ψ i) < w :=
    (Finset.sum_le_univ_sum_of_nonneg P.mass_nonneg).trans_lt (by simpa only [Rules.mass_smul, ← Finset.mul_sum, mul_assoc] using B.wide)
  have ge (n i) : C.K w ((2 * B.bound) • B.ψ i) ≤ conditions B n i := Finset.le_inf fun j h => le_sup_of_le_right <|
    C.K_anti ((o i).smul (sub_nonneg.2 (grid_mem B h).2)) (P.1 i) (B.mass_smul_lt i le_rfl) (smul_le_smul_of_nonneg_right (by linarith [(grid_mem B h).1]) (o i).1)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ((eventually_gt_atTop 0).mono fun n h => ?_)
    (tendsto_const_div_atTop_nhds_zero_nat (2 * B.top / w)))
  have sum (s : Finset B.I) : (∑ i ∈ s, mass (B.ψ i)) / w * (B.bound - 2 * B.bound / n) ≤ 1 - rk (s.inf (conditions B n)) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s new ih =>
      have a : _ ≤ 1 - rk (conditions B n i) := corank_stack (k := fun t => C.K w ((B.bound - t) • B.ψ i)) (η := 2 * B.bound / n)
        (div_nonneg (Rules.mass_nonneg (o i).profile) hw.le) (by positivity) (by field_simp) (B.isMark i).1 (B.isMark i).2
        (fun s _ => (On.indep_compl (C.on_K ..) ((B.isMark i).3 s)).symm)
        fun t h => (C.K_smul (o i) (B.profiles.2 i) ⟨sub_nonneg.2 h.2, by linarith [h.1]⟩ (B.mass_lt i)).2.2
      have b := (C.K_add (w := w) (P.1 i) (P.isOpen_sum s) (fun z x y => let ⟨g, m, k, _⟩ := P.sum_apply y; new (P.3 x k ▸ m))
        (by rw [P.mass_sum]; simpa only [Finset.sum_cons] using fits (.cons i s new))).2
      rw [P.K_sum (fits s)] at b
      have c := rk_sup_add_inf (conditions B n i) (s.inf (conditions B n))
      rw [top_unique (b.ge.trans (sup_le_sup (ge n i) (Finset.inf_mono_fun fun i _ => ge n i)))] at c
      rw [Finset.sum_cons, Finset.inf_cons, add_div]; simp at c; linarith
  rw [dist_comm, GaussianFoundations.dist_of_le (b := Finset.univ.inf (conditions B n)) (Finset.le_inf fun i _ => Finset.le_inf fun j h => B.isSections.le i _ (grid_mem B h))]
  have := (div_le_iff₀' hw).2 B.isSections.le_rk
  rw [sub_div, div_self hw.ne'] at this
  unfold Background.top at *; linear_combination this + sum .univ

variable {B} in
theorem exists_counts (tr : Translates C) (B : Background C w) (n : ∀ i, (B.mark i).In (Neutral ·)) : ∃ κ, ∀ u, Counts (moved B u) κ := by
  let Q (τ φ) := IsOpenProfile φ ∧ B.Free φ ∧ mass φ = w - B.top + τ
  refine ⟨fun τ => if τ ≤ -B.top then -τ else if B.top ≤ τ then 0 else w * rk (B.sections ⊓ C.K w (Classical.epsilon (Q τ))), fun u => ?_⟩
  have e : (moved B u).top = B.top := by simp [Background.top]
  refine ⟨fun h => by simp [e ▸ h], fun h => by have := B.top_nonneg; grind, fun {τ φ} h o f m => ?_⟩
  rw [e] at h m
  have q : Q τ (Z.shift u⁻¹ φ) := ⟨o.shift _, fun i z z' a b => by
    simpa using f i (z * u) (z' * u) (by simpa [Flow.shift]) (by simpa [Flow.shift] using b), by simpa⟩
  have q' := Classical.epsilon_spec ⟨_, q⟩
  have lt {φ} (k : Q τ φ) : mass φ < w := by linarith [k.2.2, h.2]
  have le {φ φ'} (k : Q τ φ) (k' : Q τ φ') := Background.rk_free (S := B) k.1 k'.1 k.2.1 k'.2.1 (k.2.2.trans k'.2.2.symm).le (lt k')
  simp only [h.1.not_ge, h.2.not_ge, ite_false, (le q q').antisymm (le q' q)]
  obtain ⟨P, σ, c, k⟩ := tr u
  have K {l j} (i) (h : j ∈ Finset.range (l + 1)) := k w _ ((B.profiles.1 i).smul (sub_nonneg.2 (grid_mem B h).2))
    (B.mass_smul_lt i (by linarith [(grid_mem B h).1]))
  have inf {I : Type} {s : Finset I} {X Y : I → L.Sub Unit} (h : ∀ i ∈ s, P (X i) ∧ σ (X i) = Y i) : P (s.inf X) ∧ σ (s.inf X) = s.inf Y :=
    ⟨P.finsetInf fun i m => (h i m).1, (σ.map_finsetInf fun i m => (h i m).1).trans (Finset.inf_congr rfl fun i m => (h i m).2)⟩
  refine congrArg _ (tendsto_nhds_unique (tendsto_rk ((tendsto_conditions _).inf_nhds tendsto_const_nhds))
    ((tendsto_rk ((tendsto_conditions B).inf_nhds tendsto_const_nhds)).congr fun l => ?_))
  have a : _ ∧ σ (Finset.univ.inf (conditions B l)) = Finset.univ.inf (conditions (moved B u) l) := inf fun i _ => inf fun j h =>
    ⟨P.sup (c _ (n i _)).1 (K i h).1, by rw [σ.map_sup (c _ (n i _)).1 (K i h).1, (c _ (n i _)).2, (K i h).2]; rfl⟩
  have b := k w _ q.1 (lt q)
  rw [← σ.rk_eq (P.inf a.1 b.1), σ.map_inf a.1 b.1, a.2, b.2]; congr 3; ext; simp [Flow.shift]

theorem translates (T : Tower D Z) [h : HasCurves T] (q : Onto Z Z') (lie g) : Translates ((T.old.curve q lie).moved g).toCurve := fun u => by
  obtain ⟨u, rfl⟩ := q.surjective u
  let ρ := h.out.choose_spec.choose_spec.choose
  exact ⟨_, (ρ u).toPartialRankEmbedding, fun X n => ⟨ρ.constants_le n, ρ.const u n⟩, fun w ψ o m => ⟨Galois.SubField.perm_mem _ g (T.old.mem_K ..),
    ((ρ u).map_perm g (T.old.mem_K ..)).trans (congrArg (perm g ·) (T.old.act_K q lie u o m))⟩⟩

end GaussianFoundations.SlidingFunctions.Cells

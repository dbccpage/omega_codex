import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.Lengths

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Finset Submodule Products Products.Rough Filter Topology
open scoped Pointwise

variable {ι : Type} {σ : Scales ι} {e : ℝ}

variable (σ e) in
structure IsRow (t : ℕ) (r : ℕ × (ι → ℝ × ℝ × ℝ)) : Prop where
  le : r.1 ≤ t
  nonneg (i : ι) : 0 ≤ r.2 i
  lim : ∃ U, σ.Lim r.2 U ∧ 0 ≤ U ∧ (U.2.2 = 0 → U.1 = 0) ∧ U.2.1 ≤ t ∧ degree e U ≤ t

theorem IsRow.add {s t r r'} (a : IsRow σ e s r) (b : IsRow σ e t r') : IsRow σ e (s + t) (r + r') := by
  obtain ⟨⟨U, l, p, c, x, y⟩, V, l', p', c', x', y'⟩ := And.intro a.3 b.3
  refine ⟨add_le_add a.1 b.1, fun i => add_nonneg (a.2 i) (b.2 i), _, l.add l', add_nonneg p p', fun z => ?_, by simpa using add_le_add x x', by dsimp [degree] at *; push_cast; linarith⟩
  replace z := (add_eq_zero_iff_of_nonneg (α := ℝ) p.2.2 p'.2.2).1 z
  simp [c z.1, c' z.2]

theorem isRow_fibre {j t} (l : j ≤ t) : IsRow σ e t (j, 0) := ⟨l, fun _ => le_rfl, 0, by simpa using! σ.lim_const 0, le_rfl, by simp [degree]⟩

theorem IsRow.mono {s t r} (a : IsRow σ e s r) (l : s ≤ t) : IsRow σ e t r := by
  simpa [l, Prod.mk_zero_zero] using a.add (isRow_fibre (Nat.zero_le (t - s)))

section
variable {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K]
  {M : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} {C : AddSubmonoid G} {deg : ℝ × ℝ × ℝ →+ G} {N : GradedSubmodules M} {f : Family 𝒜} {o : G} {L t : ℕ} {I J : ℝ} {r s : ℕ × (ι → ℝ × ℝ × ℝ)}

variable (deg f) in
def row (i : ι) : ℕ × (ι → ℝ × ℝ × ℝ) →+ G := .mk' (fun r => r.1 • f.e + deg (r.2 i)) fun _ _ => by simp [add_nsmul]; abel

variable (deg f o) in
abbrev site (i : ι) (r : ℕ × (ι → ℝ × ℝ × ℝ)) : G := o + r.1 • f.e + deg (r.2 i)

omit [DecidableEq G] [AddSubgroupClass S B] [GradedRing 𝒜] in
theorem site_add (i) : site deg f o i (r + s) = site deg f o i r + row deg f i s := by simp [site, row, add_nsmul]; abel

variable (C deg N f o L I) in
structure IsGeneric : Prop where
  start : o ∈ C
  convex : f.e ∈ C
  sees : ∀ a ∈ C, Sees M f a
  rank (j : ℕ) : ∃ ρ, HasRank ρ deg (o + j • f.e) N
  full (j : ℕ) : ∃ ρ, HasRank ρ deg (o + j • f.e) (⊤ : GradedSubmodules M)
  flaw : ∀ j ≤ L, ∃ r ≤ I, Rate (fun u => submoduleKoszulLength f.z f.e N (o + j • f.e + deg u)) r

theorem IsGeneric.mem (h : IsGeneric C deg N f o L I) (j : ℕ) : o + j • f.e ∈ C := add_mem h.start (nsmul_mem h.convex j)

variable [HasLengths M] (F : IsBase e M C deg σ) (h : IsGeneric C deg N f o L I)
include F h

omit [HasLengths M] in
theorem IsRow.convex (a : IsRow σ e t r) (i) : site deg f o i r ∈ C := F.mem (h.mem _) (a.2 i)

theorem IsRow.fibre (a : IsRow σ e t r) (le : t ≤ L) (I0 : 0 ≤ I) (lt : I * (t * t) < J) : ∀ᶠ i in σ.l, submoduleKoszulLength f.z f.e N (site deg f o i r) ≤ J * σ.unit i := by
  obtain ⟨⟨U, lim, pos, cone, x, y⟩, ρ, small, rate⟩ := And.intro a.3 (h.flaw _ (a.1.trans le))
  choose n rank using fun T : Finset (Fin f.k) => h.rank (r.1 + #T)
  let D := GradedSubmodules.map (diff M f.z f.e) (within N f.e univ)
  have eq (b) : submoduleKoszulLength f.z f.e N (o + r.1 • f.e + b) = ∑ T : Finset (Fin f.k), dm (N.1 (o + (r.1 + #T) • f.e + b)) - 2 * dm (D.1 (o + r.1 • f.e + b)) := by
    rw [submoduleKoszulLength, homol, show chains f.e N 0 _ = (within (k := f.k) N f.e univ).1 _ from Submodule.ext fun _ => mem_chains.trans (.trans (by simp) mem_within.symm)]
    exact congrArg (· - _) ((dm_within_eq_sum ..).trans (sum_congr rfl fun _ _ => by rw [add_nsmul, ← add_assoc, add_right_comm _ b]))
  have bound : ρ * (U.2.1 * degree e U) < J := by
    have : 0 ≤ U.2.1 := pos.2.1
    have : 0 ≤ degree e U := add_nonneg pos.2.2 (mul_nonneg F.2 pos.1)
    exact lt.trans_le' (by gcongr)
  obtain ⟨ε, p, lt⟩ := exists_between (sub_pos.2 bound)
  filter_upwards [Scales.le ((tendsto_finsetSum univ fun T _ => F.tendsto (h.mem _) lim a.2 pos cone (rank T)).congr fun _ => (sum_div ..).symm)
    (lt_add_of_pos_right _ p), (F.total (k := f.k) h.convex).lower (N := D) (ρ := (∑ T, n T - ρ) / 2) (r := (∑ T, n T * (U.2.1 * degree e U) + ε - J) / 2)
      (h.mem r.1) lim a.2 pos cone ((((tendsto_finsetSum univ fun T _ => rank T 0 le_rfl).sub rate).div_const 2).congr fun v => by
        have this (b) : dm (N.1 (b + deg 0)) = dm (N.1 b) := by rw [map_zero, add_zero]
        simp only [this, eq, ← sum_div]; ring) (by rw [← sum_mul]; linarith)] with i x y
  exact (eq _).trans_le (by linarith)

theorem IsRow.pencil (a : IsRow σ e t r) {v V} (lim : σ.Lim v V) (nonneg : ∀ i, 0 ≤ v i) (V0 : 0 ≤ V) (leg : V.1 = 0 ∧ V.2.1 * V.2.2 = 0) (p : 0 < J) :
    ∀ᶠ i in σ.l, ∀ x : Pencil M C (deg (v i)), submoduleKoszulLength x.z (deg (v i)) N (site deg f o i r) ≤ J * σ.unit i := by
  obtain ⟨⟨U, near, pos, cone, -⟩, ρ, rank⟩ := And.intro a.3 (h.rank r.1)
  have m := h.mem r.1
  have X0 : 0 ≤ U.2.2 := pos.2.2; have X1 : 0 ≤ V.2.2 := V0.2.2
  have flat {N : GradedSubmodules M} {ρ} (rank : HasRank ρ deg (o + r.1 • f.e) N) : Tendsto (fun i => secondDifference₂ N (o + r.1 • f.e + deg (r.2 i)) (deg (v i)) / σ.unit i) σ.l (𝓝 0) := by
    have one := F.tendsto m (near.add lim) (fun i => add_nonneg (a.2 i) (nonneg i)) (add_nonneg pos V0) (fun z => by simpa [leg.1] using cone (by dsimp at z; linarith)) rank
    have two := F.tendsto m ((near.add lim).add lim) (fun i => add_nonneg (add_nonneg (a.2 i) (nonneg i)) (nonneg i)) (add_nonneg (add_nonneg pos V0) V0)
      (fun z => by simpa [leg.1] using cone (by dsimp at z; linarith)) rank
    refine (((two.add (F.tendsto m near a.2 pos cone rank)).sub (one.const_mul 2)).congr fun i => ?_).mono_right (congrArg 𝓝 ?_).le
    · rw [Pi.add_apply, Pi.add_apply, map_add, map_add, ← add_assoc, ← add_assoc, mul_div, ← add_div, ← sub_div]; rfl
    · dsimp [degree]; rw [leg.1]; linear_combination 2 * ρ * leg.2
  filter_upwards [F.upper m near a.2 pos rank (lt_add_of_pos_right _ (div_pos p three_pos)),
    ((flat rank).sub (((flat (h.full r.1).choose_spec).add (F.tendsto m near a.2 pos cone rank)).const_mul 2)).eventually_le_const
      (u := J / 3 - 2 * (ρ * (U.2.1 * degree e U))) (by linarith)] with i up le x
  simp only [← add_div, mul_div, ← sub_div, div_le_iff₀ (σ.unit_pos i)] at le
  exact (x.koszulDefect_le_secondDifference N (F.mem m (a.2 i))).trans (by linarith [up _ (nonneg i) _ x.first])

end

set_option maxHeartbeats 800000 in
theorem exists_defect_le_of_skoda (m R : ℕ) : ∃ L > 0, ∀ {ι G B S K : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
    [OpField K] {M : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths M] {σ : Scales ι} {e C deg} {N : GradedSubmodules M} {f o I J r E}, IsBase e M C deg σ → IsGeneric C deg N f o L I → f.k ≤ m →
    IsRow σ e R r → IsRow σ e R (1, E) → 0 ≤ I → I < J → ∀ᶠ i in σ.l, letI h := row deg f i (1, E); ∀ x : Fin m → Subring.center B, (∀ j, (x j).1 ∈ 𝒜 h) →
      (∀ g, g - m • h ∈ C → ∀ y ∈ 𝒜 g, y ∈ Ideal.span (.range (x · |>.1))) → submoduleKoszulLength x h N (site deg f o i r) ≤ 2 ^ L * (J * (L * L) * σ.unit i) := by
  classical
  obtain ⟨⟨n, hn⟩, T, hT⟩ : (∃ n, n = koszulPassCostBound (m + 2) (m + 2)) ∧ ∃ T, T = m * R + R + 1 := ⟨⟨_, rfl⟩, _, rfl⟩
  refine ⟨R + n * T + T, by omega, ?_⟩
  generalize hL : R + n * T + T = L
  intro ι G B S K _ _ _ _ _ 𝒜 _ _ M _ σ e C deg N f o I J r E F gen few start step I0 lt
  obtain ⟨⟨W, Y, X⟩, lim, ⟨(W0 : 0 ≤ W), (Y0 : 0 ≤ Y), (X0 : 0 ≤ X)⟩, -, (YR : Y ≤ R), (XR : X + e * W ≤ R)⟩ := step.3
  have e0 := F.2
  have L0 : (0 : ℝ) < L := mod_cast (by omega : 0 < L)
  have J0 : 0 < J * (L * L) := by have := I0.trans_lt lt; positivity
  obtain ⟨A, hA⟩ : ∃ A, m * X + 1 + e * (m * W) = A := ⟨_, rfl⟩
  have A1 : 1 ≤ A ∧ A ≤ T := by rw [← hA, hT]; push_cast; constructor <;> nlinarith [mul_nonneg e0 W0, m.cast_nonneg (α := ℝ)]
  choose ρ rank using gen.rank
  obtain ⟨θ, tiny, θ0, θ1⟩ := (((range (L + 1)).eventually_all.2 fun j _ => ((by fun_prop : Continuous fun θ => θ * (|ρ j| * (L + A + L))).tendsto 0).eventually_lt_const
    (u := J * (L * L)) (by simpa only [zero_mul])).filter_mono nhdsWithin_le_nhds |>.and (Ioo_mem_nhdsGT one_pos)).exists
  obtain ⟨v, -, near, -⟩ := σ.exists_whole (y := m * Y + 1) (x := A - θ) (by positivity) (by linarith)
  let fast (i) : ℝ × ℝ × ℝ := (v i).1 • (0, 1, 0)
  let slow (i) : ℝ × ℝ × ℝ := (v i).2 • (0, 0, 1)
  let wide (i) : ℝ × ℝ × ℝ := ((m : ℝ), 0, (m : ℝ)) * E i + (0 * σ.m i, θ * σ.p i, 1 * σ.m i)
  have l₁ : σ.Lim fast (0, m * Y + 1, 0) := by simpa [fast] using near.mul (0, 1, 0)
  have l₂ : σ.Lim slow (0, 0, A - θ) := by simpa [slow] using near.mul (0, 0, 1)
  have l₃ : σ.Lim wide (m * W, θ, m * X + 1) := (congrArg _ (by simp)).mp ((lim.mul (m, 0, m)).add (σ.lim_const (0, θ, 1)))
  have r₁ : IsRow σ e T (0, fast) := ⟨zero_le, by simp [fast, Prod.le_def], _, l₁, ⟨le_rfl, by dsimp; positivity, le_rfl⟩, id, by rw [hT]; push_cast; grw [YR]; simp, by simp [degree]⟩
  have r₂ : IsRow σ e T (0, slow) := ⟨zero_le, by simp [slow, Prod.le_def], _, l₂, ⟨le_rfl, le_rfl, by dsimp; linarith⟩, fun _ => rfl, by simp, by dsimp [degree]; linarith⟩
  have r₃ : IsRow σ e T (0, wide) := ⟨zero_le, fun i => add_nonneg (mul_nonneg (by simp [Prod.le_def]) (step.2 i)) (by simp [Prod.le_def, θ0, (σ.pos i).1.le, (σ.pos i).2.le]),
    _, l₃, ⟨by dsimp; positivity, θ0.le, by dsimp; positivity⟩, (absurd · (by dsimp; positivity)), by dsimp; linarith, hA.trans_le A1.2⟩
  let steps : Finset (ℕ × (ι → ℝ × ℝ × ℝ)) := {(1, E), (1, 0), (0, fast), (0, slow), (0, wide)}
  have rows (j) : ∀ s ∈ j • steps, IsRow σ e (R + j * T) (r + s) := by
    induction j with
    | zero => simpa
    | succ j ih =>
      rw [succ_nsmul]
      refine forall_mem_image₂.2 fun a m b k => ?_
      rw [add_one_mul, ← add_assoc, ← add_assoc]
      refine (ih a m).add ?_
      simp only [steps, Finset.mem_insert, Finset.mem_singleton] at k
      obtain rfl | rfl | rfl | rfl | rfl := k
      exacts [step.mono (by omega), isRow_fibre (by omega), r₁, r₂, r₃]
  replace rows (j) (l : j ∈ Iic n) (s m) : IsRow σ e L (r + s) := (rows j s m).mono (by grw [mem_Iic.1 l]; omega)
  have flat {r} (a : IsRow σ e L r) : ∀ᶠ i in σ.l, dm (N.1 (site deg f o i r + deg (wide i))) - dm (N.1 (site deg f o i r + deg (slow i))) ≤ J * (L * L) * σ.unit i := by
    obtain ⟨U, near, pos, -, x, y⟩ := a.3
    have c := gen.mem r.1
    obtain ⟨(_ : 0 ≤ U.1), (_ : 0 ≤ U.2.1), (_ : 0 ≤ U.2.2)⟩ := id pos
    have one := F.tendsto c (near.add l₃) (a.add r₃).2 (add_nonneg pos ⟨by dsimp; positivity, θ0.le, by dsimp; positivity⟩) (absurd · (by dsimp; positivity)) (rank _)
    have two := F.tendsto c (near.add l₂) (a.add r₂).2 (add_nonneg pos ⟨le_rfl, le_rfl, by dsimp; linarith⟩) (fun z => by dsimp at z; linarith) (rank _)
    refine Scales.le ((one.sub two).congr fun i => ?_) (lt_of_eq_of_lt (b := θ * (ρ r.1 * (degree e U + A + U.2.1))) (by subst hA; dsimp [degree]; ring)
      ((tiny _ (mem_range_succ_iff.2 a.1)).trans_le' (by have := zero_le_one.trans A1.1; gcongr; exact le_abs_self _)))
    rw [Pi.add_apply, Pi.add_apply, map_add deg (r.2 i), map_add deg (r.2 i), ← add_assoc, ← add_assoc, ← sub_div]
  filter_upwards [(Iic n).eventually_all.2 fun j l => (j • steps).eventually_all.2 fun s o => have a := rows j l s o
    (a.fibre F gen le_rfl I0 (mul_lt_mul_of_pos_right lt (mul_pos L0 L0))).and <| (flat a).and <| (a.pencil F gen l₁ r₁.2 ⟨le_rfl, by dsimp; positivity, le_rfl⟩ (by simp) J0).and
      (a.pencil F gen l₂ r₂.2 ⟨le_rfl, le_rfl, by dsimp; linarith⟩ (by simp) J0), ((l₃.add l₁).sub (lim.mul (m, m, m))).fast_pos (by dsimp; linarith),
    F.siu_theorem (l₃.sub l₂) (by simpa) (by dsimp [degree]; linarith)] with i all large ⟨τ⟩ x mem skoda
  obtain ⟨⟨z⟩, ⟨z'⟩⟩ := And.intro (F.pencil (v i).1 (0, 1, 0) (by simp)) (F.pencil (v i).2 (0, 0, 1) (by simp))
  let β : Budget G := ⟨fun t => {b | ∃ j, j + t ≤ n ∧ ∃ s ∈ j • steps, site deg f o i (r + s) = b}, _, fun _ _ _ _ ⟨j, _, k⟩ => ⟨j, by omega, k⟩, (mul_pos J0 (σ.unit_pos i)).le⟩
  have go (s) {g} (h : row deg f i s = g ∧ s ∈ steps) : IsForwardStep β g := fun _ _ ⟨j, _, a, k, same⟩ =>
    ⟨j + 1, by omega, a + s, succ_nsmul steps j ▸ add_mem_add k h.2, by rw [← add_assoc, site_add, same, h.1]⟩
  have convex : ∀ b ∈ β.Γ 0, b ∈ C := fun _ ⟨j, l, s, o, same⟩ => same ▸ (rows j (mem_Iic.2 l) s o).convex F gen i
  have bound {u : G → ℝ} (k : ∀ j ∈ Iic n, ∀ s ∈ j • steps, u (site deg f o i (r + s)) ≤ β.δ) : β.BoundedOnLevel 0 u := fun _ ⟨j, l, s, o, same⟩ => by
    simpa only [← same, pow_zero, one_mul] using k j (mem_Iic.2 l) s o
  let l : List (Family 𝒜) := ⟨z'.z, deg (slow i), z'.mem⟩ :: ⟨z.z, deg (fast i), z.mem⟩ :: .replicate m f
  have rest : deg ((wide - slow) i) + (l.map (·.e)).sum - m • row deg f i (1, E) ∈ C := by
    convert F.mem (V := wide i + fast i - m • E i) (zero_mem _) ⟨by simp [wide, fast], by simpa using large.le, by simp [wide, fast, (σ.pos i).1.le]⟩ using 1
    simp only [l, row, List.map_cons, List.sum_cons, List.map_replicate, List.sum_replicate, AddMonoidHom.mk'_apply, Pi.sub_apply, deg.map_sub, deg.map_add (wide i), map_nsmul]
    module
  have ends {b a a'} (o : b ∈ β.Γ 0) (p : b + deg (slow i) = a) (q : b + deg (wide i) = a') : a ∈ C ∧ a' ∈ C ∧ a + deg ((wide - slow) i) = a' :=
    ⟨p ▸ F.mem (convex b o) (r₂.2 i), q ▸ F.mem (convex b o) (r₃.2 i), by simp [← p, ← q]⟩
  refine (pass (β := β) (n := 0) (m := m + 2) (N := N) (e := deg (wide i)) mem (by omega) (go (1, E) (by simp [steps])) l (List.forall_mem_cons.2 ⟨?_, List.forall_mem_cons.2 ⟨?_, ?_⟩⟩)
    List.mem_cons_self (go (0, wide) (by simp [row, steps])) (bound fun j l s o => (all j l s o).2.1) τ.app (fun _ o _ _ p q => let ⟨a, b, c⟩ := ends o p q; τ.injective a b c) (fun y d => ?_) _
    ⟨0, by simp [l, hn], 0, by simp, by rw [add_zero]⟩).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two ?_) β.nonneg)
  · exact ⟨by simp, go (0, slow) (by simp [row, steps]), bound fun j l s o => (all j l s o).2.2.2 z', fun a o _ _ p q => z'.first.inj (convex a o) p ((q 0).trans (map_zero _).symm)⟩
  · exact ⟨by simp, go (0, fast) (by simp [row, steps]), bound fun j l s o => (all j l s o).2.2.1 z, fun a o _ _ p q => z.first.inj (convex a o) p ((q 0).trans (map_zero _).symm)⟩
  · exact List.forall_mem_replicate.2 (.inr ⟨by omega, go (1, 0) (by simp [row, steps]), bound fun j l s o => (all j l s o).1, fun a o => gen.sees a (convex a o)⟩)
  · exact (τ.exists_left (by simpa only [sub_add_cancel] using add_mem rest (nsmul_mem (show row deg f i (1, E) ∈ C from F.mem (nsmul_mem gen.convex 1) (step.2 i)) m)) d).imp fun s k =>
      ⟨skoda _ rest s k.1, fun _ o _ _ _ p q => let ⟨a, b, c⟩ := ends o p q; k.2 a b c⟩
  · simp only [l, List.length_cons, List.length_replicate, zero_add, ← hn]
    have := Nat.le_mul_of_pos_right n (show 0 < T by omega); omega

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement

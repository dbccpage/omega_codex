import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Limits.Powers

namespace Maass.Varieties.Printed.Limits
open GaussianFoundations Filter Topology
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false

open scoped NNReal
open Volume NefSum

section
variable {J : Type} {I : J → Type} {Ω : ∀ k, I k → Lin} [∀ k n, Tensor (Ω k n)] [∀ k n, Complete (Ω k n)] {ι : Type} [Fintype ι] [Nonempty ι]
  {S : Sequence Ω ι} {ξ : S.limit.Cl} {ξ' : ∀ k, (S.term k).Cl} {v η : ℝ}

namespace Sequence

inductive Terms (S : Sequence Ω ι) : S.limit.Cl → (∀ k, (S.term k).Cl) → Prop
  | cls {N : _} : S.Tame N → Terms S (S.limit.cls (glue N)) fun k => (S.term k).cls (N k)
  | add {ξ ξ' η η' : _} : Terms S ξ ξ' → Terms S η η' → Terms S (ξ + η) fun k => ξ' k + η' k
  | smul {ξ ξ' : _} {t : ℝ} : 0 ≤ t → Terms S ξ ξ' → Terms S (t • ξ) fun k => t • ξ' k

theorem Terms.sum {α : Type} {s : Finset α} {ξ : α → S.limit.Cl} {ξ' : α → ∀ k, (S.term k).Cl} (h : ∀ j ∈ s, S.Terms (ξ j) (ξ' j)) :
    S.Terms (∑ j ∈ s, ξ j) fun k => ∑ j ∈ s, ξ' j k := by
  induction s using Finset.cons_induction with
  | empty => simpa [show glue (Ω := Ω) 1 = 1 from rfl] using Terms.cls (S := S) (N := 1) ⟨0, by simp⟩
  | cons j s _ ih => simpa using (h j (by simp)).add (ih fun j m => h j (by simp [m]))

theorem terms_rulings (S : Sequence Ω ι) : S.Terms S.limit.rulings fun k => S.u k • (S.term k).rulings := by
  classical
  have F k : Boxes (S.term k) := Classical.ofNonempty
  have p k := (mul_pos (S.pos k) one_pos).le
  convert Terms.cls (S := S) ⟨1, .of_forall fun k => ⟨(F k).rational_cube (p k), fun i => by rw [(F k).deg_cube (p k), mul_comm]⟩⟩ using 2 with k
  exacts [(((S.boxes F).cls_cube zero_le_one).trans (one_smul ..)).symm, by rw [(F k).cls_cube (p k), mul_one]]

theorem Terms.bounded (h : S.Terms ξ ξ') : Nef ξ ∧ ∃ C, ∀ᶠ k in S.𝒱, Nef (ξ' k) ∧ ∀ i, (S.term k).degree i (ξ' k) ≤ C * S.u k := by
  induction h with
  | cls h => exact ⟨.cls _, h.imp fun C h => h.mono fun k h => ⟨.cls _, fun i => (degree_cls h.1 i).trans_le (h.2 i)⟩⟩
  | add _ _ x y =>
    obtain ⟨n, C, x⟩ := x; obtain ⟨n', C', y⟩ := y
    exact ⟨n.add n', C + C', (x.and y).mono fun k ⟨x, y⟩ => ⟨x.1.add y.1, fun i => by rw [map_add]; linarith [x.2 i, y.2 i]⟩⟩
  | @smul _ _ t p _ x =>
    obtain ⟨n, C, x⟩ := x
    exact ⟨n.smul p, t * C, x.mono fun k x => ⟨x.1.smul p, fun i => by grw [map_smul, smul_eq_mul, x.2 i, mul_assoc]⟩⟩

theorem Terms.vol_bounded (h : S.Terms ξ ξ') : ∃ C, ∀ᶠ k in S.𝒱, Nef (ξ' k) ∧ (S.term k).vol (ξ' k) ≤ C * S.u k ^ card ι :=
  let ⟨C, h⟩ := h.bounded.2
  ⟨C ^ card ι, h.mono fun k h => ⟨h.1, h.1.vol_le.trans (by
    rw [← mul_pow, ← Finset.card_univ, ← Finset.prod_const]; gcongr with i; exacts [fun i _ => h.1.degree_nonneg i, h.2 i])⟩⟩

def termOf (k : J) : NefSum S.limit →ₗ[ℝ≥0] (S.term k).Cl := Finsupp.linearCombination _ fun X => (S.term k).cls (X.1 ⟨k, ·⟩)

def HasTerms (ρ : NefSum S.limit) : Prop := ∀ X ∈ ρ.support, ∀ᶠ k in S.𝒱, (S.term k).Rational (X.1 ⟨k, ·⟩)

theorem HasTerms.single {X} (x : S.limit.Rational X) (h : ∀ᶠ k in S.𝒱, (S.term k).Rational (X ⟨k, ·⟩)) : HasTerms (of x) :=
  fun _ m => Finset.mem_singleton.1 (Finsupp.support_single_subset m) ▸ h

open Classical in
theorem HasTerms.add {ρ ρ' : NefSum S.limit} (h : HasTerms ρ) (h' : HasTerms ρ') : HasTerms (ρ + ρ') :=
  fun X m => (Finset.mem_union.1 (Finsupp.support_add m)).elim (h X) (h' X)

theorem Terms.exists_sum (h : S.Terms ξ ξ') : ∃ ρ, toCl ρ = ξ ∧ (∀ k, termOf k ρ = ξ' k) ∧ HasTerms ρ := by
  induction h with
  | cls h => exact ⟨of h.rational, by simp, by simp [termOf], .single _ h.terms⟩
  | add _ _ x y =>
    obtain ⟨ρ, a, b, c⟩ := x; obtain ⟨ρ', a', b', c'⟩ := y
    exact ⟨ρ + ρ', by simp [a, a'], by simp [b, b'], c.add c'⟩
  | @smul _ _ t p _ x =>
    obtain ⟨ρ, a, b, c⟩ := x
    lift t to ℝ≥0 using p
    exact ⟨t • ρ, by rw [map_smul, a]; rfl, fun k => by rw [map_smul, b]; rfl, fun X m => c X (Finsupp.support_smul m)⟩

theorem HasTerms.power {ρ : NefSum S.limit} (r : HasTerms ρ) {t : ℝ} (p : 0 ≤ t) :
    ∃ N, glue N = ρ.power t ∧ ∀ᶠ k in S.𝒱, (S.term k).Rational (N k) ∧ (S.term k).cls (N k) ≤ t • termOf k ρ := by
  refine ⟨fun k => ∏ X ∈ ρ.support, (X.1 ⟨k, ·⟩) ^ ⌊t * ρ X⌋₊, by ext; simp [glue, NefSum.power], ?_⟩
  filter_upwards [(eventually_all_finset _).2 r] with k r
  rw [show termOf k ρ = ∑ X ∈ ρ.support, (ρ X : ℝ) • (S.term k).cls (X.1 ⟨k, ·⟩) from rfl]
  generalize ρ.support = s at r
  induction s using Finset.cons_induction with
  | empty => simp
  | cons X s _ ih =>
    have x := r X (by simp)
    obtain ⟨y, le⟩ := ih fun X m => r X (by simp [m])
    rw [Finset.prod_cons, Finset.sum_cons, cls_mul (x.pow _) y, cls_pow x, smul_add, ← mul_smul]
    exact ⟨(x.pow _).mul y, add_le_add (smul_le_smul_of_nonneg_right (Nat.floor_le (by positivity)) (Nef.cls _).nonneg) le⟩

theorem Terms.vol_le_of_ample (h : S.Terms ξ ξ') (p : 0 < η) (le : ∀ᶠ k in S.𝒱, (S.term k).vol (ξ' k + η • S.u k • (S.term k).rulings) ≤ v * S.u k ^ card ι) :
    S.limit.vol ξ ≤ v := by
  classical
  have F k : Boxes (S.term k) := Classical.ofNonempty
  obtain ⟨ρ, rfl, e, terms⟩ := h.exists_sum
  obtain ⟨C, nef⟩ := h.vol_bounded
  have nef := nef.mono fun k h => h.1.add (((S.term k).nef_rulings.smul (S.pos k).le).smul p.le)
  have q := half_pos p
  have r := (S.boxes F).rational_cube q.le
  have a : (S.boxes F).Ample (of r) := (S.boxes F).ample_of_covers q fun _ _ => by simpa using Covers.refl _
  have v0 : 0 ≤ v := let ⟨k, n, le⟩ := (nef.and le).exists; nonneg_of_mul_nonneg_left (n.vol_nonneg.trans le) (pow_pos (S.pos k) _)
  refine (ρ.nef.vol_mono (NefSum.nef (ρ + of r)) (by simpa using (Nef.cls _).nonneg)).trans
    ((RootLe.of_tendsto ((eventually_gt_atTop 0).mono fun t t0 => .scale t0 ?_) fun _ => theorem_18_6_3 (a.add ρ)).full_le Fintype.card_ne_zero v0 (min_self _).ge)
  obtain ⟨N, eq, h⟩ := (terms.add (.single r (.of_forall fun k => (F k).rational_cube (mul_pos (S.pos k) q).le))).power t0.le
  refine eq ▸ rootLe (h.mono fun _ h => h.1) (mul_pos t0 q) ?_
  filter_upwards [h, le, nef] with k h le nef
  have u := S.pos k
  refine ((nef_ample (.cls _) (by positivity)).vol_mono (nef.smul t0.le) ?_).trans (by grw [vol_smul, le]; exact le_of_eq (by ring))
  grw [h.2, map_add, e, show termOf k (of r) = (S.term k).cls ((F k).cube (S.u k * (η / 2))) from (Finsupp.linearCombination_single ..).trans (one_smul ..),
    (F k).cls_cube (by positivity)]
  exact le_of_eq (by module)

theorem Terms.vol_le (h : S.Terms ξ ξ') (le : ∀ ε > 0, ∀ᶠ k in S.𝒱, (S.term k).vol (ξ' k) ≤ (v + ε) * S.u k ^ card ι) : S.limit.vol ξ ≤ v := by
  obtain ⟨C, b⟩ := (h.add S.terms_rulings).vol_bounded
  obtain ⟨_, nef⟩ := h.vol_bounded
  refine ge_of_tendsto (x := 𝓝[>] 0) ((Continuous.tendsto' (f := fun η => v + η + η * C) (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioc_mem_nhdsGT one_pos] with η ⟨p, l⟩
  refine h.vol_le_of_ample p ?_
  filter_upwards [b, nef, le η p] with k b nef le
  linear_combination Limit.vol_add_smul_le nef.1 ((S.term k).nef_rulings.smul (S.pos k).le) p.le l + le + η * (b.2 + nef.1.vol_nonneg)

end Sequence
end

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] [Nonempty ι] {𝓕 : Varieties Ω ι}
  {X : ∀ n, Sys (Ω n)} {J : Type} {Λ : ℝ} {α : Type} {s : Finset α}

section
variable {I' : Type} {Ω' : I' → Lin} [∀ n, Tensor (Ω' n)] [∀ n, Complete (Ω' n)] {𝓖 : Varieties Ω' ι} {c : ℝ}

variable (𝓕 𝓖) in
structure Multiplies (f : (∀ n, Sys (Ω n)) → ∀ n, Sys (Ω' n)) (c : ℝ) : Prop where
  pos : 0 < c
  rational {X : _} : 𝓕.Rational X → 𝓖.Rational (f X)
  mul {X Y : _} : 𝓕.Over X → 𝓕.Over Y → ∀ᶠ n in 𝓖.𝒰, f (X * Y) n = f X n * f Y n
  pow {X : _} (m : ℕ) : 𝓕.Over X → ∀ᶠ n in 𝓖.𝒰, f (X ^ m) n = f X n ^ m
  boxes : ∃ (F : Boxes 𝓕) (G : Boxes 𝓖) (a : ι → ℝ), (∀ i, 0 < a i) ∧ ∀ η, f (F.cube η) = G.sys (η • a)
  hull {X : _} {Λ : ℝ} : 𝓕.Over X → 0 ≤ Λ → 𝓖.hull (f X) (c * Λ) = c * 𝓕.hull X Λ

open Classical in
theorem Multiplies.hull_pow {f Y} (h : Multiplies 𝓕 𝓖 f c) (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (m : ℕ) (l : 0 ≤ Λ) :
    𝓖.hull ((f X * f Y) ^ m) (c * Λ) = c * 𝓕.hull ((X * Y) ^ m) Λ := by
  have r := (x.mul y).pow m
  have l' := mul_nonneg h.pos.le l
  rw [← h.hull r.over l, ← hullOver_univ (((h.rational x).mul (h.rational y)).over.pow m) l', ← hullOver_univ (h.rational r).over l']
  exact congrFun (hullOver_congr (by filter_upwards [h.pow m (x.mul y).over, h.mul x.over y.over] with n a b; rw [a, b]; rfl)) _

open Classical in
theorem Multiplies.vol {f} (h : Multiplies 𝓕 𝓖 f c) (x : 𝓕.Rational X) : 𝓖.vol (𝓖.cls (f X)) = c * 𝓕.vol (𝓕.cls X) := by
  obtain ⟨F, G, a, a0, e⟩ := h.boxes
  obtain ⟨δ, d, le⟩ := (eventually_all.2 fun i => eventually_le_nhds (a0 i)).exists_gt
  have n : Nef (∑ i, a i • 𝓖.ruling i) := .sum fun i _ => (𝓖.nef_ruling i).smul (a0 i).le
  rw [← volume_eq_vol (.cls _), ← volume_eq_vol (.cls _)]
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_volume (.cls _) n) ((tendsto_volume (.cls _) 𝓕.nef_rulings).const_mul c) ?_
  filter_upwards [eventually_mem_nhdsWithin] with η (p : 0 < η)
  have r := F.rational_cube p.le
  have y := (h.rational x).mul (h.rational r)
  have ample : G.Ample (of y) := G.ample_of_covers (mul_pos p d) fun t _ => by
    rw [power_single, NNReal.coe_one, mul_one]
    refine Covers.pow (.trans ?_ (G.covers (b := η • a) (fun _ => (mul_pos p d).le) fun i => mul_le_mul_of_nonneg_left (le i) p.le)) y.over (G.over _) _
    simpa only [e, mul_comm] using covers_mul (G.over (η • a)) (h.rational x).over
  have same {Λ t} (l : 0 ≤ Λ) (t0 : 0 ≤ t) : scaled 𝓖 ((of y).power t) t (c * Λ) = c * scaled 𝓕 ((of (x.mul r)).power t) t Λ := by
    simp only [scaled, power_single]
    rw [← mul_div_assoc, mul_assoc, h.hull_pow x r _ (by positivity)]
  have key {Λ} (l : 0 ≤ Λ) : min (𝓖.vol (toCl (of y))) (c * Λ) = c * min (𝓕.vol (toCl (of (x.mul r)))) Λ :=
    tendsto_nhds_unique_of_eventuallyEq (theorem_18_6_3 ample (mul_nonneg h.pos.le l)) ((theorem_18_6_3 (F.ample_mul x p) l).const_mul c)
      ((eventually_ge_atTop 0).mono fun _ => same l)
  obtain ⟨Λ, l, l₁, l₂⟩ := ((eventually_ge_atTop 0).and (((tendsto_id.const_mul_atTop h.pos).eventually_ge_atTop (𝓖.vol (toCl (of y)))).and
    (eventually_ge_atTop (𝓕.vol (toCl (of (x.mul r))))))).exists
  have key := ((min_eq_left l₁).symm.trans (key l)).trans (congrArg _ (min_eq_left l₂))
  simp only [toCl_single, NNReal.coe_one, one_smul] at key
  rw [cls_mul x r, F.cls_cube p.le, cls_mul (h.rational x) (h.rational r), e, (G.box (a := η • a) fun i => (mul_pos p (a0 i)).le).cls_eq] at key
  rw [volume_eq_vol ((Nef.cls _).add (n.smul p.le)), volume_eq_vol (nef_ample (.cls _) p.le), ← key]
  simp [Finset.smul_sum, mul_smul]

theorem Multiplies.inter {f} (h : Multiplies 𝓕 𝓖 f c) {X : α → ∀ n, Sys (Ω n)} (x : ∀ j, 𝓕.Rational (X j)) (e : s.card = card ι) :
    𝓖.inter (∏ j ∈ s, (𝓖.cls (f (X j)) : 𝓖.Chow)) = c * 𝓕.inter (∏ j ∈ s, (𝓕.cls (X j) : 𝓕.Chow)) := by
  rw [inter_prod_eq _ _ e, inter_prod_eq _ _ e, Finset.mul_sum]
  congr 1; ext t
  obtain ⟨Y, y, a, b⟩ : ∃ Y, 𝓕.Rational Y ∧ 𝓕.cls Y = ∑ j ∈ t, 𝓕.cls (X j) ∧ 𝓖.cls (f Y) = ∑ j ∈ t, 𝓖.cls (f (X j)) := by
    induction t using Finset.cons_induction with
    | empty => exact ⟨1, .one, by simp, (cls_congr (by simpa using h.pow 0 .one)).trans cls_one⟩
    | cons j t _ ih =>
      obtain ⟨Y, y, a, b⟩ := ih
      exact ⟨_, (x j).mul y, by simp [cls_mul (x j) y, a], (cls_congr (h.mul (x j).over y.over)).trans ((cls_mul (h.rational (x j)) (h.rational y)).trans (by simp [b]))⟩
  rw [← a, ← b, h.vol y, mul_left_comm]

end

open Classical in
theorem multiplies_refinement (𝓕 : Varieties Ω ι) (𝒱 : Ultrafilter J) :
    Multiplies 𝓕 (refinement 𝓕 𝒱 (fun _ => 1) fun _ => one_pos).limit (fun X => glue fun _ => X) 1 := by
  have F : Boxes 𝓕 := Classical.ofNonempty
  refine ⟨one_pos, fun {X} x => (Sequence.rational_limit (a := 𝓕.deg X) (.of_forall fun _ => x) fun i ε e => by simp [e.le]).1, fun _ _ => .of_forall fun _ => rfl,
    fun _ _ => .of_forall fun _ => rfl, ⟨F, Sequence.boxes _ fun _ => F, 1, by simp, fun η => by simp [Sequence.boxes]⟩, fun {X Λ} x l => ?_⟩
  have o := (Sequence.over_limit (S := refinement 𝓕 𝒱 (fun _ => 1) fun _ => one_pos)).2 (.of_forall fun _ => x)
  have p : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 ≤ η := eventually_mem_nhdsWithin.mono fun _ h => le_of_lt h
  rw [one_mul, one_mul, ← hullOver_univ x l]
  refine tendsto_nhds_unique (Sequence.tendsto_hull_limit (fun _ => F) o l) ((tendsto_hullOver_mul x (p.mono fun _ => F.rational_cube)
    (fun i _ => (tendsto_id.mono_left nhdsWithin_le_nhds).congr' (p.mono fun _ p => (F.deg_cube p i).symm)) l).congr fun η => ?_)
  simpa [hullOver_univ (x.mul (F.over _)) l] using Sequence.tendsto_hull (Sequence.over_cube (fun _ => F) o η) l

namespace Scale
open Sequence
variable (U : Scale J) (ξ ξ' : NefSum 𝓕)

theorem tame_bundle : (U.seq 𝓕).Tame fun k => ξ.power (U.u k) :=
  (Finite.exists_le fun i => 𝓕.degree i (toCl ξ)).imp fun C h => .of_forall fun k => ⟨ξ.rational _, fun i => by
    have := U.pos k
    refine ((degree_cls (ξ.rational _) i).ge.trans (degree_mono i (ξ.cls_power_le this.le))).trans ?_
    grw [map_smul, smul_eq_mul, h i, mul_comm]⟩

open Classical in
theorem vol_bundle : (U.seq 𝓕).limit.vol ((U.seq 𝓕).limit.cls (U.bundle ξ)) = 𝓕.vol (toCl ξ) := by
  refine le_antisymm ((Terms.cls (U.tame_bundle ξ)).vol_le fun ε e => .of_forall fun k => ?_)
    ((rootLe_hull (U.rational_bundle ξ)).full_le Fintype.card_ne_zero (Nef.cls _).vol_nonneg (by rw [theorem_18_6_2 U ξ ξ.nef.vol_nonneg, min_self]))
  have p := U.pos k
  refine ((Nef.cls _).vol_mono (ξ.nef.smul p.le) (ξ.cls_power_le p.le)).trans ?_
  rw [vol_smul, mul_comm]
  gcongr; linarith

theorem cls_bundle_add : (U.seq 𝓕).limit.cls (U.bundle (ξ + ξ')) = (U.seq 𝓕).limit.cls (U.bundle ξ) + (U.seq 𝓕).limit.cls (U.bundle ξ') := by
  obtain ⟨R, fixed, h⟩ := ξ.power_add ξ'
  obtain ⟨r, d⟩ := rational_limit (S := U.seq 𝓕) (X := fun _ => R) (a := 0) (.of_forall fun _ => fixed) fun i ε e => by
    simpa using (U.tendsto.const_mul_atTop e).eventually_ge_atTop (𝓕.deg R i)
  have x := (U.rational_bundle ξ).mul (U.rational_bundle ξ')
  rw [← cls_mul (U.rational_bundle ξ) (U.rational_bundle ξ')]
  have a := covers_limit (S := U.seq 𝓕) (X := fun k => power (ξ + ξ') (U.u k)) (Y := fun k => ξ.power (U.u k) * ξ'.power (U.u k))
    (.of_forall fun k => (h _ (U.pos k).le).1)
  have b := covers_limit (S := U.seq 𝓕) (X := fun k => ξ.power (U.u k) * ξ'.power (U.u k) * R) (Y := fun k => power (ξ + ξ') (U.u k))
    (.of_forall fun k => (h _ (U.pos k).le).2)
  have z := cls_eq_zero fun i => (d i).antisymm (deg_nonneg _ i)
  rw [← glue_mul] at a
  rw [← glue_mul, ← glue_mul] at b
  have y := U.rational_bundle (ξ + ξ')
  unfold bundle at x y ⊢
  have := b.cls_le (x.mul r) y
  rw [cls_mul x r, z, add_zero] at this
  exact this.antisymm (a.cls_le y x)

theorem inter_bundle (ξ : α → NefSum 𝓕) (e : s.card = card ι) :
    (U.seq 𝓕).limit.inter (∏ j ∈ s, ((U.seq 𝓕).limit.cls (U.bundle (ξ j)) : Chow _)) = 𝓕.inter (∏ j ∈ s, (toCl (ξ j) : 𝓕.Chow)) := by
  rw [inter_prod_eq _ _ e, inter_prod_eq _ _ e]
  congr! 2 with t
  rw [← map_sum, ← U.vol_bundle]
  exact congrArg _ (map_sum (AddMonoidHom.mk' (fun ξ : NefSum 𝓕 => (U.seq 𝓕).limit.cls (U.bundle ξ)) U.cls_bundle_add) ξ t).symm

end Scale

end
end Maass.Varieties.Printed.Limits

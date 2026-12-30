import Gln.GaussianModel.RankTwo.Multipliers.IdealMultipliers.Defs
import Gln.GaussianModel.RankTwo.Multipliers.IdealMultipliers.SectionQuotient
import Gln.GaussianModel.RankTwo.Multipliers.IdealMultipliers.LayerAbsorption
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Defs
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Local.Basic
import Gln.GaussianModel.RankTwo.Multipliers.Balls.PointsWithModule.Proportions

noncomputable section
namespace RankTwoForms.Label
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Surf SubsystemClass Algebraicity₂ Finset Filter

section
variable {Ω L : Lin} [Tensor Ω] [Tensor L] {k F : SubField Ω} {ι : Type} {X Y : SubsystemClass Ω} {N A : Ω.Sub Unit} {R : Set Site}

theorem exists_part (h : X.whole = sys N A) : ∃ C, subsystemClassMk C N A = X := by
  obtain ⟨C, M, B, rfl⟩ := X.exists_rep
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 (whole_subsystemClassMk C M B ▸ h)
  exact ⟨_, subsystemClassMk_perm ..⟩

theorem share_mul_le (ψ : Spot k F L) (x : X.Over k F) (y : Y.Over k F) : ψ.share (X * Y) ≤ ψ.share X := by
  refine (ψ.share_mono (x.mul y) (x.mul (over_full.2 y.whole)) (SubsystemClass.mul_le_mul le_rfl ?_)).trans_eq (ψ.share_mul_full x y.whole)
  obtain ⟨C, N, A, rfl⟩ := Y.exists_rep
  simpa using subsystemClassMk_le (over_subsystemClassMk.1 y).2.1

def impose (X : SubsystemClass Ω) (s : ℕ) : SubsystemClass Ω := if s = 0 then full X.whole else X

theorem exists_imposed (I : ι → SubsystemClass Ω) (h : ∀ j, (I j).Over k F) (t : Finset ι) (r : R.Countable) : ∃ (C : (ι → ℕ) → _) (N A : _),
    Antitone C ∧ (∀ s, On Rᶜ (C s)) ∧ On Rᶜ N ∧ On Rᶜ A ∧ ∀ s, subsystemClassMk (C s) N A = ∏ j ∈ t, impose (I j) (s j) := by
  induction t using Finset.cons_induction generalizing R with
  | empty => exact ⟨fun _ => ⊤, ⊤, ⊥, antitone_const, by simp, by simp, by simp, fun _ => rfl⟩
  | cons j t _ ih =>
    obtain ⟨D, M, B, T, c, d, oD, oM, oB, e⟩ := (I j).exists_off r
    obtain ⟨C, N, A, anti, oC, oN, oA, eq⟩ := ih (r.union c)
    have o (s : ℕ) : On T (if s = 0 then M else D) := by split_ifs <;> assumption
    have l := (over_subsystemClassMk.1 (e ▸ h j)).2.1
    refine ⟨fun s => (if s j = 0 then M else D) ⊓ C s, M ⊓ N, B ⊔ A, fun s s' h => inf_le_inf ?_ (anti h), fun s => by sites [o (s j)], by sites, by sites, fun s => ?_⟩
    · have := h j
      split_ifs <;> simp_all
    · rw [prod_cons, ← eq, ← subsystemClassMk_mul (o _) oM oB (by sites) (by sites) (by sites), ← e, impose]
      split_ifs <;> simp

end

section
variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {ι : Type} {X : SubsystemClass (Fun k)} {I : ι → SubsystemClass (Fun k)} {C N A : (Fun k).Sub Unit}

theorem ideal_prod (h : ∀ j, S.Ideal (I j)) (t : Finset ι) :
    S.Ideal (∏ j ∈ t, I j) ∧ (∏ j ∈ t, I j).whole = ∏ j ∈ t, (I j).whole ∧ S.div (∏ j ∈ t, I j) = ∑ j ∈ t, S.div (I j) := by
  induction t using Finset.cons_induction with
  | empty => exact ⟨by simpa [Sys.one_def, SubsystemClass.one_def] using Fixed.one.ideal (S := S), by simp, by simp [Surf.div]⟩
  | cons j t _ ih => simp [(h j).mul ih.1, Surf.div_mul (h j) ih.1, ih.2]

theorem ideal_impose (h : S.Ideal X) (s) : S.Ideal (impose X s) := by unfold impose; split_ifs; exacts [h.whole.ideal, h]

theorem ideal_iff : S.Ideal (subsystemClassMk C N A) ↔ S.Fixed (sys N A) ∧ S.V.const C ∧ C ≤ N ∧ N ≤ C ⊔ A := by
  have e (l : C ≤ N) (p : 0 < exc N A) : (subsystemClassMk C N A).share = 1 ↔ N ≤ C ⊔ A := by
    rw [share_subsys, div_eq_one_iff_eq p.ne', eq_comm, ← sub_eq_zero, ← Hulls.exc_sup_eq_sub_of_le l, sup_comm, excess_eq_zero₂]
  refine ⟨fun h => ?_, fun ⟨f, c, l, g⟩ => ?_⟩
  · have o := over_subsystemClassMk.1 h.isOver
    exact ⟨by simpa using h.whole, o.1, o.2.1, (e o.2.1 o.2.2.2.2).1 h.share⟩
  · have o := Sys.over_sys.1 f.isOver
    exact ⟨⟨over_subsystemClassMk.2 ⟨c, l, o⟩, by simpa⟩, (e l o.2.2).2 g⟩

theorem exists_ideal (x : S.FixedSub X) : ∃ Z, S.Ideal Z ∧ Z.whole = X.whole ∧
    ∀ {L : Lin} [Tensor L] (ψ : Spot S.V.const S.V.field L), ψ.share Z ≤ ψ.share X + (1 - X.share) := by
  obtain ⟨C, N, A, rfl⟩ := X.exists_rep
  obtain ⟨G, g, -, r, i, -⟩ := x.exists_complete Set.countable_empty (by simp) (by simp) (by simp)
  have o := over_subsystemClassMk.1 i.isOver
  have y : (subsystemClassMk G N A).Over S.V.const S.V.field := over_subsystemClassMk.2 ⟨g, le_sup_right.trans o.2.1, o.2.2⟩
  refine ⟨_, i, by simp, fun ψ => ?_⟩
  have h := ψ.share_le y
  have p := o.2.2.2.2
  grw [share_subsys, excess_le_rk₂, r, sub_div, div_self p.ne', ← share_subsys] at h
  linarith [ψ.share_submodular x.isOver y, ψ.share_nonneg (subsystemClassMk (C ⊓ G) N A)]

end

variable {K L : Ground} {ι Y : Type} [Fintype ι] [Finite Y] {I : ι → SubsystemClass (Fun K.k)} {Z : Y → SubsystemClass (Fun L.k)} {X W : Sys (Fun L.k)} {η μ Λ : ℝ}

structure Products (A : Ideals K Y) (I : ι → SubsystemClass (Fun K.k)) (s : Y → ι → ℕ) : Prop where
  whole : sys A.whole A.kernel = ∏ j, (I j).whole
  source (y) : K.S.cls (sys (A.source y) A.kernel) = K.S.cls (sys A.whole A.kernel) - ∑ j, (s y j : ℝ) • K.S.div (I j)
  least : K.S.cls (sys A.least A.kernel) = K.S.cls (sys A.whole A.kernel) - ∑ j, K.S.div (I j)

theorem exists_twisted (i : K.Hom L) (s : Y → ι → ℕ) (one : ∀ y j, s y j ≤ 1) (y₀ : Y) (hI : ∀ j, K.S.Ideal (I j)) (z : ∀ y, L.S.Ideal (Z y))
    (w : ∀ y, (Z y).whole = W) (x : Absorbs L.S.V.const L.S.V.field η μ X W) (lo : 1 ≤ μ) (hi : μ ≤ Λ) :
    ∃ (A : Ideals K Y) (T : Y → SubsystemClass _), Products A I s ∧ Nonempty (Multiplied i A y₀ η Λ fun y => L.S.cls (T y).sub) ∧
      ∀ y, L.S.Ideal (T y) ∧ (T y).whole = W * (Fun.map i.emb).sysMap (∏ j, (I j).whole) ∧ ∀ (j) {M : Lin} [Tensor M] (ψ : Spot L.S.V.const L.S.V.field M),
        ψ.share (T y) ≤ ψ.share (Z y * i.subsystemClassMap (I j) ^ s y₀ j) + ψ.share (Z y₀ * i.subsystemClassMap (I j) ^ s y j) := by
  classical
  obtain ⟨N, A, rfl⟩ := W.exists_rep
  choose D e using fun y => exists_part (w y)
  obtain rfl := funext e
  have d (y) := ideal_iff.1 (z y)
  choose φ h using fun y => exists_isRatio (d y).1 (d y).2.1 (d y₀).2.1 (d y).2.2.1 (d y₀).2.2.1 (d y).2.2.2 (d y₀).2.2.2
  obtain ⟨R, r, ratio, oD, oN, oA⟩ := Site.exists_large
    ((eventually_all.2 h).and ((eventually_all.2 fun y => eventually_on (D y)).and ((eventually_on N).and (eventually_on A))))
  obtain ⟨C, V, B, anti, oC, oV, oB, eq⟩ := exists_imposed I (fun j => (hI j).isOver) univ r
  have all (t) := eq t ▸ ideal_prod (fun j => ideal_impose (hI j) (t j)) univ
  have c (t) := ideal_iff.1 (all t).1
  have whole : sys V B = ∏ j, (I j).whole := by simpa [impose] using (all 1).2.1
  have cls {t} (l : t ≤ 1) : K.S.cls (sys (C t) B) = K.S.cls (sys V B) - ∑ j, (t j : ℝ) • K.S.div (I j) := by
    have this (j) : (t j : ℝ) • K.S.div (I j) = K.S.div (impose (I j) (t j)) := by obtain h | h := Nat.le_one_iff_eq_zero_or_eq_one.1 (l j) <;> simp [impose, h]
    simp [this, ← (all t).2.2, (all t).1.div_eq]
  let b := Fun.map i.emb
  have ob {U : (Fun K.k).Sub Unit} (o : On Rᶜ U) : On Rᶜ (b U) := by simpa
  have mul (y t) : subsystemClassMk (D y) N A * i.subsystemClassMap (subsystemClassMk (C t) V B) = subsystemClassMk (D y ⊓ b (C t)) (N ⊓ b V) (A ⊔ b B) := by
    rw [SitedFieldEmbedding.subsystemMap_subsys, subsystemClassMk_mul (oD y) oN oA (ob (oC t)) (ob oV) (ob oB)]
  have part (y t) := mul y t ▸ (z y).mul (i.change.ideal (all t).1)
  have twisted (y) : L.S.Ideal (subsystemClassMk (D y ⊓ b (C (s y₀)) ⊔ D y₀ ⊓ b (C (s y))) (N ⊓ b V) (A ⊔ b B)) := by
    have p := ideal_iff.1 (part y (s y₀))
    have q := ideal_iff.1 (part y₀ (s y))
    exact ideal_iff.2 ⟨p.1, Class.sup _ p.2.1 q.2.1, sup_le p.2.2.1 q.2.2.1, p.2.2.2.trans (sup_le_sup_right le_sup_left _)⟩
  obtain ⟨M, E, U, -, apart, oM, oE, rfl⟩ := X.exists_off r
  replace oM := On.compl oM apart
  replace oE := On.compl oE apart
  have pos := (Sys.over_sys.1 (d y₀).1.isOver).2.2
  have const {U : (Fun K.k).Sub Unit} (h : K.S.V.const U) : L.S.V.const (b U) := by
    obtain ⟨e, q⟩ := i.change
    exact (congr($q U) : e U = b U) ▸ e.const h
  refine ⟨⟨B, V, C 1, (C <| s ·), (c 1).1, (c 1).2.1, fun _ => (c _).2.1, fun y => anti (one y), fun _ => (c _).2.2.1, (c 1).2.2.2⟩, _,
    ⟨whole, fun y => cls (one y), by simpa using cls le_rfl⟩, ⟨⟨φ, fun y => (ratio y).subsheaf, R, fun y => (ratio y).on, ⟨oB, oV, oC _, fun _ => oC _⟩,
      fun y => ?_, M, E, μ, x.isOver, oM, oE, lo, hi, x.full, fun y => ?_⟩⟩, fun y => ⟨twisted y, ?_, fun j _ _ ψ => ?_⟩⟩
  · have f := fixed_sys.1 (sub_subsystemClassMk (Ω := Fun L.k) .. ▸ (twisted y).sub)
    have h := ((ratio y).poles (const (c _).2.1) (const (c _).2.1) (ob (oC _)) (ob (oC _)) (ob oB) f.2.2.2).smul (inv_pos.2 pos).le
    rw [poles_kernel f.1 f.2.1, eq_of_div_eq_one ((share_subsys ..).symm.trans (twisted y).share), excess_inf_sup_of_on_compl₂ oN oA (ob oV) (ob oB), mul_smul,
      inv_smul_smul₀ pos.ne', inv_smul_smul₀ pos.ne'] at h
    simpa using h
  · have m := Sys.over_sys.1 x.isOver
    have h := x.le
    rw [mul_comm, sys_mul oN oA oM oE, Sys.hull_sys, excess_inf_sup_of_on_compl₂ oN oA oM oE, div_le_iff₀ (mul_pos pos m.2.2)] at h
    exact le_of_mul_le_mul_left (((ratio y).hull m.1 oM oE (by linarith)).trans (by linarith)) pos
  · rw [← whole, SitedFieldEmbedding.sysMap_sys, sys_mul oN oA (ob oV) (ob oB), whole_subsystemClassMk]
  · have key (y y') : ψ.share (subsystemClassMk (D y ⊓ b (C (s y'))) (N ⊓ b V) (A ⊔ b B)) ≤ ψ.share (subsystemClassMk (D y) N A * i.subsystemClassMap (I j) ^ s y' j) := by
      have o := (i.change.ideal (ideal_impose (hI j) (s y' j))).isOver
      rw [← mul, eq, ← mul_prod_erase _ _ (mem_univ j), map_mul, ← mul_assoc]
      refine (share_mul_le ψ ((z y).isOver.mul o) (i.change.ideal (ideal_prod (fun j => ideal_impose (hI j) _) _).1).isOver).trans ?_
      obtain h | h := Nat.le_one_iff_eq_zero_or_eq_one.1 (one y' j)
      · exact (share_mul_le ψ (z y).isOver o).trans (by simp [h])
      · simp [h, impose]
    linarith [ψ.share_submodular (part y (s y₀)).isOver (part y₀ (s y)).isOver, key y y₀, key y₀ y,
      ψ.share_nonneg (subsystemClassMk (D y ⊓ b (C (s y₀)) ⊓ (D y₀ ⊓ b (C (s y)))) (N ⊓ b V) (A ⊔ b B))]

end RankTwoForms.Label

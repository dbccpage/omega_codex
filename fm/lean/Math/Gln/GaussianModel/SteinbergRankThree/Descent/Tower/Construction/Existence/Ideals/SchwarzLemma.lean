import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Ideals.SchwarzLemma
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Nagata.HammingIdeal

namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology SubsystemClass

open Nagata
variable {K L : Ground} {O : Origin₃ K} {B B' : Ball} {u v : ℕ → ℕ} {l l' : ℕ} {X : ℕ → SubsystemClass (Fun L.k)} {P Q : ℕ → Sys (Fun L.k)} {ε c : ℝ}

namespace Schwarz
variable (top : Tendsto u 𝒩 atTop)
include top

variable (h : O.Small B) (z : RankTwoForms.Centre K L)
include h

theorem terms₃ : HasTerms (idealDivisor (fam L u) fun i => O.ham z B (u i)) fun _ => O.divisor z B := by
  convert (hasTerms_pow top (O.fixed_hamming z B 1).2).sub (h.proper.hasTerms_sub z top) using 1
  · simp [idealDivisor]
  · simp [Origin₃.rest, show L.S.cls ((Fun.map z.emb).sysMap (O.prod B.members)) = z.cl (K.S.cls (O.prod B.members)) by simpa using O.cls_whole z B.members 1]

theorem orthogonal₃ (x : z.Based u X) : (fam L u).dot (idealDivisor (fam L u) fun i => O.ham z B (u i)) ((fam L u).cls fun i => (X i).whole) = 0 := by
  obtain ⟨W, w, e⟩ := x.whole
  obtain ⟨Y, y, i, j⟩ := exists_converges w
  have a := rational_up z.toHom w; have b := rational_up z.toHom y.rational
  rw [Varieties.cls_congr (𝓕 := fam L u) (Y := up z.toHom W) e, ((incl_up _ i).cls_le a.over b).antisymm ((incl_up _ j).cls_le b.over a)]
  exact tendsto_nhds_unique ((terms₃ top h z).dot top (.up z.toHom y)) (by simp only [Surf.dot_comm (O.divisor z B), (h.isGeneric z).orthogonal, tendsto_const_nhds])

omit h in
theorem based₃ (l : ℕ) : z.Based u fun i => O.ham z B (l * u i) :=
  ⟨.of_forall fun _ => (O.fixed_hamming ..).1, _, (rational_pow top (O.fixed_prod B.members)).pow l, by simp [pow_mul']⟩

omit top h in
theorem pow_le₃ (p : 0 < l) (n) : O.ham z B n ^ l ≤ O.ham z B (l * n) := by
  induction l, p using Nat.le_induction with
  | base => simp
  | succ l _ ih =>
    grw [pow_succ, ih, add_one_mul]
    exact (hamming_mul_le ..).trans (hamming_anti _ _ (by simpa [mul_add] using Nat.ceil_add_le ..))

end Schwarz

open Schwarz

theorem isIdeal_hamming (h : O.Small B) (z : RankTwoForms.Centre K L) (top : Tendsto u (hyperfilter ℕ) atTop) (p : 0 < l) : IsIdeal (fam L u) fun i => O.ham z B (l * u i) :=
  ⟨isPart z (based₃ top z l), limShare_eq ((h.proper.tendsto_share z).comp (top.const_mul_atTop' p))⟩

theorem localShare_le_of_error₃ (h : O.Small B) (z : RankTwoForms.Centre K L) (top : Tendsto u (hyperfilter ℕ) atTop) (p : 0 < l) (x : z.Based u X) (e : O.error z B (l • u) X ≤ ε) :
    Short (localShare (fam L u) (fun i => O.ham z B (l * u i)) X) (l * √(ε * O.weight B)) := by
  have t : Tendsto (l • u) 𝒩 atTop := top.const_mul_atTop' p
  have k := isIdeal_hamming h z top p
  have one : IsIdeal (fam L u) fun i => O.ham z B (u i) := by simpa using isIdeal_hamming h z top one_pos
  have y := isPart z x
  have sum := k.add y
  have lo := localShare_nonneg k y
  have hi := (localShare_le_divisor k y).trans (divisor_anti (one.pow l).1 k.1 (.of_forall fun _ => pow_le₃ z p _))
  have main := h.le_dot_div z t sum.isOver (sq_le top t sum.whole (c := (l : ℝ)⁻¹) (by simp [mul_comm])).1 (sum.2 ▸ sum.tendsto)
  have err := (O.error_add_le z B (l • u) k.isOver y.1).trans (add_le_add (h.error_hamming_one z t le_rfl).le e)
  have mass : (fam L (l • u)).dot ((fam L (l • u)).cls fun i => (O.ham z B (l * u i)).sub) (idealDivisor _ fun i => O.ham z B (l * u i)) = _ :=
    ((h.proper.hasTerms_sub z t).dot_eq t (terms₃ t h z)).trans (h.dot_rest z)
  have e0 := (O.error_nonneg z B _ y.1).trans e
  have w := h.weight_pos
  rw [localShare, k.divisor_eq_mk_idealDivisor, sum.divisor_eq_mk_idealDivisor, ← map_sub] at lo hi ⊢
  rw [divisor_pow one, one.divisor_eq_mk_idealDivisor, ← map_smul] at hi
  have key : (fam L u).dot ((fam L u).cls fun i => (O.ham z B (l * u i)).sub)
      ((idealDivisor _ fun i => O.ham z B (l * u i)) - idealDivisor _ ((fun i => O.ham z B (l * u i)) + X)) ≤ l ^ 2 * (2 * (ε * O.weight B)) := by
    simp only [idealDivisor, map_sub, dot_thick top p t k.sub, k.sub, k.whole, sum.sub, sum.whole, ← mul_sub] at main mass ⊢
    simp only [Pi.smul_apply, smul_eq_mul] at main
    gcongr _ * ?_; nlinarith
  have a := dot_le_of_mk_le ((map_zero _).trans_le lo) (.cls fun i => (((fun i => O.ham z B (l * u i)) + X) i).sub)
  have b := dot_le_of_mk_le hi (.cls fun i => (X i).whole)
  rw [cls_sub_add k.1 y] at a
  rw [LinearMap.map_smul₂, orthogonal₃ top h z x, smul_zero] at b
  refine ⟨by positivity, ?_, ?_⟩ <;> rw [deg_mk_mul_mk]
  · refine (dot_le_of_mk_le hi (fam L u).nef_rulings).trans_eq ?_
    rw [LinearMap.map_smul₂, (terms₃ top h z).dot_eq top .rulings]; simp [Surf.dot, h.divisor_fst]
  rw [Varieties.dot_comm] at key
  rw [mul_pow, Real.sq_sqrt (by positivity), map_sub ((fam L u).dot _)]
  generalize (fam L u).dot (_ - _) = f at a b key ⊢
  simp only [idealDivisor, map_sub, map_add, LinearMap.map_zero₂] at a ⊢
  linarith

theorem hamming_coprime_of_orthogonal (h : O.Small B) (h' : O.Small B') {z z' : RankTwoForms.Centre K L} (e : z.toHom = z'.toHom) (top : Tendsto u (hyperfilter ℕ) atTop) (p : 0 < l) (p' : 0 < l')
    (o : Surf.dot (O.divisor z B) (O.divisor z' B') = 0) : divisor (fam L u) ((fun i => O.ham z B (l * u i)) + fun i => O.ham z' B' (l' * u i)) = 0 := by
  have one {B} (h : O.Small B) (z : RankTwoForms.Centre K L) : IsIdeal (fam L u) fun i => O.ham z B (u i) := by simpa using isIdeal_hamming h z top one_pos
  have thick {B l X} (h : O.Small B) (z : RankTwoForms.Centre K L) (p : 0 < l) (x : IsPart (fam L u) X) (c : divisor (fam L u) (X + fun i => O.ham z B (u i)) = 0) :
      divisor (fam L u) ((fun i => O.ham z B (l * u i)) + X) = 0 := by
    have k := (isIdeal_hamming h z top p).1.add x
    refine ((divisor_anti (((one h z).pow l).1.add x) k (.of_forall fun _ => SubsystemClass.add_le_add (pow_le₃ z p _) le_rfl)).trans ?_).antisymm (divisor_nonneg k)
    clear k p
    induction l with
    | zero => simpa using divisor_add_le isIdeal_one x
    | succ l ih => grw [pow_succ, divisor_mul_add_le ((one h z).pow l) (one h z) x, ih, divisor_add_comm, c, add_zero]
  have k := one h z; have k' := one h' z'
  refine thick h z p (isIdeal_hamming h' z' top p').1 (thick h' z' p' k.1 ?_)
  have b (z : RankTwoForms.Centre K L) (B) : z.Based u fun i => O.ham z B (u i) := by simpa using based₃ (O := O) (B := B) top z 1
  have o₁ := orthogonal₃ top h z (b z B)
  have o₂ := orthogonal₃ top h z (e ▸ b z' B')
  have o₃ := orthogonal₃ top h' z' (e ▸ b z B)
  have o₄ := ((terms₃ top h' z').dot_eq top (terms₃ top h z)).trans ((Surf.dot_comm ..).trans o)
  have o₅ : _ = (0 : ℝ) := ((terms₃ top h z).dot_eq top .rulings).trans (by simp [Surf.dot, h.divisor_fst])
  obtain ⟨J, hj⟩ : ∃ J : ℕ → _, ∀ i, O.ham z B (u i) = J i := ⟨_, fun _ => rfl⟩
  obtain ⟨J', hj'⟩ : ∃ J : ℕ → _, ∀ i, O.ham z' B' (u i) = J i := ⟨_, fun _ => rfl⟩
  simp only [hj, hj'] at o₁ o₂ o₃ o₄ o₅ k k' ⊢
  eta_reduce at o₁ o₂ o₃ o₄ o₅ k k' ⊢
  have sum := k.add k'.1
  have hi := divisor_add_le k k'.1
  have hi' := divisor_add_le k' k.1
  rw [sum.divisor_eq_mk_idealDivisor, k.divisor_eq_mk_idealDivisor] at hi
  rw [divisor_add_comm, sum.divisor_eq_mk_idealDivisor, k'.divisor_eq_mk_idealDivisor] at hi'
  have n := (NS.nef_cls (𝓕 := fam L u) fun i => ((J + J') i).whole).add NS.nef_H
  have lo := divisor_nonneg sum.1
  rw [sum.divisor_eq] at lo ⊢
  refine sub_eq_zero.2 (add_right_cancel (NS.eq_of_le_of_vol ((NS.nef_cls _).add NS.nef_H) n
    ((NS.nef_H.vol_mono n (le_add_of_nonneg_left (NS.cls_nonneg _))).trans_lt' (by rw [NS.vol_H]; simp)) (add_le_add (sub_nonneg.1 lo) le_rfl) ?_)).symm
  have a₁ := dot_le_of_mk_le hi (.cls fun i => (J i).whole)
  have a₂ := dot_le_of_mk_le hi (.cls fun i => (J' i).whole)
  have a₃ := dot_le_of_mk_le hi (fam L u).nef_rulings
  have a₄ := dot_le_of_mk_le hi (.cls fun i => ((J + J') i).sub)
  have a₅ := dot_le_of_mk_le hi' (α := ((fam L u).cls fun i => (J i).whole) - idealDivisor _ J) (by simpa [idealDivisor] using .cls _)
  rw [← map_add, ← map_add, NS.vol_mk, NS.vol_mk, Varieties.vol_eq_dot, Varieties.vol_eq_dot,
    show ((fam L u).cls fun i => ((J + J') i).whole) = _ by simpa [Pi.mul_def] using Varieties.cls_mul k.whole k'.whole]
  rw [cls_sub_add k.1 k'.1] at a₄ ⊢
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, Varieties.dot_comm _ (idealDivisor _ (J + J'))] at a₄ a₅ ⊢
  linarith

end RankTwoForms.Hybrid

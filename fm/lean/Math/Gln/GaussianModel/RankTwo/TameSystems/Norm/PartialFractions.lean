import Gln.GaussianModel.RankTwo.TameSystems.Basic
import Gln.GaussianModel.RankTwo.TameSystems.Norm.SumKernel
import Gln.GaussianModel.RankTwo.TameSystems.GeneralSubspaces.GeneralSections
import Gln.GaussianModel.MaassForms.Variety.Divisor.GapFilling

namespace Maass.Norms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Set Fractions

theorem isNext_of_section {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {S U V : Set Site} {δ ε : ℝ} {N A G P Q B : Ω.Sub Unit} (h : k.Rich) (n : k N)
    (r : 0 < exc N A) (oN : On S N) (oA : On S A) (s : General.IsSection k S U δ N A G) (v : V.Countable) (d : Disjoint U V) (oP : On V P) (oQ : On V Q)
    (oB : On V B) (g : Generates k P Q B) (e : δ ≤ ε * exc N A) : letI P' := sys (P ⊓ G) (B ⊔ A); letI R := sys (Q ⊓ G ⊔ P ⊓ N) (B ⊔ A)
    Gen k P' R ∧ IsNext k ε (sys N A) (sys P B) (sys Q B) R ∧ ∀ M Λ, M.Over k ⊤ → 0 ≤ Λ → (P' * M).hull k Λ = (sys P B * M).hull k Λ := by
  obtain ⟨u, sub, oG, kG, le, rG, gen, hall⟩ := s
  have eG {Y B : Ω.Sub Unit} (y : On Uᶜ Y) (b : On Uᶜ B) : exc (Y ⊓ G) (B ⊔ A) = exc Y B * exc N A :=
    gen ▸ excess_inf_sup_of_on_compl₂ y b (by sites) (by sites)
  have eN {Y B : Ω.Sub Unit} (y : On Sᶜ Y) (b : On Sᶜ B) : exc (Y ⊓ N) (B ⊔ A) = exc Y B * exc N A := excess_inf_sup_of_on_compl₂ y b (by sites) (by sites)
  have sN {Y B : Ω.Sub Unit} (y : On Sᶜ Y) (b : On Sᶜ B) : sys Y B * sys N A = sys (Y ⊓ N) (B ⊔ A) := sys_mul y b (by sites) (by sites)
  have hG {Y B Λ} (m : k Y) (l : 0 ≤ Λ) (y : On Uᶜ Y) (b : On Uᶜ B) : rawHull k Λ (Y ⊓ G) (B ⊔ A) = rawHull k Λ Y B * exc N A :=
    le_antisymm ((unnormalisedHull_mono l le_rfl le_rfl le_sup_left).trans (rG ▸ unnormalisedHull_inf_const h l m kG y b (by sites)).le)
      (gen ▸ le_unnormalisedHull_inf_sup h l m kG y b (by sites) (by sites))
  have off {Y : Ω.Sub Unit} (y : On Uᶜ Y) : On Sᶜ Y := On.mono y (compl_subset_compl.2 sub)
  have all {P Q B} (g : Generates k P Q B) (p : On Uᶜ P) (q : On Uᶜ Q) (b : On Uᶜ B) :
      Generates k (P ⊓ G) (Q ⊓ N) (B ⊔ A) ∧ Between k (P ⊓ G) (Q ⊓ G ⊔ P ⊓ N) (Q ⊓ N) :=
    ⟨⟨k.inf g.lo kG, k.inf g.hi n, inf_le_inf g.le le, by rw [eG p b, eN (off q) (off b), g.eq], eN (off q) (off b) ▸ mul_pos g.pos r⟩,
      Class.sup _ (k.inf g.hi kG) (k.inf g.lo n), le_sup_of_le_left (inf_le_inf_right _ g.le), sup_le (inf_le_inf_left _ le) (inf_le_inf_right _ g.le)⟩
  have mul {M : Sys Ω} (m : M.Over k ⊤) : ∃ P' Q' B', On Uᶜ P' ∧ On Uᶜ Q' ∧ On Uᶜ B' ∧ Generates k P' Q' B' ∧ sys P B * M = sys P' B' ∧
      sys Q B * M = sys Q' B' ∧ sys (P ⊓ G) (B ⊔ A) * M = sys (P' ⊓ G) (B' ⊔ A) ∧ sys (Q ⊓ G ⊔ P ⊓ N) (B ⊔ A) * M = sys (Q' ⊓ G ⊔ P' ⊓ N) (B' ⊔ A) := by
    clear hall eG eN sN hG off all
    obtain ⟨M, C, W, -, d', oM, oC, rfl⟩ := M.exists_off (u.union v)
    replace oM := On.compl oM d'; replace oC := On.compl oC d'
    refine ⟨P ⊓ M, Q ⊓ M, B ⊔ C, by sites, by sites, by sites, g.mul m oP oQ oB (by sites) (by sites), ?_, ?_, ?_, ?_⟩ <;>
      rw [sys_mul (by sites) (by sites) oM oC]
    · rw [inf_right_comm, sup_right_comm]
    · rw [Indep.sup_inf (by sites) (by sites), inf_right_comm, inf_right_comm P, sup_right_comm]
  have ⟨g', b'⟩ := all g (On.compl oP d) (On.compl oQ d) (On.compl oB d)
  refine ⟨(g'.lower b').gen, ⟨sN (off (On.compl oQ d)) (off (On.compl oB d)) ▸ (g'.upper b').gen, fun {M Λ} m l => ?_, fun {M Λ} m l => ?_⟩,
    fun M Λ m l => ?_⟩ <;> obtain ⟨P, Q, B, p, q, b, g, eP, eQ, eP', eR⟩ := mul m <;> have ⟨g', b'⟩ := all g p q b
  · have sub := (add_le_add le_rfl (unnormalisedHull_mono (k := k) l le_rfl (le_inf (inf_le_inf_right G g.le) (inf_le_inf_left P le)) le_rfl)).trans
      (unnormalisedHull_submodular l (Q ⊓ G) (B ⊔ A) (P ⊓ N) (B ⊔ A))
    rw [sup_idem, inf_idem, hG g.lo l p b, hG g.hi l q b] at sub
    simp only [eP, eQ, eR, sN (off p) (off b), Sys.hull_sys, (g'.upper b').eq, eN (off q) (off b), eN (off p) (off b), g.eq]
    have := g.pos
    field_simp; linarith
  · obtain ⟨Y, y, oY, lo, hi, i⟩ := hall P Q B Λ p q b g.lo g.hi g.le l
    have := g.pos
    grw [e] at i
    refine ⟨P, Y, Q, B, g, ⟨y, lo, hi⟩, eP.symm, eQ.symm, ?_⟩
    simp only [eQ, eR, sN (off q) (off b), sN oY (off b), tail_sys, Sys.hull_sys, (g'.upper b').eq, eN (off q) (off b), eN oY (off b),
      (g.upper ⟨y, lo, hi⟩).eq]
    have := g.pos
    field_simp; linarith
  · simp only [eP, eP', Sys.hull_sys, hG g.lo l p b, eG p b, mul_div_mul_right _ _ r.ne']

end Maass.Norms

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology Norms Fractions
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {X Y P Q : ∀ n, Sys (Ω n)} {b c : ℝ}

variable (𝓕) in
structure IsUnitOf (P Q : ∀ n, Sys (Ω n)) : Prop where
  gens : Gens 𝓕 P Q
  size : ∀ᶠ n in 𝓕.𝒰, (P n).size = (Q n).rank
  neutral : ∀ᶠ n in 𝓕.𝒰, ∀ M Λ, Sys.Over M (𝓕.const n) ⊤ → 0 ≤ Λ → (P n * M).hull (𝓕.const n) Λ = M.hull (𝓕.const n) Λ

omit [∀ n, Complete (Ω n)] in
theorem IsUnitOf.one : 𝓕.IsUnitOf 1 1 := ⟨.of_forall fun _ => Gen.refl (F := ⊤) .one, by simp, by simp⟩

theorem IsUnitOf.exists_next (h : 𝓕.IsUnitOf P Q) (q : 𝓕.LowerLe Q b) (x : 𝓕.LowerLe X c) : ∃ P' R, 𝓕.IsUnitOf P' R ∧ 𝓕.LowerLe R √(b ^ 2 + c ^ 2) ∧
    (∀ i, 𝓕.deg R i = 𝓕.deg Q i + 𝓕.deg X i) ∧ ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, IsNext (𝓕.const n) ε (X n) (P n) (Q n) (R n) := by
  obtain ⟨K, g⟩ := Filter.skolem.1 h.gens
  obtain ⟨M, g⟩ := Filter.skolem.1 g
  obtain ⟨B, g⟩ := Filter.skolem.1 g
  have eQ := g.mono fun _ h => h.2.2.symm
  replace q : 𝓕.LowerLe (fun n => sys (M n) (B n)) b := ⟨q.1.congr eQ, q.2, lower_congr eQ ▸ q.3⟩
  choose V v oK oM oB using fun n => Site.exists_large ((eventually_on (K n)).and ((eventually_on (M n)).and (eventually_on (B n))))
  choose N A S s d oN oA e using fun n => (X n).exists_off (v n)
  obtain rfl := funext e
  obtain ⟨ε, e0, t, -⟩ := exists_slow_pos (l := (𝓕.𝒰 : Filter I)) (p := fun _ _ => True) (by simp)
  obtain ⟨G, U, gen, sec⟩ := x.1.exists_isSection (ε := fun n => if 0 < exc (N n) (A n) then ε n * exc (N n) (A n) else 1)
    (fun n => by split_ifs with p; exacts [mul_pos (e0 n) p, one_pos]) v (.of_forall fun n => ⟨s n, oN n, oA n⟩) (.of_forall d)
  have next {n} (o : (sys (N n) (A n)).Over (𝓕.const n) (𝓕.field n)) (k : General.IsSection _ _ _ (if 0 < exc (N n) (A n) then ε n * exc (N n) (A n) else 1) _ _ (G n) ∧
      Disjoint (V n) (U n)) (g) {η} (l : ε n ≤ η) := have ⟨c, _, r⟩ := Sys.over_sys.1 o
    isNext_of_section (𝓕.term n).rich c r (oN n) (oA n) k.1 (v n) k.2.symm (oK n) (oM n) (oB n) g ((ite_eq_left r).trans_le (mul_le_mul_of_nonneg_right l r.le))
  have sites : ∀ᶠ n in 𝓕.𝒰, ∃ S, (On S (N n) ∧ On S (A n) ∧ On S (G n)) ∧ On Sᶜ (M n) ∧ On Sᶜ (B n) ∧ On Sᶜ (K n) := sec.mono fun n ⟨k, d⟩ =>
    ⟨_, ⟨On.mono (oN n) k.subset, On.mono (oA n) k.subset, k.on⟩, On.compl (oM n) d.symm, On.compl (oB n) d.symm, On.compl (oK n) d.symm⟩
  have triv : ∀ᶠ n in 𝓕.𝒰, 𝓕.const n (K n) ∧ Trivial (M n) (B n) (K n) := by
    filter_upwards [g, h.size] with n ⟨g, p, q⟩ s using ⟨g.lo, g.le, by simpa [← p, ← q] using s, g.eq⟩
  have triv' : ∀ᶠ n in 𝓕.𝒰, 𝓕.const n (G n) ∧ Trivial (N n) (A n) (G n) := sec.mono fun n ⟨k, _⟩ => ⟨k.const, k.le, k.rk_eq, k.exc_eq⟩
  have r := x.join q triv' triv sites
  have cls := gen.cls_eq x.1 q.1 ⟨triv.mono fun _ h => h.1, triv.mono fun _ h => h.2.le, tendsto_const_nhds.congr' (by
    filter_upwards [triv, q.1.over] with n t o; rw [t.2.exc_eq, div_self (Sys.over_sys.1 o).2.2.ne'])⟩ sites
  have eq (n) : sys (G n ⊓ M n ⊔ N n ⊓ K n) (A n ⊔ B n) = sys (M n ⊓ G n ⊔ K n ⊓ N n) (B n ⊔ A n) := by rw [inf_comm, inf_comm (N n), sup_comm (A n)]
  simp only [sup_comm (N _ ⊓ K _)] at cls
  refine ⟨fun n => sys (K n ⊓ G n) (B n ⊔ A n), _, ⟨?_, ?_, ?_⟩, add_comm (c ^ 2) _ ▸ r, fun i => ?_, fun η p => ?_⟩
  · filter_upwards [x.1.over, sec, g] with n o k g using eq n ▸ (next o k g.1 le_rfl).1
  · filter_upwards [triv, triv', sites] with n ⟨_, t⟩ ⟨_, t'⟩ ⟨S, o, o'⟩
    rw [Sys.size_sys, Sys.rank_sys, t'.exc_inf_sup_inf_eq_mul t o o', inf_comm, (On.indep_compl o.2.2 o'.2.2).rk_inf, t.rk_eq, t'.rk_eq]
  · filter_upwards [x.1.over, sec, g, h.neutral] with n o k g h M Λ m l
    rw [(next o k g.1 le_rfl).2.2 M Λ m l, g.2.1, h M Λ m l]
  · rw [← degree_cls r.1, cls, map_add, degree_cls x.1, degree_cls q.1, deg_congr eQ, add_comm]
  · filter_upwards [x.1.over, sec, g, t.eventually_le_const p] with n o k g l
    rw [eq, ← g.2.1, ← g.2.2]
    exact (next o k g.1 l).2.1

theorem LowerLe.exists_fractions (x : 𝓕.LowerLe X b) : ∃ P B : ℕ → ∀ n, Sys (Ω n), B 0 = 1 ∧ ∀ l : ℕ, 𝓕.IsUnitOf (P l) (B l) ∧
    (∀ i, 𝓕.deg (B l) i = l * 𝓕.deg X i) ∧ 𝓕.LowerLe (B l) (√l * b) ∧ ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, IsNext (𝓕.const n) ε (X n) (P l n) (B l n) (B (l + 1) n) := by
  choose! P R unit low deg next using fun (l : ℕ) (p : _ × _) (h : 𝓕.IsUnitOf p.1 p.2) (q : 𝓕.LowerLe p.2 (√l * b)) => h.exists_next q x
  let f : ℕ → (∀ n, Sys (Ω n)) × ∀ n, Sys (Ω n) := Nat.rec (1, 1) fun l p => (P l p, R l p)
  have k (l) : 𝓕.IsUnitOf (f l).1 (f l).2 ∧ (∀ i, 𝓕.deg (f l).2 i = l * 𝓕.deg X i) ∧ 𝓕.LowerLe (f l).2 (√l * b) := by
    induction l with
    | zero => exact ⟨.one, by simp [f], by simpa [f] using (Even.one (𝓕 := 𝓕)).lowerLe⟩
    | succ l h =>
      refine ⟨unit l _ h.1 h.2.2, fun i => (deg l _ h.1 h.2.2 i).trans (by rw [h.2.1, Nat.cast_succ, add_one_mul]), (low l _ h.1 h.2.2).mono ?_⟩
      rw [Real.sqrt_le_left (mul_nonneg (by positivity) x.2), mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Nat.cast_succ, add_one_mul]
  exact ⟨fun l => (f l).1, fun l => (f l).2, rfl, fun l => ⟨(k l).1, (k l).2.1, (k l).2.2, next l _ (k l).1 (k l).2.2⟩⟩

theorem LowerLe.mul (x : 𝓕.LowerLe X b) (y : 𝓕.LowerLe Y c) : 𝓕.LowerLe (X * Y) √(b ^ 2 + c ^ 2) := by
  obtain ⟨P, Q, u, q, d, h⟩ := IsUnitOf.one.exists_next Even.one.lowerLe x
  obtain ⟨_, R, -, r, e, k⟩ := u.exists_next (q.mono (c := b) (by simp [x.2])) y
  have i : Gens 𝓕 Q (1 * X) := (h 1 one_pos).mono fun _ h => h.gen
  have j : Gens 𝓕 R (Q * Y) := (k 1 one_pos).mono fun _ h => h.gen
  rw [one_mul] at i
  exact (j.incl.comp (i.incl.mul_right y.1.over)).lowerLe r (x.1.mul y.1) (by simp [e, d, deg_mul x.1 y.1])

theorem LowerLe.pow (x : 𝓕.LowerLe X b) (m : ℕ) : 𝓕.LowerLe (X ^ m) (√m * b) := by
  induction m with
  | zero => simpa using (Even.one (𝓕 := 𝓕)).lowerLe
  | succ m h =>
    refine (pow_succ X m ▸ h.mul x).mono ?_
    rw [Real.sqrt_le_left (mul_nonneg (by positivity) x.2), mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Nat.cast_succ, add_one_mul]

theorem NormLe.mul (x : 𝓕.NormLe X b) (y : 𝓕.NormLe Y c) : 𝓕.NormLe (X * Y) (b + c) :=
  (x.upperLe.mul y.upperLe).normLe ((x.lowerLe.mul y.lowerLe).mono ((Real.sqrt_le_left (add_nonneg x.2 y.2)).2 (by linarith [mul_nonneg x.2 y.2])))

theorem NormLe.pow (x : 𝓕.NormLe X b) (m : ℕ) : 𝓕.NormLe (X ^ m) (√m * b + m * (𝓕.deg X 0 + 𝓕.deg X 1)) := by
  have := x.2; have := 𝓕.deg_nonneg X 0; have := 𝓕.deg_nonneg X 1
  refine ((x.upperLe.spread.pow m).upperLe.mono ((Real.sqrt_le_left (by positivity)).2 ?_)).normLe ((x.lowerLe.pow m).mono (le_add_of_nonneg_right (by positivity)))
  rw [add_sq, mul_pow √_, Real.sq_sqrt m.cast_nonneg, Fin.sum_univ_two, deg_pow x.1, deg_pow x.1]
  linarith [show 0 ≤ √m * b * (m * (𝓕.deg X 0 + 𝓕.deg X 1)) + m ^ 2 * (𝓕.deg X 0 * 𝓕.deg X 1) by positivity]

end
end Maass.Varieties

import Gln.GaussianModel.MaassForms.Variety.Divisor.GeneralSection
import Gln.GaussianModel.MaassForms.Variety.Hull.Product

namespace Maass.Fractions
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Set Hulls
noncomputable section

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {A B Y Y₀ Y₁ Y' : Ω.Sub Unit} {S : Set Site} {ε Λ t θ : ℝ} {P Q N : Sys Ω}

def tail (k : SubField Ω) (X : Sys Ω) (Λ : ℝ) : ℝ := 2 * (X.hull k Λ - X.hull k (Λ / 2))

theorem tail_sys : tail k (sys Y B) Λ = unnormalizedTail k Λ Y B / exc Y B := by simp only [tail, unnormalizedTail, Sys.hull_sys]; ring

structure Between (k : SubField Ω) (Y₀ Y Y₁ : Ω.Sub Unit) : Prop where
  mem : k Y
  lo : Y₀ ≤ Y
  hi : Y ≤ Y₁

structure Generates (k : SubField Ω) (Y₀ Y₁ B : Ω.Sub Unit) : Prop where
  lo : k Y₀
  hi : k Y₁
  le : Y₀ ≤ Y₁
  eq : exc Y₀ B = exc Y₁ B
  pos : 0 < exc Y₁ B

theorem Generates.upper (g : Generates k Y₀ Y₁ B) (b : Between k Y₀ Y Y₁) : Generates k Y Y₁ B :=
  ⟨b.mem, g.hi, b.hi, (excess_mono₃ b.hi le_rfl).antisymm (g.eq ▸ excess_mono₃ b.lo le_rfl), g.pos⟩

theorem Generates.lower (g : Generates k Y₀ Y₁ B) (b : Between k Y₀ Y Y₁) : Generates k Y₀ Y B :=
  ⟨g.lo, b.mem, b.lo, g.eq.trans (g.upper b).eq.symm, (g.upper b).eq ▸ g.pos⟩

def Gen (k : SubField Ω) (P Q : Sys Ω) : Prop := ∃ Y₀ Y₁ B, Generates k Y₀ Y₁ B ∧ sys Y₀ B = P ∧ sys Y₁ B = Q

theorem Generates.gen (g : Generates k Y₀ Y₁ B) : Gen k (sys Y₀ B) (sys Y₁ B) := ⟨_, _, _, g, rfl, rfl⟩

theorem Gen.refl (q : Q.Over k F) : Gen k Q Q := ⟨_, _, _, ⟨q.source, q.source, le_rfl, rfl, q.pos⟩, Q.sys_source, Q.sys_source⟩

theorem Gen.over (g : Gen k P Q) (q : Q.Over k F) : P.Over k F := by
  obtain ⟨_, _, _, g, rfl, rfl⟩ := g
  exact Sys.over_sys.2 ⟨g.lo, (Sys.over_sys.1 q).2.1, g.eq ▸ g.pos⟩

theorem Gen.incl (g : Gen k P Q) (e : 0 ≤ ε) : Sys.Incl k ε P Q := by
  obtain ⟨Y₀, Y₁, B, g, rfl, rfl⟩ := g
  have p := mul_nonneg e g.pos.le
  have l : Y₀ ⊔ B = Y₁ ⊔ B := eq_of_le_of_rk_le (sup_le_sup_right g.le _) (sub_left_inj.1 g.eq).ge
  exact ⟨⊤, Y₀, B, Y₁, B, Class.top _, fun e => by simpa using congrArg rk e, (mul_one _).symm, rfl, g.le, by simpa,
    by rwa [l, excess_eq_zero₂.2 le_sup_left, Sys.rank_sys]⟩

theorem Gen.exists_off (g : Gen k P Q) (c : S.Countable) : ∃ (Y₀ Y₁ B : _) (T : Set Site), T.Countable ∧ Disjoint S T ∧ On T Y₀ ∧ On T Y₁ ∧ On T B ∧
    Generates k Y₀ Y₁ B ∧ sys Y₀ B = P ∧ sys Y₁ B = Q := by
  obtain ⟨Y₀, Y₁, B, g, rfl, rfl⟩ := g
  obtain ⟨T, t, a, b, o⟩ := Site.exists_large ((eventually_on Y₀).and ((eventually_on Y₁).and (eventually_on B)))
  obtain ⟨π, d⟩ := Site.exists_disjoint t c
  exact ⟨_, _, _, _, t.image π, d, On.image a π, On.image b π, On.image o π,
    ⟨k.perm_mem _ g.lo, k.perm_mem _ g.hi, (perm π).mono g.le, by simpa using g.eq, by simpa using g.pos⟩, sys_perm .., sys_perm ..⟩

theorem Generates.mul (g : Generates k Y₀ Y₁ B) (y : (sys Y A).Over k F) (o₀ : On S Y₀) (o₁ : On S Y₁) (oB : On S B) (oY : On Sᶜ Y) (oA : On Sᶜ A) :
    Generates k (Y₀ ⊓ Y) (Y₁ ⊓ Y) (B ⊔ A) := by
  rw [Sys.over_sys] at y
  refine ⟨k.inf g.lo y.1, k.inf g.hi y.1, inf_le_inf_right _ g.le, ?_, ?_⟩ <;> rw [excess_inf_sup_of_on_compl₂ o₁ oB oY oA]
  exacts [by rw [excess_inf_sup_of_on_compl₂ o₀ oB oY oA, g.eq], mul_pos g.pos y.2.2]

structure IsNext (k : SubField Ω) (ε : ℝ) (N P Q R : Sys Ω) : Prop where
  gen : Gen k R (Q * N)
  add_le {M Λ} : M.Over k ⊤ → 0 ≤ Λ → (R * M).hull k Λ + (P * M).hull k Λ ≤ (Q * M).hull k Λ + (P * M * N).hull k Λ
  hall {M Λ} : M.Over k ⊤ → 0 ≤ Λ → ∃ Y₀ Y Y₁ B, Generates k Y₀ Y₁ B ∧ Between k Y₀ Y Y₁ ∧ sys Y₀ B = P * M ∧ sys Y₁ B = Q * M ∧
    exc Y₁ Y / exc Y₁ B + (sys Y B * N).hull k Λ ≤ (R * M).hull k Λ + tail k (Q * M * N) Λ + tail k (Q * M) Λ + ε * Λ

variable [Complete Ω]

theorem exists_next (h : k.Rich) (sw : k.Swaps F) (n : N.Over k F) (pq : Gen k P Q) (e : 0 < ε) :
    ∃ P' R, Gen k P' R ∧ IsNext k ε N P Q R ∧ ∀ M Λ, M.Over k ⊤ → 0 ≤ Λ → (P' * M).hull k Λ = (P * M).hull k Λ := by
  obtain ⟨N, A, rfl⟩ := N.exists_rep
  obtain ⟨S, s, oN, oA⟩ := Sys.exists_sites N A
  obtain ⟨n, a, r⟩ := Sys.over_sys.1 n
  obtain ⟨G, U, u, sub, oG, kG, le, rG, gen, hall⟩ := exists_section h s n oN (le_baseConstants_of_swaps sw a) oA (mul_pos e r)
  obtain ⟨P, Q, B, V, v, d, oP, oQ, oB, g, rfl, rfl⟩ := pq.exists_off u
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
  refine ⟨_, _, (g'.lower b').gen, ⟨sN (off (On.compl oQ d)) (off (On.compl oB d)) ▸ (g'.upper b').gen, fun {M Λ} m l => ?_, fun {M Λ} m l => ?_⟩,
    fun M Λ m l => ?_⟩ <;> obtain ⟨P, Q, B, p, q, b, g, eP, eQ, eP', eR⟩ := mul m <;> have ⟨g', b'⟩ := all g p q b
  · have sub := (add_le_add le_rfl (unnormalisedHull_mono (k := k) l le_rfl (le_inf (inf_le_inf_right G g.le) (inf_le_inf_left P le)) le_rfl)).trans
      (unnormalisedHull_submodular l (Q ⊓ G) (B ⊔ A) (P ⊓ N) (B ⊔ A))
    rw [sup_idem, inf_idem, hG g.lo l p b, hG g.hi l q b] at sub
    simp only [eP, eQ, eR, sN (off p) (off b), Sys.hull_sys, (g'.upper b').eq, eN (off q) (off b), eN (off p) (off b), g.eq]
    have := g.pos
    field_simp; linarith
  · obtain ⟨Y, y, oY, lo, hi, i⟩ := hall P Q B Λ p q b g.lo g.hi g.le l
    refine ⟨P, Y, Q, B, g, ⟨y, lo, hi⟩, eP.symm, eQ.symm, ?_⟩
    simp only [eQ, eR, sN (off q) (off b), sN oY (off b), tail_sys, Sys.hull_sys, (g'.upper b').eq, eN (off q) (off b), eN oY (off b),
      (g.upper ⟨y, lo, hi⟩).eq]
    have := g.pos
    field_simp; linarith
  · simp only [eP, eP', Sys.hull_sys, hG g.lo l p b, eG p b, mul_div_mul_right _ _ r.ne']

def Petridis (k : SubField Ω) (t θ : ℝ) (N Y Z : Sys Ω) : Prop := ∀ ⦃M Λ⦄, M.Over k ⊤ → 0 ≤ Λ →
  (Y * M * N).hull k Λ - t * (Y * M).hull k Λ ≤ (Z * M * N).hull k Λ - t * (Z * M).hull k Λ + tail k (Y * M) Λ + Λ * θ

theorem unnormalisedHull_petridis {N J Z M C : Ω.Sub Unit} {U : Set Site} (h : k.Rich) (p : IsPetridis k S t Y' N (J ⊔ Y₀ ⊓ N) Y) (z : Between k Y₀ Z Y) (t0 : 0 ≤ t) (l : 0 ≤ Λ)
    (n : k N) (j : k J) (m : k M) (sub : S ⊆ U) (oN : On S N) (oA : On S A) (o₀ : On (U \ S) Y₀) (oY : On (U \ S) Y) (oZ : On (U \ S) Z)
    (oB : On (U \ S) B) (oJ : On U J) (oM : On Uᶜ M) (oC : On Uᶜ C) :
    rawHull k Λ (Y ⊓ M ⊓ N) (B ⊔ C ⊔ A) ≤ rawHull k Λ (Z ⊓ M ⊓ N) (B ⊔ C ⊔ A) + t * (rawHull k Λ (Y ⊓ M) (B ⊔ C) - rawHull k Λ (Z ⊓ M) (B ⊔ C)) +
      unnormalizedTail k Λ (Y ⊓ M) (B ⊔ C) * exc N A + Λ * (exc J (B ⊔ A) * exc M C) := by
  have i := isMinimiser (k.inf p.mem m) l (B ⊔ C)
  have oK : On Sᶜ (minimiser k Λ (Y ⊓ M) (B ⊔ C)) := on_minimiser l (by sites) (by sites)
  generalize minimiser k Λ (Y ⊓ M) (B ⊔ C) = K at i oK
  have := RankLattice.isModular (α := Ω.Sub Unit)
  have b := p.exc_le_petridis (Y := K ⊔ Z ⊓ M) h sub (by sites) (by sites) m oM (Class.sup _ i.mem (k.inf z.mem m)) (by sites)
  have e : M ⊓ (J ⊔ Y₀ ⊓ N ⊔ (K ⊔ Z ⊓ M) ⊓ N) ≤ J ⊓ M ⊔ (K ⊓ N ⊔ Z ⊓ M ⊓ N) := by
    rw [← inf_sup_assoc_of_le _ (inf_le_of_left_le (sup_le (i.le.trans inf_le_right) inf_le_right)), inf_comm M,
      Indep.sup_inf (by sites) (by sites), Indep.sup_inf (R := K) (by sites) (by sites), sup_assoc]
    exact sup_le_sup_left (sup_le (le_sup_of_le_right (by rw [inf_right_comm]; exact inf_le_inf_right _ (inf_le_inf_right _ z.lo))) le_rfl) _
  rw [← excess_inf_right_of_le₂ (inf_le_of_left_le inf_le_right), exc_sup_eq_sub_of_le (inf_le_inf_right M z.hi)] at b
  replace b := (excess_mono₃ le_rfl e).trans b
  have a₁ := unnormalisedHull_le_mul (A := B ⊔ C ⊔ A) (k.inf j m) l
  have a₂ := unnormalisedHull_le_mul (A := B ⊔ C ⊔ A) (k.inf i.mem n) l
  rw [show exc (J ⊓ M) (B ⊔ C ⊔ A) = _ from sup_right_comm B A C ▸ excess_inf_sup_of_on_compl₂ (A := B ⊔ A) oJ (by sites) oM oC] at a₁
  rw [excess_inf_sup_of_on_compl₂ oK (by sites) (by sites) (by sites)] at a₂
  rw [i.eq]
  linarith [rawHull_le_add_excess (k := k) l (Y ⊓ M ⊓ N) (J ⊓ M ⊔ (K ⊓ N ⊔ Z ⊓ M ⊓ N)) (B ⊔ C ⊔ A),
    unnormalisedHull_sup_le (k := k) l (J ⊓ M) (K ⊓ N ⊔ Z ⊓ M ⊓ N) (B ⊔ C ⊔ A), unnormalisedHull_sup_le (k := k) l (K ⊓ N) (Z ⊓ M ⊓ N) (B ⊔ C ⊔ A),
    mul_le_mul_of_nonneg_right (share_le i) (exc_nonneg N A), mul_le_mul_of_nonneg_left (rawHull_le (N := Z ⊓ M) (A := B ⊔ C) l i.mem) t0]

theorem exists_petridis (h : k.Rich) (n : N.Over k F) (g : Generates k Y₀ Y₁ B) (y' : Between k Y₀ Y' Y₁) (t0 : 0 ≤ t) (l : 0 < Λ) :
    ∃ Y, Between k Y₀ Y Y' ∧ t * (exc Y₁ Y / exc Y₁ B) + (sys Y B * N).hull k Λ ≤ t * (exc Y₁ Y' / exc Y₁ B) + (sys Y' B * N).hull k Λ ∧
      ∀ Z, Between k Y₀ Z Y → Petridis k t (tail k (sys Y₁ B * N) Λ / Λ) N (sys Y B) (sys Z B) := by
  obtain ⟨V, v, o₀, o', o₁, oB⟩ := Site.exists_large ((eventually_on Y₀).and ((eventually_on Y').and ((eventually_on Y₁).and (eventually_on B))))
  obtain ⟨N, A, S, s, d, oN, oA, rfl⟩ := N.exists_off v
  obtain ⟨n, -, r⟩ := Sys.over_sys.1 n
  have j := isMinimiser (k.inf y'.mem n) l.le (B ⊔ A)
  have oJ : On (V ∪ S) (minimiser k Λ (Y' ⊓ N) (B ⊔ A)) := on_minimiser l.le (by sites) (by sites)
  generalize minimiser k Λ (Y' ⊓ N) (B ⊔ A) = J at j oJ
  have small : exc J (B ⊔ A) ≤ unnormalizedTail k Λ (Y₁ ⊓ N) (B ⊔ A) / Λ := (le_div_iff₀' l).2 ((share_le j).trans (mul_le_mul_of_nonneg_left
    (unnormalisedHull_sub_le_of_le j.source (k.inf g.hi n) (by positivity) (by linarith) (inf_le_inf_right _ y'.hi) _) zero_le_two))
  obtain ⟨Y, p, oY, lo⟩ := exists_isPetridis k (mul_nonneg t0 r.le) s oN Y' (J ⊔ Y₀ ⊓ N)
  replace oY := oY V o' (by sites)
  have off {Y : Ω.Sub Unit} (y : On V Y) : On Sᶜ Y := On.compl y d.symm
  replace lo := lo Y₀ g.lo y'.lo (off o₀) le_sup_right
  have eN {Y B : Ω.Sub Unit} (y : On Sᶜ Y) (b : On Sᶜ B) : exc (Y ⊓ N) (B ⊔ A) = exc Y B * exc N A := excess_inf_sup_of_on_compl₂ y b (by simpa) (by simpa)
  have sN {Y B : Ω.Sub Unit} (y : On Sᶜ Y) (b : On Sᶜ B) : sys Y B * sys N A = sys (Y ⊓ N) (B ⊔ A) := sys_mul y b (by simpa) (by simpa)
  have eY := (g.upper ⟨p.mem, lo, p.le.trans y'.hi⟩).eq
  have pos := g.pos
  refine ⟨Y, ⟨p.mem, lo, p.le⟩, ?_, fun Z z => ?_⟩
  · have a := p.min y'.mem le_rfl (off o')
    have b := rawHull_le (N := Y ⊓ N) (A := B ⊔ A) l.le j.mem
    rw [exc_sup_eq_sub_of_le (inf_le_inf_right N lo), exc_sup_eq_sub_of_le (inf_le_inf_right N y'.lo)] at a
    simp only [sN (off oY) (off oB), sN (off o') (off oB), Sys.hull_sys, eN (off oY) (off oB), eN (off o') (off oB), eY, (g.upper y').eq,
      excess_of_ge₂ y'.hi, excess_of_ge₂ (p.le.trans y'.hi), j.eq]
    field_simp; linarith
  obtain ⟨π, W, fix, w, -, dW, oZ⟩ := exists_perm_fresh v s Z
  replace z : Between k Y₀ (perm π Z) Y := ⟨k.perm_mem _ z.mem, (On.fixed o₀ fix).ge.trans ((perm π).mono z.lo), ((perm π).mono z.hi).trans (On.fixed oY fix).le⟩
  rw [← sys_perm π Z, On.fixed oB fix]
  generalize perm π Z = Z at z oZ
  intro M L m L0
  obtain ⟨M, C, T, -, dT, oM, oC, rfl⟩ := M.exists_off ((v.union w).union s)
  obtain ⟨m, -, r'⟩ := Sys.over_sys.1 m
  have sub : V ∪ W ⊆ (V ∪ W ∪ S) \ S := subset_sdiff.2 ⟨subset_union_left, d.union_left dW.symm⟩
  have b := unnormalisedHull_petridis h p z (mul_nonneg t0 r.le) L0 n j.mem m subset_union_right oN oA (On.mono (On.inl o₀) sub) (On.mono (On.inl oY) sub)
    (On.mono oZ sub) (On.mono (On.inl oB) sub) (On.mono oJ (union_subset_union_left _ subset_union_left)) (On.compl oM dT) (On.compl oC dT)
  have ⟨d₁, d₂⟩ := disjoint_union_left.1 dT
  have off' {Y : Ω.Sub Unit} (y : On (V ∪ W) Y) : On Sᶜ Y := On.mono y fun _ m => (sub m).2
  have o {Y : Ω.Sub Unit} (y : On (V ∪ W) Y) := Class.inf _ (off' y) (On.compl oM d₂)
  have oK := Class.sup _ (off oB) (On.compl oC d₂)
  have eM {Y : Ω.Sub Unit} (y : On (V ∪ W) Y) := excess_inf_sup_of_on_compl₂ y (On.inl oB) (On.compl oM d₁) (On.compl oC d₁)
  have sM {Y : Ω.Sub Unit} (y : On (V ∪ W) Y) := sys_mul y (On.inl oB) (On.compl oM d₁) (On.compl oC d₁)
  grw [small] at b
  simp only [sM oZ, sM (On.inl oY), sN (o oZ) oK, sN (o (On.inl oY)) oK, sN (off o₁) (off oB), Sys.hull_sys, tail_sys,
    eM oZ, eM (On.inl oY), eN (o oZ) oK, eN (o (On.inl oY)) oK, eN (off o₁) (off oB), eY, (g.upper ⟨z.mem, z.lo, z.hi.trans (p.le.trans y'.hi)⟩).eq]
  field_simp at b ⊢; linarith

end
end Maass.Fractions

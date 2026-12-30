import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.IntersectionForm.ThinPoints
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Saturation.Defs

noncomputable section

namespace SteinbergRankThree.Hodge.Form
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hulls

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {s s' J e e' δ ε τ c c' Λ : ℝ} {r : ℕ} {N A R : Ω.Sub Unit} {Y : V.points.Pt → Ω.Sub Unit}
  {U : Set Site} {X X' G B W S : Sys Ω} {K K' : List V.points.Pt → Sys Ω}

theorem isCut_one : IsCut V.const δ 1 W X S ↔ ∃ (T : Set Site) (N A N' A' C : _), On T N ∧ On T A ∧ On Tᶜ N' ∧ On Tᶜ A' ∧ sys N A = X ∧
    sys N' A' = W ∧ V.const C ∧ C ≤ N ⊓ N' ∧ sys C A = S ∧ exc C (A ⊔ A') ≤ δ * (X.rank * W.rank) := by
  constructor
  · rintro ⟨T, N, A, C, d, o, x, w, c, s, e⟩
    have d := d (show none ≠ some 0 by simp)
    exact ⟨T none, _, _, _, _, C, (o _).1, (o _).2.1, On.compl (o _).1 d, On.compl (o _).2.1 d, x, w 0, c, le_inf (o _).2.2 (o _).2.2, s,
      by simpa using e 0⟩
  · rintro ⟨T, N, A, N', A', C, n, a, n', a', x, w, c, l, s, e⟩
    refine ⟨(·.elim T fun _ => Tᶜ), (·.elim N fun _ => N'), (·.elim A fun _ => A'), C, ?_, ?_, x, fun _ => w, c, s, by simpa⟩
    · rintro (_ | i) (_ | j) h
      exacts [(h rfl).elim, disjoint_compl_right, disjoint_compl_left, (h (congrArg _ (Subsingleton.elim ..))).elim]
    · rintro (_ | _); exacts [⟨n, a, l.trans inf_le_left⟩, ⟨n', a', l.trans inf_le_right⟩]

theorem exists_cut_off (h : IsCut V.const δ 1 W (sys N A) S) (u : U.Countable) : ∃ N' A' C, On Uᶜ N' ∧ On Uᶜ A' ∧ sys N' A' = W ∧ V.const C ∧
    C ≤ N ⊓ N' ∧ sys C A = S ∧ exc C (A ⊔ A') ≤ δ * (exc N A * W.rank) := by
  obtain ⟨T, M, D, N', A', C, m, d, n', a', x, w, c, l, s, e⟩ := isCut_one.1 h
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 x
  obtain ⟨R, r, m', d', n, a⟩ := Site.exists_large ((eventually_on M).and ((eventually_on D).and ((eventually_on N').and (eventually_on A'))))
  obtain ⟨g', i⟩ := Site.exists_disjoint r (u.union (r.image g))
  obtain ⟨f, p, q⟩ := Site.exists_glue₂ (S := R ∩ T) (T := R ∩ Tᶜ) (r.mono Set.inter_subset_left) (r.mono Set.inter_subset_left) g g' (by sites)
    (i.mono ((Set.image_mono Set.inter_subset_left).trans Set.subset_union_right) (Set.image_mono Set.inter_subset_left))
  replace i := i.mono_left Set.subset_union_left
  rw [← On.congr (On.inter m' m) p, ← On.congr (On.inter d' d) p]
  exact ⟨perm f N', perm f A', perm f C, On.congr (On.inter n n') q ▸ On.compl (On.image n g') i,
    On.congr (On.inter a a') q ▸ On.compl (On.image a g') i, by simpa, V.const.perm_mem f c, by simpa using l, by simpa,
    by rw [← Hom.map_sup]; simpa [-Hom.map_sup] using e⟩

theorem isCut_mul (h : IsCut V.const δ 1 W X S) (g : V.const G.source) : IsCut V.const δ 1 W (X * G) (S * G) := by
  obtain ⟨T, N, A, N', A', C, n, a, n', a', rfl, rfl, c, l, rfl, e⟩ := isCut_one.1 h
  obtain ⟨M, D, U, -, o, m, d, rfl⟩ := G.exists_apart ![N, A, N', A', C]
  obtain ⟨oN, oA, oN', oA', oC⟩ : On U N ∧ On U A ∧ On U N' ∧ On U A' ∧ On U C := ⟨o 0, o 1, o 2, o 3, o 4⟩
  clear o
  refine isCut_one.2 ⟨T ∪ Uᶜ, N ⊓ M, A ⊔ D, N', A', C ⊓ M, by sites, by sites, by sites, by sites, (sys_mul oN oA m d).symm, rfl,
    V.const.inf c (by simpa using g), by order, (sys_mul oC oA m d).symm, ?_⟩
  rw [sup_right_comm, excess_inf_sup_of_on_compl₂ oC (Class.sup _ oA oA') m d, Sys.rank_mul, Sys.rank_sys M]
  linear_combination mul_le_mul_of_nonneg_right e (exc_nonneg M D)

variable (V) in
def MinimisersAreRelations (Λ τ : ℝ) (X : Sys Ω) : Prop := ∀ ⦃N A R⦄, sys N A = X → IsMinimiser V.const Λ N A R → exc R A ≤ τ * X.rank

variable [Complete Ω]

theorem exists_trivial (n : V.const N) (a : V.field A) (u : U.Countable) (oN : On Uᶜ N) (oA : On Uᶜ A) :
    ∃ C, V.const C ∧ C ≤ N ∧ On Uᶜ C ∧ rk C = exc N A ∧ exc C A = exc N A := by
  obtain ⟨C, c, l, z, -, e⟩ := V.polarised_const_rich.exists_compl_in (V.old a) n
  obtain ⟨g, f, o⟩ := exists_perm_off_family (ι := fun _ => Unit) (X := ![N, A]) u (Fin.forall_fin_two.2 ⟨oN, oA⟩) fun _ : Unit => C
  refine ⟨_, V.const.perm_mem g c, ?_⟩
  rw [← show perm g N = N from f 0, ← show perm g A = A from f 1]
  exact ⟨by simpa, o (), by simpa, by simp [excess_eq_rank_sub_rank_inf₂ C, inf_comm, z, e, rk_bot]⟩

theorem preHull_mul_le_size (x : V.const X.source) (g : V.const G.source) (l : 0 ≤ Λ) : (X * G).raw V.const Λ ≤ X.raw V.const Λ * G.size := by
  obtain ⟨N, A, rfl⟩ := G.exists_rep
  grw [mul_comm X, Sys.unnormalizedHull_mul_mono l le_rfl bot_le, mul_comm _ X, Sys.unnormalizedHull_mul_const V.polarised_const_rich x (by simpa using g) (by simp) l]
  simp

theorem Vanishes.square (v : Vanishes V s J e X K) (v' : Vanishes V s' J e' X' K') (g : G.IsSub V.const X') (l : 0 ≤ Λ) (few : MinimisersAreRelations V Λ τ (X * X'))
    (costs : CodimAtPointsGeCost V (s + s') J δ r c (X * G)) (small : e * X'.rank + e' * X.rank + τ * (X * X').rank ≤ δ * (X * G).rank) :
    ∀ᶠ E in lists V.points.generic r, (K E * K' E).raw V.const Λ + (K E).raw V.const Λ * G.rank + c * (X * G).rank ≤
      (K E * X').raw V.const Λ + X.raw V.const Λ * G.size + 2 * (Λ * (τ * (X * X').rank)) := by
  obtain ⟨N', A', Y', h', rfl, rfl⟩ := v'
  obtain ⟨C, k, le, rfl⟩ := Sys.isSub_sys_iff.1 g
  obtain ⟨S, cS, o', oC⟩ := Site.exists_large (h'.eventually_lies.and (eventually_on C))
  obtain ⟨N, A, Y, h, o, rfl, rfl⟩ := v.exists_off cS
  have m := isMinimiser (V.const.inf h'.source h.source) l (A' ⊔ A)
  generalize minimiser V.const Λ (N' ⊓ N) _ = R at m
  have mul {M M'} (m : On Sᶜ M) (m' : On S M') : sys M A * sys M' A' = sys (M' ⊓ M) (A' ⊔ A) := by rw [mul_comm, sys_mul m' o'.2 m o.2]
  replace few := few (mul o.1 o'.1).symm m
  have w := h'.mul h cS o' o
  have z := ((w.sup (.old w.price w.source w.kernel m.mem m.le)).restrict (V.const.inf k h.source)).vanishes
  rw [← mul o.1 oC] at z
  filter_upwards [costs.le (z.mono (add_comm ..).le (by simp only [Sys.rank_sys] at small; linarith))] with E z
  have i := Sys.unnormalizedHull_le_mul V.polarised_const_rich (v.isSub E).source g.source l
  have j := preHull_mul_le_size (X := sys N A) (by simpa using h.source) g.source l
  have lo (M) : rawHull V.const Λ M (A' ⊔ A) ≤ exc M R + Λ * exc R (A' ⊔ A) := rawHull_le l m.mem
  replace z : c * (sys N A * sys C A').rank ≤ exc (C ⊓ N) (R ⊔ meet N' Y' E ⊓ meet N Y E) := by
    grw [z, mul o.1 oC, Sys.size_sys, Sys.size_sys, ← excess_of_ge₂ meet_le, ← excess_inf_self₂ _ (R ⊔ _)]
    refine excess_mono₃ le_rfl (le_meet_iff.2 ⟨inf_le_right, fun y e => ?_⟩)
    grw [sup_comm, meet_le_of_mem (Y := Y) e, meet_le_of_mem (Y := Y') e]
  have a := m.excess_le_rawHull (V.const.inf h'.source (h.meet E)) (inf_le_inf_left _ meet_le)
  have b := m.excess_le_rawHull (V.const.inf k h.source) (inf_le_inf_right _ le)
  have d := excess_mono₃ (sup_le (inf_le_inf_right (meet N Y E) le) (inf_le_inf_right _ (meet_le (N := N') (Y := Y') (E := E)))) (le_refl R)
  have f := excess_mono₃ (le_refl (C ⊓ N)) (sup_le_sup_right (le_sup_left (a := R) (b := meet N' Y' E ⊓ meet N Y E)) (C ⊓ meet N Y E))
  simp only [exc_sup_eq_sub_of_le (inf_le_inf_left C (meet_le (N := N)))] at f
  rw [excess_sup_eq_add₅] at d
  rw [mul (o.meet E) oC] at i
  rw [mul o.1 oC] at j
  rw [mul (o.meet E) (o'.meet E), mul (o.meet E) o'.1]
  simp only [Sys.raw_sys_eq_unnormalisedHull] at i j ⊢
  linarith [lo (C ⊓ meet N Y E), lo (meet N' Y' E ⊓ meet N Y E), mul_le_mul_of_nonneg_left few l]

theorem Small.eventually_le_excess_meet (h : Small V s J e N A Y) (k : V.const R) (le : R ≤ N) (cheap : SubsystemCodimAtPointsLe V s J ε r c (sys N A))
    (costs : CodimAtPointsGeCost V s J δ r c' (sys N A)) (small : e + ε * exc N A ≤ δ * exc N A) :
    ∀ᶠ E in lists V.points.generic r, c' * exc N A ≤ exc N (Form.meet N Y E ⊔ R) + c * (exc R A + ε * exc N A) := by
  obtain ⟨Q, K, q, v, w⟩ := cheap _ (Sys.isSub_sys k le A)
  obtain ⟨S, cS, o, oR⟩ := Site.exists_large (h.eventually_lies.and (eventually_on R))
  obtain ⟨C, kC, z, oC, rfl⟩ : ∃ C, V.const C ∧ 0 < rk C ∧ On Sᶜ C ∧ sys C ⊥ = Q := by
    obtain ⟨C, c, z, rfl⟩ := q
    obtain ⟨g, f, o⟩ := exists_perm_off (X := (⊥ : Ω.Sub Unit)) cS (Class.bot _) C
    exact ⟨_, V.const.perm_mem g c, by simpa using rk_pos_of_ne z, o, by simpa only [f] using sys_perm g C ⊥⟩
  rw [sys_mul oR o.2 oC (Class.bot _)] at v
  obtain ⟨Y', h', rfl⟩ := vanishes_sys.1 v
  have u := (h.mul (.zero h.price kC (Class.bot _)) cS o ⟨oC, Class.bot _, fun _ => oC⟩).mono (add_zero s).ge le_rfl
  replace u := (u.sup { h' with source := u.source, le := fun y => (h'.le y).trans (inf_le_inf_right _ le) }).vanishes
  rw [← sys_mul o.1 o.2 oC (Class.bot _)] at u
  filter_upwards [w, costs _ _ q (u.mono le_rfl (by simp only [Sys.rank_mul, Sys.rank_sys, excess_bot₂]; linear_combination rk C * small))] with E w d
  rw [sys_mul oR o.2 oC (Class.bot _), Sys.size_sys, Sys.size_sys, ← excess_of_ge₂ meet_le, ← sys_mul oR o.2 oC (Class.bot _)] at w
  rw [sys_mul o.1 o.2 oC (Class.bot _), Sys.size_sys, Sys.size_sys, ← excess_of_ge₂ meet_le, ← sys_mul o.1 o.2 oC (Class.bot _)] at d
  have m : Form.meet N Y E ⊓ Form.meet C (fun _ => C) E ⊔ Form.meet (R ⊓ C) Y' E ≤ Form.meet (N ⊓ C) (fun y => Y y ⊓ C ⊔ Y' y) E :=
    sup_le (meet_inf.ge.trans (meet_mono le_rfl fun _ => le_sup_left)) (meet_mono (inf_le_inf_right _ le) fun _ => le_sup_right)
  grw [← m, meet_const, excess_triangle₄ _ (Form.meet N Y E ⊓ C ⊔ R ⊓ C), excess_sup_sup, excess_self₃, w,
    ← (On.indep_compl (o.meet E) oC).sup_inf (On.indep_compl oR oC), inf_comm (_ ⊔ R), excess_inf_right_of_le₂ inf_le_right,
    excess_inf_eq_mul_rk₂ o.1 (Class.sup _ (o.meet E) oR) oC] at d
  simp only [Sys.rank_mul, Sys.rank_sys, excess_bot₂] at d
  exact le_of_mul_le_mul_right (by linarith) z

omit [Complete Ω] in
theorem exists_on_list (l : List (Ω.Sub Unit)) : ∃ U : Set Site, U.Countable ∧ l.Forall (On U).Mem := by
  simpa [List.forall_iff_forall_mem] using Site.exists_large (l.finite_toSet.eventually_all.2 fun X _ => eventually_on X)

theorem excess_double {S : Set Site} {G I T P L : Ω.Sub Unit} (uN : On U N) (uG : On U G) (uI : On U I) (uT : On U T) (oP : On Uᶜ P) (oL : On Uᶜ L)
    (oN : On S N) (oG : On Sᶜ G) (oR : On (S ∪ Uᶜ) R) (l : L ≤ P) (up : T ≤ N ⊓ G ⊔ I) (full : N ⊓ G ≤ I ⊔ T) :
    exc (T ⊓ P) (T ⊓ L ⊔ (R ⊓ G ⊔ I ⊓ P) ⊓ (T ⊓ P)) ≤ (exc (N ⊓ P) R - exc (N ⊓ L) R) * rk G := by
  have a : T ⊓ P ≤ N ⊓ P ⊓ G ⊔ I ⊓ P := by grw [up, Indep.sup_inf (by sites) (by sites), inf_right_comm]
  have b : G ⊓ (R ⊔ N ⊓ L) ⊔ I ⊓ P ≤ T ⊓ L ⊔ (R ⊓ G ⊔ I ⊓ P) := by
    have := (inf_le_inf_right L full).trans (Indep.sup_inf (by sites) (by sites)).le
    grw [Indep.inf_sup (by sites) (by sites), ← inf_assoc, inf_comm G N, this, inf_le_inf_left I l, inf_comm G]
    exact le_of_eq (by ac_rfl)
  grw [← sup_inf_assoc_of_le _ (inf_le_inf_left T l), excess_inf_self₂, excess_mono₃ a b, excess_sup_right_le, excess_inf_right_of_le₂ inf_le_right,
    excess_inf_eq_mul_rk₂ (S := S ∪ Uᶜ) (M := G) (by sites) (by sites) (by sites), exc_sup_eq_sub_of_le (inf_le_inf_left N l)]

theorem exists_double (h : Spans V.const e B W X') (b : B.Over V.const V.field) (x : V.const X'.source) (w : V.const W.source) (rank : W.rank = X'.rank) :
    ∃ T : Sys Ω, T.IsSub V.const (sys W.source ⊥ * B) ∧ T.rank = W.size * B.rank ∧ ∀ ⦃s J ε ε' δ r c c' Λ τ μ X K⦄,
      Vanishes V s J (ε * X.rank) X K → 0 ≤ Λ → MinimisersAreRelations V Λ τ (X * X') → SubsystemCodimAtPointsLe V s J ε' r c (X * T) → CodimAtPointsGeCost V s J δ r c' (X * T) → ε + ε' ≤ δ →
      (∀ᶠ E in lists V.points.generic r, (X * X').raw V.const Λ ≤ (K E * X').raw V.const Λ + μ * (X * X').rank) →
        ∃ S, IsCut V.const (τ + e) 1 W (X * B) S ∧ (c' - c * ε') * (X * T).rank ≤ (μ + Λ * τ) * ((X * B).rank * W.rank) + c * S.rank := by
  obtain ⟨S, C, N, A, M, D, I, cS, oC, oN, oA, oM, oD, rfl, rfl, rfl, le, kI, span, share⟩ := h
  obtain ⟨m, d, -⟩ := Sys.over_sys.1 b
  simp only [Sys.source_mem_sys, Sys.rank_sys] at x w rank
  obtain ⟨G, g, lG, oG, rG, eG⟩ := exists_trivial m d cS oM oD
  obtain ⟨T, t, lo, hi, up, full⟩ : ∃ T, V.const T ∧ C ⊓ G ≤ T ∧ T ≤ C ⊓ M ∧ T ≤ N ⊓ G ⊔ I ∧ N ⊓ G ≤ I ⊔ T :=
    ⟨M ⊓ C ⊓ (N ⊓ G ⊔ I), V.const.inf (V.const.inf m w) (Class.sup _ (V.const.inf x g) kI), by order, by order, by order, by
      rw [← sup_inf_assoc_of_le _ le_sup_right, sup_comm I, span]; order⟩
  refine ⟨sys T D, ?_, ?_, fun s J ε ε' δ r c c' Λ τ μ X K v l few cheap costs small near => ?_⟩
  · obtain ⟨f, q, -⟩ := Sys.exists_perm C A
    rw [q, show sys (perm f C) ⊥ = sys C ⊥ by simpa using sys_perm f C ⊥, sys_mul oC (Class.bot _) oM oD, bot_sup_eq]
    exact Sys.isSub_sys t hi D
  · have a := excess_inf_sup_of_on_compl₂ oC (Class.bot _) oM oD
    have b := excess_inf_sup_of_on_compl₂ oC (Class.bot _) oG oD
    simp only [bot_sup_eq, excess_bot₂, eG, Sys.rank_sys, Sys.size_sys] at a b ⊢
    linarith [excess_mono₃ lo (le_refl D), excess_mono₃ hi (le_refl D)]
  obtain ⟨U, cU, uC, uN, uA, uM, uD, uI, uG, uT⟩ := exists_on_list [C, N, A, M, D, I, G, T]
  obtain ⟨P, A', Y, h, o, rfl, rfl⟩ := v.exists_off cU
  have oP := o.1
  have oA' := o.2
  have mul {M M' D} (m : On Uᶜ M) (m' : On U M') (d : On U D) : sys M A' * sys M' D = sys (M' ⊓ M) (D ⊔ A') := by rw [mul_comm, sys_mul m' d m o.2]
  obtain ⟨R, min, oR⟩ : ∃ R, IsMinimiser V.const Λ (N ⊓ P) (A ⊔ A') R ∧ On (S ∪ Uᶜ) R :=
    ⟨_, isMinimiser (V.const.inf x h.source) l _, on_minimiser l (Class.inf _ (On.inl oN) (On.inr oP)) (Class.sup _ (On.inl oA) (On.inr oA'))⟩
  replace few := few (mul oP uN uA).symm min
  have k : V.const ((R ⊓ G ⊔ I ⊓ P) ⊓ (T ⊓ P)) :=
    V.const.inf (Class.sup _ (V.const.inf min.mem g) (V.const.inf kI h.source)) (V.const.inf t h.source)
  have z := ((Small.zero h.price t d).mul h cU ⟨uT, uD, fun _ => uT⟩ o).mono (zero_add s).ge le_rfl
  rw [mul oP uT uD] at cheap costs
  obtain ⟨E, z, near⟩ := ((z.eventually_le_excess_meet k inf_le_right cheap costs (by
    rw [excess_inf_sup_of_on_compl₂ uT uD oP oA', Sys.rank_sys]
    linear_combination mul_le_mul_of_nonneg_right small (mul_nonneg (exc_nonneg T D) (exc_nonneg P A')))).and near).exists
  rw [mul (o.meet E) uN uA] at near
  nth_rw 1 [mul oP uN uA] at near
  simp only [Sys.rank_mul, Sys.rank_sys, Sys.raw_sys_eq_unnormalisedHull] at near few
  refine ⟨sys ((R ⊓ G ⊔ I ⊓ P) ⊓ (T ⊓ P)) (D ⊔ A'), isCut_one.2 ⟨Sᶜ ∪ Uᶜ, M ⊓ P, D ⊔ A', C, A, _, Class.inf _ (On.inl oM) (On.inr oP),
    Class.sup _ (On.inl oD) (On.inr oA'), by simpa using On.inter oC uC, by simpa using On.inter oA uA,
    (mul oP uM uD).symm, rfl, k, inf_le_right.trans (by grw [hi]; exact le_of_eq (by ac_rfl)), rfl, ?_⟩, ?_⟩
  · have a := excess_inf_sup_of_on_compl₂ (A := A ⊔ A') (N' := G) (A' := D) oR (Class.sup _ (On.inl oA) (On.inr oA'))
      (by simpa using On.inter oG uG) (by simpa using On.inter oD uD)
    have b := excess_inf_sup_of_on_compl₂ uI (Class.sup _ uD uA) oP oA'
    rw [show A ⊔ A' ⊔ D = D ⊔ A' ⊔ A by ac_rfl, eG] at a
    rw [sup_right_comm] at b
    grw [inf_le_left, excess_sup_le₂, a, b]
    simp only [Sys.rank_mul, Sys.rank_sys, rank]
    linear_combination mul_le_mul_of_nonneg_right few (exc_nonneg M D) + mul_le_mul_of_nonneg_right share (exc_nonneg P A')
  rw [meet_inf, meet_const, excess_inf_sup_of_on_compl₂ uT uD oP oA'] at z
  grw [excess_double uN uG uI uT oP (o.meet E) oN oG oR meet_le up full, rG] at z
  have := exc_nonneg M D
  simp only [Sys.rank_mul, Sys.rank_sys, rank]
  linear_combination z + exc M D * (min.corank_le_unnormalisedHull + near + rawHull_le (N := N ⊓ meet P Y E) (A := A ⊔ A') l min.mem + Λ * few)

end SteinbergRankThree.Hodge.Form

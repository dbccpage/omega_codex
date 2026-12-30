import Gln.GaussianModel.MaassForms.Variety.Hull.CoveringsInclusions
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section

namespace SteinbergRankThree.Hodge.Saturation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {S U : Set Site} {t θ ε Λ c : ℝ}

def Integral (k : SubField Ω) (t θ : ℝ) (Z L B : Sys Ω) : Prop := ∀ (M : Sys Ω) (j : ℕ) (Λ : ℝ), M.Over k ⊤ → 0 ≤ Λ →
  (B * (M * Z ^ j)).hull k (t ^ j * Λ) ≤ (L * (M * Z ^ j)).hull k (t ^ j * Λ) + t ^ j * ((B * M).hull k Λ + j * (Λ * θ))

theorem Integral.pow {Z L B M : Sys Ω} (h : Integral k t θ Z L B) (cov : Sys.Covers k ε B L) (e : 0 ≤ ε) (t0 : 0 ≤ t) (l : L.Over k ⊤) (b : B.Over k ⊤)
    (m : M.Over k ⊤) (p : 0 ≤ Λ) (j a : ℕ) : (B ^ a * (M * Z ^ j)).hull k (t ^ j * Λ) ≤
      (L ^ a * (M * Z ^ j)).hull k (t ^ j * Λ) + a * (t ^ j * ((B ^ a * M).hull k Λ + j * (Λ * θ) + a * (ε * Λ))) := by
  induction a generalizing M with
  | zero => simp
  | succ a ih =>
    have x := h (B ^ a * M) j Λ ((b.pow a).mul m) p
    have y := ih (l.mul m)
    have z := cov _ ((b.pow a).mul m) Λ p
    have w : 0 ≤ t ^ j * (ε * Λ) := by positivity
    simp only [pow_succ', mul_assoc, mul_left_comm _ L] at x y z ⊢
    grw [z] at y
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) w]

variable {C B A X P D J : Ω.Sub Unit} {M : Sys Ω}

def Gap (k : SubField Ω) (U : Set Site) (C B A : Ω.Sub Unit) (M : Sys Ω) (Λ c : ℝ) : Prop := ∃ N E K, On Uᶜ N ∧ On Uᶜ E ∧ sys N E = M ∧ k K ∧ K ≤ N ∧
  exc (B ⊓ N) (C ⊓ N ⊔ K) + Λ * exc K (A ⊔ E) ≤ c * (exc B A * exc N E)

variable (oC : On U C) (oB : On U B) (oA : On U A)

include oC oB oA in
theorem Gap.hull_le (g : Gap k U C B A M Λ c) (m : M.Over k ⊤) (l : 0 ≤ Λ) (le : C ≤ B) (p : 0 < exc C A) :
    (sys B A * M).hull k Λ ≤ (sys C A * M).hull k Λ + c := by
  obtain ⟨N, E, K, oN, oE, rfl, kK, -, g⟩ := g
  have r := (Sys.over_sys.1 m).2.2
  have q := excess_mono₃ le (le_refl A)
  have p' := p.trans_le q
  rw [sys_mul oB oA oN oE, sys_mul oC oA oN oE, Sys.hull_sys, Sys.hull_sys, excess_inf_sup_of_on_compl₂ oB oA oN oE, excess_inf_sup_of_on_compl₂ oC oA oN oE]
  calc
    _ ≤ rawHull k Λ (C ⊓ N) (A ⊔ E) / (exc B A * exc N E) + c := by
      rw [div_add' _ _ _ (by positivity)]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      linarith [rawHull_le_add_excess (k := k) l (B ⊓ N) (C ⊓ N ⊔ K) (A ⊔ E), unnormalisedHull_sup_le (k := k) l (C ⊓ N) K (A ⊔ E),
        unnormalisedHull_le_mul (A := A ⊔ E) kK l]
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_left (unnormalisedHull_nonneg l) (by positivity) (by gcongr)) le_rfl

include oC oB oA in
theorem Gap.fresh (g : Gap k U C B A M Λ c) (u : U.Countable) (s : S.Countable) (d : Disjoint U S) : ∃ N E K, On (U ∪ S)ᶜ N ∧ On (U ∪ S)ᶜ E ∧ On Sᶜ K ∧
    sys N E = M ∧ k K ∧ K ≤ N ∧ exc (B ⊓ N) (C ⊓ N ⊔ K) + Λ * exc K (A ⊔ E) ≤ c * (exc B A * exc N E) := by
  obtain ⟨N, E, K, oN, oE, rfl, kK, le, g⟩ := g
  obtain ⟨T, cT, a, b, c⟩ := Site.exists_large ((eventually_on N).and ((eventually_on E).and (eventually_on K)))
  obtain ⟨π, fix, dis⟩ := exists_perm_disjoint u cT s d.symm
  have off {Y : Ω.Sub Unit} (y : On T Y) : On Sᶜ (perm π Y) := On.compl (On.image y π) dis
  have off' {Y : Ω.Sub Unit} (y : On T Y) (y' : On Uᶜ Y) : On (U ∪ S)ᶜ (perm π Y) := Set.compl_union .. ▸
    On.inter (On.mono (On.image y' π) (by rintro _ ⟨x, h, rfl⟩ m; exact h (π.injective (fix _ m) ▸ m))) (off y)
  refine ⟨_, _, _, off' a oN, off' b oE, off c, sys_perm .., k.perm_mem _ kK, (perm π).mono le, ?_⟩
  rw [← On.fixed oC fix, ← On.fixed oB fix, ← On.fixed oA fix]
  simpa only [← Hom.map_inf, ← Hom.map_sup, Emb.excess_hom_eq] using g

variable [Complete Ω]

include oB oA in
theorem gap_hull (u : U.Countable) (b : (sys B A).Over k ⊤) (m : M.Over k ⊤) (l : 0 ≤ Λ) : Gap k U C B A M Λ ((sys B A * M).hull k Λ) := by
  obtain ⟨N, E, T, -, d, oN, oE, rfl⟩ := M.exists_off u
  replace oN := On.compl oN d; replace oE := On.compl oE d
  have i := isMinimiser (k.inf (Sys.over_sys.1 b).1 (Sys.over_sys.1 m).1) l (A ⊔ E)
  refine ⟨N, E, _, oN, oE, rfl, i.mem, i.le.trans inf_le_right, ?_⟩
  have e := (b.mul m).raw_eq_rank_mul_hull Λ
  rw [Sys.rank_mul, Sys.rank_sys, Sys.rank_sys] at e
  rw [mul_comm _ (_ * _), ← e, sys_mul oB oA oN oE, Sys.raw_sys_eq_unnormalisedHull, i.eq]
  exact add_le_add (excess_mono₃ le_rfl le_sup_right) le_rfl

include oC oB oA in
theorem Gap.step (g : Gap k U C B A M Λ c) (h : k.Rich) (p : IsPetridis k S (t * exc P D) X P (J ⊔ C ⊓ P) B) (u : U.Countable) (d : Disjoint U S)
    (oD : On S D) (oJ : On (U ∪ S) J) (kC : k C) (kP : k P) (kJ : k J) (lJ : J ≤ P) (m : M.Over k ⊤) (t0 : 0 ≤ t) (l : 0 ≤ Λ)
    (small : exc J (A ⊔ D) ≤ θ * (exc B A * exc P D)) : Gap k U C B A (M * sys P D) (t * Λ) (t * (c + Λ * θ)) := by
  have := RankLattice.isModular (α := Ω.Sub Unit)
  obtain ⟨N, E, K, oN, oE, oK, rfl, kK, le, g⟩ := g.fresh oC oB oA u p.countable d
  have kN := (Sys.over_sys.1 m).1
  have oP := p.on_factor
  have b := p.exc_le_petridis (Y := C ⊓ N ⊔ K) h (Set.subset_union_right (s := U)) (by sites) (by sites) kN oN (Class.sup _ (k.inf kC kN) kK) (by sites)
  have e : N ⊓ (J ⊔ C ⊓ P ⊔ (C ⊓ N ⊔ K) ⊓ P) ≤ C ⊓ (N ⊓ P) ⊔ (J ⊓ N ⊔ K ⊓ P) := by
    rw [← inf_sup_assoc_of_le _ (inf_le_of_left_le (sup_le inf_le_right le)), inf_comm N, Indep.sup_inf (by sites) (by sites),
      Indep.sup_inf (R' := K) (by sites) (by sites), inf_right_comm C P, inf_assoc]
    simp only [sup_le_iff]; (repeat' constructor) <;> order
  rw [← excess_inf_right_of_le₂ (inf_le_of_left_le inf_le_right), inf_assoc] at b
  replace b := (excess_mono₃ le_rfl e).trans b
  refine ⟨N ⊓ P, E ⊔ D, J ⊓ N ⊔ K ⊓ P, by sites, by sites, (sys_mul (S := Sᶜ) (by sites) (by sites) (by sites) (by sites)).symm,
    Class.sup _ (k.inf kJ kN) (k.inf kK kP), sup_le (le_inf inf_le_right (inf_le_of_left_le lJ)) (inf_le_inf_right _ le), ?_⟩
  have s := excess_sup_le₂ (J ⊓ N) (K ⊓ P) (A ⊔ E ⊔ D)
  rw [show exc (J ⊓ N) (A ⊔ E ⊔ D) = _ from sup_right_comm A D E ▸ excess_inf_sup_of_on_compl₂ (A := A ⊔ D) oJ (by sites) oN oE,
    excess_inf_sup_of_on_compl₂ oK (by sites) (by sites) (by sites), sup_assoc A] at s
  rw [excess_inf_sup_of_on_compl₂ (N := N) (A := E) (S := Sᶜ) (by sites) (by sites) (by sites) (by sites)]
  grw [b, s, small]
  · linarith [mul_le_mul_of_nonneg_left g (mul_nonneg t0 (exc_nonneg P D))]
  all_goals simp

include oC oA in
theorem exists_integral (h : k.Rich) (u : U.Countable) (s : S.Countable) (d : Disjoint U S) (oX : On U X) (oP : On S P) (oD : On S D)
    (oJ : On (U ∪ S) J) (c : (sys C A).Over k ⊤) (z : (sys P D).Over k ⊤) (kJ : k J) (le : C ≤ X) (lJ : J ≤ P) (t0 : 0 ≤ t)
    (small : exc J (A ⊔ D) ≤ θ * (exc C A * exc P D)) : ∃ B, k B ∧ On U B ∧ C ≤ B ∧ B ≤ X ∧ Integral k t θ (sys P D) (sys C A) (sys B A) ∧
      ∀ Y, k Y → Y ≤ X → On Sᶜ Y → t * exc P D * exc Y B ≤ exc (Y ⊓ P) (J ⊔ B ⊓ P) := by
  obtain ⟨kC, -, r⟩ := Sys.over_sys.1 c
  obtain ⟨kP, -, r'⟩ := Sys.over_sys.1 z
  obtain ⟨B, p, oB, lo⟩ := exists_isPetridis k (mul_nonneg t0 r'.le) s oP X (J ⊔ C ⊓ P)
  replace oB := oB U oX (by sites)
  replace lo := lo C kC le (by sites) le_sup_right
  have q := excess_mono₃ lo (le_refl A)
  have θ0 : 0 ≤ θ := nonneg_of_mul_nonneg_left ((exc_nonneg ..).trans small) (by positivity)
  refine ⟨B, p.mem, oB, lo, p.le, fun M j Λ m l => Gap.hull_le oC oB oA ?_ (m.mul (z.pow j)) (by positivity) lo r, fun Y y l oY => ?_⟩
  · induction j with
    | zero => simpa using gap_hull oB oA u (Sys.over_sys.2 ⟨p.mem, trivial, r.trans_le q⟩) m l
    | succ j ih =>
      convert ih.step oC oB oA h p u d oD oJ kC kP kJ lJ (m.mul (z.pow j)) t0 (by positivity) (θ := θ) (small.trans (by gcongr)) using 1
      exacts [by rw [pow_succ, mul_assoc], by ring, by push_cast; ring]
  · have a := p.min (Class.sup _ y p.mem) (sup_le l p.le) (by sites)
    rw [Indep.sup_inf (by sites) (by sites), excess_sup_eq_add₅, sup_assoc, sup_eq_right.2 (inf_le_inf_right P lo)] at a
    rw [show exc Y B = rk (Y ⊔ B) - rk B from rfl]
    linarith

theorem exists_integral_sub {L X Z : Sys Ω} (h : k.Rich) (sub : L.IsSub k X) (l : L.Over k ⊤) (x : X.Over k ⊤) (z : Z.Over k ⊤) (t0 : 0 ≤ t) (p : 0 < Λ)
    (small : (X * Z).raw k (2 * Λ) - (X * Z).raw k Λ ≤ Λ * (θ * (L.rank * Z.rank))) : ∃ B : Sys Ω, L.IsSub k B ∧ B.IsSub k X ∧ Integral k t θ Z L B ∧
      t * Z.rank * (X.size - B.size) ≤ (X * Z).raw k (2 * Λ) - (L * Z).raw k (2 * Λ) := by
  obtain ⟨C, X, A, kC, le, rfl, rfl⟩ := sub
  obtain ⟨U, u, oC, oX, oA⟩ := Site.exists_large ((eventually_on C).and ((eventually_on X).and (eventually_on A)))
  obtain ⟨P, D, S, s, d, oP, oD, rfl⟩ := Z.exists_off u
  have kX := (Sys.over_sys.1 x).1
  have p' : 0 ≤ 2 * Λ := by positivity
  have j := isMinimiser (k.inf kX (Sys.over_sys.1 z).1) p' (A ⊔ D)
  have oJ : On (U ∪ S) (minimiser k (2 * Λ) (X ⊓ P) (A ⊔ D)) := on_minimiser p' (by sites) (by sites)
  generalize minimiser k (2 * Λ) (X ⊓ P) (A ⊔ D) = J at j oJ
  simp only [sys_mul_of_disjoint d oX oA oP oD, sys_mul_of_disjoint d oC oA oP oD, Sys.raw_sys_eq_unnormalisedHull, Sys.rank_sys] at small ⊢
  obtain ⟨B, kB, oB, lo, hi, int, big⟩ := exists_integral oC oA h u s d oX oP oD oJ l z j.mem le (j.le.trans inf_le_right) t0 (θ := θ)
    (le_of_mul_le_mul_left (by linarith [j.tangent p.le]) p)
  refine ⟨_, Sys.isSub_sys kC lo A, Sys.isSub_sys kB hi A, int, ?_⟩
  rw [Sys.size_sys, Sys.size_sys, ← excess_of_ge₂ hi, j.eq]
  refine (big X kX le_rfl (On.compl oX d.symm)).trans ((excess_mono₃ le_rfl (sup_le_sup_left (inf_le_inf_right P lo) J)).trans ?_)
  rw [exc_sup_eq_sub_of_le (inf_le_inf_right P le)]
  linarith [rawHull_le (N := C ⊓ P) (A := A ⊔ D) p' j.mem]

end SteinbergRankThree.Hodge.Saturation

import Gln.GaussianModel.Foundations.Limit.StrictConstants
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Copies.Dense.FunctionSections
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Copies.Values
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.GenericJets.Normalisation
import Gln.GaussianModel.SteinbergRankThree.Surface.Polarisation.Absorption

noncomputable section

namespace SteinbergRankThree.Descent.Copy

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter

theorem hull_compl {Ω : Lin} [Tensor Ω] {k : SubField Ω} {N O K : Ω.Sub Unit} (n : k N) (o : k O) (c : IsCompl N O) (l : K ≤ N) (p : 0 < exc N K) :
    exc ⊤ (K ⊔ O) = exc N K ∧ ∀ M : Sys Ω, M.Over k ⊤ → ∀ Λ ≥ 0, (sys ⊤ (K ⊔ O) * M).hull k Λ = (sys N K * M).hull k Λ := by
  have e : N ⊓ (K ⊔ O) = N ⊓ K := by rw [inf_comm, sup_inf_assoc_of_le _ l, c.symm.inf_eq_bot, sup_bot_eq, inf_of_le_right l]
  have r : exc N (K ⊔ O) = exc N K := by rw [excess_eq_rank_sub_rank_inf₂, e, excess_eq_rank_sub_rank_inf₂]
  have t : exc ⊤ (K ⊔ O) = exc N K := by rw [← r, exc, exc, sup_left_comm N, c.sup_eq_top]; simp
  refine ⟨t, fun M m Λ q => ?_⟩
  obtain ⟨a, b⟩ := Flat.covers_of_relations (ε := 0) (Y := K ⊔ O) n k.top o le_top c.sup_eq_top.ge (p.trans_eq t.symm) (by rw [excess_eq_zero₂.2 le_sup_right, zero_mul])
  rw [← Sys.hull_mul_congr n m.source q e]
  apply le_antisymm
  · simpa only [zero_mul, add_zero] using (a.mul_right m).hull_le q
  · simpa only [zero_mul, add_zero] using (b.mul_right m).hull_le q

variable {G : HaarGroup} {A : Base G} (B : A.Over) {Y : B.Ω.Sub Unit} {O K : A.Ω.Sub Unit} {P U : Set Site} {ε : ℝ}

theorem excess_top_fn_emb {C : A.Over} (f : B.Hom C) (y : B.v.field Y) : exc ⊤ (f.fn.emb Y) = exc ⊤ Y := by
  simpa using f.fn.emb.exc_apply_apply (Class.top _) y

variable {B} in
theorem Probe.map {C : A.Over} {O K} (p : Probe B.v.const P ε O K) (k : B.v.field K) (f : B.Hom C) : Probe C.v.const P ε (f.fn.emb O) (f.fn.emb K) := by
  have o := B.v.const_le p.const
  refine ⟨f.fn.const p.const, f.fn.emb.mono o k p.le, f.fn.emb.on o p.on_O, f.fn.emb.on k p.on_K, p.pos.trans_eq (excess_top_fn_emb B f k).symm, ?_⟩
  rw [excess_top_fn_emb B f k, excess_top_fn_emb B f o]
  simpa using p.full.trans (f.rawHull_fn (Class.top _) k (div_pos p.size_pos p.pos).le).ge

theorem exists_pad {T α} (f : B.v.tower.Fits T α) (u : U.Countable) : ∃ (P : Set Site) (O K : A.Ω.Sub Unit), P.Countable ∧ Disjoint P U ∧ P.Infinite ∧
    A.v.const O ∧ A.v.field K ∧ O ≤ K ∧ On P O ∧ On P K ∧ exc ⊤ O = T.unit * T.width ^ 2 ∧ exc ⊤ K = T.unit * α.area ∧
      ∀ M : Sys B.Ω, M.Over B.v.const ⊤ → ∀ Λ ≥ 0, (sys ⊤ (B.incl.fn.emb K) * M).hull B.v.const Λ = (B.v.pad T α * M).hull B.v.const Λ := by
  obtain ⟨L, m, d, e⟩ : ∃ L ∈ A.v.frames, Disjoint U L.sites ∧ B.v.pad (B.ground.frame L) α = B.v.pad T α := by
    obtain ⟨T, m, rfl⟩ := B.frames_eq.le f.mem
    obtain ⟨g, -, d⟩ := exists_perm_disjoint Set.countable_empty T.countable u (by simp)
    exact ⟨_, A.v.move_mem m g, d, by rw [B.ground.frame_move m, B.v.pad_move]⟩
  have k := A.v.field_K m α
  have n := A.v.const_le (A.v.const_space m)
  obtain ⟨O, c, off, i⟩ := A.v.rich.exists_isCompl_off (A.v.field_le_overfield_const n) u (On.compl L.on_space d)
  have o := A.v.const_le c
  obtain ⟨R, cr, inf, dr⟩ := GaussianFoundations.Limit.exists_infinite u
  obtain ⟨P, p, sub, a, b⟩ := Site.exists_large ((Site.eventually_subset cr).and <| (eventually_on O).and (eventually_on (L.K A.v.pt α)))
  replace a : On (P \ U) O := On.inter a off
  set φ := B.incl.fn.emb
  have eK : φ (L.K A.v.pt α) = _ := B.incl.fn_K m α
  have eN : φ L.space = (B.ground.frame L).space := by
    obtain ⟨X, -, x⟩ := A.const_eq.le (A.v.const_space m)
    rw [← B.ground.map_space m, ← x]; exact (B.incl.fn_const X).trans (B.ground_const X).symm
  rw [Surface.Var.pad, ← eK, ← eN] at e
  have r := congr(($e).rank)
  have s := congr(($e).size)
  rw [B.v.rank_pad f.fits, Sys.rank_sys] at r
  rw [B.v.size_pad, Sys.size_sys, φ.rk_eq n] at s
  obtain ⟨q, h⟩ := hull_compl (B.incl.fn.const (A.v.const_space m)) (B.incl.fn.const c)
    (.of_eq (by rw [← φ.map_inf n o, i.inf_eq_bot, φ.map_bot]) (by rw [← φ.map_sup n o, i.sup_eq_top, φ.map_top])) (φ.mono k n (L.K_le ..))
    (r ▸ mul_pos T.unit_pos (Divisor.area_pos.2 f.ne_zero))
  rw [← φ.map_sup k o] at q h
  exact ⟨P \ U, O, L.K A.v.pt α ⊔ O, p.mono fun _ => And.left, disjoint_sdiff_self_left, inf.mono (Set.subset_inter sub dr.subset_compl_right),
    c, Class.sup _ k o, le_sup_right, a,
    Class.sup _ (On.inter b (On.compl (L.on_K ..) d)) a, by rw [← s, ← i.sup_eq_top, exc, sup_right_idem, ← exc, excess_eq_rank_sub_rank_inf₂, i.inf_eq_bot]; simp,
    (excess_top_fn_emb _ B.incl (Class.sup _ k o)).symm.trans (q.trans r), e ▸ h⟩

theorem exists_countable_disjoint_site_set (y : B.v.field Y) (pos : 0 < exc ⊤ Y) (u : U.Countable) (o : On U Y) (e : 0 < ε) (e1 : ε ≤ 1) :
    ∃ P : Set Site, P.Countable ∧ Disjoint P U ∧ P.Infinite ∧ ∃ O K, A.v.field K ∧ Probe A.v.const P ε O K ∧ letI φ := B.incl.fn.emb
      ∀ 𝒟, HasValues B.v.const 𝒟 (Y ⊔ φ K) → ∃ V ∈ 𝒟, φ O ≤ V ∧ Sections ε (φ O) (φ K) Y V := by
  obtain ⟨W, h⟩ := B.v.absorbs B.v.tower.small (Sys.over_sys.2 ⟨Class.top _, B.v.fieldAt_bot.ge y, pos⟩) (ε := ε ^ 2 / 3) (by positivity)
  obtain ⟨T, m, w⟩ := B.v.exists_frame (w := max W 1) (by positivity)
  have w0 := T.width_pos
  have u0 := T.unit_pos
  obtain ⟨α, h, f, full⟩ := ((h T m ((le_max_left ..).trans w.ge)).and <| (B.v.tower.thin_fits m).and
    (B.v.le_hull_pad B.v.tower.small m (ε := ε * T.width ^ 2) (by positivity))).exists
  have a := Divisor.area_pos.2 f.ne_zero
  obtain ⟨P, O, K, p, d, inf, c, k, le, oo, ok, τ, ρ, eq⟩ := exists_pad B f u
  have ρ' := (excess_top_fn_emb _ B.incl k).trans ρ
  have τ' := (excess_top_fn_emb _ B.incl (A.v.const_le c)).trans τ
  have raw (X : B.Ω.Sub Unit) {Λ : ℝ} (l : 0 ≤ Λ) : rawHull B.v.const Λ ⊤ X = exc ⊤ X * (sys ⊤ X).hull B.v.const Λ := by
    simpa using (Sys.rank_mul_hull (X := sys ⊤ X) (k := B.v.const) (by simp) l).symm
  refine ⟨P, p, d, inf, O, K, k, ⟨c, le, oo, ok, by rw [ρ]; positivity, ?_⟩, fun 𝒟 v => ?_⟩
  · have l : 0 ≤ T.width ^ 2 / α.area := by positivity
    specialize eq 1 (by simp) _ l
    rw [mul_one, mul_one] at eq
    rw [τ, ρ, mul_div_mul_left _ _ u0.ne']
    refine le_trans ?_ (B.incl.rawHull_fn (Class.top _) k l).le
    rw [B.incl.fn.emb.map_top, raw _ l, ρ', eq]; nlinarith
  have small : α.area ≤ T.width ^ 2 := le_of_mul_le_mul_left (τ ▸ ρ ▸ excess_mono₃ le_rfl le) u0
  obtain ⟨r, lo, hi⟩ : ∃ r : ℕ, T.width ^ 2 / (ε * α.area) ≤ r ∧ r - 1 ≤ T.width ^ 2 / (ε * α.area) :=
    ⟨_, Nat.le_ceil _, sub_le_iff_le_add.2 (Nat.ceil_lt_add_one (by positivity)).le⟩
  have r0 : (0 : ℝ) < r := lt_of_lt_of_le (by positivity) lo
  rw [div_le_iff₀ (by positivity)] at lo
  rw [le_div_iff₀ (by positivity)] at hi
  obtain ⟨V, x, l, b, n⟩ := v.exists_inf (B.incl.fn.const c) (le_sup_of_le_right (B.incl.fn.emb.mono (A.v.const_le c) k le)) r
  refine ⟨V, x, l, b.trans ?_, le_of_mul_le_mul_left (by grw [n, τ', ρ', lo]; linarith) r0⟩
  specialize h (r * α.area) (by positivity)
  rw [mul_div_cancel_right₀ _ a.ne', mul_comm (sys ⊤ Y), ← eq _ (by simpa using pos) _ r0.le,
    Maass.sys_mul (Class.top _) (B.incl.fn.emb.on k ok) (Class.top _) (On.compl o d), inf_idem, sup_comm] at h
  grw [show (1 + ε ^ 2 / 3) * T.width ^ 2 + ε ^ 2 / 3 * (r * α.area) ≤ (1 + ε) * T.width ^ 2 by
    have : r * (ε * α.area) + ε * T.width ^ 2 ≤ 3 * T.width ^ 2 := by nlinarith only [sq_nonneg T.width, hi, small, e, e1]
    nlinarith only [this, e]] at h
  have y1 : exc ⊤ Y ≤ 1 := by simp [exc, rk_nonneg]
  rw [raw _ r0.le, exc_sup_eq_mul (Class.top _) (On.compl o d) (B.incl.fn.emb.on k ok), ρ', τ']
  linarith [mul_le_mul_of_nonneg_left h (mul_pos u0 pos).le, mul_le_mul_of_nonneg_left y1 (show 0 ≤ T.unit * T.width ^ 2 * ε by positivity)]

end SteinbergRankThree.Descent.Copy

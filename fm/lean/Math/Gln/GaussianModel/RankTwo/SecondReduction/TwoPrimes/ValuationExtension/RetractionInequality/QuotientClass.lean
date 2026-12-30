import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.ValuationExtension.RetractionInequality.Statement
import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.ValuationExtension.RetractionInequality.SubsheafGrowth
import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.HeightMonotonicity

noncomputable section
namespace RankTwoForms.Falls
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf Algebraicity₂.Gauss

variable {C A : Ground} {e : C.Hom A} {R : Set Site} (s : Retraction e.emb R) {Y J : (Fun A.k).Sub Unit} {B : (Fun C.k).Sub Unit}

theorem exists_rises (r : On Rᶜ Y) (f : A.S.V.Subsheaf Y) : ∃ y y', Rises 0 e C.id y y' ∧ ulim _ y = Y ∧ ulim _ y' = s.upow (hyperfilter ℕ) Y := by
  obtain ⟨y, ⟨T, c, t⟩, o, rfl⟩ := exists_ultralimit_on r
  refine ⟨y, _, ⟨f, ?_, ?_, T ∪ R, c.union s.countable, _, univ_mem, fun ι _ n N a Z _ _ _ p z => ?_⟩, rfl, (s.retractionUltrapower_ultralimit _ o).symm⟩
  · simpa using C.S.fieldOver_spec (f' := .id _) s.toPSpec s.countable s.on s.fixes o (e.change.field_eq ▸ f.1)
  · rw [← s.retractionUltrapower_ultralimit _ o, PSpec.rk_eq _ r, add_zero]
  have q j : On Rᶜ (a j) := by sites [p j]
  have k j : On Rᶜ (e.emb (a j) ⊔ y (n j)) := Class.sup _ (e.emb.on (q j)) (o _)
  have m j : s (e.emb (a j) ⊔ y (n j)) = a j ⊔ s (y (n j)) := by
    rw [sup_comm, s.map_sup (o _) (q j) ⟨T, t _, e.emb.on (by sites [p j])⟩, sup_comm]
  replace z : On Rᶜ Z := by sites
  simpa [s.fixes z, s.map_pi k, m] using s.exc_value_le₂ (e.emb.on z) (Class.pi _ k)

theorem subsheaf (r : On Rᶜ Y) (f : A.S.V.Subsheaf Y) : C.S.V.Subsheaf (s.upow (hyperfilter ℕ) Y) :=
  have ⟨_, _, h, _, e⟩ := exists_rises s r f; e ▸ h.subsheaf'

theorem growth_le {T z Λ} (t : Sys.Over T C.S.V.const C.S.V.field) (p : 0 < z) (l : 0 < Λ) (r : On Rᶜ Y) (f : A.S.V.Subsheaf Y) :
    growth C.S.V T z Λ (s.upow _ Y) ≤ growth A.S.V (lift e T) z Λ Y := by
  obtain ⟨_, _, h, a, b⟩ := exists_rises s r f
  have := h.stable_le le_rfl t (fun _ => p) l
  have eq := (change e).hull_eq t (fun _ => p) l.le
  rw [change_sys] at eq
  simp only [a, b, stable, growth, lift_id, excess_top_left, eq, (s.upow _).rk_eq r] at this ⊢
  linarith

def defect (J : (Fun A.k).Sub Unit) (B : (Fun C.k).Sub Unit) (α : C.S.SystemClass₂) : ℝ :=
  dot α (C.S.poles (s.upow (hyperfilter ℕ) (J ⊔ Fun.map e.emb B))) + dot (e.cl α) (A.S.poles (J ⊓ Fun.map e.emb B)) - dot α (C.S.poles B)

variable (oB : On Rᶜ B) (oJ : On Rᶜ J) (b : C.S.V.Subsheaf B) (j : A.S.V.const J)
include oB oJ b j

theorem defect_self (lt : rk B < 1) (pos : 0 < dot (C.S.poles B) (C.S.poles B)) : defect s J B (C.S.poles B) ≤ 0 := by
  have r : 0 < exc ⊤ B := by simpa
  have x : C.S.Fixed (sys ⊤ B) := fixed_sys.2 ⟨Class.top _, b.1, r, by rwa [top_inf_eq]⟩
  have eq := poles_kernel (S := C.S) (Class.top _) b.1
  rw [top_inf_eq] at eq
  have whole {T} (t : C.S.Fixed T) {z Λ} (p : 0 < z) (l : 0 ≤ Λ) : growth A.S.V (lift e T) z Λ (Fun.map e.emb B) = growth C.S.V T z Λ B := by
    rw [growth, growth, ← (change e).hull_eq t.isOver (fun _ => p) l, ← (change e).hull_eq (t.mul x).isOver (fun _ => p) l]
    rw [change_sys]; simp [lift_mul e t.isOver x.isOver]
  simp only [growth.eq_1 C.S.V] at whole
  generalize sys ⊤ B = Z at x eq whole
  obtain ⟨v, vol⟩ : ∃ v, dot (C.S.cls Z) (C.S.cls Z) = 2 * v := ⟨_, (mul_div_cancel₀ _ two_ne_zero).symm⟩
  have v0 : 0 < v := by rw [eq, dot_smul_left, dot_smul_right, vol] at pos; linarith [pos_of_mul_pos_right (pos_of_mul_pos_right pos r.le) r.le]
  have cls : A.S.cls (lift e Z) = e.cl (C.S.cls Z) := (e.change.cl_cls x).symm
  have b' := e.change.subsheaf b
  have sup := Class.sup _ (subsheaf_const j) b'
  have off := Class.sup _ oJ ((Fun.map e.emb).on oB)
  suffices defect s J B (C.S.cls Z) ≤ 0 by
    conv_lhs => rw [eq]
    simp only [defect, map_smul, dot_smul_left] at this ⊢
    linear_combination exc ⊤ B * this
  rw [defect, eq, dot_smul_right, vol]
  set c₁ := dot (C.S.cls Z) _ with h₁
  set c₂ := dot (e.cl (C.S.cls Z)) _ with h₂
  refine le_of_tendsto (x := 𝓝[>] 0) (f := fun ε => (1 - ε / 2) * (c₁ + c₂ - 2 * ε * ‖C.S.cls Z‖) - 2 * ε - exc ⊤ B * (2 * v + 4 * ε))
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) ?_
  filter_upwards [Ioc_mem_nhdsGT one_pos] with ε t
  have ε0 := t.1
  obtain ⟨w, step, lo, lo', w0 : 0 < w⟩ := ((frequently_step_le (Λ := (1 + ε) ^ 2 * v) x vol (by positivity) ε0).and <|
    (eventually_le_growth x vol v0 (subsheaf s off sup) t ε0).and <|
    (eventually_le_growth (e.change.fixed x) (by rwa [cls, IsChange.dot_cl]) v0 (Class.inf _ (subsheaf_const j) b') t ε0).and eventually_mem_nhdsWithin).exists
  obtain ⟨m, step, lo, lo', m0⟩ := (step.and_eventually (lo.and (lo'.and (eventually_gt_atTop 0)))).exists
  have p : 0 < w * m := by positivity
  have l : 0 < (1 + ε) ^ 2 * v * m ^ 2 := by positivity
  have split := growth_split (over_lift e (x.pow m).isOver) l.le p j b'.1
  rw [whole (x.pow m) p l.le] at split
  rw [cls, ← lift_pow e x.isOver, norm_cl] at lo'
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 m0)
  rw [h₁, h₂]
  linear_combination lo + lo' + split + growth_le s (x.pow m).isOver p l off sup + exc ⊤ B * step

theorem defect_sup {K : (Fun C.k).Sub Unit} {S : Set Site} (k : C.S.V.Subsheaf K) (oK : On Rᶜ K) (p : On S B) (q : On S J) (o : On Sᶜ K) (α) :
    defect s J (B ⊔ K) α = (1 - rk K) * defect s J B α := by
  have b' := e.change.subsheaf b
  have p' := (Fun.map e.emb).on p
  have o' := (Fun.map e.emb).on o
  have off := Class.sup _ oJ ((Fun.map e.emb).on oB)
  have i : Indep (J ⊔ Fun.map e.emb B) (Fun.map e.emb K) := ⟨S, Class.sup _ q p', o'⟩
  have m := Chern.mul j (Class.top _) b' (e.change.subsheaf k) ⟨S, Class.prod _ q p', Class.prod _ (Class.top _) o'⟩
  simp only [← poles_eq_chern, inf_top_eq, top_inf_eq, ← e.change.cl_poles k] at m
  rw [defect, defect, Hom.map_sup, m, ← sup_assoc, Retraction.map_sup _ off oK i, poles_sup_of_indep b k ⟨S, p, o⟩,
    poles_sup_of_indep (subsheaf s off (Class.sup _ (subsheaf_const j) b')) k (Retraction.indep _ off oK i), PSpec.rk_eq _ off]
  simp [exc]; ring

omit oB oJ b j in
theorem exists_multiple {X} (x : C.S.Fixed X) (n : ℕ) {S : Set Site} (c : S.Countable) :
    ∃ K : (Fun C.k).Sub Unit, C.S.V.Subsheaf K ∧ On Sᶜ K ∧ rk K < 1 ∧ ∃ t : ℝ, n * X.rank ≤ t ∧ C.S.poles K = ((1 - rk K) * t) • C.S.cls X := by
  induction n with
  | zero => exact ⟨⊥, Class.bot _, Class.bot _, by simp, 0, by simp⟩
  | succ n h =>
    obtain ⟨K, k, o, l, t, le, eq⟩ := h
    obtain ⟨T, c', p⟩ := exists_on K
    obtain ⟨N, B, P, -, d, oN, oB, -, -, rfl⟩ := Algebraicity₂.Gauss.exists_copy x.isOver (c.union c')
    replace oN := (Fun.const C.k).on oN
    generalize Fun.const C.k N = N at *
    obtain ⟨n, f, pos, b⟩ := fixed_sys.1 x
    have i : Indep K (N ⊓ B) := by sites
    have lt : 0 < 1 - rk (N ⊓ B) := by linarith [excess_eq_rank_sub_rank_inf₂ N B, rk_le_one N]
    refine ⟨K ⊔ N ⊓ B, Class.sup _ k b, by sites, by rw [i.rk_sup]; nlinarith, t + exc N B / (1 - rk (N ⊓ B)), ?_, ?_⟩
    · push_cast; rw [Sys.rank_sys] at le ⊢; linarith [le_div_self pos.le lt (by simp)]
    · rw [poles_sup_of_indep k b i, eq, poles_kernel n f, i.rk_sup]; match_scalars; field

theorem defect_nonpos {α} (n : Nef α) : defect s J B α ≤ 0 := by
  obtain top | lt := (rk_le_one B).eq_or_lt
  · obtain rfl : B = ⊤ := eq_of_le_of_rk_le le_top (by simp [top])
    simp [defect, poles_const j]
  have cont : Continuous (defect s J B) := by unfold defect; fun_prop
  have lin (β γ) (t : ℝ) : defect s J B (β + t • γ) = defect s J B β + t * defect s J B γ := by simp only [defect, map_add, map_smul, dot_add_left, dot_smul_left]; ring
  have ample {β} (n : Nef β) : dot β β ≤ 0 ∨ defect s J B β ≤ 0 := by
    refine n.induction ((isClosed_le (f := fun β => dot β β) (g := 0) (by fun_prop) continuous_zero).union (isClosed_le cont continuous_zero)) fun X x => ?_
    by_contra! h
    have pos := x.isOver.pos
    obtain ⟨m, big, m0⟩ := ((((tendsto_natCast_atTop_atTop.atTop_mul_const pos).atTop_mul_const h.2).eventually_gt_atTop
      (-defect s J B (C.S.poles B) / (1 - rk B))).and (eventually_gt_atTop 0)).exists
    obtain ⟨S, c, p, q⟩ := Site.exists_large ((eventually_on B).and (eventually_on J))
    obtain ⟨K, k, o, l, t, le, eq⟩ := exists_multiple x m (c.union s.countable)
    rw [← sub_pos] at l lt
    have t0 : 0 < t := lt_of_lt_of_le (by positivity) le
    have i : Indep B K := by sites
    replace eq : C.S.poles (B ⊔ K) = (1 - rk K) • (C.S.poles B + ((1 - rk B) * t) • C.S.cls X) := by rw [poles_sup_of_indep b k i, eq]; module
    have := defect_self s (B := B ⊔ K) (by sites) oJ (Class.sup _ b k) j (by rw [i.rk_sup]; nlinarith) (by
      have n := nef_poles (S := C.S) B
      have := n.dot_nonneg n; have := n.dot_nonneg (nef_cls X); have := (nef_cls X).dot_nonneg n; have := h.1
      simp only [eq, dot_smul_left, dot_smul_right, dot_add_left, dot_add_right]; positivity)
    rw [defect_sup s oB oJ b j k (by sites) p q (by sites), eq, ← zero_add (_ • _), lin, lin, show defect s J B 0 = 0 by simp [defect], zero_add] at this
    replace big := (div_lt_iff₀ lt).1 (big.trans_le (mul_le_mul_of_nonneg_right le h.2.le))
    exact this.not_gt (mul_pos l (mul_pos l (by linarith)))
  have one : Nef ((1, 0) : C.S.SystemClass₂) := C.S.nef_rulings zero_le_one
  refine le_of_tendsto (x := 𝓝[>] 0) (f := fun t : ℝ => defect s J B (α + t • (1, 0)))
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp only [zero_smul, add_zero])))
    (eventually_nhdsWithin_of_forall fun t (p : 0 < t) => (ample (n.add (one.smul p.le))).resolve_left (not_le.2 ?_))
  have := n.dot_nonneg n; have := n.dot_nonneg one; have := one.dot_nonneg n
  simp only [dot_smul_left, dot_smul_right, dot_add_left, dot_add_right, show dot ((1, 0) : C.S.SystemClass₂) (1, 0) = 2 by norm_num [dot]]; positivity

instance : Exact := ⟨fun _ _ s _ => subsheaf s, fun _ _ s _ _ _ p q b j n => sub_nonpos.1 (defect_nonpos s p q b j n)⟩

end RankTwoForms.Falls

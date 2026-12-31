import Gln.GaussianModel.SteinbergRankThree.Frames.LeftFractions.LayerGrowth
import Gln.GaussianModel.SteinbergRankThree.Surface.Polarisation.LayerGrowth
import Gln.GaussianModel.MaassForms.RichFields.Complement
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

namespace SteinbergRankThree.Fractions
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {C : Class Ω} {A : Ω.Sub Unit} {θ δ : ℝ} {R : Set Site}
  (r : k.Rich) (c : ∀ g {X : Ω.Sub Unit}, C X → C (perm g X)) (kc : k.toClass ≤ C) (ca : C A) (none : NoEntropy k A) (cr : R.Countable)
include r c kc ca none cr

theorem exists_layer (a : rk A < 1) (θ0 : 0 < θ) (θ1 : θ ≤ 1) : ∃ l : Stars.Layer k θ, Disjoint R l.sites ∧ C l.ker ∧
    (sys l.top l.ker * sys ⊤ A).hull k (l.price / θ) ≤ (1 + 2 * θ) * l.price := by
  have x : (sys ⊤ A).Over k ⊤ := Sys.over_sys.2 ⟨Class.top _, trivial, by simpa [excess_of_ge₂]⟩
  choose N D S s dis on od e using fun m : ℕ => (sys ⊤ A ^ m).exists_off cr
  have y m := Sys.over_sys.1 (e m ▸ x.pow m)
  have min m {t} (p : 0 < t) := isMinimiser (y m).1 p.le (D m)
  obtain ⟨m, t, t0, gain⟩ := exists_small_gain (h := fun m t => (sys ⊤ A ^ m).hull k t / t) (c := (sys ⊤ A).size / (sys ⊤ A).rank)
    (p := fun m t => exc (minimiser k t (N m) (D m)) (D m) / exc (N m) (D m)) θ0 θ1 ((one_le_div x.pos).2 (Sys.rank_le_size _))
    (fun m t p => div_nonneg (Sys.hull_nonneg p.le) p.le) (fun m t p => (div_le_one p).2 ((x.pow m).hull_le p.le))
    (fun m t p => div_le_div_of_nonneg_right ((Sys.hull_le_size p.le).trans_eq (by rw [Sys.size_pow, Sys.rank_pow, div_pow])) p.le)
    (fun m t p u l => by
      have a := Sys.hull_mul_le (X := sys ⊤ A ^ m) (k := k) p.le ((one_le_div p).2 l)
      rw [div_mul_cancel₀ _ p.ne'] at a
      exact (div_le_iff₀ (p.lt.trans_le l)).2 (a.trans_eq (by ring)))
    (fun q => none.direct) (fun m => by simp only [minimiser_of_le_one (y m).1 zero_le_one le_rfl, div_self (y m).2.2.ne'])
    fun m t p => by
      simp only [← e, Sys.hull_sys, div_right_comm _ _ t]
      exact div_le_div_of_nonneg_right ((le_div_iff₀' p).2 (min m p).mul_share_le) (exc_nonneg ..)
  have t1 : 0 < (1 + θ) * t := by positivity
  have u := div_pos t0 θ0
  have h := min m t0; have h' := min m t1
  have o := on_minimiser (k := k) t0.le (on m) (od m); have o' := on_minimiser (k := k) t1.le (on m) (od m)
  generalize minimiser k t (N m) (D m) = K, minimiser k ((1 + θ) * t) (N m) (D m) = K' at gain h h' o o'
  have le := h.le_of_lt h' (by nlinarith) le_rfl le_rfl
  have i := h'.restrict h.mem le h.le
  have small : Stars.gain k (sys ⊤ A) (t / θ) K (D m ⊔ K') < θ * t * exc K (D m ⊔ K') := by
    refine ((Stars.gain_le r x u.le i).2.trans (Stars.gain_le r x u.le h).1).trans_lt ?_
    have p := (y m).2.2
    rw [pow_succ, ← e, Sys.hull_sys] at gain
    rw [Stars.gain, exc_sup_eq_sub_of_le le]
    convert mul_lt_mul_of_pos_left gain (mul_pos u p) using 1 <;> field_simp
  have pos := (mul_pos_iff_of_pos_left (mul_pos θ0 t0)).1 ((Stars.gain_nonneg r x u.le h.mem _).trans_lt small)
  have tight := h'.exc_le_mul_exc_sup h.mem h.le
  refine ⟨⟨K', K, D m ⊔ K', t, S m, s m, o', o, Class.sup _ (od m) o', h'.mem, h.mem, le, le_sup_right, t0, pos,
    h.unnormalisedHull_self t0.le le_rfl le_sup_left, tight⟩, dis m, C.sup (of_sys_pow c C.top ca (e m)).2.1 (kc h'.mem), le_of_mul_le_mul_left ?_ pos⟩
  have a := rawHull_le (N := K) (A := D m ⊔ K') u.le h'.mem
  rw [excess_eq_zero₂.2 le_sup_right] at a
  dsimp only [Stars.gain] at small ⊢
  linarith

theorem exists_sections (oa : On R A) (d : 0 < δ) : ∃ E Y, C E ∧ k Y ∧ On Rᶜ E ∧ (∀ S, On S A → On (S ∪ Rᶜ) Y) ∧ rk E < 1 ∧
    exc Y (A ⊔ E) ≤ δ * (1 - rk E) ∧ (rk A - δ) * (1 - rk E) ≤ exc Y E := by
  obtain a | a := (rk_le_one A).eq_or_lt
  · exact ⟨⊥, ⊤, C.bot, Class.top _, by simp [rk_bot, excess_of_ge₂, a, d.le]⟩
  obtain ⟨θ, θ0, θ1, θd⟩ : ∃ θ > 0, θ ≤ 1 ∧ 3 * θ ≤ δ := ⟨min 1 (δ / 3), by positivity, min_le_left .., by linarith [min_le_right 1 (δ / 3)]⟩
  obtain ⟨⟨L, K, D, t, S, _, _, ok, od, _, kk, _, _, t0, pos, full, _⟩, dis, cd, h⟩ := exists_layer r c kc ca none cr a θ0 θ1
  dsimp only at dis cd h
  replace ok := On.compl ok dis; replace od := On.compl od dis
  have u := div_pos t0 θ0
  obtain ⟨V, v, ov, co⟩ := r.exists_isCompl_off (r.swaps_iff_le_exchangeable.1 r.swaps kk) cr ok
  have m := isMinimiser kk u.le (A ⊔ D)
  have same {X} (l : X ≤ K) : exc X (K ⊓ D ⊔ V) = exc X D := by
    rw [← excess_inf_right_of_le₂ l, inf_comm K (_ ⊔ V), sup_inf_assoc_of_le _ inf_le_left, co.symm.inf_eq_bot, sup_bot_eq, excess_inf_right_of_le₂ l]
  have rank : 1 - rk (K ⊓ D ⊔ V) = exc K D := by rw [← same le_rfl, exc, sup_left_comm, co.sup_eq_top]; simp
  refine ⟨K ⊓ D ⊔ V, _, C.sup (C.inf (kc kk) cd) (kc v), m.mem, by in_class,
    fun S o => on_minimiser u.le (On.inr ok) (Class.sup _ (On.inl o) (On.inr od)), by linarith, ?_⟩
  rw [mul_comm, sys_mul (Class.top _) oa ok od, Sys.hull_sys, excess_inf_sup_of_on_compl₂ (Class.top _) oa ok od, top_inf_eq, m.eq,
    show exc ⊤ A = 1 - rk A by simp [excess_of_ge₂], div_le_iff₀ (mul_pos (sub_pos.2 a) pos)] at h
  generalize minimiser k (t / θ) K (A ⊔ D) = Y at m h
  rw [rank, same m.le]
  constructor
  · have e := inf_sup_pow (On.indep_compl oa ok).symm (On.indep_compl oa od).symm
    rw [pow_unit] at e
    grw [← le_sup_left (b := V), sup_comm, e, excess_inf_right_of_le₂ (le_sup_of_le_left m.le), sup_comm]
    refine le_of_mul_le_mul_left ((le_add_of_nonneg_left (exc_nonneg ..)).trans (h.trans ?_)) u
    calc _ ≤ (1 + 2 * 1) * t * ((1 - 0) * exc K D) := by have := sub_pos.2 a; gcongr; exact rk_nonneg _
      _ = t / θ * (3 * θ * exc K D) := by field_simp; ring
      _ ≤ _ := by gcongr
  · have e := (isMinimiser_self kk t0.le full.ge).mul_exc_sup_le_exc m.mem
    rw [exc_sup_eq_sub_of_le m.le] at e
    have : exc K D - exc Y D ≤ (1 + 2 * θ) * (1 - rk A) * exc K D :=
      le_of_mul_le_mul_left (by linarith [mul_nonneg u.le (exc_nonneg Y (A ⊔ D))]) t0
    linarith [mul_le_mul_of_nonneg_right (show 2 * θ * (1 - rk A) ≤ δ by nlinarith [rk_nonneg A]) pos.le]

end SteinbergRankThree.Fractions

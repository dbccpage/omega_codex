import Gln.GaussianModel.SteinbergRankThree.Frames.LeftFractions.LayerGrowth
import Gln.GaussianModel.MaassForms.Variety.Hull.Basic
import Gln.GaussianModel.MaassForms.RichFields.Complement
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

namespace SteinbergRankThree.Fractions
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Filter Topology

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {C : Class Ω} {N A B B' L M Z : Ω.Sub Unit} {θ l t u : ℝ} {S : Set Site}

structure Imitates (k : SubField Ω) (θ l : ℝ) (N A B B' : Ω.Sub Unit) : Prop where
  source : k N
  mem : k B'
  le : A ≤ N
  pos : 0 < rk A
  nonneg : 0 ≤ l
  indep_source : Indep N B
  indep : Indep A B
  stable : rk A ≤ rawHull k l A ⊥
  tight : l * rk N ≤ (1 + θ) * rk A
  near : exc (A ⊓ B) B' ≤ θ * rk A
  small : l * rk B' ≤ (rk B + θ) * rk A

structure IsCover (k : SubField Ω) (t : ℝ) (A L : Ω.Sub Unit) : Prop where
  pos : 0 < t
  mem : k L
  min {Z : Ω.Sub Unit} : k Z → rk L + t * exc A L ≤ rk Z + t * exc A Z

theorem mul_rawHull_inv_le (p : 0 < t) (z : k Z) : t * rawHull k t⁻¹ A ⊥ ≤ rk Z + t * exc A Z := by
  grw [rawHull_le (inv_pos.2 p).le z, excess_bot₂, mul_add, mul_inv_cancel_left₀ p.ne', add_comm]

theorem IsCover.eq (h : IsCover k t A L) : t * rawHull k t⁻¹ A ⊥ = rk L + t * exc A L := by
  refine (mul_rawHull_inv_le h.pos h.mem).antisymm ((div_le_iff₀' h.pos).1 (le_rawHull fun Z z => (div_le_iff₀' h.pos).2 ?_))
  grw [h.min z, excess_bot₂, mul_add, mul_inv_cancel_left₀ h.pos.ne', add_comm]

theorem IsCover.le (h : IsCover k t A L) (h' : IsCover k u A M) (p : t < u) : L ≤ M := by
  have a := mul_le_mul_of_nonneg_left (h.min (k.inf h.mem h'.mem)) h'.pos.le
  have b := mul_le_mul_of_nonneg_left (h'.min (Class.sup _ h.mem h'.mem)) h.pos.le
  have s := mul_le_mul_of_nonneg_left (excess_submodular₄ A L A M) (mul_pos h.pos h'.pos).le
  rw [sup_idem, inf_idem] at s
  refine excess_eq_zero₂.1 (le_antisymm (le_of_mul_le_mul_left ?_ (sub_pos.2 p)) (exc_nonneg ..))
  rw [excess_eq_rank_sub_rank_inf₂]
  linarith [congr(t * $(rk_sup_add_inf L M))]

theorem rk_sup_inf_compl (c : IsCompl L N) (X : Ω.Sub Unit) : rk ((X ⊔ L) ⊓ N) = exc X L := by
  have a := rk_sup_add_inf (X ⊔ L) N
  have b := rk_sup_add_inf L N
  simp only [sup_assoc, c.sup_eq_top, c.inf_eq_bot, sup_top_eq, rk_bot] at a b
  rw [exc]; linarith

variable [Complete Ω]

theorem exists_isCover (k : SubField Ω) (p : 0 < t) (s : S.Countable) (o : On S A) : ∃ L, IsCover k t A L ∧ On S L ∧ (t = 1 → L = ⊥) := by
  obtain rfl | n := eq_or_ne t 1
  · exact ⟨⊥, ⟨p, Class.bot _, fun {Z} _ => by simpa [rk_bot] using rk_le_rk_add_excess A Z⟩, Class.bot _, fun _ => rfl⟩
  have h := Hulls.supermodular (k := k) (N := ⊤) (f := fun Z => rk Z + t * exc A Z) (by fun_prop) (fun X Y => by
    have e := mul_le_mul_of_nonneg_left (excess_submodular₄ A X A Y) p.le
    rw [sup_idem, inf_idem] at e
    linarith [rk_sup_add_inf X Y]) fun X => add_nonneg (rk_nonneg X) (mul_nonneg p.le (exc_nonneg ..))
  refine ⟨_, ⟨p, h.least.mem.1, fun z => neg_le_neg_iff.1 (h.least.le ⟨z, le_top⟩)⟩, h.on_leastMax s fun g f X x => ⟨⟨k.perm_mem g x.1, le_top⟩, ?_⟩, (absurd · n)⟩
  conv_rhs => rw [← On.fixed o f]
  simp only [Emb.excess_hom_eq, Emb.rk_eq, le_refl]

variable (r : k.Rich) (b : old k B)
include r b

theorem exists_projection (s : S.Countable) (o : On Sᶜ B) (z : k Z) :
    ∃ Z', k Z' ∧ ∀ D, On S D → exc Z' D * rk B ≤ exc Z D ∧ exc D Z' * rk B ≤ exc (D ⊓ B) Z := by
  obtain ⟨V, v, ov, c⟩ := r.exists_isCompl_off b s o
  obtain ⟨M, m, om, c'⟩ := r.exists_isCompl_off (r.swaps_iff_le_exchangeable.1 r.swaps v) s ov
  obtain ⟨Z', z', -, e⟩ := exists_spectator r s m om (Class.sup _ z v)
  have rank {U} (c : IsCompl U V) : rk U = 1 - rk V := by
    simpa [c.sup_eq_top, c.inf_eq_bot, rk_bot, eq_sub_iff_add_eq] using (rk_sup_add_inf U V).symm
  have same {U D} (c : IsCompl U V) (u : On Sᶜ U) (d : On S D) : exc (D ⊓ U) (Z ⊔ V) = exc D (Z ⊔ V) := by
    have e := (On.indep_compl d u).inf_sup (On.indep_compl d ov)
    rw [c.sup_eq_top, inf_top_eq] at e
    conv_rhs => rw [e, exc, sup_assoc, sup_eq_right.2 (le_sup_of_le_right inf_le_right : D ⊓ V ≤ Z ⊔ V)]
    rfl
  have key {D} (d : On S D) : exc D Z' * rk B = exc D (Z ⊔ V) := by
    rw [← same c'.symm om d, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, rank c, ← rank c'.symm, sub_mul, inf_comm, e D d, (On.indep_compl d om).rk_inf]
    congr 2; ac_rfl
  refine ⟨Z', z', fun D d => ⟨le_trans (le_of_eq ?_) (excess_mono₃ le_rfl le_sup_left : exc Z (D ⊔ V) ≤ _), ?_⟩⟩
  · have x := key d; have y := key (Class.top _)
    simp only [exc, top_sup_eq, rk_top, Nat.card_unique, Nat.cast_one, (On.indep_compl d ov).rk_sup, rank c] at x y ⊢
    rw [sup_comm Z', sup_left_comm]; linarith
  · rw [key d, ← same c o d]; exact excess_mono₃ le_rfl le_sup_left

theorem IsCover.layer_le (h : IsCover k t A L) (le : L ≤ M) (m : k M) (z : k Z) (p : t ≤ u) (s : S.Countable) (oa : On S A) (ol : On S L)
    (om : On S M) (ob : On Sᶜ B) : rk B * (u * rawHull k u⁻¹ A ⊥ - exc M L) + exc (Z ⊓ M) L + u * exc (A ⊓ B ⊓ M ⊔ L) (Z ⊓ M ⊔ L) ≤
      rk Z + u * exc (A ⊓ B) Z := by
  have u0 := h.pos.trans_le p
  have lower : rk B * rk L ≤ rk (Z ⊓ M ⊓ L) + u * exc (A ⊓ B ⊓ M ⊓ L) (Z ⊓ M ⊓ L) := by
    obtain ⟨X, x, e⟩ := exists_projection r b s ob (k.inf (k.inf z m) h.mem)
    have a : rk L ≤ rk X + u * exc (A ⊓ L) X := by
      have i := mul_le_mul_of_nonneg_left (excess_triangle₄ A (A ⊓ L) X) h.pos.le
      rw [excess_self_inf₃] at i
      linarith [h.min x, mul_le_mul_of_nonneg_right p (exc_nonneg (A ⊓ L) X)]
    have e₁ := (e ⊥ (Class.bot _)).1
    rw [excess_bot₂, excess_bot₂] at e₁
    rw [inf_assoc (A ⊓ B), inf_eq_right.2 le, inf_right_comm A]
    linarith [mul_le_mul_of_nonneg_left a (rk_nonneg B), mul_le_mul_of_nonneg_left (e _ (Class.inf _ oa ol)).2 u0.le]
  have upper : rk B * (u * rawHull k u⁻¹ A ⊥ - rk M) ≤ exc Z M + u * exc (A ⊓ B ⊔ M) (Z ⊔ M) := by
    obtain ⟨X, x, e⟩ := exists_projection r b s ob (Class.sup _ z m)
    have e₁ := (e M om).1
    rw [show exc (Z ⊔ M) M = exc Z M by simp [exc]] at e₁
    have e₂ := (e A oa).2.trans (excess_mono₃ (le_sup_left (b := M)) le_rfl)
    linarith [mul_le_mul_of_nonneg_left (mul_rawHull_inv_le (A := A) u0 x) (rk_nonneg B), mul_le_mul_of_nonneg_left e₂ u0.le,
      mul_le_mul_of_nonneg_left (rk_le_rk_add_excess X M) (rk_nonneg B)]
  have s₁ := mul_le_mul_of_nonneg_left (excess_submodular₄ (A ⊓ B) Z M M) u0.le
  have s₂ := mul_le_mul_of_nonneg_left (excess_submodular₄ (A ⊓ B ⊓ M) (Z ⊓ M) L L) u0.le
  rw [excess_self₃] at s₁ s₂
  rw [excess_of_ge₂ le]
  linarith [excess_eq_rank_sub_rank_inf₂ Z M, excess_eq_rank_sub_rank_inf₂ (Z ⊓ M) L]

omit b in
theorem IsCover.imitates (h : IsCover k t A L) (h' : IsCover k ((1 + θ) * t) A M) (θ0 : 0 < θ) (θ1 : θ ≤ 1) (z : k Z) (n : k N) (c : IsCompl L N)
    (oa : On S A) (ol : On S L) (om : On S M) (on : On S N) (ob : On Sᶜ B) {δ : ℝ} (d : 3 * θ ≤ δ)
    (cost : exc (Z ⊓ M) L + t / θ * exc (A ⊓ B ⊓ M ⊔ L) (Z ⊓ M ⊔ L) < rk B * (exc M L + θ * t * (exc A L - exc A M))) :
    Imitates k δ t⁻¹ ((M ⊔ L) ⊓ N) ((A ⊓ M ⊔ L) ⊓ N) B ((Z ⊓ M ⊔ L) ⊓ N) := by
  have t0 := h.pos; have l := h.mem; have m := h'.mem
  have le := h.le h' (by nlinarith)
  have e : exc A L - exc A M = exc (A ⊓ M) L := by rw [sub_eq_iff_eq_add', ← excess_inf_eq_add₂, inf_eq_right.2 le]
  have tight : exc M L ≤ (1 + θ) * t * exc (A ⊓ M) L := by rw [excess_of_ge₂ le, ← e]; linarith [h'.min l]
  replace cost := cost.trans_le (show _ ≤ rk B * ((1 + 2 * θ) * t * exc (A ⊓ M) L) from mul_le_mul_of_nonneg_left (by rw [e]; linarith) (rk_nonneg B))
  have x := exc_nonneg (Z ⊓ M) L
  have y := mul_nonneg (div_pos t0 θ0).le (exc_nonneg (A ⊓ B ⊓ M ⊔ L) (Z ⊓ M ⊔ L))
  have pos : 0 < exc (A ⊓ M) L := (exc_nonneg ..).lt_of_ne fun e => by rw [← e] at cost; linarith
  refine ⟨by in_class, by in_class, by gcongr; exact inf_le_right, by rwa [rk_sup_inf_compl c], (inv_pos.2 t0).le, by sites, by sites,
    le_rawHull fun X x => ?_, ?_, ?_, ?_⟩
  · rw [excess_eq_rank_sub_rank_inf₂, excess_bot₂]
    generalize w : (A ⊓ M ⊔ L) ⊓ N ⊓ X = W
    have a := exc_sup_eq_sub_of_le (show W ≤ A ⊔ L from w ▸ inf_le_of_left_le (inf_le_of_left_le (sup_le_sup_right inf_le_left _))) L
    rw [excess_eq_rank_sub_rank_inf₂ W, show W ⊓ L = ⊥ from (c.disjoint.symm.mono_left (w ▸ inf_le_of_left_le inf_le_right)).eq_bot, rk_bot,
      show exc (A ⊔ L) L = exc A L by simp [exc]] at a
    have i : exc A (L ⊔ X) ≤ exc (A ⊔ L) (L ⊔ W) := excess_mono₃ le_sup_left (sup_le_sup_left (w ▸ inf_le_right) _)
    have : rk W ≤ t⁻¹ * rk X := (le_inv_mul_iff₀ t0).2 (by
      linarith [h.min (Class.sup _ l x), rk_sup_le L X, mul_le_mul_of_nonneg_left (i.trans_eq a) t0.le])
    linarith
  · rw [rk_sup_inf_compl c, rk_sup_inf_compl c, inv_mul_le_iff₀ t0]; linarith [mul_le_mul_of_nonneg_right (show θ ≤ δ by linarith) (mul_pos t0 pos).le]
  · rw [rk_sup_inf_compl c, inf_right_comm]
    refine (excess_inf_right_le ..).trans ((excess_mono₃ (c := A ⊓ B ⊓ M ⊔ L) ?_ le_rfl).trans (le_of_mul_le_mul_left ?_ (div_pos t0 θ0)))
    · rw [Indep.sup_inf (by sites) (by sites), inf_right_comm]; exact sup_le_sup_left inf_le_left _
    calc _ ≤ rk B * ((1 + 2 * θ) * t * exc (A ⊓ M) L) := by linarith
      _ ≤ 1 * ((1 + 2 * 1) * t * exc (A ⊓ M) L) := by gcongr; exact rk_le_one B
      _ = t / θ * (3 * θ * exc (A ⊓ M) L) := by field_simp; ring
      _ ≤ _ := by gcongr
  · rw [rk_sup_inf_compl c, rk_sup_inf_compl c, inv_mul_le_iff₀ t0]
    linarith [mul_le_mul_of_nonneg_right (show 2 * θ * rk B ≤ δ by nlinarith [rk_le_one B]) (mul_pos t0 pos).le]

theorem exists_imitates (c : ∀ g {X : Ω.Sub Unit}, C X → C (perm g X)) (kc : k.toClass ≤ C) (cb : C B) (none : NoEntropy k B) {δ : ℝ} (d : 0 < δ) :
    ∃ l N A B', C A ∧ Imitates k δ l N A B B' := by
  obtain z | b0 := (rk_nonneg B).eq_or_lt'
  · obtain rfl := rk_eq_zero.1 z
    exact ⟨1, ⊤, ⊤, ⊥, C.top, Class.top _, Class.bot _, le_rfl, by simp, zero_le_one, by simp, by simp,
      by simp [unnormalisedHull_of_le_one (Class.top _)], by simp [d.le], by simp [d.le], by simp [d.le]⟩
  obtain ⟨θ, θ0, θ1, θd⟩ : ∃ θ > 0, θ ≤ 1 ∧ 3 * θ ≤ δ := ⟨min 1 (δ / 3), by positivity, min_le_left .., by linarith [min_le_right 1 (δ / 3)]⟩
  obtain ⟨R, cr, ob⟩ := exists_on B
  choose A O S s dis oa _ e using fun m : ℕ => (sys B ⊥ ^ m).exists_off cr
  have mem m := of_sys_pow c cb C.bot (e m)
  simp only [fun m => (mem m).2.2.2 rfl] at e
  have rank m : rk (A m) = rk B ^ m := by simpa using congr(Sys.size $(e m))
  have a0 m : 0 < rk (A m) := rank m ▸ pow_pos b0 m
  choose! L cover ol one using fun m t (p : 0 < t) => exists_isCover k p (s m) (oa m)
  obtain ⟨m, t, t0, gain⟩ := exists_small_gain (h := fun m t => rawHull k t⁻¹ (A m) ⊥ / rk (A m)) (p := fun m t => exc (A m) (L m t) / rk (A m))
    θ0 θ1 ((one_le_inv₀ b0).2 (rk_le_one B)) (fun m t p => div_nonneg (unnormalisedHull_nonneg (inv_pos.2 p).le) (a0 m).le)
    (fun m t p => (div_le_one (a0 m)).2 (unnormalisedHull_le_rk (inv_pos.2 p).le))
    (fun m t p => by
      have := a0 m
      grw [rawHull_le (inv_pos.2 p).le (Class.top _), excess_eq_zero₂.2 le_top]; simp [rank, div_eq_mul_inv, mul_comm])
    (fun m t p u l => div_le_div_of_nonneg_right (unnormalisedHull_mono (inv_pos.2 (p.lt.trans_le l)).le (inv_anti₀ p l) le_rfl le_rfl) (a0 m).le)
    (fun q p => by simpa only [← e, Sys.hull_sys, excess_bot₂] using none.opposite p)
    (fun m => by simp only [one m 1 one_pos rfl, excess_bot₂, div_self (a0 m).ne'])
    fun m t p => div_le_div_of_nonneg_right (le_of_mul_le_mul_left (by simp [(cover m t p).eq]) p) (a0 m).le
  have t1 : 0 < (1 + θ) * t := by positivity
  have u0 := div_pos t0 θ0
  have ob' := On.compl ob (dis m).symm
  obtain ⟨Z, z, -⟩ := exists_isCover k u0 ((s m).union cr) (Class.inf _ (On.inl (oa m)) (On.inr ob))
  have h := cover m t t0; have h' := cover m _ t1
  have off {X : Ω.Sub Unit} (o : On (S m) X) : On Rᶜ X := On.compl o (dis m)
  obtain ⟨N, n, on, co⟩ := r.exists_isCompl_off (r.swaps_iff_le_exchangeable.1 r.swaps h.mem) cr (off (ol m t t0))
  refine ⟨_, _, _, _, C.inf (C.sup (C.inf (mem m).1 (kc h'.mem)) (kc h.mem)) (kc n), h.imitates r h' θ0 θ1 z.mem n co (off (oa m))
    (off (ol m t t0)) (off (ol m _ t1)) on (by rwa [compl_compl]) θd ?_⟩
  have layer := h.layer_le r b (h.le h' (by nlinarith)) h'.mem z.mem (le_div_self t0.le θ0 θ1) (s m) (oa m) (ol m t t0) (ol m _ t1) ob'
  have next : rawHull k (t / θ)⁻¹ (A (m + 1)) ⊥ = rawHull k (t / θ)⁻¹ (A m ⊓ B) ⊥ := by
    rw [← Sys.raw_sys_eq_unnormalisedHull, e, pow_succ, ← e, sys_mul (oa m) (Class.bot _) ob' (Class.bot _), Sys.raw_sys_eq_unnormalisedHull, sup_idem]
  rw [← z.eq] at layer
  rw [next, rank (m + 1), pow_succ, ← rank] at gain
  have := a0 m
  have g : t / θ * rawHull k (t / θ)⁻¹ (A m ⊓ B) ⊥ - rk B * (t / θ * rawHull k (t / θ)⁻¹ (A m) ⊥) <
      rk B * (θ * t * (exc (A m) (L m t) - exc (A m) (L m ((1 + θ) * t)))) := by
    have g := mul_lt_mul_of_pos_left gain (show 0 < t / θ * (rk (A m) * rk B) by positivity)
    generalize rawHull k (t / θ)⁻¹ (A m ⊓ B) ⊥ = x, rawHull k (t / θ)⁻¹ (A m) ⊥ = y, L m ((1 + θ) * t) = M at g ⊢
    convert g using 1 <;> field_simp
  linarith

end SteinbergRankThree.Fractions

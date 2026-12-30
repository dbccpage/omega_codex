import Gln.GaussianModel.MaassForms.Variety.Order.Main
import Gln.GaussianModel.MaassForms.Variety.Cut.Subspaces

namespace Maass.Roofs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology
noncomputable section

section Term
variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {N A N' A' C Q : Ω.Sub Unit} {ε δ e : ℝ} {X Y : Sys Ω}

theorem exc_eq_add_exc_sup (l : C ≤ N) (A : Ω.Sub Unit) : exc N A = exc C A + exc N (C ⊔ A) := by
  simp only [exc, ← sup_assoc, sup_eq_left.2 l]; ring

theorem excess_inf_inf_left (N A B : Ω.Sub Unit) : exc (N ⊓ A) (N ⊓ B) = exc (N ⊓ A) B := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← inf_inf_distrib_left, inf_assoc]

theorem dist_kernels (N A B : Ω.Sub Unit) : dist (N ⊓ A) (N ⊓ B) = 2 * exc (N ⊓ A) B + exc N A - exc N B := by
  rw [dist_eq_two_mul_excess, excess_inf_inf_left, excess_eq_rank_sub_rank_inf₂ N, excess_eq_rank_sub_rank_inf₂ N]; ring

theorem excess_inf_eq_mul_rk₂ (n : Indep N Q) (a : Indep A Q) : exc (N ⊓ Q) A = exc N A * rk Q := Cut.excess_inf_of_indep n a

theorem sys_inf_const (n : Indep N Q) (a : Indep A Q) : sys (N ⊓ Q) A = sys N A * sys Q ⊥ := by rw [Cut.sys_mul (by sites), sup_bot_eq]

theorem incl_of_const (q : k Q) (r : 0 < rk Q) (n : Indep N Q) (a : Indep A Q) (l : N ⊓ Q ≤ N') (g : exc N' (N ⊓ Q ⊔ A') ≤ ε * exc N' A')
    (h : 2 * exc (N ⊓ Q ⊓ A) A' + exc N A * rk Q - exc N' A' + exc N' (N ⊓ Q ⊔ A') ≤ ε * exc N' A') : Sys.Incl k ε (sys N A) (sys N' A') := by
  refine ⟨Q, _, _, _, _, q, by rintro rfl; simp [rk_bot] at r, sys_inf_const n a, rfl, l, ?_, by simpa⟩
  rw [dist_kernels, Sys.rank_sys, excess_inf_eq_mul_rk₂ n a]
  linarith [exc_eq_add_exc_sup l A']

theorem incl_mono (h : Sys.Incl k ε X Y) (l : ε ≤ δ) : Sys.Incl k δ X Y := by
  obtain ⟨Q, N, A, N', A', a, b, c, d, e, f, g⟩ := h
  have := mul_le_mul_of_nonneg_right l Y.rank_nonneg
  exact ⟨Q, N, A, N', A', a, b, c, d, e, f.trans this, g.trans this⟩

structure Glues (k : SubField Ω) (ε : ℝ) (S : Sys Ω) (R : Fin 2 → Sys Ω) (N A C : Ω.Sub Unit) (p : Fin 2 → ℝ) : Prop where
  const : k C
  le : C ≤ N
  mix : (sys N A).IsMix k p R
  prob (a) : dist (p a) 2⁻¹ ≤ ε
  share : dist (exc C A / exc N A) 2⁻¹ ≤ ε
  sub : Sys.Incl k ε S (sys C A)
  quot (a) : Sys.Incl k ε (R a) (sys N (A ⊔ C))

theorem exists_around (h : Sys.Incl k ε X Y) : ∃ Q, k Q ∧ Q ≠ ⊥ ∧ ∀ P N A, sys N A = X * sys Q ⊥ * sys P ⊥ → ∃ M B, sys M B = Y * sys P ⊥ ∧ N ≤ M ∧
    dist (N ⊓ A) (N ⊓ B) ≤ ε * exc M B ∧ exc M (N ⊔ B) ≤ ε * exc M B := by
  obtain ⟨Q, N, A, M, B, q, z, e, rfl, l, d, g⟩ := h
  refine ⟨Q, q, z, fun P N₁ A₁ e' => ?_⟩
  obtain ⟨S, c, _, _, _, _⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and ((eventually_on M).and (eventually_on B))))
  obtain ⟨u, i⟩ := exists_on_compl c P
  rw [show sys P ⊥ = sys (perm u P) ⊥ by simpa using (sys_perm u P ⊥).symm] at e' ⊢
  generalize perm u P = P at *
  rw [← e, ← sys_inf_const (by sites) (by sites)] at e'
  obtain ⟨v, rfl, rfl⟩ := sys_eq_iff.1 e'.symm
  refine ⟨perm v (M ⊓ P), perm v B, by rw [sys_perm, sys_inf_const (by sites) (by sites)], (perm v).le_iff.2 (inf_le_inf_right _ l), ?_⟩
  simp only [← Hom.map_inf, ← Hom.map_sup, Emb.dist_eq, Emb.excess_hom_eq]
  have a := exc_eq_add_exc_sup (inf_le_inf_right P l) B
  rw [excess_inf_eq_mul_rk₂ (N := M) (A := B) (by sites) (by sites)] at a ⊢
  rw [excess_inf_eq_mul_rk₂ (N := N) (A := B) (by sites) (by sites), exc_eq_add_exc_sup l B] at a
  rw [Sys.rank_sys] at d g
  refine ⟨?_, by nlinarith [rk_nonneg P]⟩
  rw [dist_kernels] at d ⊢
  rw [inf_right_comm, excess_inf_eq_mul_rk₂ (by sites) (by sites), excess_inf_eq_mul_rk₂ (Q := P) (by sites) (by sites), excess_inf_eq_mul_rk₂ (Q := P) (by sites) (by sites)]
  nlinarith [rk_nonneg P]

variable [Complete Ω]

theorem exists_halves (h : k.Rich) {S : Set Site} (c : S.Countable) : ∃ (P : Partition Ω (Fin 2)) (D : Ω.Sub Unit), (∀ a, rk (P a) = 2⁻¹) ∧
    P.In k.toClass ∧ P.In (On Sᶜ) ∧ rk D = 2⁻¹ ∧ k D ∧ On Sᶜ D ∧ ∀ a, P a ⊔ D = ⊤ := by
  obtain ⟨P, r, m, o⟩ := h.packings.exists_uniform (Fin 2) c
  simp only [Fintype.card_fin, Nat.cast_ofNat] at r
  obtain ⟨D, d, i⟩ := h.exists_common_compl (Y := P) (fun a => h.swaps_iff_le_exchangeable.1 h.swaps (m a)) (by simp [r])
  obtain ⟨g, f, o'⟩ := exists_perm_off_family c o fun _ : Unit => D
  refine ⟨P, perm g D, r, m, o, ?_, k.perm_mem g d, o' (), fun a => by rw [← f a, ← Hom.map_sup, (i a).sup_eq_top]; simp⟩
  have := rk_sup_add_inf (P 0) D
  simp [(i 0).sup_eq_top, (i 0).inf_eq_bot, r, rk_bot] at this ⊢
  linarith

theorem exists_glues (h : k.Rich) {M B : Fin 2 → Ω.Sub Unit} (n : k N) (s : 0 < exc N A) (e0 : 0 < ε) (e1 : ε ≤ 1) (l : ∀ a, N ≤ M a)
    (d : ∀ a, dist (N ⊓ A) (N ⊓ B a) ≤ ε / 40 * exc (M a) (B a)) (g : ∀ a, exc (M a) (N ⊔ B a) ≤ ε / 40 * exc (M a) (B a)) :
    ∃ N' A' C p, Glues k ε (sys N A) (fun a => sys (M a) (B a)) N' A' C p := by
  obtain ⟨S, c, on, oa, om, ob⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and
    ((eventually_all.2 fun a => eventually_on (M a)).and (eventually_all.2 fun a => eventually_on (B a)))))
  obtain ⟨P, D, r, kp, op, rd, kd, od, top⟩ := exists_halves h c
  have off {Z : Ω.Sub Unit} (z : On S Z) := op.off_compl z
  obtain ⟨e, he⟩ : ∃ e, e = ε * exc N A / 20 := ⟨_, rfl⟩
  have es : 0 ≤ e ∧ 20 * e ≤ exc N A := by constructor <;> nlinarith
  have near (a) : exc (N ⊓ A) (B a) ≤ e ∧ exc (M a) (N ⊔ B a) ≤ e ∧ exc N (B a) ≤ exc N A + e ∧ exc N A ≤ exc N (B a) + e := by
    have x := abs_le.1 (abs_rk_sub_le (N ⊓ A) (N ⊓ B a))
    have y := exc_eq_add_exc_sup (l a) (B a)
    have z := excess_inf_inf_left N A (B a) ▸ excess_le_dist₂ (N ⊓ A) (N ⊓ B a)
    have u := excess_eq_rank_sub_rank_inf₂ N A
    have v := excess_eq_rank_sub_rank_inf₂ N (B a)
    have : exc (M a) (B a) ≤ 2 * exc N A := by nlinarith [d a, g a, x.1, x.2, exc_nonneg (M a) (B a)]
    have : ε / 40 * exc (M a) (B a) ≤ e := by nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [d a, g a, x.1, x.2]
  have rank (a) : exc N A - e ≤ exc (M a) (B a) ∧ exc (M a) (B a) ≤ exc N A + 2 * e := by
    obtain ⟨-, x, y, z⟩ := near a
    constructor <;> linarith [exc_eq_add_exc_sup (l a) (B a), exc_nonneg (M a) (N ⊔ B a)]
  have whole := P.excess_mix₂ (fun a => off (om a)) fun a => off (ob a)
  have lo : exc N A - e ≤ exc (P.mix M) (P.mix B) := whole ▸ P.le_mean fun a _ => (rank a).1
  have hi : exc (P.mix M) (P.mix B) ≤ exc N A + 2 * e := whole ▸ P.mean_le fun a _ => (rank a).2
  have le : N ⊓ D ≤ P.mix M := inf_le_left.trans ((P.le_mix_iff (off on) fun a => off (om a)).2 fun a _ => l a)
  have span (a) : N ⊓ P a ⊔ N ⊓ D = N := by rw [← (off on a).inf_sup (On.indep_compl on od), top, inf_top_eq]
  have ker : exc (N ⊓ D ⊓ A) (P.mix B) ≤ e := (excess_mono₃ (inf_le_inf_right A inf_le_left) le_rfl).trans
    ((P.excess_mix_right (off (Class.inf _ on oa)) fun a => off (ob a)).trans_le (P.mean_le fun a _ => (near a).1))
  have gen (a) : exc (P.mix M) (M a ⊓ P a ⊔ (P.mix B ⊔ N ⊓ D)) ≤ e := by
    refine (excess_mono₃ le_rfl ?_).trans (P.excess_mix_le (fun a => off (om a)) (fun a => off (Class.sup _ on (ob a))) fun a => (near a).2.1)
    rw [P.mix_sup (fun _ => off on) fun a => off (ob a), P.mix_const (off on)]
    exact sup_le ((span a).ge.trans (sup_le_sup (inf_le_inf_right _ (l a)) le_sup_right)) (le_sup_of_le_right le_sup_left)
  have half := excess_inf_eq_mul_rk₂ (On.indep_compl on od) (On.indep_compl oa od)
  have up : exc (N ⊓ D) (P.mix B) ≤ exc N A / 2 + e := by
    have := excess_triangle₄ (N ⊓ D) (N ⊓ D ⊓ A) (P.mix B)
    rw [show exc (N ⊓ D) (N ⊓ D ⊓ A) = exc (N ⊓ D) A by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← inf_assoc (N ⊓ D), inf_idem], half, rd] at this
    linarith
  have down : exc N A / 2 - e ≤ exc (N ⊓ D) (P.mix B) := by
    have x := excess_sup_le₂ (N ⊓ P 0) (N ⊓ D) (P.mix B)
    have y : exc (N ⊓ P 0) (P.mix B) = exc (N ⊓ P 0) (B 0) := by simp only [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_comm (P 0), P.mix_inf_event_unit]
    rw [span, y, excess_inf_eq_mul_rk₂ (off on 0) (off (ob 0) 0), P.excess_mix_right (off on) fun a => off (ob a), Fin.sum_univ_two, r, r] at x
    linarith [(near 1).2.2.2]
  have quo := exc_eq_add_exc_sup le (P.mix B)
  rw [sup_comm] at quo
  have pos : 0 < exc (P.mix M) (P.mix B) := by linarith
  have big {x} (h : exc N A / 4 ≤ x) : 5 * e ≤ ε * x := by nlinarith
  have ratio {x} (a : exc N A / 2 - e ≤ x) (b : x ≤ exc N A / 2 + e) : dist (x / exc (P.mix M) (P.mix B)) 2⁻¹ ≤ ε := by
    have := big (x := exc (P.mix M) (P.mix B)) (by linarith)
    rw [Real.dist_eq, abs_sub_le_iff, sub_le_iff_le_add, sub_le_comm, div_le_iff₀ pos, le_div_iff₀ pos]
    constructor <;> linarith
  refine ⟨P.mix M, P.mix B, N ⊓ D, fun a => exc (M a) (B a) / 2 / exc (P.mix M) (P.mix B), k.inf n kd, le,
    ⟨P, M, B, kp, rfl, fun a => ⟨off (om a), off (ob a), rfl, by simp only [r, Sys.rank_sys]; field_simp⟩⟩,
    fun a => ratio (by linarith [(rank a).1]) (by linarith [(rank a).2]), ratio down up, ?_, fun a => ?_⟩
  · have := big (x := exc (N ⊓ D) (P.mix B)) (by linarith)
    have z : exc (N ⊓ D) (N ⊓ D ⊔ P.mix B) = 0 := excess_eq_zero₂.2 le_sup_left
    exact incl_of_const kd (by simp [rd]) (On.indep_compl on od) (On.indep_compl oa od) le_rfl (by linarith) (by rw [rd]; linarith)
  · have := big (x := exc (P.mix M) (P.mix B ⊔ N ⊓ D)) (by linarith)
    have sub (X : Fin 2 → Ω.Sub Unit) : X a ⊓ P a ≤ P.mix X := P.mix_inf_event_unit X a ▸ inf_le_left
    have z : exc (M a ⊓ P a ⊓ B a) (P.mix B ⊔ N ⊓ D) = 0 :=
      excess_eq_zero₂.2 (le_sup_of_le_left (le_trans (le_inf inf_le_right (inf_le_left.trans inf_le_right)) (sub B)))
    exact incl_of_const (kp a) (by simp [r]) (off (om a) a) (off (ob a) a) (sub M) (by linarith [gen a]) (by rw [r]; linarith [gen a, (rank a).2])

theorem exists_glues_of_incl (h : k.Rich) {F} {R R' : Sys Ω} (o : X.Over k F) (e0 : 0 < ε) (e1 : ε ≤ 1) (i : Sys.Incl k (ε / 40) X R)
    (i' : Sys.Incl k (ε / 40) X R') : ∃ Q Q' N A C p, (sys Q ⊥).Over k F ∧ (sys Q' ⊥).Over k F ∧
      Glues k ε (X * sys Q ⊥ * sys Q' ⊥) ![R * sys Q' ⊥, R' * sys Q ⊥] N A C p := by
  have const {Q : Ω.Sub Unit} (q : k Q) (z : Q ≠ ⊥) : (sys Q ⊥).Over k F :=
    Sys.over_sys.2 ⟨q, Class.bot _, by simpa [rk_bot] using rk_strictMono z.bot_lt⟩
  obtain ⟨Q, q, z, i⟩ := exists_around i
  obtain ⟨Q', q', z', i'⟩ := exists_around i'
  obtain ⟨N, A, e⟩ := (X * sys Q ⊥ * sys Q' ⊥).exists_rep
  obtain ⟨M, B, m, l, d, g⟩ := i Q' N A e
  obtain ⟨M', B', m', l', d', g'⟩ := i' Q N A (e.trans (mul_right_comm ..))
  have o := Sys.over_sys.1 (e ▸ (o.mul (const q z)).mul (const q' z'))
  obtain ⟨N', A', C, p, x⟩ := exists_glues h (M := ![M, M']) (B := ![B, B']) o.1 o.2.2 e0 e1 (Fin.forall_fin_two.2 ⟨l, l'⟩)
    (Fin.forall_fin_two.2 ⟨d, d'⟩) (Fin.forall_fin_two.2 ⟨g, g'⟩)
  refine ⟨Q, Q', N', A', C, p, const q z, const q' z', ?_⟩
  rw [← e, ← m, ← m']
  convert x using 1
  ext a : 1; fin_cases a <;> rfl

end Term

open Varieties
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι} {X R R' : ∀ n, Sys (Ω n)}

theorem rational_const {Q : ∀ n, (Ω n).Sub Unit} (o : 𝓕.Over fun n => sys (Q n) ⊥) :
    𝓕.Rational (fun n => sys (Q n) ⊥) ∧ 𝓕.cls (fun n => sys (Q n) ⊥) = 0 :=
  ((rational_iff_moves (a := 0) o).2 fun i ε e => .of_forall fun n => have := 𝓕.unit_pos n; have := rk_nonneg (Q n)
    ⟨⊥, by simp, by simp; positivity, by simp; positivity⟩).imp_right fun h => cls_eq_zero fun i => (h i).antisymm (deg_nonneg ..)

theorem exists_pushout (h : 𝓕.Incl X R) (h' : 𝓕.Incl X R') (x : 𝓕.Over X) (r : 𝓕.Rational R) (r' : 𝓕.Rational R') :
    ∃ P, 𝓕.Rational P ∧ 𝓕.Incl R P ∧ 𝓕.Incl R' P ∧ 𝓕.cls P + 𝓕.cls X ≤ 𝓕.cls R + 𝓕.cls R' := by
  obtain ⟨ε, -, t, g⟩ := exists_slow_pos (l := (𝓕.𝒰 : Filter I)) (p := fun ε n => ε ≤ 1 → ∃ Q Q' N A C p,
      (sys Q ⊥).Over (𝓕.const n) (𝓕.field n) ∧ (sys Q' ⊥).Over (𝓕.const n) (𝓕.field n) ∧
        Glues (𝓕.const n) ε (X n * sys Q ⊥ * sys Q' ⊥) ![R n * sys Q' ⊥, R' n * sys Q ⊥] N A C p) fun ε e => by
    filter_upwards [x, h (ε / 40) (by positivity), h' (ε / 40) (by positivity)] with n x i i' l using exists_glues_of_incl (𝓕.term n).rich x e l i i'
  replace g := (t.eventually_le_const one_pos).mp g
  simp only [Filter.skolem] at g
  obtain ⟨Q, Q', N, A, C, p, g⟩ := g
  obtain ⟨q, q', g⟩ := (eventually_and.1 g).imp_right eventually_and.1
  have lim {f : I → ℝ} (h : ∀ᶠ n in 𝓕.𝒰, dist (f n) 2⁻¹ ≤ ε n) : Tendsto f 𝓕.𝒰 (𝓝 2⁻¹) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) h t)
  obtain ⟨c, z⟩ := rational_const q
  obtain ⟨c', z'⟩ := rational_const q'
  let Y := ![R * fun n => sys (Q' n) ⊥, R' * fun n => sys (Q n) ⊥]
  have y : ∀ j, 𝓕.Rational (Y j) := Fin.forall_fin_two.2 ⟨r.mul c', r'.mul c⟩
  have mix : ∀ᶠ n in 𝓕.𝒰, (sys (N n) (A n)).IsMix (𝓕.const n) (p n) (Y · n) := g.mono fun n g => by
    convert g.mix using 1; ext a : 1; fin_cases a <;> rfl
  have prob : Tendsto p 𝓕.𝒰 (𝓝 fun _ => 2⁻¹) := tendsto_pi_nhds.2 fun a => lim (g.mono fun _ g => g.prob a)
  have m := (Rational.mix y mix prob).1
  have share := lim (g.mono fun _ g => g.share)
  have sub : ∀ᶠ n in 𝓕.𝒰, 𝓕.const n (C n) ∧ C n ≤ N n := g.mono fun _ g => ⟨g.const, g.le⟩
  obtain ⟨a, b, -⟩ := m.pieces sub share
  replace a := a (by norm_num)
  replace b := b (by norm_num)
  have incl {X Y : ∀ n, Sys (Ω n)} (h : ∀ᶠ n in 𝓕.𝒰, Sys.Incl (𝓕.const n) (ε n) (X n) (Y n)) : 𝓕.Incl X Y := fun δ d => by
    filter_upwards [h, t.eventually_le_const d] with n using incl_mono
  refine ⟨_, b, (incl_mul r.over c'.over).trans (incl (g.mono fun _ g => g.quot 0)) r.over (y 0).over b.over,
    (incl_mul r'.over c.over).trans (incl (g.mono fun _ g => g.quot 1)) r'.over (y 1).over b.over, ?_⟩
  have u := cls_pieces m sub share
  have x' := h.rational x r
  have v := (incl (X := X * (fun n => sys (Q n) ⊥) * fun n => sys (Q' n) ⊥) (g.mono fun _ g => g.sub)).cls_le ((x.mul q).mul q') a
  rw [cls_mul (x'.mul c) c', cls_mul x' c, z, z', add_zero, add_zero] at v
  rw [cls_mix y mix prob, Fin.sum_univ_two, show 𝓕.cls (Y 0) = _ from cls_mul r c', show 𝓕.cls (Y 1) = _ from cls_mul r' c, z, z'] at u
  grw [v]
  convert smul_le_smul_of_nonneg_left u (zero_le_two (α := ℝ)) using 1 <;> module

end
end Maass.Roofs

import Gln.GaussianModel.SteinbergForms.Legs.ReciprocityLaw.WeilGroupConjugates
import Gln.GaussianModel.SteinbergForms.Theta.KernelFormula
import Gln.GaussianModel.MaassForms.RichFields.MixtureHeight

noncomputable section
namespace SteinbergForms.Legs
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Motives Maass Filter Topology Lin.Sub Finset
open SteinbergForms.Theta (Config Pattern Family)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {α A : Type} [Fintype α] {S : Set Site} {ε δ H : ℝ}

theorem excess_inf_sup_le_of_indep₂ {K X B : L.Sub Unit} (x : Indep K X) (b : Indep K B) : exc (X ⊓ (K ⊔ B)) B ≤ rk K * exc X B := by
  have f := Theta.excess_sup_of_indep₄ x b
  have := rk_sup_add_inf (X ⊔ B) (K ⊔ B)
  rw [exc, show K ⊔ X ⊔ (K ⊔ B) = X ⊔ B ⊔ (K ⊔ B) by order, sub_mul, one_mul] at f
  grw [excess_mono₃ (inf_le_inf_right _ (le_sup_left (b := B))) le_rfl, excess_of_ge₂ (by simp)]
  linarith [show exc X B = rk (X ⊔ B) - rk B from rfl]

theorem exists_between_height_le_excess_le {c : Config L (Option α)} {Y : α → L.Sub Unit} {A B : L.Sub Unit} (y : ∀ a, Neutral (Y a)) (h : ∀ a, Bdl (c.ker a) ∧ ht (c.ker a) ≤ H)
    (s : S.Countable) (o : ∀ a, On Sᶜ (Y a)) (lo : c.countIn Y ⊥ + c.mass * rk A ≤ c.countIn Y A + δ) (hi : c.countIn Y ⊤ ≤ c.countIn Y B + δ) (m : ℕ) :
    ∃ X, Bdl X ∧ On Sᶜ X ∧ ht X ≤ m * ((Fintype.card α + 1) * H) ∧ exc A X ≤ m * δ ∧ exc X B ≤ (1 - c.mass) ^ m + m * δ := by
  induction m with
  | zero => exact ⟨⊤, by simpa [Degrees.ht_top, excess_eq_zero₂.2 (le_top (a := A))] using (excess_le_rk₂ ⊤ B).trans (rk_le_one _)⟩
  | succ m ih =>
    obtain ⟨X, b, x, l, h₁, h₂⟩ := ih
    obtain ⟨T, t, k⟩ := HasLim.exists_on (Sum.elim Y ![A, B, X])
    obtain ⟨g, d⟩ := c.exists_disjoint (s.union t)
    rw [Set.disjoint_union_right] at d
    replace k j := On.mono (k j) d.2.subset_compl_left
    have off : (c.move g).Off Y := fun a => k (.inl a)
    have leaf a : Motives.Tracks H ((c.move g).ker a) _ := (Motives.Tracks.leaf (Invariant.bdl_perm g (h a).1)).le ((Invariant.ht_perm g (h a).1).trans_le (h a).2)
    have tr := (Motives.Tracks.finsetInf (s := univ) fun a _ => (leaf (some a)).sup ((Motives.Tracks.leaf (y a).1).le (y a).2.le)).sup (leaf none)
    rw [show univ.inf (fun a => (c.move g).ker (some a) ⊔ Y a) ⊔ _ = (c.move g).jets Y by congr 1; ext; simp] at tr
    replace tr := ((Motives.Tracks.leaf b).le l).inf tr
    refine ⟨_, tr.bdl, Class.inf _ x (On.mono ((c.move g).on_jets o) (Set.union_subset d.1.subset_compl_right le_rfl)), ?_, ?_, ?_⟩
    · have := tr.sharp.nonneg; simp at this ⊢; linarith
    · have := off.countIn_add (Z := A) (k (.inr 0))
      simp only [Config.countIn_move, Config.mass_move] at this
      grw [excess_inf_le₂]; push_cast; linarith
    have e := off.countIn_top_sub (Z := B) (k (.inr 1))
    have i j := Config.Off.indep (c := c.move g) k none (.inr j)
    have f := excess_inf_sup_le_of_indep₂ (X := X) (B := B) (i 2) (i 1)
    rw [← sub_sub_cancel 1 (rk _), ← Config.mass, Config.mass_move] at f; rw [Config.countIn_move] at e
    generalize (c.move g).ker none = K at e f; generalize (c.move g).jets Y = J at e
    have p := exc_nonneg J (K ⊔ B)
    have := c.mass_le_one; have q := mul_nonneg c.mass_nonneg (mul_nonneg m.cast_nonneg (by linarith : 0 ≤ δ))
    grw [excess_triangle₄ _ (X ⊓ (K ⊔ B)), excess_inf_inf, excess_self₃, pow_succ]
    push_cast; nlinarith

variable {p : Pattern L A} {B B' : Type*} {x : B → Family L A} {x' : B' → Family L A} {size : B → ℝ} {R : B → B' → Prime → ℝ → Prop} {d : ℕ} {c : ℝ}

theorem abs_mass_sub_le_of_below {c c' : Config L (Option α)} (h : c'.Below c δ) (k : c.Below c' δ) : |c'.mass - c.mass| ≤ δ ∧ ∀ Y Z, |c'.countIn Y Z - c.countIn Y Z| ≤ δ := by
  refine ⟨?_, fun Y Z => abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 (h _), sub_le_iff_le_add'.2 (k _)⟩⟩
  rw [Config.mass, Config.mass, Config.rk_ker, Config.rk_ker, sub_sub_sub_cancel_left]
  exact abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 (k.comap _ _), sub_le_iff_le_add'.2 (h.comap _ _)⟩

theorem near_fills {c c' : Config L (Option α)} (h : c'.Below c δ) (k : c.Below c' δ) {Y Z} (f : c.Fills Y Z) :
    c'.countIn Y ⊥ + c'.mass * rk Z ≤ c'.countIn Y Z + 3 * δ := by
  obtain ⟨a, b⟩ := abs_mass_sub_le_of_below h k
  simp only [abs_le] at a b
  nlinarith [b Y Z, b Y ⊥, rk_nonneg Z, rk_le_one Z, show _ = _ from f]

variable (W x x' size R) in
def AllReduce : Prop := ∀ {α : Type} [Finite α] {w} (a : α → A × ℝ), 0 < w → Reduces W (fun b => (x b w).comap a) (fun b => (x' b w).comap a) size R

theorem AllReduce.exists_models (r : AllReduce W x x' size R) (z : ∀ b, 0 ≤ size b) (o : ∀ a b P s, R a b P s → 0 < s) (p : Pattern L A) (n : ℕ) [NeZero n] (ν)
    (e : 0 < δ) : ∃ C, ∃ h > 0, ∀ b (k : Fin n), ∃ I : Model L _, I.config.Below (p.config (x b) (p.param k) ν) δ ∧ (p.config (x b) (p.param k) ν).Below I.config δ ∧
      I.HeightLe (C * size b) ∧ ∀ b' P s, R b b' P s → C ≤ P.p → Specialises W P (h * s * Real.log P.p) (p.config (x' b') (p.param k) ν) I δ := by
  choose C η pos I lo hi ht spec using fun k : Fin n =>
    r (fun a : Option _ => a.elim (p.probe, ν) fun a => (p.site a, p.order a - p.param k)) (add_pos p.degree_pos (p.param_pos k)) δ e
  obtain ⟨K, large⟩ := (eventually_all.2 fun b => eventually_ge_atTop (C b)).exists
  obtain ⟨h, small, q⟩ := ((eventually_all.2 fun b => (eventually_le_nhds (pos b)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  exact ⟨K, h, q, fun b k => ⟨I k b, lo k b, hi k b, (ht k b).mono (mul_le_mul_of_nonneg_right (large k) (z b)), fun b' P s r l =>
    (spec k b b' P s r ((large k).trans l)).imp fun _ => .imp_right fun c a => (c a).mono q (small k) (o _ _ _ _ r)⟩⟩

variable (r : AllReduce W x x' size R) (z : ∀ b, 0 ≤ size b) (o : ∀ a b P s, R a b P s → 0 < s) (N : p.In Neutral) (c0 : 0 < c) (reg : ∀ b, p.Regular (x b) d c)
include r z o N c0 reg

theorem AllReduce.exists_dist_le_and_height_le (e : 0 < ε) : ∃ C, ∀ b, ∃ X, Bdl X ∧ dist X (p.value (x b)) ≤ ε ∧ ht X ≤ C * size b := by
  obtain ⟨n, _, m, ν, v, l⟩ := p.exists_precise d c0 e
  obtain ⟨δ, l, q : 0 < δ⟩ := ((((by fun_prop : Continuous fun δ => 4 / n + 3 * ((1 - p.leastMass d c ν + δ) ^ m + m * (3 * δ))).tendsto' 0 _ (by simp)).eventually_lt_const
    l).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0)) |>.and self_mem_nhdsWithin).exists
  obtain ⟨C, _, -, h⟩ := r.exists_models z o p n ν q
  refine ⟨n * m * (p.n + 1) * C, fun b => ?_⟩
  choose I lo hi low _ using h b
  obtain ⟨S, T, -, t, apart, marks, label⟩ := p.apart
  choose X bdl off low lo' hi' using fun k => exists_between_height_le_excess_le (c := (I k).config) (B := p.step (x b) (p.slack * ((k + 2) / n))) N.mark
    (fun a => have := ((Motives.Tracks.leaf (low k a).1).le (low k a).2).comap .inl; ⟨this.bdl, sub_nonneg.1 this.sharp.nonneg⟩) t
    (fun a => On.mono (marks a) apart.subset_compl_right) (near_fills (lo k) (hi k) ((reg b).fills_slot v k)) (by
      have := fun Z => abs_le.1 ((abs_mass_sub_le_of_below (lo k) (hi k)).2 p.mark Z)
      linarith [this ⊤, this (p.step (x b) (p.slack * ((k + 2) / n))), Config.span_le.1 ((reg b).span_slot v k)]) m
  have tr := Motives.Tracks.finsetSup (s := univ) fun k _ => ((Motives.Tracks.leaf (bdl k)).le (low k)).inf
    (have : Neutral ((p.slots n k).pow Unit) := Neutral.pow (N.label _); (Motives.Tracks.leaf this.1).le this.2.le)
  have mass k : 1 - (I k).config.mass ≤ 1 - p.leastMass d c ν + δ := by linarith [abs_le.1 (abs_mass_sub_le_of_below (lo k) (hi k)).1, (reg b).leastMass_le v k]
  have pos k := sub_nonneg.2 (I k).config.mass_le_one
  refine ⟨(p.slots n).mix X, tr.bdl, (p.dist_mix_of_steps (fun k V => (On.indep_compl (label V) (off k)).symm) (fun k => by have := pos k; grw [hi', mass]) fun k => ?_).trans l.le,
    (sub_nonneg.1 tr.sharp.nonneg).trans (by simp [mul_assoc])⟩
  linarith [rk_le_rk_add_excess (p.step (x b) (p.slack * (k / n))) (X k), lo' k, pow_nonneg ((pos k).trans (mass k)) m]

variable [Sheaves L] [Places L]

omit r z o N c0 reg in
theorem excess_reduction_mix_le_sum {Q : Maass.Partition L α} (q : Q.In Neutral) {X Y : α → L.Sub Unit} (x : ∀ k, Q.Off (X k)) (y : ∀ k, Q.Off (Y k)) (v a) :
    exc (redAt v a (Q.mix X)) (redAt v a (Q.mix Y)) ≤ ∑ k, exc (redAt v a (X k)) (redAt v a (Y k)) := by
  have key {X : α → L.Sub Unit} (x : ∀ k, Q.Off (X k)) : redAt v a (Q.mix X) = univ.sup fun k => redAt v a (X k) ⊓ redAt v a (Q k) := by
    simp only [Maass.Partition.mix, pow_unit]
    induction (univ : Finset α) using Finset.cons_induction with
    | empty => simp
    | cons j s n ih =>
      have d : Disjoint (Q j) (s.sup Q) := by
        classical
        have a := rk_sup_add_inf (Q j) ((univ.erase j).sup Q)
        have b := apply_sup_le_sum (f := rk) (s := fun k => Q k) rk_bot (rk_sup_le ..) (univ.erase j)
        rw [← sup_insert, insert_erase (mem_univ j), Q.sup_eq] at a
        rw [sum_erase_eq_sub (mem_univ j), Q.sum_rk] at b
        exact (disjoint_iff.2 (rk_eq_zero.1 (le_antisymm (by simp at a; linarith) (rk_nonneg _)))).mono_right (sup_mono (subset_erase.2 ⟨subset_univ s, n⟩))
      rw [sup_cons, sup_cons, ← ih, ← redAt_inf_indep (x j j), redAt_sup_iff]
      refine ((redAt v a).inf_le ..).antisymm ((inf_le_inf ((redAt v a).mono inf_le_right) ((redAt v a).mono (sup_mono_fun fun _ _ => inf_le_right))).trans ?_)
      rw [← redAt_inf (q j) (Class.finsetSup _ fun k _ => q k), d.eq_bot]; simp
  rw [key x, key y]
  induction (univ : Finset α) using Finset.cons_induction with
  | empty => simp
  | cons j s _ ih => grw [sup_cons, sup_cons, sum_cons, excess_sup_sup, ih, excess_inf_right_le]

theorem AllReduce.congruent (G : RayClassTheory.Ground W) (e : 0 < ε) : ∃ n : ℕ, ∃ δ > 0, ∃ C, ∃ h > 0, ∀ b, ∃ f, HasTotalLengthLeCost (C * size b) f ∧ ∀ b' P s, R b b' P s → C ≤ P.p →
    p.Regular (x' b') d c → (∀ k : Fin n, (p.config (x b) (p.param k) 0).countIn p.mark ⊤ ≤ (p.config (x' b') (p.param k) 0).countIn p.mark ⊤ + δ) →
      ∀ v, P.Selects G v → let a := h * s * Real.log P.p * order (G.Θ.primes.div v.1) v.2
        exc (redAt v.2 a (p.value (x b))) (redAt v.2 a (p.value (x' b'))) ≤ ε + f v.2 a := by
  obtain ⟨n, l, _⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)).eventually_le_const (by positivity : 0 < ε / 3)).and
    ((eventually_ne_atTop 0).mono fun _ => NeZero.mk)).exists
  have n0 : (0 : ℝ) < n := mod_cast NeZero.pos n
  obtain ⟨ν, v⟩ := exists_between (mul_pos c0 (div_pos p.slack_pos n0))
  obtain ⟨μ, q, least⟩ := exists_between (p.leastMass_pos (d := d) c0 v.1)
  obtain ⟨δ, pos, small⟩ := exists_between (lt_min (sub_pos.2 least) (by positivity : 0 < ε / 3 / n * μ / 6))
  rw [lt_min_iff] at small
  obtain ⟨C, h, h0, ex⟩ := r.exists_models z o p n ν pos
  obtain ⟨S, s, on⟩ := p.exists_on
  refine ⟨n, δ, pos, max C (n * μ⁻¹ * (4 * p.n + 2) * C), h, h0, fun b => ?_⟩
  choose I lo hi low spec using ex b
  choose f cost le using fun k => Model.exists_error_term_countIn_le (low k) N.mark s on.mark
  refine ⟨_, (HasTotalLengthLeCost.sum (s := univ) fun k _ => (cost k).const_mul (inv_pos.2 q).le).le
    (le_trans (by simp [mul_assoc]) (mul_le_mul_of_nonneg_right (le_max_right ..) (z b))), fun b' P t rel large reg' count y sel => ?_⟩
  intro a
  let X (k : Fin n) := p.step (x b) (p.slack * (k / n))
  let Y (k : Fin n) := p.step (x' b') (p.slack * ((k + 2) / n))
  have key k : exc (redAt y.2 a (X k)) (redAt y.2 a (Y k)) ≤ ε / 3 / n + μ⁻¹ * f k y.2 a := by
    obtain ⟨J, below, g⟩ := (spec k b' P t rel ((le_max_left ..).trans large)).exists_agrees sel (mul_pos (mul_pos h0 (o _ _ _ _ rel)) (log_prime_pos _)) le_rfl
    have h₁ := le k (a := a) (A := X k) (B := Y k) g (Pattern.on_step _ on.mark _) (Pattern.on_step _ on.mark _)
    have h₂ : Config.countIn _ p.mark (Y k) ≤ J.config.countIn p.mark (Y k) + δ := below _
    have h₃ : (p.config (x b) (p.param k) ν).countIn p.mark ⊤ ≤ (p.config (x' b') (p.param k) ν).countIn p.mark ⊤ + δ := by
      have := count k; simp only [Config.countIn_top] at this ⊢; exact this
    have h₄ := mul_le_mul_of_nonneg_right (by linarith [abs_le.1 (abs_mass_sub_le_of_below (lo k) (hi k)).1, (reg b).leastMass_le v k] : μ ≤ (I k).config.mass)
      (exc_nonneg (redAt y.2 a (X k)) (redAt y.2 a (Y k)))
    refine le_of_mul_le_mul_left ?_ q
    rw [mul_add, mul_inv_cancel_left₀ q.ne']
    linarith [near_fills (lo k) (hi k) ((reg b).fills_slot v k), Config.span_le.1 (reg'.span_slot v k), abs_le.1 ((abs_mass_sub_le_of_below (lo k) (hi k)).2 p.mark ⊤)]
  have mono x (k : Fin n) : p.step x (p.slack * (k / n)) ≤ p.step x (p.slack * ((k + 2) / n)) := p.stack_mono x (by gcongr; simp)
  have h₁ := (excess_reduction_mix_le_sum (Q := p.slots n) (X := X) (Y := Y) (fun _ => N.label _) (fun _ _ => p.off_step _ _ _) (fun _ _ => p.off_step _ _ _) y.2 a).trans (sum_le_sum fun k _ => key k)
  rw [sum_add_distrib, sum_const, card_fin, nsmul_eq_mul, mul_div_cancel₀ _ n0.ne'] at h₁
  have h₂ := (excess_le_dist₂ ..).trans (((redAt y.2 a).dist_le ..).trans ((dist_comm ..).trans_le (p.dist_mix_of_le (I := X) (fun _ => p.off_step _ _) (mono _) fun _ => le_rfl)))
  have h₃ := (excess_le_dist₂ ..).trans (((redAt y.2 a).dist_le ..).trans (p.dist_mix_of_le (I := Y) (fun _ => p.off_step _ _) (fun _ => le_rfl) (mono _)))
  grw [excess_triangle₄ _ (redAt y.2 a ((p.slots n).mix X)), excess_triangle₄ (redAt y.2 a ((p.slots n).mix X)) (redAt y.2 a ((p.slots n).mix Y))]
  linarith

end SteinbergForms.Legs

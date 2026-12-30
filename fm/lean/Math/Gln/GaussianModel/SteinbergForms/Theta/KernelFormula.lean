import Gln.GaussianModel.SteinbergForms.Theta.Value
import Gln.GaussianModel.SteinbergForms.Theta.TensorProduct
import Gln.GaussianModel.Foundations.Slopes.Height

noncomputable section
namespace SteinbergForms.Theta
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Set

section
variable {K K' : Lin} {α : Type} [Finite α] {n m : ℕ} {Q : Fin n → K.Sub Unit} {Y : α → K.Sub Unit} {X : Fin n × Fin m → Option α → K.Sub Unit} {P : Class K}

variable (Q Y X) in
def formula : K.Sub Unit := Finset.univ.sup fun k => (inter fun i => (inter fun a => X (k, i) (some a) ⊔ Y a) ⊔ X (k, i) none) ⊓ Q k

theorem formula_mem (q : ∀ k, P (Q k)) (y : ∀ a, P (Y a)) (x : ∀ b a, P (X b a)) : P (formula Q Y X) := by unfold formula; in_class

theorem map_formula (φ : Hom K K') : φ (formula Q Y X) = formula (fun k => φ (Q k)) (fun a => φ (Y a)) fun b a => φ (X b a) := by
  simp only [formula, Hom.map_finsetSup, Hom.map_inf, Hom.map_inter, Hom.map_sup]

theorem pHom_formula (φ : PHom P K') (q : ∀ k, P (Q k)) (y : ∀ a, P (Y a)) (x : ∀ b a, P (X b a)) :
    φ (formula Q Y X) = formula (fun k => φ (Q k)) (fun a => φ (Y a)) fun b a => φ (X b a) := by
  simp (disch := (intros; in_class)) only [formula, PHom.map_finsetSup, PHom.map_inf, PHom.map_inter, PHom.map_sup]

theorem ht_formula_le [World K] {H : ℝ} (q : ∀ k, Neutral (Q k)) (y : ∀ a, Neutral (Y a)) (x : ∀ b a, Bdl (X b a)) (h : ∀ b a, ht (X b a) ≤ H) :
    ht (formula Q Y X) ≤ n * m * (Nat.card α + 1) * H := by
  have := Fintype.ofFinite α
  have q' k := (q k).1
  have y' a := (y a).1
  refine (ht_finsetSup_le (by intros; in_class)).trans ((Finset.sum_le_sum (g := fun _ => ∑ _ : Fin m, (∑ _ : α, H + H)) fun k _ => ?_).trans_eq (by simp; ring))
  refine (ht_inf_neutral (by in_class) (q k)).trans ((ht_inter_le (by intros; in_class)).trans (Finset.sum_le_sum fun i _ => ?_))
  refine (ht_sup_le (by in_class) (x ..)).trans (add_le_add ((ht_inter_le (by intros; in_class)).trans (Finset.sum_le_sum fun a _ => ?_)) (h ..))
  exact (ht_sup_neutral (x ..) (y a)).trans (h ..)
end

variable {K K' : Lin} [Tensor K] [Tensor K'] {A : Type} {S : Set Site} {d n m : ℕ} [NeZero n] {c ν δ ε : ℝ}

theorem Config.Apart.rk_inter {β J : Type} [Fintype β] {C : β → Config K J} (h : Config.Apart C) (j : β → J) :
    rk (inter fun b => (C b).ker (j b)) = ∏ b, rk ((C b).ker (j b)) := by
  classical
  rw [show (inter fun b => (C b).ker (j b)) = Finset.univ.inf fun b => (C b).ker (j b) by ext; simp]
  induction (Finset.univ : Finset β) using Finset.induction with
  | empty => simp
  | insert a s n e =>
    rw [Finset.inf_insert, Finset.prod_insert n, ← e]
    exact (On.indep_compl ((C a).on _) ((On _).finsetInf fun b m => On.compl ((C b).on _) (h (ne_of_mem_of_not_mem m n).symm))).rk_inf

namespace Pattern
variable (p : Pattern K A) {x : Family K A} {I : Fin n → K.Sub Unit}

@[simps] def move (g : Equiv.Perm Site) : Pattern K A :=
  { p with
    mark a := perm g (p.mark a), label := p.label.image (perm g), uniform := p.uniform.image _
    apart := let ⟨_, _, s, t, d, a, b⟩ := p.apart
      ⟨_, _, s.image g, t.image g, (disjoint_image_iff g.injective).2 d, fun i => On.image (a i) g, fun V => On.image (b V) g⟩ }

variable (n) in
def slots : Maass.Partition K (Fin n) :=
  p.label.partition (fun t => Fin.ofNat n ⌊n * t⌋₊) fun k => (measurable_from_nat (f := Fin.ofNat n)).comp (measurable_const_mul (n : ℝ)).nat_floor (.singleton k)

@[simp] theorem slots_map (j : SitedFieldEmbedding K K') (k) : (p.map j).slots n k = j (p.slots n k) := rfl

variable [Complete K]

theorem perm_span {α : Type} [Finite α] (C : Config K (Option α)) (Y : α → K.Sub Unit) (g) : perm g (C.span Y) = C.span fun a => perm g (Y a) :=
  eq_of_forall_ge_iff fun Z => by
    rw [← perm_perm_inv g Z, Emb.le_iff, Config.span_le, Config.span_le, C.countIn_perm, ← C.countIn_perm Y g ⊤, Lax.map_top]

theorem perm_step (g) (x t) : perm g (p.step x t) = (p.move g).step x t := by simp only [step, Emb.map_iSup, Emb.map_iInf, perm_span]; rfl

theorem perm_value (g) (x) : perm g (p.value x) = (p.move g).value x :=
  (p.move g).uniform.eq ((p.hasIntegral x).copy g) ((p.move g).hasIntegral _) fun _ _ => p.perm_step g x _

variable {p} in
theorem Regular.move (h : p.Regular x d c) (g) : (p.move g).Regular x d c := ⟨h.pos, h.mass, fun {s t ν ν'} z a b k l => by
  have := h.fills z a b k l
  change (p.config x t ν').Fills (fun a => perm g (p.mark a)) ((p.config x s ν).span fun a => perm g (p.mark a))
  rwa [← perm_span, Config.Fills, ← (perm g).map_bot, Config.countIn_perm, Config.countIn_perm, Emb.rk_eq]⟩

theorem dist_mix_of_steps (o : ∀ k, p.label.Off (I k)) (hi : ∀ k : Fin n, exc (I k) (p.step x (p.slack * ((k + 2) / n))) ≤ δ)
    (lo : ∀ k : Fin n, rk (p.step x (p.slack * (k / n))) ≤ rk (I k) + δ) : dist ((p.slots n).mix I) (p.value x) ≤ 4 / n + 3 * δ := by
  have n0 : (0 : ℝ) < n := mod_cast NeZero.pos n
  let U τ := p.step x (p.slack * τ)
  have m : Monotone U := p.stack_mono x
  have V : p.label.HasIntegral U _ := p.hasIntegral x
  change ∀ k : Fin n, exc (I k) (U ((k + 2) / n)) ≤ δ at hi
  change ∀ k : Fin n, rk (U (k / n)) ≤ rk (I k) + δ at lo
  clear_value U
  have slot {t : ℝ} (h : t ∈ Ioo 0 1) : (Fin.ofNat n ⌊n * t⌋₊ : ℕ) = ⌊n * t⌋₊ :=
    Nat.mod_eq_of_lt ((Nat.floor_lt' (NeZero.ne n)).2 (mul_lt_of_lt_one_right n0 h.2))
  have mix (f : Fin n → ℝ) : p.label.HasIntegral (fun t => U (f (.ofNat n ⌊n * t⌋₊))) ((p.slots n).mix fun k => U (f k)) :=
    Label.hasIntegral_mix (X := fun k => U (f k)) _ _ fun _ => V.off _
  have off (t) : (p.slots n).Off (U t) := Label.off_partition (V.off t)
  have o k : (p.slots n).Off (I k) := Label.off_partition (o k)
  have m' : Monotone fun t : ℝ => U (⌊n * t⌋₊ / n) := fun _ _ l => m (by gcongr)
  have A := p.label.hasIntegral_of_monotone m' fun _ => V.off _
  have C := mix fun k => (k + 2) / n
  have a := p.uniform.eq A (mix fun k => k / n) fun t h => by rw [slot h]
  rw [a] at A
  have below := rk_mono (p.uniform.le A V fun t h => m ((div_le_iff₀' n0).2 (Nat.floor_le (mul_pos n0 h.1).le)))
  have above := dist_of_le (p.uniform.le V C fun t h => m (by rw [slot h, le_div_iff₀' n0]; linarith [Nat.lt_floor_add_one (n * t)]))
  have gap := p.uniform.excess_le_of_shift_of_monotone (ε := 2 / n) C A m' (by positivity) le_rfl fun t a b => by
    rw [slot ⟨a, by linarith [div_pos two_pos n0]⟩, mul_add, mul_div_cancel₀ _ n0.ne', Nat.floor_add_ofNat (by positivity)]; simp
  have hi := (p.slots n).excess_mix_le o (fun _ => off _) hi
  have lo := (p.slots n).mean_le_mean fun k _ => lo k
  simp only [mul_add, Finset.sum_add_distrib, Maass.Partition.mean_const] at lo
  rw [← Maass.Partition.rk_mix _ o, ← Maass.Partition.rk_mix _ fun _ => off _] at lo
  replace gap := (sub_le_iff_le_add'.2 (rk_le_rk_add_excess ..)).trans gap
  grw [dist_triangle_right _ _ ((p.slots n).mix fun k => U ((k + 2) / n)), above, dist_eq_two_mul_excess]
  rw [Nat.card_unique, Nat.cast_one] at gap; linarith [show (4 / n : ℝ) = 2 * (2 / n) by ring]

theorem dist_mix_of_le (o : ∀ k, p.label.Off (I k)) (hi : ∀ k : Fin n, I k ≤ p.step x (p.slack * ((k + 2) / n)))
    (lo : ∀ k : Fin n, p.step x (p.slack * (k / n)) ≤ I k) : dist ((p.slots n).mix I) (p.value x) ≤ 4 / n := by
  simpa using p.dist_mix_of_steps (δ := 0) o (fun k => (excess_eq_zero₂.2 (hi k)).le) fun k => by simpa using rk_mono (lo k)

variable {p}

theorem Regular.dist_formula (h : p.Regular x d c) (v : ν ∈ Ioo 0 (c * (p.slack / n))) {C : Fin n × Fin m → Config K (Option (Fin p.n))}
    (apart : Config.Apart C) (e : ∀ b, (C b).Equiv (p.config x (p.param b.1) ν)) (on : p.In (On S)) (off : ∀ b, Disjoint (C b).sites S) :
    dist (formula (p.slots n) p.mark fun b => (C b).ker) (p.value x) ≤ 4 / n + 3 * (1 - p.leastMass d c ν) ^ m := by
  have o b := Config.off_of_disjoint (off b) on.mark
  have z b t := On.compl (on_step x on.mark t) (off b)
  have small b : rk ((C b).ker none) ≤ 1 - p.leastMass d c ν := le_sub_comm.1 ((h.leastMass_le v b.1).trans (e b).mass_eq.ge)
  rw [show formula (p.slots n) p.mark (fun b => (C b).ker) = (p.slots n).mix fun k => inter fun i => (C (k, i)).jets p.mark by
    simp only [Maass.Partition.mix, pow_unit]; rfl]
  refine p.dist_mix_of_steps (fun k => (Label.Off _).inter fun i => ?_) (fun k => ?_) fun k => ?_
  · obtain ⟨T, U, -, -, d, a, l⟩ := p.apart
    exact Label.In.off_of_disjoint (R := U ∩ S) (fun V => On.inter (l V) (on.label V))
      (((off (k, i)).mono_right inter_subset_right).union_left (d.mono_right inter_subset_left)) (Config.on_jets _ a)
  · set Z := p.step x (p.slack * ((k + 2) / n))
    have l : (inter fun i => (C (k, i)).jets p.mark) ≤ (inter fun i => (C (k, i)).ker none) ⊔ Z := by
      rw [inter_eq_iInf, inter_eq_iInf, iInf_sup_of_indep fun i => On.indep_compl ((C _).on _) (z _ _)]
      exact iInf_mono fun i => ((o _).span_le (z _ _)).1 (((e _).span_eq _).trans_le (h.span_slot v k))
    have s := excess_sup_le₂ (inter fun i => (C (k, i)).ker none) Z Z
    grw [excess_mono₃ l le_rfl, s, excess_self₃, add_zero, excess_le_rk₂,
      Config.Apart.rk_inter (C := fun i => C (k, i)) (apart.comp_of_injective (Prod.mk_right_injective k)) fun _ => none]
    exact le_of_le_of_eq (b := ∏ _ : Fin m, (1 - p.leastMass d c ν)) (by gcongr; exacts [by simp, small _]) (by simp)
  · refine le_add_of_le_of_nonneg (rk_mono ?_) ?_
    · rw [inter_eq_iInf]; exact le_iInf fun i => ((o _).fills_iff (z _ _)).1 (((e _).fills_iff _).2 (h.fills_slot v k))
    exact pow_nonneg (sub_nonneg.2 ((h.leastMass_le v k).trans (Config.mass_le_one _))) _

variable (p d c n m ν ε) in
def Precise : Prop := ν ∈ Ioo 0 (c * (p.slack / n)) ∧ 4 / n + 3 * (1 - p.leastMass d c ν) ^ m < ε

omit [Complete K] in
variable (p d) in
theorem exists_precise (c0 : 0 < c) (e : 0 < ε) : ∃ (n : ℕ) (_ : NeZero n) (m : ℕ) (ν : ℝ), p.Precise d n m c ν ε := by
  obtain ⟨n, l⟩ := exists_nat_one_div_lt (div_pos e (by norm_num : (0 : ℝ) < 8))
  have := p.slack_pos; have := p.degree_pos
  obtain ⟨ν, v, w⟩ := exists_between (show 0 < min (c * (p.slack / (n + 1 : ℕ))) ((p.degree + p.slack) / c) by positivity)
  obtain ⟨m, k⟩ := exists_pow_lt_of_lt_one (div_pos e (by norm_num : (0 : ℝ) < 6)) (sub_lt_self 1 (p.leastMass_pos (d := d) c0 v))
  exact ⟨n + 1, inferInstance, m, ν, ⟨v, (lt_min_iff.1 w).1⟩, by rw [Nat.cast_succ, ← mul_one_div 4]; linarith⟩

omit [Complete K] [NeZero n] in
theorem Precise.map (h : p.Precise d n m c ν ε) (j : SitedFieldEmbedding K K') : (p.map j).Precise d n m c ν ε := h

theorem Precise.dist_lt (w : p.Precise d n m c ν ε) (h : p.Regular x d c) {g : Fin n × Fin m → Equiv.Perm Site}
    (apart : Config.Apart fun b => (x (p.degree + p.param b.1)).move (g b)) (on : p.In (On S))
    (off : ∀ b, Disjoint ((x (p.degree + p.param b.1)).move (g b)).sites S) :
    dist (formula (p.slots n) p.mark fun b a => perm (g b) ((p.config x (p.param b.1) ν).ker a)) (p.value x) < ε :=
  (h.dist_formula w.1 (C := fun b => (p.config x (p.param b.1) ν).move (g b)) apart (fun _ => Config.equiv_move ..) on off).trans_lt w.2

theorem Precise.exists_low {L : Lin} [World L] {p : Pattern L A} {x : Family L A} {H : ℝ} (w : p.Precise d n m c ν ε) (h : p.Regular x d c) (N : p.In Neutral)
    (low : ∀ (k : Fin n) a, Bdl ((p.config x (p.param k) ν).ker a) ∧ ht ((p.config x (p.param k) ν).ker a) ≤ H) :
    ∃ X, Bdl X ∧ ht X ≤ n * m * (p.n + 1) * H ∧ dist X (p.value x) < ε := by
  obtain ⟨S, s, on⟩ := p.exists_on
  obtain ⟨g, apart, off⟩ := Config.exists_apart (fun b : Fin n × Fin m => x (p.degree + p.param b.1)) s
  have b (b : Fin n × Fin m) a := Invariant.bdl_perm (g b) (low b.1 a).1
  refine ⟨_, formula_mem (Q := p.slots n) (fun _ => (N.label _).1) (fun a => (N.mark a).1) b, ?_, w.dist_lt h apart on off⟩
  simpa using ht_formula_le (Q := p.slots n) (fun _ => N.label _) N.mark b fun b a => (Invariant.ht_perm _ (low b.1 a).1).trans_le (low b.1 a).2

end SteinbergForms.Theta.Pattern

import Gln.GaussianModel.RankTwo.SecondReduction.Series.Saturated.Defs
import Gln.GaussianModel.RankTwo.Square.Kernels.Main

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Places Lin.Sub Filter Topology Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {ι : Type} [Finite ι]
  {A B N N' X Y : L.Sub ι} {α β : Posn → ℝ} {δ ε : ℝ}

namespace Saturated

variable (Q) in
def diagonals : Filter (Posn → ℝ) := Filter.map (· ∘ posFlow.of) Q.curve.square.thin

instance : (diagonals Q).NeBot := map_neBot

theorem real_pos (a : posFlow → ℝ) : (a ∘ posFlow.of) ∘ posFlow.out = a := rfl

theorem diagonals_le : diagonals Q ≤ thin := hasBasis_thin.ge_iff.2 fun δ p => (eventually_map (P := Thin δ)).2 <|
  (Q.curve.square.eventually_diagonal p).mono fun a d =>
  ⟨isProfile_comp_out.1 (real_pos a ▸ d.thin.1), by rw [← mass_comp_out, real_pos]; exact d.mass_pos, fun _ => d.thin.le _, fun {σ} n => by
    simpa [posFlow.dist_eq] using d.thin.near n⟩

variable (F : Q.Factor)

structure Fine (δ : ℝ) (α : Posn → ℝ) : Prop where
  tame : Q.Tame α
  pos : 0 < mass α
  small : mass α ≤ δ
  le : mass α ≤ F.width
  comass : comass α = mass α
  energy : Q.E α ≤ δ * mass α
  jets : h0 (F.K α) ⊤ (-F.width) ≤ δ * (mass α / F.width)

theorem eventually_fine (p : 0 < δ) : ∀ᶠ α in diagonals Q, Fine F δ α := by
  refine eventually_map.2 ?_
  filter_upwards [Q.curve.square.eventually_diagonal p, Q.curve.square.eventually_mass_le p, F.raw.jets F.raw.width_pos le_rfl p] with a d m j
  rw [← real_pos a] at d m j
  simp only [mass_comp_out, F.raw.T_width, inf_top_eq] at m j
  exact ⟨d.fin, mass_comp_out ▸ d.mass_pos, m, j.1, by simpa only [mass_comp_out, comass_comp_out] using d.comass, mass_comp_out ▸ d.E_le, j.2.2⟩

def Into (N A : L.Sub ι) : Prop := ∀ ε > 0, ∀ᶠ α in thin, F.jets α N A ≤ ε

def gain (α : Posn → ℝ) (X : L.Sub ι) : ℝ := F.width * (rk X - ht X / mass α)

theorem gain_add (p : 0 < mass α) (x : Bdl X) (y : Bdl Y) : gain F α X + gain F α Y ≤ gain F α (X ⊔ Y) + gain F α (X ⊓ Y) := by
  have := F.width_pos
  unfold gain
  linear_combination F.width / mass α * ht_sup_add_inf x y - F.width * rk_sup_add_inf X Y

theorem gain_le (p : 0 < mass α) (x : Bdl X) : gain F α X ≤ F.width * rk X :=
  mul_le_mul_of_nonneg_left (sub_le_self _ (div_nonneg (ht_nonneg x) p.le)) F.width_pos.le

theorem gain_neutral (n : Neutral N) : gain F α N = F.width * rk N := by simp [gain, n.2]

theorem le_gain (a : Bdl A) (o : On F.sitesᶜ A) (t : Q.Tame β) (l : mass β < F.width) (e : 0 < ε) : ∀ᶠ α in diagonals Q, ∀ᶠ u in Posn.atBot,
    (F.width - mass β) * rk A - ht A - ε ≤ gain F α (F.between (shift u β) (shift u β + α) A) := by
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (4 * Nat.card ι)
  filter_upwards [eventually_fine F d, eventually_fine F (half_pos (sub_pos.2 l))] with α f f'
  have m := f.pos; have w := F.width_pos
  filter_upwards [((tendsto_exp_atBot.comp Posn.tendsto_fst_atBot).mul_const ((F.width - mass β) * comass β + 2 * Q.E β)).eventually_le_const (u := δ * mass α)
    (by simpa using mul_pos d m)] with u (far : exp u.1 * _ ≤ _)
  have s := t.shift u; have s' := s.add f.tame
  have M : mass (shift u β + α) = mass β + mass α := by rw [mass_add s.profile f.tame.profile, mass_shift]
  have lt : mass (shift u β + α) < F.width := by linarith [f'.small]
  have le := F.K_add_le_left s.profile f.tame.profile
  have r := F.rk_K s.profile (by simpa using l.le); have r' := F.rk_K s'.profile lt.le
  have h : F.width * ht (F.K (shift u β)) ≤ 3 * δ * mass α := by
    rw [F.ht_K s (by simpa), t.E_shift, mass_shift, comass_shift]
    linarith [mul_nonneg (exp_pos u.1).le t.E_nonneg, mul_pos d m]
  have h' : F.width * ht (F.K (shift u β + α)) ≤ (F.width - mass β + 3 * δ) * mass α := by
    have := s.E_add_le f.tame
    rw [F.ht_K s' lt, M, comass_add s.profile f.tame.profile, comass_shift, f.comass]; rw [t.E_shift] at this
    linarith [f.energy, mul_pos m m, mul_nonneg m.le (mul_nonneg (exp_pos u.1).le t.profile.comass_nonneg)]
  have H := (adds_layer (isSubbundlePair_top a) ⟨F.bundle_K s', F.bundle_K s, le⟩ (On.indep_compl (S := F.sites) (Class.prod _ (F.on_K _) (F.on_K _))
    (Class.prod _ o (Class.top _))).symm).ht_eq
  rw [top_inf_eq, sup_eq_right (b := (F.K _).pow ι) |>.2 (pow_mono le), ht_pow (F.bundle_K s), ht_top, rk_top] at H
  rw [mass_shift] at r; rw [M] at r'
  have c : (0 : ℝ) ≤ Nat.card ι - rk A := sub_nonneg.2 (rk_le_card A)
  have n := rk_nonneg A
  rw [gain, Factor.between, sup_comm, rk_layer_pow (F.indep_K o _) (F.indep_K o _) le, mul_sub F.width, le_sub_comm, ← mul_div_assoc, div_le_iff₀ m]
  linear_combination F.width * H + (Nat.card ι - rk A) * h' + rk A * h + (ht A - mass α * rk A) * (r - r') - Nat.card ι * mass α * r' +
    mass α * small + Nat.card ι * mass α * f.small + mass α * mass α * n

namespace Into
variable {F}

theorem of_le (l : N ≤ A) : Into F N A := fun _ e => .of_forall fun _ => (F.jets_of_le (le_sup_of_le_left l)).trans_le e.le

theorem mono (h : Into F N A) (l : N' ≤ N) (k : A ≤ B) : Into F N' B := fun ε e => by
  filter_upwards [h ε e, eventually_thin one_pos] with α h t using (F.jets_mono t.1 l k).trans h

theorem sup (h : Into F N A) (k : Into F N' B) : Into F (N ⊔ N') (A ⊔ B) := fun ε e => by
  filter_upwards [h.mono le_rfl (le_sup_left (b := B)) _ (half_pos e), k.mono le_rfl (le_sup_right (a := A)) _ (half_pos e), eventually_thin one_pos] with α h k t
  linarith [F.jets_sup_le t.1 N N' (A ⊔ B)]

theorem inf (h : Into F N A) (k : Into F N' B) (a : On F.sitesᶜ A) (b : On F.sitesᶜ B) : Into F (N ⊓ N') (A ⊓ B) := fun ε e => by
  filter_upwards [h.mono (inf_le_left (b := N')) le_rfl _ (half_pos e), k.mono (inf_le_right (a := N)) le_rfl _ (half_pos e), eventually_thin one_pos] with α h k t
  linarith [F.jets_inf_le t.1 (N ⊓ N') a b]

theorem gain_le (h : Into F N A) (a : Bdl A) (o : On F.sitesᶜ A) (e : 0 < ε) :
    ∀ᶠ α in diagonals Q, ∀ Y, Bdl Y → Y ≤ N ⊔ (A ⊔ (F.K α).pow ι) → gain F α Y ≤ h0 ⊥ A F.width + ε := by
  obtain ⟨x, tail, neg⟩ := (((tendsto_h0 (isSubbundlePair_top a)).eventually_le_const (half_pos e)).and (eventually_le_atBot F.width)).exists
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (half_pos e) (2 * Nat.card ι + (F.width - x))
  filter_upwards [eventually_fine F d, diagonals_le (h δ d)] with α f j Y y l
  have m := f.pos; have w := F.width_pos
  have k : Bdl ((F.K α).pow ι) := Class.pow _ (F.bundle_K f.tame)
  have i {X Y : L.Sub ι} (x : On F.sitesᶜ X) (y : On F.sitesᶜ Y) := F.indep_K (Class.prod _ x y) α
  have h₁ := (adds_sup_pow (isSubbundlePair_bot a) (F.bundle_K f.tame) (i (Class.bot _) o)).symm.h0_le_add F.width 0
  have h₂ := (adds_sup_pow (isSubbundlePair_top a) (F.bundle_K f.tame) (i o (Class.top _))).symm.h0_le_add F.width (x - F.width)
  simp only [bot_sup_eq, top_sup_eq, rk_top, Nat.card_unique, Nat.cast_one, F.corank_kernel_eq_mass_div_width f.tame.profile f.le, add_zero, rk_bot, sub_zero, add_sub_cancel] at h₁ h₂
  have j₁ : F.width * exc Y (A ⊔ (F.K α).pow ι) ≤ δ * mass α := (div_le_iff₀ m).1
    ((F.jets_le_of_excess f.tame.profile ((excess_mono₃ l le_rfl).trans (by simp [exc]))).trans j)
  have j₂ : F.width * exc Y (⊥ ⊔ (F.K α).pow ι) ≤ _ := (div_le_iff₀ m).1 (F.jets_le_card f.tame.profile Y ⊥)
  have low := Kernels.comass_le_ht F f.tame.profile (Bdl.inf y k) inf_le_right
  generalize (F.K α).pow ι = K at *
  have b := Bdl.sup a k; have y' := Bdl.sup y k
  replace h₁ := (le_h0 ⟨k, b, le_sup_right⟩ (Bdl.inf y' b) (le_inf le_sup_right le_sup_right) inf_le_right _).trans h₁
  replace h₂ := (le_h0 (isSubbundlePair_top b) (Bdl.sup y' b) le_sup_right le_top _).trans h₂
  have s := ht_sup_add_inf y' b
  rw [show Y ⊔ K ⊔ (A ⊔ K) = Y ⊔ (A ⊔ K) by order] at h₂ s
  rw [f.comass] at low; rw [bot_sup_eq, excess_eq_rank_sub_rank_inf₂] at j₂; rw [exc] at j₁
  have q := mul_div_cancel₀ (mass α) w.ne'
  have := sub_nonneg.2 neg
  rw [gain, mul_sub, sub_le_comm, ← mul_div_assoc, le_div_iff₀ m]
  linear_combination F.width * (h₁ + h₂ + s + ht_sup_add_inf y k + low + (Nat.card ι : ℝ) * f.jets) + (F.width - x) * j₁ + mass α * (j₂ + tail + small + (Nat.card ι : ℝ) * f.small) +
    (h0 ⊥ A F.width + h0 A ⊤ x + Nat.card ι * δ) * q

theorem rk_le (h : Into F N A) (n : Neutral N) (a : Bdl A) (o : On F.sitesᶜ A) : F.width * rk N ≤ h0 ⊥ A F.width :=
  le_of_forall_pos_le_add fun _ e => (h.gain_le a o e).exists.elim fun _ k => gain_neutral F n ▸ k N n.1 le_sup_left

end Into

structure Full (N A : L.Sub ι) : Prop where
  neutral : Neutral N
  bdl : Bdl A
  off : On F.sitesᶜ A
  into : Into F N A
  rk : h0 ⊥ A F.width ≤ F.width * rk N

theorem Full.const (n : Neutral N) (o : On F.sitesᶜ N) : Full F N N := ⟨n, n.1, o, .of_le le_rfl, h0_bot_le n.1 F.width_pos.le⟩

theorem between_le (p : Profile β) (q : Profile α) : F.between β (β + α) A ≤ A ⊔ (F.K α).pow ι := sup_le_sup inf_le_left (pow_mono (F.K_add_le_right p q))

theorem bdl_between_of_tame (a : Bdl A) (p : Q.Tame β) (q : Q.Tame α) : Bdl (F.between β α A) :=
  Bdl.sup (Bdl.inf a (Class.pow _ (F.bundle_K p))) (Class.pow _ (F.bundle_K q))

variable {F}

theorem Full.inf (h : Full F N A) (k : Full F N' B) : F.width * GaussianFoundations.rk (A ⊓ B) - ht (A ⊓ B) ≤ F.width * GaussianFoundations.rk (N ⊓ N') := by
  refine le_of_forall_pos_le_add fun ε e => ?_
  have p : 0 < ε / 3 := by positivity
  obtain ⟨α, f, a, b, c⟩ := ((eventually_fine F p).and ((h.into.gain_le h.bdl h.off p).and ((k.into.gain_le k.bdl k.off p).and
    (le_gain F (Bdl.inf h.bdl k.bdl) (Class.inf _ h.off k.off) .zero (by simpa using F.width_pos) p)))).exists
  obtain ⟨u, c⟩ := c.exists
  have l := between_le F (A := A ⊓ B) .zero f.tame.profile
  have y := bdl_between_of_tame F (Bdl.inf h.bdl k.bdl) .zero (Tame.zero.add f.tame)
  rw [shift_zero, mass_zero] at c
  generalize F.between _ _ (A ⊓ B) = Y at *
  have n := h.neutral; have n' := k.neutral
  have y' := Bdl.inf y n.1
  linarith [a (Y ⊔ N) (Bdl.sup y n.1) (sup_le (le_sup_of_le_right (l.trans (sup_le_sup_right inf_le_left _))) le_sup_left),
    b (Y ⊓ N ⊔ N') (Bdl.sup y' n'.1) (sup_le (inf_le_of_left_le (le_sup_of_le_right (l.trans (sup_le_sup_right inf_le_right _)))) le_sup_left),
    gain_add F f.pos y n.1, gain_add F f.pos y' n'.1, gain_neutral F (α := α) n, gain_neutral F (α := α) n', h.rk, k.rk, gain_le F f.pos (Bdl.inf y' n'.1),
    mul_le_mul_of_nonneg_left (rk_mono (inf_le_inf_right N' (inf_le_right (a := Y) (b := N)))) F.width_pos.le]

omit [Sheaves L] [Places L] in
theorem exists_neutral_le [HasCopies L] {P : L.Sub ι → Prop} {r : ℝ} (x : Θ.field X) (b : Bdl X) (p : P X)
    (next : ∀ t Y, Θ.field Y → P Y → P (X ⊓ Θ.tr t Y)) (le : ∀ Y, Θ.field Y → P Y → r ≤ rk Y) : ∃ N ≤ X, Neutral N ∧ r ≤ rk N := by
  let f Y := X ⊓ Θ.tr (log 2⁻¹, 0) Y
  have half : exp (log 2⁻¹) = 2⁻¹ := exp_log (by simp)
  have h n : Θ.field (f^[n] X) ∧ P (f^[n] X) ∧ Bdl (f^[n] X) ∧ ht (f^[n] X) ≤ 2 * ht X := by
    induction n with
    | zero => exact ⟨x, p, b, le_mul_of_one_le_left (ht_nonneg b) one_le_two⟩
    | succ n ih =>
      obtain ⟨m, p, c, l⟩ := ih
      rw [Function.iterate_succ_apply']
      exact ⟨Class.inf _ x (Θ.tr_mem _ m), next _ _ m p, Bdl.inf b (Θ.bundle_transport _ m c), (ht_inf_le b (Θ.bundle_transport _ m c)).trans (by rw [Θ.ht_tr _ m c, half]; linarith)⟩
  obtain ⟨N, t⟩ := RiemannRochFamily.exists_tendsto_of_antitone (U := fun n => f^[n] X) (antitone_nat_of_succ_le fun n => by
    induction n with
    | zero => exact inf_le_left
    | succ n ih => simpa only [Function.iterate_succ_apply'] using inf_le_inf_left X ((Θ.tr (log 2⁻¹, 0)).mono (h _).1 (h _).1 ih))
  have m : Θ.field N := (Θ.field.closed ι).mem_of_tendsto t (.of_forall fun n => (h n).1)
  have c := (bdl_and_height_le_of_tendsto t tendsto_const_nhds (.of_forall fun n => (h n).2.2)).1
  have e : N = f N := tendsto_nhds_unique (t.comp (tendsto_add_atTop_nat 1)) ((tendsto_const_nhds.inf_nhds
    (((Θ.tr _).tendsto_iff (.of_forall fun n => (h n).1) m).2 t)).congr fun n => (Function.iterate_succ_apply' f n X).symm)
  have := Θ.ht_tr (log 2⁻¹, 0) m c
  rw [← eq_of_le_of_rk_le (e.trans_le inf_le_right) ((Θ.tr _).rk_eq m).le, half] at this
  exact ⟨N, e.trans_le inf_le_left, ⟨c, by linarith⟩, ge_of_tendsto' ((continuous_rk.tendsto _).comp t) fun n => le _ (h n).1 (h n).2.1⟩

theorem Into.exists_saturation [HasCopies L] (h : Into F N A) (n : Neutral N) (a : Bdl A) (o : On F.sitesᶜ A) (s : SlopesGe 0 ⊥ A (-F.width)) (t : Q.Tame β)
    (l : mass β < F.width) (fill : rk A * mass β ≤ F.width * exc N ((F.K β).pow ι)) :
    ∃ N' ≤ N ⊔ (F.K β).pow ι, Neutral N' ∧ h0 ⊥ A F.width ≤ F.width * rk N' := by
  have m := Θ.neutral_mem n; have k : Θ.field ((F.K β).pow ι) := Class.pow _ (F.K_mem β)
  have tr u : Θ.tr u ((F.K β).pow ι) = (F.K (shift u β)).pow ι := by rw [PHom.map_pow _ (F.K_mem β), F.tr_K t.profile]
  let P (X : L.Sub ι) := ∀ ε > 0, ∀ᶠ α in diagonals Q, ∀ᶠ u in Posn.atBot, ∃ Y ≤ Θ.tr u X, Bdl Y ∧ Y ≤ N ⊔ (A ⊔ (F.K α).pow ι) ∧ h0 ⊥ A F.width - ε ≤ gain F α Y
  have p : P (N ⊔ (F.K β).pow ι) := fun ε e => by
    filter_upwards [le_gain F a o t l e, eventually_fine F e] with α g f
    filter_upwards [g] with u g
    have q := t.shift u
    have y := bdl_between_of_tame F a q (q.add f.tame)
    have l₁ := between_le F (A := A) q.profile f.tame.profile
    have l₂ : F.between (shift u β) (shift u β + α) A ≤ (F.K (shift u β)).pow ι := sup_le inf_le_right (pow_mono (F.K_add_le_left q.profile f.tame.profile))
    generalize F.between _ _ A = Y at *
    rw [← (Θ.tr u).exc_apply_apply m k, tr, Θ.tr_neutral u n] at fill
    rw [(Θ.tr u).map_sup m k, tr, Θ.tr_neutral u n, s.h0_eq (isSubbundlePair_bot a) (by simp), ht_bot, rk_bot]
    refine ⟨N ⊔ Y, by gcongr, Bdl.sup n.1 y, by gcongr, ?_⟩
    replace fill := fill.trans (mul_le_mul_of_nonneg_left (excess_mono₃ le_rfl l₂) F.width_pos.le)
    rw [excess_eq_rank_sub_rank_inf₂] at fill
    linarith [gain_add F f.pos n.1 y, gain_neutral F (α := α) n, Saturated.gain_le F f.pos (Bdl.inf n.1 y)]
  simp only [← div_le_iff₀' F.width_pos]
  refine exists_neutral_le (Θ := Θ) (Class.sup _ m k) (Bdl.sup n.1 (Class.pow _ (F.bundle_K t))) p (fun r X x q ε e => ?_) fun X x q => ?_
  · have d : 0 < ε / 3 := by positivity
    filter_upwards [p _ d, q _ d, h.gain_le a o d, eventually_fine F e] with α p q top f
    filter_upwards [p, ((Posn.tendsto_add_atBot r).congr (add_comm · r)).eventually q] with u ⟨Y, l, y, b, g⟩ ⟨Y', l', y', b', g'⟩
    rw [(Θ.tr u).map_inf (Class.sup _ m k) (Θ.tr_mem r x), Θ.tr_tr _ _ x]
    exact ⟨_, inf_le_inf l l', Bdl.inf y y', inf_le_of_left_le b, by linarith [top _ (Bdl.sup y y') (sup_le b b'), gain_add F f.pos y y']⟩
  refine (div_le_iff₀' F.width_pos).2 (le_of_forall_pos_le_add fun ε e => ?_)
  obtain ⟨α, q, f⟩ := ((q ε e).and (eventually_fine F e)).exists
  obtain ⟨u, Y, l, y, -, g⟩ := q.exists
  linarith [Saturated.gain_le F f.pos y, mul_le_mul_of_nonneg_left ((rk_mono l).trans ((Θ.tr u).rk_eq x).le) F.width_pos.le]

end Saturated
end RankTwoForms.Square

import Gln.GaussianModel.SteinbergForms.Theta.SolutionJets

noncomputable section
namespace SteinbergForms.Theta.Pattern
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Set

variable {K K' K'' : Lin} [Tensor K] [Tensor K'] [Tensor K''] {A A' : Type} {S : Set Site} (p : Pattern K A) (x : Family K A) {d : ℕ} {c s t ν δ ε : ℝ}

@[simp] theorem config_sites (t ν) : (p.config x t ν).sites = (x (p.degree + t)).sites := rfl

theorem config_map (j : SitedFieldEmbedding K K') (t ν) : (p.map j).config (x.map j) t ν = (p.config x t ν).map j := rfl

theorem config_push (e : A → A') (x : Family K A') (t ν) : (p.push e).config x t ν = p.config (x.comap e) t ν :=
  Config.ext rfl (funext fun a => by cases a <;> rfl)

@[simp] theorem map_map (j : SitedFieldEmbedding K K') (j' : SitedFieldEmbedding K' K'') : (p.map j).map j' = p.map (j'.comp j) := rfl

@[simp] theorem map_id : p.map (.id K) = p := rfl

theorem map_push (j : SitedFieldEmbedding K K') (e : A → A') : (p.push e).map j = (p.map j).push e := rfl

variable {p} in
theorem In.mono {P Q : Class K} (h : p.In P) (l : P ≤ Q) : p.In Q := ⟨fun a => l (h.mark a), fun V => l (h.label V)⟩

variable {p} in
theorem In.map_congr {P : Class K} (h : p.In P) {j j' : SitedFieldEmbedding K K'} (e : ∀ X : K.Sub Unit, P X → j X = j' X) : p.map j = p.map j' := by
  simp only [map, Label.image, e _ (h.mark _), e _ (h.label _)]

theorem exists_on : ∃ S : Set Site, S.Countable ∧ p.In (On S) :=
  let ⟨_, _, s, t, _, a, b⟩ := p.apart; ⟨_, s.union t, fun i => On.inl (a i), fun V => On.inr (b V)⟩

variable [Complete K] [Complete K']

theorem step_mono : Monotone (p.step x) := fun _ _ l => biSup_mono fun _ h => ⟨h.1, h.2.trans_le l⟩

theorem step_of_nonpos (h : t ≤ 0) : p.step x t = ⊥ := by simp [step, Ico_eq_empty_of_le h]

variable {p} in
theorem on_step (y : ∀ a, On S (p.mark a)) (t) : On S (p.step x t) :=
  on_iSup fun _ => on_iSup fun _ => on_iSup fun _ => on_iSup fun _ => on_iInf fun _ => on_iInf fun _ => Config.on_span _ y

theorem off_step (t) : p.label.Off (p.step x t) := let ⟨_, _, _, _, d, a, l⟩ := p.apart; l.off_of_disjoint d (on_step x a t)

theorem stack_mono : Monotone fun τ => p.step x (p.slack * τ) := (p.step_mono x).comp (monotone_mul_left_of_nonneg p.slack_pos.le)

theorem hasIntegral : p.label.HasIntegral (fun τ => p.step x (p.slack * τ)) (p.value x) :=
  Label.hasIntegral_of_monotone (p.stack_mono x) fun _ => p.off_step x _

variable {p} in
theorem on_value (h : p.In (On S)) : On S (p.value x) := (p.hasIntegral x).mem_of_ae (On.closed S) h.label (.of_forall fun _ => on_step x h.mark _)

theorem step_push (e : A → A') (x : Family K A') : (p.push e).step x = p.step (x.comap e) := by
  ext t : 1; simp only [step, config_push]; rfl

theorem value_push (e : A → A') (x : Family K A') : (p.push e).value x = p.value (x.comap e) := by rw [value, step_push]; rfl

theorem map_step [IsRich K] (j : SitedFieldEmbedding K K') (t) : j (p.step x t) = (p.map j).step (x.map j) t := by
  simp only [step, Emb.map_iSup, Emb.map_iInf, Config.map_span]; rfl

theorem map_value [IsRich K] (j : SitedFieldEmbedding K K') : j (p.value x) = (p.map j).value (x.map j) :=
  (p.map j).uniform.eq ((p.hasIntegral x).point j.toPoint fun _ => rfl) ((p.map j).hasIntegral _) fun _ _ => p.map_step x j _

variable {p x} {x' : Family K A}

omit [Complete K] in
theorem config_equiv (h : ∀ w > 0, (x w).Equiv (x' w)) (l : 0 ≤ t) (ν) : (p.config x t ν).Equiv (p.config x' t ν) :=
  (h _ (add_pos_of_pos_of_nonneg p.degree_pos l)).comap _

variable (p) in
theorem step_congr (h : ∀ w > 0, (x w).Equiv (x' w)) : p.step x = p.step x' :=
  funext fun _ => biSup_congr fun _ m => by simp only [(config_equiv h m.1 _).span_eq]

variable (p) in
theorem value_congr (h : ∀ w > 0, (x w).Equiv (x' w)) : p.value x = p.value x' := by rw [value, p.step_congr h, value]

theorem regular_push {e : A → A'} {x : Family K A'} : (p.push e).Regular x d c ↔ p.Regular (x.comap e) d c := by
  constructor <;> rintro ⟨a, b, c⟩
  · simp only [config_push] at b c; exact ⟨a, b, c⟩
  · refine ⟨a, ?_, ?_⟩ <;> simp only [config_push]; exacts [b, c]

namespace Regular
variable (h : p.Regular x d c)
include h

theorem congr (e : ∀ w > 0, (x w).Equiv (x' w)) : p.Regular x' d c := by
  refine ⟨h.pos, fun t a b => (config_equiv e t _).mass_eq ▸ h.mass t a b, fun {s t _ _} z a b k l => ?_⟩
  have : 0 < t - s := pos_of_mul_pos_right (a.trans_le k) h.pos.le
  rw [← (config_equiv e z _).span_eq, ← (config_equiv e (by linarith) _).fills_iff]; exact h.fills z a b k l

theorem map (j : SitedFieldEmbedding K K') : (p.map j).Regular (x.map j) d c :=
  ⟨h.pos, fun t a b => (h.mass t a b).trans_eq (Config.mass_map _ j).symm, fun z a b k l =>
    ((Config.fills_map _ _ j).2 (h.fills z a b k l)).anti (Config.span_le.2 <| j.map_top (ι := Unit) ▸
      ((p.config x _ _).countIn_map p.mark j _).trans ((Config.countIn_span ..).trans ((p.config x _ _).countIn_map p.mark j _).symm))⟩

theorem mass_pos (z : 0 ≤ t) (n : 0 < ν) (l : ν ≤ c * t) : 0 < (p.config x t ν).mass := by
  have := h.pos; have := p.degree_pos
  exact lt_of_lt_of_le (by positivity) (h.mass z n (by nlinarith))

theorem fills_step (n : 0 < ν) (l : ν ≤ c * (t - s)) : (p.config x t ν).Fills p.mark (p.step x s) :=
  Config.fills_iSup fun u => Config.fills_iSup fun m => Config.fills_iSup fun η => Config.fills_iSup fun e =>
    have l : ν ≤ c * (t - u) := l.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left m.2.le _) h.pos.le)
    (h.fills m.1 (lt_min e n) n (min_le_of_right_le l) l).anti (iInf₂_le _ ⟨lt_min e n, min_le_left ..⟩)

theorem span_le_step (z : 0 ≤ s) (n : 0 < ν) (l : ν < c * (t - s)) : (p.config x s ν).span p.mark ≤ p.step x t := by
  have c0 := h.pos
  have e : c * (s + ν / c - s) = ν := by field_simp; ring
  refine le_iSup₂_of_le (s + ν / c) ⟨by positivity, by linarith [(div_lt_iff₀' c0).2 l]⟩ (le_iSup₂_of_le ν n (le_iInf₂ fun η m => ?_))
  exact (h.fills z n m.1 e.ge (m.2.trans e.ge)).le_span (h.mass_pos (by positivity) m.1 (by nlinarith [m.2]))

theorem excess_step_le_reading (z : 0 ≤ s) (n : 0 < ν) (l : ν ≤ c * (t - s)) (Z) : exc (p.step x s) Z ≤ (p.config x t ν).reading p.mark Z :=
  have := pos_of_mul_pos_right (n.trans_le l) h.pos.le
  (h.fills_step n l).excess_le_reading_of_fills (h.mass_pos (by linarith) n (by nlinarith [h.pos])) Z

theorem reading_le_excess_step (z : 0 ≤ s) (n : 0 < ν) (l : ν < c * (t - s)) (Z) : (p.config x s ν).reading p.mark Z ≤ exc (p.step x t) Z :=
  (Config.reading_le_excess_span ..).trans (excess_mono₃ (h.span_le_step z n l) le_rfl)

end Regular

variable {n : ℕ} [NeZero n]

variable (p) in
def param (k : Fin n) : ℝ := p.slack * ((k + 1) / n)

variable (p) in
def leastMass (d : ℕ) (c ν : ℝ) : ℝ := (c * ν / (p.degree + p.slack)) ^ d

omit [Complete K] in
theorem param_pos (k : Fin n) : 0 < p.param k := by have := p.slack_pos; have := NeZero.pos n; unfold param; positivity

omit [Complete K] in
theorem leastMass_pos (c0 : 0 < c) (v : 0 < ν) : 0 < p.leastMass d c ν := by have := p.slack_pos; have := p.degree_pos; unfold leastMass; positivity

namespace Regular
variable (h : p.Regular x d c) (v : ν ∈ Ioo 0 (c * (p.slack / n))) (k : Fin n)
include h v

theorem leastMass_le : p.leastMass d c ν ≤ (p.config x (p.param k) ν).mass := by
  have := h.pos; have := p.slack_pos; have := p.degree_pos; have := p.param_pos k; have := v.1
  refine le_trans ?_ (h.mass (p.param_pos k).le v.1 (v.2.le.trans ?_))
  · unfold leastMass; gcongr; exact mul_le_of_le_one_right p.slack_pos.le (div_le_one_of_le₀ (mod_cast k.2) n.cast_nonneg)
  · gcongr; refine le_add_of_nonneg_of_le p.degree_pos.le ?_; rw [param, ← mul_one_div]; gcongr; simp

omit [NeZero n] in
theorem fills_slot : (p.config x (p.param k) ν).Fills p.mark (p.step x (p.slack * (k / n))) := h.fills_step v.1 (v.2.le.trans_eq (by rw [param]; ring))

theorem span_slot : (p.config x (p.param k) ν).span p.mark ≤ p.step x (p.slack * ((k + 2) / n)) :=
  h.span_le_step (p.param_pos k).le v.1 (v.2.trans_eq (by rw [param]; ring))

theorem excess_pattern_value_le {q : Pattern K A'} {y : Family K A'} (h' : q.Regular y d c) (e : q.label = p.label) (v' : ν < c * (q.slack / n))
    (near : ∀ (k : Fin n) Z, |(p.config x (p.param k) ν).countIn p.mark Z - (q.config y (q.param k) ν).countIn q.mark Z| ≤ δ) :
    exc (p.value x) (q.value y) ≤ 2 * δ / p.leastMass d c ν + 3 / n := by
  have n0 : (0 : ℝ) < n := mod_cast NeZero.pos n
  have m := p.leastMass_pos (d := d) h.pos v.1
  have d0 := (abs_nonneg _).trans (near 0 ⊥)
  refine (p.uniform.excess_le_of_shift_of_monotone (ε := 3 / n) (δ := 2 * δ / p.leastMass d c ν) (p.hasIntegral x) (e ▸ q.hasIntegral y) (q.stack_mono y) (by positivity)
    (by positivity) fun t a b => ?_).trans_eq (by simp)
  have lo := Nat.le_ceil (n * t)
  have hi := Nat.ceil_lt_add_one (mul_pos n0 a).le
  have e : n * (t + 3 / n) = n * t + 3 := by field_simp
  let k : Fin n := ⟨⌈n * t⌉₊, Nat.cast_lt (α := ℝ).1 (by nlinarith)⟩
  set Z := q.step y (q.slack * ((k + 2) / n))
  refine (excess_mono₃ (p.stack_mono x (b := k / n) ((le_div_iff₀' n0).2 lo)) (q.stack_mono y (a := (k + 2) / n) ((div_le_iff₀' n0).2 (by dsimp [k]; linarith)))).trans ?_
  rw [le_div_iff₀' m]
  grw [mul_le_mul_of_nonneg_right (h.leastMass_le v k) (exc_nonneg ..), (h.fills_slot v k).mass_mul_excess_le_count_sub]
  linarith [Config.span_le.1 (h'.span_slot ⟨v.1, v'⟩ k), le_of_abs_le (near k ⊤), neg_le_of_abs_le (near k Z)]

end Regular

omit [Complete K] in
variable (p) in
theorem exists_near (d : ℕ) (c0 : 0 < c) (e : 0 < ε) : ∃ (n : ℕ) (_ : NeZero n), ∃ ν > 0, ∃ δ > 0, ∀ {K' : Lin} [Tensor K'] [Complete K'] (j : SitedFieldEmbedding K K')
    {x y : Family K' A}, (p.map j).Regular x d c → (p.map j).Regular y d c →
      (∀ k : Fin n, ((p.map j).config x (p.param k) ν).Below ((p.map j).config y (p.param k) ν) δ ∧
        ((p.map j).config y (p.param k) ν).Below ((p.map j).config x (p.param k) ν) δ) → dist ((p.map j).value x) ((p.map j).value y) < ε := by
  obtain ⟨n, l⟩ := exists_nat_one_div_lt (div_pos e (by norm_num : (0 : ℝ) < 12))
  have := p.slack_pos
  obtain ⟨ν, v⟩ := exists_between (show 0 < c * (p.slack / (n + 1 : ℕ)) by positivity)
  have m := p.leastMass_pos (d := d) c0 v.1
  refine ⟨n + 1, inferInstance, ν, v.1, ε * p.leastMass d c ν / 8, by positivity, fun {K'} _ _ j x y h h' b => ?_⟩
  have key {x y : Family K' A} (h : (p.map j).Regular x d c) (h' : (p.map j).Regular y d c) := h.excess_pattern_value_le (n := n + 1) (δ := ε * p.leastMass d c ν / 8) v h' rfl v.2
  have a := key h h' fun k Z => abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 ((b k).1 _), sub_le_iff_le_add'.2 ((b k).2 _)⟩
  have b := key h' h fun k Z => abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 ((b k).2 _), sub_le_iff_le_add'.2 ((b k).1 _)⟩
  have q : 2 * (ε * p.leastMass d c ν / 8) / (p.map j).leastMass d c ν = ε / 4 := by change _ / p.leastMass d c ν = _; field_simp; ring
  rw [q, Nat.cast_succ, ← mul_one_div 3] at a b
  rw [dist_eq_excess_add_excess]; linarith

end SteinbergForms.Theta.Pattern

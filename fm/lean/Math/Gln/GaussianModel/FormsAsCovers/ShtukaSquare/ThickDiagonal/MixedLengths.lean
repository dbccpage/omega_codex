import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Mumford
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Forms
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Rows

noncomputable section
namespace FormsAsCovers.Blur.Diagonal.Fibre
open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology Square
open QuaternionForms hiding red ulim len
open scoped ENNReal

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {S : Square L n} (K : Fibre S) {A : Set (Label n)} {θ δ δ' s t t₀ t₁ T ε : ℝ} {D D' : ℝ × ℝ}
  {X Y Z : Submodule K.Λ K.Amb}

def len (X : Submodule K.Λ K.Amb) : ℝ := (K.G X ⊥).toReal

def part (A : Set (Label n)) (θ : ℝ) (D : ℝ × ℝ) (t : ℝ) : Submodule K.Λ K.Amb := K.mul (S.eqns A θ D) (K.Γ (t - D.1))

def both (A : Set (Label n)) (θ : ℝ) (D : ℝ × ℝ) (δ : ℝ) (D' : ℝ × ℝ) (t : ℝ) : Submodule K.Λ K.Amb := K.mul (S.eqns A θ D) (K.part A δ D' (t - D.1))

structure HasVolumes (A : Set (Label n)) : Prop where
  form {D D' : ℝ × ℝ} : (∃ f ∈ S.eqns A 1 D, f ≠ 0) → D ≤ D' → IsForm S.d fun θ δ t => K.len (K.both A θ (θ • D) δ (δ • D') (θ * D.1 + δ * D'.1 + t))
  self {D : ℝ × ℝ} {θ δ t : ℝ} : (∃ f ∈ S.eqns A 1 D, f ≠ 0) → 0 ≤ θ → 0 ≤ δ → (θ + δ) * D.1 < t →
    K.len (K.both A θ (θ • D) δ (δ • D) t) = K.len (K.part A (θ + δ) ((θ + δ) • D) t)
  bogomolov {D D' : ℝ × ℝ} {θ δ δ' t : ℝ} {F B : Finset S.R} : 0 ≤ θ → 0 < δ' → δ' ≤ δ → D.1 + D'.1 < t → ↑F ⊆ S.eqns A θ D → ↑B ⊆ (S.sec D' : Set S.R) →
    (∀ f ∈ F, ∀ x ∈ B, f ⫫ x) → (∀ fr (u : ℕ → S.R), (∀ k, u k ∈ S.tensorPowerCombinations fr (B ∪ S.eqns A δ D') k) → ∀ᶠ κ in Model.slow, S.Nearly A δ' 0 (S.shrink κ u)) →
      (K.G (K.mul F (K.mul B (K.Γ (t - D.1 - D'.1)))) (K.both A θ D δ D' t)).toReal * K.len (K.both A θ D δ D' t) ≤
        K.len (K.Γ t) * (K.len (K.both A θ D δ' D' t) - K.len (K.both A θ D δ D' t))

theorem len_Γ (p : 0 < t) : K.len (K.Γ t) = S.vol * t ^ S.d := by rw [len, K.len_eq p, ENNReal.toReal_ofReal (by have := S.vol_pos; positivity)]
theorem len_nonneg : 0 ≤ K.len X := ENNReal.toReal_nonneg
theorem eqns_le (l : X ≤ K.Γ (t - D.1)) : K.mul (S.eqns A θ D) X ≤ K.Γ t := by simpa using (K.mul_mono le_rfl l).trans (K.mul_le (F := S.eqns A θ D) (fun _ => And.left) _)
theorem part_le : K.part A θ D t ≤ K.Γ t := K.eqns_le le_rfl
theorem both_le : K.both A θ D δ D' t ≤ K.Γ t := K.eqns_le K.part_le

theorem both_le_part : K.both A θ D δ D' t ≤ K.part A (θ + δ) (D + D') t := by
  conv_lhs => simp only [both, part, mul, Submodule.map_iSup, ← map_mul, sub_sub]
  exact iSup₂_le fun f x => iSup₂_le fun g y => K.le_mul ⟨S.mul_mem x.1 y.1, by simpa using x.2.mul y.2⟩

theorem len_sub (l : Y ≤ K.Γ t) (h : K.G Z Y = 0) : (K.G Y Z).toReal = K.len Y - K.len Z := by
  have : K.G Z ⊥ + K.G Y Z = K.G Y ⊥ := by
    have := K.G.sup_left Z Y ⊥
    rw [sup_comm, K.G.sup_left] at this; simpa [h] using this.symm
  rw [len, ← this, ENNReal.toReal_add (ne_top_of_le_ne_top (K.ne_top l) (le_self_add.trans this.le)) (K.ne_top l), len, add_sub_cancel_left]

theorem len_mono (l : Y ≤ K.Γ t) (h : K.G Z Y = 0) : K.len Z ≤ K.len Y := sub_nonneg.1 (K.len_sub l h ▸ ENNReal.toReal_nonneg)

theorem tendsto_len {X : ℝ → Submodule K.Λ K.Amb} (l : Y ≤ K.Γ t) (mono : ∀ T T', T ≤ T' → K.G (X T) (X T') = 0) (sub : ∀ T, X T ≤ Y) (h : K.G Y (⨆ T, X T) = 0) :
    Tendsto (fun T => K.len (X T)) atTop (𝓝 (K.len Y)) := by
  have m : Monotone fun T => K.G.closure (X T) := fun T T' l => by simpa [Gauge.le_closure_iff] using mono T T' l
  have := tendsto_atTop_iInf (f := fun T => K.G Y (K.G.closure (X T))) fun _ _ l => K.G.anti_right (m l)
  rw [← K.G.iSup_right (i := 0) m.directed_le (K.ne_top l), K.G.zero_trans h (K.G.eq_zero (iSup_mono fun _ => K.G.le_closure _))] at this
  simpa [K.len_sub l (K.G.eq_zero (sub _))] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this).const_sub (K.len Y)

theorem nonzero_mono (l : D ≤ D') : (∃ f ∈ S.eqns A 1 D, f ≠ 0) → ∃ f ∈ S.eqns A 1 D', f ≠ 0 := fun ⟨f, m, ne⟩ =>
  let ⟨s, τ, _, e⟩ := IsDenom.theta (S := S) (sub_nonneg.2 l)
  ⟨_, ⟨by simpa using S.mul_mem s m.1, m.2.mul_left (S.poly_mem s)⟩, fun z => ne (by simpa [← mul_assoc, e] using congrArg (τ * ·) z)⟩

variable {K} in
theorem IsFlat.part (flat : K.IsFlat) (l : D ≤ D') (k : D'.1 < t) : K.G (K.part A θ D t) (K.part A θ D' t) = 0 :=
  flat.raise l k fun _ m _ x => ⟨by simpa using S.mul_mem m.1 x, m.2.mul_right (S.poly_mem x)⟩

theorem nonzero_of_len (p : 0 < K.len (K.part A 1 D t)) : ∃ f ∈ S.eqns A 1 D, f ≠ 0 := by
  contrapose! p
  rw [show K.part A 1 D t = ⊥ from bot_unique (iSup₂_le fun f m => by rintro _ ⟨_, -, rfl⟩; simp [p f m])]; simp [len]

variable {K} in
theorem IsFlat.colength (flat : K.IsFlat) (volumes : K.HasVolumes A) (dim : S.d ≠ 0) (onto : K.Onto (S.eqns A 1) t₀) (pos : 0 < t₀) (l : t₀ + 2 ≤ t) :
    K.G (K.Γ t) (K.ideal A t) = K.G (K.Γ (t₀ + 2)) (K.ideal A (t₀ + 2)) := by
  let ℓ (t) := (K.G (K.Γ t) (K.ideal A t)).toReal
  have bound {t} (l : t₀ ≤ t) : ℓ t ≤ K.len (K.Γ t₀) := by
    obtain ⟨a, p, rfl⟩ : ∃ a ≥ 0, a + t₀ = t := ⟨_, sub_nonneg.2 l, sub_add_cancel ..⟩
    refine ENNReal.toReal_mono (K.ne_top le_rfl) ?_
    grw [K.G.triangle, onto a p, zero_add, K.G.sup_self, ← K.G.map_le (K.act (S.theta (a, 0))) _ ⊥]; exact K.G.anti_right (by simp)
  have lim {t} (l : t₀ + 1 < t) : Tendsto (fun T => K.len (K.part A 1 (t₀ + 1, T) t)) atTop (𝓝 (S.vol * t ^ S.d - ℓ t)) := by
    simp only [ℓ, K.len_sub le_rfl (K.G.eq_zero (K.ideal_le t)), K.len_Γ (show 0 < t by linarith), sub_sub_cancel]
    exact K.tendsto_len (K.ideal_le t) (fun _ _ k => flat.part ⟨le_rfl, k⟩ l) (fun T => le_iSup_of_le (t₀ + 1, T) le_rfl) (flat.mumford onto pos le_rfl l)
  obtain ⟨u, big, lu⟩ := ((((tendsto_pow_atTop dim).const_mul_atTop S.vol_pos).eventually_gt_atTop (K.len (K.Γ t₀))).and (eventually_gt_atTop (t₀ + 1))).exists
  have ne := ((lim lu).eventually_const_lt (u := 0) (by linarith [bound (t := u) (by linarith)])).mono fun _ => K.nonzero_of_len
  obtain ⟨N, sub, C, -, markov⟩ := exists_markov S.d
  obtain ⟨a, p, rfl⟩ : ∃ a ≥ 0, a + (t₀ + 2) = t := ⟨_, sub_nonneg.2 l, sub_add_cancel ..⟩
  rw [← ENNReal.toReal_eq_toReal_iff' (K.ne_top le_rfl) (K.ne_top le_rfl), ← sub_eq_zero, ← abs_nonpos_iff]
  refine (ge_of_tendsto ((tendsto_id.const_div_atTop a).const_mul (C * (K.len (K.Γ t₀) + 1))) ((eventually_gt_atTop a).mono fun R lR => ?_)).trans (by simp)
  have pR := p.trans_lt lR
  let f (T x) := S.vol * (R * x + (t₀ + 2)) ^ S.d - K.len (K.part A 1 (t₀ + 1, T) (R * x + (t₀ + 2)))
  have one {x} (q : 0 ≤ x) : Tendsto (f · x) atTop (𝓝 (ℓ (R * x + (t₀ + 2)))) := by
    simpa only [sub_sub_cancel] using (lim (t := R * x + (t₀ + 2)) (by nlinarith)).const_sub (S.vol * (R * x + (t₀ + 2)) ^ S.d)
  have two {x} (q : 0 ≤ x) := ((one q).sub (one le_rfl)).abs
  refine le_trans (by simp [ℓ, mul_div_cancel₀ _ pR.ne']) (le_of_tendsto (two (div_nonneg p pR.le)) ?_)
  filter_upwards [ne, N.eventually_all.2 fun x m => (two (sub m).1.le).eventually_le_const ((abs_sub_le_of_nonneg_of_le ENNReal.toReal_nonneg
    (bound (by nlinarith [(sub m).1])) ENNReal.toReal_nonneg (bound (by simp))).trans_lt (lt_add_one _))] with T ne small
  refine markov (f T) (.sub ?_ ((volumes.form ne le_rfl).isPoly 1 0 0 0 1 R fun x m => ⟨by simp, by simp, by nlinarith [m.1], ?_⟩)) _
    (add_nonneg K.len_nonneg zero_le_one) small _ ⟨div_nonneg p pR.le, (div_le_one pR).2 lR.le⟩
  · exact IsForm.isPoly (V := fun _ _ t => S.vol * t ^ S.d) ⟨{(0, 0, S.d)}, fun _ => S.vol, by simp, by simp⟩ 0 0 0 0 (t₀ + 2) R fun x m =>
      ⟨by simp, by simp, by nlinarith [m.1], rfl⟩
  · rw [volumes.self ne (by simp) (by simp) (by dsimp; nlinarith [m.1])]; congr 2 <;> simp; ring

structure Large (A : Set (Label n)) (μ t₀ t₁ : ℝ) : Prop where
  flat : K.IsFlat
  volumes : K.HasVolumes A
  dim : S.d ≠ 0
  pos : 0 < t₀
  le : t₀ + 1 ≤ t₁
  onto : ∃ t > 0, t < t₀ ∧ K.Onto (S.eqns A 1) t
  rank : ∀ t ≥ t₀, K.G (K.Γ t) (K.ideal A t) = K.G (K.Γ t₀) (K.ideal A t₀)
  eq : (K.G (K.Γ t₀) (K.ideal A t₀)).toReal = μ
  big : μ + 2 ≤ S.vol * (2 * t₁) ^ S.d

namespace Large
variable {K} {μ : ℝ} (h : K.Large A μ t₀ t₁)
include h

theorem pos₁ : 0 < t₁ := by linarith [h.pos, h.le]

theorem len_ideal (l : t₀ ≤ t) : K.len (K.ideal A t) = S.vol * t ^ S.d - μ := by
  rw [← h.eq, ← h.rank t l, K.len_sub le_rfl (K.G.eq_zero (K.ideal_le t)), K.len_Γ (h.pos.trans_le l), sub_sub_cancel]

theorem tendsto_one (l : t₁ < t) : Tendsto (fun T => K.len (K.part A 1 (t₁, T) t)) atTop (𝓝 (S.vol * t ^ S.d - μ)) :=
  h.len_ideal (t := t) (by linarith [h.le]) ▸ K.tendsto_len (K.ideal_le t) (fun _ _ k => h.flat.part ⟨le_rfl, k⟩ l) (fun T => le_iSup_of_le (t₁, T) le_rfl)
    (let ⟨_, p, _, onto⟩ := h.onto; h.flat.mumford onto p (by linarith [h.le]) l)

theorem nonzero : ∀ᶠ T in atTop, ∃ f ∈ S.eqns A 1 (t₁, T), f ≠ 0 :=
  ((h.tendsto_one (lt_two_mul_self h.pos₁)).eventually_const_lt (u := 0) (by linarith [h.big])).mono fun _ => K.nonzero_of_len

theorem scale (ne : ∃ f ∈ S.eqns A 1 D, f ≠ 0) (p : 0 < s) (l : s * D.1 < t) : K.len (K.part A s (s • D) t) = s ^ S.d * K.len (K.part A 1 D (t / s)) := by
  have q := (lt_div_iff₀' p).2 l
  have := (h.volumes.form ne le_rfl).scale p zero_le_one le_rfl (sub_pos.2 q)
  rw [MulZeroClass.mul_zero, mul_one, show s * D.1 + 0 * D.1 + s * (t / s - D.1) = t by field_simp; ring, show 1 * D.1 + 0 * D.1 + (t / s - D.1) = t / s by ring,
    h.volumes.self ne p.le le_rfl (by simpa), h.volumes.self ne zero_le_one le_rfl (by simpa)] at this
  simpa using this

theorem len_part_le (ne : ∃ f ∈ S.eqns A 1 (t₁, T), f ≠ 0) (p : 0 < s) (le : s • (t₁, T) ≤ D) (l : D.1 < t) : K.len (K.part A s D t) ≤ S.vol * t ^ S.d - μ * s ^ S.d := by
  obtain ⟨D, rfl⟩ : ∃ E, s • E = D := ⟨_, smul_inv_smul₀ p.ne' D⟩
  rw [smul_le_smul_iff_of_pos_left p] at le
  grw [h.scale (nonzero_mono le ne) p l, K.len_mono (Z := K.part A 1 D (t / s)) (K.ideal_le (A := A) _) (K.G.eq_zero (le_iSup_of_le D le_rfl)),
    h.len_ideal (by linarith [h.le, le.1, (lt_div_iff₀' p).2 l]), div_pow]
  exact le_of_eq (by field_simp)

theorem tendsto_part (p : 0 < s) (l : s * t₁ < t) : Tendsto (fun T => K.len (K.part A s (s • (t₁, T)) t)) atTop (𝓝 (S.vol * t ^ S.d - μ * s ^ S.d)) := by
  convert ((h.tendsto_one ((lt_div_iff₀' p).2 l)).const_mul (s ^ S.d)).congr' (h.nonzero.mono fun T ne => (h.scale ne p l).symm) using 2
  rw [div_pow]; field_simp

theorem generates (p : 0 < s) (l : s * t₁ < t) : K.G (K.span (S.eqns A s) t) (⨆ T, K.part A s (s • (t₁, T)) t) = 0 := by
  refine K.G.iSup_eq_zero.2 fun D => (lt_or_ge D.1 t).elim (fun k => ?_) fun l => by simp [mul, K.eq_bot (sub_nonpos.2 l)]
  refine nonpos_iff_eq_zero.1 ((ENNReal.toReal_le_toReal (K.ne_top K.part_le) ENNReal.zero_ne_top).1 ?_)
  refine (ge_of_tendsto ((h.tendsto_part p l).const_sub _) (h.nonzero.mono fun T ne => ?_)).trans (sub_self _).le
  have lt : (D ⊔ s • (t₁, T)).1 < t := max_lt k l
  grw [← h.len_part_le ne p le_sup_right lt, ← K.len_sub K.part_le (h.flat.part le_sup_right lt)]
  exact ENNReal.toReal_mono (K.ne_top K.part_le) ((K.G.triangle ..).trans
    ((add_le_add (h.flat.part le_sup_left lt).le (K.G.anti_right (le_iSup_of_le T le_rfl))).trans (zero_add _).le))

theorem tendsto_both (p : 0 < δ) (l : δ * t₁ < t - D.1) :
    Tendsto (fun T => K.len (K.both A θ D δ (δ • (t₁, T)) t)) atTop (𝓝 (K.len (K.mul (S.eqns A θ D) (K.span (S.eqns A δ) (t - D.1))))) :=
  K.tendsto_len (K.eqns_le (K.span_le (fun _ _ => And.left) _)) (fun _ _ k => K.mul_zero (h.flat.part (by gcongr) l) _)
    (fun _ => K.mul_mono le_rfl (le_iSup_of_le _ le_rfl)) <| K.G.zero_trans (K.mul_zero (h.generates p l) _) <| K.G.eq_zero <|
      iSup₂_le fun _ m => (Submodule.map_iSup ..).trans_le (iSup_mono fun _ => K.le_mul m)

theorem near (p : 0 < ε) : ∀ᶠ T in atTop, ∀ s ∈ Set.Ioc (0 : ℝ) 1, S.vol * (2 * t₁) ^ S.d - μ * s ^ S.d - K.len (K.part A s (s • (t₁, T)) (2 * t₁)) ≤ ε * s := by
  have q := h.pos₁
  obtain ⟨N, sub, C, pC, markov⟩ := exists_markov S.d
  filter_upwards [h.nonzero, N.eventually_all.2 fun s m => (h.tendsto_part (t := 2 * t₁) (sub m).1 (by nlinarith [(sub m).2])).eventually
    (eventually_abs_sub_lt _ (div_pos p pC))] with T ne small s m
  have zero : K.len (K.part A 0 0 (2 * t₁)) = S.vol * (2 * t₁) ^ S.d := by
    rw [← K.len_Γ (by positivity), K.part_le.antisymm fun ξ m => K.le_mul (F := S.eqns A 0 0) ⟨S.one_mem, .of_poly (one_mem _)⟩ ⟨ξ, by simpa, one_smul ..⟩]
  have := markov _ ((isPoly_pow (S.vol * (2 * t₁) ^ S.d) μ).sub <|
    (h.volumes.form ne le_rfl).isPoly (f := fun s => K.len (K.part A s (s • (t₁, T)) (2 * t₁))) 0 1 0 0 (2 * t₁) (-t₁) fun s m =>
      ⟨by simpa using m.1, by simp, by nlinarith [m.2], by
        rw [h.volumes.self ne (by simpa using m.1) (by simp) (by dsimp; nlinarith [m.2])]; congr 2 <;> simp; ring⟩) _ (div_pos p pC).le
  simp only [zero_smul, zero, zero_pow h.dim, MulZeroClass.mul_zero, sub_zero, sub_self, mul_div_cancel₀ _ pC.ne'] at this
  exact le_of_abs_le (this (fun s m => (abs_sub_comm ..).trans_le (small s m).le) s ⟨m.1.le, m.2⟩)

theorem mixed (p : 0 < ε) : ∀ᶠ T in atTop, ∀ θ ≥ (0 : ℝ), ∀ δ > (0 : ℝ), θ + δ ≤ 1 → ∀ T' ≥ T,
    K.len (K.both A θ (θ • (t₁, T)) δ (δ • (t₁, T')) (2 * t₁)) - K.len (K.both A θ (θ • (t₁, T)) δ (δ • (t₁, T)) (2 * t₁)) ≤ ε * δ := by
  have q := h.pos₁
  obtain ⟨N, sub, C, pC, markov⟩ := exists_markov S.d
  filter_upwards [h.nonzero, h.near (div_pos p pC)] with T ne near θ pθ δ pδ one T' le
  obtain ⟨s, rfl⟩ : ∃ s, s - δ = θ := ⟨_, add_sub_cancel_right ..⟩
  rw [sub_add_cancel] at one
  have ps : 0 < s := by linarith
  have self {δ} (x : 0 ≤ δ) (y : δ ≤ s) := h.volumes.self (t := 2 * t₁) ne (sub_nonneg.2 y) x (by dsimp; nlinarith)
  simp only [sub_add_cancel] at self
  have := markov _ ((h.volumes.form (D' := (t₁, T')) ne ⟨le_rfl, le⟩).isPoly
    (f := fun x => K.len (K.both A (s - s * x) ((s - s * x) • (t₁, T)) (s * x) ((s * x) • (t₁, T')) (2 * t₁))) s (-s) 0 s (2 * t₁ - s * t₁) 0 fun x m =>
      ⟨by nlinarith [m.2], by nlinarith [m.1], by nlinarith, by rw [add_zero, show -s * x + s = s - s * x by ring]; congr 2; dsimp; ring⟩) (ε / C * s) (by positivity)
  have zero := self le_rfl ps.le
  simp only [MulZeroClass.mul_zero, zero_smul] at this zero
  rw [zero] at this
  replace this := le_of_abs_le <| this (fun x m => ?_) (δ / s) ⟨by positivity, (div_le_one ps).2 (by linarith)⟩
  · rw [mul_div_cancel₀ _ ps.ne'] at this
    rw [self pδ.le (by linarith)]; exact this.trans_eq (by field_simp)
  have lo := (mul_pos ps (sub m).1).le
  have hi := mul_le_of_le_one_right ps.le (sub m).2
  generalize s * x = u at lo hi
  rw [abs_of_nonneg (sub_nonneg.2 ((self lo hi).ge.trans (K.len_mono K.both_le (K.mul_zero (h.flat.part (by gcongr) (by dsimp; nlinarith)) _))))]
  refine le_trans (sub_le_sub_right ?_ _) (near s ⟨ps, one⟩)
  refine le_trans (K.len_mono K.part_le (K.G.eq_zero ?_)) (h.len_part_le (D := (s - u) • (t₁, T) + u • (t₁, T')) ne ps
    (by constructor <;> dsimp <;> nlinarith) (by dsimp; nlinarith))
  exact K.both_le_part.trans_eq (by rw [sub_add_cancel])

theorem lipschitz : ∃ C > 0, ∀ᶠ T in atTop, ∀ θ ≥ (0 : ℝ), ∀ δ ≥ (0 : ℝ), θ + δ ≤ 1 → ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ T' ≥ T,
    K.len (K.both A θ (θ • (t₁, T)) δ (δ • (t₁, T')) (2 * t₁)) - K.len (K.both A θ (θ • (t₁, T)) (1 / 2 * x + δ) ((1 / 2 * x + δ) • (t₁, T')) (2 * t₁)) ≤ C * x := by
  have q := h.pos₁; have := S.vol_pos
  obtain ⟨N, -, C, pC, markov⟩ := exists_markov S.d
  refine ⟨C * (S.vol * (2 * t₁) ^ S.d), by positivity, h.nonzero.mono fun T ne θ pθ δ pδ one x m T' le => ?_⟩
  have bound {X} (l : X ≤ K.Γ (2 * t₁)) := (K.len_mono le_rfl (K.G.eq_zero l)).trans_eq (K.len_Γ (by positivity))
  have := markov _ ((h.volumes.form (D' := (t₁, T')) ne ⟨le_rfl, le⟩).isPoly
    (f := fun x => K.len (K.both A θ (θ • (t₁, T)) (1 / 2 * x + δ) ((1 / 2 * x + δ) • (t₁, T')) (2 * t₁))) θ 0 δ (1 / 2) ((2 - θ - δ) * t₁) (-t₁ / 2) fun x m =>
      ⟨by simpa, by linarith [m.1], by nlinarith [m.2], by rw [zero_mul, zero_add]; congr 2; dsimp; ring⟩) (S.vol * (2 * t₁) ^ S.d) (by positivity)
    (fun _ _ => abs_sub_le_of_nonneg_of_le K.len_nonneg (bound K.both_le) K.len_nonneg (bound K.both_le)) x m
  rw [MulZeroClass.mul_zero, zero_add, abs_sub_comm] at this
  exact le_of_abs_le this

end Large
end FormsAsCovers.Blur.Diagonal.Fibre

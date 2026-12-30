import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.SoundFrames.NoCommonZero
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Geometry
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Flatness.TriangularRank

noncomputable section
namespace FormsAsCovers.Blur.Sound
open GaussianFoundations.Laurent QuaternionForms Filter Topology FormsAsCovers.Blur.True
open Grand.Variety (late Consts)
open Model (slow along)
open scoped ENNReal Pointwise

section
variable {F ι : Type} [OpField F] (s s' : UltraPower F late)

def delay (k : ℕ → ℕ) (s : UltraPower F late) : UltraPower F late := .mk late ((UltraPower.mk_surjective late s).choose ∘ k)

theorem tendsto_comp {a : ℕ → ℝ} {c} (h : Tendsto a late (𝓝 c)) : ∀ᶠ k in slow, Tendsto (a ∘ k) late (𝓝 c) :=
  Model.tendsto_slow_nhds (g := fun n _ => a n) (fun _ => tendsto_const_nhds) h

theorem delay_mk (a : ℕ → F) : ∀ᶠ k in slow, delay k (.mk late a) = .mk late (a ∘ k) :=
  (tendsto_comp ((UltraPower.mk_eq_mk late).1 (UltraPower.mk_surjective late (.mk late a)).choose_spec)).mono fun _ => (UltraPower.mk_eq_mk late).2

theorem delay_op (f : F → F → F) (g : UltraPower F late → UltraPower F late → UltraPower F late)
    (e : ∀ a b, g (.mk late a) (.mk late b) = .mk late fun n => f (a n) (b n)) : ∀ᶠ k in slow, delay k (g s s') = g (delay k s) (delay k s') := by
  obtain ⟨a, rfl⟩ := UltraPower.mk_surjective late s; obtain ⟨b, rfl⟩ := UltraPower.mk_surjective late s'
  filter_upwards [delay_mk a, delay_mk b, delay_mk fun n => f (a n) (b n)] with k x y z
  rw [x, y, e, e, z]; rfl

theorem delay_add : ∀ᶠ k in slow, delay k (s + s') = delay k s + delay k s' := delay_op s s' (· + ·) (· + ·) fun _ _ => (map_add ..).symm
theorem delay_mul : ∀ᶠ k in slow, delay k (s * s') = delay k s * delay k s' := delay_op s s' (· * ·) (· * ·) fun _ _ => (map_mul ..).symm

theorem delay_move (j) : ∀ᶠ k in slow, delay k (moveHom j s) = moveHom j (delay k s) := delay_op s s (fun a _ => move j a) (fun a _ => move j a) fun a _ =>
  (map_move j (UltraPower.mk late) (fun _ _ => (UltraPower.smul_mk ..).symm) a).symm.trans (congrArg _ (funext fun n => map_move j (fun a : ℕ → F => a n) (fun _ _ => rfl) a))

theorem delay_diag (a : F) : ∀ᶠ k in slow, delay k (.diag late a) = .diag late a := delay_mk fun _ => a

theorem delay_sum (S : Finset ι) (s : ι → UltraPower F late) : ∀ᶠ k in slow, delay k (∑ i ∈ S, s i) = ∑ i ∈ S, delay k (s i) := by
  induction S using Finset.cons_induction with
  | empty => simpa using delay_diag (0 : F)
  | cons i S _ h => filter_upwards [h, delay_add (s i) (∑ i ∈ S, s i)] with k a b; simp [a, b]

theorem norm_delay : ∀ᶠ k in slow, ‖delay k s‖ = ‖s‖ := by
  obtain ⟨a, rfl⟩ := UltraPower.mk_surjective late s
  filter_upwards [delay_mk a, tendsto_comp (UltraPower.tendsto_rank late a)] with k e t using e ▸ tendsto_nhds_unique (UltraPower.tendsto_rank ..) t


end

variable {K σ ι 𝔾 : Type} [OpField K] [Fintype σ] [Fintype ι] {d : ℕ} [NeZero d] (X : Polarised K σ d) {r : ℝ} {s : X.Lim}

theorem Rk_delay {b : ι → X.Lim} {t t' : σ → ℚ} (z : 0 ≤ r) (h : Rk (X.tower.im s (real t)) (X.tower.image b fun _ => real t') ≤ .ofReal r) :
    ∀ᶠ k in slow, Rk (X.tower.im (delay k s) (real t)) (X.tower.image (delay k <| b ·) fun _ => real t') ≤ .ofReal r := by
  obtain ⟨a, rfl⟩ := UltraPower.mk_surjective late s
  obtain ⟨b, rfl⟩ := Model.exists_terms b
  simp only [← X.tower.image_unit, X.tower.Rk_le_iff z, approx_rat] at h
  have : ∀ᶠ k in slow, ∀ ε > 0, ∀ᶠ m in late, ∀ᶠ i in late,
      Close K ε (X.tower.κ i * (r + ε)) (X.tower.row (fun _ : Unit => a (k m)) (fun _ => t) i) (X.tower.row (b · (k m)) (fun _ => t') i) :=
    Model.eventually_pos (fun ε p => Model.eventually_slow ((h ε p).mono fun _ l => .of_forall fun _ => l))
      fun k ε δ l h => h.mono fun _ h => h.mono fun _ h => h.weaken l (by gcongr)
  filter_upwards [this, delay_mk a, eventually_all.2 fun j => delay_mk (b j)] with k h x y
  simp only [x, y, ← X.tower.image_unit, X.tower.Rk_le_iff z, approx_rat]; exact h

theorem delay_mem {t : ℕ} (m : s ∈ sec X.Lim t) : ∀ᶠ k in slow, delay k s ∈ sec X.Lim t := by
  have add (e : σ → ℚ) : real (fun j => t + e j) = Function.const σ (t : ℝ) + real e := by ext; simp [real]
  filter_upwards [delay_diag (1 : X.F), eventually_countable_forall.2 fun e : σ → ℚ => Rk_delay X (s := s) (b := fun _ : Unit => 1) (t := e) (t' := fun j => t + e j) le_rfl
    (by simpa [add] using Rk.eq_zero (X.tower.mem_𝒜.1 m _))] with k one l
  rw [map_one] at one
  exact X.tower.mem_of_rat fun e _ => X.tower.saturated_Γ _ (by simpa [one, add] using l e)

theorem delay_const (m : s ∈ consts X.Lim) : ∀ᶠ k in slow, delay k s ∈ consts X.Lim := by
  obtain ⟨c, rfl⟩ := m
  obtain ⟨c, rfl⟩ := UltraPower.mk_surjective late c
  exact (delay_mk fun n => Grand.Variety.emb K X.F (c n)).mono fun k e =>
    ⟨_, (Grand.Variety.emb_mk (c ∘ k)).trans (e.symm.trans (congrArg _ (Grand.Variety.emb_mk c).symm))⟩

theorem corank_delay {b : ι → X.Lim} {t t' : ℚ} (z : 0 ≤ r) (h : X.geometry.G (X.geometry.Γ t) (⨆ j, X.geometry.im (b j) t') ≤ .ofReal r) :
    ∀ᶠ k in slow, X.geometry.G (X.geometry.Γ t) (⨆ j, X.geometry.im (delay k (b j)) t') ≤ .ofReal r := by
  filter_upwards [delay_diag (1 : X.F), Rk_delay X (s := 1) (b := b) (t := fun _ => t) (t' := fun _ => t') z (by rw [X.tower.im_one]; exact h)] with k one l
  rw [map_one] at one; rw [one, X.tower.im_one] at l; exact l

theorem rel_smul {R : Type} [Sections R] [Group 𝔾] [MulSemiringAction 𝔾 R] {Y : Space R} (sym : Y.Symmetric 𝔾) (g : 𝔾) {s : R} {b : ι → R} {w : ℝ}
    (x : s ∈ sec R w) (y : ∀ j, b j ∈ sec R w) (t) : Y.G (Y.im (g • s) t) (⨆ j, Y.im (g • b j) t) = Y.G (Y.im s t) (⨆ j, Y.im (b j) t) := by
  have := sym.len g (s := fun j : Option ι => j.elim s b) t (Option.forall.2 ⟨x, y⟩)
  simp only [iSup_option, Option.elim, sup_comm (Y.im _ t)] at this
  rw [Y.len_sup (iSup_le fun j => Y.im_le (y j) t) (Y.im_le x t), Y.len_sup (iSup_le fun j => Y.im_le (sym.sec g (y j)) t) (Y.im_le (sym.sec g x) t), sym.len g t y] at this
  exact (ENNReal.toReal_eq_toReal_iff' (Y.ne_top (Y.im_le (sym.sec g x) t)) (Y.ne_top (Y.im_le x t))).1 (add_left_cancel this)

theorem exists_term {R : Type} [Sections R] (Y : Geometry R) {x : ι → ℕ → R} {w t : ℝ} (m : ∀ j n, x j n ∈ sec R w) (r) :
    ∀ᶠ L in Y.limits, Y.G (Y.Γ (w + t)) (⨆ j, Y.im (L (x j)) t) < r → ∃ n, Y.G (Y.Γ (w + t)) (⨆ j, Y.im (x j n) t) < r := by
  have eq {s : ι → R} (m : ∀ j, s j ∈ sec R w) : Y.G (Y.Γ (w + t)) (⨆ j, Y.im (s j) t) = .ofReal (Y.len (Y.Γ (w + t)) - Y.len (⨆ j, Y.im (s j) t)) := by
    have le := iSup_le fun j => Y.im_le (m j) t
    have := Y.len_sup le le_rfl
    rw [sup_eq_right.2 le] at this
    rw [this, add_sub_cancel_left, ENNReal.ofReal_toReal (Y.ne_top le_rfl)]
  filter_upwards [Y.lim_len t m, eventually_all.2 fun j => Y.lim_sec (m j)] with L lim mem lt
  simp only [eq (m · _)]
  exact ((ENNReal.tendsto_ofReal (lim.const_sub _)).eventually_lt_const (eq mem ▸ lt)).exists

variable [Group 𝔾] [A : X.Acts 𝔾]

theorem delay_smul (g : ℕ → 𝔾) (s : X.Lim) : ∀ᶠ k in slow, delay k (g • s) = (g ∘ k) • (delay k s : X.Lim) ∧ along k (fun n => Function.const ℕ (g n) • s) = (g ∘ k) • s := by
  obtain ⟨a, rfl⟩ := UltraPower.mk_surjective late s
  filter_upwards [delay_mk a, delay_mk fun n => A.hom (g n) (a n), Model.along_mk fun n m => A.hom (g n) (a m)] with k x y z
  simp only [x, X.smul_mk]; exact ⟨y, z⟩

variable [Nonempty σ] {X}

set_option maxHeartbeats 600000 in
theorem generates_of_delay {C ρ : ℝ} (hom : X.geometry.Uniform (ℕ → 𝔾) C) {w t : ℚ} (pos : 0 < (w : ℝ)) (large : C * w ≤ w + t) {𝓕 : Filter X.Lim} (deg : ↑(sec X.Lim w) ∈ 𝓕)
    (inv : ∀ g : 𝔾, Tendsto (Function.const ℕ g • ·) 𝓕 𝓕) (ρ₀ : 0 < ρ) (many : ∀ T ∈ 𝓕, ∃ τ ∈ sec X.Lim w, ρ ≤ ‖τ‖ ∧ ∀ᶠ k in slow, delay k τ ∈ T) {S} (m : S ∈ 𝓕) :
    X.geometry.G (X.geometry.Γ (w + t)) (span X.geometry.toSpace S t) = 0 := by
  have sym := (X.symmetric 𝔾).1
  have corank := @corank_delay K σ
  have lim : X.geometry.limits = slow.map along := rfl
  replace corank (N) := @corank (Fin N) _ _ _ d _ X
  generalize X.geometry = Y at *
  refine generates sym deg _ inv (fun r p => ?_) m
  obtain ⟨ε, -, ε₀, lt⟩ := ENNReal.lt_iff_exists_real_btwn.1 (ENNReal.half_pos p.ne')
  rw [ENNReal.ofReal_pos] at ε₀
  obtain ⟨N, hom⟩ := hom pos large (lt_min ε₀ ρ₀)
  obtain ⟨δ, δ₀, small⟩ := ENNReal.exists_nnreal_pos_mul_lt (ENNReal.natCast_ne_top N) (ENNReal.half_pos p.ne').ne'
  refine ⟨N, fun T mem sub => ?_⟩
  obtain ⟨τ, x, big, tame⟩ := many T mem
  obtain ⟨g, c, gen⟩ := hom τ x (min_le_of_right_le big)
  obtain ⟨F, near⟩ := exists_finset Y.G (Y.ne_top (span_le Y.toSpace sub)) ((Y.G.self (span Y.toSpace T t)).trans_lt (ENNReal.coe_pos.2 δ₀))
  have row (p : F) : (p.1.1 * p.1.2 : X.Lim) ∈ sec X.Lim w := const_mul_mem p.1.1.2 (sub p.1.2.2)
  have := corank N (b := fun i => g i • (c i * τ)) (t := w + t) (t' := t) ε₀.le (by
    simpa only [smul_mul', sym.const _ (c _).2, Rat.cast_add] using gen.trans (ENNReal.ofReal_le_ofReal (min_le_left ..)))
  refine (eventually_const (f := slow)).1 ?_
  filter_upwards [this, tame, eventually_all.2 fun i => (delay_smul X (g i) (c i * τ)).and ((delay_mul (c i).1 τ).and (delay_const X (c i).2)),
    eventually_all.2 fun q : Fin N × F => delay_smul X (g q.1) (q.2.1.1 * q.2.1.2),
    eventually_map.1 (lim ▸ exists_term Y (t := t) (fun (q : Fin N × F) n => sym.sec (Function.const ℕ (g q.1 n)) (row q.2)) r)] with k gen tame e f term
  rw [Rat.cast_add] at gen
  obtain ⟨n, lt⟩ := term (by
    refine (Y.G.triangle _ _ _).trans_lt ((ENNReal.add_lt_add (gen.trans_lt lt) (lt_of_le_of_lt ?_ small)).trans_eq (ENNReal.add_halves r))
    refine (Y.G.iSup_le_sum ..).trans ((Finset.sum_le_card_nsmul _ _ (δ : ℝ≥0∞) fun i _ => ?_).trans_eq (by simp [mul_comm]))
    rw [(e i).1.1, (e i).2.1]
    refine le_trans (Y.G.anti_right (iSup_le fun p => le_iSup_of_le (i, p) (by rw [(f (i, p)).2]))) ((rel_smul sym (g i ∘ k) (const_mul_mem (e i).2.2 (sub tame)) row t).trans_le ?_)
    exact (Y.G.mono_left (le_iSup (fun p : consts X.Lim × T => Y.im (p.1 * p.2) t) (⟨_, (e i).2.2⟩, ⟨_, tame⟩))).trans near.le)
  refine ⟨(g · n), le_trans (Y.G.anti_right (iSup_le fun q => ?_)) lt.le⟩
  refine le_iSup_of_le q.1 ?_
  unfold span
  refine le_iSup_of_le (q.2.1.1, ⟨_, Set.smul_mem_smul_set q.2.1.2.2⟩) ?_
  rw [smul_mul', sym.const _ q.2.1.1.2]

end FormsAsCovers.Blur.Sound

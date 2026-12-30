import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.UpperBound
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.LowerBound
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.DegreeExchange
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.Defs

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Formula
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology
open scoped ENNReal NNReal
variable {R 𝔾 ℒ : Type} [Sections R] [Group 𝔾] [MulSemiringAction 𝔾 R] [Preorder ℒ] {v r x : ℝ} {d : ℕ} {C a k t τ θ T D : ℚ} {c : ℝ≥0}
  {Ω : ℒ → Type} [∀ l, Fintype (Ω l)] {I I₀ : ∀ l, Ω l → Set (ℝ × R)} {Y : Geometry R}

variable (𝔾 Y) in
structure Sized (C : ℚ) (v : ℝ) (d : ℕ) : Prop extends Nice 𝔾 Y C where
  one : 1 ≤ C
  pv : 0 < v
  vol {t : ℝ} : 0 < t → Y.len (Y.Γ t) = v * t ^ d

theorem Sized.im (h : Sized 𝔾 Y C v d) {e} (const : e ∈ consts R) (p : 0 < x) : Y.G (Y.im e x) ⊥ = .ofReal (‖e‖ * (v * x ^ d)) := by
  rw [← h.vol p, ← Y.len_const const, Space.len, ENNReal.ofReal_toReal (Y.ne_top (Y.im_le (const_mem const) x))]

namespace System

theorem Factors.le_liminf {N : ThickModuleData Y.toSpace} {F r} (h : Factors I N T F r) :
    N.G (N.M.part T ⊓ F) (⨆ l, ⨅ c, N.cl (I l c) T) + r ≤ liminf (fun l => ∑ c, N.quo (I l c) T) atTop :=
  ENNReal.le_of_forall_pos_le_add fun ε p _ => tsub_le_iff_right.1 <| le_liminf_of_le (h := (h.rank ε (by simpa)).mono fun l k =>
    tsub_le_iff_right.2 (k.trans' (add_le_add (N.G.anti_right (le_iSup (fun l => ⨅ c, N.cl (I l c) T) l)) le_rfl)))

variable [Countable ℒ] [IsDirectedOrder ℒ] [Nonempty ℒ] {S : System I Y.toSpace} (h : Sized 𝔾 Y C v d) (moves : ∀ g : 𝔾, S.Moves g)
include h moves

theorem bounded {B} (grows : Grows Y.toSpace k B) (pk : 0 ≤ k) (lt : a < D) (pos : 0 < τ) (one : r ≤ 1) (count : S.len τ < .ofReal (r * (v * τ ^ d))) :
    ∀ᶠ N : ThickModuleData Y.toSpace in largeRingFilter _, (∀ g ∈ N.𝒢, C * τ ≤ a - g ∧ D - a ≤ k * (a - g)) →
      ∀ ε > 0, ∀ᶠ l in atTop, ∑ c, N.quo (I l c) D ≤ B * (B * (.ofReal r * N.quo ∅ a)) + ε := by
  have pos : (0 : ℝ) < τ := mod_cast pos
  have size := mul_pos h.pv (pow_pos pos d)
  obtain ⟨q, low, high⟩ := exists_rat_btwn ((div_lt_iff₀ size).2 (ENNReal.toReal_lt_of_lt_ofReal count))
  obtain ⟨e, idem, rank, cut, cut'⟩ := exists_cuts Y.toSpace (r := q) (mod_cast (low.le.trans' (by positivity) : (0 : ℝ) ≤ q)) (mod_cast high.le.trans one)
  obtain ⟨u, mem, source, gen⟩ := h.exists_generator (T := C * τ) (fun g _ _ _ m x t r => ((moves g).partner h.toNice m x t r).imp fun _ k =>
    ⟨k.1, k.2.1, (coker_le_iff m.1 k.1.1).1 k.2.2⟩) S.isGens S.gens cut.1 idem pos le_rfl (cast_mem _) (mul_mem (cast_mem _) (cast_mem _))
      (by rw [h.im cut.1 pos, rank]; exact (ENNReal.lt_ofReal_iff_toReal_lt count.ne_top).2 ((div_lt_iff₀ size).1 low))
  have spans : S.Spans u (C * τ) := ⟨mem, mul_pos h.pos pos, (spans_iff mem).2 gen⟩
  filter_upwards [spans.upper h.toNice (.single (const_mem cut'.1) (zero_mem _)) (.of_gens mem.1 (by simpa)) grows pk lt,
    cut.2 a, ThickModuleData.has (const_mem cut.1)] with N upper small has low ε p
  refine (upper (fun g m => ⟨mod_cast (low g m).1, (low g m).2⟩) ε p).mono fun l le => le.trans ?_
  gcongr _ * (_ * ?_) + _
  grw [← high, ← small]
  refine (N.G.mono_left ?_).trans ((N.G.sup_self ..).trans_le (N.G.anti_right (ThickModuleData.cl_mono (Set.empty_subset {(0, 1 - e)}))))
  rintro _ ⟨ξ, m, rfl⟩
  exact Submodule.mem_sup.2 ⟨_, ⟨ξ, m, rfl⟩, _, ThickModuleData.im_le (I := {(0, 1 - e)}) rfl (add_zero _) ⟨ξ, m, rfl⟩, by simp [N.thick.map_sub (N.𝓡.one_mem' a) (has.mem (add_zero _))]⟩

theorem presents_of_small {q : ℚ} (pos : 0 < τ) (e : C * τ = a) (pT : 0 < T) (pq : q ∈ Set.Icc 0 1) (count : S.len τ < .ofReal (q * (v * τ ^ d)))
    (small : q * (T + a + τ) ^ d < τ ^ d) : ∃ e ∈ consts R, e * e = e ∧ ∃ E ∈ sec R (T + a), ∀ g : 𝔾, ∃ u, S.Presents u {((T + a : ℝ), g • E), (0, 1 - e)} a (T + a) a := by
  have pos : (0 : ℝ) < τ := mod_cast pos
  have pT : (0 : ℝ) < T := mod_cast pT
  have e : (C * τ : ℝ) = a := mod_cast e
  have pa := e ▸ mul_pos h.pos pos
  obtain ⟨c, idem, rank, cut, -⟩ := exists_cuts Y.toSpace pq.1 pq.2
  refine ⟨c, cut.1, idem, (exists_presents h.toNice moves cut.1 idem (one_mem _) (mul_one _) pos pos e.le e.le (by linarith)
    ⟨cast_mem _, cast_mem _, add_mem (cast_mem T) (cast_mem a)⟩ (by rwa [h.im cut.1 pos, rank]) (lt_of_lt_of_le ?_ le_self_add)).imp fun _ k => ⟨k.1, k.2.2⟩⟩
  rw [h.im cut.1 (by positivity), h.im (one_mem _) pos, rank, norm_one, one_mul, ENNReal.ofReal_lt_ofReal_iff (mul_pos h.pv (pow_pos pos d)), mul_left_comm]
  exact mul_lt_mul_of_pos_left (mod_cast small) h.pv

theorem formula {q : ℚ} (pos : 0 < τ) (e : C * τ = a) (pT : 0 < T) (pq : q ∈ Set.Icc 0 1) (count : S.len τ < .ofReal (q * (v * τ ^ d))) (small : q * (T + a + τ) ^ d < τ ^ d)
    (forms : HasForms Y θ c) (grows : Grows Y.toSpace k (1 + c)) (narrow : 2 * a ≤ θ * T) (narrow' : a ≤ k * T) :
    ∃ f : Formula R, (f.src = 2 * a ∧ f.tgt = T + 3 * a) ∧ f.Over (sections R) T ∧ ∀ᶠ N : ThickModuleData Y.toSpace in largeRingFilter _, N.𝒢 = {0} → (∀ l, N.M.bot T ⊔ N.M.top T ⊓ ⨅ c, N.cl (I l c) T ≤ N.G.closure (f.val N.M T)) ∧
      N.G (N.M.part T ⊓ f.val N.M T) (⨆ l, ⨅ c, N.cl (I l c) T) + liminf (fun l => ∑ c, N.quo (I l c) (T + 4 * a)) atTop ≤
        (1 + c) ^ 3 * liminf (fun l => ∑ c, N.quo (I l c) T) atTop := by
  have pa : 0 < a := by nlinarith [h.one]
  have pk := pos_of_mul_pos_left (pa.trans_le narrow') pT.le
  obtain ⟨e, const, idem, E, mE, p⟩ := presents_of_small h moves pos e pT pq count small
  obtain ⟨u, p⟩ := p 1
  rw [one_smul] at p
  obtain ⟨L, mL, factors⟩ := forms p pT narrow
  refine ⟨⟨2 * a, T + 3 * a, e * L, e * E⟩, ⟨rfl, rfl⟩, ⟨sec_mul (const_mem const) mL (by simp), sec_mul (const_mem const) mE (by push_cast; ring)⟩, ?_⟩
  filter_upwards [factors, p.upper h.toNice p.gens p.takes (a := T + 3 * a) (D := T + 4 * a) grows pk.le (by linarith), ThickModuleData.has (const_mem const), ThickModuleData.has mL, ThickModuleData.has mE]
    with N factors upper he hL hE eq
  obtain ⟨r, factors, rank⟩ := factors (by simpa [eq] using pa.le)
  replace he : e ∈ N.𝓡.sec (T + 3 * a - (T + 3 * a)) := he.mem
  replace hE : E ∈ N.𝓡.sec (T + 3 * a - 2 * a) := hE.mem
  replace hL : L ∈ N.𝓡.sec (T + 3 * a - T) := hL.mem
  simp only [Formula.val, N.G.closure_comap, N.thick.mul he hL, Module.End.mul_eq_comp, Submodule.comap_comp]
  refine ⟨fun l => (sup_le (fun _ m => ThickModuleData.bot_le_cl (N.thick.bot hL _ m)) (factors.le l)).trans <| Submodule.comap_mono <| (N.G.closed_closure _).comap _ <|
    ThickModuleData.cl_le (fun _ m => N.G.le_closure _ (Submodule.mem_sup_right (N.thick.bot he _ m))) fun s _ _ m sum => N.G.eq_zero (Submodule.map_le_iff_le_comap.1 ?_), ?_⟩
  · obtain ⟨⟨⟩⟩ | ⟨⟨⟩⟩ := m
    · obtain rfl : s = 2 * a := by rify at sum ⊢; linarith
      exact (ThickModuleData.map_im he hE).trans_le (le_sup_left.trans (N.G.le_closure _))
    · obtain rfl : s = T + 3 * a := by rify at sum ⊢; linarith
      rw [ThickModuleData.map_im he (sub_mem (N.𝓡.one_mem' _) he)]; simp [mul_sub, idem, ThickModuleData.im, N.thick.zero]
  have late : liminf (fun l => ∑ c, N.quo (I l c) (T + 4 * a)) atTop ≤ (1 + c) ^ 3 * r := ENNReal.le_of_forall_pos_le_add fun ε p _ =>
    liminf_le_of_frequently_le' <| Eventually.frequently <| (upper (fun g m => by
      obtain rfl : g = 0 := by simpa [eq] using m
      exact ⟨by norm_cast; linarith, by nlinarith⟩) ε (by simpa)).mono fun l k => by
      grw [k, rank]; exact le_of_eq (by push_cast; ring)
  grw [← factors.le_liminf, mul_add]
  refine add_le_add ((N.G.mono_left (le_inf inf_le_left fun ξ m => ?_)).trans (le_mul_of_one_le_left' (one_le_pow₀ le_self_add))) late
  obtain ⟨_, ⟨η, y, rfl⟩, ζ, z, sum⟩ := Submodule.mem_sup.1 m.2
  have this {ξ} (m : ξ ∈ N.M.top (T + 3 * a)) : ξ ∈ N.M.part (T + 3 * a) → ξ - N.M.act (T + 3 * a) (T + 3 * a) e ξ ∈ N.cl {((T + a : ℝ), E), (0, 1 - e)} (T + 3 * a) := fun p => by
    simpa [N.thick.map_sub (N.𝓡.one_mem' _) he, N.thick.eq_of_part p] using ThickModuleData.im_le (I := {((T + a : ℝ), E), (0, 1 - e)}) (.inr rfl) (add_zero _) ⟨ξ, m, rfl⟩
  replace this {ξ} (m) := this (ξ := ξ) (N.thick.part_le m) m
  have := add_mem (add_mem (sub_mem (this (N.thick.mem_part hL (N.thick.part_le m.1))) (this (N.thick.mem_part hE y)))
    (ThickModuleData.im_le (a := 2 * a) (.inl rfl) (by push_cast; ring) ⟨η, y, rfl⟩)) (ThickModuleData.bot_le_cl z)
  rw [← sum, N.thick.act_act he hE] at this
  exact Submodule.mem_comap.2 (by convert this using 1; abel)

theorem sharp {S₀ : System I₀ Y.toSpace} {q M : ℚ} {η : ℝ} (moves₀ : ∀ g : 𝔾, S₀.Moves g) (trade : S.EmbedsInTwist S₀ t) (pos : 0 < τ) (e : C * τ = a) (room : C * a ≤ T) (wide : a ≤ t)
    (top : t + T + 2 * a ≤ M) (forms : HasForms Y θ c) (narrow : 2 * a ≤ θ * T) (pq : q ∈ Set.Icc 0 1) (count : S.len τ < .ofReal (q * (v * τ ^ d))) (small : q * M ^ d < τ ^ d)
    (pr : 0 < r) (tiny : 3 * r ≤ q) (pc : c ∈ Set.Ioc 0 1) (pη : η ∈ Set.Ioc 0 1) (loss : 6 * η * M ^ d ≤ c * τ ^ d) (up : S₀.len τ ≤ .ofReal (r * (1 + η) * (v * τ ^ d)))
    (low₀ : ∀ s ≥ τ, .ofReal (r * (v * s ^ d)) ≤ S₀.len s) (low : .ofReal (r * (1 - η) * (v * (t + a) ^ d)) ≤ S.len a) : ∀ᶠ N : ThickModuleData Y.toSpace in largeRingFilter _, ↑N.𝒢 ⊆ Set.Icc 0 a →
      .ofReal r * N.quo ∅ (T + 3 * a + t) ≤ (1 + c) * liminf (fun l => ∑ c, N.quo (I l c) T) atTop + c * .ofReal r * (N.quo ∅ (T + 3 * a) + N.quo ∅ (2 * a)) := by
  have le : τ ≤ a := by nlinarith [h.one]
  have pa := pos.trans_le le; have pt := pa.trans_le wide
  have pT : 0 < T := by nlinarith [h.one]
  have pv := h.pv; have pc' : (0 : ℝ) < c ∧ (c : ℝ) ≤ 1 := pc; have one : (q : ℝ) ≤ 1 := mod_cast pq.2
  obtain ⟨pη, lη⟩ := pη
  have := mul_pos pr pη; have := mul_le_of_le_one_right pr.le lη
  obtain ⟨e₁, const, -, E, -, p⟩ := presents_of_small h moves pos e pT pq count (small.trans_le' (by gcongr; exacts [pq.1, by linarith]))
  obtain ⟨r₁, l₁, h₁⟩ := exists_rat_btwn (show r * (1 + η) < r * (1 + 2 * η) by gcongr; linarith)
  obtain ⟨r₂, l₂, h₂⟩ := exists_rat_btwn (half_lt_self (mul_pos pc'.1 pr))
  have p₁ : (0 : ℝ) < r₁ := l₁.trans' (by positivity); have p₂ : (0 : ℝ) < r₂ := l₂.trans_le' (by positivity)
  obtain ⟨e₀, idem, rank, cut, cut₀⟩ := exists_cuts Y.toSpace (r := r₁) (mod_cast p₁.le) (mod_cast (by nlinarith : (r₁ : ℝ) ≤ 1))
  obtain ⟨e', idem', rank', cut', -⟩ := exists_cuts Y.toSpace (r := r₂) (mod_cast p₂.le) (mod_cast (by nlinarith : (r₂ : ℝ) ≤ 1))
  have each (g : 𝔾) := (p g).elim fun _ p => (forms p pT narrow).elim fun _ k => k.2.mono (q := fun N : ThickModuleData Y.toSpace => ↑N.𝒢 ⊆ Set.Icc 0 a →
      N.quo (mv g {((T + a : ℝ), E), (0, 1 - e₁)}) (T + 3 * a) ≤ (1 + c) * liminf (fun l => ∑ c, N.quo (I l c) T) atTop) fun N k sub => by
    obtain ⟨r, factors, le⟩ := k sub
    rw [mv_pair, h.sym.const g (sub_mem (one_mem _) const)]
    exact le.trans (mul_le_mul_right (le_add_self.trans factors.le_liminf) _)
  rify at pos e room wide top small le pa pt pT
  have gap {x y : ℝ} {l} (px : 0 < x) (lx : x ≤ M) (ly : τ ≤ y) (k : .ofReal (r * (1 - η) * (v * x ^ d)) ≤ l) : Y.G (Y.im e₀ x) ⊥ < Y.G (Y.im e' y) ⊥ + l := by
    have py := pos.trans_le ly
    rw [h.im cut.1 px, h.im cut'.1 py, rank, rank']
    refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 ?_) (ENNReal.ofReal_add_le.trans (add_le_add le_rfl k))
    have : 6 * η * x ^ d ≤ c * y ^ d := by grw [lx, loss, ly]
    linarith [mul_lt_mul_of_pos_right h₁ (by positivity : 0 < v * x ^ d), mul_lt_mul_of_pos_right l₂ (by positivity : 0 < v * y ^ d),
      mul_le_mul_of_nonneg_left this (mul_pos pr pv).le]
  obtain ⟨E₀, -, source, p₀⟩ := exists_presents (T := t) (D := t + (T + a)) h.toNice moves₀ cut.1 idem cut'.1 idem' pos pos (by linarith) e.le (by linarith)
    ⟨cast_mem _, cast_mem _, t + (T + a), by simp⟩ (up.trans_lt (by rw [h.im cut.1 pos, rank, ENNReal.ofReal_lt_ofReal_iff (by positivity)]; gcongr))
    (gap (by positivity) (by linarith) le_rfl (le_trans (by gcongr ENNReal.ofReal (?_ * _); nlinarith)
      (by simpa using low₀ (t + (T + a) + τ) (by rify; linarith) : ENNReal.ofReal (r * (v * (t + (T + a) + τ) ^ d)) ≤ _)))
  obtain ⟨u, p⟩ := p 1; obtain ⟨u₀, p₀⟩ := p₀ 1
  rw [one_smul] at p p₀
  refine (trade.lower h.toNice p (by simpa using by positivity) p₀ source cut.1 cut₀ cut' cut' idem' le_rfl room (cast_mem _) (cast_mem _) ?_
    (gap (by positivity) (by linarith) le low) each).mono fun N k sub => ?_
  · rw [h.im cut.1 (by positivity), ← Y.times_one (Y.Γ a), h.im (one_mem _) pa, rank, norm_one, one_mul, ENNReal.ofReal_lt_ofReal_iff (by positivity), mul_left_comm]
    exact mul_lt_mul_of_pos_left ((small.trans_le' (by gcongr ?_ * ?_ ^ d <;> linarith)).trans_le (by gcongr)) pv
  have sum : .ofReal r₁ * N.quo ∅ (T + 3 * a + t) + .ofReal (1 - r₁) * N.quo ∅ (T + 3 * a + t) = N.quo ∅ (T + 3 * a + t) := by
    rw [← add_mul, ← ENNReal.ofReal_add p₁.le (by nlinarith)]; simp
  grw [← ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ThickModuleData.quo_ne_top : .ofReal (1 - r₁) * N.quo ∅ (T + 3 * a + t) ≠ ∞)]
  refine le_trans (le_trans (by gcongr; nlinarith) sum.le) ((k sub).trans ?_)
  grw [h₂, ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]; exact le_of_eq (by ring)

end System
end FormsAsCovers.Blur.ModuleRanks.Formula

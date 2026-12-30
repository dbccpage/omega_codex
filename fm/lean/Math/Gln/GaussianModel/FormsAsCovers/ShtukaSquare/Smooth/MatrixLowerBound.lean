import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.Main

noncomputable section
namespace FormsAsCovers.Blur.Diagonal
open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology Image Square
open Grand.Variety (ev od)
open scoped ENNReal NNReal

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝔎 𝔾 ℒ R : Type} [Group 𝔎] [Group 𝔾] [Preorder ℒ] [OrderBot ℒ] {𝓒 : Cells n 𝔎 ℒ}
  {S : Square L n} {K : Space₂ S.sec} {C₀ C ρ κ b c w t T ℓ μ : ℝ} [Sections R] [MulSemiringAction 𝔾 R] {Y : Geometry R} {y x : R →ₒ S.R} {P : R} {A : Set (Label n)}

namespace Square

theorem len_eq_zero (dim : S.d ≠ 0) {D : ℝ × ℝ} (h : D.2 ≤ 0) : S.G (S.Γ D) ⊥ = 0 := by
  obtain ⟨a, big⟩ := exists_gt (max 0 D.1)
  have lim := ENNReal.tendsto_ofReal (Continuous.tendsto (f := fun b => S.vol * (a * b) ^ S.d) (by fun_prop) 0)
  refine nonpos_iff_eq_zero.1 ((ge_of_tendsto (lim.mono_left (nhdsWithin_le_nhds (s := .Ioi 0))) (eventually_nhdsWithin_of_forall fun b p => ?_)).trans (by simp [dim]))
  obtain ⟨m, τ, -, e⟩ := IsDenom.theta (S := S) (D := (a, b) - D) (sub_nonneg.2 ⟨le_of_max_le_right big.le, h.trans (le_of_lt p)⟩)
  rw [← S.len_eq (max_lt_iff.1 big).1 p]
  exact (S.G.mono (X' := S.im τ (a, b)) (fun ξ k => ⟨_, sub_add_cancel (a, b) D ▸ S.smul_mem m k, by simp [← mul_smul, e]⟩) (Submodule.map_bot _).le).trans (S.G.map_le ..)

theorem IsSharp.pos (h : S.IsSharp K A ρ κ) (pκ : 0 < κ) : S.IsThick A → 0 < ρ := fun ⟨t, pt, μ, pμ, thick⟩ => lt_of_not_ge fun neg => by
  obtain ⟨r, p, small⟩ := exists_pos_mul_lt pμ (2 ^ S.d)
  obtain ⟨b, x, y, z⟩ := (thick.and ((h.upper r (neg.trans_lt p)).and (eventually_gt_atTop (t / κ)))).exists
  have pb : 0 < b := z.trans' (by positivity)
  replace x := x.trans (ENNReal.toReal_le_of_le_ofReal (by positivity) ((S.G.anti_right ((ideal_rels S.space₂ ..).trans_le ideal_le_rel)).trans (colength_eq.ge.trans (y t pt.le))))
  grw [z.le, ← two_mul, mul_pow] at x
  nlinarith [pow_pos pb S.d]

theorem eventually_cell (generic : S.IsGeneric K) (least : S.IsLeast K) (pure : S.IsPure) (h : S.HasMonomials) (pC : 0 < C) (pc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, ∃ w > 0, ∃ κ > 0, Loses S.d C k κ c (1 + c) ∧ Gains S.d C k w κ c ∧ ∃ β ∈ 𝓝 (1 : Label n), ∀ A ⊆ β, S.IsThick A → (∃ ρ > 0, S.IsSharp K A ρ κ) ∧
      ∀ᶠ N : ℕ in atTop, S.HasScalarDegreeExchange A (N, 0) (w / 2 * N, (1 + w) * N) (w / 2 * N, 0) (w * N + 1, 1) := by
  refine (tendsto_natCast_atTop_atTop.eventually ((eventually_loses S.d pC pc (lt_add_of_pos_right 1 pc)).and (eventually_gains S.d pC pc))).mono fun k ⟨a, b⟩ => ?_
  have t : Tendsto (1 - ·) (𝓝 (0 : ℝ)) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨w, pw, one, a, b⟩ := ((eventually_lt_nhds one_pos).and ((t.eventually a).and ((tendsto_id.prodMk_nhds t).eventually b))).exists_gt
  obtain ⟨_, n₁, sharp⟩ := exists_isSharp generic least pure h ⟨sub_pos.2 one, sub_lt_self 1 pw⟩
  obtain ⟨_, n₂, trade⟩ := exists_canTrade h pw true
  exact ⟨w, pw, _, sub_pos.2 one, a, b, _, inter_mem n₁ n₂, fun A sub thick =>
    ⟨(sharp A fun _ m => (sub m).1).imp fun _ h => ⟨h.pos (sub_pos.2 one) thick, h⟩, trade.mono fun _ h => h A fun _ m => (sub m).2⟩⟩

variable (S x 𝔾) in
def IsRegularAt (b : ℝ) (P : R) (t T ℓ μ : ℝ) : Prop := ContinuousAt (S.cokernelLength true (fun _ : Unit => (0, b)) (fun _ => x P) t) T ∧
  S.cokernelLength true (fun _ : Unit => (0, b)) (fun _ => x P) t T ≤ μ ∧ ∃ s ∈ Blur.sec R T, ∃ s' ∈ Blur.sec R (2 * T), ∀ (g : 𝔾) (h h' : Laurent.Sym),
    ℓ * (S.vol * t ^ S.d) ≤ (S.G (S.im (ev (x (g • (h' • s' * h • s)))) (t, T)) (S.space₂.odd (fun _ : Unit => (0, b)) (fun _ => x P) (t, T + 2 * T + T))).toReal

end Square

namespace Cells.Action.IsProduct
variable {a : 𝓒.Action S 𝔾} (h : a.IsProduct C Y y x)
include h

theorem generates : S.Generates := fun E p D a b => by
  rw [Space₂.excess, Space₂.ideal_unit, Space₂.ideal_of]
  refine S.G.zero_trans (h.image.generate₂ (E.1 + D.1) p.2 b) (S.G.iSup_eq_zero.2 fun s => nonpos_iff_eq_zero.1 ?_)
  refine (S.G.anti_right ?_).trans ((S.G.map_le _ _ (⨆ s : Blur.sec R E.1, S.im (y s) D)).trans (h.swap.generate₂ D.2 p.1 a).le)
  rw [Submodule.map_iSup]
  exact iSup_le fun s' => le_iSup_of_le ⟨x s * y s', by simpa using S.mul_mem (h.image.snd_mem s.2) (h.swap.snd_mem s'.2)⟩ (im_mul ..).ge

theorem isCoker (m : P ∈ Blur.sec R b) : a.levels.IsCoker (S.space₂.even h.image.algebra) (S.space₂.odd (fun _ : Unit => (0, b)) fun _ => x P) (0, b) 1 where
  toIsFree := h.right.isFree _ fun _ => h.image.snd_mem m
  multiple g 𝔞 x 𝔟 y D := by
    rw [ENNReal.coe_one, one_mul, ← (a.respects (g, g)).even_excess h.image.algebra x y, Space₂.excess, Space₂.ideal_twist, Space₂.ideal_twist]; rfl
  out := ⟨_, isMap _ (h.image.snd_mem m), funext fun _ => iSup_const (α := Submodule S.Λ S.Amb)⟩

theorem keeps (dim : S.d ≠ 0) (one : 1 ≤ C) (m : P ∈ Blur.sec R b) (pt : 0 < t) (pT : 0 < T) (reg : S.IsRegularAt 𝔾 x b P t T ℓ μ) :
    a.Keeps (S.space₂.even h.image.algebra) (S.space₂.odd (fun _ : Unit => (0, b)) fun _ => x P) C t T ℓ μ := fun A r hi e pe count long ε pε => by
  obtain ⟨cont, size, s, ms, s', ms', inj⟩ := reg
  have pC := h.pos; have pv := S.vol_pos; have pu := div_pos pT pC
  have pV : 0 < S.vol * t ^ S.d := by positivity
  let 𝔫 := {p ∈ S.rels A | p.1.2 ∈ Set.Ico 0 T}
  have same {u} (le : u ≤ T) (pu : 0 < u) : S.space₂.excess (S.rels A) 𝔫 (t, u) = 0 := S.G.iSup_eq_zero.2 fun p => S.G.iSup_eq_zero.2 fun k => by
    obtain high | low := le_or_gt T p.1.2
    · exact nonpos_iff_eq_zero.1 ((S.G.anti_right (by simp)).trans ((S.G.map_le ..).trans (len_eq_zero dim (sub_nonpos.2 (le.trans high))).le))
    obtain pos | neg := le_or_gt 0 p.1.2
    · exact S.G.eq_zero (le_iSup₂_of_le p ⟨k, pos, low⟩ le_rfl)
    have := h.image.generate₂ (t - p.1.1) (neg_nonneg.2 neg.le) pu
    rw [neg_add_eq_sub] at this
    refine nonpos_iff_eq_zero.1 ((S.G.anti_right ((Submodule.map_iSup ..).trans_le (iSup_le fun s => ?_))).trans ((S.G.map_le ..).trans this.le))
    have ms := h.image.snd_mem s.2
    exact le_iSup₂_of_le (p.1 + (0, -p.1.2), p.2 * x s) ⟨⟨S.mul_mem k.1 ms, k.2.mul_right (S.poly_mem ms)⟩, by simpa⟩ ((im_mul ..).ge.trans_eq (congrArg (S.im _) (by ext <;> simp)))
  obtain ⟨g, low⟩ := h.image.lower (b := fun _ : Unit => b) (γ := fun g => a.act (g, g)) (𝔫 := 𝔫) (r := r / (S.vol * t ^ S.d)) (ρ := e / (S.vol * t ^ S.d)) (fun _ => m)
    ⟨h.right.sym, h.right.strong, fun _ => a.respects _, fun _ => a.copy _, fun g => h.right.act (g, g)⟩ h.uniform h.ample pt pu pT (mul_div_cancel₀ _ pC.ne').le
    (fun _ k => k.1.1) (fun _ k => k.2) ((div_le_one pV).2 hi)
    (by
      refine ((S.G.triangle ..).trans (add_le_add colength_eq.ge (same (div_le_self pT.le one) pu).le)).trans_lt ((add_zero _).trans_lt (count.trans_eq ?_))
      rw [S.len_eq pt pu, ← ENNReal.ofReal_mul' (by positivity), mul_pow]; congr 1; field_simp)
    (by linarith) (by positivity)
    (by
      rw [show T + 2 * T = 3 * T by ring, S.len_eq pt pu, S.len_eq pt (by positivity), ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
      refine le_of_eq_of_le (congrArg _ ?_) (long.trans (colength_eq.trans_le (S.G.anti_right (S.space₂.ideal_mono fun _ k => k.1))))
      rw [mul_pow, mul_pow]; field_simp)
    ms ms' inj (by simpa [Square.cokernelLength, bidegree, pV.ne'] using cont.mul_const (S.vol * t ^ S.d)) pε
  refine ⟨g, (ENNReal.ofReal_le_ofReal ?_).trans (low.trans ?_)⟩
  · grw [← size]; exact le_of_eq (by simp only [Square.cokernelLength, bidegree, Bool.cond_true]; field_simp)
  let N := S.space₂.even h.image.algebra
  have zero := ((a.respects (g, g)).even_excess h.image.algebra rels_subset (𝔟 := 𝔫) (fun _ k => k.1.1) _).trans (same le_rfl pT)
  refine le_of_le_of_eq ?_ (congrArg (fun X : Submodule S.Λ S.Amb => S.G (S.Γ (t, T)) (X ⊔ S.space₂.odd (fun _ : Unit => (0, b)) (fun _ => x P) (t, T)))
    (N.ideal_twist (a.respects (g, g)).mem N.Γ (S.rels A) (t, T)).symm)
  exact (N.G.triangle ..).trans (add_le_of_nonpos_right ((N.G.sup_sup ..).trans (add_nonpos zero.le (N.G.eq_zero le_rfl).le)))

theorem lower [IsDirectedOrder ℒ] (pure : S.IsPure) (small : 𝓒.IsSmall S C₀) (sharp : S.IsSharp K (𝓒.set ⊥) ρ κ) (dim : S.d ≠ 0) (pρ : 0 < ρ) (one : 1 ≤ C) {k : ℕ}
    (pk : 0 < k) (pw : 0 < w) (pκ : 0 < κ) (pc : 0 < c) (gain : Gains S.d C k w κ c)
    (trade : ∀ᶠ N : ℕ in atTop, S.HasScalarDegreeExchange (𝓒.set ⊥) (N, 0) (w / 2 * N, (1 + w) * N) (w / 2 * N, 0) (w * N + 1, 1)) :
    ∀ᶠ b : ℕ in atTop, ∀ P ∈ Blur.sec R b, ∀ {ℓ μ : ℝ≥0}, (∀ t > 0, S.cokernelLength true (fun _ : Unit => (0, b)) (fun _ => x P) t (5 * b) ≤ μ) →
      S.IsRegularAt 𝔾 x b P ((w * k + 1) * b) (((1 + w) * k + 5) * b) ℓ μ → ∀ ε > 0, ∀ᶠ l in atTop, .ofReal (ρ * (ℓ - 2 * c * μ) - ε) ≤
        𝓒.index l * (S.space₂.even h.image.algebra).colen (S.space₂.odd (fun _ : Unit => (0, b)) fun _ => x P) (S.rels (𝓒.set l)) ((k + 1) * b, 5 * b) := by
  filter_upwards [eventually_gt_atTop 0, a.lower pure small sharp h.generates dim pρ h.pos pk pw pκ pc gain trade] with b pb lower P m ℓ μ size reg
  exact lower (h.isCoker m) (fun t p => h.comes true (fun _ => m) p (by positivity) (size t p)) (h.keeps dim one m (by positivity) (by positivity) reg)

end Cells.Action.IsProduct
end FormsAsCovers.Blur.Diagonal

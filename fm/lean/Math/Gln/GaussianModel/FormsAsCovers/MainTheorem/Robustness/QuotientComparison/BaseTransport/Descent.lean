import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Boxes.Reduction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Boxes.PolynomialCountKey
import Gln.GaussianModel.QuaternionForms.Disc.Comparison.SaturatedLimits

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Along
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology Summit.Model Summit.Model.Over Submodule
open Grand.Limit (Divisors IsConvex)
open Weak (Rows ample terms)
open Values (grow grow_img)
open Summit.Prime.StrongRankDescent (Stiff Termwise)
open scoped ENNReal
variable {P K α β γ : Type} [Divisors P] [OpField K] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {n : Deg H → ℕ} {a b c : Deg H} {ε : ℝ}
local notation "I" => ℕ × ℕ × ℕ
local notation "𝐡" => FormsAsCovers.Tests.Space.polar H

theorem exists_seq {l : Filter α} [l.IsCountablyGenerated] {p : I → α → Prop} (h : ∀ q, ∃ᶠ x in l, p q x) : ∃ s : I → α, Tendsto s tripleUltrafilter l ∧ ∀ q, p q (s q) := by
  obtain ⟨B, basis⟩ := l.exists_antitone_basis
  choose s k m using fun q : I => ((h q).and_eventually (basis.mem q.1)).exists
  exact ⟨s, basis.1.tendsto_right_iff.2 fun i _ => (show ∀ᶠ q : I in tripleUltrafilter, i ≤ q.1 from eventually_threefoldUltrafilter.2
    (Eventually.mono (Nat.hyperfilter_le_atTop (eventually_ge_atTop i)) fun _ l => .of_forall fun _ => l)).mono fun q l => basis.2 l (m q), k⟩

section
variable [Fintype α] [Fintype β] [Fintype γ] {U V : Submodule Kᵐᵒᵖ (α → K)}

theorem finite : Rk U V ≠ ∞ := ne_top_of_le_ne_top (Rk_ne_top Module.Finite.fg_top V) (Rk.mono_left le_top)

theorem fg_img (A : Matrix α β K) : (Mx.img A).FG := fg_range _

theorem exists_img (h : U.FG) : ∃ A : Matrix α α K, U = Mx.img A := by classical exact Mx.exists_eq_img h

theorem map_img (A : Matrix α β K) (B : Matrix β γ K) : (Mx.img B).map (Mx.lin A) = Mx.img (A * B) := by
  rw [Mx.img, ← LinearMap.range_comp]; exact congrArg _ (LinearMap.ext fun _ => Matrix.mulVec_mulVec ..)

theorem Rk_grow (u : U.FG) (v : V.FG) : Rk (grow diag U) (grow diag V) = Rk U V := (ENNReal.toReal_eq_toReal_iff' finite finite).1 (Values.ex_grow _ u v)

theorem size_grow (u : U.FG) : Rk (grow diag U) ⊥ = Rk U ⊥ := by rw [← Rk_grow u fg_bot, (Values.gc_grow _).l_bot]

theorem tendsto_Rk (A : I → Matrix α β K) (B : I → Matrix α γ K) : Tendsto (fun q => Rk (Mx.img (A q)) (Mx.img (B q))) tripleUltrafilter (𝓝 (Rk (Mx.img (limitMatrix A)) (Mx.img (limitMatrix B)))) := by
  refine (ENNReal.tendsto_toReal_iff (fun _ => finite) finite).1 ?_
  simp only [Prime.Yoneda.toReal_rank_img_eq_rank_sub]
  convert (tendsto_limitMatrix fun q => (A q).fromCols (B q)).sub (tendsto_limitMatrix B)
  ext _ (_ | _) <;> rfl

theorem Rk_near {A B : Matrix α β K} (h : Mx.rk (A - B) ≤ ε) : Rk (Mx.img A) (Mx.img B) ≤ .ofReal ε ∧ Rk (Mx.img B) (Mx.img A) ≤ .ofReal ε := by
  classical
  constructor <;> refine (Prime.Yoneda.Rk_img_le _ _ 1).trans (ENNReal.ofReal_le_ofReal ?_) <;> rw [Matrix.mul_one]
  exacts [h, by rwa [← neg_sub, Mx.rk_neg]]

theorem exists_fg_rank_grow_eq_zero {Z r} (h : ∀ ε > 0, ∃ V : Submodule Kᵐᵒᵖ (α → K), V.FG ∧ Rk V ⊥ ≤ r ∧ Rk Z (grow diag V) ≤ ε) (eq : Rk Z ⊥ = r) :
    ∃ V : Submodule Kᵐᵒᵖ (α → K), V.FG ∧ Rk V ⊥ ≤ r ∧ Rk Z (grow diag V) = 0 := by
  choose V fg size near using fun k : ℕ => h (2⁻¹ ^ k) (ENNReal.pow_pos (by simp) k)
  have back (k) : Rk (grow diag (V k)) Z ≤ 2⁻¹ ^ k := (ENNReal.add_le_add_iff_right (finite (U := Z) (V := ⊥))).1 <| by
    grw [Rk.swap bot_le bot_le, size_grow (fg k), size k, near k, eq]
  obtain ⟨N, closed, lim, le⟩ := DiscComparison.exists_limit (Y := V) (fun k => Grand.Transport.saturated_of_fg (fg k)) <|
    ne_top_of_le_ne_top (b := ∑' k : ℕ, (2⁻¹ ^ k + 2⁻¹ ^ (k + 1))) (by simp [ENNReal.tsum_add, pow_succ, ENNReal.tsum_mul_right, ENNReal.mul_eq_top])
      (ENNReal.tsum_le_tsum fun k => (Rk_grow (fg _) (fg _)).ge.trans ((Rk.triangle _ Z _).trans (add_le_add (back _) (near _))))
  have fin : N.FG := top_inf_eq N ▸ closed.fg_inf Module.Finite.fg_top
  refine ⟨N, fin, le _ _ _ tendsto_const_nhds size, bot_unique (ge_of_tendsto' ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by simp)).add lim)
    (fun k => (Rk.triangle ..).trans (add_le_add (near k) (Rk_grow (fg k) fin).le)) |>.trans_eq (add_zero 0))⟩
end

variable {S : Submonoid Y.Fn} {R : Rows K (ample H) n Y.all.sec} {W : Rows (Power K) (ample H) n Y.wideSec} {U : Submodule Kᵐᵒᵖ (Fin (n a) → K)} {g x : Y.flat.Fn}

theorem mem_wide {D} (c : IsConvex D) : x ∈ limits S D → x ∈ Y.wideSec D | ⟨f, m, e⟩ => .inr ⟨D, c, le_rfl, f, e, m.1⟩

theorem act_seq (h : Termwise (.id _) R W) {t} (m : t ∈ terms Y ↑(b - a)) : W.act a b (Y.seq t) = limitMatrix fun q => R.act a b (t q) := h m

theorem Rk_map (inj : W.dim a ≤ Mx.rk (W.act a b g)) (m : g ∈ Y.wideSec ↑(b - a)) {A B} (x : A ≤ Mx.img (W.act a a 1)) (y : B ≤ Mx.img (W.act a a 1)) :
    Rk (A.map (Mx.lin (W.act a b g))) (B.map (Mx.lin (W.act a b g))) = Rk A B := by
  have ker := Rk.map_add_ker (Mx.lin (W.act a b g)) (Mx.img (W.act a a 1))
  rw [map_img, W.mul_one m, Mx.Rk_img, Mx.Rk_img, (W.rk_le_left m).antisymm inj] at ker
  replace ker := (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (ker.trans (add_zero _).symm)
  refine (Rk.map_le ..).antisymm ((Rk.triangle _ (B ⊔ Mx.img (W.act a a 1) ⊓ (Mx.lin (W.act a b g)).ker) _).trans ?_)
  grw [Rk.self_sup, Rk.anti_right (bot_le (a := B)), ker, add_zero, Rk.map_map, ← Rk.inf_self A (B ⊔ LinearMap.ker _), inf_comm (Mx.img _), ← sup_inf_assoc_of_le _ y]
  exact Rk.anti_right (inf_le_inf_left _ x)

namespace IsLinear
variable (h : IsLinear S W U b) (cv : IsConvex (b - a).1) (mem : g ∈ limits S ↑(b - a)) (inj : W.dim a ≤ Mx.rk (W.act a b g))
include h cv mem inj

theorem size : Rk (image W U b g) ⊥ = Rk U ⊥ := by simpa only [Submodule.map_bot, size_grow h.fg] using Rk_map inj (mem_wide cv mem) h.le bot_le

theorem takes (m : x ∈ limits S ↑(b - a)) : Rk (image W U b x) (image W U b g) = 0 := by
  have := h.pair g mem x m
  rw [Rk.sup_left, h.size cv mem inj, sup_bot_eq] at this
  exact bot_unique ((ENNReal.add_le_add_iff_left finite).1 (this.trans (add_zero _).ge))

theorem exists_near (big : X.IsBig H) (stiff : Stiff R) (tw : Termwise (.id _) R W) (gb : ample H b) (pos : 0 < ε) :
    ∃ V : Submodule Kᵐᵒᵖ _, V.FG ∧ Rk V ⊥ ≤ Rk U ⊥ ∧ Rk (image W U b g) (grow diag V) ≤ .ofReal (4 * ε) := by
  obtain ⟨u, rfl⟩ := exists_img h.fg
  obtain ⟨θ, ⟨-, thick⟩, θ0⟩ := ((stiff.upper gb (half_pos pos)).and self_mem_nhdsWithin).exists
  obtain ⟨σ, mσ, γ, mγ, unit, eq⟩ := Rows.exists_left big (mem_wide cv mem) θ0 rfl
  have narrow : IsConvex (θ • 𝐡).1 := (big.smul θ0).convex
  have rank := stiff.le_lim thick narrow (by rwa [add_sub_cancel_left] at mσ) unit
  rw [← add_sub_cancel_left b (θ • 𝐡)] at narrow
  generalize b + θ • 𝐡 = c at *
  have takes {x} := h.takes cv mem inj (x := x)
  obtain ⟨f, ⟨lim, base⟩, rfl⟩ := mem
  choose J inv _ using fun q => Mx.regular (R.act b c (σ q))
  let M q := R.act b b 1 * J q * R.act a c (γ q) * u
  let 𝓕 := comap f (Y.nearby ↑(b - a)) ⊓ (comap (fun q => ‖Y.fn (σ q) * f q - Y.fn (γ q)‖) (𝓝 0) ⊓ 𝓟 {q | R.dim b - ε ≤ Mx.rk (R.act b c (σ q))})
  have zero (s : I → I) : Y.seq (σ ∘ s) * mk₃ (f ∘ s) = Y.seq (γ ∘ s) ↔ Tendsto (fun q => ‖Y.fn (σ (s q)) * f (s q) - Y.fn (γ (s q))‖) tripleUltrafilter (𝓝 0) := by
    have := tendsto_mk₃ ((Y.fn <| σ <| s ·) * f ∘ s - (Y.fn <| γ <| s ·))
    rw [map_sub, _root_.map_mul] at this
    rw [← sub_eq_zero, ← norm_eq_zero]; exact ⟨fun e => e ▸ this, tendsto_nhds_unique this⟩
  have own : Tendsto id tripleUltrafilter 𝓕 := le_inf lim.le_comap (le_inf ((zero id).1 eq).le_comap
    (le_principal_iff.2 ((tendsto_limitMatrix _).eventually_const_le (by linarith only [rank, pos]))))
  have key {s} (t : Tendsto s tripleUltrafilter 𝓕) : Mx.rk (W.act a b (mk₃ (f ∘ s)) * u.map diag - limitMatrix (M ∘ s)) ≤ ε := by
    simp only [𝓕, tendsto_inf, tendsto_comap_iff, tendsto_principal] at t
    have m := mem_wide (S := S) cv ⟨f ∘ s, ⟨t.1, fun _ => base _⟩, rfl⟩
    have one : W.act b b 1 = limitMatrix fun _ => R.act b b 1 := map_one Y.seq ▸ act_seq tw (t := 1) fun _ => R.one b
    have wide := Summit.Free.seq_mem (s := σ ∘ s) (mσ <| s ·) narrow
    have first := act_seq tw (t := σ ∘ s) (mσ <| s ·)
    have back : W.act b c (Y.seq (σ ∘ s)) * limitMatrix (J ∘ s) * W.act b c (Y.seq (σ ∘ s)) = W.act b c (Y.seq (σ ∘ s)) := by
      rw [first, ← limitMatrix_mul₂, ← limitMatrix_mul₂]; exact congrArg limitMatrix (funext fun _ => inv _)
    have e : limitMatrix (M ∘ s) = W.act b b 1 * limitMatrix (J ∘ s) * (W.act b c (Y.seq (σ ∘ s)) * W.act a b (mk₃ (f ∘ s))) * u.map diag := by
      rw [W.mul gb m wide, (zero s).2 t.2.1, act_seq tw (t := γ ∘ s) (mγ <| s ·), one, ← limitMatrix_mul₂, ← limitMatrix_mul₂]; exact limitMatrix_mul₂ _ fun _ => u
    have := rk_frobenius (W.act b c (Y.seq (σ ∘ s))) (W.act b b 1) (W.act a b (mk₃ (f ∘ s)) * u.map diag - limitMatrix (M ∘ s))
    simp only [e, Matrix.mul_sub, ← Matrix.mul_assoc, W.mul_one wide, W.one_mul m, W.mul_one (W.one b), back, sub_self, Mx.rk_zero] at this ⊢
    have dim : Mx.rk (W.act b b 1) = R.dim b := one ▸ tendsto_nhds_unique (tendsto_limitMatrix fun _ => R.act b b 1) tendsto_const_nhds
    linarith only [this, dim, (ge_of_tendsto (tendsto_limitMatrix fun q => R.act b c (σ (s q))) t.2.2).trans (congrArg Mx.rk first).ge]
  simp only [image, grow_img, map_img] at takes ⊢
  obtain ⟨q, near⟩ : ∃ q, Rk (Mx.img (limitMatrix M)) (Mx.img (limitMatrix fun _ => M q)) ≤ .ofReal (3 * ε) := by
    by_contra! far
    obtain ⟨s, t, far⟩ := exists_seq (l := 𝓕) fun q => ((tendsto_Rk M fun _ => M q).eventually_const_lt (far q)).frequently.filter_mono own
    have := ge_of_tendsto' (tendsto_Rk (M ∘ s) M) (far · |>.le)
    have same := takes ⟨f ∘ s, ⟨tendsto_comap_iff.1 (tendsto_inf.1 t).1, fun _ => base _⟩, rfl⟩
    replace := this.trans ((Rk.triangle ..).trans (add_le_add (Rk_near (key t)).2 ((Rk.triangle ..).trans (add_le_add same.le (Rk_near (key own)).1))))
    rw [zero_add, ← ENNReal.ofReal_add pos.le pos.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    linarith only [this, pos]
  refine ⟨Mx.img (M q), fg_img _, by simp only [Mx.Rk_img]; exact ENNReal.ofReal_le_ofReal (Mx.rk_mul_le_right ..), ?_⟩
  rw [grow_img, show 4 * ε = ε + 3 * ε by ring, ENNReal.ofReal_add pos.le (by positivity)]
  exact (Rk.triangle ..).trans (add_le_add (Rk_near (key own)).1 near)

omit mem inj in
theorem exists_carries (big : X.IsBig H) (stiff : Stiff R) (tw : Termwise (.id _) R W) (gb : ample H b) (has : HasInjective S W a b) : ∃ V, Carries (b := b) S W U V := by
  obtain ⟨g, mem, -, inj⟩ := has ∅ Set.countable_empty
  obtain ⟨V, fg, size, zero⟩ := exists_fg_rank_grow_eq_zero (fun ε z => by
    obtain ⟨r, -, r0, l⟩ := ENNReal.lt_iff_exists_real_btwn.1 z
    exact (h.exists_near cv mem inj big stiff tw gb (div_pos (ENNReal.ofReal_pos.1 r0) four_pos)).imp fun _ => .imp_right <| .imp_right fun k =>
      k.trans (by rw [mul_div_cancel₀ _ four_ne_zero]; exact l.le)) (h.size cv mem inj)
  exact ⟨V, ⟨h.fg, fg⟩, h.le, size, fun x m => bot_unique ((Rk.triangle _ (image W U b g) _).trans (by rw [h.takes cv mem inj m, zero]; simp))⟩
end IsLinear

end FormsAsCovers.Summit.Robustness.Along

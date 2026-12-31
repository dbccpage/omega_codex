import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.Base.MonomialRank

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Link.Wide
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Summit.Model Summit.Model.Over Matrix
local notation "I" => ℕ × ℕ × ℕ
variable {P ι : Type} [Divisors P] [Finite ι] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {a Z : Deg H} (𝓑 : ∀ n, Submodule ℚ (X.E n)) (S : Subring Y.Fn)
local notation "𝐡" => Tests.Space.polar H

structure HasMatrices : Prop where
  copy (g : 𝔖) {f : Y.Fn} : f ∈ S → g • f ∈ S
  unit {n : ℕ} {φ : X.E n} : φ ∈ 𝓑 n → ∃ u : I → S, (∀ q, IsUnit (u q).1) ∧ Tendsto (u · |>.1) tripleUltrafilter (Y.nearby (X.val n · φ))

def limits : Subring Y.flat.Fn := (mk₃.comp (S.subtype.compLeft I)).range

variable {𝓑 S}

theorem exists_commuting {K : Type} [OpField K] {n} (u : Fin n → K) : ∃ g : _ → 𝔖, ∀ i j, Commute (g i • u i) (g j • u j) := by
  induction n with
  | zero => exact ⟨1, nofun⟩
  | succ n ih =>
    obtain ⟨g, comm⟩ := ih (u ·.succ)
    obtain ⟨T, count, lies⟩ := exists_lies fun i => g i • u i.succ
    obtain ⟨γ, -, off⟩ := Lies.exists_copy (x := (0 : K)) (.of_fixed smul_zero) count (Nominal.lies (u 0))
    have new i : Commute (g i • u i.succ) (γ • u 0) := Apart.commute ⟨T, lies.apply i, off⟩
    exact ⟨Fin.cons γ g, Fin.cases (Fin.cases (.refl _) (new · |>.symm)) fun i => Fin.cases (new i) (comm i)⟩

theorem HasMatrices.stocks (h : HasMatrices 𝓑 S) : Cone.Stocks Y.wide 𝓑 Y.steady (limits S) := fun n r φ Q v => by
  choose u isUnit near using fun j => h.unit (v.mem j)
  obtain ⟨g, comm⟩ := exists_commuting fun j => (mk₃ (u j · |>.1) : Y.flat.Fn)
  refine ⟨_, comm, fun j => ?_⟩
  have cv : IsConvex (X.val n · (φ j)) := Divisors.unit_mem (X.unit ..)
  have mem := Prime.Yoneda.smul_mem_wideSec cv (g j) ((mem_wideSec cv).2 ⟨_, rfl, near j⟩)
  obtain ⟨w, zero, e, -⟩ := (Prime.exists_ratios (((Pi.isUnit_iff.2 (isUnit j)).map mk₃).map (MulSemiringAction.toRingHom 𝔖 Y.flat.Fn (g j))) mem).1
  exact ⟨⟨fun q => ⟨_, h.copy (g j) (u j q).2⟩, (smul_mk₃ ..).symm⟩, wideSec_mono (fun p => (v.top p).2 ⟨j, rfl⟩) mem, w, zero, e⟩

theorem tendsto_fst_filter : Tendsto (fun q : I => q.1) tripleUltrafilter late := fun _ m => eventually_threefoldUltrafilter.2 (Eventually.mono m fun _ l => .of_forall fun _ => l)

theorem tendsto_first : Tendsto (fun q : I => q.1) tripleUltrafilter atTop := tendsto_fst_filter.mono_right Nat.hyperfilter_le_atTop

theorem HasMatrices.of {F : Type} [OpField F] (j : F →ₒ Y.Fn) (h : ∀ n, ∀ φ ∈ 𝓑 n, ∃ u : ℕ → F, (∀ i, IsUnit (u i)) ∧ Tendsto (j <| u ·) late (Y.nearby (X.val n · φ))) :
    HasMatrices 𝓑 j.toRingHom.range :=
  ⟨by rintro g _ ⟨x, rfl⟩; exact ⟨g • x, _root_.map_smul j g x⟩,
    fun m => let ⟨u, unit, lim⟩ := h _ _ m; ⟨fun q => ⟨_, u q.1, rfl⟩, fun _ => (unit _).map j, lim.comp tendsto_fst_filter⟩⟩

theorem Cone.separates_iff {K A κ : Type} [OpField K] [Ring A] [Fintype κ] {F : Tests.Filtration (convex P) d A} {n} {C : Cone K F n} {x : κ → A} (p : IsConvex a.1) (c : IsConvex Z.1)
    (m : ∀ j, x j ∈ F.sec Z) : C.Separates x Z a ↔ C.dim a ≤ Mx.rk (Prime.stack fun j => C.act a (a + Z) (x j)) := by
  have y := congrArg ENNReal.toReal (Rk.map_add_ker (Mx.lin (Prime.stack fun j => C.act a (a + Z) (x j))) (Mx.img (C.act a a 1)))
  rw [← Mx.img_mul, show (Prime.stack fun j => C.act a (a + Z) (x j)) * C.act a a 1 = Prime.stack fun j => C.act a (a + Z) (x j) from
    Matrix.ext fun i k => congrFun₂ (C.act_one (b := a + Z) p (Divisors.add_mem p c) (up (m i.1) a)) i.2 k, ENNReal.toReal_add (Rk.ne_top _ _) (Rk.ne_top _ _)] at y
  refine ⟨fun h => y.ge.trans (add_le_of_nonpos_right ?_), fun h v o z => ?_⟩
  · refine (congrArg ENNReal.toReal (Rk.eq_zero ?_)).le
    rintro v ⟨o, z⟩
    exact h v o fun j => funext fun i => congrFun (LinearMap.mem_ker.1 z) ⟨j, i⟩
  exact saturated_bot (((ENNReal.toReal_eq_zero_iff _).1 ((nonpos_of_add_le_right (y.le.trans h)).antisymm ENNReal.toReal_nonneg)).resolve_right (Rk.ne_top _ _))
    ⟨o, funext fun i => congrFun (z i.1) i.2⟩

theorem Cone.rk_of {L : Type} [OpField L] {n} {W : Weak.Rows L (Weak.ample H) n Y.wide.sec} {am : Weak.ample H a} {b c : Deg H} (b' c') {s} (x : b + a = b' := by abel)
    (y : c + a = c' := by abel) : Mx.rk ((Cone.of Y.wide W am).act b c s) = Mx.rk (W.act b' c' s) := by subst x y; rfl

theorem Cone.IsFlat.wide {K L : Type} [OpField K] [OpField L] {Y₁ : X.Over} {n} {C : Cone K Y₁.all n} (h : C.IsFlat 𝓑 (.id Y₁.Ring)) {W : Weak.Rows L (Weak.ample H) n Y.wide.sec}
    {ψ : K →+* L} (big : X.IsBig H) (am : Weak.ample H a) (eq : ∀ {a b : Deg H} {k} (φ : X.E k), Weak.ample H a → Weak.ample H b → (∀ p, X.val k p φ ≤ (b - a).1 p) →
      W.act a b (Y.steady (Products.Lat.unit Y φ)) = (C.act a b (Products.Lat.unit Y₁ φ)).map ψ) : (Cone.of Y.wide W am).IsFlat 𝓑 Y.steady := by
  have one {a b : Deg H} (p : Weak.ample H a) (q : Weak.ample H b) (l : a.1 ≤ b.1) : Mx.rk (W.act a b 1) = Mx.rk (C.act a b 1) := by
    simpa [rk_map] using congrArg Mx.rk (eq (0 : X.E 0) p q fun x => by simpa using l x)
  have good {b : Deg H} (p : IsConvex b.1) : Weak.ample H (b + a) := add_comm a b ▸ (Weak.ample H).add am p
  refine ⟨fun {_ r φ Q b} v p small => ?_, fun {b ε} p z => ?_⟩
  · replace p := Weak.isConvex_of_ample p
    have q := (Weak.ample H).add (good p) v.isConvex
    have le j x := (v.top x).2 ⟨j, rfl⟩
    have := h.step v (good p) (by rw [add_sub_right_comm]; exact Divisors.add_mem small (Weak.isConvex_of_ample am))
    simp only [RingHom.id_apply] at this
    rw [separates_iff (Weak.isConvex_of_ample (good p)) v.isConvex fun j => Products.Lat.unit_mem Y₁ (le j), ← rk_map ψ] at this
    rw [separates_iff (F := Y.wide) p v.isConvex fun j => steady_mem (Products.Lat.unit_mem Y (le j))]
    suffices ∀ c, c = b + a + Q → Mx.rk (W.act c c 1) = Mx.rk (W.act (b + a) (b + a) 1) ∧
        Mx.rk (W.act (b + a) (b + a) 1) ≤ Mx.rk (Prime.stack fun j => W.act (b + a) c (Y.steady (Products.Lat.unit Y (φ j)))) from this _ (add_right_comm b Q a)
    rintro _ rfl
    rw [one q q le_rfl, one (good p) (good p) le_rfl]
    simp only [fun j => eq (φ j) (good p) q (by rw [add_sub_cancel_left]; exact le j)]
    exact this
  filter_upwards [h.thick (Weak.isConvex_of_ample (good p)) z, self_mem_nhdsWithin] with θ l o
  have q := (Weak.ample H).up (good p) o
  rwa [dim, dim, rk_of _ _ (add_right_comm b _ a) (add_right_comm b _ a), rk_of (b := b) (c := b) _ _ rfl rfl, rk_of (b := b) _ _ rfl (add_right_comm b _ a),
    one q q le_rfl, one (good p) (good p) le_rfl, one (good p) q (le_add_of_nonneg_right (big.smul o).nonneg)]

variable (Y) in
def rationals : (ℕ → ℚ) →+* Y.Ring := Y.const.comp ((Pi.constRingHom ..).comp ((UltraPower.mk late).comp ((algebraMap ℚ Y.K).compLeft ℕ)))

variable {K : ι → Type} [∀ l, OpField (K l)] {n : ι → Deg H → ℕ} {T : ∀ l (a b : Deg H), Y.Ring → Matrix (Fin (n l b)) (Fin (n l a)) (K l)}
  {W : ∀ l, Weak.Rows (UltraPower (UltraPower (UltraPower (K l) late) late) late) (Weak.ample H) (n l) Y.wide.sec}
  (seq : ∀ l {a b : Deg H} {t}, t ∈ Weak.terms Y ↑(b - a) → (W l).act a b (Y.seq t) = limitMatrix fun q => T l a b (t q)) (big : X.IsBig H)

theorem rk_rows {L : Type} [OpField L] {n} (W : Weak.Rows L (Weak.ample H) n Y.wide.sec) {b c : Deg H} {s t} (g : Weak.ample H b) (m : s ∈ Y.wide.sec ↑(b - a))
    (k : t ∈ Y.wide.sec ↑(c - b)) : letI x := Mx.rk (W.act a c (t * s))
    x ≤ Mx.rk (W.act a b s) ∧ x ≤ Mx.rk (W.act b c t) ∧ Mx.rk (W.act b c t) + Mx.rk (W.act a b s) ≤ W.dim b + x := by
  rw [← W.mul g m k]
  exact ⟨Mx.rk_mul_le_right .., Mx.rk_mul_le_left .., by simpa only [W.mul_one k, W.one_mul m] using! rk_frobenius (W.act b c t) (W.act b b 1) (W.act a b s)⟩

include seq big

set_option maxHeartbeats 800000 in
theorem exists_diagonal (am : Weak.ample H a) (cZ : IsConvex Z.1)
    (thick : ∀ l, ∀ ε > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, (W l).dim (a + Z + θ • 𝐡) ≤ (W l).dim (a + Z) + ε ∧ (W l).Kernels (a + Z) (θ • 𝐡) ε)
    (near : ∀ ε > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∃ s ∈ limits S, s ∈ Y.wide.sec ↑(a + Z + θ • 𝐡 - a) ∧ ∀ l, (W l).dim a ≤ Mx.rk ((W l).act a (a + Z + θ • 𝐡) s) + ε) :
    ∃ g : I → S, Tendsto (g · |>.1) tripleUltrafilter (Y.nearby Z) ∧ ∀ l, (W l).dim a ≤ Mx.rk ((W l).act a (a + Z) (mk₃ (g · |>.1))) := by
  have top := (Weak.ample H).add am cZ
  have cv {θ : ℝ} (p : 0 < θ) : IsConvex (a + Z + θ • 𝐡 - a).1 := by rw [add_assoc, add_sub_cancel_left]; exact Divisors.add_mem cZ (big.smul p).convex
  have le {x y : ℝ} (l : x ≤ y) (b : Deg H) : (a + Z + x • 𝐡 - b).1 ≤ (a + Z + y • 𝐡 - b).1 := sub_le_sub_right (add_le_add le_rfl (smul_le_smul_of_nonneg_right l big.nonneg)) _
  choose δ pδ ker using fun k : ℕ => (eventually_mem_nhdsWithin.and (eventually_all.2 fun l => thick l (1 / (k + 1)) (by positivity))).exists
  have each (i : ℕ) : ∃ f : S, Y.IsNearly (1 / (i + 1)) Z f ∧ ∀ k ∈ Finset.Iic i, ∃ σ γ, σ ∈ Y.all.sec ↑(a + Z + δ k • 𝐡 - (a + Z)) ∧ γ ∈ Y.all.sec ↑(a + Z + δ k • 𝐡 - a) ∧
      ‖Y.fn σ * f - Y.fn γ‖ ≤ 1 / (i + 1) ∧ ∀ l, (W l).dim a - 4 * (1 / (k + 1)) ≤ Mx.rk (T l a (a + Z + δ k • 𝐡) γ) := by
    have pos : 0 < 1 / (i + 1 : ℝ) := by positivity
    obtain ⟨θ, ⟨(p : 0 < θ), small⟩, ⟨close, grow⟩, _, ⟨g, rfl⟩, mem, rank⟩ := ((eventually_mem_nhdsWithin.and ((eventually_all_finset (Finset.Iic i)).2 fun k _ =>
      Ioo_mem_nhdsGT (pδ k))).and (((eventually_mem_nearby cZ H.2 ((Y.hasBasis_nearby Z).mem_of_mem pos)).and (eventually_all.2 (thick · _ pos))).and (near _ pos))).exists
    obtain ⟨g', same, lim⟩ := (mem_wideSec (cv p)).1 mem
    replace lim := nearby_congr lim (mk₃_eq_iff.1 same)
    rw [add_assoc, add_sub_cancel_left] at lim
    refine Eventually.exists (f := Filter.map g tripleUltrafilter) (.and (eventually_map.2 (lim.eventually close)) ((eventually_all_finset _).2 fun k o => eventually_map.2 ?_))
    have gap := sub_pos.2 (small k o).2
    obtain ⟨σ, mσ, γ, mγ, unit, e⟩ := Weak.Rows.exists_left (c := a + Z + δ k • 𝐡) big mem gap (by module)
    have wσ : Y.seq σ ∈ Y.wide.sec ↑(a + Z + δ k • 𝐡 - (a + Z + θ • 𝐡)) :=
      (NearSection₂.of_mem big mσ).mem big (by rw [show a + Z + δ k • 𝐡 - (a + Z + θ • 𝐡) = (δ k - θ) • 𝐡 by module]; exact (big.smul gap).convex)
    have one : 1 ∈ Y.wide.sec ↑(a + Z + θ • 𝐡 - (a + Z)) := Cone.up (g := θ • 𝐡) (Y.wide.one (big.smul p).nonneg) _
    have large l : ∀ᶠ q in tripleUltrafilter, (W l).dim a - 4 * (1 / (k + 1)) ≤ Mx.rk (T l a (a + Z + δ k • 𝐡) (γ q)) := (tendsto_limitMatrix _).eventually_const_le <| by
      have x := (rk_rows (W l) ((Weak.ample H).up top p) one wσ).2.1
      have y := (ker k l).2 _ (by simpa only [add_sub_cancel_left] using Y.wide.mul_mem_sub one wσ) (unit.mul isUnit_one)
      rw [← seq l mγ, ← e]
      linarith only [x, y, rank l, (grow l).1, (rk_rows (W l) ((Weak.ample H).up top p) mem wσ).2.2, pos,
        show 1 / (i + 1 : ℝ) ≤ 1 / (k + 1) from Nat.one_div_le_one_div (Finset.mem_Iic.1 o)]
    filter_upwards [eventually_all.2 large, ((mk₃_eq_iff (a := (Y.fn <| σ ·) * (g · |>.1))).1 ((_root_.map_mul mk₃ ..).trans e)).eventually_le_const pos] with q x y
    exact ⟨σ q, γ q, Y.sec_le (sub_le_sub_left (le_add_of_nonneg_right (big.smul p).nonneg) _) (mσ q), mγ q, y, x⟩
  choose f nearly rest using each
  choose! σ γ mσ mγ close rank using rest
  have small := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp tendsto_first
  have lim : Tendsto (fun q : I => (f q.1).1) tripleUltrafilter (Y.nearby Z) := (Y.hasBasis_nearby Z).tendsto_right_iff.2 fun ε p =>
    (small.eventually_le_const p).mono fun q l => (nearly q.1).mono l le_rfl
  refine ⟨(f ·.1), lim, fun l => le_of_tendsto' (f := fun k : ℕ => (W l).dim a - 4 * (1 / (k + 1 : ℝ))) (x := atTop)
    (by simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4).const_sub ((W l).dim a)) fun k => ?_⟩
  have o (q : I) : k ∈ Finset.Iic (max q.1 k) := by simp
  have e : Y.seq (fun q => σ (max q.1 k) k) * mk₃ (fun q : I => (f q.1).1) = Y.seq fun q => γ (max q.1 k) k := (_root_.map_mul mk₃ ..).symm.trans <| mk₃_eq_iff.2 <|
    squeeze_zero' (.of_forall fun _ => norm_nonneg _) ((tendsto_first.eventually_ge_atTop k).mono fun q l => by simpa [l] using close q.1 k (Finset.mem_Iic.2 l)) small
  refine le_trans ?_ (rk_rows (W l) top (Cone.up (F := Y.wide) ((mem_wideSec cZ).2 ⟨_, rfl, lim⟩) a)
    ((NearSection₂.of_mem big fun q => mσ _ k (o q)).mem big (by rw [add_sub_cancel_left]; exact (big.smul (pδ k)).convex))).1
  rw [e, seq l fun q => mγ _ k (o q)]
  exact ge_of_tendsto' (tendsto_limitMatrix _) fun q => rank _ k (o q) l

theorem exists_bijective (h : HasMatrices 𝓑 S) (am : Weak.ample H a) (cZ : IsConvex Z.1) (on : OnBase 𝓑 Z) (flat : ∀ l, (Cone.of Y.wide (W l) am).IsFlat 𝓑 Y.steady)
    (thick : ∀ l, ∀ ε > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, (W l).dim (a + Z + θ • 𝐡) ≤ (W l).dim (a + Z) + ε ∧ (W l).Kernels (a + Z) (θ • 𝐡) ε) :
    ∃ g : I → S, Tendsto (g · |>.1) tripleUltrafilter (Y.nearby Z) ∧ ∀ l, (W l).dim (a + Z) = (W l).dim a ∧ Mx.rk ((W l).act a (a + Z) (mk₃ (g · |>.1))) = (W l).dim a := by
  let χ := Y.steady.comp ((rationals Y).comp (Pi.constRingHom ..))
  have const c : χ c ∈ Y.wide.sec 0 := steady_mem (Y.const_mem_sec _)
  have zero : IsConvex (0 : Deg H).1 := (convex P).Convex.zero_mem
  obtain ⟨g, lim, le⟩ := exists_diagonal (S := S) seq big am cZ thick fun ε p => (Cone.eventually_section flat h.stocks χ const big on cZ zero p).mono fun θ ⟨s, o, m, k⟩ =>
    ⟨s, o, by convert m using 3; abel, fun l => (Cone.rk_of a a (zero_add a) (zero_add a)).ge.trans ((k l).2.trans
      (add_le_add (Cone.rk_of a (a + Z + θ • 𝐡) (zero_add a) (by abel)).le le_rfl))⟩
  refine ⟨g, lim, fun l => ⟨?_, ((W l).rk_le_left (Cone.up (F := Y.wide) ((mem_wideSec cZ).2 ⟨_, rfl, lim⟩) a)).antisymm (le l)⟩⟩
  have := Cone.dim_eq flat h.stocks χ const big on cZ zero l
  rwa [Cone.dim, Cone.dim, Cone.rk_of (a + Z) (a + Z), Cone.rk_of a a] at this

end FormsAsCovers.Summit.Robustness.Link.Wide

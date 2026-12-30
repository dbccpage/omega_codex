import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Solutions.ConstantSequences
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.BigradedPresentation

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over
open Grand.Limit (Divisors)
open Products.Lat (unit unit_mem)
open Fintype (card)

local notation "I" => ℕ × ℕ × ℕ
variable {F P α β β' γ ι : Type} [OpField F] [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {L : Flat fun _ => M} [Fintype α] [Fintype β]
  [Fintype β'] [Fintype γ] [Fintype ι] {a u v w θ : ℝ × ℝ} {μ r : ℝ} {m N : ℕ}

namespace Degrees
variable (D : Degrees H) {y : Y.flat.Fn} {z : Matrix α β Y.flat.Fn}

variable (L) in
def reduced (y : Y.flat.Fn) (θ : ℝ × ℝ) (m : ℕ) (z : Matrix α β Y.flat.Fn) (u v : ℝ × ℝ) : Submodule Y.flat.Cᵐᵒᵖ (α → L.mod.obj (D.deg v)) :=
  (blocks (Free.act L (D.deg (v + m • θ - u)) (D.deg (v + m • θ)) <| z · ·)).range.comap (onEach α L _ _ (y ^ m)) ⊔ (onEach α L (D.deg (v - θ)) _ y).range

omit [Fintype α] in
theorem each_each {y'} (m : y ∈ Y.wideSec (D.deg θ)) (m' : y' ∈ Y.wideSec (D.deg u)) (l : a + θ ≤ v) (k : v + u ≤ w) (x) :
    onEach α L _ (D.deg w) y' (onEach α L (D.deg a) (D.deg v) y x) = onEach α L _ _ (y' * y) x := funext fun _ => Free.act_act L (D.sub_mem m l) (D.sub_mem m' k) _

omit [Fintype α] in
theorem each_blocks {b y' u' θ'} {z' : Matrix α β Y.flat.Fn} (m : y ∈ Y.wideSec (D.deg θ)) (m' : y' ∈ Y.wideSec (D.deg θ')) (k : ∀ i j, z i j ∈ Y.wideSec (D.deg u))
    (k' : ∀ i j, z' i j ∈ Y.wideSec (D.deg u')) (e : ∀ i j, y * z i j = z' i j * y') (l : a + u ≤ v ∧ v + θ ≤ w) (l' : a + θ' ≤ b ∧ b + u' ≤ w) (x) :
    onEach α L _ (D.deg w) y (blocks (Free.act L (D.deg a) (D.deg v) <| z · ·) x) = blocks (Free.act L (D.deg b) _ <| z' · ·) (onEach β L _ _ y' x) := funext fun i => by
  simp only [onEach, LinearMap.compLeft_apply, Function.comp, blocks_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Free.act_act L (D.sub_mem (k i j) l.1) (D.sub_mem m l.2), Free.act_act L (D.sub_mem m' l'.1) (D.sub_mem (k' i j) l'.2), e]

theorem pow_mem (m : y ∈ Y.wideSec (D.deg θ)) : ∀ j : ℕ, y ^ j ∈ Y.wideSec (D.deg (j • θ))
  | 0 => by rw [pow_zero, zero_smul]; exact D.one_wide
  | j + 1 => by rw [pow_succ, succ_nsmul, map_add]; exact Y.wide.mul (pow_mem m j) m

omit [Fintype α] in
theorem layers_le (my : y ∈ Y.wideSec (D.deg θ)) (mz : ∀ i j, z i j ∈ Y.wideSec (D.deg u)) (comm : ∀ i j, Commute y (z i j)) (θ0 : 0 ≤ θ) (l : a + N • θ ≤ w) (k : w ≤ v) (more : N ≤ m) :
    N * Rk (onEach α L (D.deg a) (D.deg v) 1).range (D.reduced L y θ m z u v) ≤ Rk ⊤ (blocks (Free.act L (D.deg (w - u)) (D.deg w) <| z · ·)).range := by
  let A (j : ℕ) := (blocks (Free.act L (D.deg (w - u)) (D.deg w) <| z · ·)).range ⊔ (onEach α L (D.deg (w - j • θ)) (D.deg w) (y ^ j)).range
  have anti : Antitone A := antitone_nat_of_succ_le fun j => sup_le_sup_left (by
    rintro _ ⟨x, rfl⟩; exact ⟨_, (D.each_each (v := w - j • θ) my (D.pow_mem my j) (le_of_eq (by module)) (sub_add_cancel ..).le x).trans (by rw [pow_succ])⟩) _
  refine le_trans ?_ ((Rk.sum_chain anti N).trans_le (Rk.mono le_top le_sup_left))
  refine le_trans (by simp) (Finset.card_nsmul_le_sum _ _ (Rk (onEach α L (D.deg a) (D.deg v) 1).range (D.reduced L y θ m z u v)) fun j lt => ?_)
  replace lt := Finset.mem_range_le lt
  have low : a + j • θ ≤ w := le_trans (by gcongr) l
  refine le_trans (b := Rk (onEach α L (D.deg a) (D.deg w) (y ^ j)).range (A (j + 1))) ?_ (Rk.mono_left (le_sup_of_le_right ?_))
  swap; · rintro _ ⟨x, rfl⟩; exact ⟨_, (D.each_each D.one_wide (D.pow_mem my j) (by rwa [add_zero, le_sub_iff_add_le]) (sub_add_cancel ..).le x).trans (by rw [mul_one])⟩
  rw [Rk.range_left, Rk.range_left]
  refine Rk.anti_right fun x mem => ?_
  obtain ⟨_, ⟨t, rfl⟩, _, ⟨x', rfl⟩, e⟩ := Submodule.mem_sup.1 mem
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (lt.trans more)
  have j0 := nsmul_nonneg θ0 j
  have high : w + i • θ ≤ v + (i + j) • θ := by gcongr; omega
  have next : w - (j + 1) • θ + θ ≤ v := le_trans (le_of_eq (by module)) ((sub_le_self w j0).trans k)
  replace e := congrArg (onEach α L _ (D.deg (v + (i + j) • θ)) (y ^ i)) e
  rw [LinearMap.map_add (onEach ..), D.each_each (D.pow_mem my _) (D.pow_mem my _) (sub_add_cancel ..).le high, D.each_each (D.pow_mem my _) (D.pow_mem my _) low high,
    D.each_blocks (b := v + (i + j) • θ - u) (D.pow_mem my i) (D.pow_mem my i) mz mz (comm · · |>.pow_left i) ⟨(sub_add_cancel ..).le, high⟩
      ⟨by rwa [sub_add_eq_add_sub, sub_le_sub_iff_right], (sub_add_cancel ..).le⟩, ← pow_add, ← pow_add] at e
  refine Submodule.mem_sup.2 ⟨_, ⟨_, (eq_sub_of_add_eq e).trans ?_⟩, onEach α L _ _ y x',
    ⟨_, (D.each_each D.one_wide my (by rwa [add_zero, le_sub_iff_add_le]) (sub_add_cancel ..).le x').trans (by rw [mul_one])⟩, sub_add_cancel ..⟩
  rw [LinearMap.map_sub (onEach ..), D.each_each my (D.pow_mem my _) next le_rfl, D.each_each D.one_wide (D.pow_mem my _) ((add_le_add_right j0 a).trans (low.trans k)) le_rfl, mul_one,
    ← pow_succ]; rfl

omit [Fintype α] in
theorem range_pad {a b : Deg H} (z : Matrix α β Y.flat.Fn) : (blocks (Free.act L a b <| z.fromCols (0 : Matrix α β' _) · ·)).range = (blocks (Free.act L a b <| z · ·)).range ∧
    (blocks (Free.act L a b <| (0 : Matrix α β' _).fromCols z · ·)).range = (blocks (Free.act L a b <| z · ·)).range := by
  have zero (x) : Free.act L a b 0 x = 0 := by simpa using act_sum L (a := a) (b := b) (α := Empty) (s := nofun) nofun x
  constructor <;> refine le_antisymm ?_ ?_ <;> rintro _ ⟨x, rfl⟩ <;> [use x ∘ .inl; use Sum.elim x 0; use x ∘ .inr; use Sum.elim 0 x] <;> funext i <;>
    simp [blocks_apply, show Free.act L a b 0 = 0 from LinearMap.ext zero] <;> exact Finset.sum_const_zero

end Degrees

variable [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {Q : Boxed Y.C F} {y : Subring.center Y.Ring}

variable (T L Q y θ μ) in
structure NearSectionPair.IsBoxed : Prop where
  kills : ∃ R : T.Trivial L, R.Kills θ Q y
  even : T.IsEven L
  fixed (x : F) : x ∈ S.fixedElements T.reserved
  big : 0 < X.vol (T.deg 1)
  bal : S.IsBalanced Q μ
  unit : IsUnit y
  nonneg : 0 ≤ θ
  mem : y.1 ∈ Y.all.sec (T.deg θ)

def Projects {A : Type} (f : A → Y.Fn) (π : I → Matrix α α A) (z : Matrix α β Y.flat.Fn) : Prop :=
  letI e : Matrix α α Y.flat.Fn := limitMatrix (π · |>.map f); e * z = z ∧ Mx.rk e ≤ Mx.rk z

namespace NearSectionPair.IsBoxed
variable (h : T.IsBoxed L θ μ Q y)
include h

theorem exists_numerators {s : ι → Y.flat.Fn} (m : ∀ i, s i ∈ Y.wideSec (T.deg u)) : ∃ τ t : Y.flat.Fn, t ∈ Y.wideSec (T.deg 0) ∧ τ * t = 1 ∧
    ∀ i, ∃ b : I → Y.Ring, (∀ q, b q ∈ Y.all.sec (T.deg (u + 1))) ∧ s i * τ = Y.seq b := by
  have big : X.IsBig (T.deg 1) := ⟨T.isConvex zero_le_one, T.nonneg zero_le_one, h.big⟩
  obtain ⟨τ, den, all⟩ := exists_dens big m
  obtain ⟨t, mem, inv⟩ := den.exists_inv big
  refine ⟨_, t, by rwa [map_zero], inv, fun i => ?_⟩
  obtain ⟨b, fat, e⟩ := all i
  obtain ⟨δ, k⟩ := Eventually.exists fat
  refine ⟨fun q => if δ.1 q ≤ 1 then b q else 0, fun q => ?_, e.trans (mk₃_congr ((δ.2.2.eventually_le_const one_pos).mono fun q l => by simp [l]))⟩
  dsimp only; split_ifs with l
  exacts [Y.sec_le (by rw [map_add]; exact add_le_add_right (smul_le_of_le_one_left (T.nonneg zero_le_one) l) _) (k q), zero_mem _]

theorem Rk_top (p : 0 ≤ v) : Rk (⊤ : Submodule Y.flat.Cᵐᵒᵖ (α → L.mod.obj (T.deg v))) ⊥ = .ofReal (card α * area v) := by
  obtain ⟨R, -⟩ := h.kills
  have : Rk (⊤ : Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj (T.deg v))) ⊥ = .ofReal (area v) :=
    (PermutationTwist.Rk_sub S.γ ⊤ ⊥).symm.trans ((Rk.map_eq (R.injective p) ⊤ ⊥).symm.trans (by rw [Submodule.map_top, Submodule.map_bot, R.range p, S.Rk_upTo]))
  rw [← Submodule.pi_top .univ, ← Submodule.pi_univ_bot, Rk.pi, this]; simp [ENNReal.ofReal_mul]

theorem finite (p : 0 ≤ v) (A B : Submodule Y.flat.Cᵐᵒᵖ (α → L.mod.obj (T.deg v))) : Rk A B ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((Rk.mono le_top bot_le).trans (h.Rk_top p).le)

theorem codim (p : 0 ≤ v) (A : Submodule Y.flat.Cᵐᵒᵖ (α → L.mod.obj (T.deg v))) : (Rk ⊤ A).toReal + (Rk A ⊥).toReal = card α * area v := by
  rw [← ENNReal.toReal_add (h.finite p _ _) (h.finite p _ _), Rk.add_of_le le_top bot_le, h.Rk_top p, ENNReal.toReal_ofReal (by have := area_nonneg v; positivity)]

theorem le_codim {z : γ → ι → Matrix α β Y.flat.Fn} {π : γ → ι → I → Matrix α α Q.ring} (mz : ∀ g i k l, z g i k l ∈ Y.wideSec (T.deg u))
    (proj : ∀ g i, Projects (T.ι ·.1) (π g i) (z g i)) (lim : Tendsto (fun q => (Rk (⨅ g, ⨆ i, Mx.img ((π g i q).map Q.ρ)) ⊥).toReal) tripleUltrafilter (𝓝 r)) (p₁ : 0 < a.1) (p₂ : 0 < a.2)
    (u0 : 0 ≤ u) (le : a ≤ v ∧ θ ≤ v ∧ u ≤ v) (m) :
    (card α - r) / weight μ a ≤ (Rk (onEach α L (T.deg a) (T.deg v) 1).range (⨅ g, (⨆ i, T.reduced L (Y.steady y) θ m (z g i) u v))).toReal := by
  classical
  obtain ⟨⟨R, kills⟩, τ, t, narrow, inv, all⟩ := And.intro h.kills (h.exists_numerators fun p : γ × ι × α × β => mz p.1 p.2.1 p.2.2.1 p.2.2.2)
  obtain ⟨D, l⟩ : ∃ D : ℝ, u + 1 ≤ (D, D) := exists_ge_ge ..
  choose b sec eq using fun g i k l => all (g, i, k, l)
  replace sec (g i k j q) := Y.sec_le (T.mono l) (sec g i k j q)
  have D0 := (add_nonneg u0 zero_le_one).trans l; have a0 : 0 ≤ a := ⟨p₁.le, p₂.le⟩; have m0 := nsmul_nonneg h.nonneg m
  have big : X.IsBig (T.deg 1) := ⟨T.isConvex zero_le_one, T.nonneg zero_le_one, h.big⟩
  have wide (g i k j) := (NearSection₂.of_mem big (sec g i k j)).mem big (T.isConvex D0)
  have pow : (y ^ m).1 ∈ Y.all.sec (T.deg (m • θ)) := by
    clear m0; induction m with
    | zero => simpa using Y.all.one le_rfl
    | succ m k => rw [pow_succ, succ_nsmul, map_add]; exact Y.all.mul k h.mem
  have sub {u v w} {s} (m : s ∈ Y.all.sec (T.deg u)) (l : v + u ≤ w) : s ∈ Y.all.sec ↑(T.deg w - T.deg v) := map_sub T.deg .. ▸ Y.sec_le (T.mono (le_sub_iff_add_le'.2 l)) m
  have rows : a ≤ v ∧ v - θ + θ ≤ v ∧ v + m • θ ≤ v + m • θ + (D, D) ∧ v + m • θ - u + (D, D) ≤ v + m • θ + (D, D) := by simp [le, D0, u0]
  have null (p : γ × ι × α × β) : Tendsto (fun q => ‖∑ k, T.ι ((1 - π p.1 p.2.1 q) p.2.2.1 k).1 * Y.fn (b p.1 p.2.1 k p.2.2.2 q)‖) tripleUltrafilter (𝓝 0) := mk₃_eq_zero.1 <| by
    obtain ⟨g, i, a, l⟩ := p
    have := congrArg (· * τ) (congrFun₂ (proj g i).1 a l)
    simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc, eq] at this
    refine .trans ?_ (sub_eq_zero.2 this.symm)
    simp only [limitMatrix, Matrix.of_apply, seq_apply, ← map_mul, ← map_sum, ← map_sub]
    refine congrArg _ (funext fun q => ?_)
    simp only [Matrix.sub_apply, AddSubgroupClass.coe_sub, map_sub, sub_mul, Finset.sum_sub_distrib, Pi.sub_apply, Finset.sum_apply]
    exact congrArg (· - _) ((Fintype.sum_eq_single a fun k n => by simp [n.symm]).trans (by simp))
  have key := Rk_limits_le (fun q => Trivial.steady_le h.even h.fixed h.bal kills (h.unit.pow m) h.mem pow (sec · · · · q) (π · · q) p₁ p₂
    ⟨sub_nonneg.2 le.2.1, sub_nonneg.2 (le_add_of_le_of_nonneg le.2.2 m0), h.nonneg, m0, D0.1⟩ rows)
    (((lim.add_const _).add (((tendsto_finsetSum _ fun p _ => (null p).const_mul _).const_mul _).const_mul _)).div_const _)
  simp only [mul_zero, Finset.sum_const_zero, add_zero] at key
  have pos := weight_pos h.bal.pos p₁ p₂; have := h.bal.pos; have r0 : 0 ≤ r := ge_of_tendsto' lim fun _ => by positivity
  rw [Rk.range_left, eq_sub_of_add_eq (h.codim a0 _)]
  refine le_trans (le_of_eq ?_) (sub_le_sub_left (ENNReal.toReal_le_of_le_ofReal (by positivity) ((Rk.mono_left ?_).trans key)) _)
  · rw [area, max_eq_left p₁.le, max_eq_left p₂.le, weight]; field_simp; ring
  rw [Submodule.comap_iInf]
  refine le_trans (iInf_mono fun g => le_trans (Submodule.comap_mono (iSup_le fun i => sup_le ?_ ?_))
    (Y.steady.map_one ▸ isLimitOf_each (α := α) (L := L) (sub (Y.all.one (T.nonneg le_rfl)) ((add_zero a).trans_le le.1)) :).comap_le) (limits_iInf _)
  swap; · exact (isLimitOf_each (sub h.mem rows.2.1)).range_le.trans (limits_mono fun _ => le_sup_right)
  refine le_trans ?_ (((Submodule.comap_mono (isLimitOf_blocks (fun k l q => sub (sec g i k l q) rows.2.2.2) fun k l => T.sub_mem (wide g i k l) rows.2.2.2).range_le).trans
    (isLimitOf_each (sub pow rows.2.2.1)).comap_le).trans (limits_mono fun q => le_sup_of_le_left (le_iSup_of_le i le_rfl)))
  refine fun x ⟨s, e⟩ => ⟨_, (T.each_blocks (z' := .of (Y.seq <| b g i · ·)) T.one_wide narrow (mz g i) (wide g i) (fun k l => ?_) ⟨(sub_add_cancel ..).le, by simpa⟩
    ⟨(add_zero _).le, rows.2.2.2⟩ s).symm.trans ?_⟩
  · rw [Matrix.of_apply, ← eq, mul_assoc, inv, one_mul, mul_one]
  rw [e, T.each_each (T.pow_mem (steady_mem h.mem) m) T.one_wide le_rfl (by simpa), one_mul, ← map_pow]; rfl

theorem le_ideal (p₁ : 0 < a.1) (p₂ : 0 < a.2) (l : a ≤ v) (k : θ ≤ v) :
    card α / weight μ a ≤ (Rk (onEach α L (T.deg a) (T.deg v) 1).range (onEach α L (T.deg (v - θ)) _ (Y.steady y)).range).toReal := by
  have one := h.le_codim (α := α) (β := Empty) (γ := Unit) (ι := Unit) (z := 0) (π := 0) (r := 0) (u := 0) (by simp) (fun _ _ => ⟨Subsingleton.elim .., le_trans
    (le_of_tendsto' (tendsto_limitMatrix _) fun _ => by simp) (Mx.rk_nonneg _)⟩) (by simp [Mx.img_zero]) p₁ p₂ le_rfl ⟨l, k, h.nonneg.trans k⟩ 0
  simp only [Pi.zero_apply, iSup_const, iInf_const, sub_zero] at one
  exact one.trans (ENNReal.toReal_mono (h.finite (h.nonneg.trans k) _ _) (Rk.anti_right le_sup_right))

theorem ideal_le (k : θ ≤ v) : (Rk ⊤ (onEach α L (T.deg (v - θ)) (T.deg v) (Y.steady y)).range).toReal ≤ card α * (area v - area (v - θ)) := by
  classical
  have ideal := (h.even.planar (y := .diagonal fun _ : α => Y.steady y) (sub_nonneg.2 k) (sub_le_self v h.nonneg) fun i j => by
    rw [sub_sub_cancel, Matrix.diagonal_apply]; split_ifs; exacts [steady_mem h.mem, zero_mem _]).1
  have zero (x) : Free.act L (T.deg (v - θ)) (T.deg v) 0 x = 0 := by simpa using act_sum L (b := T.deg v) (α := Empty) (s := nofun) nofun x
  rw [show Yoneda.blocks _ = onEach α L (T.deg (v - θ)) (T.deg v) (Y.steady y) from LinearMap.ext fun x => funext fun i => (blocks_apply ..).trans
    ((Fintype.sum_eq_single i fun j n => by rw [Matrix.diagonal_apply_ne' _ n, zero]).trans (by rw [Matrix.diagonal_apply_eq]; rfl)),
    show Mx.rk (Matrix.diagonal fun _ : α => Y.steady y) = card α by
      simp [Mx.rk_diagonal, show ‖Y.steady y.1‖ = 1 from isUnit_iff_rank.1 ((h.unit.map (Subring.subtype _)).map Y.steady)], len] at ideal
  linarith [h.codim (h.nonneg.trans k) (onEach α L (T.deg (v - θ)) _ (Y.steady y)).range]

theorem le_degree : μ ≤ θ.2 := by
  have μ0 := h.bal.pos
  have lim {f : ℝ → ℝ} (c : ContinuousAt f 0) := c.tendsto.comp tendsto_inv_atTop_zero
  refine le_trans (by simp) (le_of_tendsto (lim (f := fun x => (μ⁻¹ + x)⁻¹) (by fun_prop (disch := positivity))) ((eventually_gt_atTop θ.2).mono fun c l => ?_))
  refine (ge_of_tendsto (lim (f := fun x => θ.2 + θ.1 * (c - θ.2) * x) (by fun_prop)) ((eventually_gt_atTop θ.1).mono fun p k => ?_)).trans (by simp)
  have p0 : 0 < p := h.nonneg.1.trans_lt k; have c0 : 0 < c := h.nonneg.2.trans_lt l; have le : θ ≤ (p, c) := ⟨k.le, l.le⟩
  have := (h.le_ideal (α := Unit) (a := (p, c)) p0 c0 le_rfl le).trans ((ENNReal.toReal_mono (h.finite (h.nonneg.trans le) _ _) (Rk.mono_left le_top)).trans (h.ideal_le le))
  rw [area_of (h.nonneg.trans le), area_of (sub_nonneg.2 le), Fintype.card_unit, Nat.cast_one] at this
  refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ (this.trans_eq ?_)) p0 <;> dsimp [weight] <;> field_simp; ring

theorem abs_le {z : Bool → Matrix α β Y.flat.Fn} {π : Bool → I → Matrix α α Q.ring} (mz : ∀ i k l, z i k l ∈ Y.wideSec (T.deg u)) (proj : ∀ i, Projects (T.ι ·.1) (π i) (z i))
    (lim : Tendsto (fun q => (Rk (Mx.img ((π true q).map Q.ρ)) (Mx.img ((π false q).map Q.ρ))).toReal) tripleUltrafilter (𝓝 r)) (p₁ : 0 < a.1) (p₂ : 0 < a.2) (u0 : 0 ≤ u) (N0 : 0 < N)
    (le : a + N • θ ≤ w ∧ u ≤ w ∧ w ≤ v ∧ N ≤ m) : letI A (i) := T.reduced L (Y.steady y) θ m (z i) u v; letI k := (weight μ a)⁻¹
    letI δ := area v - area (v - θ) - k + |area w / N - k| + |area w - area (w - u)| / N
    |(Rk (A true) (A false)).toReal - r * k| ≤ card α * δ ∧ (Rk ⊤ (A false)).toReal ≤ (card α - Mx.rk (z false)) * k + card α * δ := by
  classical
  have a0 : 0 ≤ a := ⟨p₁.le, p₂.le⟩; have w0 := u0.trans le.2.1; have v0 := w0.trans le.2.2.1
  have rows : a ≤ v ∧ θ ≤ v ∧ u ≤ v := ⟨(le_add_of_nonneg_right (nsmul_nonneg h.nonneg N)).trans (le.1.trans le.2.2.1),
    (le_add_of_nonneg_of_le a0 (le_self_nsmul h.nonneg N0.ne')).trans (le.1.trans le.2.2.1), le.2.1.trans le.2.2.1⟩
  obtain ⟨ρ, size, small⟩ : ∃ ρ : Bool → ℝ, (∀ i, Tendsto (fun q => (Rk (Mx.img ((π i q).map Q.ρ)) ⊥).toReal) tripleUltrafilter (𝓝 (ρ i))) ∧ ∀ i, ρ i ≤ Mx.rk (z i) :=
    ⟨_, fun i => (tendsto_limitMatrix (π i · |>.map Q.ρ)).congr fun _ => by rw [Mx.Rk_img, ENNReal.toReal_ofReal (Mx.rk_nonneg _)], fun i =>
      (le_of_tendsto_of_tendsto' (tendsto_limitMatrix _) (tendsto_limitMatrix _) fun q => (Q.rk_le _).trans (Mx.rk_map (φ := T.ι) T.ι.rank_map _).ge).trans (proj i).2⟩
  have sum := h.le_codim (γ := Unit) (z := fun _ => z) (π := fun _ => π) (fun _ => mz) (fun _ => proj) ((lim.add (size false)).congr fun q => by
    rw [iInf_const, iSup_bool_eq, ← ENNReal.toReal_add (Rk_pi_ne_top _ _) (Rk_pi_ne_top _ _), ← Rk.sup_self, Rk.add_of_le le_sup_right bot_le]) p₁ p₂ u0 rows m
  have meet := h.le_codim (ι := Unit) (z := fun g _ => z g) (π := fun g _ => π g) (fun g _ => mz g) (fun g _ => proj g) (((size true).sub lim).congr fun q => by
    simp only [iSup_const, iInf_bool_eq]
    rw [sub_eq_iff_eq_add', ← ENNReal.toReal_add (Rk_pi_ne_top _ _) (Rk_pi_ne_top _ _), ← Rk.inf_right, inf_bot_eq]) p₁ p₂ u0 rows m
  have one := h.le_ideal (α := α) p₁ p₂ rows.1 rows.2.1; have ideal := h.ideal_le (α := α) rows.2.1
  simp only [Pi.zero_apply, iSup_const, iInf_const, iInf_bool_eq, iSup_bool_eq, div_eq_mul_inv] at sum meet one
  have mono {A B A' B' : Submodule _ (α → L.mod.obj (T.deg v))} (a : A ≤ A') (b : B' ≤ B) := ENNReal.toReal_mono (h.finite v0 _ _) (Rk.mono a b)
  have add (A B : Submodule Y.flat.Cᵐᵒᵖ (α → L.mod.obj (T.deg v))) : (Rk ⊤ (A ⊔ B)).toReal + (Rk A B).toReal = (Rk ⊤ B).toReal ∧
      (Rk ⊤ A).toReal + (Rk A B).toReal = (Rk ⊤ (A ⊓ B)).toReal := by
    simp only [← ENNReal.toReal_add (h.finite v0 _ _) (h.finite v0 _ _)]
    exact ⟨by rw [← Rk.sup_self A, Rk.add_of_le le_top le_sup_right], by rw [Rk.inf_right, top_inf_eq]⟩
  have k0 := inv_pos.2 (weight_pos h.bal.pos p₁ p₂)
  generalize (weight μ a)⁻¹ = k at *
  have upper (i) : (Rk ⊤ (T.reduced L (Y.steady y) θ m (z i) u v)).toReal ≤ (card α - Mx.rk (z i)) * k + card α * (area v - area (v - θ) - k + |area w / N - k| + |area w - area (w - u)| / N) := by
    have layer := ENNReal.toReal_mono (h.finite w0 _ _) (T.layers_le (L := L) (steady_mem h.mem) (mz i) (fun _ _ => (Subring.mem_center_iff.1 (steadyCenter y).2 _).symm) h.nonneg le.1
      le.2.2.1 le.2.2.2)
    have image := (h.even.planar (y := z i) (sub_nonneg.2 le.2.1) (sub_le_self w u0) (by rw [sub_sub_cancel]; exact mz i)).1
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, eq_sub_of_add_eq (h.codim w0 _), ← le_div_iff₀' (by positivity)] at layer
    replace layer := layer.trans (div_le_div_of_nonneg_right (sub_le_sub_left image _) N.cast_nonneg)
    have z0 := Mx.rk_nonneg (z i); have z1 := Mx.rk_le_rows (z i)
    have last : (card α * area w - Mx.rk (z i) * area (w - u)) / N ≤ (card α - Mx.rk (z i)) * k + card α * |area w / N - k| + card α * (|area w - area (w - u)| / N) := by
      calc _ = (card α - Mx.rk (z i)) * k + (card α - Mx.rk (z i)) * (area w / N - k) + Mx.rk (z i) * ((area w - area (w - u)) / N) := by ring
        _ ≤ (card α - Mx.rk (z i)) * k + (card α - Mx.rk (z i)) * |area w / N - k| + Mx.rk (z i) * (|area w - area (w - u)| / N) := by
          have := sub_nonneg.2 z1; grw [← le_abs_self, ← le_abs_self]
        _ ≤ _ := by gcongr; linarith
    generalize (onEach α L (T.deg a) (T.deg v) 1).range = O at layer one
    linarith [(add O (T.reduced L (Y.steady y) θ m (z i) u v)).1, (add O (onEach α L (T.deg (v - θ)) _ (Y.steady y)).range).1,
      mono (le_refl ⊤) (sup_le_sup_left (show (onEach α L (T.deg (v - θ)) _ (Y.steady y)).range ≤ T.reduced L (Y.steady y) θ m (z i) u v from le_sup_right) O)]
  have := add (T.reduced L (Y.steady y) θ m (z true) u v) (T.reduced L (Y.steady y) θ m (z false) u v)
  replace small (i) := mul_le_mul_of_nonneg_right (small i) k0.le
  refine ⟨_root_.abs_le.2 ⟨?_, ?_⟩, upper false⟩ <;> linarith [small true, small false, upper true, upper false, sum.trans (mono le_top le_rfl), meet.trans (mono le_top le_rfl)]

end NearSectionPair.IsBoxed
end FormsAsCovers.Summit.Prime.Yoneda

import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.FamilyLimit

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Diagonal Diagonal.PartialClassEmbedding
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

theorem gauge_foot {Λ V : Type} [Ring Λ] [AddCommGroup V] [Module Λ V] {G : Gauge Λ} {U : ℕ → Submodule Λ V} (mono : Monotone U) {f : Module.End Λ V} (unit : IsUnit f) {n : ℕ} {ε}
    (l : G (U n) ⊥ + ∑ k ∈ .range n, G ((U k).map f) (U (k + 1)) < n * ε) : G (U 0) ((U n).map f) ≤ ε := by
  refine (lt_of_mul_lt_mul_left' (l.trans_le' ?_)).le
  grw [← G.anti_right (Y := U 0) bot_le, ← G.sum_chain' mono, ← Finset.sum_add_distrib]
  refine le_trans (by simp) (Finset.card_nsmul_le_sum _ _ (G (U 0) ((U n).map f)) fun k m => ?_)
  have le := mono (Finset.mem_range_le m)
  refine (G.mono (mono (k + 1).zero_le) (Submodule.map_mono le)).trans (ENNReal.le_of_add_le_add_right (a := G (U k) ⊥)
    ((G.mono_left le).trans_lt (le_self_add.trans_lt l)).ne_top (le_of_eq ?_))
  rw [add_right_comm, G.add_of_le (mono k.le_succ) bot_le, ← G.map_eq ((Module.End.isUnit_iff f).1 unit).1 (U k), Submodule.map_bot, G.swap bot_le bot_le, add_comm]

section

variable {ι F : Type} [OpField F] {l : Filter ι} {a b c e : ι → F}

variable (l a b) in
def Agree : Prop := Tendsto (fun i => ‖a i - b i‖) l (𝓝 0)

namespace Agree

theorem rfl : Agree l a a := by simpa [Agree] using tendsto_const_nhds

theorem symm (h : Agree l a b) : Agree l b a := h.congr fun _ => norm_sub_rev ..

theorem comp {κ : Type} {m : Filter κ} {σ} (h : Agree l a b) (t : Tendsto σ m l) : Agree m (a <| σ ·) (b <| σ ·) := fun _ v => t (h v)

theorem of_le {x y : ι → F} (h : Agree l a b) (k : Agree l c e) (le : ∀ i, ‖x i - y i‖ ≤ ‖a i - b i‖ + ‖c i - e i‖) : Agree l x y :=
  squeeze_zero (fun _ => norm_nonneg _) le (add_zero (0 : ℝ) ▸ Tendsto.add h k)

theorem trans (h : Agree l a b) (k : Agree l b c) : Agree l a c := h.of_le k fun _ => norm_sub_le_norm_sub_add_norm_sub ..

theorem add (h : Agree l a b) (k : Agree l c e) : Agree l (fun i => a i + c i) fun i => b i + e i := h.of_le k fun _ => by grw [add_sub_add_comm, norm_add_le]

theorem mul (h : Agree l a b) (k : Agree l c e) : Agree l (fun i => a i * c i) fun i => b i * e i := h.of_le k fun i => by
  grw [norm_sub_le_norm_sub_add_norm_sub _ (b i * c i), ← sub_mul, ← mul_sub, OpField.rank_mul_le_left, OpField.rank_mul_le_right]

theorem map {K : Type} [OpField K] (h : Agree l a b) (φ : F →+* K) : Agree l (φ <| a ·) (φ <| b ·) := h.congr fun _ => by rw [← map_sub, norm_hom]

theorem eventually {r ε} (h : Agree l a b) (k : Agree l c e) (t : Tendsto (fun i => ‖b i - e i‖) l (𝓝 r)) (lt : r < ε) : ∀ᶠ i in l, ‖a i - c i‖ ≤ ε :=
  (((Tendsto.add h t).add k.symm).eventually_le_const (by simpa)).mono fun i => le_trans (by simpa only [dist_eq_norm] using dist_triangle4 (a i) (b i) (e i) (c i))

end Agree

instance instNeBotProdCurry {κ : Type} {m : Filter κ} [l.NeBot] [m.NeBot] : (l.curry m).NeBot := (frequently_true_iff_neBot _).1 ((frequently_curry_iff _).2 (by simpa))

end

variable {P ι κ : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {l : Filter ι} {D H : P → ℝ} {ε η t a b : ℝ}

local notation "𝔽" => X.self.Fn

theorem mem_sections_of_le₂ {D'} {s : 𝔽} (le : D ≤ D') : s ∈ X.self.secs D → s ∈ X.self.secs D' := Exists.imp fun _ => .imp_left (X.self.sec_le le ·)

def IsFraction (ε : ℝ) (D : P → ℝ) (z : 𝔽) : Prop := ∃ τ : 𝔽ˣ, τ.1 ∈ X.self.secs (ε • X.first) ∧ z * τ ∈ X.self.secs (D + ε • X.first)

def AreFractions (l : Filter ι) (D : P → ℝ) (z : ι → 𝔽) : Prop := ∀ ε > 0, ∀ᶠ i in l, IsFraction ε D (z i)

theorem exists_near_unit (c : IsConvex D) {s : 𝔽} : s ∈ X.self.secs D → ∃ u : 𝔽ˣ, u.1 ∈ X.self.secs D ∧ ‖u - s‖ ≤ 1 - ‖s‖ := by
  rintro ⟨s, m, rfl⟩
  obtain ⟨z, n, c, l, u⟩ := Model.Over.exists_completion c m
  refine ⟨(u.map X.self.fn).unit, ⟨_, add_mem m (add_zero D ▸ X.self.all.mul n (X.self.const_mem_sec c)), rfl⟩, ?_⟩
  change ‖X.self.fn _ - X.self.fn s‖ ≤ _
  grw [map_add, add_sub_cancel_left, map_mul, OpField.rank_mul_le_right, Model.Over.fn_const, norm_op]; exact l

theorem exists_fraction (pos : 0 < ε) {s : 𝔽} : X.self.IsNearly ε D s → ∃ z, IsFraction ε D z ∧ ‖s - z‖ ≤ 2 * ε
  | ⟨τ, m, β, n, large, near⟩ => by
    obtain ⟨u, k, le⟩ := exists_near_unit (s := X.self.fn τ) (X.isBig_first.smul pos).1 ⟨τ, m, rfl⟩
    refine ⟨X.self.fn β * ↑u⁻¹, ⟨u, k, β, n, by simp⟩, ?_⟩
    grw [← u.mul_inv_cancel_right s, ← sub_mul, OpField.rank_mul_le_left, norm_sub_le_norm_sub_add_norm_sub _ (s * X.self.fn τ), ← mul_sub, OpField.rank_mul_le_right]
    linarith

namespace IsFraction

theorem mono {z : 𝔽} (le : η ≤ ε) : IsFraction η D z → IsFraction ε D z :=
  have le := smul_le_smul_of_nonneg_right le X.isBig_first.nonneg
  Exists.imp fun _ => .imp (mem_sections_of_le₂ le) (mem_sections_of_le₂ (add_le_add le_rfl le))

theorem copy {z : 𝔽} (γ : 𝔖) : IsFraction ε D z → IsFraction ε D (γ • z)
  | ⟨τ, a, b⟩ => ⟨τ.map (MulSemiringAction.toRingHom _ _ γ).toMonoidHom, Model.Over.smul_mem_sections_of_mem γ a, by simpa using Model.Over.smul_mem_sections_of_mem γ b⟩

theorem inv {u : 𝔽ˣ} : IsFraction ε 0 u.1 → IsFraction ε 0 u⁻¹.1
  | ⟨τ, a, b⟩ => ⟨u * τ, by simpa using b, by simpa⟩

theorem exists_unit {z : 𝔽} (c : IsConvex D) (pos : 0 < ε) : IsFraction ε D z → ∃ u : 𝔽ˣ, IsFraction ε D u.1 ∧ ‖u - z‖ ≤ 1 - ‖z‖
  | ⟨τ, a, b⟩ => by
    obtain ⟨u, m, le⟩ := exists_near_unit (Divisors.add_mem c (X.isBig_first.smul pos).1) b
    refine ⟨u * τ⁻¹, ⟨τ, a, by simpa⟩, ?_⟩
    grw [← τ.mul_inv_cancel_right z, Units.val_mul, ← sub_mul, OpField.rank_mul_le_left, le, OpField.rank_mul_le_left (z * τ)]

end IsFraction

theorem exists_fractions (c : IsConvex D) {s : ι → 𝔽} (h : Tendsto s l (X.self.nearby D)) : letI m := (𝓝[>] (0 : ℝ)).curry l
    ∃ z, AreFractions m D z ∧ Agree m z (s ·.2) ∧ (Tendsto (‖s ·‖) l (𝓝 1) → ∀ p, IsUnit (z p)) := by
  have (p : ℝ × ι) : ∃ (z : 𝔽) (u : 𝔽ˣ), 0 < p.1 ∧ X.self.IsNearly p.1 D (s p.2) → (IsFraction p.1 D z ∧ ‖s p.2 - z‖ ≤ 2 * p.1) ∧ IsFraction p.1 D u.1 ∧ ‖u - z‖ ≤ 1 - ‖z‖ := by
    by_cases k : 0 < p.1 ∧ X.self.IsNearly p.1 D (s p.2)
    exacts [(exists_fraction k.1 k.2).imp fun _ a => (a.1.exists_unit c k.1).imp fun _ b _ => ⟨a, b⟩, ⟨0, 1, k.elim⟩]
  choose z u good using this
  replace good := Eventually.mono (f := (𝓝[>] (0 : ℝ)).curry l) (eventually_curry_iff.2 (eventually_nhdsWithin_of_forall fun ε p =>
    (h.eventually_mem ((Model.Over.hasBasis_nearby D).mem_of_mem p)).mono fun _ => .intro p)) good
  have lim : Tendsto Prod.fst ((𝓝[>] (0 : ℝ)).curry l) (𝓝 0) := (tendsto_fst.mono_left curry_le_prod).mono_right nhdsWithin_le_nhds
  have near : Agree _ (s ·.2) z := squeeze_zero' (.of_forall fun _ => norm_nonneg _) (good.mono fun _ k => k.1.2) (by simpa using lim.const_mul 2)
  by_cases one : Tendsto (‖s ·‖) l (𝓝 1)
  · refine ⟨(u ·), fun ε p => (good.and (lim.eventually_le_const p)).mono fun _ k => k.1.2.1.mono k.2, .trans ?_ near.symm, by simp⟩
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (good.mono fun p k => ?_) (by simpa using Tendsto.add near ((one.comp (tendsto_snd.mono_left curry_le_prod)).const_sub 1))
    linarith [k.2.2, norm_sub_norm_le (s p.2) (z p)]
  exact ⟨z, fun ε p => (good.and (lim.eventually_le_const p)).mono fun _ k => k.1.1.1.mono k.2, near.symm, one.elim⟩

def Within (A : Native X) (ε : ℝ) (δ : ℝ≥0∞) (U W : A.Sub) : Prop := ∃ w, ‖w‖ ≤ ε ∧ 𝔤 U (W ⊔ (A.y w).range) ≤ δ

namespace Within

variable {A : Native X} {δ : ℝ≥0∞} {U W : A.Sub}

theorem near {c z} (le : ‖z - c‖ ≤ η) : Within A ε δ (U.map (A.y c)) W → Within A (ε + η) δ (U.map (A.y z)) W
  | ⟨w, small, k⟩ => by
    obtain ⟨x, a, b, l⟩ := exists_dvd_both w (z - c)
    refine ⟨x, by linarith, ?_⟩
    have : U.map (A.y z) ≤ U.map (A.y c) ⊔ (A.y (z - c)).range := fun _ ⟨v, m, e⟩ => Submodule.mem_sup.2 ⟨_, ⟨v, m, rfl⟩, _, ⟨v, rfl⟩, by simpa⟩
    grw [this, Gauge.sup_le_add, Gauge.eq_zero _ (le_sup_of_le_right (range_le_of_dvd A.y b)), add_zero, ← range_le_of_dvd A.y a, k]

theorem map (s) : Within A ε δ U W → Within A ε δ (U.map (A.y s)) (W.map (A.y s))
  | ⟨w, small, k⟩ => ⟨s * w, (OpField.rank_mul_le_right ..).trans small, by grw [map_mul, Module.End.mul_eq_comp, LinearMap.range_comp, ← Submodule.map_sup, Gauge.map_le, k]⟩

theorem gauge_le {Γ} {m : ℝ≥0} (full : A.Full Γ) (le : 𝔤 Γ ⊥ ≤ m) : Within A ε δ U W → 𝔤 U W ≤ δ + (𝔤 U Γ + 𝔤 W Γ + .ofReal ε * m)
  | ⟨w, small, k⟩ => by
    grw [gauge_le_add_inf _ U W (A.y w).range, k, Gauge.triangle _ _ (Γ ⊓ (A.y w).range) ⊥, Gauge.inf_inf, Gauge.self, add_zero, Gauge.sup_le_add,
      gauge_share X.self.C _ A.y full (ne_top_of_le_ne_top (by simp) le), le, ← ofReal_norm, small]

end Within

theorem eventually_narrow (large : IsLarge H) (pos : 0 < t) : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η ∧ η • X.first ≤ t • H :=
  (eventually_mem_nhdsWithin.and ((tendsto_inv_nhdsGT_zero.atTop_mul_const pos).eventually (large.eventually_le X.isConvex_first))).mono fun _ k =>
    ⟨k.1, (le_inv_smul_iff_of_pos k.1).1 (k.2.trans_eq (mul_smul ..))⟩

variable {h : ι → (convex P).Convex} {A : ι → Native X} {Γ : ∀ i, Deg (h i) → (A i).Sub}

variable (Γ) in
abbrev ray (a : ℝ) (i : ι) := Γ i (a • (convex P).polar (h i))

variable (l H A Γ) in
structure IsRay : Prop where
  nef : IsConvex H
  large : IsLarge H
  le (i) : H ≤ (h i).1
  lattice (i) : (A i).Lattice (Γ i)
  bounded (a : ℝ) : ∃ m : ℝ≥0, ∀ᶠ i in l, 𝔤 (ray Γ a i) ⊥ ≤ m

namespace IsRay

variable (k : IsRay l H A Γ)
include k

theorem comp {m : Filter κ} {σ} (lim : Tendsto σ m l) : IsRay m H (A <| σ ·) (Γ <| σ ·) := ⟨k.1, k.2, (k.3 <| σ ·), (k.4 <| σ ·), fun a => (k.5 a).imp fun _ => lim.eventually⟩

theorem maps {i s} (m : s ∈ X.self.secs (t • D)) (pos : 0 ≤ t) (le : D ≤ (h i).1) (far : t + a ≤ b) : ray Γ a i ≤ (ray Γ b i).comap ((A i).y s) := by
  obtain ⟨s, m, rfl⟩ := m
  exact (k.lattice i).maps s (X.self.sec_le ((smul_le_smul (le_sub_iff_add_le.2 far) le pos (k.large.nonneg.trans (k.le i))).trans_eq (sub_smul ..)) m)

theorem mono : Monotone (ray Γ) := fun a _ le i => by
  simpa [Module.End.one_eq_id] using k.maps (t := 0) (s := 1) ⟨1, X.self.all.one (by simp), map_one X.self.fn⟩ le_rfl (k.le i) ((zero_add a).trans_le le)

theorem keeps {z} (f : AreFractions l (t • H) z) (pos : 0 ≤ t) (far : t + a < b) : Tendsto (fun i => 𝔤 ((ray Γ a i).map ((A i).y (z i))) (ray Γ b i)) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε p => ?_
  obtain ⟨m, bound⟩ := k.bounded b
  obtain ⟨n, many⟩ := ENNReal.exists_nat_mul_gt (b := m) p.ne' (by simp)
  obtain ⟨e, p, small⟩ := exists_pos_mul_lt (sub_pos.2 far) (n + 1)
  obtain ⟨η, q, narrow⟩ := (eventually_narrow (X := X) k.large p).exists
  filter_upwards [bound, f η q] with i bound ⟨τ, den, num⟩
  have mono {a b} (le : a ≤ b) := k.mono le i
  refine le_trans ?_ (gauge_foot (G := 𝔤) (U := fun j => ray Γ (j * e + a) i) (n := n) (fun _ _ _ => mono (by gcongr)) (τ.isUnit.map (A i).y) (many.trans_le' ?_))
  · rw [Nat.cast_zero, zero_mul, zero_add]
    refine le_trans (Gauge.anti_right _ ?_) (Gauge.map_le _ ((A i).y (z i)) ..)
    rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← map_mul, Submodule.map_le_iff_le_comap]
    exact k.maps (t := t + e) (mem_sections_of_le₂ (by grw [narrow, add_smul]) num) (by positivity) (k.le i) (by linarith)
  rw [Finset.sum_eq_zero fun j _ => Gauge.eq_zero _ (Submodule.map_le_iff_le_comap.2 (k.maps (mem_sections_of_le₂ narrow den) p.le (k.le i) (by push_cast; linarith))), add_zero]
  exact (Gauge.mono_left _ (mono (by linarith))).trans bound

end IsRay

end FormsAsCovers.Summit.Robustness.Compare

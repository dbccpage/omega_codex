import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.SectionDecomposition
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.NefWeights

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Set MeasureTheory MulOpposite Stokes Stokes.Make
open SteinbergRankThree (Bop AdicField)
open SteinbergForms.Leaf (Pt Setting Rim Roots)
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G]
  [MeasureSpace G] {L : Setting K (m + 1) Γ G} {b : Stage.Back L} {A : Leaf.Annulus} {c : Rim} {μ ε : ℝ}
  {w a ζ : ℝ} {β : Rim →₀ ℝ} {ψ χ : Pt (m + 1) → ℝ} {q q' : ℕ} {S T : L.Fun} {e x : Bop K}

variable (A) in
structure Obeys (e : Bop K) (q : ℕ) (ψ : Pt (m + 1) → ℝ) (S : L.Fun) : Prop extends Ripe A (coords m) q ψ S where
  cut : L.left e S = S

namespace Obeys

theorem zero : Obeys A e q ψ (0 : L.Fun) := ⟨⟨(Stable.isSection ..).zero, .zero⟩, map_zero _⟩

theorem add (h : Obeys A e q ψ S) (k : Obeys A e q ψ T) : Obeys A e q ψ (S + T) := ⟨⟨(Stable.isSection ..).add h.1.1 k.1.1, h.le.add k.le⟩, by rw [map_add, h.cut, k.cut]⟩

theorem smul (h : Obeys A e q ψ S) (d : ‖x‖ ≤ 1) : Obeys A e q ψ (op x • S) := ⟨h.1.smul (Bop.deep_zero_iff.2 d) le_rfl (by simp), by rw [map_smul, h.cut]⟩

theorem mono (h : Obeys A e q' ψ S) (l : q ≤ q') (k : ∀ z : Pt (m + 1), z.base ∈ A.set 0 → χ z ≤ ψ z := by exact fun _ _ => le_rfl) : Obeys A e q χ S :=
  ⟨⟨h.1.1.mono (region_mono l) (by simpa), (h.le.onto (region_mono l)).weaken fun z i => Leaf.negPower_anti (k z (set_anti A (by positivity) i.1.1))⟩, h.cut⟩

end Obeys

theorem level_mild : Mild A (coords m) (level w β a) := mild_total pole_mem β a

theorem isPeriod_level {r} (w0 : 0 ≤ w) (nef : ∀ r, β r < 0 → A.Misses r) (p : 0 < r) : Leaf.IsPeriod (A.zone 0 (coords m) r) (fun z => Leaf.pw (level w β a z)) ∧
    ∃ t > 0, ∀ z ∈ A.zone 0 (coords m) r, t ≤ Leaf.pw (level w β a z) := by
  have eq {z} (i : z ∈ A.zone 0 (coords m) r) : (gauss m).bound (pole m w) β z * Leaf.pw a = Leaf.pw (level w β a z) := by
    rw [bound_eq p i (log_ne_of_mem i.1 le_rfl), level_eq (log_ne_of_mem i.1 le_rfl), ← Leaf.pw_add]; congr 1; ring
  obtain ⟨B, g, period, -, same⟩ := Leaf.Grids.period_bound (v := gauss m) (V := ∅) (d := 0) (hasPoles (pole_mem (w := w))) nef p (by rintro (x | x) i <;> simp_all [Leaf.sides])
  obtain ⟨t, q, l⟩ := Leaf.Grids.above_bound (gauss m) (A := A) (β := β) (hasPoles (pole_mem (w := w))) p
  exact ⟨(period.mul (.const (Leaf.pw a))).congr fun z i => by simp [← eq i, same z i], _, mul_pos q (Leaf.negPower_pos a), fun z i => by grw [← eq i, ← l z i]⟩

set_option maxHeartbeats 600000 in
theorem eventually_kill {A₀ : Leaf.Annulus} {ν h C : ℝ} {d : Leaf.Side → ℝ} (two : 2 ≤ m) (pμ : 0 < μ) (holds : A₀.Holds μ c) (pν : 0 < ν) (inside : A₀.set 0 ⊆ A.set ν) (w0 : 0 ≤ w)
    (flat : ∀ r ≠ c, β r ≠ 0 → A₀.Misses r ∨ ∀ y ∈ A₀.set 0, ‖y - r.centre‖₊ ≤ Leaf.pw r.depth) (pd : ∀ k, 0 < d k) (d₁ : ∀ k, w < d (.inl k)) (d₂ : β c < d (.inr c))
    (high : ∀ᶠ y in generic c, baseWeightValuation y β + a = h) (low : ∀ z, z.base ∈ A₀.set 0 → level w β a z ≤ ψ z + C ∧ (z.base ∉ A₀.set μ → level w β a z ≤ ψ z)) (pζ : 0 < ζ) :
    ∀ᶠ X in lists L {c}, ∀ q, ∀ᶠ q' in atTop, ∀ {Z e S} (J : Rack X d Z e), Obeys A e q' ψ S → ∃ x : Bop K, Leaf.Shrinks x ((J.read S).len h) ∧
      (op x • S).IsBoundedByPow univ {z ∈ region A (coords m) q | z.base ∈ A₀.set 0} fun z => Leaf.pw (level w β a z - ζ) := by
  refine lists_le ?_
  filter_upwards [Setting.eventually_into (L := L) (v := gauss m) (A := A₀) (V := {c}) (β := β) two pμ (by simpa) (hasPoles (pole_mem (w := w))) (fun _ => by simpa)
    (fun r i => or_iff_not_imp_left.2 fun n => flat r (by simpa using n) (by simpa using i)) pd
    (by rintro (x | x) i; exacts [by simpa using d₁ x, (show x = c by simpa [Leaf.sides] using i) ▸ d₂]) pζ,
    on_pieces (p := fun z => level w β (a - h) z = 0 ∧ z ∈ A₀.zone μ (coords m) 1) <|
      (generic_level (high.mono fun _ _ => by linarith)).and (generic_zone holds)] with X into level q
  have int {Y} : A₀.Inner 0 (coords m) Y → Interior A (coords m) Y := fun ⟨b, r, p, l⟩ => ⟨ν, pν, b, r, p, fun _ i => ⟨inside (l i).1, (l i).2⟩⟩
  have eq {Y z} (h : A₀.Inner 0 (coords m) Y) (i : z ∈ Y) : (gauss m).bound (pole m w) β z = Leaf.pw (Chow.level w β a z - a) := by
    rw [bound_eq_pw (int h) i pole_mem, Chow.level, add_sub_cancel_right]
  have inner : A₀.Inner 0 (coords m) {z ∈ region A (coords m) q | z.base ∈ A₀.set 0} :=
    ⟨(interior_region q).bounded.subset (sep_subset ..), _, by positivity, fun z i => ⟨i.2, i.1.1.2⟩⟩
  obtain ⟨Y, θ, big, into⟩ := into _ inner (Leaf.pw (-C))
  filter_upwards [(int big).eventually, tendsto_natCast_atTop_atTop.eventually_ge_atTop (θ + a)] with q' sub deep Z e S J hS
  obtain ⟨x, s, kill⟩ := exists_shrinks_deep (J.read S) h
  replace hS := hS.smul s.norm_le; rw [← op_smul_eq_mul, ← map_smul] at kill
  refine ⟨x, s, ?_⟩; generalize op x • S = S at hS kill
  have n (t) := deep_iff_nnnorm_le_power.1 (Bop.Deep.power (K := K) t)
  have le := (hS.le.onto sub).smul (Bop.power K (-a)).1
  have := (into J.jets (op (Bop.power K (-a)).1 • S) (by rw [map_smul, hS.cut]) ((hS.1.1.smul ((n _).trans (Leaf.negPower_anti (by linarith)))).mono sub le_rfl)
    (le.weaken fun z i => by
      grw [n, eq big i, ← Leaf.pw_add, ← Leaf.pw_add]; exact Leaf.negPower_anti (by linarith [(low z (big.2.choose_spec.2 i).1).1]))
    ((le.onto (sep_subset ..)).weaken fun z i => by
      grw [n, eq big i.1, ← Leaf.pw_add]; exact Leaf.negPower_anti (by linarith [(low z (big.2.choose_spec.2 i.1).1).2 i.2])) fun j => by
      have l := (level j _ (X.point_mem j).2).1
      rw [eq ⟨(X.affinoid j).bounded, 1, one_pos, fun z i => A₀.zone_mono pμ.le le_rfl (level j z i).2⟩ (X.point_mem j).2, map_smul, ← J.block_read]
      exact deep_iff_nnnorm_le_power.1 (((J.blocks.proj j).deep.mul kill le_rfl).mul (.power (-a)) (by rw [Chow.level] at l ⊢; linarith))).smul (Bop.power K (-a))⁻¹.1
  rw [smul_smul, ← op_mul, Units.mul_inv, op_one, one_smul] at this
  exact this.weaken fun z i => by grw [deep_iff_nnnorm_le_power.1 (Bop.Deep.power_inv _), eq inner i, ← Leaf.pw_add, ← Leaf.pw_add]; exact Leaf.negPower_anti (by linarith)

theorem eventually_cousin (two : 2 ≤ m) (u : Mild A (coords m) ψ) (v : Mild A (coords m) χ) (w0 : 0 ≤ w) (nef : ∀ r, β r < 0 → A.Misses r)
    (top : ∀ z, z.base ∈ A.set 0 → max (ψ z) (χ z) = level w β a z) (pζ : 0 < ζ) (pε : 0 < ε) (q) : ∀ᶠ q' in atTop, ∀ {e} {S : L.Fun}, e.IsProj → e.On L.sitesᶜ →
      Obeys A e q' (ψ ⊓ χ) S → ∃ (x : Bop K) (T : L.Fun), Leaf.Shrinks x ε ∧ Obeys A e q (ψ · - ζ) T ∧ Obeys A e q (χ · - ζ) (op x • S - T) := by
  classical
  obtain ⟨μ, μ0, b, c, c0, sub⟩ := interior_region (A := A) (W := coords m) q
  obtain ⟨ν, ν0, le⟩ := exists_margin μ0
  obtain ⟨period, above⟩ := isPeriod_level (A := shrink A ν) (β := β) (a := a - ζ) (m := m) w0 (fun r l y i => nef r l y (set_anti A ν0.le (by simpa using i))) (half_pos c0)
  obtain ⟨Ω, bΩ, big, zone, lift⟩ := Setting.exists_lift (L := L) (Nat.succ_le_succ two) (half_pos c0) (half_lt_self c0) ν0 (fun k => ⟨_, coord_mem k 0⟩) period above b
    (by simpa using sub.trans (A.zone_mono le le_rfl)) pε
  have int : Interior A (coords m) Ω := ⟨ν, ν0, bΩ, _, half_pos c0, by simpa using zone⟩
  replace top {z} (i : z ∈ Ω) : level w β (a - ζ) z = max (ψ z) (χ z) - ζ := by rw [top z (set_anti A ν0.le (by simpa using (zone i).1)), level, level, add_sub_assoc]
  obtain ⟨t, fin, patch, cover, -⟩ := Leaf.Potential.exists_cover bΩ (fine_near ((u.map₂ v (continuous_fst.sub continuous_snd)).slow int) (half_pos pζ))
  obtain ⟨C, hi⟩ := exists_abs_le bΩ ((level_mild (w := w) (β := β) (a := a - ζ)).slow int)
  filter_upwards [int.eventually, tendsto_natCast_atTop_atTop.eventually_ge_atTop C, eventually_ge_atTop q] with q' reg deep lq e S pe oe hS
  replace deep (z) (i : z ∈ Ω) := Leaf.negPower_anti ((le_of_abs_le (hi z i)).trans deep)
  have cases (V) (i : V ∈ t) : (∀ z ∈ V, ψ z ≤ χ z + ζ) ∨ ∀ z ∈ V, χ z < ψ z := by
    obtain ⟨k, h⟩ := (patch V i).2
    exact (le_or_gt k (ζ / 2)).imp (fun l z j => by linarith [show ψ z - χ z ≤ _ from (h z j).2]) fun l z j => by linarith [show _ ≤ ψ z - χ z from (h z j).1]
  have keeps {V Z} (h : Z = univ ∧ (∀ z ∈ V, ψ z ≤ χ z + ζ) ∨ Z = ∅ ∧ ∀ z ∈ V, χ z < ψ z) :
      Keeps (G := G) (fun z => Leaf.pw (min (ψ z) (χ z))) (fun z => Leaf.pw (max (ψ z) (χ z) - ζ)) (fun z => if ψ z ≤ χ z then univ else ∅) V Z := by
    obtain ⟨rfl, h⟩ | ⟨rfl, h⟩ := h <;> refine ⟨by simp, fun z i => ?_⟩ <;> have := h z i <;> simp only [Leaf.negPower_le_negPower] <;> grind
  replace cover : Ω ⊆ ⋃₀ fin.toFinset := by simpa using Leaf.Potential.subset_of_around cover
  obtain ⟨φ, inv, an, same⟩ := exists_cut cover (fun V i => have i := fin.mem_toFinset.1 i
    ⟨(patch V i).1, (cases V i).elim (fun h => ⟨_, keeps (.inl ⟨rfl, h⟩)⟩) fun h => ⟨_, keeps (.inr ⟨rfl, h⟩)⟩⟩) (fun γ z i => by simp [u.inv, v.inv, bΩ.log_ne i])
    (hS.le.onto reg) (hS.1.1.invariant.mono reg fun z i => top i ▸ deep z i) fun V l a => (hS.1.1.near V (l.trans reg) a).mono le_rfl fun z i => top (l i) ▸ deep z (l i)
  obtain ⟨x, T, s, sec, near⟩ := lift φ (inv.mono le_rfl fun z i => by rw [top i]) (an.mono le_rfl fun z i => by rw [top i]) q
  have key (V) (i : V ∈ fin.toFinset) : (T.IsBoundedByPow univ (region A (coords m) q ∩ V) fun z => Leaf.pw (ψ z - ζ)) ∧
      (op x • S - T).IsBoundedByPow univ (region A (coords m) q ∩ V) fun z => Leaf.pw (χ z - ζ) := by
    have l := (inter_subset_left (t := V)).trans big
    have close {Z : Set G} (h : Z = univ ∧ (∀ z ∈ V, ψ z ≤ χ z + ζ) ∨ Z = ∅ ∧ ∀ z ∈ V, χ z < ψ z) :
        (T - op x • L.only Z S).IsBoundedByPow univ (region A (coords m) q ∩ V) fun z => Leaf.pw (max (ψ z) (χ z) - ζ) := by
      simpa only [smul_sub, sub_add_sub_cancel] using ((near.onto inter_subset_left).weaken fun z i => by rw [top (l i)]).add ((Stable.le ..).smul (same _ l Z ((keeps h).subset inter_subset_right)) s.norm_le)
    have all := (hS.smul s.norm_le).le.onto (l.trans reg)
    obtain h | h := cases V (fin.mem_toFinset.1 i)
    · have := close (.inl ⟨rfl, h⟩); rw [Setting.only_univ, Module.End.one_apply] at this
      exact ⟨sub_add_cancel T _ ▸ (this.weaken (by simp)).add (all.weaken fun z i => by simpa [pζ.le] using h z i.2), neg_sub T _ ▸ this.neg.weaken (by simp)⟩
    · have := close (.inr ⟨rfl, h⟩); rw [Setting.only_empty, LinearMap.zero_apply, smul_zero, sub_zero] at this
      exact ⟨this.weaken (by simp), (all.weaken fun z i => Leaf.negPower_anti (by simp [(h z i.2).le, pζ.le])).sub (this.weaken (by simp))⟩
  have cut {φ T} (h : Ripe A (coords m) q φ T) : Obeys A e q φ (L.left e T) := have n := Bop.deep_zero_iff.1 pe.deep
    ⟨⟨(Stable.isSection ..).left h.1 oe n, (Stable.le ..).left h.2 oe n⟩, by rw [← Module.End.mul_apply, ← Setting.left_mul oe oe, pe.idem]⟩
  exact ⟨x, _, s, cut ⟨sec, le_of_cover (big.trans cover) (key · · |>.1)⟩, by
    simpa only [map_sub, map_smul, hS.cut] using cut ⟨(Stable.isSection ..).sub ((hS.mono lq).smul s.norm_le).1.1 sec, le_of_cover (big.trans cover) (key · · |>.2)⟩⟩

end SteinbergForms.Filling.Chow

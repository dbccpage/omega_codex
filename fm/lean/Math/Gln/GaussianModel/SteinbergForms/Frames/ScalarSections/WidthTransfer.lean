import Gln.GaussianModel.SteinbergForms.Frames.ScalarSections.PeakCutoff
import Gln.GaussianModel.SteinbergForms.Frames.ScalarSections.BoxIdeals
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Scalars.JetAction

noncomputable section

namespace SteinbergForms.Lam.Carry
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ Bop)
open scoped NNReal Pointwise
open SteinbergRankThree.Lam.Terms

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {Q Q' : Terms σ Hs₂ LeafGroup} {t u w : Width} {P : Type} [Leaf P]
  {L : SteinbergRankThree.Lam.Label K (Fin 2 → Hs₂) (Fin 2 → Γ) (Fin 2 → LeafGroup)} {s : L.Fun} {𝕜 : Coef} {B : ℝ≥0}

theorem poly_le (S : Slot P (Hs m)) {φ : P → Hs m} {f : P → Cl} {z} (a : IsFn 𝕜 f) (b : ∀ y, spread (φ z) y = 1 → ‖f (S.set z y)‖₊ ≤ B) (k) :
    ‖S.poly k φ f z‖₊ ≤ B * ((height (S.get z) * height (φ z)) ^ 2) ^ k := by
  obtain ⟨_, a⟩ := (S.eventually_slice a z).exists
  have h : height (S.get z) ⊔ height (φ z) ≤ height (S.get z) * height (φ z) := by simp
  generalize height (S.get z) * height (φ z) = r at h
  refine ge_of_tendsto (x := 𝓝[>] (r ^ 2)) (((by fun_prop : Continuous fun s : ℝ≥0 => B * s ^ k).tendsto _).mono_left inf_le_left) ?_
  filter_upwards [self_mem_nhdsWithin] with s (l : _ < s)
  have p : 0 < s := zero_le.trans_lt l
  have e : r / s * height (φ z) < 1 := by grw [le_sup_right.trans h]; rwa [div_mul_eq_mul_div, div_lt_one p, ← sq]
  refine taylorPoly_le_of_radius a e (fun y d => b y (spread_eq_one_of_lt (lt_of_le_of_lt ?_ e)))
    ((one_le_pow₀ ((one_le_height _).trans (le_sup_right.trans h))).trans l.le) (by rwa [div_mul_cancel₀ _ p.ne']) k
  rw [mul_comm]; gcongr; exact Hs.mem_disc_iff_vec.1 d

theorem poly_self (S : Slot P (Hs m)) {φ : P → Hs m} {f : P → Cl} {z k} (a : IsFn 𝕜 f) (e : φ z = S.get z) (p : 0 < k) : S.poly k φ f z = f z := by
  obtain ⟨_, a⟩ := (S.eventually_slice a z).exists
  obtain ⟨_, o⟩ := exists_isFn_taylorPoly k (S.get z) fun y => f (S.set z y)
  have := congrFun (taylorPoly_taylorPoly 1 k (S.get z) fun y => f (S.set z y)) (S.get z)
  rw [inf_eq_left.2 p, taylorPoly_one_eq o, taylorPoly_one_eq a] at this
  simpa only [Slot.poly, e, S.set_get] using this

@[simp] theorem edge_base (z) : edge.base 1 z = z 1 := by simp [Edge.base]

theorem isLinear_edge (j k) : IsLinear ⊥ ((edge.slot j).poly k fun z => edge.base 1 z j) :=
  Slot.isLinear _ (by simpa only [edge_base] using (isFn_apply j).comp (isFn_apply (𝕜 := ⊥) (A := fun _ : Fin 2 => Hs₂) 1)) k

def tay (t : Width) : σ → ((Fin 2 → Hs₂) → Cl) → (Fin 2 → Hs₂) → Cl := Diag.both edge.slot (fun j z => edge.base 1 z j) t 0

theorem tay_le {f : Hs₂ → Cl} {z : Fin 2 → Hs₂} {R} (a : IsFn ⊥ f) (r : z ∈ region _ R)
    (b : ∀ y ∈ region Hs₂ R, (∀ j, canon (z 1 j) = canon (y j)) → ‖f y‖₊ ≤ B) (t) (i : σ) :
    ‖tay t i (fun z => f (z 0)) z‖₊ ≤ B * (peakCutoffHeight t i (z 0) * peakCutoffHeight t i (z 1)) ^ 2 := by
  replace a := a.comp (isFn_apply (A := fun _ : Fin 2 => Hs₂) 0)
  unfold tay Diag.both
  refine (poly_le (B := B * ((height (z 0 0) * height (z 1 0)) ^ 2) ^ expo (t 0) i) (edge.slot (0 + 1)) ((isLinear_edge 0 (expo (t 0) i)).isFn a) (fun y e => ?_) _).trans_eq ?_
  · refine (poly_le (B := B) (edge.slot 0) a (fun x d => ?_) _).trans_eq (by simp [Edge.slot])
    have k : ∀ j, spread (z 1 j) ((edge.slot 0).set ((edge.slot (0 + 1)).set z y) x 0 j) = 1 := by simpa [Edge.slot] using And.intro d e
    exact b _ (mem_region_pi.2 fun j => by rw [mem_region_iff_height, ← height_congr (k j), ← mem_region_iff_height]; exact mem_region_pi.1 (mem_region_pi.1 r 1) j)
      fun j => canon_congr (k j)
  simp [Edge.slot, peakCutoffHeight]; ring

theorem tay_self {f : Hs₂ → Cl} {i : σ} (a : IsFn ⊥ f) (p : ∀ j, 0 < expo (t j) i) (y) : tay t i (fun z => f (z 0)) (fun _ => y) = f y := by
  have a := a.comp (isFn_apply (A := fun _ : Fin 2 => Hs₂) 0)
  unfold tay Diag.both
  rw [poly_self (edge.slot (0 + 1)) ((isLinear_edge 0 (expo (t 0) i)).isFn a) (by simp [Edge.slot]) (p _), poly_self (edge.slot 0) a (by simp [Edge.slot]) (p _)]

def canonical₂ (v w : Width) : Cocycle σ (Fin 2 → Hs₂) (Fin 2 → Γ) := .pi fun a => canonical (![v, w] a)

structure Small where
  Z : Set LeafGroup
  (U W : Set Gd)
  pt : Hs₂
  cost : ℝ
  isOpen : IsOpen Z
  one_mem : 1 ∈ Z
  bounded : IsCompact (closure Z)
  apart (γ : Γ) : ∀ x ∈ Z, γ • x ∈ Z → ∀ z ∈ region Hs₂ 1, γ • z ∈ region Hs₂ 1 → γ = 1
  nhds : U ∈ 𝓝 1
  near {x x' δ} : x ∈ Z → x' ∈ Z → shift x x' δ ∈ U → toTranslationGroup δ ∈ W
  vertex : pt ∈ region Hs₂ 0
  cutoff (σ : Scale) {t u : Width} : t.Pos → cost • t ≤ u → Nonempty (Cutoff σ t u pt W)

theorem nonempty_small : Nonempty Small := by
  obtain ⟨y, v⟩ := exists_vertex (m := m)
  replace v : (fun _ => y) ∈ region Hs₂ 0 := mem_region_pi.2 fun _ => v
  obtain ⟨C, W, w, h⟩ := exists_cutoff v
  obtain ⟨A, o, one, apart⟩ := exists_apart Hs₂ Γ 1 (1 : LeafGroup)
  obtain ⟨B, o', one', b⟩ := exists_isOpen_mem_isCompact_closure (1 : LeafGroup)
  obtain ⟨X, x, U, u, s⟩ := mem_nhds_prod_iff.1
    (Continuous.tendsto' (f := fun p : (LeafGroup × LeafGroup) × Gd => LeafGroup.toTranslationGroup p.1.2 * p.2 * (LeafGroup.toTranslationGroup p.1.1)⁻¹) (by fun_prop) ((1, 1), 1) 1 (by simp) w)
  obtain ⟨Z, z, k, l⟩ := exists_nhds_square x
  exact ⟨Z ∩ (A ∩ B), U, W, _, C, z.inter (o.inter o'), ⟨k, one, one'⟩, b.closure_of_subset fun _ h => subset_closure h.2.2, fun γ g a b => apart γ g a.2.1 b.2.1, u,
    fun {x x' δ} a b c => by simpa [shift, mul_assoc] using s (a := ((x, x'), shift x x' δ)) ⟨l ⟨a.1, b.1⟩, c⟩, v, h⟩

namespace Small
variable (p : Small)

theorem measurable : MeasurableSet p.Z := p.isOpen.measurableSet

theorem exists_scalar (q : u.Pos) : ∃ Q : Terms σ Hs₂ LeafGroup, HasWidth Q u ∧ Q.Leads p.Z p.pt := by
  have r : Width.Pos fun j => u j / peakDeg m := fun j => div_pos (q j) peakDeg_pos
  have h : (single p.measurable (isMult_spikes u) (isFn_peakOfWidth (σ := σ) u)).Falls (canonical u) p.Z (metric u · 1) := by
    refine ⟨p.bounded, fun _ => le_rfl, (isMetric_metric u).toIsWeight, keeps_metric u, _, r.least, fun _ R => ?_⟩
    filter_upwards [spikes_le (t := fun j => u j / peakDeg m) (u := u) 1 (by simp), eventually_height_pow_le_heightMajorant fun j => u j / peakDeg m] with i a b z _
    grw [inv_pow, le_inv_mul_iff₀' (by simp), b, ← a, pow_one]
  exact ⟨h.series, ⟨q.le, h.decays.in_series, h.series_le⟩, h.leads (leads_single le_rfl (by simp +contextual [SizeLe, peakOfWidth_vertex])
    (by simp [peakOfWidth_vertex p.vertex])) (fun _ _ v => metric_vertex v ..) p.apart⟩

variable (c : Cutoff σ t u p.pt p.W)

theorem nnnorm_le (R) : ∀ᶠ i in σ.𝒰, ∀ z ∈ region _ R, ‖c.g i z‖₊ ≤ ∏ a, metric u i 1 (z a) := (c.le R).mono fun _ h z r =>
  (le_mul_of_one_le_right' (one_le_pow₀ (one_le_mul (one_le_peakCutoffHeight ..) (one_le_peakCutoffHeight ..)))).trans ((h z r).trans_eq (by simp))

abbrev chi : Terms σ (Fin 2 → Hs₂) (Fin 2 → LeafGroup) := single (f := c.g) (.univ_pi fun _ => p.measurable) ⟨⟨⊥, .of_forall c.isFn⟩, fun R =>
  ((IsWeight.pi fun _ : Fin 2 => (isMetric_metric u).toIsWeight).le R 1).imp fun _ h => (h.and (p.nnnorm_le c R)).mono fun _ h z r => (h.2 z r).trans (h.1 z r)⟩ c.isFn

abbrev expand (Q : Terms σ Hs₂ LeafGroup) : Terms σ (Fin 2 → Hs₂) (Fin 2 → LeafGroup) :=
  (p.chi c).mul ((Q.eval 0).map (A := tay t) ((Diag.isBox_graph one_ne_zero 1).isOper t 0) fun _ => (isLinear_edge ..).comp (isLinear_edge ..))

theorem falls_expand (h : HasWidth Q w) : (p.expand c Q).Falls (canonical₂ u (u + w)) (.pi .univ fun _ => p.Z) fun i z => ∏ a, metric (![u, u + w] a) i 1 (z a) := by
  refine ⟨closure_pi_set .univ (fun _ : Fin 2 => p.Z) ▸ isCompact_univ_pi fun _ => p.bounded, fun _ => Set.inter_subset_left,
    IsWeight.pi fun _ => (isMetric_metric _).toIsWeight, Cocycle.Keeps.pi fun _ => keeps_metric _, _, c.pos.least, fun a R => ?_⟩
  filter_upwards [c.le R, h.le a.2 R, metric_add c.nonneg h.1, eventually_height_pow_le_heightMajorant t] with i l b e high z r
  have k := tay_le (B := metric w i 1 (z 1)) (Q.isFn a.2 i) r (fun y r e => (b y r).trans_eq (by simp only [metric, e])) t i
  simp only [Fin.prod_univ_two, Matrix.cons_val, e]
  grw [inv_pow, le_inv_mul_iff₀' (by simp), nnnorm_mul, k, height_le_mul z, mul_pow (height _), high, high, ← mul_assoc (metric ..), ← l z r]
  exact le_of_eq (by ring)

theorem sizeLe_expand {a x} (h : SizeLe (Q.f a) 0 x) : SizeLe ((p.expand c Q).f ((), a)) 0 x := by
  filter_upwards [p.nnnorm_le c 0, h] with i l b z r
  grw [nnnorm_mul, tay_le (Q.isFn a i) r (fun y r _ => b y r) t i, l z r]
  simp [metric_vertex (mem_region_pi.1 r _), heightMajorant_eq_one_of_mem_region (mem_region_pi.1 r _)]

variable (h : HasWidth Q w) (k : HasWidth Q' w)

def moved : Terms σ (Fin 2 → Hs₂) (Fin 2 → LeafGroup) := (p.falls_expand c h).series

theorem moved_in : (p.moved c h).In (canonical₂ u (u + w)) := (p.falls_expand c h).decays.in_series

theorem moved_leads (l : Q.Leads p.Z p.pt) : (p.moved c h).Leads (.pi .univ fun _ => p.Z) fun _ => p.pt := by
  obtain ⟨a, l, b, e, δ, q, k⟩ := l
  refine (p.falls_expand c h).leads ⟨((), a), fun g x => ⟨x, l (x 0 trivial)⟩, p.sizeLe_expand c b, ?_, δ, q, fun b d ⟨g, x, y⟩ =>
    p.sizeLe_expand c (k b.2 (fun e => d (Prod.ext rfl e)) ⟨g 0, x.2, y 0 trivial⟩)⟩ (fun _ _ r => by simp [metric_vertex (mem_region_pi.1 r _)])
      fun γ g a b z x y => funext fun j => p.apart _ _ (a j trivial) (b j trivial) _ (mem_region_pi.1 x j) (mem_region_pi.1 y j)
  filter_upwards [e, eventually_all.2 fun j => scaledExponent_pos (c.pos j)] with i e o
  rw [nnnorm_mul, c.nnnorm_pt, tay_self (Q.isFn a i) o, e, one_mul]

theorem onBoxes_moved : (p.moved c h).OnBoxes := fun ⟨γ, _, a⟩ => by
  lamination_instances Hs₂ Γ LeafGroup
  refine ⟨fun b => γ b • ![p.Z ∩ Q.Z a, p.Z] b, Fin.forall_fin_two.2 ⟨(p.measurable.inter (Q.measurable a)).const_smul _, p.measurable.const_smul _⟩, ?_⟩
  change γ • (Set.univ.pi (fun _ => p.Z) ∩ Function.eval 0 ⁻¹' Q.Z a) = _
  ext; simp [Set.mem_smul_set_iff_inv_smul_mem, and_right_comm]

theorem cutoff_mem {δ} (d : δ ≠ 1) (w : toTranslationGroup δ ∈ p.W) (e : L.only .univ s = s) : L.mul c.g s ∈ L.boxIdeal (edge.dist δ) t := by
  obtain ⟨a, ε, q, l, h⟩ := c.vanish
  refine iSup_mono (fun j => (vanishTo_pow (edge.dist δ j) (a j) _).trans_le (vanishTo_anti (by simp) (l j)))
    (vanishTo_sup (t := fun _ => ε / 3) (fun j => (edge.isIdeal δ j).pow (a j)) q.le (by simp; linarith)
      (mul_mem_of_le (ρ := fun i z => slope a δ z ^ expo ε i) ((p.chi c).isMult ()) e fun R => ?_))
  exact ((IsWeight.pi fun _ : Fin 2 => (isMetric_metric u).toIsWeight).le R 1).imp fun _ k => (k.and (h δ d w R)).mono fun i k z r =>
    (k.2 z r).trans (mul_le_mul_left ((Fin.prod_univ_two fun a => metric u i 1 (z a)).ge.trans (k.1 z r)) _)

variable {ψ : Set (Gd × Width)} (small : ψ ⊆ p.U ×ˢ .Iic t)
include small

theorem expand_sub_mem (Q s) : (p.chi c).op L.toCuts ((Q.eval 0).op L.toCuts s) - (p.expand c Q).op L.toCuts s ∈ edge.ker L.toCuts ψ := by
  rw [← Terms.op_mul, ← ((((p.chi c).mul (Q.eval 0)).hasSum _ s).sub ((p.expand c Q).hasSum _ s)).tsum_eq]
  refine tsum_mem (absorbs_ker (by simp) _ _).isClosed fun a => Edge.mem_ker.2 fun δ x Z z l => ?_
  have box := Diag.isBox_graph (one_ne_zero' (Fin 2)) 1
  have y := (p.expand c Q).measurable a; have f := (Q.eval (0 : Fin 2)).isMult a.2; have g : IsMult c.g := (p.chi c).isMult ()
  rw [← map_sub, only_only z y]
  obtain e | ⟨b, u, v, -⟩ := (Z ∩ (p.expand c Q).Z a).eq_empty_or_nonempty
  · simp [e]
  refine boxIdeal_anti (by simp) (small (l b u)).2 ?_
  have e := only_univ_cut (z.inter y) s
  rw [map_sub, only_mul _ (g.mul f), only_mul _ ((p.expand c Q).isMult a)]
  generalize L.only (Z ∩ (p.expand c Q).Z a) s = s at e
  have eq {f} (k : IsMult f) : L.mul (fun i z => c.g i z * f i z) s = L.mul c.g (L.mul f s) := LinearMap.congr_fun (Jets.mul_mul g k) s
  have f' := (box.isOper t 0).isMult f
  erw [eq f, eq f']
  obtain rfl | d := eq_or_ne δ 1
  · have := add_mem (vanishTo_le_boxIdeal _ t 0 (mul_sub_poly_mem (box.axis 0) f e (t 0)))
      (vanishTo_le_boxIdeal _ t 1 (mul_sub_poly_mem (box.axis 1) (((box.axis 0).isOper (t 0)).isMult f) e (t 1)))
    rw [sub_add_sub_cancel] at this
    rw [← map_sub]; exact mul_mem_box (by simp) g this
  have w := p.near (v 1 trivial) (v 0 trivial) (small (l b u)).1
  exact sub_mem (p.cutoff_mem c d w (by rw [only_mul _ f, e])) (p.cutoff_mem c d w (by rw [only_mul _ f', e]))

theorem moved_sub_mem {j} (x : s ∈ L.sections j) (l : (Set.univ.pi fun _ => p.Z) ⊆ L.window) :
    (p.moved c h).op L.toCuts ((Q'.eval 0).op L.toCuts s) - (Q.eval 0).op L.toCuts ((p.moved c k).op L.toCuts s) ∈ edge.ker L.toCuts ψ := by
  have a {Q Q' : Terms σ Hs₂ LeafGroup} (h : HasWidth Q w) (k : HasWidth Q' w) := (p.falls_expand c h).decays.hasSum
    (fun _ g y => l y.1) (.refl _) ((k.mem.eval 0).op_mem (.refl _) x)
  rw [← Module.End.mul_apply ((Q.eval 0).op _), Terms.commute, Module.End.mul_apply, moved, moved, ← ((a h k).sub (a k h)).tsum_eq]
  refine tsum_mem (absorbs_ker (by simp) _ _).isClosed fun γ => ?_
  rw [← map_sub]
  refine act_mem_ker ?_ _ _
  have := sub_mem (p.expand_sub_mem c small Q' ((Q.eval 0).op L.toCuts s)) (p.expand_sub_mem c small Q ((Q'.eval 0).op L.toCuts s))
  rwa [← Module.End.mul_apply ((Q.eval 0).op _) ((Q'.eval 0).op _), Terms.commute, Module.End.mul_apply, sub_sub_sub_cancel_left] at this

end Small
end SteinbergForms.Lam.Carry

import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.FamilyValue
import Gln.GaussianModel.MaassForms.RichFields.UltralimitMaps

noncomputable section

namespace SteinbergForms.Cover.Lengths
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass RankTwoForms Filter Topology Filling Lin.Sub
open SteinbergRankThree (Bop)
open Filling.Divisor (poles deg volume)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)
open Frac (of S)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] (Y : Fibre n K) (s : Finset (Filling.Divisor n)) {D E F : Filling.Divisor n}
set_option linter.unusedSectionVars false

abbrev Index := Σ F : s, Fin (Y.dim F)

def probe (D : Filling.Divisor n) : K.Map (Fin (Y.dim D)) (Index Y s) :=
  (Lin.Map.ofMat (.pull (·, ()))).comp (.tuple fun p : Index Y s => (Lin.Map.ofMat (.pull fun _ : Unit => p.2)).comp (Y.gauss.jet D p.1))

@[simp] theorem jetEvaluation_apply (x) : probe Y s D x = fun p => Y.gauss.jet D p.1 x p.2 := by simp [probe]

theorem on_sites_testObject (D) : (On Y.sites).HasMap (probe Y s D) := .comp (.ofMat _) (.tuple fun _ => .comp (.ofMat _) (Y.gauss.on_jet ..))

theorem on_probed (D) : On Y.sites (probe Y s D).range := (on_sites_testObject Y s D).image (Class.top _)

variable {Y}

theorem testObject_act {a} (h : Y.Acts D E a) : (probe Y s E).comp (Y.act D E a) = (diag _ (Bop.val (Y.gauss.value a))).comp (probe Y s D) := by
  ext x p; simpa [diag_apply] using congr($(Y.gauss.jet_act p.1 h.1 h.2) x p.2)

theorem probed_eq (l : D ≤ E) : (probe Y s D).range = (probe Y s E).image (Y.act D E 1).range := by
  rw [← Lin.Map.image_comp, testObject_act s (.one l)]; simp

theorem probed_mono (l : D ≤ E) : (probe Y s D).range ≤ (probe Y s E).range := (probed_eq s l).trans_le (Lin.Map.image_mono _ le_top)

theorem rk_probed_le (D) : rk (probe Y s D).range ≤ rk (Y.frame D) := by rw [probed_eq s le_rfl]; exact Lin.Map.rk_image_le ..

variable {s} in
theorem frame_inf_ker_probe_eq_bot (m : D ∈ s) : Y.frame D ⊓ (probe Y s D).ker = ⊥ := bot_unique <| (Y.gauss.frame_inf_ker D).le.trans' <| inf_le_inf_left _ fun x k =>
  Lin.Map.mem_preimage.2 (Lin.Sub.mem_bot.2 (funext fun i => by simpa using congrFun (Lin.Sub.mem_bot.1 (Lin.Map.mem_preimage.1 k)) ⟨⟨D, m⟩, i⟩))

variable {s} in
theorem rk_probed (m : D ∈ s) : rk (probe Y s D).range = rk (Y.frame D) := by
  rw [probed_eq s le_rfl, ← (probe Y s D).rk_exact (Y.frame D), frame_inf_ker_probe_eq_bot m, rk_bot, zero_add]

theorem excess_range_probe_le_volume_sub (l : D ≤ E) : exc (probe Y s E).range (probe Y s D).range ≤ Y.unit * volume E - Y.unit * volume D := by
  have a : Y.Acts D E 1 := .one l
  grw [probed_eq s l, probed_eq s (le_refl E), Lin.Map.excess_image_le₄, excess_of_ge₂ (a.image_le _), show (Y.act D E 1).image ⊤ = _ from a.image_frame.symm, Y.gauss.rk_image_one l le_rfl, Y.rk_frame, Y.rk_frame]

theorem rk_diag {ι : Type} [Finite ι] (f : K.Map Unit Unit) : rk (diag ι f).range = Nat.card ι * rk f.range := by
  have e : (diag ι f).ker = f.ker.pow ι := by ext; simp [funext_iff, Unique.forall_iff, diag_apply]
  have := (diag ι f).rk_ker_add_range
  rw [e, rk_pow, eq_sub_of_add_eq f.rk_ker_add_range] at this
  simp at this; linarith

variable (Y) in
structure Probe (𝒰 : Ultrafilter ℕ) where
  set : Finset (Filling.Divisor n)
  z : Laurent.Frame
  le : Y.sites ⊆ Set.range z

variable {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)] {c f : ℕ → Y.ring} {x y e : Frac Y 𝒰} {α : Type*} [MulAction Laurent.Sym α] {w : α}

theorem apart_of (h : c ⫫ w) : of 𝒰 c ⫫ w := h.of fun g e => by rw [Frac.smul_of, e]

theorem apart_add {M : Type*} [AddGroup M] [DistribMulAction Laurent.Sym M] {x y : M} (h : x ⫫ w) (k : y ⫫ w) : x + y ⫫ w :=
  h.of₂ k fun g a b => by rw [smul_add, a, b]

macro_rules | `(tactic| apart_step) => `(tactic| with_reducible first | apply apart_of | apply apart_add)

theorem ultralimitMap_eq_iff {ι κ : Type} [Finite ι] [Finite κ] {f g : ℕ → K.Map ι κ} :
    ultralimitMap 𝒰 f = ultralimitMap 𝒰 g ↔ Tendsto (fun i => rk (f i - g i).range) 𝒰 (𝓝 0) := by
  rw [← Lin.Map.graph_injective.eq_iff]
  simp only [ultralimitMap, Lin.Map.graph_ofGraph, ultralimit_eq_iff, Lin.Map.dist_graph]
  exact ⟨fun t => by simpa using t.div_const 2, fun t => by simpa using t.const_mul 2⟩

theorem image_ultralimitMap {ι κ : Type} [Finite ι] [Finite κ] (f : ℕ → K.Map ι κ) (X : ℕ → K.Sub ι) :
    (ultralimitMap 𝒰 f).image (ulim 𝒰 X) = ulim 𝒰 fun i => (f i).image (X i) := by
  simp only [Lin.Map.image, ultralimitMap, Lin.Map.graph_ofGraph, ultralimit_relImage]

namespace Probe

variable (p : Probe Y 𝒰) {X : (FieldUltrapower 𝒰 K).Sub (Index Y p.set)}

def frame (D : Filling.Divisor n) := ulim 𝒰 fun _ => (probe Y p.set D).range

abbrev op (c : Y.ring) := diag (Index Y p.set) (Bop.val (Y.gauss.value c))

def lim (c : ℕ → Y.ring) := ultralimitMap 𝒰 fun i => p.op (c i)

theorem off (h : c ⫫ p.z) (i) : Off (Set.range p.z) (c i).1 := on_of_lies ((Laurent.Frame.apart_iff.1 h.symm).apply i)

theorem mem (h : c ⫫ p.z) (i) : (c i).1 ∈ Y.ringOff Y.sites := ⟨(c i).2, (p.off h i).mono p.le⟩

theorem lim_mul (c f) (h : c ⫫ p.z := by fresh_sites) (k : f ⫫ p.z := by fresh_sites) : p.lim (c * f) = p.lim c * p.lim f := by
  have e i : p.op ((c * f) i) = p.op (c i) * p.op (f i) := by
    simp [op, Y.gauss.value_mul (c i).2.choose_spec (f i).2.choose_spec (p.mem h i).2 (p.mem k i).2]
  exact Lin.Map.graph_injective (by simp only [lim, e, ultralimitMap, Lin.Map.graph_ofGraph, Lin.Map.mul_eq_comp, Lin.Map.graph_comp, ultralimit_relComp])

theorem lim_add (c f) (h : c ⫫ p.z := by fresh_sites) (k : f ⫫ p.z := by fresh_sites) : p.lim (c + f) = p.lim c + p.lim f := by
  have e i : p.op ((c + f) i) = p.op (c i) + p.op (f i) := by
    simp [op, Y.gauss.value_add (Y.forms_mono le_sup_left (c i).2.choose_spec) (Y.forms_mono le_sup_right (f i).2.choose_spec) (p.mem h i).2 (p.mem k i).2]
  refine Lin.Map.graph_injective ?_
  simp only [lim, e]
  simp only [Lin.Map.add_eq, Lin.Map.pair, ultralimitMap, Lin.Map.graph_ofGraph, Lin.Map.graph_comp, Lin.Map.graph_prod, Lin.Map.graph_ofMat, ultralimit_relComp, ultralimit_relProd,
    ultralimit_relOfMat]

theorem rk_op {c : Y.ring} (m : c.1 ∈ Y.ringOff Y.sites) : rk (p.op c).range = Nat.card (Index Y p.set) * Y.gauss.rank c :=
  (rk_diag _).trans (congrArg _ (Y.gauss.rank_value m.1.choose_spec m.2))

theorem rk_lim (h : c ⫫ p.z) : rk (p.lim c).range = Nat.card (Index Y p.set) * ‖of 𝒰 c‖ := by
  rw [Lin.Map.range, ← ultralimit_top₂, lim, image_ultralimitMap]
  exact rk_ultralimit_eq (((Frac.tendsto_rank 𝒰 c).const_mul _).congr fun i => (p.rk_op (p.mem h i)).symm)

theorem lim_congr (e : of 𝒰 c = of 𝒰 f) (h : c ⫫ p.z := by fresh_sites) (k : f ⫫ p.z := by fresh_sites) : p.lim c = p.lim f := by
  have t := (Frac.tendsto_rank 𝒰 (c - f)).const_mul (Nat.card (Index Y p.set) : ℝ)
  rw [map_sub, e, sub_self, norm_zero, mul_zero] at t
  refine ultralimitMap_eq_iff.2 (t.congr fun i => (p.rk_op (c := c i - f i) ⟨Subtype.prop _, (p.mem h i).2.sub (p.mem k i).2⟩).symm.trans (congrArg (fun f => rk (Lin.Map.range f)) ?_))
  simp [op, Y.gauss.value_sub (Y.forms_mono le_sup_left (c i).2.choose_spec) (Y.forms_mono le_sup_right (f i).2.choose_spec) (p.mem h i).2 (p.mem k i).2]

theorem isUnit_lim (u : IsUnit (of 𝒰 c)) (h : c ⫫ p.z := by fresh_sites) : IsUnit (p.lim c) :=
  have s := (p.lim c).surjective_iff.2 (rk_eq_card.1 (by rw [p.rk_lim h, norm_unit u, mul_one]))
  Lin.Map.isUnit_iff.2 ⟨(Lin.Map.injective_iff_surjective _ rfl).2 s, s⟩

def act (x : Frac Y 𝒰) := Classical.epsilon fun y => ∀ c f, c ⫫ p.z → f ⫫ p.z → x * of 𝒰 c = of 𝒰 f → y * p.lim c = p.lim f

theorem denom (x : Frac Y 𝒰) (h : x ⫫ p.z := by fresh_sites) : ∃ c f, c ⫫ p.z ∧ f ⫫ p.z ∧ IsUnit (of 𝒰 c) ∧ x * of 𝒰 c = of 𝒰 f := by
  simpa only [prod_apart, and_assoc] using Frac.exists_denom_apart h

theorem act_lim (e : x * of 𝒰 c = of 𝒰 f) (a : x ⫫ p.z := by fresh_sites) (h : c ⫫ p.z := by fresh_sites) (k : f ⫫ p.z := by fresh_sites) : p.act x * p.lim c = p.lim f := by
  obtain ⟨c₀, f₀, _, _, u, e₀⟩ := p.denom x
  refine Classical.epsilon_spec (p := fun y => ∀ c f, c ⫫ p.z → f ⫫ p.z → x * of 𝒰 c = of 𝒰 f → y * p.lim c = p.lim f)
    ⟨p.lim f₀ * Ring.inverse (p.lim c₀), fun c f _ _ e => ?_⟩ c f h k e
  obtain ⟨d, g, _, _, v, q⟩ := p.denom ((of 𝒰 c₀)⁻¹ * of 𝒰 c)
  have a := p.lim_congr (c := c * d) (f := c₀ * g) (by simp only [map_mul, ← q, mul_assoc, mul_inv_left u])
  have b := p.lim_congr (c := f * d) (f := f₀ * g) (by simp only [map_mul, ← q, ← e, ← e₀, mul_assoc, mul_inv_left u])
  rw [p.lim_mul c d, p.lim_mul c₀ g] at a
  rw [p.lim_mul f d, p.lim_mul f₀ g] at b
  exact (p.isUnit_lim v).mul_right_cancel (by simp only [mul_assoc, a, b, Ring.inverse_mul_cancel_left _ _ (p.isUnit_lim u)])

theorem act_mul (x y) (h : x ⫫ p.z := by fresh_sites) (k : y ⫫ p.z := by fresh_sites) : p.act (x * y) = p.act x * p.act y := by
  obtain ⟨c, f, _, _, u, e⟩ := p.denom y
  obtain ⟨d, g, _, _, v, q⟩ := p.denom (x * of 𝒰 f)
  refine ((p.isUnit_lim u).mul (p.isUnit_lim v)).mul_right_cancel ?_
  rw [mul_assoc, ← mul_assoc (p.act y), p.act_lim e, ← p.lim_mul c d, ← p.lim_mul f d, p.act_lim (x := x * y) (c := c * d) (f := g) (by simp [← q, ← e, mul_assoc]),
    p.act_lim (x := x) (c := f * d) (f := g) (by simp [← q, mul_assoc])]

theorem act_add (x y) (h : x ⫫ p.z := by fresh_sites) (k : y ⫫ p.z := by fresh_sites) : p.act (x + y) = p.act x + p.act y := by
  obtain ⟨c, f, _, _, u, e⟩ := p.denom y
  obtain ⟨d, g, _, _, v, q⟩ := p.denom (x * of 𝒰 c)
  refine ((p.isUnit_lim u).mul (p.isUnit_lim v)).mul_right_cancel ?_
  rw [add_mul, ← mul_assoc (p.act y), p.act_lim e, ← p.lim_mul c d, ← p.lim_mul f d,
    p.act_lim (x := x + y) (c := c * d) (f := g + f * d) (by simp [← q, ← e, mul_assoc, add_mul]),
    p.act_lim (x := x) (c := c * d) (f := g) (by simp [← q, mul_assoc]), p.lim_add g (f * d)]

theorem act_of (h : c ⫫ p.z) : p.act (of 𝒰 c) = p.lim c := (p.isUnit_lim (c := 1) (by simp)).mul_right_cancel <| by
  rw [← p.lim_mul c 1, p.act_lim (map_mul (of 𝒰) c 1).symm]

@[simp] theorem act_one : p.act 1 = 1 := (p.isUnit_lim (c := 1) (by simp)).mul_right_cancel (by rw [p.act_lim (one_mul (of 𝒰 1)), one_mul])

theorem rk_act (h : x ⫫ p.z) : Nat.card (Index Y p.set) * ‖x‖ ≤ rk (p.act x).range := by
  obtain ⟨c, f, _, k, u, e⟩ := p.denom x
  rw [← Frac.norm_mul_unit x u, e, ← p.rk_lim k, ← p.act_lim e, Lin.Map.mul_eq_comp, Lin.Map.range, Lin.Map.image_comp]
  exact rk_mono (Lin.Map.image_mono _ le_top)

theorem image_mul (x y X) (h : x ⫫ p.z := by fresh_sites) (k : y ⫫ p.z := by fresh_sites) : (p.act (x * y)).image X = (p.act x).image ((p.act y).image X) := by
  rw [p.act_mul x y, Lin.Map.mul_eq_comp, Lin.Map.image_comp]

theorem le_rk_image (h : x ⫫ p.z) (X) : rk X ≤ rk ((p.act x).image X) + Nat.card (Index Y p.set) * (1 - ‖x‖) := by
  linarith [p.rk_act h, (p.act x).rk_exact X, (p.act x).rk_ker_add_range, rk_mono (inf_le_right (a := X) (b := (p.act x).ker))]

theorem rk_image (u : IsUnit x) (X) (h : x ⫫ p.z := by fresh_sites) : rk ((p.act x).image X) = rk X :=
  (Lin.Map.rk_image_le ..).antisymm (by simpa [norm_unit u] using p.le_rk_image h X)

theorem le_of_near (h : ∀ ε > 0, ∃ e, e ⫫ p.z ∧ 1 - ε ≤ ‖e‖ ∧ (p.act e).image (p.frame (D - poles n (both ε))) ≤ p.frame D ⊓ X) : p.frame D ≤ X := by
  have c := Divisor.continuous_volume (-poles n 1) D
  refine excess_eq_zero₂.1 (le_antisymm (ge_of_tendsto (f := fun ε => Y.unit * volume D - Y.unit * volume (ε • -poles n 1 + D) + Nat.card (Index Y p.set) * ε)
    (x := 𝓝[>] 0) ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun ε pos => ?_)) (exc_nonneg ..))
  obtain ⟨e, a, r, l⟩ := h ε pos
  have k := (rk_le_rk_add_excess ..).trans (add_le_add le_rfl (excess_range_probe_le_volume_sub (Y := Y) p.set (D := D - poles n (both ε)) (E := D)
    (sub_le_self _ (by rw [Divisor.poles_apply]; exact Finset.sum_nonneg fun _ _ => Finsupp.single_nonneg.2 (le_of_lt pos)))))
  have b := p.le_rk_image a (p.frame (D - poles n (both ε)))
  grw [l, ← r] at b
  rw [excess_eq_rank_sub_rank_inf₂, show ε • -poles n 1 + D = D - poles n (both ε) by rw [show both ε = ε • 1 by ext; simp, map_smul]; module]
  have e D : rk (p.frame D) = rk (probe Y p.set D).range := rk_ultralimit_eq tendsto_const_nhds
  rw [e] at b ⊢; linarith

theorem image_le (m : x ∈ S Y 𝒰 F) (D E) (h : x ⫫ p.z := by fresh_sites) (e : F + D = E := by module) : (p.act x).image (p.frame D) ≤ p.frame E := by
  have k {c : ℕ → Y.ring} {F} {g : Laurent.Sym} (m : ∀ i, (c i).1 ∈ Y.forms F) (a : g • c ⫫ p.z) {D E} (e : F = E - D) :
      (p.act (of 𝒰 (g • c))).image (p.frame D) ≤ p.frame E := by
    rw [p.act_of a, lim, frame, image_ultralimitMap]
    refine ultralimit_le_iff.2 (tendsto_const_nhds.congr fun i => .symm (excess_eq_zero₂.2 ?_))
    rw [← Lin.Map.image_comp, ← testObject_act (E := E) _ ⟨e ▸ Y.perm_mem g (m i), (p.mem a i).2⟩, Lin.Map.image_comp]
    exact Lin.Map.image_mono _ le_top
  refine Lin.Map.image_le_iff.2 (p.le_of_near fun ε pos => ?_)
  obtain ⟨_, ⟨c, mc, rfl⟩, u, f, mf, q⟩ := m (poles n (both ε)) (by simpa [Divisor.Ample])
  obtain ⟨g, fix, a⟩ := h.exists_copy (c, f)
  obtain ⟨a, b⟩ : g • c ⫫ p.z ∧ g • f ⫫ p.z := prod_apart.1 a
  refine ⟨_, apart_of a, by simp [← Frac.smul_of, norm_unit u, pos.le], le_inf (k mc a (by abel)) (Lin.Map.image_le_iff.1 ?_)⟩
  rw [← p.image_mul x (of 𝒰 (g • c)), ← fix, ← Frac.smul_of, ← smul_mul', ← q, Frac.smul_of]
  exact k mf b (by rw [← e]; abel)

theorem image_le_of_span (h : ∀ ε > 0, ∃ (α : Type) (_ : MulAction Laurent.Sym α) (w : α) (A : Set _), w ⫫ p.z ∧
      (∀ a ∈ A, ∀ g : Laurent.Sym, g • w = w → g • a ⫫ p.z → (p.act (g • a)).image (p.frame D) ≤ X) ∧
      ∃ e ∈ S Y 𝒰 (poles n (both ε)), 1 - ε ≤ ‖e‖ ∧ x * e ∈ Submodule.span ℤ A * S Y 𝒰 (poles n (both ε)))
    (d : x ⫫ p.z := by fresh_sites) : (p.act x).image (p.frame D) ≤ X := by
  refine Lin.Map.image_le_iff.2 (p.le_of_near fun ε pos => ?_)
  obtain ⟨α, _, w, A, a, h, e, m, r, k⟩ := h ε pos
  obtain ⟨ι, _, t, b, mem, q⟩ : ∃ (ι : Type) (_ : Fintype ι) (t b : ι → Frac Y 𝒰), (∀ i, t i ∈ A ∧ b i ∈ S Y 𝒰 (poles n (both ε))) ∧ ∑ i, t i * b i = x * e := by
    rw [← Submodule.span_eq (S Y 𝒰 _), Submodule.span_mul_span] at k
    obtain ⟨_, c, u, q⟩ := Submodule.mem_span_set'.1 k
    choose t mt b mb e using fun i => Set.mem_mul.1 (u i).2
    exact ⟨_, inferInstance, t, fun i => c i • b i, fun i => ⟨mt i, Submodule.smul_mem _ _ (mb i)⟩, by simpa only [mul_smul_comm, e]⟩
  obtain ⟨g, fix, a⟩ := (d.prod a).exists_copy (e, t, b)
  simp only [Prod.smul_mk, Prod.mk.injEq, prod_apart, pi_apart, Pi.smul_apply] at fix a
  obtain ⟨a, dt, db⟩ := a
  refine ⟨_, a, by simpa using r, le_inf (p.image_le (Frac.smul_S g m) _ _) (Lin.Map.image_le_iff.1 ?_)⟩
  rw [← p.image_mul x (g • e), ← fix.1, ← smul_mul', ← q, Finset.smul_sum]
  have z : (0 : Frac Y 𝒰) ⫫ p.z := .of_fixed smul_zero
  refine (Finset.sum_induction _ (fun y => y ⫫ p.z ∧ (p.act y).image (p.frame (D - poles n (both ε))) ≤ X)
    (fun x y ⟨a, h⟩ ⟨b, k⟩ => ⟨by fresh_sites, by grw [p.act_add x y, Lin.Map.image_add_le, h, k, sup_idem]⟩) ⟨z, ?_⟩ fun i _ => ?_).2
  · simp [show p.act 0 = 0 by simpa using p.act_add 0 0]
  specialize dt i; specialize db i
  rw [smul_mul']
  exact ⟨by fresh_sites, by grw [p.image_mul (g • t i) (g • b i), p.image_le (Frac.smul_S g (mem i).2) (D - poles n (both ε)) D, h _ (mem i).1 g fix.2 dt]⟩

theorem act_pull {Γ P : Type} [Group Γ] {G : DimGroup} [MulAction G P] {V : Variety K G P} {T : Y.Toric Γ} {v : V.Var} (φ : Mapped T v)
    {g : ℕ → K.Map Unit Unit} {x : Op (FieldUltrapower 𝒰 K)} (m : ∀ i, (v.field.toClass ⊓ On Y.sitesᶜ).HasMap (g i)) (e : x.graph = ulim 𝒰 fun i => (g i).graph)
    (a : φ.pull x ⫫ p.z) : p.act (φ.pull x) = ultralimitMap 𝒰 fun i => diag _ (φ.val.onMap (g i)) := by
  obtain ⟨c, f, h, k, u, q⟩ := p.denom (φ.pull x)
  have near := (Frac.hasGraph_iff u q).1 (φ.dominant.hasGraph (fun i => (m i).1) e.symm)
  have t := tendsto_joint 𝒰 (fun _ => Y.gauss.mean) fun p => dist (ratio ((c p.1).1 p.2) ((f p.1).1 p.2)) (φ.dominant.emb p.2 (g p.1).graph)
  rw [near.le.antisymm (Weight.nonneg _ fun _ => dist_nonneg)] at t
  refine (p.isUnit_lim u).mul_right_cancel (.symm ?_)
  rw [p.act_lim q, lim, lim, Lin.Map.mul_eq_comp, ← ultralimitMap_comp, ultralimitMap_eq_iff]
  refine squeeze_zero (fun _ => rk_nonneg _) (fun i => ?_) (mul_zero (M₀ := ℝ) _ ▸ t.const_mul (Nat.card (Index Y p.set) : ℝ))
  rw [← Lin.Map.mul_eq_comp, ← map_mul, ← map_sub, rk_diag]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ ((Reads.ratio (p.mem h i) (p.mem k i)).dist_eq (φ.reads_val (m i))).le) (by positivity)
  rw [← φ.val.graph_onMap (m i)]
  generalize φ.val.onMap (g i) = y
  grw [← excess_le_dist₂, ← (y.copair (-1)).excess_image_le₄, show (y.copair (-1)).image y.graph = ⊥ from bot_unique (Lin.Map.image_le_iff.2 fun _ m => by
    simp [Lin.Map.mem_graph.1 m]), excess_bot₂, ratio, ← Lin.Map.image_comp]
  exact le_of_eq (congrArg (fun f => rk (Lin.Map.range f)) (by ext; simp [sub_eq_add_neg]))

end SteinbergForms.Cover.Lengths.Probe

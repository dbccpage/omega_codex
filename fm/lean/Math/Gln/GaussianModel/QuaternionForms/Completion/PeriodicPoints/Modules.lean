import Gln.GaussianModel.QuaternionForms.Completion.PeriodicPoints.Lemmas

noncomputable section
namespace QuaternionForms.Periods
open GaussianFoundations.Laurent Set Function MeasureTheory Filter Topology Global Pointwise
open GaussianFoundations (Flow)
open PowerSeries (X C constantCoeff)
open scoped ENNReal PowerSeries
variable {L E K B B' D : Type} [CField L] [OpField E] [OpField K] [NRing B] [NRing B'] [NRing D] {Z : Flow} {α : Translations L Z} {κ : Measure Z}
  {c : Const L →ᵣ B} {c' : Const L →ᵣ B'} {e : Const L →ᵣ E} {Γ : Ideals α} {Ω : Set (RankType (Entire L))} {P Q A : Profile Z} {V : Set Z}

theorem continuous_rank {T : Type*} [TopologicalSpace T] {f : T → B} {d : T → K} (h : Continuous d)
    (l : ∀ s t (τ : RankType B), τ.rank (f s - f t) ≤ ‖d s - d t‖) (a : B) : Continuous fun p : T × RankType B => p.2.rank (a - f p.1) := by
  refine continuous_iff_continuousAt.2 fun p => (((RankType.continuous_rank (a - f p.1)).comp continuous_snd).tendsto p).congr_dist
    (squeeze_zero (fun _ => dist_nonneg) (fun q => le_trans ?_ (l q.1 p.1 q.2)) (tendsto_iff_norm_sub_tendsto_zero.1 ((h.comp continuous_fst).tendsto p)))
  obtain ⟨E, _, x, e⟩ := q.2.exists_eq_type
  simpa [e] using dist_norm_norm_le (x (a - f p.1)) (x (a - f q.1))

theorem isClosed_exists {T U : Type*} [TopologicalSpace T] [TopologicalSpace U] {V : Set T} (h : IsCompact V) {p : T → U → Prop}
    (k : IsClosed {q : T × U | p q.1 q.2}) : IsClosed {u | ∃ t ∈ V, p t u} := by
  have := isCompact_iff_compactSpace.1 h
  convert isClosedMap_snd_of_compactSpace _ (k.preimage (f := fun q : V × U => (q.1.1, q.2)) (by fun_prop)); ext; simp

variable (α) in
def near (V : Set Z) (x y : Entire L →ᵣ B) : Set (RankType B) := {τ | ∃ σ ∈ V, ∀ a, τ.rank (x a - y (α.ent σ a)) = 0}

theorem isClosed_near (h : IsCompact V) (x y : Entire L →ᵣ B) : IsClosed (near α V x y) := isClosed_exists h <| by
  rw [ofPred_forall]
  exact isClosed_iInter fun a => isClosed_eq (continuous_rank (f := fun σ => y (α.ent σ a)) (α.continuous a)
    (fun s t τ => by simpa using (τ.comap y).rank_le (α.ent s a - α.ent t a)) _) continuous_const

theorem tp_mem_near_iff {x y} {ψ : B →ᵣ E} : ψ.tp ∈ near α V x y ↔ ∃ σ ∈ V, ∀ a, ψ (x a) = ψ (y (α.ent σ a)) := by simp [near, sub_eq_zero]
theorem comap_of_near {x} {y : Entire L →ᵣ E} {j : E →ᵣ B} {τ} (m : τ ∈ near α V x (j.comp y)) : ∃ σ ∈ V, α.tp σ y.tp = τ.comap x := by
  obtain ⟨K, _, ψ, rfl⟩ := τ.exists_eq_type
  exact (tp_mem_near_iff.1 m).imp fun σ h => ⟨h.1, RankType.ext (funext fun a => ((ψ.comp j).rank_map _).symm.trans congr(‖$(h.2 a)‖).symm)⟩

theorem smul_push_le {χ : Act B B'} {x y : Var c} {b : B'} {J : RIdeal B'} (h : ∀ f ∈ Γ.I P, b * χ (x.pair y f) ∈ J) : b • RIdeal.push χ (Γ.of P x y) ≤ J :=
  RIdeal.smul_le.2 ((RIdeal.push_le χ (K := J.colon b)).2 ((RIdeal.push_le (x.pair y) (K := RIdeal.pull χ (J.colon b))).2 h))

theorem act_mul_hull {χ : Act B B'} (h : ∀ᶠ q in far _, χ (c q) = c' q) (P) (x y : Var c) (r : B) :
    χ r • RIdeal.push χ (Γ.of P x y) ≤ hull c' (RIdeal.push χ (Γ.of P x y)) := by
  obtain ⟨s, p, m, l⟩ := Γ.exists_generators P r
  refine smul_push_le fun f i ε o => ?_
  obtain ⟨a, i, k⟩ := l i ε o
  refine ⟨χ (r * x.pair y a), RIdeal.mem_push _ ?_, by simpa [mul_sub] using small_act h ((k.map (x.pair y) (by simp)).mul_left r)⟩
  refine (iSup_le fun n => img_le.2 ?_ : _ ≤ RIdeal.pull (x.pair y) ((Γ.of P x y).colon r)) i
  rw [RIdeal.mem_pull, RIdeal.mem_colon, ← ((x.pair y).apart (p.apply n)).comm.eq]
  exact RIdeal.mul_mem (RIdeal.mem_push _ (m n)) _

theorem mul_mem_add (h : Q ⋐ P) {f g} (m : f ∈ Γ.I P) (n : g ∈ Γ.I A) : f * g ∈ Γ.I (A + Q) := by
  obtain ⟨s, p, i, l⟩ := Γ.exists_generators A f
  exact Γ.closed _ (mul_mem_hull (l n) f (iSup_le fun n => img_le.2 (Γ.mul_mem_add h m (i n) (p.apply n).symm) : ⨆ n, img (s n) ≤ RIdeal.colon (hull _ (Γ.I (A + Q))) f))

theorem mul_mem_closure {χ : Act B E} (h : ∀ᶠ q in far _, χ (c q) = e q) (P) (x y : Var c) (r : B) :
    ∀ m ∈ Rk.closure (RIdeal.push χ (Γ.of P x y)), χ r * m ∈ Rk.closure (RIdeal.push χ (Γ.of P x y)) := RIdeal.smul_le.1 <|
  Rk.le_closure_iff.2 (le_zero_iff.1 ((gauge_smul_le Rk (le_zero_iff.1 ((Rk.mono_left (act_mul_hull h P x y r)).trans (rk_hull ..).le)) _).trans (by simp)))

theorem rk_event_compl [HasConst B] {χ : Act B E} (h : ∀ᶠ q in far _, χ (c q) = e q) (x y : Var c) {W} (m : MeasurableSet W)
    (w : ∀ᵐ τ ∂χ.spectrum, τ ∈ near α (tsupport P) x.hom y.hom → τ ∈ W) : Rk (img (1 - χ.event W)) (RIdeal.push χ (Γ.of P x y)) = 0 := by
  have o : χ 1 = 1 := by simpa using far_one h
  obtain ⟨χ', χ'', d, i⟩ := exists_isSummandQuotient χ o (Rk.closed_closure (RIdeal.push χ (Γ.of P x y))) (mul_mem_closure h P x y)
  have z : χ''.spectrum Wᶜ = 0 := by
    rw [d.spectrum, ae_add_measure_iff] at w
    refine mem_ae_iff.1 ?_
    filter_upwards [w.2, χ''.spectrum.support_mem_ae_of_regular] with τ w s
    obtain ⟨K, _, ψ, rfl⟩ := τ.exists_eq_type
    refine w (tp_mem_near_iff.2 (by_contra fun n => ?_))
    obtain ⟨f, k, n⟩ := Γ.exists_ne_zero (P := P) (x := x.map ψ (ψ.comp c)) (y := y.map ψ (ψ.comp c)) fun σ m q => n ⟨σ, m, fun a => congr($q a)⟩
    obtain ⟨g, p⟩ := exists_apart_copy f (χ, χ'')
    obtain ⟨u, q⟩ := mem_img.1 (i ▸ Rk.le_closure _ (RIdeal.mem_push χ (RIdeal.mem_push (x.pair y) (Γ.smul_mem g k))))
    obtain ⟨p, p'⟩ := apart_prod.1 ((x.pair y).apart p)
    have := Act.rank_eq_zero_of_spectrum s p' (by rw [d.quot_apply p p', q, ← mul_assoc, d.quot_mul_sub, zero_mul])
    exact n (by rw [← Var.map_pair (x := x) (y := y) ψ (x.map ψ (ψ.comp c)) (y.map ψ (ψ.comp c)) f (fun _ => rfl) fun _ => rfl]; simpa using this)
  have z : χ''.event Wᶜ = 0 := norm_eq_zero.1 (by simp [Act.rank_event m.compl, Measure.real, z])
  have := d.quot.mul_event m.compl
  rw [z, zero_mul, Act.event_compl m, d.quot_one, o, one_sub_mul, sub_eq_zero] at this
  rw [← Gauge.le_closure_iff, ← i, this]; simp

theorem corank_add_le [HasConst B] {χ : Act B E} (h : ∀ᶠ q in far _, χ (c q) = e q) (x y : Var c) {W} (m : MeasurableSet W)
    (w : ∀ᵐ τ ∂χ.spectrum, τ ∈ near α (tsupport P) x.hom y.hom → τ ∈ W) {f} (i : f ∈ Γ.I P) :
    Rk.real ⊤ (RIdeal.push χ (Γ.of P x y)) + ‖χ.event W * χ (x.pair y f)‖ ≤ χ.spectrum.real W := by
  have l := img_le.1 (Rk.le_closure_iff.2 (rk_event_compl (Γ := Γ) h x y m w))
  have i := Rk.le_closure (RIdeal.push χ (Γ.of P x y)) (RIdeal.mem_push χ (RIdeal.mem_push (x.pair y) i))
  rw [← Act.rank_event m, Gauge.real, ← Gauge.closure_right]
  generalize Rk.closure (RIdeal.push χ (Γ.of P x y)) = J, χ.event W = p, χ (x.pair y f) = b at *
  have := Rk.real_add_of_le (img_le.2 (mul_mem_img p b)) bot_le
  simp only [Rk_real_img, rkOf_field] at this
  rw [← this, add_le_add_iff_right]
  calc Rk.real ⊤ J ≤ Rk.real (img p ⊔ J) J := Rk.real_mono (RIdeal.eq_top_iff.2 (mem_img_sup.2 ⟨1, by simpa⟩)).ge le_rfl
    _ ≤ _ := by rw [Gauge.real_sup_self]; exact Rk.real_mono le_rfl (by simpa [sub_mul] using sub_mem i (RIdeal.mul_mem l b))

def Ext (c : Const L →ᵣ B) : Type := RTensor₂ (entire L).ofConst c

namespace Ext
variable (c)

instance : NRing (Ext c) := inferInstanceAs (NRing (RTensor₂ ..))
instance [HasConst B] : HasConst (Ext c) := (RTensor₂.serves_inr c (entire L).serves).hasConst

def j : B →ᵣ Ext c := RTensor₂.inr ..
abbrev base : Const L →ᵣ Ext c := (j c).comp c
def x : Var (base c) := ⟨RTensor₂.inl .., RTensor₂.inl_eq_inr _ _⟩

variable {c} (φ : B →ᵣ B') (y : Var c') (h : ∀ q, φ (c q) = c' q)

def lift : Ext c →ᵣ B' := RTensor₂.lift y.hom φ (by simp [h])

@[simp] theorem lift_x (a) : lift φ y h (x c a) = y a := RTensor₂.lift_inl ..
@[simp] theorem lift_j (b) : lift φ y h (j c b) = φ b := RTensor₂.lift_inr ..

end Ext

def up (y : Var c) : Var (Ext.base c) := y.map (Ext.j c) _
abbrev fibre (χ : Act B E⟦X⟧) : Act B E := (cc E).toAct.comp χ

@[simp] theorem up_apply (y : Var c) (a) : up y a = Ext.j c (y a) := rfl
theorem push_fibre (χ : Act B E⟦X⟧) (J) : RIdeal.push (cc E) (RIdeal.push χ J) = RIdeal.push (fibre χ) J := RIdeal.push_push _ _ _ fun _ => rfl

structure Joins (T : Line L) (e : Const L →ᵣ E) (τ : Act B E) (χ : Act (Ext c) E⟦X⟧) : Prop where
  const : ∀ᶠ q in far _, τ (c q) = e q
  apart : τ ⫫ T.act
  x : ∀ᶠ a in far _, χ (Ext.x c a) = e.series (T.act a)
  j : ∀ᶠ b in far _, χ (Ext.j c b) = C (τ b)

theorem exists_joins {T : Line L} {τ : Act B E} (h : ∀ᶠ q in far _, τ (c q) = e q) (p : τ ⫫ T.act) : ∃ χ : Act (Ext c) _, Joins T e τ χ :=
  (exists_pair (entire L).ofConst c (e.series.toAct.comp T.act) ((Series.constHom Unit E).toAct.comp τ)
    ((h.and (far_apart T.act)).mono fun q k => by simp [T.const q k.2, k.1]; rfl) (by apart)).imp fun _ k => ⟨h, p, k.1, k.2⟩

theorem exists_joins_id (T : Line L) (e : Const L →ᵣ E) : ∃ χ : Act (Ext e) _, Joins T e (NHom.id E).toAct χ := exists_joins (by simp) (by apart)

theorem support_point {y : Var e} (h : y.hom.tp ∈ Ω) : ((NHom.id E).toAct.comp y.hom.toAct).spectrum.support ⊆ Ω := by
  rw [show (NHom.id E).toAct.comp y.hom.toAct = y.hom.toAct from rfl, Act.spectrum_toAct]
  exact (Measure.support_subset_of_isClosed isClosed_singleton (by simp)).trans (singleton_subset_iff.2 h)

namespace Joins
variable {τ : Act B E} {χ : Act (Ext c) E⟦X⟧}

section
variable {T : Line L} (h : Joins T e τ χ)
include h

theorem base : ∀ᶠ q in far _, χ (Ext.base c q) = ((Series.constHom Unit E).comp e) q :=
  (h.const.and (far_comp h.j c)).mono fun _ k => k.2.trans (congrArg C k.1)

theorem fibre_base : ∀ᶠ q in far _, fibre χ (Ext.base c q) = e q := h.base.mono fun _ k => congr(cc E $k)
theorem fibre_j : ∀ᶠ b in far _, fibre χ (Ext.j c b) = τ b := h.j.mono fun _ k => congr(cc E $k)
theorem fibre_x : ∀ᶠ a in far _, fibre χ (Ext.x c a) = e (T.fibre a) := h.x.mono fun _ k => congr(cc E $k)
theorem one : χ 1 = 1 := by simpa using far_one h.base

end

variable {T : Chart Γ κ Ω} (h : Joins T.toLine e τ χ) (y : Var c)
include h

theorem isOver : Over e (τ.comp y.hom.toAct) := fun q p =>
  Act.Agrees.apply_hom (ρ := e.toAct) (agrees_iff.2 (by simpa using h.const)) p (by apart)

theorem joint : Joint (fun a => e.series (T.act a)) (τ.comp y.hom.toAct) (χ.comp ((Ext.x c).pair (up y)).toAct) :=
  (h.x.and (far_comp h.j y.hom)).mono (by simp)

theorem jets (s : (τ.comp y.hom.toAct).spectrum.support ⊆ Ω) (P) : SRk ⊤ (RIdeal.push χ (Γ.of P (Ext.x c) (up y))) = .ofReal (P.mass / T.unit) := by
  have := h.apart
  rw [ENNReal.ofReal_div_of_pos T.unit_pos, ENNReal.eq_div_iff (by simp [T.unit_pos]) (by simp), Ideals.of,
    RIdeal.push_push ((Ext.x c).pair (up y)) χ (χ.comp ((Ext.x c).pair (up y)).toAct) fun _ => rfl]
  exact T.jets e.toOpHom (h.isOver y) (by apart) s (h.joint y) P

end Joins

def IsEquation (T : Chart Γ κ Ω) (r : ℝ) (f : Two L) : Prop :=
  ∀ ⦃E B : Type⦄ [OpField E] [NRing B] ⦃c : Const L →ᵣ B⦄ ⦃e : Const L →ᵣ E⦄ ⦃τ⦄ ⦃χ : Act (Ext c) _⦄, Joins T.toLine e τ χ → ∀ y : Var c,
    (τ.comp y.hom.toAct).spectrum.support ⊆ Ω → ∀ g : 𝔖, g • f ⫫ χ → SRk ⊤ (img (χ ((Ext.x c).pair (up y) (g • f)))) ≤ .ofReal (r / T.unit)

theorem exists_isEquation (T : Chart Γ κ Ω) {r} (l : P.mass < r) : ∃ f ∈ Γ.I P, IsEquation T r f := by
  obtain ⟨f, m, k⟩ := T.equation P (sub_pos.2 l)
  refine ⟨f, m, fun E B _ _ c e τ χ h y s g p => ?_⟩
  have := h.apart
  rw [ENNReal.ofReal_div_of_pos T.unit_pos, ENNReal.le_div_iff_mul_le (by simp [T.unit_pos]) (by simp), mul_comm]
  exact (k e.toOpHom (h.isOver y) (by apart) s (h.joint y) g (by apart)).trans (by simp)

theorem Joins.exists_finite {T : Chart Γ κ Ω} {τ : Act B E} {χ : Act (Ext c) E⟦X⟧} (h : Joins T.toLine e τ χ) (y : Var c)
    (s : (τ.comp y.hom.toAct).spectrum.support ⊆ Ω) (P) : ∃ f ∈ RIdeal.push χ (Γ.of P (Ext.x c) (up y)), SRk ⊤ (img f) ≠ ∞ := by
  obtain ⟨f, m, k⟩ := exists_isEquation T (lt_add_one P.mass)
  obtain ⟨g, p⟩ := exists_apart_copy f χ
  exact ⟨_, RIdeal.mem_push χ (RIdeal.mem_push _ (Γ.smul_mem g m)), ne_top_of_le_ne_top (by simp) (k h y s g p)⟩

end QuaternionForms.Periods

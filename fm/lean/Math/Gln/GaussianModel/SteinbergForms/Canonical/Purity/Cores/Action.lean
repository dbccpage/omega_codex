import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Cores.Fibre
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Cores.LineBasis

namespace SteinbergForms.Canonical.Folding.Cores

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors
open SteinbergRankThree (Bop)
open Cover.Lengths (sections Reads value)
open Filling.Divisor (std deg volume)
open Tame (wt)
open SteinbergForms.Atom (rg range_mul_eq_image)
open Lin.Map (mem_image mem_preimage image_le_iff image_mono image_comp)
open Finset (univ mem_univ)
open Generate (excess_image_le₂ Takes)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {X : Target Y} {σ : Scales} {𝒦 : Kernels X σ} {S U V : Set Site}
  {t a b v w : Width} {e : ℝ} {B : Y.Pt → K.Sub Unit} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {f g : Y.Pt → Bop K}

set_option linter.unusedSectionVars false

variable (σ) in
noncomputable def weight : Width ≃o (Fin 2 → ℝ) where
  toFun w k := σ.scale k * w (σ.swap k)
  invFun w k := w (σ.swap.symm k) / σ.scale (σ.swap.symm k)
  left_inv w := by simp [(σ.pos _).ne']
  right_inv w := by simp [mul_div_cancel₀, (σ.pos _).ne']
  map_rel_iff' := σ.swap.forall_congr fun k => mul_le_mul_iff_right₀ (σ.pos k)

theorem weight_apply (w k) : weight σ w k = σ.scale k * w (σ.swap k) := rfl

theorem div_eq (w) : σ.div w = std n (weight σ w) := rfl

theorem weight_add (v w) : weight σ (v + w) = weight σ v + weight σ w := funext fun _ => mul_add ..

variable (Y S) in
noncomputable def standardPoleForms : Subring (Y.Pt → Bop K) := Off.subring S ⊓
  { carrier := {f | ∀ᶠ w in atTop, f ∈ Y.forms (std n w)}
    zero_mem' := .of_forall fun _ => zero_mem _
    one_mem' := (eventually_ge_atTop 0).mono fun _ l => Y.one_mem (Filling.Divisor.std_nonneg l)
    neg_mem' h := Eventually.mono h fun _ => neg_mem
    add_mem' h k := (Eventually.and h k).mono fun _ m => add_mem m.1 m.2
    mul_mem' h k := let ⟨w, m⟩ := (Eventually.and h k).exists; (eventually_ge_atTop (w + w)).mono fun _ => forms_mono (Y.mul_mem' m.1 m.2 (map_add ..).symm) }

theorem mem_standardForms_of_off (m : f ∈ Y.forms (std n w)) (o : Off S f) : f ∈ standardPoleForms Y S := ⟨o, (eventually_ge_atTop w).mono fun _ => forms_mono m⟩

theorem const_mem {c : Bop K} (o : c.On Sᶜ) : (fun _ => c) ∈ standardPoleForms Y S := mem_standardForms_of_off (w := 0) (by simpa using Y.const_mem c) fun _ => o

theorem eventually_acts (m : f ∈ standardPoleForms Y S) (l : Y.sites ⊆ S) (a) : ∀ᶠ b in atTop, Y.Acts (σ.div a) (σ.div b) f :=
  let ⟨w, k⟩ := Eventually.exists m.2
  ((weight σ).tendsto_atTop.eventually_ge_atTop (weight σ a + w)).mono fun _ le => acts k (Off.mono m.1 l) le

theorem inner_wide {p : Width → Prop} (h : ∀ᶠ b in atTop, p b) : ∀ᶠ i : ℝ × Cell X.G in inner X, p fun _ => i.1 :=
  let ⟨w, k⟩ := eventually_atTop.1 h
  inner_of ((eventually_all.2 fun j => eventually_ge_atTop (w j)).mono fun _ l => .of_forall fun _ => k _ l)

theorem right_le_ball {φ : K.Map ι κ} (h : φ.act (ball 0) ≤ ball 0) : (φ.right μ).act (ball 0) ≤ ball 0 := by
  have e (ι : Type) [Finite ι] : (ball 0 : K.Mod (μ × ι)) = (ball 0).right μ := by simp
  rw [e, e, Lin.Map.act, Hom.onMap_right, Lin.Map.image_right]; exact right_mono h

theorem range_right_le (φ : K.Map ι κ) (γ : K.Map Unit (μ × ι)) : ((φ.right μ).comp γ).range ≤ φ.range.right μ := by
  grw [Lin.Map.range, image_comp, le_top (a := γ.image ⊤), ← right_top, Lin.Map.image_right]

theorem image_pow_le {φ : K.Map ι κ} {Q : K.Sub Unit} (o : On S φ.graph) (q : On Sᶜ Q) : φ.image (Q.pow ι) ≤ Q.pow κ :=
  (HodgeMetricFramesVote.image_pow (On.indep_compl o q)).trans_le inf_le_right

namespace Action

variable {p : X.Pack t (σ.div t)} (A : Action 𝒦 p S)

abbrev Lift (a : Width) := ∀ i, Y.Pt → K.Map Unit (Fin (A.N i) × Fin (Y.dim (σ.div a)))

variable {A} in
noncomputable abbrev Lift.map (γ : A.Lift a) (φ : K.Map (Fin (Y.dim (σ.div a))) (Fin (Y.dim (σ.div b)))) : A.Lift b := fun i y => (φ.right _).comp (γ i y)

abbrev Q : Y.Pt → Bop K := fun _ => A.q

noncomputable def ev (f : Y.Pt → Bop K) (γ : A.Lift a) : Germ Y (inner X) :=
  Cores.mk _ fun i y => (A.π i y).comp (((Y.act (σ.div a) (level σ n i.1) (A.Q * f)).right _).comp (γ i y))

noncomputable def row (i) (y : Y.Pt) : K.Map (Fin (A.N i)) Unit := (A.π i y).comp (wide _ ((Y.act _ _ 1).comp p.φ))

include A in
theorem le : Y.sites ⊆ S := (Scales.reader p t).subset.trans A.subset

include A in
theorem pos : t.Pos := p.width_eq ▸ p.R.width_pos

theorem takes (a) : Takes Y A.Q (σ.div a) (σ.div a) :=
  ⟨by simpa using .const (Generate.norm_le.2 (A.lattice.trans_le (lat_le_ball _))), fun _ => A.on_q.2⟩

theorem comm (m : f ∈ standardPoleForms Y S) : f * A.Q = A.Q * f := Off.commute m.1 fun _ => A.on_q.1

theorem act_Q : (Y.act (σ.div t) (σ.div t) A.Q).act (ball 0) = p.φ.act (ball 0) := by
  rw [← Generate.act_lat (A.takes t).acts, Generate.act_const A.on_q.2 disjoint_compl_right (by simpa using Y.on_frame _) le_rfl, A.lattice, p.onto]
  have := p.on_Q; have := p.disjoint; have := Y.on_frame (σ.div t)
  exact lat_smul_lat ..

noncomputable def base : A.Lift t := fun i _ => (wide _ (SteinbergRankThree.exists_comp_of_act_le A.act_Q.ge).choose).comp (A.ι i)

noncomputable def θ (f : Y.Pt → Bop K) : Germ Y (inner X) := A.ev f A.base

theorem mk_congr {J : Type} {𝒱 : Ultrafilter J} {x z : J → Y.Pt → K.Map Unit Unit} (h : ∀ᶠ j in 𝒱, ∀ y, x j y = z j y) : Cores.mk 𝒱 x = Cores.mk 𝒱 z :=
  mk_eq fun _ p => h.mono fun _ e => by simpa [e, Lin.Map.range] using p.le

variable {γ : A.Lift a}

theorem ev_add (m : f ∈ standardPoleForms Y S) (k : g ∈ standardPoleForms Y S) (γ : A.Lift a) : A.ev (f + g) γ = A.ev f γ + A.ev g γ := .trans (mk_congr <| by
  filter_upwards [inner_wide (eventually_acts m A.le a), inner_wide (eventually_acts k A.le a)] with i m k y
  rw [mul_add, ((A.takes _).acts.mul m).act_add ((A.takes _).acts.mul k)]; ext1; simp [← Pi.add_def]) (map_add ..)

theorem ev_mul (m : f ∈ standardPoleForms Y S) (k : Y.Acts (σ.div a) (σ.div b) g) (γ : A.Lift a) : A.ev (f * g) γ = A.ev f (γ.map (b := b) (Y.act _ _ g)) := mk_congr <| by
  filter_upwards [inner_wide (eventually_acts m A.le b)] with i m y
  rw [← mul_assoc, ((A.takes _).acts.mul m).act_mul k]; ext1; simp

theorem ev_comp (f) (γ : A.Lift a) (s) : A.ev f γ * Cores.mk _ s = A.ev f fun i y => (γ i y).comp (s i y) := rfl

theorem rank_ev_le (m : f ∈ standardPoleForms Y S) (pos : a.Pos) {γ δ : A.Lift a} (h : ∀ᶠ i in inner X,
    (Y.gauss.mean fun y => exc (((Y.act _ (σ.div a) A.Q).right _).comp (γ i y - δ i y)).range ((𝒦.Z a i.2 y).right _)) ≤ e) : rank (A.ev f γ - A.ev f δ) ≤ e := by
  rw [ev, ev, ← map_sub]
  refine le_of_tendsto (tendsto_rank ..) ?_
  filter_upwards [inner_wide ((eventually_acts m A.le a).and (eventually_ge_atTop a)), inner_thin (thin_suits X pos), h] with i k s h
  refine (Weight.mono _ fun y => le_of_eq_of_le ?_ (rk_comp_le (f := (A.π i y).comp ((Y.act (σ.div a) _ f).right _)) _ ?_)).trans h
  · simp only [Pi.sub_apply]; rw [← A.comm m, k.1.act_mul (A.takes a).acts]; congr 2; ext1
    simp only [Lin.Map.sub_apply, Lin.Map.comp_apply, map_sub]; simp
  grw [Lin.Map.ker, Lin.Map.preimage_comp, ← image_le_iff, Lin.Map.image_right, 𝒦.stable s (s.mono k.2).1 k.1]; exact A.kills i y

theorem ev_wide (φ : ∀ i, Y.Pt → K.Map Unit (Fin (A.N i))) {s} (e : (Y.act _ (σ.div t) A.Q).comp s = p.φ) :
    A.ev (a := t) 1 (fun i y => (wide _ s).comp (φ i y)) = Cores.mk _ fun i y => (A.row i y).comp (φ i y) := mk_congr <| by
  filter_upwards [inner_wide (eventually_acts (one_mem _) A.le t)] with i k y
  rw [← A.comm (one_mem _), k.act_mul (A.takes t).acts, row, ← e]; ext1; simp only [Lin.Map.comp_apply]; congr 1; ext; simp [wide_apply]

@[simp] theorem θ_one : A.θ 1 = 1 := (A.ev_wide (fun i _ => A.ι i) (SteinbergRankThree.exists_comp_of_act_le A.act_Q.ge).choose_spec.2).trans A.inverse

theorem N_le (i) (z : 0 ≤ e) : A.N i * (e * p.R.unit * i.2.area) ≤ e := by linear_combination e * A.size i

theorem ev_eq (m : f ∈ standardPoleForms Y S) (l : t ≤ a) (γ : A.Lift a) : A.ev f γ = A.θ f * A.ev 1 γ := by
  have one := Frames.Acts.one (Y := Y.toFrames) (σ.div_mono l)
  choose s near using fun i y => exists_near ((γ.map (b := a) (Y.act _ _ A.Q)) i y) ((wide _ ((Y.act _ (σ.div a) 1).comp p.φ)).comp (A.ι i)) ((𝒦.Z a i.2 y).right _)
  suffices ∀ f ∈ standardPoleForms Y S, A.ev f γ = A.θ f * Cores.mk _ s by rw [this 1 (one_mem _), θ_one, one_mul, this f m]
  intro f m
  have comm : (Y.act _ (σ.div a) A.Q).comp (Y.act _ (σ.div a) 1) = (Y.act _ _ 1).comp (Y.act (σ.div t) (σ.div t) A.Q) := by
    rw [← (A.takes a).acts.act_mul one, ← one.act_mul (A.takes t).acts, A.comm (one_mem _)]
  nth_rw 2 [← mul_one f]; rw [θ, A.ev_mul m one, ev_comp]
  refine sub_eq_zero.1 (eq_zero_of_rank (le_of_forall_gt_imp_ge_of_dense fun e z => A.rank_ev_le m (fun k => (A.pos k).trans_le (l k)) ?_))
  filter_upwards [A.spans _ (half_pos z), inner_thin ((thin_onto 𝒦 A.far A.pos l (mul_pos (half_pos z) p.R.unit_pos)).and (thin_suits X A.pos))] with i spans ⟨onto, suits⟩
  refine (Y.gauss.mean.mono (g := fun y => A.N i * exc (Y.frame _) ((Y.act (σ.div t) (σ.div a) 1).range ⊔ 𝒦.Z a i.2 y) +
    gens (ball 0) ((A.ι i).act (ball 0) ⊔ sub ((p.Z i.2 y).pow _))) fun y => le_of_eq_of_le ?_ ((near i y).trans ?_)).trans
      (by grw [Weight.map_add, Weight.const_mul, onto, spans, A.N_le i (half_pos z).le, add_halves])
  · have k := (SteinbergRankThree.exists_comp_of_act_le A.act_Q.ge).choose_spec.2
    have c (x) := congr($comm x); have k (x) := congr($k x)
    simp only [Lin.Map.comp_apply] at c k
    congr 2; ext1; simp only [Lin.Map.sub_apply, Lin.Map.comp_apply, map_sub, base]; congr 1; ext; simp only [Lin.Map.right_apply, wide_apply, Lin.Map.comp_apply, c, k]
  refine (excess_triangle₄ _ (((Y.act _ (σ.div a) 1).comp p.φ).range.right _ ⊔ (𝒦.Z a i.2 y).right _) _).trans (add_le_add ?_ ?_)
  · grw [range_right_le, ← right_sup, excess_right₃, Nat.card_fin, ← (A.takes a).acts.image_frame]
    refine mul_le_mul_of_nonneg_left (excess_image_le₂ _ _ ?_) (Nat.cast_nonneg _)
    grw [Lin.Map.image_sup, 𝒦.stable (suits.mono l) (suits.mono l).1 (A.takes a).acts, ← image_comp, comm, Lin.Map.range, image_comp, image_comp,
      show (Y.act _ _ A.Q).image ⊤ = p.φ.image ⊤ by simpa using congr(span $A.act_Q)]
  grw [excess_sup_le₂, excess_eq_zero₂.2 le_sup_right, add_zero, ← Generate.excess_span_le_gens le_rfl, show ((Y.act _ (σ.div a) 1).comp p.φ).range.right (Fin (A.N i)) =
    (wide _ ((Y.act _ (σ.div a) 1).comp p.φ)).image ⊤ by simpa using congr(span $(wide_ball (ι := Fin (A.N i)) (f := (Y.act _ (σ.div a) 1).comp p.φ))).symm]
  simp only [Hom.map_sup, span_sub, span_act, span_ball]
  refine excess_image_le₂ _ _ ((Lin.Map.image_sup ..).trans_le (sup_le_sup (image_comp ..).ge (image_le_iff.2 fun x m => mem_preimage.2 (mem_right.2 fun k => ?_))))
  exact 𝒦.stable suits (suits.mono l).1 one y (mem_image.2 ⟨_, mem_preimage.1 ((𝒦.Z_eq A.compat suits y).le (mem_pow.1 m k)), by simp [wide_apply]⟩)

theorem θ_mul (m : f ∈ standardPoleForms Y S) (k : g ∈ standardPoleForms Y S) : A.θ (f * g) = A.θ f * A.θ g := by
  obtain ⟨b, l, k⟩ := ((eventually_ge_atTop t).and (eventually_acts (σ := σ) k A.le t)).exists
  rw [θ, A.ev_mul m k, A.ev_eq m l, ← A.ev_mul (one_mem _) k, one_mul]; rfl

noncomputable def hom : standardPoleForms Y S →+* Germ Y (inner X) := .mk' ⟨⟨(A.θ ·), A.θ_one⟩, fun f g => A.θ_mul f.2 g.2⟩ fun f g => A.ev_add f.2 g.2 _

theorem on_row : ∀ᶠ i in inner X, ∀ y, On S (A.row i y).graph := (inner_wide (eventually_acts (σ := σ) (one_mem _) A.le t)).mono fun i k y =>
  Class.HasMap.comp ((A.on i).2 y) (on_wide (Class.HasMap.comp (On.mono (k.on (S := ∅) (by simp)) (by simpa using A.le)) (On.mono p.on_φ A.subset)))

theorem θ_eq (m : f ∈ standardPoleForms Y S) : A.θ f = Cores.mk _ fun i y => (A.π i y).comp ((wide _ ((Y.act _ _ f).comp p.φ)).comp (A.ι i)) := mk_congr <| by
  filter_upwards [inner_wide (eventually_acts m A.le t)] with i k y
  have e (x) := congr($((SteinbergRankThree.exists_comp_of_act_le A.act_Q.ge).choose_spec.2) x)
  simp only [Lin.Map.comp_apply] at e
  rw [← A.comm m, k.act_mul (A.takes t).acts]; ext1; simp only [Lin.Map.comp_apply, base]; congr 1; ext; simp only [Lin.Map.right_apply, wide_apply, Lin.Map.comp_apply, e]

theorem on_θ (m : f ∈ standardPoleForms Y S) (o : ∀ y, (f y).On U) : (A.θ f).IsGermOnSites (S ∪ U) := by
  classical
  refine ⟨fun i y => if Y.Acts (σ.div t) (level σ n i.1) f then _ else 0, (mk_congr ((inner_wide (eventually_acts m A.le t)).mono fun _ k _ => ite_eq_left_iff.2 (absurd k))).trans
    (A.θ_eq m).symm, fun i y => ?_⟩
  dsimp only; split; swap; · exact Class.HasMap.zero
  exact Class.HasMap.comp (On.inl ((A.on i).2 y)) (Class.HasMap.comp (on_wide (Class.HasMap.comp (On.mono (Frames.Acts.on ‹_› o) (by grw [A.le]))
    (On.inl (On.mono p.on_φ A.subset)))) (On.inl (A.on i).1))

theorem θ_const {c : Bop K} (o : c.On Sᶜ) : (A.θ fun _ => c) = val _ fun _ _ => c := by
  rw [← mul_one (val _ _), ← A.inverse, A.θ_eq (const_mem o), val_eq, ← map_mul]
  refine mk_congr ((inner_wide (eventually_acts (σ := σ) (one_mem _) A.le t)).mono fun i k y => ?_)
  have off := o.mono (Set.compl_subset_compl.2 A.le)
  rw [← mul_one fun _ => c, (Frames.Acts.const off).act_mul k, Y.act_const _ off, Lin.Map.comp_assoc _ _ (diag _ _), k.one_comp]
  ext1 x
  convert congr($(diag_comm (On.indep_compl ((A.on i).2 y) o)) (wide _ ((Y.act _ (level σ n i.1) 1).comp p.φ) (A.ι i x))) using 1
  · simp only [Lin.Map.comp_apply]; congr 1; ext; simp [wide_apply, diag_apply]
  simp [diag_apply]

variable {ρ : Y.Pt → K.Map Unit Unit} (fam : Fam Y U B) (expr : IsExpr X B) (count : U.Countable) (far : Disjoint S U)

include fam expr count far in
theorem ev_sections (k : ∀ y, B y ≤ (ρ y).ker) (pos : a.Pos) {γ δ : A.Lift a} (h : ∀ i y, (γ i y - δ i y).range ≤ (sections Y _ B).right _) :
    (Cores.mk _ fun _ => ρ) * A.ev 1 γ = (Cores.mk _ fun _ => ρ) * A.ev 1 δ := by
  simp only [ev, ← map_mul, mul_one]
  refine mk_eq fun e z => ?_
  filter_upwards [inner_wide (eventually_ge_atTop a), inner_thin ((thin_suits X pos).and
    (thin_sections 𝒦 A.far fam expr count (far.mono_left A.le) pos (mul_pos z p.R.unit_pos)))] with i l ⟨s, small⟩
  have act : Y.Acts (σ.div a) (level σ n i.1) A.Q := by simpa using (Frames.Acts.one (σ.div_mono l)).mul (A.takes a).acts
  grw [← A.N_le i z.le, ← small, ← Weight.const_mul]
  refine Weight.mono _ fun y => le_of_eq_of_le ?_ ((rk_comp_le (f := (ρ y).comp ((A.π i y).comp ((Y.act (σ.div a) _ A.Q).right _))) (γ i y - δ i y)
    (Z := (𝒦.Z a i.2 y ⊔ (B y).pow _).right _) ?_).trans (by grw [h, excess_right₃, Nat.card_fin]))
  · congr 2; ext1; simp only [Pi.mul_apply, Lin.Map.mul_apply, Lin.Map.sub_apply, Lin.Map.comp_apply, map_sub]
  have o := On.mono (fam.on y) far.subset_compl_left
  have : (A.π i y).image (((B y).pow _).right _) ≤ B y := le_trans (image_mono _ fun x => by simp) ((image_pow_le ((A.on i).2 y) o).trans (by simp))
  grw [Lin.Map.ker, Lin.Map.preimage_comp, ← image_le_iff, image_comp, Lin.Map.image_right, Lin.Map.image_sup, 𝒦.stable s (s.mono l).1 act,
    image_pow_le (On.mono (act.on fun _ => A.on_q.1) (Set.union_subset A.le le_rfl)) o, right_sup, Lin.Map.image_sup, this, image_le_iff.2 (A.kills i y), bot_sup_eq]
  exact k y

include fam expr count far in
theorem θ_inside (k : ∀ y, B y ≤ (ρ y).ker) (m : f ∈ standardPoleForms Y S) (h : Inside B f) : (Cores.mk _ fun _ => ρ) * A.θ f = 0 := by
  obtain ⟨b, l, act⟩ := ((eventually_ge_atTop t).and (eventually_acts (σ := σ) m A.le t)).exists
  rw [← one_mul f, θ, A.ev_mul (one_mem _) act, A.ev_sections fam expr count far k (fun k => (A.pos k).trans_le (l k)) (δ := 0) fun i y => by
    simpa using (range_right_le ..).trans (right_mono (h.range_le fam act))]
  exact mul_eq_zero_of_right _ (mk_congr (z := 0) (.of_forall fun _ _ => by ext1; simp [-Lin.Map.right_apply]))

include fam expr count far in
theorem exists_lower (h : Base Y B v (weight σ w) f) (m : f ∈ standardPoleForms Y S) (l : v ≤ weight σ t) : ∃ φ : ∀ i, K.Map _ (Fin (A.N i)), (∀ i, (φ i).act (ball 0) ≤ ball 0) ∧
    ∀ ρ : Y.Pt → K.Map Unit Unit, (∀ y, B y ≤ (ρ y).ker) → ∀ γ : A.Lift (t + w),
      (Cores.mk _ fun _ => ρ) * A.ev f γ = (Cores.mk _ fun _ => ρ) * Cores.mk _ fun i y => (A.row i y).comp ((φ i).comp (γ i y)) := by
  obtain ⟨-, -, h⟩ := h
  obtain ⟨b, le, act, k⟩ := ((eventually_ge_atTop t).and ((eventually_acts (σ := σ) m A.le (t + w)).and ((weight σ).tendsto_atTop.eventually (h _ l)))).exists
  replace k := (congrArg (fun u => (Y.act (std n u) (σ.div b) f).act (ball 0)) (weight_add (σ := σ) t w)).trans_le k
  obtain ⟨L, iL, sec⟩ := Generate.exists_lift (a := Y.act (σ.div (t + w)) (σ.div b) f) (b := Y.act (σ.div t) _ 1) k
  obtain ⟨c, ic, eq⟩ := SteinbergRankThree.exists_comp_of_act_le A.act_Q.le
  refine ⟨fun i => (Lin.Map.ofMat (.pull (·, ()))).comp ((c.comp L).right _), fun i => by grw [act_comp, right_le_ball (by grw [act_comp, iL, ic]), act_ofMat, map_ball_le], fun ρ k γ => ?_⟩
  rw [← one_mul f, A.ev_mul (one_mem _) act, A.ev_sections fam expr count far k (fun k => (A.pos k).trans_le (le k)) (δ := (γ.map L).map (Y.act _ _ 1)) fun i y =>
    le_of_eq_of_le (by congr 1; ext; simp; rfl) ((range_right_le _ (γ i y)).trans (right_mono sec)), ← A.ev_mul (one_mem _) (.one (σ.div_mono le)), one_mul]
  refine congrArg _ (mk_congr ((inner_wide (eventually_acts (σ := σ) (one_mem _) A.le t)).mono fun i k y => ?_))
  rw [← A.comm (one_mem _), k.act_mul (A.takes t).acts, row, ← eq]; ext1; simp only [Lin.Map.comp_apply]; congr 1; ext; simp [wide_apply]

def Holds (a : Width) (x : Germ Y (inner X)) : Prop := ∃ γ : A.Lift a, (∀ i y, (γ i y).act (ball 0) ≤ ball 0) ∧ A.ev 1 γ = x

variable {A} {x : Germ Y (inner X)}

theorem Holds.mul (h : A.Holds a x) (l : t ≤ a) (m : f ∈ standardPoleForms Y S) (k : Takes Y f (σ.div a) (σ.div b)) : A.Holds b (A.θ f * x) := by
  obtain ⟨γ, int, rfl⟩ := h
  exact ⟨γ.map (Y.act _ _ f), fun i y => by grw [act_comp, int, right_le_ball k.ball], by rw [← A.ev_mul (one_mem _) k.acts, one_mul, A.ev_eq m l]⟩

theorem Holds.mono (h : A.Holds a x) (l : t ≤ a) (k : a ≤ b) : A.Holds b x := by
  simpa using h.mul l (one_mem _) (Generate.takes .one .one (by simpa using σ.div_mono k) (by simp [Scales.div]))

variable (A)

theorem base_le (i y) : (A.base i y).act (ball 0) ≤ ball 0 := by
  grw [base, act_comp, A.integral, wide_ball, (SteinbergRankThree.exists_comp_of_act_le A.act_Q.ge).choose_spec.1]; simp

theorem holds_one (l : t ≤ a) : A.Holds a 1 := .mono ⟨A.base, A.base_le, A.θ_one⟩ le_rfl l

theorem kills_row : ∀ᶠ i in inner X, ∀ y, (p.Z i.2 y).pow _ ≤ (A.row i y).ker := by
  filter_upwards [inner_wide (eventually_ge_atTop t), inner_thin (thin_suits X A.pos)] with i l s y x m
  refine (Lin.Map.preimage_comp ..).ge (mem_preimage.2 (A.kills i y (mem_right.2 fun k => ?_)))
  exact 𝒦.stable s (s.mono l).1 (.one (σ.div_mono l)) y (mem_image.2 ⟨_, mem_preimage.1 ((𝒦.Z_eq A.compat s y).le (mem_pow.1 m k)), by simp [wide_apply]⟩)

theorem germTail_row_comp_nonpos {φ : ∀ i, Y.Pt → K.Map Unit (Fin (A.N i))} (h : ∀ i y, (φ i y).act (ball 0) ≤ ball 0) : tl 0 (Cores.mk (inner X) fun i y => (A.row i y).comp (φ i y)) ≤ 0 := by
  choose s int near using fun i y => Generators.exists_solve (φ i y) (A.ι i) ((p.Z i.2 y).pow _)
  refine le_of_eq_of_le (congrArg _ ?_) (germTail_nonpos_of_act_ball_le (𝒱 := inner X) (t := 0) (f := s) (.of_forall fun i => .of_forall (by simpa using int i)))
  rw [← one_mul (Cores.mk _ s), ← A.inverse, ← map_mul]
  refine mk_eq fun e z => ((A.spans e z).and A.kills_row).mono fun i k => le_trans (Weight.mono _ fun y => ?_) k.1
  refine le_of_eq_of_le ?_ ((rk_comp_le _ (k.2 y)).trans ((near i y).trans (gens_mono (h i y) le_rfl)))
  congr 2; ext1; simp [row]

include fam expr count far in
theorem tl_base (h : Base Y B v (weight σ w) f) (m : f ∈ standardPoleForms Y S) (l : v ≤ weight σ t) (pw : 0 ≤ w) (k : ∀ y, B y ≤ (ρ y).ker) (int : ∀ y, (ρ y).act (ball 0) ≤ ball 0)
    (holds : A.Holds (t + w) x) : tl 0 ((Cores.mk _ fun _ => ρ) * A.θ f * x) ≤ 0 := by
  obtain ⟨γ, iγ, rfl⟩ := holds
  obtain ⟨φ, iφ, eq⟩ := A.exists_lower fam expr count far h m l
  rw [mul_assoc, ← A.ev_eq m (le_add_of_nonneg_right pw), eq ρ k]
  exact (germTail_mul _ _ 0 0).trans (add_nonpos (germTail_nonpos_of_act_ball_le (.of_forall fun _ => .of_forall (by simpa using int))) (A.germTail_row_comp_nonpos fun i y => by grw [act_comp, iγ, iφ]))

variable (𝒦) in
theorem eventually_inverse (W : Far X σ atTop) (pos : a.Pos) (le : a ≤ b) (z : 0 < e) : ∀ᶠ C in atTop, ∀ {t S f x} {p : X.Pack t (σ.div t)} (A : Action 𝒦 p S), t ≤ a →
    Y.gauss.Integral (σ.div (b - a)) f → Off S f → (1 - e) * C ≤ Y.gauss.length 0 C f → A.Holds b x → ∃ x', A.Holds a x' ∧ rank (power C * x - A.θ f * x') ≤ 2 * e := by
  filter_upwards [eventually_nearly 𝒦 W pos le z] with C fair t S f x p A l int off long ⟨γ, iγ, eq⟩
  have m := mem_standardForms_of_off int.1 off
  have takes : Takes Y f (σ.div a) (σ.div b) := ⟨by rwa [σ.div_sub (add_sub_cancel a b)], off.mono A.le⟩
  choose s int' near using fun ψ y => Generators.exists_solve ((Y.act (σ.div b) (σ.div b) A.Q).comp (scalarMap C)) ((Y.act _ _ A.Q).comp (Y.act (σ.div a) (σ.div b) f)) (𝒦.Z b ψ y)
  refine ⟨_, ⟨fun i y => ((s i.2 y).right _).comp (γ i y), fun i y => by grw [act_comp, iγ, right_le_ball (int' ..)], rfl⟩, ?_⟩
  rw [← A.ev_eq m l, ← one_mul f, A.ev_mul (one_mem _) takes.acts, power_comm, ← eq, power, ev_comp]
  refine A.rank_ev_le (one_mem _) (fun k => (pos k).trans_le (le k)) ((inner_thin (fair f int takes.2 long)).mono fun i ⟨g, bdd, small, k⟩ => ?_)
  have := rk_nonneg p.Q; have size := A.size i
  rw [Scales.unit_eq] at size
  refine (Y.gauss.mean.mono (g := fun y => A.N i * (rk p.Q * g y)) fun y => ?_).trans (by grw [Weight.const_mul, Weight.const_mul, small]; linear_combination 2 * e * size)
  obtain ⟨V, -, dV, oV⟩ := exists_sites (a := fun _ : Unit => f) (fun _ => ⟨_, int.1⟩) fun _ => off
  have o : On (S \ Y.sites)ᶜ (Y.act (σ.div a) (σ.div b) f).graph := On.mono (takes.acts.on (oV ())) (by grind)
  have oZ : On (S \ Y.sites)ᶜ (𝒦.Z b i.2 y) := On.mono (𝒦.on ..) (by grind)
  have oR : On (S \ Y.sites)ᶜ (Y.frame (σ.div b)) := On.mono (Y.on_frame _) (by grind)
  have x := Generate.nearly_const (Y := Y) (S := S \ Y.sites) (k y).inf_self (A.lattice.trans_le (lat_le_ball _)) (A.on_q.1.inter A.on_q.2) Set.disjoint_sdiff_right (lies_lat.2 oR)
    (by generalize (S \ Y.sites)ᶜ = T at o oZ oR; sites) (sup_le le_rfl inf_le_left)
  rw [Generate.rank_eq, A.lattice, span_lat] at x
  replace x := (x.trans_le (Z := ((Y.act _ _ A.Q).comp (Y.act (σ.div a) (σ.div b) f)).act (ball 0) ⊔ sub (𝒦.Z b i.2 y)) (by
    grw [inf_le_right, act_sup, act_comp, act_sub, Generate.image_const A.on_q.2 disjoint_compl_right (by simpa using 𝒦.on ..) (𝒦.le ..), inf_le_left])).gens_le
  rw [Generate.act_lat (A.takes b).acts, ← act_twist, ← act_scalarMap, ← act_comp] at x
  grw [← x, ← near]
  refine (excess_mono₃ (le_of_eq_of_le ?_ (range_right_le ((Y.act (σ.div b) (σ.div b) A.Q).comp (scalarMap C) -
    ((Y.act _ _ A.Q).comp (Y.act (σ.div a) (σ.div b) f)).comp (s i.2 y)) (γ i y))) le_rfl).trans_eq (by rw [excess_right₃, Nat.card_fin])
  have c (x) := congr($(diag_comm (f := γ i y) (On.indep_compl (S := .univ) (by simp) (on_scalarMap (ι := Unit) _ C))) x)
  simp only [FilledFibreForms.diag_scalarMap, Lin.Map.comp_apply] at c
  have d {ι : Type} [Finite ι] (x : ι → K.M) : scalarMap C x = fun i => scalarMap C (fun _ : Unit => x i) () := by rw [← FilledFibreForms.diag_scalarMap, diag_apply]
  congr 1; ext1 x; simp only [Lin.Map.comp_apply, Lin.Map.sub_apply, map_sub, c]
  ext; simp [d (ι := Fin _), d (ι := _ × _)]

end Action

end SteinbergForms.Canonical.Folding.Cores

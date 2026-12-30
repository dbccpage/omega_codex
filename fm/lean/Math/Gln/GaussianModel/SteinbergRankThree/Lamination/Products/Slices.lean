import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.LabelProduct
import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.Lemmas

noncomputable section

namespace SteinbergRankThree.Lam.Apart

open GaussianFoundations Maass RankTwoForms Half Filter MeasureTheory Function Set Jets
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι : Type} [Fintype ι] [DecidableEq ι] {P Γ H : ι → Type}
  [∀ a, Leaf (P a)] [∀ a, TopologicalSpace (H a)] [∀ a, MeasureSpace (H a)] [∀ a, Group (Γ a)] [∀ a, MulAction (Γ a) (P a)] [∀ a, MulAction (Γ a) (H a)]
  [∀ a, IsLamination (P a) (Γ a) (H a)] {L : ∀ a, Label K (P a) (Γ a) (H a)} {j : ∀ a, Cocycle σ (P a) (Γ a)} {Z : ∀ a, Set (H a)}
  (d : Apart L) {t : (Label.pi L d).Fun}

@[simp] theorem window_pi : (Label.pi L d).window = .pi .univ fun a => (L a).window := rfl

@[simp] theorem unit_pi : (Label.pi L d).unit = ∏ a, (L a).unit := rfl

@[simp] theorem allSites_pi : (Label.pi L d).allSites = ⋃ a, (L a).allSites := by simp [Cuts.allSites, Label.pi, iUnion_union_distrib]

theorem cut_pi (m : ∀ a, MeasurableSet (Z a)) : (Label.pi L d).cut (.pi .univ Z) = .prod .univ fun a => (L a).cut (Z a) := d.cut_box m

theorem move_pi (γ z) : (Label.pi L d).move γ z = .prod .univ fun a => (L a).move (γ a) (z a) := rfl

theorem lies_slice {κ : Type} {Λ} {s : κ → _} {𝕜 : Coef} (h : (Label.pi L d).Lies Λ s) (a) {Λ' : σ → Set (κ → P a → Cl)} {z} (m : 𝕜.Has z)
    (l : ∀ᶠ i in σ.𝒰, ∀ f ∈ Λ i, (∀ k, IsFn 𝕜 (f k)) ∧ ∀ u, (fun k => across (fun a => (L a).toJets) a z (i := i) u (f k)) ∈ Λ' i) :
    (L a).Lies Λ' fun k y => s k (update z a y) := by
  refine Spanned.factor (R := fun a => (L a).chart) (d := d.charts) (Spanned.comp h (Prod.map id (update z a))
    (.of_forall fun _ _ => mem_image_of_mem (· ∘ Prod.map id (update z a)))) (fun a => (L a).chart_one) a (l.mono ?_)
  rintro i l _ ⟨_, ⟨f, n, rfl⟩, rfl⟩ u
  exact ⟨_, (l f n).2 u, funext₂ fun p w => jet_across (fun a => (L a).toJets) d.charts a u m ((l f n).1 _) ..⟩

def slice (a : ι) (z : ∀ a, P a) : (Label.pi L d).Fun →ₗ[(Bop K)ᵐᵒᵖ] (L a).Fun where
  toFun s := .mk (fun y => s (update z a y)) fun R => by
    obtain ⟨⟨𝕜, m⟩, R', n⟩ := And.intro (Coef.eventually_has z).exists (exists_region z)
    obtain ⟨t, h⟩ := s.exists_bdd (R ⊔ R')
    refine ⟨t + ((R ⊔ R' + 1) * Fintype.card (Var (∀ a, P a)) : ℕ), .mono (In.bdd (𝕜 := 𝕜) ?_) (le_sup_left (b := R')) le_rfl⟩
    refine ((d.lies_slice (In.lies h) a m (.of_forall ?_)).apply ()).mono (.of_forall fun _ => image_preimage_subset ..)
    rintro i _ ⟨f, k, rfl⟩
    exact ⟨fun _ => k.1.mono bot_le, fun u => across_mem_sec _ a u m (region_mono le_sup_right n) ⟨k.1.mono bot_le, k.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem slice_apply (a z t y) : d.slice a z t y = t (update z a y) := rfl

theorem slice_app (a z) {A} (h : IsOper A) (t) : d.slice a z ((Label.pi L d).app (fun i => onFactor a (A i)) t) = (L a).app A (d.slice a z t) := by
  obtain ⟨𝕜₀, k⟩ := takes_app h.onFactor t
  obtain ⟨𝕜, ⟨m, l⟩, ⟨p, -⟩, q, -⟩ := (((Coef.eventually_has z).and (eventually_ge_atTop 𝕜₀)).and (h.eventually.and (h.onFactor (P := P)).eventually)).exists
  obtain ⟨R', n⟩ := exists_region z
  refine DFunLike.coe_injective (Takes.app_eq ⟨𝕜, fun R => ?_⟩ h).symm
  obtain ⟨r, k⟩ := k (R ⊔ R')
  use r + ((R ⊔ R' + 1) * Fintype.card (Var (∀ a, P a)) : ℕ)
  convert d.lies_slice k a m ?_ using 1
  · funext k; fin_cases k <;> rfl
  filter_upwards [p, q, h.onFactor_outer] with i p q e
  rintro _ ⟨f, k, rfl⟩
  have o := k.1.mono l
  refine ⟨Fin.forall_fin_two.2 ⟨o, q.isFn o⟩, fun u => ⟨_, across_mem_sec _ a u m (region_mono le_sup_right n) ⟨o, k.2⟩ |>.imp_right
    fun k z n => k z (region_mono le_sup_left n), funext (Fin.forall_fin_two.2 ⟨rfl, (across_onFactor _ a u m p q (e 𝕜) o).symm⟩)⟩⟩

theorem prod_mul_eq {x : ι → Bop K} (o : ∀ a, (x a).On (L a).allSites) (a) (k : x a * (L a).cut univ = x a) (h : ∀ b ≠ a, x b = (L b).cut univ)
    (e : (Label.pi L d).only univ t = t) (z) : .prod .univ x * t z = x a * t z := by
  nth_rw 2 [← e]
  rw [Cuts.only_apply, show (Label.pi L d).cut univ = _ from d.cut_univ, Bop.prod_split d o a, Bop.prod_split d (fun a => (L a).cut_on_allSites _) a,
    ← mul_assoc, ← mul_assoc, k, Bop.prod_congr fun (b : {b // b ≠ a}) _ => h b b.2]

theorem slice_only_pi (a z) (m : ∀ a, MeasurableSet (Z a)) (h : ∀ b ≠ a, (L b).cut (Z b) = (L b).cut univ) (e : (Label.pi L d).only univ t = t) :
    d.slice a z ((Label.pi L d).only (.pi univ Z) t) = (L a).only (Z a) (d.slice a z t) := Fun.ext fun y => by
  simp only [slice_apply, Cuts.only_apply, d.cut_pi m]
  exact d.prod_mul_eq (fun a => (L a).cut_on_allSites _) a (by rw [← (L a).cut_inter (m a) .univ, inter_univ]) h e _

theorem slice_only (a z) {Z} (m : MeasurableSet Z) (e : (Label.pi L d).only .univ t = t) :
    d.slice a z ((Label.pi L d).only (eval a ⁻¹' Z) t) = (L a).only Z (d.slice a z t) := by
  rw [eval_preimage, d.slice_only_pi a z ((forall_update_iff _ fun a (Z : Set (H a)) => MeasurableSet Z).2 (by simpa)) (fun b n => by simp [n]) e, update_self]

theorem slice_act (a z) (γ : Γ a) (e : (Label.pi L d).only .univ t = t) :
    d.slice a z ((Label.pi L d).act (.pi j) (Pi.mulSingle a γ) t) = (L a).act (j a) γ (d.slice a z t) := by
  have h : (fun i g => Cocycle.pi j (Pi.mulSingle a γ) i * g) = fun i => onFactor a (j a γ i * ·) := by
    ext i g z
    rw [onFactor_mul]
    exact congrArg (· * g z) ((Fintype.prod_eq_single a fun b n => by simp [n, Cocycle.one]).trans (by simp))
  simp only [Label.act_eq, Jets.mul]
  rw [h, d.slice_app a z ((j a).isMult γ).isOper]
  refine congrArg _ (Fun.ext fun y => ?_)
  simp only [slice_apply, Label.push_apply, move_pi]
  rw [d.prod_mul_eq (fun a => (L a).on_move ..) a (by rw [(L a).move_cut _ _ .univ, smul_set_univ, Label.cut_move]) (fun b n => by simp [n, Label.move_one]) e]
  refine congrArg₂ _ (by simp) (congrArg t (funext fun b => ?_))
  obtain rfl | n := eq_or_ne b a; exacts [by simp, by simp [n]]

theorem smul_window (γ : ∀ a, Γ a) : γ • (Label.pi L d).window = .pi univ fun a => γ a • (L a).window := by ext; simp [mem_smul_set_iff_inv_smul_mem]

theorem mem_sections : t ∈ (Label.pi L d).sections (.pi j) ↔ ∀ a z, d.slice a z t ∈ (L a).sections (j a) := by
  have k (e : (Label.pi L d).only univ t = t) (a z γ) :
      d.slice a z ((Label.pi L d).only ((Pi.mulSingle a γ : ∀ a, Γ a) • (Label.pi L d).window) t) = (L a).only (γ • (L a).window) (d.slice a z t) := by
    rw [smul_window, d.slice_only_pi a z (measurable_window L _) (fun b n => by simp [n, Cuts.cut_window]) e, Pi.mulSingle_eq_same]
  simp only [Label.mem_sections]
  refine ⟨fun ⟨e, h⟩ a z => ⟨by rw [← d.slice_only a z .univ e, preimage_univ, e], fun γ => by rw [← d.slice_act a z γ e, h, k e]⟩, fun h => ?_⟩
  have e : (Label.pi L d).only univ t = t := Fun.ext fun z => by
    rw [Cuts.only_apply, show (Label.pi L d).cut univ = _ from d.cut_univ]
    exact Bop.prod_induction (· * t z = t z) (one_mul _) (fun x y p q => by rw [mul_assoc, q, p]) fun a _ => by
      simpa [Cuts.only_apply] using congr($((h a z).1) (z a))
  have one (a γ) : (Label.pi L d).act (.pi j) (Pi.mulSingle a γ) t = (Label.pi L d).only ((Pi.mulSingle a γ : ∀ a, Γ a) • (Label.pi L d).window) t :=
    Fun.ext fun z => by simpa using congr($((d.slice_act a z γ e).trans (((h a z).2 γ).trans (k e ..).symm)) (z a))
  refine ⟨e, fun γ => ?_⟩
  rw [← Finset.piecewise_univ γ 1]
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => rw [Finset.piecewise_empty, Label.act_one, one_smul, Cuts.only, Cuts.only, Cuts.cut_window]
  | insert a F n ih =>
    lamination_instances (∀ a, P a) (∀ a, Γ a) (∀ a, H a)
    have m (γ : ∀ a, Γ a) := (Label.pi L d).isOpen_window.measurableSet.const_smul γ
    have c : Pi.mulSingle a (γ a) * F.piecewise γ 1 = (insert a F).piecewise γ 1 := funext fun b => by
      obtain rfl | e := eq_or_ne b a; exacts [by simp [n], by simp [e, Finset.piecewise]]
    have l (s) := (Cuts.only_only (L := (Label.pi L d).toCuts) (m (Pi.mulSingle a (γ a))) (m ((insert a F).piecewise γ 1)) s).trans
      congr($(Cuts.only_congr (L := (Label.pi L d).toCuts) ((m _).inter (m _)) (m ((insert a F).piecewise γ 1)) fun g w =>
        and_iff_right_of_imp (a := g ∈ (Pi.mulSingle a (γ a) : ∀ a, Γ a) • _) <| by
          rw [smul_window, smul_window]; intro h b _
          obtain rfl | e := eq_or_ne b a; exacts [by simpa using h b, by simpa [e] using w b]) s)
    rw [← Label.only_act, ← l, Label.only_act, ← l t, ← c, ← Label.act_act, ih, Label.act_only _ (m _), one, smul_smul, Cuts.only_only (m _) (m _),
      Cuts.only_only (m _) (m _), inter_comm]

end SteinbergRankThree.Lam.Apart

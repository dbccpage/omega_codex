import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModels.BaseSchemes
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.Main
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.InfiniteLevelPoints
section
open CategoryTheory Limits AlgebraicGeometry NumberField
noncomputable section
namespace UnitaryVanishing
namespace LevelSubgroupCommute
open IwahoriModel (Rank LocalGL₃ KLf)
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
variable [Rank] {c : AllPlacesAboveLSetting}

theorem mem_KLf_of_mem_lv {S : Set (c.ι × ℕ)} {a : c.ι} {k : LocalGL₃ (c.v a)} (hk : k ∈ c.lv S a) : k ∈ KLf (c.v a) :=
  (Subgroup.mem_inf.1 hk).1

theorem apply_mem_lv_of_mem_JL {S : Set (c.ι × ℕ)} {g : GG c.v} (hg : g ∈ c.LocalLevelStabiliser S) (a : c.ι) : g a ∈ c.lv S a := by
  simp only [AllPlacesAboveLSetting.LocalLevelStabiliser, LatticeChainStabiliser, Subgroup.mem_inf, Subgroup.mem_pi, Subgroup.mem_iInf, Subgroup.mem_comap] at hg
  refine Subgroup.mem_inf.2 ⟨hg.1 a trivial, ?_⟩
  simp only [Subgroup.mem_iInf]
  intro b hb
  exact hg.2 (a, b) hb

theorem mulSingle_mem_localLevelProduct {S : Set (c.ι × ℕ)} {a : c.ι} {k : LocalGL₃ (c.v a)} (hk : k ∈ c.lv S a) :
    (Pi.mulSingle a k : GG c.v) ∈ c.LocalLevelStabiliser S := by
  have hk' := Subgroup.mem_inf.1 hk
  simp only [Subgroup.mem_iInf] at hk'
  simp only [AllPlacesAboveLSetting.LocalLevelStabiliser, LatticeChainStabiliser, Subgroup.mem_inf, Subgroup.mem_pi, Subgroup.mem_iInf, Subgroup.mem_comap]
  refine ⟨fun b _ => ?_, fun x hx => ?_⟩
  · by_cases hb : b = a
    · subst hb; simpa using hk'.1
    · rw [Pi.mulSingle_eq_of_ne hb]; exact one_mem _
  · by_cases hb : x.1 = a
    · obtain ⟨x1, x2⟩ := x
      simp only at hb; subst hb
      simpa using hk'.2 x2 hx
    · simp only [Pi.evalMonoidHom_apply]
      rw [Pi.mulSingle_eq_of_ne hb]; exact one_mem _

theorem inc_single (a : c.ι) (k : LocalGL₃ (c.v a)) : c.inc (Pi.mulSingle a k) = (c.lw a).inc k := c.inc_one a k

theorem cw_mem_lv_of_mem_KS {S : Set (c.ι × ℕ)} {y : c.D.G} (hy : y ∈ c.SchemeLevelSubgroup S) (a : c.ι) : (c.lw a).cw y ∈ c.lv S a :=
  apply_mem_lv_of_mem_JL hy.2 a

variable (hg : LocalGroupProperties)
include hg

theorem component_inc_eq_mulSingle_apply (a b : c.ι) (k : LocalGL₃ (c.v a)) : (c.lw b).cw ((c.lw a).inc k) = (Pi.mulSingle a k : GG c.v) b := by
  rw [← c.inc_one, (hg c).2.1]

theorem inc_K {a : c.ι} {k : LocalGL₃ (c.v a)} (hk : k ∈ KLf (c.v a)) : (c.lw a).inc k ∈ c.i.K := by
  rw [← c.inc_one]
  refine ((hg c).2.2.1 _).2 fun b => ?_
  by_cases hb : b = a
  · subst hb; simpa using hk
  · rw [Pi.mulSingle_eq_of_ne hb]; exact one_mem _

theorem K_inc {a : c.ι} {k : LocalGL₃ (c.v a)} (hk : (c.lw a).inc k ∈ c.i.K) : k ∈ KLf (c.v a) := by
  rw [← c.inc_one] at hk
  simpa using ((hg c).2.2.1 _).1 hk a

theorem inc_mem_levelSubgroup {S : Set (c.ι × ℕ)} {a : c.ι} {k : LocalGL₃ (c.v a)} (hk : k ∈ c.lv S a) : (c.lw a).inc k ∈ c.SchemeLevelSubgroup S := by
  refine ⟨inc_K hg (mem_KLf_of_mem_lv hk), ?_⟩
  have : (fun b => (c.lw b).cw ((c.lw a).inc k)) = Pi.mulSingle a k := funext fun b => component_inc_eq_mulSingle_apply hg a b k
  rw [this]; exact mulSingle_mem_localLevelProduct hk

theorem mul_inv_inc_component_mem_levelSubgroup {S : Set (c.ι × ℕ)} {k : c.D.G} (hk : k ∈ c.SchemeLevelSubgroup S) (a : c.ι) :
    k * ((c.lw a).inc ((c.lw a).cw k))⁻¹ ∈ c.SchemeLevelSubgroup S := by
  have hK : (c.lw a).inc ((c.lw a).cw k) ∈ c.i.K := inc_K hg (((hg c).2.2.2.1 k hk.1).1 a)
  refine ⟨mul_mem hk.1 (inv_mem hK), ?_⟩
  have : (fun b => (c.lw b).cw (k * ((c.lw a).inc ((c.lw a).cw k))⁻¹)) =
      (fun b => (c.lw b).cw k) * (Pi.mulSingle a ((c.lw a).cw k))⁻¹ := by
    funext b; simp [map_mul, map_inv, component_inc_eq_mulSingle_apply hg]
  rw [this]
  exact mul_mem hk.2 (inv_mem (mulSingle_mem_localLevelProduct (cw_mem_lv_of_mem_KS hk a)))

theorem off_comm {k : c.D.G} (hk : k ∈ c.i.K) (a : c.ι) (x : LocalGL₃ (c.v a)) :
    Commute (k * ((c.lw a).inc ((c.lw a).cw k))⁻¹) ((c.lw a).inc x) := by
  set o : GG c.v := (fun b => (c.lw b).cw k) * (Pi.mulSingle a ((c.lw a).cw k))⁻¹ with ho
  have e : k * ((c.lw a).inc ((c.lw a).cw k))⁻¹ = (k * (c.inc fun b => (c.lw b).cw k)⁻¹) * c.inc o := by
    rw [ho, map_mul, map_inv, inc_single, ← mul_assoc, mul_assoc k, inv_mul_cancel, mul_one]
  rw [e, ← inc_single]
  refine Commute.mul_left (((hg c).2.2.2.1 k hk).2 _) (Commute.map ?_ c.inc)
  show o * Pi.mulSingle a x = Pi.mulSingle a x * o
  funext b
  by_cases hb : b = a
  · subst hb; simp [ho]
  · simp [ho, Pi.mulSingle_eq_of_ne hb]

end LevelSubgroupCommute
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField
noncomputable section
namespace UnitaryVanishing
namespace LevelSubgroupCosets
open LevelSubgroupCommute
open IwahoriModel (Rank LocalGL₃ KLf)
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
open IwahoriModel.IsogenyCorrespondence.HeckeCorrLegsFinite (rel_mul rel_inv rel_free rel_one)
variable [Rank] {c : AllPlacesAboveLSetting}

theorem inv_mem_levelSubgroup₂ {S : Set (c.ι × ℕ)} {y : c.D.G} (hy : y ∈ c.SchemeLevelSubgroup S) : y⁻¹ ∈ c.SchemeLevelSubgroup S := by
  refine ⟨inv_mem hy.1, ?_⟩
  have : (fun b => (c.lw b).cw y⁻¹) = (fun b => (c.lw b).cw y)⁻¹ := funext fun b => map_inv _ _
  rw [this]; exact inv_mem hy.2

theorem levelSubgroup_one_mem {S : Set (c.ι × ℕ)} : (1 : c.D.G) ∈ c.SchemeLevelSubgroup S := by
  refine ⟨one_mem _, ?_⟩
  have : (fun b => (c.lw b).cw (1 : c.D.G)) = 1 := funext fun b => map_one _
  rw [this]; exact one_mem _

theorem mid_mem (hg : LocalGroupProperties) {a : c.ι} {y₁ y₂ : c.D.G} (h₁ : y₁ ∈ c.i.K) (h₂ : y₂ ∈ c.i.K)
    (c₁ : ∀ x, Commute y₁ ((c.lw a).inc x)) (c₂ : ∀ x, Commute y₂ ((c.lw a).inc x)) (u₁ u₂ d : LocalGL₃ (c.v a)) :
    ((c.lw a).inc d)⁻¹ * (y₁⁻¹ * ((c.lw a).inc u₁)⁻¹ * (c.lw a).inc u₂ * y₂) * (c.lw a).inc d ∈ c.i.K ↔
      d⁻¹ * (u₁⁻¹ * u₂) * d ∈ KLf (c.v a) := by
  have e : ((c.lw a).inc d)⁻¹ * (y₁⁻¹ * ((c.lw a).inc u₁)⁻¹ * (c.lw a).inc u₂ * y₂) * (c.lw a).inc d =
      y₁⁻¹ * (c.lw a).inc (d⁻¹ * (u₁⁻¹ * u₂) * d) * y₂ := by
    have e1 : y₁⁻¹ * ((c.lw a).inc d)⁻¹ = ((c.lw a).inc d)⁻¹ * y₁⁻¹ := ((c₁ d).inv_left.inv_right).eq
    have e2 : y₂ * (c.lw a).inc d = (c.lw a).inc d * y₂ := (c₂ d).eq
    calc _ = (((c.lw a).inc d)⁻¹ * y₁⁻¹) * (((c.lw a).inc u₁)⁻¹ * (c.lw a).inc u₂) * (y₂ * (c.lw a).inc d) := by
            group
      _ = (y₁⁻¹ * ((c.lw a).inc d)⁻¹) * (((c.lw a).inc u₁)⁻¹ * (c.lw a).inc u₂) * ((c.lw a).inc d * y₂) := by
            rw [← e1, e2]
      _ = _ := by simp only [map_mul, map_inv]; group
  rw [e]
  constructor
  · intro hx
    apply K_inc hg
    have h3 := mul_mem (mul_mem h₁ hx) (inv_mem h₂)
    have e3 : y₁ * (y₁⁻¹ * (c.lw a).inc (d⁻¹ * (u₁⁻¹ * u₂) * d) * y₂) * y₂⁻¹ =
        (c.lw a).inc (d⁻¹ * (u₁⁻¹ * u₂) * d) := by group
    rwa [e3] at h3
  · intro hk
    exact mul_mem (mul_mem (inv_mem h₁) (inc_K hg hk)) h₂

section pts
variable (hm : ModelSchemeHypotheses) {S : Set (c.ι × ℕ)} (X : FlagLevelScheme c S) (hS : S ⊆ SIw c.ι)
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {s : c.O₀ →+* Ω} (hs : Function.Injective s)
include hm hS hs

theorem pt_eq {z z' : Sp Ω ⟶ X.C} {p p' : InfiniteLevelPoint c.D (s.comp c.s₀)} (hz : X.toXL₀.IsLevelPointOf s z p)
    (hz' : X.toXL₀.IsLevelPointOf s z' p') {k : c.D.G} (hk : k ∈ c.SchemeLevelSubgroup S) (hr : Rel k p p') : z = z' := by
  have := ((hm.levelModelPoints c S hS Ω s hs).2 _ _ p _ _ p' hz hz').2 ⟨k, hk, hr⟩
  exact X.ext _ _ _ this.1 fun x hx => congr_fun (congr_fun this.2 x) hx

theorem pt_rel {z : Sp Ω ⟶ X.C} {p p' : InfiniteLevelPoint c.D (s.comp c.s₀)} (hz : X.toXL₀.IsLevelPointOf s z p)
    (hz' : X.toXL₀.IsLevelPointOf s z p') : ∃ k ∈ c.SchemeLevelSubgroup S, Rel k p p' :=
  ((hm.levelModelPoints c S hS Ω s hs).2 _ _ p _ _ p' hz hz').1 ⟨rfl, rfl⟩

variable (hg : LocalGroupProperties) {a : c.ι} (q : LocalGL₃ (c.v a) → InfiniteLevelPoint c.D (s.comp c.s₀)) (z : LocalGL₃ (c.v a) → (Sp Ω ⟶ X.C))
  (hq : ∀ h, Rel ((c.lw a).inc h) (q 1) (q h)) (hz : ∀ h, X.toXL₀.IsLevelPointOf s (z h) (q h))
include hg hq hz

omit hm hS hs hg hz in
theorem rel_q (u u' : LocalGL₃ (c.v a)) : Rel ((c.lw a).inc (u⁻¹ * u')) (q u) (q u') := by
  have := rel_mul (rel_inv (hq u)) (hq u')
  rwa [map_mul, map_inv]

theorem z_inv (u k : LocalGL₃ (c.v a)) (hk : k ∈ c.lv S a) : z (u * k) = z u := by
  have r := rel_q q hq (u * k) u
  rw [show (u * k)⁻¹ * u = k⁻¹ by group] at r
  exact pt_eq hm X hS hs (hz _) (hz _) (inc_mem_levelSubgroup hg (inv_mem hk)) r

theorem z_out (u : LocalGL₃ (c.v a)) : z ((u : LocalGL₃ (c.v a) ⧸ c.lv S a).out) = z u := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (c.lv S a) u
  rw [hk]; exact z_inv hm X hS hs hg q z hq hz u k k.2

theorem z_coset (u u' : LocalGL₃ (c.v a)) (hK : u⁻¹ * u' ∈ KLf (c.v a)) (he : z u = z u') : u⁻¹ * u' ∈ c.lv S a := by
  obtain ⟨w, hw, hr⟩ := pt_rel hm X hS hs (hz u) (he ▸ hz u')
  have r2 := rel_q q hq u u'
  have h1 := rel_free (mul_mem (inv_mem hw.1) (inc_K hg hK)) (rel_mul (rel_inv hr) r2)
  rw [inv_mul_eq_one] at h1
  have h2 := cw_mem_lv_of_mem_KS hw a
  rw [h1, component_inc_eq_mulSingle_apply hg] at h2
  simpa using h2

end pts
end LevelSubgroupCosets
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField
noncomputable section
namespace UnitaryVanishing
namespace GenericFibreEquiv
open IwahoriModel (Rank LocalGL₃ KLf)
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
open IwahoriModel.IsogenyCorrespondence.HeckeCorrLegsFinite (rel_mul rel_inv rel_free rel_one)
open LevelSubgroupCommute LevelSubgroupCosets
variable [Rank] {c : AllPlacesAboveLSetting}

theorem gen_equiv (hg : LocalGroupProperties) (hm : ModelSchemeHypotheses) {S : Set (c.ι × ℕ)} (X : FlagLevelScheme c S) (hS : S ⊆ SIw c.ι)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {s : c.O₀ →+* Ω} (hs : Function.Injective s)
    {a : c.ι} (q : LocalGL₃ (c.v a) → InfiniteLevelPoint c.D (s.comp c.s₀)) (z : LocalGL₃ (c.v a) → (Sp Ω ⟶ X.C))
    (hq : ∀ h, Rel ((c.lw a).inc h) (q 1) (q h)) (hz : ∀ h, X.toXL₀.IsLevelPointOf s (z h) (q h))
    {T : Type} (L₁ L₂ : T → (Sp Ω ⟶ X.C)) (P : T → InfiniteLevelPoint c.D (s.comp c.s₀) → InfiniteLevelPoint c.D (s.comp c.s₀) → Prop)
    (d : LocalGL₃ (c.v a))
    (hP : ∀ t p p', P t p p' → X.toXL₀.IsLevelPointOf s (L₁ t) p ∧ X.toXL₀.IsLevelPointOf s (L₂ t) p' ∧ Rel ((c.lw a).inc d) p p')
    (hsurj : ∀ t, L₁ t = z 1 → ∃ p p', P t p p')
    (hex : ∀ p p', Rel ((c.lw a).inc d) p p' → ∃ t, P t p p')
    (hext : ∀ t t' p p' r r', P t p p' → P t' r r' → L₁ t = L₁ t' → L₂ t = L₂ t' →
      (∃ x ∈ c.i.K, Rel x p r ∧ ((c.lw a).inc d)⁻¹ * x * (c.lw a).inc d ∈ c.i.K) → t = t')
    (hinv : ∀ t p p' r r', P t p p' → P t r r' →
      ∃ x ∈ c.i.K, Rel x p r ∧ ((c.lw a).inc d)⁻¹ * x * (c.lw a).inc d ∈ c.i.K) :
    ∃ e : {t : T // L₁ t = z 1} ≃ MulAction.orbit (c.lv S a) (d : LocalGL₃ (c.v a) ⧸ c.lv S a),
      ∀ t, L₂ t.1 = z (e t).1.out := by
  have std : ∀ t : {t : T // L₁ t = z 1}, ∃ h ∈ c.lv S a, ∃ y ∈ c.SchemeLevelSubgroup S, (∀ x, Commute y ((c.lw a).inc x)) ∧
      ∃ p p', Rel y (q h) p ∧ P t.1 p p' := by
    intro t
    obtain ⟨p, p', hP'⟩ := hsurj t.1 t.2
    have h1 := (hP _ _ _ hP').1
    rw [t.2] at h1
    obtain ⟨k, hk, hr⟩ := pt_rel hm X hS hs (hz 1) h1
    refine ⟨(c.lw a).cw k, cw_mem_lv_of_mem_KS hk a, _, mul_inv_inc_component_mem_levelSubgroup hg hk a, off_comm hg hk.1 a, p, p', ?_, hP'⟩
    have e := (off_comm hg hk.1 a ((c.lw a).cw k)).eq
    have r := rel_mul (rel_inv (hq ((c.lw a).cw k))) hr
    convert r using 1
    rw [eq_inv_mul_iff_mul_eq, ← e]; group
  choose H hH Y hY hc Pp Pp' hR hPt using std
  have hL₂ : ∀ t, L₂ t.1 = z (H t * d) := by
    intro t
    have r := rel_mul (rel_mul (rel_mul (rel_inv (hq (H t * d))) (hq (H t))) (hR t)) (hP _ _ _ (hPt t)).2.2
    have e : ((c.lw a).inc (H t * d))⁻¹ * (c.lw a).inc (H t) * Y t * (c.lw a).inc d = Y t := by
      rw [mul_assoc _ (Y t), (hc t d).eq, map_mul]; group
    rw [e] at r
    exact pt_eq hm X hS hs (hP _ _ _ (hPt t)).2.1 (hz _) (inv_mem_levelSubgroup₂ (hY t)) (rel_inv r)
  have key : ∀ t t' : {t : T // L₁ t = z 1}, (H t * d)⁻¹ * (H t' * d) ∈ c.lv S a → t = t' := by
    intro t t' hl
    apply Subtype.ext
    refine hext t.1 t'.1 _ _ _ _ (hPt t) (hPt t') (t.2.trans t'.2.symm) ?_ ?_
    · rw [hL₂, hL₂, ← z_inv hm X hS hs hg q z hq hz (H t * d) _ hl]; congr 1; group
    · refine ⟨(Y t)⁻¹ * ((c.lw a).inc (H t))⁻¹ * (c.lw a).inc (H t') * Y t', ?_, ?_, ?_⟩
      · have h0 := (mid_mem hg (hY t).1 (hY t').1 (hc t) (hc t') (H t) (H t') 1).2
          (by simpa using mul_mem (inv_mem (mem_KLf_of_mem_lv (hH t))) (mem_KLf_of_mem_lv (hH t')))
        simpa using h0
      · exact rel_mul (rel_mul (rel_mul (rel_inv (hR t)) (rel_inv (hq _))) (hq _)) (hR t')
      · refine (mid_mem hg (hY t).1 (hY t').1 (hc t) (hc t') (H t) (H t') d).2 ?_
        have h0 := mem_KLf_of_mem_lv hl
        convert h0 using 1; group
  let F : {t : T // L₁ t = z 1} → MulAction.orbit (c.lv S a) (d : LocalGL₃ (c.v a) ⧸ c.lv S a) :=
    fun t => ⟨((H t * d : LocalGL₃ (c.v a)) : LocalGL₃ (c.v a) ⧸ c.lv S a), ⟨⟨H t, hH t⟩, rfl⟩⟩
  have inj : Function.Injective F := by
    intro t t' he
    apply key
    exact QuotientGroup.eq.1 (congrArg Subtype.val he)
  have surj : Function.Surjective F := by
    rintro ⟨C, ⟨⟨k, hk⟩, rfl⟩⟩
    have rd : Rel ((c.lw a).inc d) (q k) (q (k * d)) := by
      have := rel_q q hq k (k * d); rwa [show k⁻¹ * (k * d) = d by group] at this
    obtain ⟨t, ht⟩ := hex _ _ rd
    have h1 : L₁ t = z 1 := by
      rw [pt_eq hm X hS hs (hP _ _ _ ht).1 (hz k) levelSubgroup_one_mem (rel_one _)]
      simpa using z_inv hm X hS hs hg q z hq hz 1 k hk
    refine ⟨⟨t, h1⟩, ?_⟩
    apply Subtype.ext
    show ((H ⟨t, h1⟩ * d : LocalGL₃ (c.v a)) : LocalGL₃ (c.v a) ⧸ c.lv S a) = ((k * d : LocalGL₃ (c.v a)) : LocalGL₃ (c.v a) ⧸ c.lv S a)
    rw [QuotientGroup.eq]
    refine z_coset hm X hS hs hg q z hq hz _ _ ?_ ?_
    · obtain ⟨x, hxK, hxr, hxc⟩ := hinv t _ _ _ _ (hPt ⟨t, h1⟩) ht
      have r0 := rel_mul (rel_mul (rel_mul (rel_inv (hR ⟨t, h1⟩)) (rel_inv (hq (H ⟨t, h1⟩)))) (hq k)) (rel_one (q k))
      have hx0 := (mid_mem hg (hY ⟨t, h1⟩).1 (one_mem _) (hc ⟨t, h1⟩) (fun _ => Commute.one_left _)
        (H ⟨t, h1⟩) k 1).2 (by simpa using mul_mem (inv_mem (mem_KLf_of_mem_lv (hH ⟨t, h1⟩))) (mem_KLf_of_mem_lv hk))
      simp only [map_one, inv_one, one_mul, mul_one] at hx0
      have e0 := rel_free (mul_mem (inv_mem hxK) (by simpa using hx0)) (rel_mul (rel_inv hxr) r0)
      rw [inv_mul_eq_one] at e0
      rw [e0] at hxc
      have h2 := (mid_mem hg (hY ⟨t, h1⟩).1 (one_mem _) (hc ⟨t, h1⟩) (fun _ => Commute.one_left _)
        (H ⟨t, h1⟩) k d).1 hxc
      convert h2 using 1; group
    · exact (hL₂ ⟨t, h1⟩).symm.trans (pt_eq hm X hS hs (hP _ _ _ ht).2.1 (hz _) levelSubgroup_one_mem (rel_one _))
  refine ⟨Equiv.ofBijective F ⟨inj, surj⟩, fun t => ?_⟩
  rw [hL₂ t]
  exact (z_out hm X hS hs hg q z hq hz (H t * d)).symm

end GenericFibreEquiv
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf)
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
open IwahoriModel.IsogenyCorrespondence.HeckeCorrLegsFinite (rel_mul rel_inv rel_free rel_one)
variable [Rank]

namespace LevelPointStructureMap

theorem comp_structureMap_eq_specMap_of_isL (h : ModuliProblemHypotheses) {c : AllPlacesAboveLSetting} {S : Set (c.ι × ℕ)} (X : FlagLevelScheme c S) {Ω : Type} [Field Ω] {s : c.O₀ →+* Ω}
    {z : Sp Ω ⟶ X.C} {p : InfiniteLevelPoint c.D (s.comp c.s₀)} (hz : X.toXL₀.IsLevelPointOf s z p) : z ≫ X.toXL₀.f = spm s := by
  obtain ⟨u, _, hu⟩ := hz.1
  have := (h.objAt c.cx).2.1 Ω s _ u hu
  simpa [XL₀.f, Category.assoc] using this

end LevelPointStructureMap

theorem cntG_of (h : ModuliProblemHypotheses) (hm : ModelSchemeHypotheses) (_hh : LocalHeckeResults) : GeometricCorrespondencePointCount := by
  intro c S X a j hj g γ Ω _ _ _ s q z hS hj1 hg hs hq hz
  have cj := (h.cjPts c.cx (c.w a) j (c.J a j hj) c.E (c.v a) (c.lw a) Ω s hj1 hj hs g hg).2.2.2.2 g hg
  have hf : ∀ t : Sp Ω ⟶ γ.C, t ≫ γ.c₂ = z 1 ∨ t ≫ γ.c₁ = z 1 → t ≫ γ.c₂ ≫ X.toXL₀.f = spm s := by
    intro t ht
    rcases ht with ht | ht
    · rw [← Category.assoc, ht]; exact LevelPointStructureMap.comp_structureMap_eq_specMap_of_isL h X (hz 1)
    · rw [← γ.ov, ← Category.assoc, ht]; exact LevelPointStructureMap.comp_structureMap_eq_specMap_of_isL h X (hz 1)
  refine ⟨?_, ?_⟩
  · refine GenericFibreEquiv.gen_equiv hm.grpM hm X hS hs q z hq hz (fun t => t ≫ γ.c₂) (fun t => t ≫ γ.c₁)
      (fun t p p' => γ.IsCorrespondencePointOf g s t p p') g (fun t p p' hC => ⟨hC.1, hC.2.1, hC.2.2.1⟩)
      (fun t ht => γ.surj Ω s t hs (hf t (Or.inl ht))) (fun p p' r => γ.ex Ω s p p' hs r) ?_ ?_
    · intro t t' p p' r r' hC hC' e1 e2 hx
      exact γ.ext _ t t' e2 e1 ((cj _ _ p p' r r' hC.2.2 hC'.2.2).2 hx)
    · intro t p p' r r' hC hC'
      exact (cj _ _ p p' r r' hC.2.2 hC'.2.2).1 rfl
  · refine GenericFibreEquiv.gen_equiv hm.grpM hm X hS hs q z hq hz (fun t => t ≫ γ.c₁) (fun t => t ≫ γ.c₂)
      (fun t p p' => γ.IsCorrespondencePointOf g s t p' p) g⁻¹ (fun t p p' hC => ⟨hC.2.1, hC.1, by rw [map_inv]; exact rel_inv hC.2.2.1⟩)
      (fun t ht => ?_) (fun p p' r => γ.ex Ω s p' p hs (by have := rel_inv r; rwa [map_inv, inv_inv] at this)) ?_ ?_
    · obtain ⟨p₂, p₁, hC⟩ := γ.surj Ω s t hs (hf t (Or.inr ht))
      exact ⟨p₁, p₂, hC⟩
    · rintro t t' p p' r r' hC hC' e1 e2 ⟨x, hx, hr, hc⟩
      refine γ.ext _ t t' e1 e2 ((cj _ _ p' p r' r hC.2.2 hC'.2.2).2 ⟨(c.lw a).inc g * x * ((c.lw a).inc g)⁻¹, ?_, ?_, ?_⟩)
      · rw [map_inv, inv_inv] at hc; exact hc
      · exact rel_mul (rel_mul hC.2.2.1 hr) (rel_inv hC'.2.2.1)
      · rw [show ((c.lw a).inc g)⁻¹ * ((c.lw a).inc g * x * ((c.lw a).inc g)⁻¹) * (c.lw a).inc g = x by group]
        exact hx
    · intro t p p' r r' hC hC'
      obtain ⟨x₂, hx₂, hr₂, hc₂⟩ := (cj _ _ p' p r' r hC.2.2 hC'.2.2).1 rfl
      refine ⟨((c.lw a).inc g)⁻¹ * x₂ * (c.lw a).inc g, hc₂,
        rel_mul (rel_mul (rel_inv hC.2.2.1) hr₂) hC'.2.2.1, ?_⟩
      rw [map_inv, show ((c.lw a).inc g)⁻¹⁻¹ * (((c.lw a).inc g)⁻¹ * x₂ * (c.lw a).inc g) * ((c.lw a).inc g)⁻¹ = x₂ by group]
      exact hx₂

end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing
namespace GenericPointLegLift
open IwahoriModel (Rank LocalGL₃)
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
variable [Rank] {c : AllPlacesAboveLSetting}

theorem pt_gen {S : Set (c.ι × ℕ)} {X : FlagLevelScheme c S} (M : ModelBaseChange₃ c.toCy X.toXL₀.f) {y y' : M.A.Pt}
    (h : spm c.𝒪.subtype ≫ M.up y = spm c.𝒪.subtype ≫ M.up y') : y = y' := by
  have := X.isProperProj
  have hf : ∀ y : M.A.Pt, (M.up y ≫ X.π) ≫ c.S.f = spm c.r := fun y => by
    calc (M.up y ≫ X.π) ≫ c.S.f = y.1 ≫ (M.b ≫ X.toXL₀.f) := by simp [ModelBaseChange₃.up, XL₀.f]
      _ = y.1 ≫ (M.A.f ≫ spm c.r) := by rw [M.sq.w]
      _ = spm c.r := by rw [← Category.assoc, y.2, Category.id_comp]
  have e0 : M.up y ≫ X.π = M.up y' ≫ X.π := IwahoriModel.IsogenyCorrespondence.AmbientCorrespondenceLifts.eq_gen c.toCy ((hf y).trans (hf y').symm)
    (by rw [← Category.assoc, h, Category.assoc])
  have e1 : M.up y = M.up y' := (_root_.UnitaryShimuraModels.ReductionValuativeLifting.existsUnique_valuative_lift c.𝒪 X.π (spm c.𝒪.subtype ≫ M.up y') (M.up y' ≫ X.π)
    (by simp)).unique ⟨e0, h⟩ ⟨rfl, rfl⟩
  exact Subtype.ext (M.sq.hom_ext e1 (y.2.trans y'.2.symm))

theorem lift_leg {S : Set (c.ι × ℕ)} {X : FlagLevelScheme c S} (M : ModelBaseChange₃ c.toCy X.toXL₀.f) {C : SmallScheme₄} (γa γo : C ⟶ X.C)
    [IsProper γa] (B : NearbyCycles.IntegralModel₂ c.𝒪 c.Ω) (Γa Γo : B.M ⟶ M.A.M) (oa : Γa ≫ M.A.f = B.f) (oo : Γo ≫ M.A.f = B.f)
    (b : B.M ⟶ C) (hb : IsPullback b Γa γa M.b) (wo : b ≫ γo = Γo ≫ M.b) (y : M.A.Pt) :
    ∃ e : {w : B.Pt // w.map Γa oa = y} ≃ {t : Sp c.Ω ⟶ C // t ≫ γa = spm c.𝒪.subtype ≫ M.up y},
      ∀ w (y' : M.A.Pt), w.1.map Γo oo = y' ↔ (e w).1 ≫ γo = spm c.𝒪.subtype ≫ M.up y' := by
  have hz : ∀ w : {w : B.Pt // w.map Γa oa = y}, (w.1.1 ≫ b) ≫ γa = y.1 ≫ M.b := fun w => by
    rw [Category.assoc, hb.w, ← Category.assoc]
    rw [show w.1.1 ≫ Γa = y.1 from congrArg Subtype.val w.2]
  let F : {w : B.Pt // w.map Γa oa = y} → {t : Sp c.Ω ⟶ C // t ≫ γa = spm c.𝒪.subtype ≫ M.up y} :=
    fun w => ⟨spm c.𝒪.subtype ≫ w.1.1 ≫ b, by rw [Category.assoc, hz w]⟩
  have inj : Function.Injective F := fun w w' h => Subtype.ext (Subtype.ext (hb.hom_ext
    ((_root_.UnitaryShimuraModels.ReductionValuativeLifting.existsUnique_valuative_lift c.𝒪 γa (F w).1 (y.1 ≫ M.b) (F w).2).unique ⟨hz w, rfl⟩
      ⟨hz w', (congrArg Subtype.val h).symm⟩)
    ((congrArg Subtype.val w.2).trans (congrArg Subtype.val w'.2).symm)))
  have surj : Function.Surjective F := fun u => by
    obtain ⟨y₀, ⟨h₁, h₂⟩, -⟩ := _root_.UnitaryShimuraModels.ReductionValuativeLifting.existsUnique_valuative_lift c.𝒪 γa u.1 (y.1 ≫ M.b) u.2
    let w : B.Pt := ⟨hb.lift y₀ y.1 h₁, by rw [← oa, hb.lift_snd_assoc, y.2]⟩
    exact ⟨⟨w, Subtype.ext (hb.lift_snd _ _ h₁)⟩, Subtype.ext (by simp [F, w, h₂])⟩
  refine ⟨Equiv.ofBijective F ⟨inj, surj⟩, fun w y' => ⟨fun h => ?_, fun h => ?_⟩⟩
  · change (spm c.𝒪.subtype ≫ w.1.1 ≫ b) ≫ γo = _
    rw [← h]
    simp [ModelBaseChange₃.up, NearbyCycles.IntegralModel₂.Pt.map, wo]
  · change (spm c.𝒪.subtype ≫ w.1.1 ≫ b) ≫ γo = _ at h
    apply pt_gen M
    rw [show M.up (w.1.map Γo oo) = w.1.1 ≫ b ≫ γo by simp [ModelBaseChange₃.up, NearbyCycles.IntegralModel₂.Pt.map, wo]]
    simpa using h

end GenericPointLegLift
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf)
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
variable [Rank]

theorem cntM_of (_h : ModuliProblemHypotheses) (hm : ModelSchemeHypotheses) (_hh : LocalHeckeResults) (h1 : GeometricCorrespondencePointCount) (_h2 : PtS) : IntegralCorrespondencePointCount := by
  intro c R S X a j hj g γ M Γ pt hS hj1 hg hB hpt p
  obtain ⟨b, hb₂, hb₁⟩ := hB
  have hs : Function.Injective c.sΩ := Subtype.val_injective.comp c.rinj
  set q : LocalGL₃ (c.v a) → InfiniteLevelPoint c.D (c.sΩ.comp c.s₀) := fun u => R.tpt (R.mv p a u) with hqdef
  set z : LocalGL₃ (c.v a) → (Sp c.Ω ⟶ X.C) := fun u => spm c.𝒪.subtype ≫ M.up (pt (R.mv p a u)) with hzdef
  have hp1 : R.mv p a 1 = p := by simp [GoodReductionInfiniteLevelPoints.mv, R.act_one]
  have hq : ∀ u, Rel ((c.lw a).inc u) (q 1) (q u) := fun u => by
    have := R.rel p (Pi.mulSingle a u)
    rw [c.inc_one] at this
    show Rel _ (R.tpt (R.mv p a 1)) (R.tpt (R.mv p a u))
    rw [hp1]; exact this
  have hz : ∀ u, X.toXL₀.IsLevelPointOf c.sΩ (z u) (q u) := fun u => (hpt (R.mv p a u)).2
  obtain ⟨⟨e₁, he₁⟩, ⟨e₂, he₂⟩⟩ := h1 c S X a j hj g γ c.Ω c.sΩ q z hS hj1 hg hs hq hz
  have hz1 : z 1 = spm c.𝒪.subtype ≫ M.up (pt p) := by simp only [hzdef, hp1]
  have := γ.pr₁
  have := γ.pr₂
  obtain ⟨f₂, hf₂⟩ := GenericPointLegLift.lift_leg M γ.c₂ γ.c₁ Γ.C Γ.c₂ Γ.c₁ Γ.o₂ Γ.o₁ b hb₂ hb₁.w (pt p)
  obtain ⟨f₁, hf₁⟩ := GenericPointLegLift.lift_leg M γ.c₁ γ.c₂ Γ.C Γ.c₁ Γ.c₂ Γ.o₁ Γ.o₂ b hb₁ hb₂.w (pt p)
  let g₂ : {t : Sp c.Ω ⟶ γ.C // t ≫ γ.c₂ = spm c.𝒪.subtype ≫ M.up (pt p)} ≃ {t : Sp c.Ω ⟶ γ.C // t ≫ γ.c₂ = z 1} :=
    Equiv.subtypeEquivRight fun t => by rw [hz1]
  let g₁ : {t : Sp c.Ω ⟶ γ.C // t ≫ γ.c₁ = spm c.𝒪.subtype ≫ M.up (pt p)} ≃ {t : Sp c.Ω ⟶ γ.C // t ≫ γ.c₁ = z 1} :=
    Equiv.subtypeEquivRight fun t => by rw [hz1]
  let E₂ := f₂.trans (g₂.trans e₁)
  let E₁ := f₁.trans (g₁.trans e₂)
  have P₂ : ∀ w, w.1.map Γ.c₁ Γ.o₁ = pt (R.mv p a (E₂ w).1.out) := fun w => (hf₂ w _).2 (he₁ (g₂ (f₂ w)))
  have P₁ : ∀ w, w.1.map Γ.c₂ Γ.o₂ = pt (R.mv p a (E₁ w).1.out) := fun w => (hf₁ w _).2 (he₂ (g₁ (f₁ w)))
  have ptOut : ∀ u : LocalGL₃ (c.v a), pt (R.mv p a ((u : LocalGL₃ (c.v a) ⧸ c.lv S a).out)) = pt (R.mv p a u) :=
    fun u => GenericPointLegLift.pt_gen M (LevelSubgroupCosets.z_out hm X hS hs hm.grpM q z hq hz u)
  refine ⟨?_, ?_, fun y' => ⟨?_, ?_⟩⟩
  · simp only [NearbyCycles.ModelCorrespondence.hk, Finsupp.linearCombination_single, one_smul, doubleCosetOperator₄, one_mul]
    rw [← finsum_set_coe_eq_finsum_mem, ← finsum_comp_equiv E₂]
    exact finsum_congr fun w => by rw [P₂ w]
  · simp only [NearbyCycles.ModelCorrespondence.kh, Finsupp.linearCombination_single, one_smul, doubleCosetOperator₄, one_mul]
    rw [← finsum_set_coe_eq_finsum_mem, ← finsum_comp_equiv E₁]
    exact finsum_congr fun w => by rw [P₁ w]
  · rintro ⟨w, hw₁, hw₂⟩
    obtain ⟨⟨k, hk⟩, hkC⟩ := (E₂ ⟨w, hw₂⟩).2
    refine ⟨k, hk, ?_⟩
    rw [← hw₁, P₂ ⟨w, hw₂⟩, ← hkC]
    exact ptOut (k * g)
  · rintro ⟨k, hk, rfl⟩
    let C : MulAction.orbit (c.lv S a) (g : LocalGL₃ (c.v a) ⧸ c.lv S a) := ⟨((k * g : LocalGL₃ (c.v a)) : LocalGL₃ (c.v a) ⧸ c.lv S a), ⟨⟨k, hk⟩, rfl⟩⟩
    refine ⟨(E₂.symm C).1, ?_, (E₂.symm C).2⟩
    rw [P₂ (E₂.symm C), Equiv.apply_symm_apply]
    exact ptOut (k * g)

end UnitaryVanishing
end
end

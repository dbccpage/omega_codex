import Gln.Reciprocity.RegularWeight.Families.Patching.IndicatorOperators
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality EichlerShimuraIwahori.IwahoriHeckeStatements ChangeOfWeight ChangeOfWeight.IwahoriHeckeAction

noncomputable section
namespace NearbyCycles
namespace IwahoriIndicatorIdentity

def HeckeGroupFormula {A Δ Tp Γ Y : Type} [CommRing A] [Monoid Δ] [One Tp] [Group Γ] [MulAction Γ Y] {U : Ultrafilter ℕ}
    {R : ℕ → Type} [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (𝔇 : PatchedFunctor A Δ Tp U)
    {𝒢 : Type} [Group 𝒢] (gI : 𝒢 ≃* 𝔇.Gp) (P : HeckeMonoidDatum Γ 𝒢 Tp) (e : P.Δ ≃* Δ)
    (ε : ∀ n (a : FiniteCoefficientModule A Δ) j, (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a))).X j ≃+ (𝔇.D n a).X j) : Prop :=
  ∀ n a b ψ h hf j (v : (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a))).X j) y x,
      (show IndS P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom b) from ((ε n b j).symm (𝔇.hk n a b ψ h hf j (ε n a j v))).1 y).1 x =
        ∑ᶠ c : 𝒢 ⧸ P.K, fm (𝒳.F n) (ψ (gI c.out)) ((show IndS P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a) from v.1 y).1 (x * c.out))

open Classical in
theorem kap_one {𝒢 : Type} [Group 𝒢] {Γ Tp : Type} [Group Γ] (P : HeckeMonoidDatum Γ 𝒢 Tp) {A : Type} [CommRing A] (m : ℕ)
    {Pl : Type} {K : Pl → Type} [∀ v, Field (K v)] {L : ∀ v, DiscretelyValuedFieldData (K v)} {ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)}
    (hKi : ∀ g, g ∈ P.K ↔ ∀ w, ω g w ∈ iwahoriSubgroup (L w) m) (v : Pl) (g : 𝒢) :
    singlePlaceKernel m K L ω v (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup (L v) m) 1) g = if g ∈ P.K then 1 else 0 := by
  by_cases hg : g ∈ P.K
  · have h1 := (hKi g).1 hg
    rw [if_pos hg]
    unfold singlePlaceKernel
    rw [if_pos (fun w _ => h1 w)]
    unfold doubleCosetIndicator₃
    rw [if_pos ⟨ω g v, h1 v, 1, (iwahoriSubgroup (L v) m).one_mem, by group⟩]
  · rw [if_neg hg]
    unfold singlePlaceKernel
    split_ifs with h1
    · unfold doubleCosetIndicator₃
      split_ifs with h2
      · exfalso
        obtain ⟨a, ha, b, hb, hab⟩ := h2
        apply hg
        rw [hKi]
        intro w
        by_cases hw : w = v
        · subst hw; rw [hab, mul_one]; exact (iwahoriSubgroup (L w) m).mul_mem ha hb
        · exact h1 w hw
      · rfl
    · rfl

theorem GB_iwahori_one {m : ℕ} {Pl : Type} {K : Pl → Type} [∀ v, Field (K v)] {L : ∀ v, DiscretelyValuedFieldData (K v)} {A : Type} [CommRing A]
    (v : Pl) : IsIwahoriBiinvariantKernel (A := A) m K L (doubleCosetIndicator₃ (iwahoriSubgroup (L v) m) 1) := by
  classical
  refine ⟨fun a ha b hb x => ?_, {1}, fun x hx => ?_⟩
  · unfold doubleCosetIndicator₃
    congr 1
    apply propext
    constructor
    · rintro ⟨a', ha', b', hb', e⟩
      exact ⟨a⁻¹ * a', (iwahoriSubgroup (L v) m).mul_mem ((iwahoriSubgroup (L v) m).inv_mem ha) ha', b' * b⁻¹,
        (iwahoriSubgroup (L v) m).mul_mem hb' ((iwahoriSubgroup (L v) m).inv_mem hb), by
        rw [show x = a⁻¹ * (a * x * b) * b⁻¹ by group, e]; group⟩
    · rintro ⟨a', ha', b', hb', e⟩
      exact ⟨a * a', (iwahoriSubgroup (L v) m).mul_mem ha ha', b' * b, (iwahoriSubgroup (L v) m).mul_mem hb' hb, by rw [e]; group⟩
  · unfold doubleCosetIndicator₃ at hx
    split_ifs at hx with h
    · obtain ⟨a, ha, b, hb, e⟩ := h
      exact ⟨1, Finset.mem_singleton_self 1, a, ha, b, hb, e⟩
    · exact absurd rfl hx


section
variable {A Δ Tp Γ Y : Type} [CommRing A] [Monoid Δ] [One Tp] [Group Γ] [MulAction Γ Y] {U : Ultrafilter ℕ}
  {R : ℕ → Type} [∀ n, CommRing (R n)] {𝒳 : PrimeToPFunctor A Γ U R} {𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y} {𝔇 : PatchedFunctor A Δ Tp U}
  {𝒢 : Type} [Group 𝒢] {gI : 𝒢 ≃* 𝔇.Gp} {V : ProfiniteCoefficientModule A Δ} {Mi : Submonoid 𝒢} {ac : Mi →* Module.End A V.X}
  (hac : ∀ (g : Mi) i, ∀ x ∈ V.F i, ac g x ∈ V.F i) {P : HeckeMonoidDatum Γ 𝒢 Tp} {e : P.Δ ≃* Δ}
  {ε : ∀ n (a : FiniteCoefficientModule A Δ) j, (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a))).X j ≃+ (𝔇.D n a).X j}
  {m : ℕ} {Pl : Type} [DecidableEq Pl] {K : Pl → Type} [∀ v, Field (K v)] {L : ∀ v, DiscretelyValuedFieldData (K v)}
  {ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)}

theorem functorMap_zero (n : ℕ) (M : Type) [AddCommGroup M] [Module A M] (w) : fm (𝒳.F n) (0 : M →ₗ[A] M) w = 0 := by
  have h := 𝒳.smul n M 0 w
  rw [zero_smul, map_zero, zero_smul] at h
  exact h

theorem finiteHecke_iwahoriIndicator (hs : StandingHypotheses₂ 𝔇 gI V Mi ac P e m K L ω) (hG : HeckeGroupFormula 𝒳 𝒜 ℬ 𝔇 gI P e ε) (v : Pl) (i n j : ℕ)
    (w : (𝔇.D n (Pk.finiteQuotientModule V (FiltrationOpenSubmodule V i))).X j) :
    hkF 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) (singlePlaceKernel m K L ω v (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup (L v) m) 1))
      (singlePlaceShiftElement m K L ω v ^ 0) n j w = w := by
  classical
  have ok := okK_of_iwahoriBiinvariantKernel 𝔇 hac hs (GB_iwahori_one (A := A) v) 0 i
  unfold hkF
  rw [dif_pos ok]
  have key : ∀ u, (ε n (Pk.finiteQuotientModule V (FiltrationOpenSubmodule V i)) j).symm (𝔇.hk n _ _ _ ok.1 ok.2 j (ε n (Pk.finiteQuotientModule V (FiltrationOpenSubmodule V i)) j u)) = u := by
    intro u
    refine Subtype.ext (funext fun y => Subtype.ext (funext fun x => ?_))
    refine (hG n _ _ _ ok.1 ok.2 j u y x).trans ?_
    have hone : ∀ c : 𝒢 ⧸ P.K, c.out ∈ P.K ↔ c = QuotientGroup.mk 1 := fun c => by
      conv_rhs => rw [← QuotientGroup.out_eq' c]
      rw [QuotientGroup.eq, mul_one, inv_mem_iff]
    rw [finsum_eq_single _ (QuotientGroup.mk 1 : 𝒢 ⧸ P.K) (fun c hc => ?_)]
    · have hkK := (hone (QuotientGroup.mk 1 : 𝒢 ⧸ P.K)).2 rfl
      have hψ : quotientHeckeKernel 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) (singlePlaceKernel m K L ω v (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup (L v) m) 1))
          (singlePlaceShiftElement m K L ω v ^ 0) (gI (QuotientGroup.mk 1 : 𝒢 ⧸ P.K).out) =
          (restrictFiniteModule₂ e.toMonoidHom (Pk.finiteQuotientModule V (FiltrationOpenSubmodule V i))).act ⟨_, P.le _ hkK⟩ := by
        unfold quotientHeckeKernel
        split_ifs with h
        · rw [show singlePlaceKernel m K L ω v (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup (L v) m) 1) (gI.symm (gI (QuotientGroup.mk 1 : 𝒢 ⧸ P.K).out)) = 1
            from by rw [MulEquiv.symm_apply_apply, kap_one P m hs.hKi, if_pos hkK], one_smul]
          refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
          show Submodule.Quotient.mk (ac ⟨_, h⟩ z) = Submodule.Quotient.mk (V.act (e ⟨_, P.le _ hkK⟩) z)
          rw [hs.action_eq_on_level ⟨_, P.le _ hkK⟩ ⟨_, h⟩ hkK (by simp)]
        · exact absurd (by rw [pow_zero, one_mul, MulEquiv.symm_apply_apply]; exact hs.hKM _ hkK) h
      rw [hψ]
      exact (u.1 y).2 _ hkK x
    · have hc' : c.out ∉ P.K := fun h => hc ((hone c).1 h)
      have hψ : quotientHeckeKernel 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) (singlePlaceKernel m K L ω v (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup (L v) m) 1))
          (singlePlaceShiftElement m K L ω v ^ 0) (gI c.out) = 0 := by
        unfold quotientHeckeKernel
        split_ifs with h
        · rw [show singlePlaceKernel m K L ω v (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup (L v) m) 1) (gI.symm (gI c.out)) = 0
            from by rw [MulEquiv.symm_apply_apply, kap_one P m hs.hKi, if_neg hc'], zero_smul]
        · rfl
      rw [hψ]
      exact functorMap_zero n _ _
  have h2 := congrArg (ε n (Pk.finiteQuotientModule V (FiltrationOpenSubmodule V i)) j) (key ((ε n _ j).symm w))
  rwa [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] at h2

theorem hkU_id {W : Pk.OpenStableSubmodule V} (hW : IsStableOpenSubmodule V Mi ac W) (κ : 𝒢 → A) (zk : 𝒢) (j : ℕ)
    (h : ∀ n w, hkF 𝔇 gI V Mi ac hW κ zk n j w = w) (y : Pk.PlainCohomologyUltraproduct 𝔇 (Pk.finiteQuotientModule V W) j) :
    hkU 𝔇 gI V Mi ac hW κ zk j y = y :=
  ultraproductAddHom_id U _ (fun n x => AdditiveChainMap₂.cohomologyMap_id₂ _ j (fun w => h n w) x) y

theorem limitHecke_iwahoriIndicator (hs : StandingHypotheses₂ 𝔇 gI V Mi ac P e m K L ω) (hG : HeckeGroupFormula 𝒳 𝒜 ℬ 𝔇 gI P e ε) (v : Pl) (j : ℕ)
    (x : Pk.PlainCohomologyLimit 𝔇 V j) :
    hkL 𝔇 gI V Mi ac hac (singlePlaceKernel m K L ω v (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup (L v) m) 1)) (singlePlaceShiftElement m K L ω v ^ 0) j x = x := by
  unfold hkL
  rw [dif_pos (fun i => okK_of_iwahoriBiinvariantKernel 𝔇 hac hs (GB_iwahori_one (A := A) v) 0 i)]
  refine Subtype.ext (funext fun W => ?_)
  show Pk.plainUltraproductMap 𝔇 (Pk.qHom V (le_idx V W)) j (hkU 𝔇 gI V Mi ac _ _ _ j (x.1 (FiltrationOpenSubmodule V (idx V W)))) = x.1 W
  rw [hkU_id _ _ _ j (fun n w => finiteHecke_iwahoriIndicator hac hs hG v _ n j w)]
  exact x.2 _ _ _

end

end IwahoriIndicatorIdentity

open IwahoriIndicatorIdentity in
theorem iwahoriIndicatorIdentity_holds : IwahoriIndicatorIdentity₂ := by
  intro A Δ Tp Γ Y _ _ _ _ _ U p R _ 𝒳 𝒜 ℬ 𝔇 𝒢 _ gI V Mi ac hac j P e φ ε m Pl _ K _ L ω _ hs hG v y
  induction y using LocalizedModule.induction_on with
  | h x t =>
    unfold hkM
    rw [awayLocalizedAddHom_mk, limitHecke_iwahoriIndicator hac hs hG v j x]

end NearbyCycles
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality EichlerShimuraIwahori.IwahoriHeckeStatements ChangeOfWeight ChangeOfWeight.IwahoriHeckeAction

set_option linter.unusedSectionVars false

noncomputable section
namespace NearbyCycles
namespace DoubleCosetHeckeAction

theorem GB_iwahori_indicator {m : ℕ} {Pl : Type} {K : Pl → Type} [∀ v, Field (K v)] {L : ∀ v, DiscretelyValuedFieldData (K v)} {A : Type} [CommRing A]
    (v : Pl) (g : GL (Fin m) (K v)) : IsIwahoriBiinvariantKernel (A := A) m K L (doubleCosetIndicator₃ (iwahoriSubgroup (L v) m) g) := by
  classical
  refine ⟨fun a ha b hb x => ?_, {g}, fun x hx => ?_⟩
  · unfold doubleCosetIndicator₃
    congr 1
    apply propext
    constructor
    · rintro ⟨a', ha', b', hb', e⟩
      exact ⟨a⁻¹ * a', (iwahoriSubgroup (L v) m).mul_mem ((iwahoriSubgroup (L v) m).inv_mem ha) ha', b' * b⁻¹,
        (iwahoriSubgroup (L v) m).mul_mem hb' ((iwahoriSubgroup (L v) m).inv_mem hb), by
        rw [show x = a⁻¹ * (a * x * b) * b⁻¹ by group, e]; group⟩
    · rintro ⟨a', ha', b', hb', e⟩
      exact ⟨a * a', (iwahoriSubgroup (L v) m).mul_mem ha ha', b' * b, (iwahoriSubgroup (L v) m).mul_mem hb' hb, by rw [e]; group⟩
  · unfold doubleCosetIndicator₃ at hx
    split_ifs at hx with h
    · obtain ⟨a, ha, b, hb, e⟩ := h
      exact ⟨g, Finset.mem_singleton_self g, a, ha, b, hb, e⟩
    · exact absurd rfl hx

def MemHeckeDoubleCoset {Γ 𝒢 Tp : Type} [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 Tp) (t : Tp) (g : 𝒢) : Prop :=
  ∃ a ∈ P.K, ∃ b ∈ P.K, g = a * (P.t t : 𝒢) * b

theorem memHeckeDoubleCoset_mul {Γ 𝒢 Tp : Type} [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 Tp) (t : Tp) {a b : 𝒢} (ha : a ∈ P.K)
    (hb : b ∈ P.K) (g : 𝒢) : MemHeckeDoubleCoset P t (a * g * b) ↔ MemHeckeDoubleCoset P t g := by
  constructor
  · rintro ⟨a', ha', b', hb', e⟩
    exact ⟨a⁻¹ * a', P.K.mul_mem (P.K.inv_mem ha) ha', b' * b⁻¹, P.K.mul_mem hb' (P.K.inv_mem hb), by
      rw [show g = a⁻¹ * (a * g * b) * b⁻¹ by group, e]; group⟩
  · rintro ⟨a', ha', b', hb', e⟩
    exact ⟨a * a', P.K.mul_mem ha ha', b' * b, P.K.mul_mem hb' hb, by rw [e]; group⟩

theorem auxElement_mem {Γ 𝒢 Tp : Type} [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 Tp) (t : Tp) {g : 𝒢} (h : MemHeckeDoubleCoset P t g) : g ∈ P.Δ := by
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  exact P.Δ.mul_mem (P.Δ.mul_mem (P.le a ha) (P.t t).2) (P.le b hb)

open Classical in
theorem kap_lam {𝒢 : Type} [Group 𝒢] {Γ Tp : Type} [Group Γ] (P : HeckeMonoidDatum Γ 𝒢 Tp) {A : Type} [CommRing A] (m : ℕ)
    {Pl : Type} [DecidableEq Pl] {K : Pl → Type} [∀ v, Field (K v)] {L : ∀ v, DiscretelyValuedFieldData (K v)}
    {ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)}
    (hKi : ∀ g, g ∈ P.K ↔ ∀ w, ω g w ∈ iwahoriSubgroup (L w) m) (v : Pl) (k : ℕ) (t : Tp)
    (ht : ω (P.t t) = Pi.mulSingle v (uniformizerCocharacter (L v) m k)) (g : 𝒢) :
    singlePlaceKernel m K L ω v (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup (L v) m) (uniformizerCocharacter (L v) m k)) g = if MemHeckeDoubleCoset P t g then 1 else 0 := by
  by_cases hg : MemHeckeDoubleCoset P t g
  · rw [if_pos hg]
    obtain ⟨a, ha, b, hb, rfl⟩ := hg
    have ha' := (hKi a).1 ha
    have hb' := (hKi b).1 hb
    have hw : ∀ w, ω (a * (P.t t : 𝒢) * b) w = ω a w * (Pi.mulSingle v (uniformizerCocharacter (L v) m k) : ∀ u, GL (Fin m) (K u)) w * ω b w := fun w => by
      rw [map_mul, map_mul, ht, Pi.mul_apply, Pi.mul_apply]
    unfold singlePlaceKernel
    rw [if_pos (fun w hwv => by
      rw [hw, Pi.mulSingle_eq_of_ne hwv, mul_one]; exact (iwahoriSubgroup (L w) m).mul_mem (ha' w) (hb' w))]
    unfold doubleCosetIndicator₃
    rw [if_pos ⟨ω a v, ha' v, ω b v, hb' v, by rw [hw, Pi.mulSingle_eq_same]⟩]
  · rw [if_neg hg]
    unfold singlePlaceKernel
    split_ifs with h1
    · unfold doubleCosetIndicator₃
      split_ifs with h2
      · exfalso
        obtain ⟨a', ha', b', hb', hab⟩ := h2
        apply hg
        refine ⟨ω.symm (Function.update (ω g) v a'), ?_, ω.symm (Pi.mulSingle v b'), ?_, ?_⟩
        · rw [hKi]
          intro w
          rw [MulEquiv.apply_symm_apply]
          by_cases hw : w = v
          · subst hw; rw [Function.update_self]; exact ha'
          · rw [Function.update_of_ne hw]; exact h1 w hw
        · rw [hKi]
          intro w
          rw [MulEquiv.apply_symm_apply]
          by_cases hw : w = v
          · subst hw; rw [Pi.mulSingle_eq_same]; exact hb'
          · rw [Pi.mulSingle_eq_of_ne hw]; exact (iwahoriSubgroup (L w) m).one_mem
        · apply ω.injective
          rw [map_mul, map_mul, ht, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
          funext w
          rw [Pi.mul_apply, Pi.mul_apply]
          by_cases hw : w = v
          · subst hw; rw [Function.update_self, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same, hab]
          · rw [Function.update_of_ne hw, Pi.mulSingle_eq_of_ne hw, Pi.mulSingle_eq_of_ne hw, mul_one, mul_one]
      · rfl
    · rfl

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} {𝔇 : PatchedFunctor A Δ Tp U}
  {𝒢 Γ : Type} [Group 𝒢] [Group Γ] {gI : 𝒢 ≃* 𝔇.Gp} {V : ProfiniteCoefficientModule A Δ} {Mi : Submonoid 𝒢} {ac : Mi →* Module.End A V.X}
  {P : HeckeMonoidDatum Γ 𝒢 Tp} {e : P.Δ ≃* Δ}
  {m : ℕ} {Pl : Type} [DecidableEq Pl] {K : Pl → Type} [∀ v, Field (K v)] {L : ∀ v, DiscretelyValuedFieldData (K v)}
  {ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)}

variable (gI P e) in
open Classical in
def psU (W : Pk.OpenStableSubmodule V) (t : Tp) : 𝔇.Gp → Module.End A (Pk.finiteQuotientModule V W).X := fun y =>
  if h : MemHeckeDoubleCoset P t (gI.symm y) then (Pk.finiteQuotientModule V W).act (e ⟨_, auxElement_mem P t h⟩) else 0

theorem mem_level_of_class_eq_one (hs : StandingHypotheses₂ 𝔇 gI V Mi ac P e m K L ω) (k : Δ) (hk : 𝔇.cls k = 1) :
    ((e.symm k : P.Δ) : 𝒢) ∈ P.K ∧ 𝔇.emb k = gI (e.symm k) := by
  have e1 : 𝔇.emb k = gI (e.symm k) := by rw [← hs.g1, e.apply_symm_apply]
  exact ⟨(hs.g2 _).1 (e1 ▸ 𝔇.iwahori_emb_mem k hk), e1⟩

theorem classKernel_equivariant (hs : StandingHypotheses₂ 𝔇 gI V Mi ac P e m K L ω) (W : Pk.OpenStableSubmodule V) (t : Tp) :
    ∀ k k' g, 𝔇.cls k = 1 → 𝔇.cls k' = 1 → psU gI P e W t (𝔇.emb k * g * 𝔇.emb k') =
      ((Pk.finiteQuotientModule V W).act k).comp ((psU gI P e W t g).comp ((Pk.finiteQuotientModule V W).act k')) := by
  intro k k' g hk hk'
  obtain ⟨hδ, e1⟩ := mem_level_of_class_eq_one hs k hk
  obtain ⟨hδ', e2⟩ := mem_level_of_class_eq_one hs k' hk'
  have hsy : gI.symm (gI (e.symm k) * g * gI (e.symm k')) = (e.symm k : 𝒢) * gI.symm g * (e.symm k' : 𝒢) := by
    simp [map_mul]
  unfold psU
  rw [e1, e2]
  by_cases hS : MemHeckeDoubleCoset P t (gI.symm g)
  · have hS' : MemHeckeDoubleCoset P t (gI.symm (gI (e.symm k) * g * gI (e.symm k'))) := by rw [hsy]; exact (memHeckeDoubleCoset_mul P t hδ hδ' _).2 hS
    rw [dif_pos hS', dif_pos hS]
    have hm : (⟨_, auxElement_mem P t hS'⟩ : P.Δ) = e.symm k * ⟨_, auxElement_mem P t hS⟩ * e.symm k' := Subtype.ext hsy
    rw [hm, map_mul e, map_mul e, e.apply_symm_apply, e.apply_symm_apply, map_mul, map_mul]
    rfl
  · have hS' : ¬ MemHeckeDoubleCoset P t (gI.symm (gI (e.symm k) * g * gI (e.symm k'))) := by
      rw [hsy]; exact mt (memHeckeDoubleCoset_mul P t hδ hδ' _).1 hS
    rw [dif_neg hS', dif_neg hS, LinearMap.zero_comp, LinearMap.comp_zero]


theorem hkU_sc {W : Pk.OpenStableSubmodule V} (hW : IsStableOpenSubmodule V Mi ac W) (κ : 𝒢 → A) (z : 𝒢) (c : ∀ n, 𝔇.H n) (j : ℕ)
    (h : ∀ n w, hkF 𝔇 gI V Mi ac hW κ z n j w = c n • w) (y : Pk.PlainCohomologyUltraproduct 𝔇 (Pk.finiteQuotientModule V W) j) :
    hkU 𝔇 gI V Mi ac hW κ z j y = c • y := by
  induction y using Submodule.Quotient.induction_on with
  | H y =>
    unfold hkU
    rw [ultraproductAddHom_mk, ← Submodule.Quotient.mk_smul]
    refine congrArg Submodule.Quotient.mk (funext fun n => ?_)
    show (hkC 𝔇 gI V Mi ac hW κ z n).hm j (y n) = c n • y n
    induction y n using Submodule.Quotient.induction_on with
    | H w =>
      rw [AdditiveChainMap₂.cohomologyMap_mk₃, ← Submodule.Quotient.mk_smul]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (h n w.1))

theorem torusOperator_smul_mk (p : ℕ) (j : ℕ) (t : Tp) (x : Pk.PlainCohomologyLimit 𝔇 V j) (s : Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) :
    𝔇.utT p t • (LocalizedModule.mk x s : LocalizedLimitCohomology p 𝔇 V j) = LocalizedModule.mk ((fun n => 𝔇.ut n t) • x) s := by
  rw [show 𝔇.utT p t = algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) (fun n => 𝔇.ut n t) from rfl, algebraMap_smul,
    LocalizedModule.smul'_mk]

variable (hcls : ∀ (δ : P.Δ) t, 𝔇.cls (e δ) = t ↔ ∃ k ∈ P.K, ∃ k' ∈ P.K, (δ : 𝒢) = k * P.t t * k')
include hcls

theorem classKernel_emb (hs : StandingHypotheses₂ 𝔇 gI V Mi ac P e m K L ω) (W : Pk.OpenStableSubmodule V) (t : Tp) (δ : Δ) (hδ : 𝔇.cls δ = t) :
    psU gI P e W t (𝔇.emb δ) = (Pk.finiteQuotientModule V W).act δ := by
  rw [← e.apply_symm_apply δ] at hδ ⊢
  have hS : MemHeckeDoubleCoset P t (e.symm δ : 𝒢) := (hcls _ t).1 hδ
  unfold psU
  rw [hs.g1, dif_pos (by rw [MulEquiv.symm_apply_apply]; exact hS)]
  congr 2
  exact Subtype.ext (by simp)

theorem classKernel_eq_zero (hs : StandingHypotheses₂ 𝔇 gI V Mi ac P e m K L ω) (W : Pk.OpenStableSubmodule V) (t : Tp) (g : 𝔇.Gp)
    (h : ∀ δ, 𝔇.cls δ = t → 𝔇.emb δ ≠ g) : psU gI P e W t g = 0 := by
  unfold psU
  rw [dif_neg]
  intro hS
  apply h (e ⟨_, auxElement_mem P t hS⟩) ((hcls _ t).2 hS)
  rw [hs.g1]
  simp

theorem finite_support_classKernel (hs : StandingHypotheses₂ 𝔇 gI V Mi ac P e m K L ω) (W : Pk.OpenStableSubmodule V) (v : Pl) (k : ℕ) (t : Tp)
    (ht : ω (P.t t) = Pi.mulSingle v (uniformizerCocharacter (L v) m k)) :
    {x : 𝔇.Gp ⧸ 𝔇.IwG | psU gI P e W t x.out ≠ 0}.Finite := by
  classical
  have hW : IsStableOpenSubmodule V ⊤ (1 : (⊤ : Submonoid 𝒢) →* Module.End A V.X) W := fun g x hx => hx
  have hb := GB_iwahori_indicator (A := A) (L := L) v (uniformizerCocharacter (L v) m k)
  refine (kernelEndomorphism_support_finite 𝔇 gI V ⊤ 1 P m K L ω v hs.g2 hs.hKi hs.hD _ hb.2.choose hb.2.choose_spec hW 1).subset ?_
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx ⊢
  intro h0
  apply hx
  have hS : MemHeckeDoubleCoset P t (gI.symm x.out) := by
    by_contra hn
    apply hx
    unfold psU
    rw [dif_neg hn]
  refine LinearMap.ext fun z => ?_
  have h1 := LinearMap.congr_fun h0 z
  unfold quotientHeckeKernel at h1
  rw [dif_pos (Submonoid.mem_top _), kap_lam P m hs.hKi v k t ht, if_pos hS, one_smul] at h1
  have hid : quotientActionEnd V ⊤ (1 : (⊤ : Submonoid 𝒢) →* Module.End A V.X) hW ⟨1 * gI.symm x.out, Submonoid.mem_top _⟩ =
      LinearMap.id := Submodule.linearMap_qext _ rfl
  rw [hid] at h1
  have hz : z = 0 := h1
  rw [hz, map_zero, LinearMap.zero_apply]

theorem indicatorKernel_eq (hs : StandingHypotheses₂ 𝔇 gI V Mi ac P e m K L ω) {W : Pk.OpenStableSubmodule V} (hW : IsStableOpenSubmodule V Mi ac W) (v : Pl) (k : ℕ) (t : Tp)
    (ht : ω (P.t t) = Pi.mulSingle v (uniformizerCocharacter (L v) m k)) (nv : P.Δ → A)
    (hacn : ∀ (δ : P.Δ) (g : Mi), (δ : 𝒢) = g → ∀ x, ac g x = nv δ • V.act (e δ) x)
    (hnvc : ∀ δ δ' : P.Δ, 𝔇.cls (e δ) = 𝔇.cls (e δ') → nv δ = nv δ') (y : 𝔇.Gp) :
    quotientHeckeKernel 𝔇 gI V Mi ac hW (singlePlaceKernel m K L ω v (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup (L v) m) (uniformizerCocharacter (L v) m k))) (singlePlaceShiftElement m K L ω v ^ 0) y =
      nv (P.t t) • psU gI P e W t y := by
  classical
  have htM : (P.t t : 𝒢) ∈ Mi := by
    rw [hs.hMi]
    intro w
    rw [ht]
    by_cases hw : w = v
    · subst hw; rw [Pi.mulSingle_eq_same]; exact integral_lamD _ _ _
    · rw [Pi.mulSingle_eq_of_ne hw]; exact integral_one_matrix₂ _ _
  unfold quotientHeckeKernel psU
  by_cases hS : MemHeckeDoubleCoset P t (gI.symm y)
  · have hM : singlePlaceShiftElement m K L ω v ^ 0 * gI.symm y ∈ Mi := by
      rw [pow_zero, one_mul]
      obtain ⟨a, ha, b, hb, hg⟩ := hS
      rw [hg]
      exact Mi.mul_mem (Mi.mul_mem (hs.hKM a ha) htM) (hs.hKM b hb)
    rw [dif_pos hM, dif_pos hS, kap_lam P m hs.hKi v k t ht, if_pos hS, one_smul]
    refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
    show (Submodule.Quotient.mk (ac ⟨_, hM⟩ z) : V.X ⧸ W.1) =
      nv (P.t t) • (Submodule.Quotient.mk (V.act (e ⟨_, auxElement_mem P t hS⟩) z) : V.X ⧸ W.1)
    have h1 : 𝔇.cls (e (P.t t)) = t := (hcls _ t).2 ⟨1, P.K.one_mem, 1, P.K.one_mem, by simp⟩
    rw [hacn ⟨_, auxElement_mem P t hS⟩ ⟨_, hM⟩ (by simp), hnvc _ (P.t t) (by rw [h1]; exact (hcls _ t).2 hS),
      Submodule.Quotient.mk_smul]
  · rw [dif_neg hS, smul_zero]
    split_ifs
    · rw [kap_lam P m hs.hKi v k t ht, if_neg hS, zero_smul]
    · rfl

theorem finiteHecke_torusOperator (hac : ∀ (g : Mi) i, ∀ x ∈ V.F i, ac g x ∈ V.F i) (hs : StandingHypotheses₂ 𝔇 gI V Mi ac P e m K L ω) (v : Pl)
    (k : ℕ) (t : Tp) (ht : ω (P.t t) = Pi.mulSingle v (uniformizerCocharacter (L v) m k)) (nv : P.Δ → A)
    (hacn : ∀ (δ : P.Δ) (g : Mi), (δ : 𝒢) = g → ∀ x, ac g x = nv δ • V.act (e δ) x)
    (hnvc : ∀ δ δ' : P.Δ, 𝔇.cls (e δ) = 𝔇.cls (e δ') → nv δ = nv δ') (i n j : ℕ)
    (w : (𝔇.D n (Pk.finiteQuotientModule V (FiltrationOpenSubmodule V i))).X j) :
    hkF 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) (singlePlaceKernel m K L ω v (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup (L v) m) (uniformizerCocharacter (L v) m k)))
      (singlePlaceShiftElement m K L ω v ^ 0) n j w = (𝔇.s n (nv (P.t t)) * 𝔇.ut n t) • w := by
  have ok := okK_of_iwahoriBiinvariantKernel 𝔇 hac hs (GB_iwahori_indicator (A := A) (L := L) v (uniformizerCocharacter (L v) m k)) 0 i
  unfold hkF
  rw [dif_pos ok]
  have hsum : quotientHeckeKernel 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i)
      (singlePlaceKernel m K L ω v (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup (L v) m) (uniformizerCocharacter (L v) m k))) (singlePlaceShiftElement m K L ω v ^ 0) =
      nv (P.t t) • psU gI P e (FiltrationOpenSubmodule V i) t := funext fun y => indicatorKernel_eq hcls hs _ v k t ht nv hacn hnvc y
  have heq := classKernel_equivariant hs (FiltrationOpenSubmodule V i) t
  have hfin := finite_support_classKernel hcls hs (FiltrationOpenSubmodule V i) v k t ht
  rw [heckeOperator_congr 𝔇 n _ _ _ _ ok.1 ok.2 (hsum ▸ ok.1) (hsum ▸ ok.2) hsum j w, 𝔇.hk_smul n _ _ _ heq hfin _ _ _ j w,
    𝔇.patchedHeckeKernelAction n _ t _ heq hfin (classKernel_emb hcls hs _ t) (classKernel_eq_zero hcls hs _ t) j w, mul_smul]

theorem limitHecke_torusOperator (hac : ∀ (g : Mi) i, ∀ x ∈ V.F i, ac g x ∈ V.F i) (hs : StandingHypotheses₂ 𝔇 gI V Mi ac P e m K L ω) (v : Pl)
    (k : ℕ) (t : Tp) (ht : ω (P.t t) = Pi.mulSingle v (uniformizerCocharacter (L v) m k)) (nv : P.Δ → A)
    (hacn : ∀ (δ : P.Δ) (g : Mi), (δ : 𝒢) = g → ∀ x, ac g x = nv δ • V.act (e δ) x)
    (hnvc : ∀ δ δ' : P.Δ, 𝔇.cls (e δ) = 𝔇.cls (e δ') → nv δ = nv δ') (j : ℕ) (x : Pk.PlainCohomologyLimit 𝔇 V j) :
    hkL 𝔇 gI V Mi ac hac (singlePlaceKernel m K L ω v (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup (L v) m) (uniformizerCocharacter (L v) m k))) (singlePlaceShiftElement m K L ω v ^ 0) j x =
      (fun n => 𝔇.s n (nv (P.t t)) * 𝔇.ut n t) • x := by
  unfold hkL
  rw [dif_pos (fun i => okK_of_iwahoriBiinvariantKernel 𝔇 hac hs (GB_iwahori_indicator (A := A) (L := L) v (uniformizerCocharacter (L v) m k)) 0 i)]
  refine Subtype.ext (funext fun W => ?_)
  show Pk.plainUltraproductMap 𝔇 (Pk.qHom V (le_idx V W)) j (hkU 𝔇 gI V Mi ac _ _ _ j (x.1 (FiltrationOpenSubmodule V (idx V W)))) =
    (fun n => 𝔇.s n (nv (P.t t)) * 𝔇.ut n t) • x.1 W
  rw [hkU_sc _ _ _ _ j (fun n w => finiteHecke_torusOperator hcls hac hs v k t ht nv hacn hnvc _ n j w), map_smul]
  exact congrArg _ (x.2 _ _ _)

end

end DoubleCosetHeckeAction

open DoubleCosetHeckeAction in
theorem torusOperatorHecke_holds : UtH := by
  intro A Δ Tp Γ Y _ _ _ _ _ U p R _ 𝒳 𝒜 ℬ 𝔇 𝒢 _ gI V Mi ac hac j P e φ ε m Pl _ K _ L ω hP hs _ nv tU ht hacn hnvc
    v k hk y
  induction y using LocalizedModule.induction_on with
  | h x s =>
    unfold hkM
    rw [awayLocalizedAddHom_mk, limitHecke_torusOperator hP.cls hac hs v k (tU v k) (ht v k hk) nv hacn hnvc j x, mul_smul, torusOperator_smul_mk, alg_smul_mk,
      ← mul_smul]
    rfl

end NearbyCycles
end
end

import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.StabiliserCharacterExtension

set_option autoImplicit false

noncomputable section

open Topology Function
open GeneralLinearForms.Unique (Cpt Over componentMapKernel pre CircleCharacters act Types Hilbert)
open scoped Classical

namespace MainClauses.ArithmeticGeometry.Name
namespace Finite

variable {G Γ : Cpt} {V : Subgroup G}

theorem transfer' [V.Normal] (hV : IsOpen (V : Set G)) (W : Subgroup G) [Fintype (W ⧸ V.subgroupOf W)] (θ : CircleCharacters V) (hθ : Continuous θ) :
    ∃ ξ : W →* Circle, Continuous ξ ∧ ∀ (v : V) (w : W), w.1 = v.1 → ξ w = ∏ q : W ⧸ V.subgroupOf W, act (q.out : W).1 θ v := by
  obtain ⟨ξ, h⟩ := transfer W θ
  refine ⟨ξ, continuous_of_continuousAt_one ξ (ContinuousOn.continuousAt (s := Subtype.val ⁻¹' (V : Set G)) ?_ ((hV.preimage continuous_subtype_val).mem_nhds V.one_mem)), h⟩
  rw [continuousOn_iff_continuous_domRestrict]
  refine (continuous_finsetProd Finset.univ fun (q : W ⧸ V.subgroupOf W) _ => (act_cont (q.out : W).1 hθ).comp
    (f := fun u : (Subtype.val ⁻¹' (V : Set G) : Set W) => (⟨u.1.1, u.2⟩ : V)) (Continuous.subtype_mk (by fun_prop) _)).congr fun u => (h ⟨u.1.1, u.2⟩ u.1 rfl).symm

theorem shuffle {X : Type} [CommGroup X] (a b c d e : X) : a / b = a / (c / e) * (c / d) / (b / (d / e)) := by
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div]
  abel

variable [TotallyDisconnectedSpace Γ] (γ : G →ₜ* Γ)

theorem extend (hγ : Over γ) (hT : Types G) (hV : IsOpen (V : Set G)) (ψ : CircleCharacters V) (hc : Continuous ψ) (W : Subgroup G) (hVW : V ≤ W)
    (hψ : ∀ w ∈ W, ∀ k x : V, γ k = 1 → x.1 = w⁻¹ * k * w → ψ x = ψ k) :
    ∃ ξ : W →* Circle, Continuous ξ ∧ ∀ (k : V) (w : W), γ k = 1 → w.1 = k.1 → ξ w = ψ k := by
  obtain ⟨V', hN, c, m, hle, hop, hc2, hm, hdiv, η, hη, h1, h0⟩ := hT V hV
  have hW : IsOpen (W : Set G) := Subgroup.isOpen_mono hVW hV
  have : Finite (G ⧸ W) := W.quotient_finite_of_isOpen hW
  have : Finite (W ⧸ V'.subgroupOf W) := W.quotient_finite_of_isOpen' _ hW (hop.preimage continuous_subtype_val)
  let _ := Fintype.ofFinite (G ⧸ W)
  let _ := Fintype.ofFinite (W ⧸ V'.subgroupOf W)
  let X : Subgroup (CircleCharacters V') := ⟨⟨⟨{χ | Continuous χ}, fun a b => Continuous.mul a b⟩, continuous_const⟩, fun a => Continuous.inv a⟩
  let ρ : G → X →* X := fun g => MonoidHom.mk' (fun x => ⟨act g x.1, act_cont g x.2⟩) fun _ _ => rfl
  have hρ : ∀ g h x, ρ (g * h) x = ρ g (ρ h x) := fun g h x => Subtype.ext (act_mul g h x.1)
  let M : X →* Multiplicative ℤ := MonoidHom.mk' (fun x => .ofAdd (m x.1)) fun x y => congrArg Multiplicative.ofAdd (hm x.1 y.1 x.2 y.2).1
  have md : ∀ x y : X, m (x / y).1 = m x.1 - m y.1 := fun x y => congrArg Multiplicative.toAdd (map_div M x y)
  let T : Subgroup X := ⟨⟨⟨{x | TrivialOnIdentityComponent γ x.1}, fun {a b} ha hb v hv => by simp [ha v hv, hb v hv]⟩, fun _ _ => rfl⟩, fun {a} ha v hv => by simp [ha v hv]⟩
  have Tρ : ∀ g, ∀ x ∈ T, ρ g x ∈ T := fun g x hx v hv => (act_eq g x.1 v).trans (hx _ (by simp [hv]))
  have mz : ∀ x ∈ T, m x.1 = 0 := fun x hx => by
    obtain ⟨n, hn, e⟩ := (fin γ hop x.1 x.2 hx).exists_pow_eq_one
    have e' : M x ^ n = 1 := by rw [← map_pow, show x ^ n = 1 from Subtype.ext e, map_one]
    have : n • m x.1 = 0 := congrArg Multiplicative.toAdd e'
    simpa [hn.ne'] using this
  let ψ' : X := ⟨ψ.comp (Subgroup.inclusion hle), hc.comp (continuous_inclusion hle)⟩
  have fx : ∀ w ∈ W, ρ w ψ' / ψ' ∈ T := fun w hw v hv =>
    div_eq_one.2 ((act_eq w ψ'.1 v).trans (hψ w hw ⟨v, hle v.2⟩ _ hv rfl))
  obtain ⟨θ, hθ⟩ := kill V' W (hle.trans hVW) ρ hρ (fun v hv x => Subtype.ext (act_mem v hv x.1)) (fun x => m x.1) (fun x y => (hm x.1 y.1 x.2 y.2).1) c hc2
    (fun x => (hm x.1 x.1 x.2 x.2).2) ⟨η, hη⟩ h1 h0 ψ' fun g w hw => by
      have := mz _ (Tρ g _ (fx w hw))
      rw [map_div, md, ← hρ] at this
      exact sub_eq_zero.1 this
  obtain ⟨ξ₀, c₀, e₀⟩ := transfer' hop W θ.1 θ.2
  generalize hN' : (∏ q : W ⧸ V'.subgroupOf W, ρ q.out θ) = N at hθ
  replace e₀ : ∀ (v : V') (w : W), w.1 = v.1 → ξ₀ w = N.1 v := fun v w h => by
    rw [e₀ v w h, ← hN', Subgroup.val_finsetProd, MonoidHom.finsetProd_apply]; rfl
  have fN : ∀ w ∈ W, ρ w N = N := fun w hw => Subtype.ext (MonoidHom.ext fun v => (act_eq w N.1 v).trans (by
    rw [← e₀ _ ((⟨w, hw⟩ : W)⁻¹ * ⟨v, hVW (hle v.2)⟩ * ⟨w, hw⟩) rfl, ← e₀ v ⟨v, hVW (hle v.2)⟩ rfl, map_mul, map_mul, map_inv, inv_mul_cancel_comm]))
  have hn : 0 < Fintype.card (W ⧸ V'.subgroupOf W) := Fintype.card_pos
  obtain ⟨ψ₁, c₁, f₁⟩ := hdiv (ψ' / N).1 _ (ψ' / N).2 hn fun g => by
    have := md (ρ g ψ') (ρ g N)
    rw [← map_div, hθ g, sub_self] at this
    exact this
  let y : X := ⟨ψ₁, c₁⟩
  have t₁ : y ^ Fintype.card (W ⧸ V'.subgroupOf W) / (ψ' / N) ∈ T := by
    obtain ⟨n, hn, e⟩ := f₁.exists_pow_eq_one
    exact root γ hγ hop _ (y ^ Fintype.card (W ⧸ V'.subgroupOf W) / (ψ' / N)).2 n hn fun v _ => DFunLike.congr_fun e v
  have fy : ∀ w ∈ W, ρ w y / y ∈ T := fun w hw => by
    have := T.div_mem (T.mul_mem (Tρ w _ t₁) (fx w hw)) t₁
    rw [map_div, map_div, fN w hw, ← shuffle, map_pow, ← div_pow] at this
    exact root γ hγ hop _ (ρ w y / y).2 _ hn this
  obtain ⟨ξ₁, c₂, e₁⟩ := transfer' hop W ψ₁ c₁
  refine ⟨ξ₀ * ξ₁, c₀.mul c₂, fun k w hk h => ?_⟩
  let v : V' := ⟨k, kr_le_of_isOpen γ hγ hop hk⟩
  have a : ψ₁ v ^ Fintype.card (W ⧸ V'.subgroupOf W) = ψ k / N.1 v := div_eq_one.1 (by rw [← MonoidHom.pow_apply]; exact t₁ v hk)
  rw [MonoidHom.mul_apply, e₀ v w h, e₁ v w h, Finset.prod_congr rfl fun (q : W ⧸ V'.subgroupOf W) _ => (div_eq_one.1 (fy _ q.out.2 v hk) : act (q.out : W).1 ψ₁ v = ψ₁ v),
    Finset.prod_const, Finset.card_univ, a, mul_div_cancel]

theorem descend {Γ₁ : Cpt} (ι : Γ₁ →ₜ* Γ) (hγ : Over γ) (hT : Types G) (hH : Hilbert G) (hι : Injective ι) (ho : IsOpen (Set.range ι)) : Hilbert Γ₁ := by
  intro V₁ g₁ p η₁ hV₁ hn hg hp hgp hη
  have emb : IsOpenEmbedding ι := ⟨((map_continuous ι).isClosedEmbedding hι).isEmbedding, ho⟩
  let V : Subgroup G := pre γ (V₁.map ι.toMonoidHom)
  have mem : ∀ x, x ∈ V ↔ ∃ y ∈ V₁, ι y = γ x := fun _ => Iff.rfl
  have hV : IsOpen (V : Set G) := (emb.isOpenMap _ hV₁).preimage (map_continuous γ)
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hV).isCompact
  choose r₀ hr₁ hr₀ using fun v : V => (mem v).1 v.2
  let r : V →ₜ* V₁ := ⟨MonoidHom.mk' (fun v => ⟨r₀ v, hr₁ v⟩) fun a b => Subtype.ext (hι (by simp [hr₀])),
    Continuous.subtype_mk (emb.isInducing.continuous_iff.2 (((map_continuous γ).comp continuous_subtype_val).congr fun v => (hr₀ v).symm)) _⟩
  have hr : ∀ v, ι (r v) = γ v := hr₀
  clear_value r
  have sr : Surjective r := fun y => by
    obtain ⟨x, hx⟩ := hγ.1 (ι y)
    exact ⟨⟨x, (mem x).2 ⟨y, y.2, hx.symm⟩⟩, Subtype.ext (hι ((hr _).trans hx))⟩
  obtain ⟨g, e⟩ := hγ.1 (ι g₁)
  have hN : GeneralLinearForms.Unique.Normalises g V := fun x => by
    rw [mem, mem]
    constructor
    · rintro ⟨y, hy, h⟩
      exact ⟨g₁⁻¹ * y * g₁, (hn _).1 (by simpa [mul_assoc] using hy), by simp [h, e, mul_assoc]⟩
    · rintro ⟨y, hy, h⟩
      exact ⟨_, (hn y).2 hy, by simp [h, e]⟩
  obtain ⟨ψ, hψ⟩ := hH V g p (η₁.comp r) hV hN (fun h => by obtain ⟨y, hy, h⟩ := (mem g).1 h; exact hg (hι (h.trans e) ▸ hy)) hp
    ((mem _).2 ⟨_, hgp, by simp [e]⟩) fun v x h => hη (r v) (r x) (hι (by simp [hr, h, e]))
  have r1 : ∀ v : V, γ v = 1 ↔ r v = 1 := fun v => ⟨fun h => Subtype.ext (hι (by simp [hr, h])), fun h => by simp [← hr, h]⟩
  have kV := kr_le_of_isOpen γ hγ hV
  let κ : CircleCharacters (componentMapKernel γ) := ψ.toMonoidHom.comp (Subgroup.inclusion kV)
  let W : Subgroup G := ⟨⟨⟨{w | act w κ = κ}, fun {a b} (ha : act a κ = κ) (hb : act b κ = κ) => show act (a * b) κ = κ by rw [act_mul, hb, ha]⟩, act_mem 1 (one_mem _) κ⟩,
    fun {a} (ha : act a κ = κ) => show act a⁻¹ κ = κ by
      have := act_mul a⁻¹ a κ
      rw [inv_mul_cancel, act_mem 1 (one_mem _), ha] at this
      exact this.symm⟩
  have hVW : V ≤ W := fun w hw => MonoidHom.ext fun k => (act_eq w κ k).trans (by
    change ψ ((⟨w, hw⟩ : V)⁻¹ * ⟨k, kV k.2⟩ * ⟨w, hw⟩) = ψ ⟨k, kV k.2⟩
    rw [map_mul, map_mul, map_inv, inv_mul_cancel_comm])
  have hgW : g ∈ W := MonoidHom.ext fun k => (act_eq g κ k).trans (div_eq_one.1 ((hψ ⟨k, kV k.2⟩ _ rfl).symm.trans (by
    change η₁ (r _) = 1
    rw [(r1 ⟨k, kV k.2⟩).1 k.2, map_one])))
  obtain ⟨ξ, cξ, hξ⟩ := extend γ hγ hT hV ψ.toMonoidHom (map_continuous ψ) W hVW fun w hw k x hk h =>
    (act_apply w κ ⟨k, hk⟩ ⟨x, show γ x = 1 by simp [h, hk]⟩ h).symm.trans (DFunLike.congr_fun (hw : act w κ = κ) ⟨k, hk⟩)
  let φ : V →* Circle := ψ.toMonoidHom / ξ.comp (Subgroup.inclusion hVW)
  have hφ : ∀ v, φ v = ψ v / ξ ⟨v, hVW v.2⟩ := fun _ => rfl
  have cφ : Continuous φ := (map_continuous ψ).div' (cξ.comp (continuous_inclusion hVW))
  obtain ⟨s, hs⟩ := sr.hasRightInverse
  let φ₁ : V₁ →* Circle := r.toMonoidHom.liftOfRightInverse s hs ⟨φ, fun v hv => div_eq_one.2 (hξ v _ ((r1 v).2 hv) rfl).symm⟩
  have h₁ : ∀ v, φ₁ (r v) = φ v := fun v => r.toMonoidHom.liftOfRightInverse_comp_apply s hs _ v
  refine ⟨⟨φ₁, ((map_continuous r).isClosedMap.isQuotientMap (map_continuous r) sr).continuous_iff.2 (cφ.congr fun v => (h₁ v).symm)⟩, fun v₁ x₁ h => ?_⟩
  obtain ⟨v, rfl⟩ := sr v₁
  let x : V := ⟨g⁻¹ * v * g, (hN _).1 (by simp [mul_assoc])⟩
  obtain rfl : r x = x₁ := Subtype.ext (hι (by simp [hr, h, x, e]))
  have : ξ ⟨x, hVW x.2⟩ = ξ ⟨v, hVW v.2⟩ := by
    change ξ ((⟨g, hgW⟩ : W)⁻¹ * ⟨v, hVW v.2⟩ * ⟨g, hgW⟩) = _
    rw [map_mul, map_mul, map_inv, inv_mul_cancel_comm]
  change η₁ (r v) = φ₁ (r x) / φ₁ (r v)
  rw [h₁, h₁, hφ, hφ, this, div_div_div_cancel_right]
  exact hψ v x rfl

end Finite
end MainClauses.ArithmeticGeometry.Name

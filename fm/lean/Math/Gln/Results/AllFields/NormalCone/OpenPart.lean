import Gln.Results.AllFields.NormalCone.Statement
import Gln.Results.AllFields.NormalCone.ConicRing
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed.DeformExists

variable {O O' W W' T : Scheme.{0}} {p : W ⟶ O} {s t : Γ(W, ⊤)} {u : Γ(O, ⊤)}

theorem fn_mul' (a : T ⟶ W) (s t : Γ(W, ⊤)) : fn a (s * t) = fn a s * fn a t := map_mul a.appTop.hom s t

theorem fn_one' (a : T ⟶ W) : fn a 1 = 1 := map_one a.appTop.hom

theorem ext (h : IsConic p s t u) {a b : T ⟶ W} (h1 : a ≫ p = b ≫ p) (h2 : fn a s = fn b s) (h3 : fn a t = fn b t) : a = b :=
  (h.2 T (b ≫ p) _ _ (by rw [← fn_mul', h.1, fn_comp_g1])).unique ⟨h1, h2, h3⟩ ⟨rfl, rfl, rfl⟩

theorem ext_regular (h : IsConic p s t u) {a b : T ⟶ W} (h1 : a ≫ p = b ≫ p) (h2 : fn a s = fn b s) (hr : IsLeftRegular (fn b s)) : a = b := by
  refine ext h h1 h2 (hr (show fn b s * fn a t = fn b s * fn b t from ?_))
  rw [← fn_mul' b, ← h2, ← fn_mul', h.1, ← fn_comp_g1, ← fn_comp_g1, h1]

theorem ne_zero [Nonempty O] (h : IsConic p s t u) : s ≠ 0 := by
  rintro rfl
  obtain ⟨a, ⟨-, ha, -⟩, -⟩ := h.2 O (𝟙 O) 1 u (by rw [one_mul, fn_id_g1])
  have : Nonempty (⊤ : O.Opens) := ⟨⟨Classical.arbitrary O, trivial⟩⟩
  exact zero_ne_one ((map_zero a.appTop.hom).symm.trans ha)

theorem scale (h : IsConic p s t u) {u' : Γ(O, ⊤)} (hu : Associated u u') : ∃ t', IsConic p s t' u' := by
  obtain ⟨c, rfl⟩ := hu
  refine ⟨t * fn p c, by rw [← mul_assoc, h.1, fn_mul'], fun T g σ τ e => ?_⟩
  have hc : fn g c * fn g ↑c⁻¹ = 1 := by rw [← fn_mul', c.mul_inv, fn_one']
  obtain ⟨a, ⟨a1, a2, a3⟩, ha⟩ := h.2 T g σ (τ * fn g ↑c⁻¹) (by rw [← mul_assoc, e, fn_mul', mul_assoc, hc, mul_one])
  refine ⟨a, ⟨a1, a2, ?_⟩, fun b ⟨b1, b2, b3⟩ => ha b ⟨b1, b2, ?_⟩⟩
  · rw [fn_mul', ← fn_comp_g1, a1, a3, mul_assoc, mul_comm _ (fn g c), hc, mul_one]
  · rw [← b3, fn_mul', ← fn_comp_g1, b1, mul_assoc, hc, mul_one]

theorem bc (h : IsConic p s t u) {e : W' ⟶ W} {p' : W' ⟶ O'} {j : O' ⟶ O} (H : IsPullback e p' p j) : IsConic p' (fn e s) (fn e t) (fn j u) := by
  refine ⟨by rw [← fn_mul', h.1, ← fn_comp_g1, ← fn_comp_g1, H.w], fun T g σ τ w => ?_⟩
  obtain ⟨a, ⟨a1, a2, a3⟩, ha⟩ := h.2 T (g ≫ j) σ τ (by rw [w, fn_comp_g1])
  refine ⟨H.lift a g a1, ⟨H.lift_snd _ _ _, by rw [← fn_comp_g1, H.lift_fst, a2], by rw [← fn_comp_g1, H.lift_fst, a3]⟩,
    fun b ⟨b1, b2, b3⟩ => H.hom_ext ?_ (by rw [H.lift_snd, b1])⟩
  rw [H.lift_fst]
  exact ha _ ⟨by rw [Category.assoc, H.w, ← Category.assoc, b1], by rw [fn_comp_g1, b2], by rw [fn_comp_g1, b3]⟩

theorem exists_isPullback (h : IsConic p s t u) {p' : W' ⟶ O'} {s' t' : Γ(W', ⊤)} {j : O' ⟶ O} (h' : IsConic p' s' t' (fn j u)) :
    ∃ e : W' ⟶ W, IsPullback e p' p j ∧ fn e s = s' := by
  obtain ⟨e, ⟨e1, e2, e3⟩, -⟩ := h.2 W' (p' ≫ j) s' t' (by rw [h'.1, fn_comp_g1])
  have H : ∀ c : PullbackCone p j, ∃ l : c.pt ⟶ W', l ≫ e = c.fst ∧ l ≫ p' = c.snd := fun c => by
    obtain ⟨l, ⟨l1, l2, l3⟩, -⟩ := h'.2 c.pt c.snd (fn c.fst s) (fn c.fst t)
      (by rw [← fn_mul', h.1, ← fn_comp_g1, ← fn_comp_g1, c.condition])
    exact ⟨l, ext h (by rw [Category.assoc, e1, ← Category.assoc, l1, c.condition]) (by rw [fn_comp_g1, e2, l2]) (by rw [fn_comp_g1, e3, l3]), l1⟩
  choose l l1 l2 using H
  refine ⟨e, ⟨⟨e1⟩, ⟨PullbackCone.IsLimit.mk e1 l l1 l2 fun c m m1 m2 => ext h' (m2.trans (l2 c).symm) ?_ ?_⟩⟩, e2⟩
  · rw [← e2, ← fn_comp_g1, ← fn_comp_g1, m1, l1]
  · rw [← e3, ← fn_comp_g1, ← fn_comp_g1, m1, l1]

theorem exists_appTop [IsAffine O] (h : Γ(O, ⊤) ⟶ Γ(T, ⊤)) : ∃ a : T ⟶ O, a.appTop = h := by
  have e : O.isoSpec.inv.appTop ≫ (Scheme.ΓSpecIso Γ(O, ⊤)).hom = 𝟙 _ := by
    rw [← Scheme.toSpecΓ_appTop, ← Scheme.Hom.comp_appTop, ← Scheme.isoSpec_hom, Iso.hom_inv_id, Scheme.Hom.id_appTop]
  refine ⟨T.toSpecΓ ≫ Spec.map h ≫ O.isoSpec.inv, ?_⟩
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Category.assoc, Scheme.ΓSpecIso_naturality,
    ← Category.assoc, e, Category.id_comp]

theorem exists_conic [IsAffine O] [IsIntegral O] (hu : u ≠ 0) : ∃ (W : Scheme.{0}) (p : W ⟶ O) (s t : Γ(W, ⊤)), IsIntegral W ∧ IsConic p s t u := by
  obtain ⟨R, _, i, s, t, _, h1, h2⟩ := exists_ring hu
  let e := Scheme.ΓSpecIso (.of R)
  obtain ⟨p, hp⟩ := exists_appTop (O := O) (CommRingCat.ofHom i ≫ e.inv)
  refine ⟨Spec (.of R), p, e.inv s, e.inv t, inferInstance, ?_, fun T g σ τ w => ?_⟩
  · rw [fn, hp, ← map_mul, h1]; rfl
  obtain ⟨φ, ⟨f1, f2, f3⟩, hφ⟩ := h2 Γ(T, ⊤) g.appTop.hom σ τ w
  obtain ⟨a, ha⟩ := exists_appTop (O := Spec (.of R)) (T := T) (e.hom ≫ CommRingCat.ofHom φ)
  have ha' : e.inv ≫ a.appTop = CommRingCat.ofHom φ := by rw [ha, Iso.inv_hom_id_assoc]
  refine ⟨a, ⟨ext_of_isAffine ?_, congr($ha' s).trans f2, congr($ha' t).trans f3⟩, fun b ⟨b1, b2, b3⟩ => ext_of_isAffine ?_⟩
  · rw [Scheme.Hom.comp_appTop, hp, Category.assoc, ha']
    exact CommRingCat.hom_ext f1
  · rw [← cancel_epi e.inv, ha']
    refine CommRingCat.hom_ext (hφ _ ⟨?_, b2, b3⟩)
    rw [← b1, Scheme.Hom.comp_appTop, hp]; rfl

theorem fn_ne_zero [IsIntegral O] [Nonempty T] (g : T ⟶ O) (hg : IsOpenMap g) (hu : u ≠ 0) : fn g u ≠ 0 := fun h => by
  have h1 : ((O.basicOpen u : O.Opens) : Set O).Nonempty :=
    (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1 (mt (basicOpen_eq_bot_iff u).1 hu)
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := nonempty_preirreducible_inter hg.isOpen_range (O.basicOpen u).2 (Set.range_nonempty _) h1
  have h2 : x ∈ g ⁻¹ᵁ O.basicOpen u := hx
  rw [Scheme.preimage_basicOpen_top, show g.appTop u = 0 from h, Scheme.basicOpen_zero] at h2
  exact h2

theorem isGm (𝒰 : O.OpenCover.{0}) (h : ∀ i, ∃ (W' : Scheme.{0}) (e : W' ⟶ W) (p' : W' ⟶ 𝒰.X i) (t : Γ(W', ⊤)) (u : Γ(𝒰.X i, ⊤)),
    IsPullback e p' p (𝒰.f i) ∧ IsConic p' (fn e s) t u) : IsGm ((W.basicOpen s).ι ≫ p) (fn (W.basicOpen s).ι s) := by
  have uniq : ∀ (T : Scheme.{0}) (a b : T ⟶ W), a ≫ p = b ≫ p → fn a s = fn b s → IsUnit (fn b s) → a = b := fun T a b h1 h2 h3 => by
    refine Scheme.Cover.hom_ext (𝒰.pullback₁ (b ≫ p)) a b fun (i : 𝒰.I₀) => ?_
    obtain ⟨W', e, p', t, u, H, hc⟩ := h i
    change pullback.fst (b ≫ p) (𝒰.f i) ≫ a = pullback.fst (b ≫ p) (𝒰.f i) ≫ b
    have wa : (pullback.fst (b ≫ p) (𝒰.f i) ≫ a) ≫ p = pullback.snd _ _ ≫ 𝒰.f i := by rw [Category.assoc, h1, pullback.condition]
    have wb : (pullback.fst (b ≫ p) (𝒰.f i) ≫ b) ≫ p = pullback.snd _ _ ≫ 𝒰.f i := by rw [Category.assoc, pullback.condition]
    have : H.lift _ _ wa = H.lift _ _ wb := by
      refine ext_regular hc (by rw [H.lift_snd, H.lift_snd]) ?_ ?_
      · rw [← fn_comp_g1, ← fn_comp_g1, H.lift_fst, H.lift_fst, fn_comp_g1, fn_comp_g1, h2]
      · rw [← fn_comp_g1, H.lift_fst, fn_comp_g1]
        exact (h3.map (pullback.fst (b ≫ p) (𝒰.f i)).appTop.hom).isRegular.left
    exact (H.lift_fst _ _ wa).symm.trans (this ▸ H.lift_fst _ _ wb)
  have ex : ∀ (T : Scheme.{0}) (g : T ⟶ O) (σ : Γ(T, ⊤)), IsUnit σ → ∃ a : T ⟶ W, a ≫ p = g ∧ fn a s = σ := fun T g σ hσ => by
    have loc : ∀ i : 𝒰.I₀, ∃ c : pullback g (𝒰.f i) ⟶ W, c ≫ p = pullback.fst _ _ ≫ g ∧ fn c s = fn (pullback.fst _ _) σ := fun i => by
      obtain ⟨W', e, p', t, u, H, hc⟩ := h i
      obtain ⟨v, hv⟩ := (hσ.map (pullback.fst g (𝒰.f i)).appTop.hom).exists_right_inv
      obtain ⟨c, ⟨c1, c2, -⟩, -⟩ := hc.2 _ (pullback.snd g (𝒰.f i)) (fn (pullback.fst _ _) σ) (v * fn (pullback.snd _ _) u)
        (by rw [← mul_assoc, show fn (pullback.fst g (𝒰.f i)) σ * v = 1 from hv, one_mul])
      exact ⟨c ≫ e, by rw [Category.assoc, H.w, ← Category.assoc, c1, pullback.condition], by rw [fn_comp_g1, c2]⟩
    choose c c1 c2 using loc
    have compat : ∀ i j : 𝒰.I₀, pullback.fst (pullback.fst g (𝒰.f i)) (pullback.fst g (𝒰.f j)) ≫ c i = pullback.snd _ _ ≫ c j := fun i j => by
      refine uniq _ _ _ (by rw [Category.assoc, Category.assoc, c1, c1, pullback.condition_assoc]) ?_ ?_
      · rw [fn_comp_g1, fn_comp_g1, c2, c2, ← fn_comp_g1, ← fn_comp_g1, pullback.condition]
      · rw [fn_comp_g1, c2, ← fn_comp_g1]
        exact hσ.map (Scheme.Hom.appTop _).hom
    obtain ⟨a, ha⟩ : ∃ a : T ⟶ W, ∀ i : 𝒰.I₀, pullback.fst g (𝒰.f i) ≫ a = c i :=
      ⟨_, Scheme.Cover.ι_glueMorphisms (𝒰.pullback₁ g) c compat⟩
    refine ⟨a, Scheme.Cover.hom_ext (𝒰.pullback₁ g) _ _ fun (i : 𝒰.I₀) => ?_,
      Scheme.OpenCover.ext_elem _ _ (𝒰.pullback₁ g) fun (i : 𝒰.I₀) => ?_⟩
    · change pullback.fst g (𝒰.f i) ≫ a ≫ p = pullback.fst g (𝒰.f i) ≫ g
      rw [← Category.assoc, ha, c1]
    · change fn (pullback.fst g (𝒰.f i)) (fn a s) = fn (pullback.fst g (𝒰.f i)) σ
      rw [← fn_comp_g1, ha, c2]
  refine ⟨RingedSpace.isUnit_of_isUnit_germ _ ⊤ _ fun x hx => (Scheme.mem_basicOpen _ _ x hx).1 ?_, fun T g σ hσ => ?_⟩
  · rw [← Scheme.preimage_basicOpen_top]
    exact x.2
  obtain ⟨a, a1, a2⟩ := ex T g σ hσ
  have hr : Set.range a ⊆ Set.range (W.basicOpen s).ι := by
    rintro _ ⟨x, rfl⟩
    have : x ∈ a ⁻¹ᵁ W.basicOpen s := by
      rw [Scheme.preimage_basicOpen_top, show a.appTop s = σ from a2, T.basicOpen_of_isUnit hσ]; trivial
    exact ⟨⟨_, this⟩, rfl⟩
  have hl := IsOpenImmersion.lift_fac (W.basicOpen s).ι a hr
  refine ⟨IsOpenImmersion.lift _ a hr, ⟨by rw [← Category.assoc, hl, a1], by rw [← fn_comp_g1, hl, a2]⟩, fun b ⟨b1, b2⟩ => ?_⟩
  rw [← cancel_mono (W.basicOpen s).ι, hl]
  exact uniq _ _ _ (by rw [Category.assoc, b1, a1]) (by rw [fn_comp_g1, b2, a2]) (a2 ▸ hσ)

end MainClauses.ArithmeticGeometry.Mixed.DeformExists

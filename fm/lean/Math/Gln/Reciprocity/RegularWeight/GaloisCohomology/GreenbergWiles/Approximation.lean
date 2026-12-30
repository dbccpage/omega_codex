import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.ReciprocityAtMinusOne
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.HasseNormTensor
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.LocalReciprocity
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.AbstractAutomorphicData
section

open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A NumberField IsDedekindDomain

noncomputable section
namespace FramedDeformation.GreenbergWiles₄
namespace PlaceApproxCongruences

section val
variable {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀] (V : Valuation R Γ₀) {x y : R}
include V

theorem w_one (h : V (x - 1) < 1) : V x = 1 := by
  have := V.map_one_add_of_lt h
  simpa using this

theorem w_mul (hx : V (x - 1) < 1) (hy : V (y - 1) < 1) : V (x * y - 1) < 1 := by
  have : x * y - 1 = (x - 1) * y + (y - 1) := by ring
  rw [this]
  refine V.map_add_lt ?_ hy
  rw [map_mul, w_one V hy, mul_one]
  exact hx

theorem w_inv (hx : V (x - 1) < 1) : V (x⁻¹ - 1) < 1 := by
  have h1 := w_one V hx
  have x0 : x ≠ 0 := by rintro rfl; simp at h1
  have : x⁻¹ - 1 = -(x - 1) * x⁻¹ := by field_simp; ring
  rw [this, map_mul, Valuation.map_neg, map_inv₀, h1, inv_one, mul_one]
  exact hx

theorem w_pow (hx : V (x - 1) < 1) (n : ℕ) : V (x ^ n - 1) < 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact w_mul V ih hx
end val

variable {k : Fld} [NumberField k] (v : HeightOneSpectrum (𝓞 k))

theorem approx (z : (FinitePlaceCompletion v)ˣ) : ∃ x : kˣ, Valued.v (algebraMap k (FinitePlaceCompletion v) (x : k) / (z : FinitePlaceCompletion v) - 1) < 1 := by
  obtain ⟨p, hp⟩ := v.valuation_exists_uniformizer k
  have hp' : Valued.v (algebraMap k (FinitePlaceCompletion v) p) = WithZero.exp (-1 : ℤ) := by rw [val_alg, hp]
  have hlt : WithZero.exp (-1 : ℤ) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have hn := Valued.locally_const (x := algebraMap k (FinitePlaceCompletion v) p) (by rw [hp']; exact WithZero.exp_ne_zero)
  have hc : Continuous fun w : FinitePlaceCompletion v => w / (z : FinitePlaceCompletion v) - 1 + algebraMap k (FinitePlaceCompletion v) p := by
    fun_prop (disch := exact z.ne_zero)
  have hz : (fun w : FinitePlaceCompletion v => w / (z : FinitePlaceCompletion v) - 1 + algebraMap k (FinitePlaceCompletion v) p) z = algebraMap k (FinitePlaceCompletion v) p := by
    simp only; rw [div_self z.ne_zero]; ring
  have hn' := (hc.tendsto' (z : FinitePlaceCompletion v) _ hz) hn
  obtain ⟨c, hc⟩ := (HeightOneSpectrum.denseRange_algebraMap k v).mem_nhds hn'
  have h1 : Valued.v (algebraMap k (FinitePlaceCompletion v) c / (z : FinitePlaceCompletion v) - 1) < 1 := by
    have h2 : Valued.v (algebraMap k (FinitePlaceCompletion v) c / (z : FinitePlaceCompletion v) - 1 + algebraMap k (FinitePlaceCompletion v) p) < 1 := by
      have := Set.mem_preimage.1 hc
      rw [Set.mem_setOf_eq] at this
      rw [this, hp']; exact hlt
    have h3 := Valuation.map_sub_lt _ h2 (show Valued.v (algebraMap k (FinitePlaceCompletion v) p) < 1 by rw [hp']; exact hlt)
    rwa [add_sub_cancel_right] at h3
  have c0 : c ≠ 0 := by
    rintro rfl
    simp at h1
  exact ⟨Units.mk0 c c0, h1⟩

theorem valuation_congruences_of_approximation {σ : k →+* k} {f : FinitePlaceCompletion v →+* FinitePlaceCompletion v} (hf : Ex σ f) (hov : PlaceLiesOverAlong₂ σ v v) (L : ℕ) (a b x : kˣ)
    (z : (FinitePlaceCompletion v)ˣ) (ha : evI v (principalIdele₄ k a) = z ^ L) (hb : evI v (principalIdele₄ k b) = z * (un f z)⁻¹)
    (hx : Valued.v (algebraMap k (FinitePlaceCompletion v) (x : k) / (z : FinitePlaceCompletion v) - 1) < 1) :
    v.valuation k ((a : k) / (x : k) ^ L - 1) < 1 ∧
      v.valuation k ((b : k) * σ (x : k) / (x : k) - 1) < 1 := by
  obtain ⟨e, he0, he⟩ := hf.val hov
  set u : FinitePlaceCompletion v := algebraMap k (FinitePlaceCompletion v) (x : k) / (z : FinitePlaceCompletion v) with hu
  have z0 : (z : FinitePlaceCompletion v) ≠ 0 := z.ne_zero
  have fz0 : f (z : FinitePlaceCompletion v) ≠ 0 := (map_ne_zero f).2 z0
  have x0 : algebraMap k (FinitePlaceCompletion v) (x : k) ≠ 0 := (map_ne_zero _).2 x.ne_zero
  have ha' : algebraMap k (FinitePlaceCompletion v) (a : k) = (z : FinitePlaceCompletion v) ^ L := by
    have := congrArg (fun t : (FinitePlaceCompletion v)ˣ => (t : FinitePlaceCompletion v)) ha
    rw [ideleComponent_principalIdele₂] at this
    simpa using this
  have hb' : algebraMap k (FinitePlaceCompletion v) (b : k) = (z : FinitePlaceCompletion v) * (f (z : FinitePlaceCompletion v))⁻¹ := by
    have := congrArg (fun t : (FinitePlaceCompletion v)ˣ => (t : FinitePlaceCompletion v)) hb
    rw [ideleComponent_principalIdele₂] at this
    simpa using this
  have A1 : algebraMap k (FinitePlaceCompletion v) ((a : k) / (x : k) ^ L) = u⁻¹ ^ L := by
    rw [map_div₀, map_pow, ha', hu, inv_div, div_pow]
  have B1 : algebraMap k (FinitePlaceCompletion v) ((b : k) * σ (x : k) / (x : k)) = f u * u⁻¹ := by
    rw [map_div₀, map_mul, hb', ← hf.2, hu, map_div₀, inv_div]
    field_simp
  have hf1 : Valued.v (f u - 1) < 1 := by
    have : f u - 1 = f (u - 1) := by rw [map_sub, map_one]
    rw [this, he]
    exact pow_lt_one₀ zero_le' hx he0
  constructor
  · rw [← val_alg, map_sub, map_one, A1]
    exact w_pow _ (w_inv _ hx) L
  · rw [← val_alg, map_sub, map_one, B1]
    exact w_mul _ hf1 (w_inv _ hx)

end PlaceApproxCongruences
end FramedDeformation.GreenbergWiles₄
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace FramedDeformation.CyclicNormOrbit

lemma cyc_cover {H H' : Subgroup G} (hN : (H'.subgroupOf H).Normal) {p : ℕ} (hp : p.Prime)
    (hi : H'.relIndex H = p) {s : G} (hs : s ∈ H) (hs' : s ∉ H') :
    (∀ g ∈ H, ∃ i < p, (s ^ i)⁻¹ * g ∈ H') ∧ ∀ i < p, ∀ j < p, (s ^ i)⁻¹ * s ^ j ∈ H' → i = j := by
  have hc : Nat.card (H ⧸ H'.subgroupOf H) = p := hi
  have : Finite (H ⧸ H'.subgroupOf H) := Nat.finite_of_card_ne_zero (by rw [hc]; exact hp.ne_zero)
  have : Fact p.Prime := ⟨hp⟩
  let s' : H := ⟨s, hs⟩
  let q : H ⧸ H'.subgroupOf H := QuotientGroup.mk s'
  have key : ∀ g h : H, (QuotientGroup.mk g : H ⧸ H'.subgroupOf H) = QuotientGroup.mk h ↔
      ((g : G)⁻¹ * h) ∈ H' := fun g h => by
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]; rfl
  have hq : ∀ i : ℕ, (QuotientGroup.mk (s' ^ i) : H ⧸ H'.subgroupOf H) = q ^ i := fun i => rfl
  have hs'' : ∀ i : ℕ, ((s' ^ i : H) : G) = s ^ i := fun i => by simp [s']
  have q1 : q ≠ 1 := fun e => hs' (by
    have := (QuotientGroup.eq_one_iff _).1 e
    exact Subgroup.mem_subgroupOf.1 this)
  have qo : orderOf q = p := orderOf_eq_prime (by rw [← hc]; exact pow_card_eq_one') q1
  have inj : ∀ i < p, ∀ j < p, q ^ i = q ^ j → i = j := fun i hi j hj e =>
    pow_injOn_Iio_orderOf (by rw [qo]; exact hi) (by rw [qo]; exact hj) e
  refine ⟨fun g hg => ?_, fun i hi j hj e => inj i hi j hj ?_⟩
  · have hb : Function.Bijective (fun i : Fin p => q ^ (i : ℕ)) :=
      (Nat.bijective_iff_injective_and_card _).2 ⟨fun i j e => Fin.ext (inj i i.2 j j.2 e),
        by rw [Nat.card_eq_fintype_card, Fintype.card_fin, hc]⟩
    obtain ⟨i, hi⟩ := hb.2 (QuotientGroup.mk ⟨g, hg⟩)
    refine ⟨i, i.2, ?_⟩
    have := (key (s' ^ (i : ℕ)) ⟨g, hg⟩).1 ((hq _).trans hi)
    rwa [hs''] at this
  · rw [← hq, ← hq, key, hs'', hs'']; exact e

lemma prod_orbit {D Y : Subgroup G} {Γ M : Type} [Group Γ] [Fintype Γ] [CommMonoid M] (r : D →* Γ)
    (rs : Function.Surjective r) (rk : ∀ g, r g = 1 ↔ (g : G) ∈ Y) {p : ℕ} (s : D)
    (ha : ∀ g ∈ D, ∃ i < p, ((s : G) ^ i)⁻¹ * g ∈ Y)
    (hb : ∀ i < p, ∀ j < p, ((s : G) ^ i)⁻¹ * (s : G) ^ j ∈ Y → i = j)
    (z : Γ → M) : ∏ γ, z γ = ∏ i ∈ Finset.range p, z (r s ^ i) := by
  rw [← Fin.prod_univ_eq_prod_range (fun i => z (r s ^ i))]
  refine (Fintype.prod_bijective (fun i : Fin p => r s ^ (i : ℕ)) ⟨fun i j e => Fin.ext ?_, fun γ => ?_⟩
    _ _ fun _ => rfl).symm
  · refine hb i i.2 j j.2 ?_
    have : r ((s ^ (i : ℕ))⁻¹ * s ^ (j : ℕ)) = 1 := by
      rw [map_mul, map_inv, map_pow, map_pow]
      simp only at e
      rw [e, inv_mul_cancel]
    simpa using (rk _).1 this
  · obtain ⟨g, rfl⟩ := rs γ
    obtain ⟨i, hi, hg⟩ := ha g g.2
    refine ⟨⟨i, hi⟩, ?_⟩
    have := (rk ((s ^ i)⁻¹ * g)).2 (by simpa using hg)
    rw [map_mul, map_inv, map_pow, inv_mul_eq_one] at this
    exact this

def adj (L : Fld) (S : Finset Qb) : Fld := L ⊔ IntermediateField.adjoin ℚ (S : Set Qb)

lemma adj_fd (L : Fld) (S : Finset Qb) (h : FiniteDimensional ℚ L) : FiniteDimensional ℚ (adj L S) := by
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set Qb)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  exact AutomorphyLiftingStatement.fd_sup h this

lemma le_adj (L : Fld) (S : Finset Qb) : L ≤ adj L S := le_sup_left

lemma mem_adj (L : Fld) {S : Finset Qb} {x : Qb} (hx : x ∈ S) : x ∈ adj L S :=
  le_sup_right (a := L) (IntermediateField.subset_adjoin ℚ _ hx)

lemma mem_Gal_adj {L : Fld} {S : Finset Qb} {g : G} : g ∈ Gal (adj L S) ↔ g ∈ Gal L ∧ ∀ x ∈ S, g x = x := by
  rw [adj, Gal_sup, Subgroup.mem_inf]
  refine and_congr_right' ⟨fun h x hx => mem_Gal.1 h x (IntermediateField.subset_adjoin ℚ _ hx), fun h => ?_⟩
  have : IntermediateField.adjoin ℚ (S : Set Qb) ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro f hf
    exact (Subgroup.zpowers_le_of_mem (H := MulAction.stabilizer G x) (h x hx)) hf
  exact (IntermediateField.le_iff_le _ _).1 this (Subgroup.mem_zpowers g)

end FramedDeformation.CyclicNormOrbit
end
end
section

open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain

noncomputable section
namespace FramedDeformation.CyclicNormPower
open FramedDeformation.CyclicNormOrbit

lemma normal_of {k L : Fld} (hG : GalOver k L) : ((Gal L).subgroupOf (Gal k)).Normal :=
  ⟨fun n hn g => Subgroup.mem_subgroupOf.2 (by simpa using hG.2 g g.2 n (Subgroup.mem_subgroupOf.1 hn))⟩

section
variable {p : ℕ} {k L : Fld} [NumberField k] (hp : p.Prime) (fL : FiniteDimensional ℚ L) (hG : GalOver k L)
  (hi : (Gal L).relIndex (Gal k) = p)
include hp hG hi

lemma localNorm_algebraMap_eq (x y : Pt) (l : x.IsLocalExtension y) (ek : x.k = k) (hyD : y.D = x.D ⊓ Gal L)
    (s : G) (hs : s ∈ x.D) (hsL : s ∉ Gal L) (b : Qb) (hb : b ∈ y.k)
    (hsb : ∀ i < p, (s ^ i) b ∈ y.k) (a : x.k) (ha : ∏ i ∈ Finset.range p, (s ^ i) b = a) :
    x.nm y (algebraMap y.k y.K ⟨b, hb⟩) = algebraMap x.k x.K a := by
  obtain ⟨f, hf, -⟩ := WeilDeligneTheory.F.ext x y l
  have hn : ∀ g ∈ x.D, ∀ h ∈ y.D, g * h * g⁻¹ ∈ y.D := fun g hg h hh => by
    rw [hyD] at hh ⊢
    have hk : g ∈ Gal k := ek ▸ loc_le hg
    exact Subgroup.mem_inf.2 ⟨mul_mem (mul_mem hg hh.1) (inv_mem hg), hG.2 g hk h hh.2⟩
  obtain ⟨hgal, r, rs, rk, -, rc⟩ := ClassFieldsTheory.locGal x y l hn f hf
  let _ := f.toAlgebra
  have := fin_ext l.1 hf
  have := hgal
  let c : ℕ → y.k := fun i => if h : i < p then ⟨(s ^ i) b, hsb i h⟩ else 1
  have hk : s ∈ Gal k := ek ▸ loc_le hs
  obtain ⟨ca, cb⟩ := cyc_cover (normal_of hG) hp hi hk hsL
  have e1 := prod_orbit (p := p) r rs rk ⟨s, hs⟩ (fun g hg => by
      obtain ⟨i, hi, h⟩ := ca g (ek ▸ loc_le hg)
      refine ⟨i, hi, ?_⟩
      rw [hyD]
      exact Subgroup.mem_inf.2 ⟨mul_mem (inv_mem (pow_mem hs i)) hg, h⟩)
    (fun i hi j hj h => cb i hi j hj (by rw [hyD] at h; exact h.2))
    (fun σ => σ (algebraMap y.k y.K ⟨b, hb⟩))
  have e2 : ∀ i < p, (r ⟨s, hs⟩ ^ i) (algebraMap y.k y.K ⟨b, hb⟩) = algebraMap y.k y.K (c i) :=
    fun i hi => by
      rw [← map_pow]
      exact rc _ _ _ (by simp [c, hi])
  rw [localNorm_eq₂ l.1 ((isExt_iff l.1).1 hf)]
  refine (algebraMap x.K y.K).injective ?_
  rw [Algebra.norm_eq_prod_automorphisms, e1, Finset.prod_congr rfl fun i hi => e2 i (Finset.mem_range.1 hi),
    ← map_prod]
  have e3 : (∏ i ∈ Finset.range p, c i) = ⟨a, l.1 a.2⟩ := by
    refine Subtype.ext ?_
    refine (map_prod y.k.val c _).trans (Eq.trans (Finset.prod_congr rfl fun i hi => ?_) ha)
    simp [c, Finset.mem_range.1 hi]
  rw [e3]
  exact (hf.2 a ⟨a, l.1 a.2⟩ rfl).symm
end
end FramedDeformation.CyclicNormPower
end
end
section

open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain

noncomputable section
namespace FramedDeformation.CyclicNormLocalCondition
open FramedDeformation.CyclicNormOrbit FramedDeformation.CyclicNormPower

lemma loc_cond {p : ℕ} {k L : Fld} [NumberField k] (hp : p.Prime) (fL : FiniteDimensional ℚ L)
    (hG : GalOver k L) (hi : (Gal L).relIndex (Gal k) = p) (a : kˣ)
    (H : ∀ P : Ideal Zb, P.IsMaximal → ∀ s ∈ AutomorphyLiftingStatement.loc k P, s ∉ Gal L →
      ∃ b : Qb, (∀ g ∈ AutomorphyLiftingStatement.loc L P, g b = b) ∧ ∏ i ∈ Finset.range p, (s ^ i) b = ((a : k) : Qb))
    (v : HeightOneSpectrum (𝓞 k)) (P : Ideal Zb) (hP : P.IsMaximal) (ho : P.under (𝓞 k) = v.asIdeal)
    (y : Pt) (l : Pt.IsLocalExtension ⟨k, inferInstance, v, P, hP, ho⟩ y) (e : y.k = L) :
    ∃ b : y.Kˣ, (principalIdele₄ k a).2.val v = Pt.nm ⟨k, inferInstance, v, P, hP, ho⟩ y b := by
  set x : Pt := ⟨k, inferInstance, v, P, hP, ho⟩ with hx
  have hval : (principalIdele₄ k a).2.val v = algebraMap k x.K a := by rw [← coe_ideleComponent₃, ideleComponent_principalIdele₂]; rfl
  have hyP : y.P = P := l.2.symm
  have hyD : y.D = x.D ⊓ Gal L := by
    show Dec y.P ⊓ Gal y.k = (Dec P ⊓ Gal k) ⊓ Gal L
    rw [hyP, e, inf_assoc, inf_eq_right.2 (Gal_anti hG.1)]
  let u : x.Kˣ := Units.map (algebraMap k x.K).toMonoidHom a
  suffices hu : u ∈ x.LocalNormGroup y by
    obtain ⟨b, hb⟩ := hu
    exact ⟨b, hval.trans hb⟩
  by_cases hD : x.D ≤ Gal L
  · have : y.D = x.D := by rw [hyD]; exact inf_eq_left.2 hD
    rw [(ClassFieldsTheory.locNm x y l).2.2.1 this]; trivial
  · obtain ⟨s, hs, hsL⟩ := Set.not_subset.1 hD
    obtain ⟨b, hb, hab⟩ := H P hP s hs hsL
    let S := (Finset.range p).image fun i => (s ^ i) b
    have fd' := adj_fd L S fL
    let y' := ptP (adj L S) fd' P hP
    have l' : x.IsLocalExtension y' := ⟨le_trans hG.1 (le_adj L S), rfl⟩
    have hy'D : y'.D = y.D := by
      rw [hyD]; ext g
      show g ∈ Dec P ⊓ Gal (adj L S) ↔ _
      rw [Subgroup.mem_inf, mem_Gal_adj, Subgroup.mem_inf]
      constructor
      · rintro ⟨h1, h2, -⟩
        exact ⟨⟨h1, Gal_anti hG.1 h2⟩, h2⟩
      · rintro ⟨⟨h1, -⟩, h2⟩
        refine ⟨h1, h2, ?_⟩
        simp only [S, Finset.mem_image, Finset.mem_range]
        rintro _ ⟨i, -, rfl⟩
        have hsi : s ^ i ∈ x.D := pow_mem hs i
        have hc : (s ^ i)⁻¹ * g * s ^ i ∈ AutomorphyLiftingStatement.loc L P := Subgroup.mem_inf.2
          ⟨mul_mem (mul_mem (inv_mem hsi.1) h1) hsi.1, by
            simpa using hG.2 _ (inv_mem hsi.2) g h2⟩
        have := congrArg (s ^ i) (hb _ hc)
        simpa [AlgEquiv.mul_apply] using this
    have hb' : b ∈ y'.k := mem_adj L (Finset.mem_image.2 ⟨0, Finset.mem_range.2 hp.pos, by simp⟩)
    have hsb : ∀ i < p, (s ^ i) b ∈ y'.k := fun i hi =>
      mem_adj L (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩)
    have e1 := localNorm_algebraMap_eq hp hG hi x y' l' rfl (hy'D.trans hyD) s hs hsL b hb' hsb (a : k) hab
    have b0 : b ≠ 0 := fun h0 => a.ne_zero (Subtype.ext (by
      rw [← hab]; exact Finset.prod_eq_zero (Finset.mem_range.2 hp.pos) (by simp [h0])))
    have b1 : algebraMap y'.k y'.K ⟨b, hb'⟩ ≠ 0 :=
      (map_ne_zero _).2 fun h0 => b0 (congrArg Subtype.val h0)
    exact (ClassFieldsTheory.locNm x y l).2.2.2 y' l' hy'D.le ⟨Units.mk0 _ b1, e1.symm⟩
end FramedDeformation.CyclicNormLocalCondition
end
end
section
open scoped NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement GaloisComparison WeilDeligneTheory

noncomputable section
namespace FramedDeformation.PlaceInertiaFrobeniusLemmas

lemma exists_place_liesUnder (L : Fld) [NumberField L] (P : Ideal Zb) (hP : P.IsMaximal) : ∃ w : TameTaylorWilesSystems.Pl L, TameTaylorWilesSystems.Ov w P :=
  ⟨(WeilDeligneTheory.ptP L inferInstance P hP).v, hP, rfl⟩

lemma liesOver_epsilon_place {L : Fld} [NumberField L] {P : Ideal Zb} (hP : P.IsMaximal) :
    TameTaylorWilesSystems.Ov (Classical.epsilon fun w : TameTaylorWilesSystems.Pl L => TameTaylorWilesSystems.Ov w P) P :=
  Classical.epsilon_spec (exists_place_liesUnder L P hP)

lemma frob_up {F L : Fld} [FiniteDimensional ℚ F] [FiniteDimensional ℚ L] {P : Ideal Zb} [P.IsMaximal]
    (hle : F ≤ L) (hs : AutomorphyLiftingStatement.loc F P ≤ Gal L) {φ : G} (hφ : IsFrob F P φ) :
    IsFrob L P φ ∧ qq L P = qq F P := by
  obtain ⟨f, f0, hf⟩ := exists_residueCard_eq_pow₃ hle P
  have hφL : φ ∈ Gal L := hs (frob_loc hφ)
  have f1 : f = 1 := by
    by_contra hne
    have h1 : IsDeg F P φ ((1 : ℕ) : ℤ) := by exact_mod_cast frob_iff.1 hφ
    have := small_deg (k := F) (k' := L) hf (r := 1) (by omega) h1 hφL
    omega
  rw [f1, pow_one] at hf
  refine ⟨⟨hφL, fun x => ?_⟩, hf⟩
  show _ - x ^ qq L P ∈ P
  rw [hf]; exact hφ.2 x

variable {L : Fld} [NumberField L] {w : TameTaylorWilesSystems.Pl L} {P : Ideal Zb}

lemma rc_eq (h : TameTaylorWilesSystems.Ov w P) {g : G} (hg : g ∈ WW L P) :
    TameTaylorWilesSystems.rc w P g = ((WeilDeligneTheory.weilReciprocityMap (WeilDeligneTheory.Pt.mk L inferInstance w P h.1 h.2) ⟨g, hg⟩ : (TameTaylorWilesSystems.Fv w)ˣ) : TameTaylorWilesSystems.Fv w) := by
  simp only [TameTaylorWilesSystems.rc, dif_pos h, WeilDeligneTheory.subgroupExtendByZero₃, dif_pos hg]

lemma val_rc (hc : WeilDeligneTheory.CFT) (h : TameTaylorWilesSystems.Ov w P) {g : G} (hg : g ∈ WW L P) :
    Valued.v (TameTaylorWilesSystems.rc w P g) = WithZero.exp (deg L P g) := by
  rw [rc_eq h hg]
  have e := WeilDeligneTheory.F.rec_val hc (WeilDeligneTheory.Pt.mk L inferInstance w P h.1 h.2) ⟨g, hg⟩
  exact e

lemma unif_rc (hc : WeilDeligneTheory.CFT) (h : TameTaylorWilesSystems.Ov w P) {φ : G} (hφ : IsFrob L P φ) :
    Valued.v (TameTaylorWilesSystems.rc w P φ⁻¹) = WithZero.exp (-1 : ℤ) := by
  have : P.IsMaximal := h.1
  rw [val_rc hc h (inv_mem (mem_weilGroup_of_isFrob hφ)), deg_inv (mem_weilGroup_of_isFrob hφ), deg_frob hφ]

lemma unit_rc (hc : WeilDeligneTheory.CFT) (h : TameTaylorWilesSystems.Ov w P) {τ : G} (hτ : τ ∈ LocalInertiaGroup L P) :
    Valued.v (TameTaylorWilesSystems.rc w P τ) = 1 := by
  have : P.IsMaximal := h.1
  rw [val_rc hc h (localInertiaGroup_le_weilGroup hτ), deg_eq_zero_of_mem_localInertiaGroup hτ, WithZero.exp_zero]

lemma dvd_residueCard_sub_one_of_frobenius_mem {k : Fld} [FiniteDimensional ℚ k] {Pm : Ideal Zb} [Pm.IsMaximal] {N : ℕ} (hN : (N : Zb) ∉ Pm)
    {φ : G} (hφ : IsFrob k Pm φ) (hc : φ ∈ Gal (cyc N)) : N ∣ qq k Pm - 1 := by
  have N0 : N ≠ 0 := by rintro rfl; exact hN (by simp)
  have : NeZero N := ⟨N0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  have hmem : ζ ∈ cyc N := IntermediateField.subset_adjoin _ _ hζ.pow_eq_one
  have h1 : φ ζ = ζ := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hc ζ hmem
  have h2 := frob_root hN hζ.pow_eq_one hφ
  have h3 : ζ ^ qq k Pm = ζ ^ 1 := by rw [← h2, h1, pow_one]
  have h4 := (prim_pow_eq hζ N0 _ _).1 h3
  have q1 : 1 ≤ qq k Pm := (one_lt_residueCard₁₃ k Pm).le
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub q1, h4, sub_self]

end FramedDeformation.PlaceInertiaFrobeniusLemmas
end
end

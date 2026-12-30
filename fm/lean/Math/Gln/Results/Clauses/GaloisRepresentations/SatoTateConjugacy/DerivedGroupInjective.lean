import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTateUniqueness.OpenSubgroups

set_option autoImplicit false

noncomputable section

open Function Subgroup
open GeneralLinearForms.Unique GeneralLinearForms.Unique.Image
open ModelCorollaries.Statement (Rep)
open scoped Classical

namespace MainClauses.ArithmeticGeometry.Name
namespace Cover

theorem kr_eq_identityComponent {G Γ : Cpt} [TotallyDisconnectedSpace Γ] {γ : G →ₜ* Γ} (h : Over γ) : componentMapKernel γ = G0 G :=
  le_antisymm (fun _ m => h.2.subset_connectedComponent (one_mem _) m) fun x m => by
    have k : γ x ∈ γ '' connectedComponent 1 := ⟨x, m, rfl⟩
    exact Eq.trans ((γ.continuous.image_connectedComponent_eq_singleton 1).le k) (map_one γ)

theorem kills {G : Cpt} (c : G →ₜ* Circle) : Der G ≤ componentMapKernel c :=
  topologicalClosure_minimal _ (commutator_le.2 fun a _ b _ => by
    rw [mem_continuousHomKer_iff, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (c a), mul_inv_cancel_right, mul_inv_cancel]) (isClosed_continuousHomKer c)

theorem twist {G : Cpt} {d : ℕ} (c : G →ₜ* Circle) (ρ : Rep G d) : ∃ τ : Rep G d, ∀ g, (τ g).1 = (c g : ℂ) • (ρ g).1 := by
  let m : G →* Matrix (Fin d) (Fin d) ℂ := ⟨⟨fun g => (c g : ℂ) • mats ρ g, by simp⟩, fun a b => by
    show (c (a * b) : ℂ) • mats ρ (a * b) = ((c a : ℂ) • mats ρ a) * ((c b : ℂ) • mats ρ b)
    rw [map_mul c, map_mul (mats ρ), Circle.coe_mul, smul_mul_smul_comm]⟩
  refine ⟨mkRep (Equiv.refl _) m ((continuous_subtype_val.comp c.continuous).smul (continuous_mats ρ)) fun g => ?_, fun g => rfl⟩
  show star ((c g : ℂ) • mats ρ g) = (c g⁻¹ : ℂ) • mats ρ g⁻¹
  rw [star_smul, star_mats, map_inv c, Circle.coe_inv_eq_conj]
  rfl

variable {G H : Cpt} (q : G →ₜ* H) (s : Surjective q) (e0 : (G0 G).map q.toMonoidHom = G0 H) (inj : ∀ x ∈ Der G, q x = 1 → x = 1)

include s in
theorem descend {ε : G} (ker : ∀ g, q g = 1 → g = 1 ∨ g = ε) (cen : ∀ g, Commute g ε) (sq : ε * ε = 1) (η : G →ₜ* Circle) (hη : (η ε : ℂ) = -1) {d : ℕ} {ρ : Rep G d}
    (i : IrrOn Set.univ ρ) : ∃ τ : Rep H d, IrrOn Set.univ τ ∧ (Primitive ρ → Primitive τ) ∧ ∀ x ∈ Der G, τ (q x) = ρ x := by
  obtain ⟨z, hz⟩ := i.2 (ρ ε).1 fun g _ => ((cen g).symm.map (mats ρ))
  have z2 : z * z = 1 := by
    have := val_mul ρ ε ε
    rw [sq, val_one, hz] at this
    simpa using (congrFun (congrFun this ⟨0, i.1⟩) ⟨0, i.1⟩).symm
  obtain ⟨c, hc⟩ : ∃ c : G →ₜ* Circle, (c ε : ℂ) = z := (mul_self_eq_one_iff.1 z2).elim (fun k => ⟨1, k.symm⟩) fun k => ⟨η, hη.trans k.symm⟩
  obtain ⟨t, ht⟩ := twist c ρ
  obtain ⟨τ, hτ⟩ := QuotP.lift q s t fun g m => (ker g m).elim (fun k => k ▸ one_mem _) fun k => Subtype.ext (by
    show (t g).1 = 1
    rw [k, ht, hc, hz, smul_smul, z2, one_smul])
  refine ⟨τ, ⟨i.1, fun M h => i.2 M fun g _ => ?_⟩, fun p S a b h => p S a b fun g V m => ?_, fun x m => Subtype.ext ?_⟩
  · have := (h (q g) trivial).smul_right (c g : ℂ)⁻¹
    rwa [hτ, ht, inv_smul_smul₀ (c g).coe_ne_zero] at this
  · have := h (q g) V m
    rwa [hτ, ht, map_smul, Submodule.map_smul _ _ _ (c g).coe_ne_zero] at this
  · rw [hτ, ht, mem_continuousHomKer_iff.1 (kills c m), Circle.coe_one, one_smul]

include e0 in
theorem der : (Der G).map q.toMonoidHom = Der H := by
  rw [IsoP.map_cl, Subgroup.map_commutator]
  exact congrArg (fun N : Subgroup H => ⁅N, N⁆.topologicalClosure) e0

include inj in
theorem same {x y : G} (a : x ∈ Der G) (b : y ∈ Der G) (h : q x = q y) : x = y :=
  mul_inv_eq_one.1 (inj _ (mul_mem a (inv_mem b)) (by rw [map_mul, map_inv, h, mul_inv_cancel]))

include e0 inj

theorem zk {x : G} (m : x ∈ Der G) : x ∈ DerivedGroupCentre G ↔ q x ∈ DerivedGroupCentre H := by
  have d : q x ∈ Der H := (der q e0).le (mem_map_of_mem _ m)
  refine ⟨fun h => ⟨⟨CentreP.der_le H d, fun y hy => ?_⟩, d⟩, fun h => ⟨⟨CentreP.der_le G m, fun y hy => ?_⟩, m⟩⟩
  · obtain ⟨z, hz, rfl⟩ := e0.ge hy
    have := congrArg q (h.1.2 z hz)
    rwa [map_mul, map_mul] at this
  · have k : q y * q x = q x * q y := h.1.2 (q y) (e0.le (mem_map_of_mem _ hy))
    have := inj _ (CentreP.comm_mem G hy (CentreP.der_le G m)) (by rw [map_mul, map_mul, map_mul, map_inv, map_inv, k, mul_inv_cancel_right, mul_inv_cancel])
    rwa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this

theorem mx {m : Subgroup G} (h : m ∈ Mx G) : m.map q.toMonoidHom ∈ Mx H := by
  obtain ⟨⟨c, l, n⟩, big⟩ := h
  have dr := der q e0
  refine ⟨⟨(c.isCompact.image q.continuous).isClosed, lt_of_le_of_ne ((map_mono l.le).trans dr.le) fun k => l.not_ge fun x hx => ?_, ?_⟩, fun N ⟨c', l', n'⟩ le y hy => ?_⟩
  · obtain ⟨y, hy, r⟩ := k.ge (dr.le (mem_map_of_mem _ hx))
    exact same q inj (l.le hy) hx r ▸ hy
  · rw [← dr, ← Subgroup.map_commutator]
    exact map_mono n
  · obtain ⟨x, hx, rfl⟩ := dr.ge (l'.le hy)
    refine mem_map_of_mem _ (big (y := N.comap q.toMonoidHom ⊓ Der G) ⟨(c'.preimage q.continuous).inter (CentreP.closedD G),
      lt_of_le_of_ne inf_le_right fun k => l'.not_ge fun y hy => ?_, commutator_le.2 fun a ha b hb => ⟨?_, ?_⟩⟩ (le_inf (map_le_iff_le_comap.1 le) l.le) ⟨hy, hx⟩)
    · obtain ⟨z, hz, rfl⟩ := dr.ge hy
      exact (k.ge hz).1
    · have := n' (commutator_mem_commutator (dr.le (mem_map_of_mem _ ha)) hb.1)
      rwa [← map_commutatorElement] at this
    · exact (Der G).mul_mem ((Der G).mul_mem ((Der G).mul_mem ha hb.2) ((Der G).inv_mem ha)) ((Der G).inv_mem hb.2)

theorem flat {x : G} (a : x ∈ DerivedGroupCentre G) (b : q x ∈ CentralIsogenyKernel H) : x ∈ CentralIsogenyKernel G := by
  refine ⟨a, mem_iInf.2 fun m => mem_iInf.2 fun h => ?_⟩
  have := mem_iInf.1 (mem_iInf.1 b.2 _) (mx q e0 inj h)
  rw [← der q e0, ← Subgroup.map_commutator, ← IsoP.map_cl] at this
  obtain ⟨y, hy, r⟩ := this
  exact same q inj (topologicalClosure_minimal _ (h.1.2.2.trans h.1.2.1.le) (CentreP.closedD G) hy) a.2 r ▸ hy

include s

theorem good [(DerivedGroupCentre G).Normal] [(DerivedGroupCentre H).Normal] {X : Subgroup (CircleCharacters (DerivedGroupCentre H))} (g : Good X) :
    ∃ X' : Subgroup (CircleCharacters (DerivedGroupCentre G)), Good X' ∧ ∀ x ∈ ann X', x ∈ DerivedGroupCentre G ∧ q x ∈ ann X := by
  have mem (a : DerivedGroupCentre G) : q a ∈ DerivedGroupCentre H := (zk q e0 inj a.2.2).1 a.2
  let f : DerivedGroupCentre G →* DerivedGroupCentre H := (q.toMonoidHom.comp (DerivedGroupCentre G).subtype).codRestrict _ mem
  have cf : Continuous f := (q.continuous.comp continuous_subtype_val).subtype_mk _
  have bf : Bijective f := ⟨fun a b h => Subtype.ext (same q inj a.2.2 b.2.2 (congrArg Subtype.val h)), fun y => by
    obtain ⟨x, hx, r⟩ := (der q e0).ge y.2.2
    have r : q x = y := r
    exact ⟨⟨x, (zk q e0 inj hx).2 (r ▸ y.2)⟩, Subtype.ext r⟩⟩
  let φ := MulEquiv.ofBijective f bf
  obtain ⟨e, he⟩ : ∃ e : CircleCharacters (DerivedGroupCentre H) ≃* CircleCharacters (DerivedGroupCentre G), ∀ χ (a : DerivedGroupCentre G), e χ a = χ ⟨q a, mem a⟩ :=
    ⟨⟨⟨fun χ => χ.comp φ.toMonoidHom, fun χ => χ.comp φ.symm.toMonoidHom, fun χ => MonoidHom.ext fun a => congrArg χ (φ.apply_symm_apply a),
      fun χ => MonoidHom.ext fun a => congrArg χ (φ.symm_apply_apply a)⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hm (Y : Subgroup (CircleCharacters (DerivedGroupCentre H))) (y) : e y ∈ Y.comap e.symm.toMonoidHom ↔ y ∈ Y := by
    show e.symm (e y) ∈ Y ↔ _
    rw [e.symm_apply_apply]
  have ae := OpenP.act_e q e mem he
  refine ⟨X.comap e.symm.toMonoidHom, ⟨FlatP.closed_A, inf_le_left, fun χ m => ?_, fun t ht => ?_⟩, ?_⟩
  · obtain ⟨ψ, rfl⟩ := e.surjective χ
    exact ((g.2.2.1 ψ ((hm X ψ).1 m)).comp cf).congr fun a => (he ψ a).symm
  · obtain ⟨Y, l, c, st, n, U, θ, pc, pr⟩ := g.2.2.2 (t.image e.symm) fun χ m => by
      obtain ⟨ψ, k, rfl⟩ := Finset.mem_image.1 m
      exact ht ψ k
    refine ⟨Y.comap e.symm.toMonoidHom, comap_mono l, fun χ m => c _ (Finset.mem_image_of_mem _ m), fun x χ m => ?_, n, fun k => pre q (U k), fun k y => e (θ k (e.symm y)),
      fun k => OpenP.piece q e mem he (fun x hx => e0.ge hx) (hm Y) (pc k), fun χ m => ?_⟩
    · obtain ⟨ψ, rfl⟩ := e.surjective χ
      rw [ae, hm]
      exact st _ _ ((hm Y ψ).1 m)
    · obtain ⟨ψ, rfl⟩ := e.surjective χ
      have m := (hm Y ψ).1 m
      refine Eq.trans ?_ (congrArg e (pr ψ m))
      rw [map_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      obtain ⟨_, _, -, -, -, eqv⟩ := pc k
      refine Eq.trans ?_ (e.map_finprod _).symm
      refine finprod_eq_of_bijective (fun x : G ⧸ pre q (U k) => (q x.out : H ⧸ U k)) ⟨fun x y h => ?_, fun y => ?_⟩ fun x => ?_
      · rw [← x.out_eq', ← y.out_eq']
        refine QuotientGroup.eq.2 (mem_pre.2 ?_)
        rw [map_mul, map_inv]
        exact QuotientGroup.eq.1 h
      · obtain ⟨x, r⟩ := s y.out
        refine ⟨x, Eq.trans (QuotientGroup.eq.2 ?_) (QuotientGroup.out_eq' y)⟩
        rw [← r, ← map_inv, ← map_mul]
        exact QuotientGroup.eq.1 (QuotientGroup.out_eq' (x : G ⧸ pre q (U k)))
      · obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (U k) (q x.out)
        show act x.out (e (θ k (e.symm (act x.out⁻¹ (e ψ))))) = _
        rw [ae, ae, e.symm_apply_apply, hu, mul_inv_rev, ← FlatP.act_act u.1⁻¹, (eqv _ (st _ _ m)).2.2.1 _ (inv_mem u.2), FlatP.act_act, mul_inv_cancel_right, map_inv]
  · rintro _ ⟨a, ha, rfl⟩
    refine ⟨a.2, ⟨q a, mem a⟩, mem_iInf.2 fun χ => mem_iInf.2 fun m => ?_, rfl⟩
    exact (he χ a).symm.trans (mem_iInf.1 (mem_iInf.1 ha (e χ)) ((hm X χ).2 m))

end Cover
end MainClauses.ArithmeticGeometry.Name

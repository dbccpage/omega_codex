import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Steps

set_option autoImplicit false

noncomputable section

open Filter Topology Function Finset
open GeneralLinearForms.Unique (Cpt componentMapKernel Normalises)

namespace MainClauses.ArithmeticGeometry.Name
namespace Hilbert

theorem cob {I : Type} (σ : Equiv.Perm I) (p : ℕ) (hp : p ≠ 0) (m : I → ℤ) (h : ∀ i, ∑ j ∈ range p, m ((σ ^ j) i) = 0) :
    ∃ t : I → ℤ, (∀ i, t (σ i) = t i + m i) ∧ ∀ i i', (∀ j : ℕ, m ((σ ^ j) i) = m ((σ ^ j) i')) → t i = t i' := by
  refine ⟨fun i => (-∑ n ∈ range p, ∑ j ∈ range n, m ((σ ^ j) i)) / p, fun i => ?_, fun i i' e => by simp only [e]⟩
  have h1 : ∀ n, ∑ j ∈ range n, m ((σ ^ j) (σ i)) = ∑ j ∈ range (n + 1), m ((σ ^ j) i) - m i := by
    intro n
    rw [Finset.sum_range_succ']
    simp [pow_succ]
  have h2 := Finset.sum_range_succ' (fun n => ∑ j ∈ range n, m ((σ ^ j) i)) p
  have h3 := Finset.sum_range_succ (fun n => ∑ j ∈ range n, m ((σ ^ j) i)) p
  beta_reduce at h2 h3 ⊢
  rw [Finset.sum_range_zero] at h2
  have h4 := h i
  rw [← Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.2 hp)]
  congr 1
  simp only [h1, Finset.sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  linarith

section
variable {G I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Fintype I]

structure Basis (W : Subgroup G) (α : G →* Equiv.Perm I) (θ : I → G → Circle) : Prop where
  isOpen : IsOpen (W : Set G)
  fix : ∀ g i, α g i = i ↔ g ∈ W
  cont : ∀ i, ContinuousOn (θ i) W
  one : ∀ i, θ i 1 = 1
  mul : ∀ i, ∀ w ∈ W, ∀ w' ∈ W, θ i (w * w') = θ i w * θ i w'
  conj : ∀ i, ∀ w ∈ W, ∀ g, θ (α g i) w = θ i (g⁻¹ * w * g)

variable {W : Subgroup G} {α : G →* Equiv.Perm I} {θ : I → G → Circle}

theorem extend (b : Basis W α θ) (V : Subgroup G) (t : I → ℤ) (ht : ∀ v ∈ V, ∀ i, t (α v i) = t i) :
    ∃ ψ : V →ₜ* Circle, ∀ v : V, v.1 ∈ W → ψ v = ∏ i, θ i v ^ t i := by
  let S : Setoid I := ⟨fun i j => ∃ v ∈ V, α v i = j, fun i => ⟨1, V.one_mem, by simp⟩,
    fun ⟨v, hv, e⟩ => ⟨v⁻¹, V.inv_mem hv, by simp [← e]⟩, fun ⟨v, hv, e⟩ ⟨u, hu, e'⟩ => ⟨u * v, V.mul_mem hu hv, by simp [e, e']⟩⟩
  obtain ⟨r, hr, hr'⟩ : ∃ r : I → I, (∀ i, ∃ v ∈ V, α v (r i) = i) ∧ ∀ v ∈ V, ∀ i, r (α v i) = r i :=
    ⟨fun i => (Quotient.mk S i).out, fun i => Quotient.exact (Quotient.out_eq (Quotient.mk S i)), fun v hv i =>
      congrArg Quotient.out (Quotient.sound (s := S) ⟨v, hv, rfl⟩ : Quotient.mk S i = Quotient.mk S (α v i)).symm⟩
  choose c _ hc using hr
  have hW : ∀ (v : V) i, (c (α v i))⁻¹ * v * c i ∈ W := fun v i => by
    refine (b.fix _ (r i)).1 ?_
    rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hc, Equiv.Perm.inv_eq_iff_eq]
    have := hc (α v i)
    rw [hr' v v.2] at this
    exact this.symm
  let f : V →* Circle := MonoidHom.mk' (fun v => ∏ i, θ (r i) ((c (α v i))⁻¹ * v * c i) ^ t i) fun u v => by
    rw [← Equiv.prod_comp (α v) fun i => θ (r i) ((c (α u i))⁻¹ * u * c i) ^ t i, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hr' v v.2, ht v v.2, ← mul_zpow, ← b.mul _ _ (hW u _) _ (hW v _)]
    congr 2
    simp [mul_assoc]
  have hf : ∀ v : V, v.1 ∈ W → f v = ∏ i, θ i v ^ t i := fun v hv => by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [(b.fix _ i).2 hv, ← b.conj _ _ hv, hc]
  refine ⟨⟨f, continuous_of_continuousAt_one f ?_⟩, hf⟩
  have hn : (W : Set G) ∈ 𝓝 ((1 : V) : G) := b.isOpen.mem_nhds W.one_mem
  have h1 : ContinuousAt (fun v : V => ∏ i, θ i v ^ t i) 1 :=
    tendsto_finsetProd _ fun i _ => (ContinuousAt.comp (g := θ i) (f := Subtype.val) ((b.cont i).continuousAt hn) continuous_subtype_val.continuousAt).zpow (t i)
  refine h1.congr ?_
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hn] with v hv using (hf v hv).symm

omit [IsTopologicalGroup G] in
theorem prod_conj (b : Basis W α θ) (m : I → ℤ) {x : G} (hx : x ∈ W) (g : G) : ∏ i, θ i (g⁻¹ * x * g) ^ m i = ∏ i, θ i x ^ m ((α g)⁻¹ i) := by
  rw [← Equiv.prod_comp (α g) fun i => θ i x ^ m ((α g)⁻¹ i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [b.conj i x hx]
  simp

omit [IsTopologicalGroup G] in
theorem norm_pow (b : Basis W α θ) (N : Subgroup G) (hN : ∀ g, ∀ x ∈ N, g⁻¹ * x * g ∈ N) (hW : N ≤ W) (m : I → ℤ) (g : G) {x : G} (hx : x ∈ N) (n : ℕ) :
    ∃ y ∈ N, (g * x) ^ n = g ^ n * y ∧ ∏ i, θ i y ^ m i = ∏ i, θ i x ^ ∑ j ∈ range n, m (((α g)⁻¹ ^ j) i) := by
  induction n with
  | zero => exact ⟨1, N.one_mem, by simp, by simp [b.one]⟩
  | succ n ih =>
    obtain ⟨y, hy, e, e'⟩ := ih
    refine ⟨(g ^ n)⁻¹ * x * g ^ n * y, N.mul_mem (hN _ x hx) hy, ?_, ?_⟩
    · rw [pow_succ', e, pow_succ']
      simp [mul_assoc]
    · simp only [b.mul _ _ (hW (hN (g ^ n) x hx)) _ (hW hy), mul_zpow, Finset.prod_mul_distrib, Finset.sum_range_succ, zpow_add]
      rw [e', prod_conj b m (hW hx), map_pow, ← inv_pow, mul_comm]

theorem split (b : Basis W α θ) (N : Subgroup G) (hN : ∀ g, ∀ x ∈ N, g⁻¹ * x * g ∈ N) (hW : N ≤ W) (hb : ∀ χ : N →ₜ* Circle, ∃! m : I → ℤ, ∀ x, χ x = ∏ i, θ i x.val ^ m i)
    (V : Subgroup G) (hV : N ≤ V) (g : G) (p : ℕ) (η : V →ₜ* Circle) (hg : ∀ v ∈ V, g⁻¹ * v * g ∈ V) (hp : p ≠ 0) (hgp : g ^ p ∈ V) (hη : ∀ v x : V, x.1 = (g * v) ^ p → η x = 1) :
    ∃ ψ : V →ₜ* Circle, ∀ v x : V, v.1 ∈ N → x.1 = g⁻¹ * v * g → ψ x = ψ v * η v := by
  have uniq : ∀ m m' : I → ℤ, (∀ x ∈ N, ∏ i, θ i x ^ m i = ∏ i, θ i x ^ m' i) → m = m' := fun m m' e => by
    obtain ⟨χ, hχ⟩ := extend b N m fun v hv i => by rw [(b.fix v i).2 (hW hv)]
    exact (hb χ).unique (fun x => hχ x (hW x.2)) fun x => (hχ x (hW x.2)).trans (e x x.2)
  obtain ⟨m, hm, -⟩ := hb (η.comp ⟨Subgroup.inclusion hV, continuous_subtype_val.subtype_mk _⟩)
  replace hm : ∀ x : V, x.1 ∈ N → η x = ∏ i, θ i x ^ m i := fun x hx => hm ⟨x, hx⟩
  have inv : ∀ v ∈ V, ∀ i, m (α v i) = m i := fun v hv i => by
    have := uniq (fun i => m ((α v)⁻¹ i)) m fun x hx => by
      rw [← prod_conj b m (hW hx), ← hm ⟨x, hV hx⟩ hx]
      refine (hm ((⟨v, hv⟩ : V)⁻¹ * ⟨x, hV hx⟩ * ⟨v, hv⟩) (hN v x hx)).symm.trans ?_
      rw [map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul]
    simpa using (congrFun this (α v i)).symm
  have nrm := uniq (fun i => ∑ j ∈ range p, m (((α g)⁻¹ ^ j) i)) 0 fun x hx => by
    obtain ⟨y, hy, e, e'⟩ := norm_pow b N hN hW m g hx p
    have h1 := hη ⟨x, hV hx⟩ (⟨_, hgp⟩ * ⟨y, hV hy⟩) e.symm
    rw [map_mul, hη 1 ⟨_, hgp⟩ (by simp), one_mul, hm _ hy] at h1
    rw [← e']
    simpa using h1
  obtain ⟨t, ht, ht'⟩ := cob (α g)⁻¹ p hp m (congrFun nrm)
  have hgj : ∀ j : ℕ, ∀ v ∈ V, (g ^ j)⁻¹ * v * g ^ j ∈ V := fun j => by
    induction j with
    | zero => simp
    | succ j ih => intro v hv; simpa [pow_succ, mul_assoc] using hg _ (ih v hv)
  obtain ⟨ψ, hψ⟩ := extend b V t fun v hv i => ht' _ _ fun j => by
    rw [← inv _ (hgj j v hv) (((α g)⁻¹ ^ j) i), inv_pow, ← map_pow]
    generalize g ^ j = u
    simp
  refine ⟨ψ, fun v x hv e => ?_⟩
  rw [hψ x (hW (e ▸ hN g v hv)), hψ v (hW hv), hm v hv, e, prod_conj b t (hW hv), ← Finset.prod_mul_distrib]
  simp only [ht, zpow_add]
end

theorem descend (G Γ : Cpt) (γ : G →ₜ* Γ) (hs : Surjective γ) (hΓ : GeneralLinearForms.Unique.Hilbert Γ) (V : Subgroup G) (g : G) (p : ℕ) (η : V →ₜ* Circle) (hV : IsOpen (V : Set G)) (hg : Normalises g V)
    (hgV : g ∉ V) (hp : p.Prime) (hgp : g ^ p ∈ V) (hη : ∀ v x : V, x.1 = (g * v) ^ p → η x = 1) (hk : ∀ x, γ x = 1 → x ∈ V) (h1 : ∀ x : V, γ x = 1 → η x = 1) :
    ∃ ψ : V →ₜ* Circle, ∀ v x : V, x.1 = g⁻¹ * v * g → η v = ψ x / ψ v := by
  let U : Subgroup Γ := V.map γ.toMonoidHom
  have hU : ∀ x, γ x ∈ U ↔ x ∈ V := fun x => ⟨fun ⟨v, hv, e⟩ => by
    have e' : γ v = γ x := e
    simpa using V.mul_mem hv (hk (v⁻¹ * x) (by rw [map_mul, map_inv, e', inv_mul_cancel])), fun hx => ⟨x, hx, rfl⟩⟩
  have hq : IsQuotientMap γ := γ.continuous.isClosedMap.isQuotientMap γ.continuous hs
  have hUo : IsOpen (U : Set Γ) := hq.isOpen_preimage.1 (by rwa [show γ ⁻¹' (U : Set Γ) = V from Set.ext hU])
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hV).isCompact
  let δ : V →ₜ* U := ⟨MonoidHom.mk' (fun v => ⟨γ v, (hU _).2 v.2⟩) fun u v => Subtype.ext (map_mul γ u.1 v.1), (γ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hδ : ∀ v, (δ v).1 = γ v := fun _ => rfl
  have hδs : Surjective δ := fun ⟨_, v, hv, e⟩ => ⟨⟨v, hv⟩, Subtype.ext e⟩
  have hwd : ∀ u v : V, δ u = δ v → η u = η v := fun u v e => by
    have := h1 (u⁻¹ * v) (by rw [← hδ, map_mul, map_inv, e, inv_mul_cancel]; rfl)
    rwa [map_mul, map_inv, inv_mul_eq_one] at this
  choose s hs' using id hδs
  have hsδ : ∀ v, η (s (δ v)) = η v := fun v => hwd _ _ (hs' _)
  let ξ : U →ₜ* Circle := ⟨MonoidHom.mk' (fun u => η (s u)) fun u v => by
      rw [← map_mul]
      exact hwd _ _ (by rw [map_mul, hs', hs', hs']),
    (δ.continuous.isClosedMap.isQuotientMap δ.continuous hδs).continuous_iff.2 (η.continuous.congr fun v => (hsδ v).symm)⟩
  have hξ : ∀ v, ξ (δ v) = η v := hsδ
  obtain ⟨ψ, hψ⟩ := hΓ U (γ g) p ξ hUo (fun y => by
      obtain ⟨x, rfl⟩ := hs y
      rw [← map_inv, ← map_mul, ← map_mul, hU, hU]
      exact hg x) (fun h => hgV ((hU g).1 h)) hp (by rw [← map_pow]; exact (hU _).2 hgp) fun v x e => by
    obtain ⟨v, rfl⟩ := hδs v
    rw [hδ, ← map_mul, ← map_pow] at e
    have hx : (g * v) ^ p ∈ V := (hU _).1 (e ▸ x.2)
    rw [show x = δ ⟨_, hx⟩ from Subtype.ext e, hξ]
    exact hη v _ rfl
  refine ⟨ψ.comp δ, fun v x e => ?_⟩
  rw [← hξ]
  exact hψ (δ v) (δ x) (by rw [hδ, hδ, e, map_mul, map_mul, map_inv])

theorem main (G Γ : Cpt) [TotallyDisconnectedSpace Γ] (γ : G →ₜ* Γ) (hγ : GeneralLinearForms.Unique.Over γ) (hΓ : GeneralLinearForms.Unique.Hilbert Γ) {I : Type} [Fintype I] {W : Subgroup G} {α : G →* Equiv.Perm I} {θ : I → G → Circle}
    (b : Basis W α θ) (hb : ∀ χ : Subgroup.connectedComponentOfOne G →ₜ* Circle, ∃! m : I → ℤ, ∀ x, χ x = ∏ i, θ i x.val ^ m i) : GeneralLinearForms.Unique.Hilbert G := by
  intro V g p η hV hg hgV hp hgp hη
  have hk : ∀ x, x ∈ Subgroup.connectedComponentOfOne G ↔ γ x = 1 := fun x => ⟨fun hx => by
    have : γ x ∈ connectedComponent (γ 1) := γ.continuous.image_connectedComponent_subset 1 ⟨x, hx, rfl⟩
    rwa [map_one, connectedComponent_eq_singleton] at this, fun hx => hγ.2.isPreconnected.subset_connectedComponent (componentMapKernel γ).one_mem hx⟩
  have hle : ∀ H : Subgroup G, IsOpen (H : Set G) → Subgroup.connectedComponentOfOne G ≤ H := fun H hH x hx =>
    IsClopen.connectedComponent_subset ⟨H.isClosed_of_isOpen hH, hH⟩ H.one_mem hx
  have hg' : ∀ v ∈ V, g⁻¹ * v * g ∈ V := fun v hv => (hg _).1 (by simpa [mul_assoc] using hv)
  obtain ⟨ψ, hψ⟩ := split b _ (fun u x hx => (hk _).2 (by rw [map_mul, map_mul, (hk x).1 hx, map_inv, mul_one, inv_mul_cancel])) (hle W b.isOpen) hb V (hle V hV) g p η hg' hp.ne_zero hgp hη
  let c : V →ₜ* V := ⟨MonoidHom.mk' (fun v => ⟨g⁻¹ * v * g, hg' _ v.2⟩) fun u v => Subtype.ext (by simp [mul_assoc]),
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _⟩
  have hc : ∀ v, (c v).1 = g⁻¹ * v * g := fun _ => rfl
  let η' : V →ₜ* Circle := ⟨MonoidHom.mk' (fun v => ψ v * η v / ψ (c v)) fun u v => by
      simp only [map_mul]
      rw [div_mul_div_comm, mul_mul_mul_comm],
    (ψ.continuous.mul η.continuous).div' (ψ.continuous.comp c.continuous)⟩
  have hη' : ∀ v, η' v = ψ v * η v / ψ (c v) := fun _ => rfl
  obtain ⟨φ, hφ⟩ := descend G Γ γ hγ.1 hΓ V g p η' hV hg hgV hp hgp (fun v x e => by
      have h2 : c x = v * x * v⁻¹ := Subtype.ext (by
        have : g * v * x = x * (g * v) := by rw [e]; exact (Commute.self_pow _ _).eq
        rw [hc]
        calc g⁻¹ * x * g = g⁻¹ * (x * (g * v)) * (v : G)⁻¹ := by simp [mul_assoc]
          _ = _ := by rw [← this]; simp [mul_assoc])
      rw [hη', hη v x e, h2, map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul, mul_one, div_self'])
    (fun x hx => hle V hV ((hk x).2 hx)) fun x hx => by rw [hη', hψ x (c x) ((hk _).2 hx) rfl, div_self']
  refine ⟨⟨MonoidHom.mk' (fun v => ψ v * φ v) fun u v => by simp only [map_mul]; rw [mul_mul_mul_comm], ψ.continuous.mul φ.continuous⟩, fun v x e => ?_⟩
  have h3 := hφ v x e
  rw [hη', show c v = x from Subtype.ext e.symm] at h3
  show η v = ψ x * φ x / (ψ v * φ v)
  rw [← div_mul_div_comm, ← h3, mul_comm, div_mul_div_cancel, mul_div_cancel_left]

end Hilbert
end MainClauses.ArithmeticGeometry.Name

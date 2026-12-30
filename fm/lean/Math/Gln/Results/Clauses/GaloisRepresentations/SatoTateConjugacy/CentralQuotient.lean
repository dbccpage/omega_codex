import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.Steps
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.DerivedGroupInjective

set_option autoImplicit false

noncomputable section

open Function Subgroup
open GeneralLinearForms.Unique (Cpt G0 Der componentMapKernel mem_continuousHomKer_iff proj)
open GeneralLinearForms.Unique.Image (DerivedGroupCentre)

namespace MainClauses.ArithmeticGeometry.Name
namespace Cover

theorem torus {G H : Cpt} (q : G →ₜ* H) (s : Surjective q) (e0 : (G0 G).map q.toMonoidHom = G0 H) {ε : G} (qe : q ε = 1) (ker : ∀ g, q g = 1 → g = 1 ∨ g = ε)
    (t : Torus ⊤ ε) : Torus ⊤ (1 : H) := by
  obtain ⟨m0, -, -, W, n, a, θ, -, o, nor, free, th, bas⟩ := t
  have eW : ε ∈ W := GeneralLinearForms.Unique.CharacterStabilisers.G0_le o m0
  have rep (x y : G) (h : q x = q y) : y = x ∨ y = x * ε :=
    (ker (x⁻¹ * y) (by rw [map_mul, map_inv, h, inv_mul_cancel])).imp (fun k => (inv_mul_eq_one.1 k).symm) inv_mul_eq_iff_eq_mul.1
  have mW (x : G) : q x ∈ W.map q.toMonoidHom ↔ x ∈ W := ⟨fun ⟨y, hy, r⟩ => (rep y x r).elim (fun k => k ▸ hy) fun k => k ▸ mul_mem hy eW, mem_map_of_mem _⟩
  choose σ hσ using id s
  have th' (i) (x : G) (m : x ∈ W) : θ i (σ (q x)) = θ i x := (rep x _ (hσ _).symm).elim (congrArg _) fun k => by
    rw [k, ((th i).2.2 x m).1 ε eW, (th i).2.1, mul_one]
  have ae : a ⟨ε, trivial⟩ = 1 := Equiv.ext fun i => (free _ i).2 eW
  have a' (x y : (⊤ : Subgroup G)) (h : q x = q y) : a y = a x := (rep x y h).elim (fun k => congrArg a (Subtype.ext k)) fun k => by
    rw [show y = x * ⟨ε, trivial⟩ from Subtype.ext k, map_mul, ae, mul_one]
  let b : (⊤ : Subgroup H) →* Equiv.Perm (Fin n) := MonoidHom.mk' (fun h => a ⟨σ h, trivial⟩) fun x y => by
    rw [← map_mul]
    refine a' _ _ ?_
    show q (σ x * σ y) = q (σ (x * y))
    rw [map_mul, hσ, hσ, hσ]
  have qm : Topology.IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous s
  have back : q ⁻¹' (W.map q.toMonoidHom : Set H) = W := Set.ext mW
  have o' : IsOpen (W.map q.toMonoidHom : Set H) := qm.isOpen_preimage.1 (back ▸ o)
  refine ⟨one_mem _, fun g _ => .one_right g, mul_one _, W.map q.toMonoidHom, n, b, fun i h => θ i (σ h), le_top, o', fun g _ w m => ?_, fun g i => ?_,
    fun i => ⟨?_, ?_, fun w m => ?_⟩, fun χ _ => ?_⟩
  · obtain ⟨g, rfl⟩ := s g
    obtain ⟨w, rfl⟩ := s w
    rw [← map_inv, ← map_mul, ← map_mul]
    exact (mW _).2 (nor g trivial w ((mW w).1 m))
  · refine (free ⟨σ g, trivial⟩ i).trans ((mW _).symm.trans ?_)
    rw [hσ]
  · rw [qm.continuousOn_isOpen_iff o', back]
    exact (th i).1.congr (th' i)
  · show θ i (σ 1) = 1
    rw [← qe, th' i ε eW, (th i).2.1]
  · obtain ⟨w, rfl⟩ := s w
    have m := (mW w).1 m
    refine ⟨fun w' m' => ?_, fun g => ?_⟩
    · obtain ⟨w', rfl⟩ := s w'
      have m' := (mW w').1 m'
      show θ i (σ (q w * q w')) = θ i (σ (q w)) * θ i (σ (q w'))
      rw [← map_mul, th' i _ (mul_mem m m'), th' i _ m, th' i _ m', ((th i).2.2 w m).1 w' m']
    · have k : g.1⁻¹ * q w * g.1 = q ((σ g)⁻¹ * w * σ g) := by rw [map_mul, map_mul, map_inv, hσ]
      show θ (a ⟨σ g, trivial⟩ i) (σ (q w)) = θ i (σ (g.1⁻¹ * q w * g.1))
      rw [k, th' _ _ m, th' _ _ (nor _ trivial w m), ((th i).2.2 w m).2]
  · let r := GeneralLinearForms.Unique.QuotP.res q (G0 G) (G0 H) fun x m => e0.le (mem_map_of_mem _ m)
    have hr (x) : (r x).1 = q x := rfl
    refine (existsUnique_congr fun m => ?_).1 (bas (χ.comp r) fun x k => (congrArg χ (Subtype.ext ((hr x).trans (k ▸ qe)))).trans (map_one χ))
    have k (x : G0 G) : ∏ i, θ i (σ (r x).1) ^ m i = ∏ i, θ i x.1 ^ m i := Finset.prod_congr rfl fun i _ => by
      rw [hr, th' i _ (GeneralLinearForms.Unique.CharacterStabilisers.G0_le o x.2)]
    refine ⟨fun h y => ?_, fun h x => (h (r x)).trans (k x)⟩
    obtain ⟨x, hx, e⟩ := e0.ge y.2
    obtain rfl : r ⟨x, hx⟩ = y := Subtype.ext e
    exact (h _).trans (k _).symm

open GeneralLinearForms.Unique GeneralLinearForms.Unique.Image in
theorem t_good : St_good := s_good t_dual t_flat (s_order t_char t_centre (s_square t_centre s_two)) s_eig (s_sylow t_real) s_mix

theorem quot {G : Cpt} {ε : G} (cen : ∀ g, Commute g ε) (sq : ε * ε = 1) : ∃ (H : Cpt) (q : G →ₜ* H), Surjective q ∧ ∀ g, q g = 1 ↔ g = 1 ∨ g = ε := by
  let N : Subgroup G := ⟨⟨⟨{1, ε}, by rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp [sq]⟩, .inl rfl⟩, by
    rintro _ (rfl | rfl)
    · exact .inl inv_one
    · exact .inr (inv_eq_of_mul_eq_one_right sq)⟩
  have : N.Normal := ⟨by
    rintro _ (rfl | rfl) g
    · exact .inl (by simp)
    · exact .inr (cen g).mul_inv_cancel⟩
  exact ⟨G.quot N ((Set.finite_singleton ε).insert 1).isClosed, proj N, QuotientGroup.mk_surjective, fun g => QuotientGroup.eq_one_iff g⟩

end Cover

theorem s_cover (hilbert : St_hilbert) : St_cover := fun G Γ _ _ γ ε η d ρ ov hi t hη c => by
  have cen (g : G) : Commute g ε := t.2.1 g trivial
  obtain ⟨H, q, s, ker⟩ := Cover.quot cen t.2.2.1
  have k1 (g) := (ker g).1
  obtain ⟨δ, hδ⟩ := GeneralLinearForms.Unique.QuotP.lift q s γ fun g m => (k1 g m).elim (fun k => k ▸ one_mem _) fun k => k ▸ (Cover.kr_eq_identityComponent ov).ge t.1
  obtain ⟨im, ov'⟩ := GeneralLinearForms.Unique.QuotP.onto (p := .id Γ) s surjective_id hδ (fun x k => ⟨1, map_one q, (map_one γ).trans (Eq.symm k)⟩) ov
  have e0 : (G0 G).map q.toMonoidHom = G0 H := by
    rw [← Cover.kr_eq_identityComponent ov, ← Cover.kr_eq_identityComponent ov']
    exact SetLike.coe_injective im
  have inj : ∀ x ∈ Der G, q x = 1 → x = 1 := fun x m h => (k1 x h).resolve_right fun k => by
    rw [← k, mem_continuousHomKer_iff.1 (Cover.kills η m)] at hη
    norm_num at hη
  have hH := hilbert H Γ δ ov' hi (Cover.torus q s e0 ((ker ε).2 (.inr rfl)) k1 t)
  obtain ⟨n1, n2, -⟩ := GeneralLinearForms.Unique.t_centre.2 H
  obtain f | ⟨i, p⟩ := c
  · obtain ⟨X, g, an⟩ := GeneralLinearForms.Unique.t_flat H hH
    obtain ⟨X', g', an'⟩ := Cover.good q s e0 inj g
    exact ⟨X', g', fun x m => f (Cover.flat q e0 inj (an' x m).1 (an.le (an' x m).2))⟩
  · obtain ⟨τ, i', p', v⟩ := Cover.descend q s k1 cen t.2.2.1 η hη i
    obtain ⟨X, g, an⟩ := (Cover.t_good H d τ i').2 hH (p.imp_left p')
    obtain ⟨X', g', an'⟩ := Cover.good q s e0 inj g
    exact ⟨X', g', fun x m => (v x (an' x m).1.2).symm.trans (an (an' x m).2)⟩

end MainClauses.ArithmeticGeometry.Name

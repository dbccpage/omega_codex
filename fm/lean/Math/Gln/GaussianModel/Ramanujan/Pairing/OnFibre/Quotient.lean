import Gln.GaussianModel.Ramanujan.Pairing.OnFibre.Tor

noncomputable section
namespace RamanujanBound.Pairing.Value
open CategoryTheory Limits Axes Function TensorProduct Variety

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] {k : Type} [Field k] {X : Variety k} [Algebra X.A B] {I J : Ideal X.A}
  {N : GrMod 𝒜 (ModuleCat.{0} R)} {S T S' T' : Type} [AddCommGroup S] [Module X.A S] [AddCommGroup T] [Module X.A T] [AddCommGroup S'] [Module X.A S']
  [AddCommGroup T'] [Module X.A T'] {φ : S →ₗ[X.A] T}

structure IsQuotient (J : Ideal X.A) (φ : S →ₗ[X.A] T) : Prop where
  kills : ∀ a ∈ J, ∀ t : T, a • t = 0
  surj : X.SurjOn .univ φ
  ker (x : X.Point) {m} : φ m = 0 → ∃ a ∉ x.ideal, a • m ∈ J • (⊤ : Submodule X.A S)

namespace IsQuotient

theorem of_comp {ψ : T →ₗ[X.A] T'} (h : IsQuotient J (ψ ∘ₗ φ)) (s : X.SurjOn .univ φ) : IsQuotient J ψ := by
  refine ⟨h.kills, h.surj.of_comp, fun x t z => ?_⟩
  obtain ⟨a, n, m, e⟩ := surjOn_iff.1 s x trivial t
  obtain ⟨b, n', l⟩ := h.ker x (m := m) (by simp [e, z])
  exact ⟨b * a, x.isPrime.mul_notMem n' n, by rw [mul_smul, ← e, ← map_smul]; exact Submodule.smul_top_le_comap_smul_top J φ l⟩

variable (h : IsQuotient J φ)

def lift : S ⧸ J • (⊤ : Submodule X.A S) →ₗ[X.A] T := Submodule.liftQ _ φ (Submodule.smul_le.2 fun a m _ _ => (map_smul ..).trans (h.kills a m _))

theorem isoOn : X.IsoOn .univ h.lift := isoOn_iff.2 ⟨injOn_iff.2 fun x _ => (Submodule.mkQ_surjective _).forall.2 fun _ z =>
  (h.ker x z).imp fun _ e => ⟨e.1, (Submodule.Quotient.mk_eq_zero _).2 e.2⟩, .of_comp (f := Submodule.mkQ _) h.surj⟩

include h

theorem flatOn {Z} (flat : X.FlatOn Z S) (e : J = ⊥) : X.FlatOn Z T :=
  (IsoOn.flatOn_iff (f := φ) (isoOn_iff.2 ⟨injOn_iff.2 fun x _ _ z => by simpa [e] using h.ker x z, h.surj.mono (by simp)⟩)).1 flat

theorem flatOver (flat : X.FlatOn (X.zeros J) S) (i : Tot N →ₗ[X.A] T) (p : T →ₗ[X.A] Tot N) (e : p ∘ₗ i = .id) : FlatOver J N := fun U V f l inj => by
  have a : Injective ((J • (⊤ : Submodule X.A S)).mkQ.rTensor V) := (injective_iff_map_eq_zero _).2 fun t z => by
    obtain ⟨t, rfl⟩ := (rTensor_exact V (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _) t).1 z
    clear z
    induction t with
    | add _ _ a b => simp [a, b]
    | tmul t v =>
      exact Submodule.smul_induction_on (p := (· ⊗ₜ v = 0)) t.2 (fun a m _ _ => smul_tensor_eq_zero (l m) (_ ⊗ₜ v)) fun _ _ a b => by
        rw [add_tmul, a, b, add_zero]
  have b : X.InjOn .univ (f.hom.lTensor T) := .of_comp_right (f := φ.rTensor U) (by
    rw [LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor, show φ = h.lift ∘ₗ Submodule.mkQ _ from rfl, LinearMap.rTensor_comp]
    exact ((h.isoOn.rTensor V).inj.comp (.of_injective a)).comp (injOn_of_flatOn flat f l inj)) (h.surj.rTensor U)
  refine .of_comp (g := i.rTensor V) ?_
  rw [LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor]
  exact b.comp (.of_injective (LeftInverse.injective (g := p.rTensor U) fun t => by simp [← LinearMap.rTensor_comp_apply, e]))

theorem summand (i : S' →ₗ[X.A] S) (p : S →ₗ[X.A] S') (i' : T' →ₗ[X.A] T) (p' : T →ₗ[X.A] T') (e : ∀ m, p (i m) = m) (e' : ∀ m, p' (i' m) = m)
    (c : ∀ m, φ (i (p m)) = i' (p' (φ m))) : IsQuotient J (p' ∘ₗ φ ∘ₗ i) where
  kills a m t := by rw [← e' t, ← map_smul, h.kills a m, map_zero]
  surj := surjOn_iff.2 fun x _ t => let ⟨a, n, m, w⟩ := surjOn_iff.1 h.surj x trivial (i' t); ⟨a, n, p m, by simp [c, e', w]⟩
  ker x m z := (h.ker x (m := i m) (by rw [← e m, c]; exact (congrArg i' z).trans (map_zero _))).imp fun _ w =>
    ⟨w.1, by simpa [e] using Submodule.smul_top_le_comap_smul_top J p w.2⟩

end IsQuotient

variable (N) in
theorem exists_untwist (g : G) : ∃ θ : Tot (N.twist g) ≃ₗ[R] Tot N, (∀ a m, θ (Tot.of _ a m) = Tot.of N (a + g) m) ∧ ∀ (x : B) t, θ (x • t) = x • θ t := by
  let θ := Tot.desc (N.twist g) fun a => Tot.of N (a + g)
  have h a m : θ (Tot.of _ a m) = Tot.of N (a + g) m := Tot.desc_of ..
  have part a t : Tot.of N _ (Tot.part N (a + g) (θ t)) = θ (Tot.of _ a (Tot.part _ a t)) := by
    induction t using Tot.induction with
    | add _ _ a b => simp only [map_add, a, b]
    | of b m => rw [Tot.of_part_of, h, Tot.of_part_of, apply_ite θ, h]; simp
  have inj : Injective θ := fun s t e => tot_ext fun a => Tot.of_injective N (a + g) <|
    (h ..).symm.trans ((part a s).symm.trans (by rw [e]; exact (part a t).trans (h ..)))
  have onto t : t ∈ θ.range := Tot.induction ((add_right_surjective g).forall.2 fun a m => ⟨_, h a m⟩) (fun _ _ => add_mem) t
  refine ⟨.ofBijective θ ⟨inj, onto⟩, h, fun x t => ?_⟩
  change θ _ = x • θ t
  induction t using Tot.induction with
  | add _ _ a b => simp only [smul_add, map_add, a, b]
  | of a m =>
    induction x using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add _ _ a b => simp only [add_smul, map_add, a, b]
    | homogeneous x => rw [Tot.smul_of _ x.2 rfl, h, h, Tot.smul_of N x.2 (add_assoc ..).symm]

variable (X N) in
theorem nonempty_untwist (g : G) : Nonempty (Tot (N.twist g) ≃ₗ[X.A] Tot N) :=
  let ⟨θ, _, h⟩ := exists_untwist N g; ⟨{ θ with map_smul' a := h (algebraMap X.A B a) }⟩

variable [BigLength R] (β : 𝔸.Base X)

theorem IsQuotient.nonempty_iso [X.Homog J] {N'} {f : N ⟶ N'} (h : IsQuotient J (lin X f)) (g g₀ : X.G) :
    Nonempty ((sheaf 𝔸 R).obj ((β.times R ((X.O.quot J).twist g)).obj (N.twist (β.deg g₀))) ≅ (sheaf 𝔸 R).obj (N'.twist (β.deg (g + g₀)))) := by
  obtain ⟨θ, o, s⟩ := exists_untwist N (β.deg g₀)
  obtain ⟨θ', o', s'⟩ := exists_untwist N' (β.deg (g + g₀))
  let e : _ ≃ₗ[X.A] _ := { θ with map_smul' a := s (algebraMap X.A B a) }
  let e' : _ ≃ₗ[X.A] _ := { θ' with map_smul' a := s' (algebraMap X.A B a) }
  obtain ⟨φ, iso, w⟩ : ∃ φ : Tot (N.twist (β.deg g₀)) ⊗[X.A] (X.A ⧸ J) →ₗ[X.A] _, X.IsoOn .univ φ ∧
      ∀ t a, θ' (φ (t ⊗ₜ J.mkQ a)) = algebraMap X.A B a • Tot.map f (θ t) :=
    ⟨e'.symm.toLinearMap ∘ₗ h.lift ∘ₗ (e.rTensor _ ≪≫ₗ tensorQuotEquivQuotSMul _ J).toLinearMap,
      (IsoOn.of_bijective e'.symm.bijective).comp (h.isoOn.comp (.of_bijective (LinearEquiv.bijective _))), fun t a =>
      (e'.apply_symm_apply _).trans ((congrArg h.lift (tensorQuotEquivQuotSMul_tmul_mk J (e t) a)).trans ((lin X f).map_smul a _))⟩
  obtain ⟨u, hu⟩ := β.exists_desc (V := (X.O.quot J).twist g) φ
    (fun c t => J.mkQ_surjective.forall.2 fun a => θ'.injective (by rw [θ'.map_smul, w, w, θ.map_smul, (Tot.map f).map_smul, smul_comm]))
    (fun x t => J.mkQ_surjective.forall.2 fun a => θ'.injective (by rw [s', w, w, s, Tot.map_smul, ← mul_smul, Algebra.commutes, mul_smul])) (by
      rintro a m b _ ⟨x, hx, rfl⟩
      exact ⟨_, θ'.injective ((o' ..).trans ((Tot.smul_of N' (β.mem hx) (by simp only [map_add]; abel) (f.app _ m)).symm.trans
        (.trans (by rw [o, Tot.map_of]) (w _ x).symm)))⟩)
  have := isIso_sheaf β u (by
    rw [show lin X u = φ ∘ₗ (elementsTimesBaseEquiv β _ _).toLinearMap from LinearMap.ext hu]; exact iso.comp (.of_bijective (LinearEquiv.bijective _)))
  exact ⟨asIso ((sheaf 𝔸 R).map u)⟩

variable {β} {𝔅 : Type} [BooleanAlgebra 𝔅] (e : β.ColourSections J 𝔅)

variable (N) in
def Restricts (y : X.Point) (v : X.G → 𝔅 → ℝ) : Prop := ∃ (N' : _) (f : N ⟶ N'), IsQuotient y.ideal (lin X f) ∧
  ∀ g, ∃ s : X.Form, s.val ∉ y.ideal ∧ Has₀ e (N'.twist (β.deg (g + s.deg))) (v (g + s.deg))

variable {e} in
theorem agrees_twist [IsNoetherianRing X.A] {l : X.Mod → 𝔅 → ℝ} (add : Variety.IsAdditive (X.zeros I) l) (le : J ≤ I)
    (h : ∀ y ∈ X.zeros I, Restricts N e y fun g => l (y.sheaf.twist g)) (g₀ : X.G) : Agrees I (N.twist (β.deg g₀)) e fun V => l (V.twist g₀) := by
  refine ⟨⟨fun z => add.null z, fun f g o => add.exact (Mod.twistMap f g₀) (Mod.twistMap g g₀) ⟨o.1, o.2⟩⟩, fun {y} g m => ?_⟩
  obtain ⟨N', f, q, v⟩ := h y m
  obtain ⟨s, n, v⟩ := v (g + g₀)
  rw [add_right_comm] at v
  have i : Mod.Like .univ (y.sheaf.twist (g + s.deg + g₀)) ((y.sheaf.twist (g + s.deg)).twist g₀) :=
    .of_isoOn ⟨.id, fun m => y.sheaf.mem_of_eq m (by abel)⟩ (.of_bijective bijective_id)
  exact ⟨s, n, i.apply_eq add (on_zeros (le_trans (α := Ideal X.A) m Ideal.annihilator_quotient.ge)) ▸
    v.of_sheaf (β.kills_times (fun _ a => Module.mem_annihilator.1 (Ideal.annihilator_quotient.ge (m (le a)))) _) (q.nonempty_iso β _ g₀).some.symm⟩

end RamanujanBound.Pairing.Value

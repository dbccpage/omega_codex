import Gln.GaussianModel.Ramanujan.Tube.FormalScheme.Foliations.Defs
import Gln.GaussianModel.Ramanujan.Tube.FormalScheme.Foliations.Completion

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace RamanujanBound.Tube.Leaves
variable {k R S T : Type} [Field k] {e d : ℕ} (ℒ : Leaves k e d) [CommRing R] [Algebra k R]
  [CommRing S] [Algebra k S] [Algebra.FiniteType k S] [CommRing T] [Algebra k T] [Algebra.FiniteType k T]

abbrev Fn : Type := AdicCompletion ℒ.I (Ring k e d)

def of : Ring k e d →ₐ[k] ℒ.Fn := IsScalarTower.toAlgHom ..

def y (i : Fin e) : ℒ.Fn := ℒ.of (.X (.inl i))

def Near (a b : ℒ.Fn →ₐ[k] S) : Prop := ℒ.Rel (a.comp ℒ.of) (b.comp ℒ.of)

variable {ℒ} {a b c : ℒ.Fn →ₐ[k] S}

theorem near_self : ℒ.Near a a ↔ ∀ f ∈ ℒ.I, IsNilpotent (a (ℒ.of f)) := ℒ.rel_self

theorem near_proj (n : ℕ) : ℒ.Near (CompletedPolynomialRing.proj k ℒ.I n) (CompletedPolynomialRing.proj k ℒ.I n) :=
  near_self.2 fun f m => by simpa [of] using CompletedPolynomialRing.isNilpotent_mk n m

theorem exists_comp_of {a : Ring k e d →ₐ[k] S} (h : ℒ.Rel a a) : ∃ b : ℒ.Fn →ₐ[k] S, b.comp ℒ.of = a :=
  (CompletedPolynomialRing.exists_algHom a (ℒ.rel_self.1 h)).imp fun _ => AlgHom.ext

namespace Near

theorem symm (h : ℒ.Near a b) : ℒ.Near b a := ℒ.symm h
theorem trans (h : ℒ.Near a b) (h' : ℒ.Near b c) : ℒ.Near a c := ℒ.trans h h'
theorem left (h : ℒ.Near a b) : ℒ.Near a a := h.trans h.symm
theorem map (h : ℒ.Near a b) (g : S →ₐ[k] T) : ℒ.Near (g.comp a) (g.comp b) := ℒ.map g h

theorem nil (h : ℒ.Near a b) (f : ℒ.Fn) : IsNilpotent (a f - b f) :=
  let q := Ideal.Quotient.mk (nilradical S)
  Ideal.Quotient.eq.1 <| CompletedPolynomialRing.hom_ext (q.comp a.toRingHom) (q.comp b.toRingHom) (fun f m => (near_self.1 h.left f m).map q)
    (fun f => Ideal.Quotient.eq.2 (ℒ.nil h f)) f

theorem unique (h : ℒ.Near a b) (e : ∀ i, a (ℒ.y i) = b (ℒ.y i)) : a = b :=
  AlgHom.ext (CompletedPolynomialRing.hom_ext a.toRingHom b.toRingHom (near_self.1 h.left) (AlgHom.congr_fun (ℒ.unique h e)))

theorem move (h : ℒ.Near a a) {z : Fin e → S} (nil : ∀ i, IsNilpotent (z i - a (ℒ.y i))) : ∃ b, ℒ.Near a b ∧ ∀ i, b (ℒ.y i) = z i := by
  obtain ⟨b, r, e⟩ := ℒ.exists_rel h nil
  obtain ⟨b, rfl⟩ := exists_comp_of (ℒ.trans (ℒ.symm r) r)
  exact ⟨b, r, fun i => (e i).trans (add_sub_cancel ..)⟩

end Near

namespace Invariants
variable (ℛ : ℒ.Invariants R)

theorem ev_map (g : S →ₐ[k] T) {a b} (h h') (e : g.comp a = b) (f : R) : g (ℛ.ev a h f) = ℛ.ev b h' f := by
  subst e
  exact (ℛ.ev_comp ..).symm

theorem ev_factor {m n : ℕ} (l : m ≤ n) :
    (Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right l)).comp (ℛ.ev _ (near_proj n)) = ℛ.ev _ (near_proj m) := AlgHom.ext fun f =>
  ℛ.ev_map (Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right l)) (near_proj n) (near_proj m) (AlgHom.ext fun f => by simp [of]) f

def incl : R →ₐ[k] ℒ.Fn := AdicCompletion.liftAlgHom _ (fun n => ℛ.ev _ (near_proj n)) ℛ.ev_factor

theorem ev_eq_comp (h : ℒ.Rel (a.comp ℒ.of) (a.comp ℒ.of)) : ℛ.ev _ h = a.comp ℛ.incl := by
  obtain ⟨n, g, rfl⟩ := CompletedPolynomialRing.exists_factor a (near_self.1 h)
  exact AlgHom.ext fun f => (ℛ.ev_comp g _ (near_proj n) h f).trans (congrArg g
    (AdicCompletion.evalₐ_liftAlgHom ℒ.I (fun n => ℛ.ev _ (near_proj n)) ℛ.ev_factor n f).symm)

theorem eq_zero_of_near {f : R} (H : ∀ (S : Type) [CommRing S] [Algebra k S] [Algebra.FiniteType k S] (a : _ →ₐ[k] S),
    ℒ.Near a a → a (ℛ.incl f) = 0) : f = 0 := ℛ.eq_zero fun S _ _ _ a h => by
  obtain ⟨a, rfl⟩ := exists_comp_of h
  rw [ev_eq_comp]
  exact H S a h

theorem incl_injective : Function.Injective ℛ.incl :=
  (injective_iff_map_eq_zero _).2 fun f z => ℛ.eq_zero_of_near fun S _ _ _ a _ => by rw [z, map_zero]

theorem implicit {σ : Type} (G : ∀ (S : Type) [CommRing S] [Algebra k S] [Algebra.FiniteType k S], (ℒ.Fn →ₐ[k] S) → (σ → S) → Prop)
    (ex : ∀ (S : Type) [CommRing S] [Algebra k S] [Algebra.FiniteType k S] a, ℒ.Near a a → ∃! c, G S a c)
    (nat : ∀ (S T : Type) [CommRing S] [Algebra k S] [Algebra.FiniteType k S] [CommRing T] [Algebra k T] [Algebra.FiniteType k T]
      (g : S →ₐ[k] T) a b c, ℒ.Near (g.comp a) b → G S a c → G T b fun i => g (c i)) :
    ∃ ρ : σ → R, ∀ (S : Type) [CommRing S] [Algebra k S] [Algebra.FiniteType k S] a, ℒ.Near a a → G S a fun i => a (ℛ.incl (ρ i)) := by
  have (S : Type) [CommRing S] [Algebra k S] [Algebra.FiniteType k S] (a : _ →ₐ[k] S) (h : ℒ.Rel a a) : ∃ c b, b.comp ℒ.of = a ∧ G S b c := by
    obtain ⟨a, rfl⟩ := exists_comp_of h
    exact (ex S a h).exists.imp fun c g => ⟨a, rfl, g⟩
  choose c H using this
  have u (i : σ) := ℛ.exists_eq (fun S _ _ _ a h => c S a h i) fun S T _ _ _ _ _ _ g a b h h' r => by
    obtain ⟨a, rfl, u⟩ := H S a h
    obtain ⟨b, rfl, v⟩ := H T b h'
    exact congrFun ((ex T b h').unique v (nat S T g a b _ r u)) i
  choose ρ E using u
  refine ⟨ρ, fun S _ _ _ a h => ?_⟩
  obtain ⟨b, e, u⟩ := H S _ h
  convert nat S S (.id k S) b a _ (show ℒ.Rel (b.comp ℒ.of) _ by rwa [e]) u with i
  exact (AlgHom.congr_fun (ℛ.ev_eq_comp h) _).symm.trans (E i S _ h)

theorem apply_incl (h : ℒ.Near a b) (f : R) : a (ℛ.incl f) = b (ℛ.incl f) :=
  AlgHom.congr_fun ((ℛ.ev_eq_comp h.left).symm.trans ((ℛ.ev_eq _ _ h).trans (ℛ.ev_eq_comp h.symm.left))) f

end Invariants
end RamanujanBound.Tube.Leaves

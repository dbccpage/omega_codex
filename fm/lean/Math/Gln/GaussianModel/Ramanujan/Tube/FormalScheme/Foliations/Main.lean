import Gln.GaussianModel.Ramanujan.Tube.FormalScheme.Foliations.Slice
import Gln.GaussianModel.Ramanujan.Tube.FormalScheme.Foliations.PBases

set_option backward.isDefEq.respectTransparency false

namespace RamanujanBound.Tube.Leaves.Invariants
variable {k R S : Type} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] {e d : ℕ} {ℒ : Leaves k e d} [CommRing R] [Algebra k R]
  [CommRing S] [Algebra k S] [Algebra.FiniteType k S] (ℛ : ℒ.Invariants R) {J : Ideal R}
include p ℛ

theorem noetherian : IsNoetherianRing R := by
  obtain ⟨n, ρ, Φ, H⟩ := ℛ.exists_slice p
  have := isNoetherianRing_of_surjective _ _ Φ.toRingHom H.surjective
  exact isNoetherian_mk (Monotone.strictMono_of_injective (fun _ _ => Ideal.map_mono)
    (Ideal.map_injective_of_faithfullyFlat (B := Roots (p ^ (n + 1)) (ρ ^ p)))).wellFoundedGT

theorem finiteType (h : ℛ.ideal ≤ J.radical) : Algebra.FiniteType k (R ⧸ J) := by
  obtain ⟨n, ρ, Φ, H⟩ := ℛ.exists_slice p
  have := CharDvd.map p (algebraMap k (Roots (p ^ (n + 1)) (ρ ^ p)))
  have := finiteType_of_point ((Roots.map (Ideal.Quotient.mkₐ k J) _ fun _ => rfl).comp Φ)
    ((Roots.map_surjective (h := fun _ => rfl) (Ideal.Quotient.mkₐ_surjective k J)).comp H.surjective)
    (H.nil (Ideal.Quotient.mkₐ k J) fun f m => (h m).imp fun _ m => (map_pow ..).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 m))
  exact ⟨fg_of_fg_of_fg k (R ⧸ J) _ this.out Module.Finite.fg_top Roots.injective⟩

theorem exists_pow (g : Ring k e d) : ∃ (n : ℕ) (f : R), ∀ (a : _ →ₐ[k] k) h, ℛ.ev a h f = a g ^ p ^ n := by
  obtain ⟨n, ρ, Φ, H⟩ := ℛ.exists_slice p
  have := CharDvd.map p (algebraMap k (Roots (p ^ (n + 1)) (ρ ^ p)))
  refine ⟨n + 1, (H.pow (ℒ.of g)).imp fun f E a h => ?_⟩
  obtain ⟨a, rfl⟩ := exists_comp_of h
  rw [ev_eq_comp]
  exact E.2 a h

theorem rel_of_eq {a b : _ →ₐ[k] S} {h h'} (eq : ℛ.ev a h = ℛ.ev b h') : ℒ.Rel a b := by
  obtain ⟨n, ρ, Φ, H⟩ := ℛ.exists_slice p
  obtain ⟨a, rfl⟩ := exists_comp_of h
  obtain ⟨b, rfl⟩ := exists_comp_of h'
  rw [ev_eq_comp, ev_eq_comp] at eq
  have o (φ : R →ₐ[k] S) (E : φ = b.comp ℛ.incl) : Over b ((Roots.map φ _ fun _ => rfl).comp Φ) := by subst E; exact H h'
  have r := (o _ eq).near.trans (H h).near.symm
  obtain ⟨c, s, E⟩ := Near.move h (z := fun i => b (ℒ.y i)) fun i =>
    (IsNilpotent.map_iff Roots.injective).1 ((congrArg IsNilpotent (map_sub ..)).mpr (r.nil (ℒ.y i)))
  have := (r.trans (s.map _)).unique (by simp [E])
  obtain rfl : b = c := AlgHom.ext fun f => Roots.injective (AlgHom.congr_fun this f)
  exact s

theorem exists_cover (φ : R →ₐ[k] S) (nil : ∀ f ∈ ℛ.ideal, IsNilpotent (φ f)) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra k T) (_ : Algebra.FiniteType k T) (g : S →ₐ[k] T), g.toRingHom.FaithfullyFlat ∧
      ∃ a h, ℛ.ev a h = g.comp φ := by
  obtain ⟨n, ρ, Φ, H⟩ := ℛ.exists_slice p
  have := CharDvd.map p (algebraMap k (Roots (p ^ (n + 1)) (ρ ^ p)))
  exact ⟨Roots (p ^ (n + 1)) fun i => φ ((ρ ^ p) i), _, _, inferInstance, IsScalarTower.toAlgHom k S _,
    RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance, _, near_self.2 (H.nil φ nil), (ℛ.ev_eq_comp _).trans (AlgHom.ext (by simp [H.incl]))⟩

theorem complete (h : J.radical = ℛ.ideal) : IsAdicComplete J R := by
  have := ℛ.noetherian p
  have kill (S : Type) [CommRing S] [Algebra k S] [Algebra.FiniteType k S] (a : _ →ₐ[k] S) (r : ℒ.Near a a) : ∃ n, ∀ f ∈ J ^ n, a (ℛ.incl f) = 0 :=
    CompletedPolynomialRing.exists_kill (a.comp ℛ.incl).toRingHom fun f m => ℛ.isNilpotent r (h.le (J.le_radical m))
  simp only [isAdicComplete_iff, isHausdorff_iff, isPrecomplete_iff, SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, sub_zero]
  refine ⟨fun f m => ℛ.eq_zero_of_near fun S _ _ _ a r => (kill S a r).elim fun n z => z f (m n), fun f m => ?_⟩
  have st {S : Type} [CommRing S] [Algebra k S] {a : ℒ.Fn →ₐ[k] S} {n} (z : ∀ f ∈ J ^ n, a (ℛ.incl f) = 0) :
      ∀ᶠ m in .atTop, a (ℛ.incl (f n)) = a (ℛ.incl (f m)) := (Filter.eventually_ge_atTop n).mono fun _ l => by simpa [sub_eq_zero] using z _ (m l)
  obtain ⟨g, G⟩ := ℛ.implicit (σ := Unit) (fun S _ _ _ a c => ∀ᶠ n in .atTop, c () = a (ℛ.incl (f n)))
    (fun S _ _ _ a r => (kill S a r).elim fun n z => ⟨fun _ => a (ℛ.incl (f n)), st z, fun c E =>
      funext fun _ => (E.and (st z)).exists.elim fun _ E => E.1.trans E.2.symm⟩)
    fun S T _ _ _ _ _ _ g a b c r E => E.mono fun n E => (congrArg g E).trans (ℛ.apply_incl r _)
  refine ⟨g (), fun n => ?_⟩
  have l : ℛ.ideal ≤ (J ^ n).radical := h ▸ Ideal.radical_le_radical_iff.2 fun x m => ⟨n, Ideal.pow_mem_pow m n⟩
  have := ℛ.finiteType p l
  obtain ⟨T, _, _, _, u, flat, a, r, E⟩ := ℛ.exists_cover p (Ideal.Quotient.mkₐ k (J ^ n))
    fun f m => (l m).imp fun _ m => (map_pow ..).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 m)
  obtain ⟨a, rfl⟩ := exists_comp_of r
  have E (f) : a (ℛ.incl f) = u (Ideal.Quotient.mk _ f) := AlgHom.congr_fun ((ℛ.ev_eq_comp r).symm.trans E) f
  obtain ⟨_, v, w⟩ := ((st (a := a) (n := n) fun f m => by rw [E, Ideal.Quotient.eq_zero_iff_mem.2 m, map_zero]).and (G T a r)).exists
  exact Ideal.Quotient.eq.1 (flat.injective ((E _).symm.trans (v.trans (w.symm.trans (E _)))))

theorem exists_jac (a : Ring k e d →ₐ[k] k) (h : ℒ.Rel a a) : ∃ f, ℛ.jac f a h ≠ 0 := by
  obtain ⟨n, ρ, Φ, H⟩ := ℛ.exists_slice p
  obtain ⟨a, rfl⟩ := exists_comp_of h
  choose t E F using Near.exists_tangent h
  have y (i j) : t i (ℒ.y j) = algebraMap k _ (a (ℒ.y j)) := by simpa [tangent, y] using AlgHom.congr_fun (E i) (.X (.inl j))
  have on (i j) : t i (ℒ.y j) ^ p ^ (n + 1) = (t i).comp ℛ.incl ((ρ ^ p) j) := by
    have := CharDvd.map p (algebraMap k (Roots (p ^ (n + 1)) (ρ ^ p)))
    have := CharDvd.map p (algebraMap k (DualNumber k))
    have P (x : DualNumber k) : algebraMap k _ x.fst ^ p = x ^ p := by
      conv_rhs => rw [← x.inl_fst_add_inr_snd_eq, AddPow.add, pow_eq_zero_of_le (a := TrivSqZeroExt.inr _) (Fact.out : p.Prime).two_le ((sq _).trans (TrivSqZeroExt.inr_mul_inr ..))]
      exact (add_zero _).symm
    obtain ⟨f, u, v⟩ := H.pow (ℒ.y j)
    rw [H.y, Roots.Y_pow] at u
    rw [y, ← map_pow, ← v a h, Roots.injective u]
    simp only [Pi.pow_apply, map_pow, AlgHom.comp_apply]
    rw [← F i, P]
  have (g : ℒ.Fn) : ∃ f, ∀ i, t i (ℛ.incl f) = t i g := by
    refine ⟨∑ α, (Roots.basis ..).repr (Φ g) α * algebraMap k R (smallMonomial (fun j => a (ℒ.y j)) α), fun i => ?_⟩
    conv_rhs => rw [← H.lift (a := t i) (by rw [Near, E]; exact ℒ.rel_tangent h i) (on i), AlgHom.comp_apply, ← (Roots.basis ..).sum_repr (Φ g)]
    simp only [map_sum, Algebra.smul_def, map_mul, Roots.basis_apply, map_smallMonomial, Roots.lift_Y, Roots.lift_algebraMap, AlgHom.commutes, y,
      AlgHom.comp_apply]
  choose f V using this
  refine ⟨fun j => f (ℒ.of (.X (.inr j))), ?_⟩
  simp only [ℛ.jac_eq E, V, snd_tangent (E _), Sum.inr.injEq]
  exact (Matrix.det_one (n := Fin d) (R := k)).trans_ne one_ne_zero

theorem isPBasis {f : Fin d → R} (h : ∀ a h, ℛ.jac f a h ≠ 0) : Formal.IsPBasis p f := by
  obtain ⟨n, ρ, Φ, H⟩ := ℛ.exists_slice p
  have := CharDvd.map p (algebraMap k R)
  have := CharDvd.map p (algebraMap k ℒ.Fn)
  have := CharDvd.map p Φ.toRingHom
  obtain ⟨Δ, b, V⟩ := CompletedPolynomialRing.exists_jacobian k (CompletedPolynomialRing.isPBasis p ℒ.I) fun j => ℛ.incl (f j)
  have b : IsPBasis p (Sum.elim ℒ.y fun j => ℛ.incl (f j)) := b <| isUnit_of_points fun a r => by
    choose t E F using r.exists_tangent
    rw [V a t F fun i => snd_tangent (E i), ← ℛ.jac_eq (h := r) E]
    exact h _ _
  refine (isFrobBasis_iff (e := smallMonomial f)).2 ⟨fun c z => funext fun α => ℛ.incl_injective ?_, fun x => ?_⟩
  · simpa using CompletedPolynomialRing.independent_right b (c := fun α => ℛ.incl (c α)) (by simpa [map_smallMonomial] using congrArg ℛ.incl z) α
  obtain ⟨B, u, v, w⟩ := CompletedPolynomialRing.exists_subring p f
  let ψ := Roots.map (Q := p ^ (n + 1)) (c := fun i => (⟨_, u (ρ i)⟩ : B)) (Algebra.ofId B R) (ρ ^ p) fun _ => rfl
  have C {x} (m : x ∈ B) : algebraMap R _ x ∈ ψ.range := ⟨algebraMap B _ ⟨x, m⟩, Roots.map_algebraMap ..⟩
  have Y (i) : Roots.Y _ _ i ∈ ψ.range := ⟨_, Roots.map_Y ..⟩
  have P (x) : x ^ p ∈ ψ.range := by
    induction x using Roots.ind with
    | const s => simpa only [map_pow] using C (u s)
    | add x y m m' => simpa only [AddPow.add] using add_mem m m'
    | mul x i m => simpa only [mul_pow] using mul_mem m (pow_mem (Y i) p)
  obtain ⟨z, E⟩ : Φ (ℛ.incl x) ∈ ψ.range := by
    obtain ⟨c, E⟩ := b.2 (ℛ.incl x)
    simp only [← E, map_sum, map_mul, map_pow, map_smallMonomial]
    refine sum_mem fun α _ => mul_mem (P _) (prod_mem fun i _ => pow_mem ?_ _)
    cases i <;> simp only [Sum.elim_inl, Sum.elim_inr, H.y, H.incl, Y, C (v _)]
  have : ((Roots.basis ..).repr z 0).1 = x := by simpa [ψ, H.incl, Algebra.algebraMap_ofSubsemiring_apply] using congrArg ((Roots.basis ..).repr · 0) E
  exact w x (this ▸ Subtype.prop _)

end RamanujanBound.Tube.Leaves.Invariants

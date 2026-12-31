import Gln.GaussianModel.RankTwo.Points.Grid.TwoVariablePolynomials
import Gln.GaussianModel.RankTwo.Points.Grid.LengthComparison
import Gln.GaussianModel.RankTwo.Points.Grid.RowIntegralExtension
import Gln.GaussianModel.MaassForms.Variety.Systems

noncomputable section
namespace RankTwoForms.Points.Grid
open GaussianFoundations Maass Filter Topology TensorProduct Function ValuedField Finset
open Module (finrank End)

theorem exists_left_of_finrank {R T T' : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [AddCommGroup T] [Module R T] [AddCommGroup T'] [Module R T']
    [Module.Free R T] [Module.Free R T'] [Module.Finite R T'] {φ : T' →ₗ[R] T} {c : R} (n : c ≠ 0) (e : finrank R T' = finrank R T)
    (h : ∀ f, c • f ∈ φ.range) : ∃ g : T →ₗ[R] T', ∀ f, g (φ f) = c • f := by
  obtain ⟨g, k⟩ := exists_factor (a := c • .id) (b := φ) (by rintro _ ⟨f, rfl⟩; exact h f)
  have l := LinearMap.finrank_le_finrank_of_injective (f := (c • 1 : End R T).codRestrict φ.range h) fun _ _ e =>
    smul_right_injective T n (by exact congrArg Subtype.val e)
  have := φ.ker.finrank_quotient_add_finrank; rw [φ.quotKerEquivRange.finrank_eq] at this
  exact ⟨g, fun f => LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (by omega : finrank R φ.ker = 0)) (by simp [k])⟩

theorem adjoin_pair_le {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {u x : A} {U : Submodule R A} (h : ∀ i k : ℕ, u ^ i * x ^ k ∈ U) :
    (Algebra.adjoin R {u, x}).toSubmodule ≤ U :=
  (Algebra.adjoin_toSubmodule_le _).2 fun _ m => let ⟨i, k, e⟩ := (Submonoid.mem_closure_pair ..).1 m; e ▸ h i k

theorem adjoin_pair_smul {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (k : Rˣ) (u x : A) : Algebra.adjoin R {u, k.1 • x} = Algebra.adjoin R {u, x} := by
  rw [← Algebra.adjoin_span, Submodule.span_insert, Submodule.span_singleton_smul_eq k.isUnit, ← Submodule.span_insert, Algebra.adjoin_span]

instance finite_pi {R α : Type} [CommRing R] [Finite α] {T : α → Type} [∀ k, CommRing (T k)] [∀ k, Algebra R (T k)] [∀ k, Module.Finite R (T k)] :
    @Module.Finite R (∀ k, T k) _ (Pi.commRing (f := T)).toCommSemiring.toSemiring.toAddCommMonoid (Pi.algebra α T).toModule := Module.Finite.pi

variable {n e Q Q' : ℕ} {p : RayPrime}

theorem exists_jet_maps {T : Fin n → Type} [∀ k, CommRing (T k)] [∀ k, Algebra (LocalRingAtPrime p) (T k)] {c c' : Fin n → LocalRingAtPrime p} {d d'} (Q Q') (u x : ∀ k, T k)
    (h : ∀ k, (u k - algebraMap _ _ (c k)) ^ d = 0) (h' : ∀ k, (x k - algebraMap _ _ (c' k)) ^ d' = 0) :
    ∃ (φ : ∀ k, Jet p (c k) d ⊗[LocalRingAtPrime p] Jet p (c' k) d' →ₗ[LocalRingAtPrime p] T k) (E : (Fin Q → LocalRingAtPrime p) ⊗[LocalRingAtPrime p] (Fin Q' → LocalRingAtPrime p) →ₗ[LocalRingAtPrime p] ∀ k, T k),
      (∀ k v, φ k (TensorProduct.map (jet Q (c k) d) (jet Q' (c' k) d') v) = E v k) ∧ (∀ f g, E (f ⊗ₜ g) = evalAt _ _ u f * evalAt _ _ x g) ∧
        ∀ k, ∀ f ∈ Algebra.adjoin (LocalRingAtPrime p) {u k, x k}, f ∈ (φ k).range := by
  let φ k := Algebra.TensorProduct.productMap (Jet.lift (h k)) (Jet.lift (h' k))
  refine ⟨fun k => (φ k).toLinearMap, .pi fun k => (φ k).toLinearMap ∘ₗ TensorProduct.map (jet Q (c k) d) (jet Q' (c' k) d'), fun _ _ => rfl,
    fun f g => funext fun k => .trans ?_ (congrArg₂ (· * ·) (map_evalAt (Pi.evalAlgHom _ T k) u f) (map_evalAt (Pi.evalAlgHom _ T k) x g)).symm,
    fun k _ m => Algebra.adjoin_le (S := (φ k).range) (Set.pair_subset ⟨Jet.var .. ⊗ₜ 1, ?_⟩ ⟨1 ⊗ₜ Jet.var .., ?_⟩) m⟩ <;> simp [φ, map_evalAt]

open Polynomial in
theorem exists_equation {T : Fin n → Type} [∀ k, CommRing (T k)] [∀ k, Algebra (LocalRingAtPrime p) (T k)] {c : Fin n → LocalRingAtPrime p} {d} (x : ∀ k, T k)
    (h : ∀ k, (x k - algebraMap _ _ (c k)) ^ d = 0) : ∃ q : (LocalRingAtPrime p)[X], q.Monic ∧ aeval x q = 0 ∧ q.natDegree = n * d :=
  have o (k) (_ : k ∈ univ) := (monic_X_sub_C (c k)).pow d
  ⟨_, monic_prod_of_monic _ _ o, funext fun k => by rw [aeval_pi_apply₂, map_prod]; exact prod_eq_zero (mem_univ k) (by simpa using h k),
    by simp [natDegree_prod_of_monic _ _ o]⟩

open Polynomial in
theorem mem_range_iff_adjoin {A : Type} [CommRing A] [Algebra (LocalRingAtPrime p) A] {y d d' : ℕ} (u x : A) (E : (Fin Q → LocalRingAtPrime p) ⊗[LocalRingAtPrime p] (Fin Q' → LocalRingAtPrime p) →ₗ[LocalRingAtPrime p] A)
    (tmul : ∀ f g, E (f ⊗ₜ g) = evalAt _ _ u f * evalAt _ _ x g) (hu : (u - y) ^ d = 0) (hx : ∃ q : (LocalRingAtPrime p)[X], q.Monic ∧ aeval x q = 0 ∧ q.natDegree = d')
    (l : d ≤ Q) (l' : d' ≤ Q') (f) : f ∈ E.range ↔ f ∈ Algebra.adjoin (LocalRingAtPrime p) {u, x} := by
  refine ⟨?_, fun m => adjoin_pair_le (U := E.range) (fun i k => ?_) m⟩
  · have mem {Q z} (h : z ∈ ({u, x} : Set A)) (f) : evalAt (LocalRingAtPrime p) Q z f ∈ Algebra.adjoin (LocalRingAtPrime p) {u, x} :=
      below_le (U := (Algebra.adjoin ..).toSubmodule) (fun _ _ => Subalgebra.pow_mem _ (Algebra.subset_adjoin h) _) ((range_evalAt z).le ⟨f, rfl⟩)
    rintro ⟨v, rfl⟩
    induction v with
    | tmul f g => rw [tmul]; exact mul_mem (mem (by simp) f) (mem (by simp) g)
    | add _ _ h k => rw [map_add]; exact add_mem h k
  obtain ⟨q, o, z, rfl⟩ := hx
  obtain ⟨f, h⟩ := (range_evalAt u).ge <| below_mono l <|
    mem_below_of_pow (c := (y : LocalRingAtPrime p)) (by rwa [map_natCast]) (pow_mem (Algebra.self_mem_adjoin_singleton _ u) i)
  obtain ⟨g, h'⟩ := (range_evalAt x).ge (mem_below_of_monic o z l' (pow_mem (Algebra.self_mem_adjoin_singleton _ x) k))
  exact ⟨f ⊗ₜ g, by rw [tmul, h, h']⟩

theorem prime_pow_smul {A : Type} [CommRing A] [Algebra (LocalRingAtPrime p) A] (f : A) : ((p : ℕ) : LocalRingAtPrime p) ^ e • f = (p : ℕ) ^ e * f := by
  rw [Algebra.smul_def, map_pow, map_natCast]

theorem mul_pow_mem_adjoin {A : Type} [CommRing A] [Algebra (LocalRingAtPrime p) A] {y k : ℕ} (u x w : A) (h : w * (x - y) = 1) (l : k ≤ 1) :
    (p : ℕ) * w * x ^ k ∈ Algebra.adjoin (LocalRingAtPrime p) {u, -((p : ℕ) * w)} := by
  have m : (p : ℕ) * w ∈ Algebra.adjoin (LocalRingAtPrime p) {u, -((p : ℕ) * w)} := neg_mem_iff.1 (Algebra.subset_adjoin (by simp))
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · simpa
  · convert add_mem (natCast_mem _ p) (mul_mem m (natCast_mem _ y)) using 1; linear_combination ((p : ℕ) : A) * h

theorem mul_mem_ring_of_adjoin {A : Type} [CommRing A] [Algebra (LocalRingAtPrime p) A] [Module.Finite (LocalRingAtPrime p) A] {l m y : ℕ} {t u x w f : A} (hl : ∃ k, l = (p : ℕ) ^ k)
    (nil : (u - y) ^ (l * e) = 0) (unit : IsUnit (u ^ l - x ^ m)) (mul : t * (u ^ l - x ^ m) = (p : ℕ)) (one : m = 1) (hw : w * (x - y) = 1)
    (h : f ∈ Algebra.adjoin (LocalRingAtPrime p) {u, -((p : ℕ) * w)}) : (p : ℕ) ^ e * f ∈ ring (LocalRingAtPrime p) l m e t u x := by
  let S := Algebra.adjoin (LocalRingAtPrime p) {t, u}
  obtain ⟨ht : t ∈ S, hu : u ∈ S⟩ := Set.pair_subset_iff.1 (Algebra.subset_adjoin (R := LocalRingAtPrime p) (s := {t, u}))
  obtain ⟨v, hv⟩ := unit.exists_left_inv
  rw [one, pow_one] at mul hv
  have et : t = (p : ℕ) * v := by linear_combination v * mul - t * hv
  obtain ⟨q, hq, eq⟩ := exists_frobenius (LocalRingAtPrime p) y p.2 hl u
  have hq : q ∈ S := below_le (U := S.toSubmodule) (fun _ _ => S.pow_mem hu _) hq
  obtain ⟨S', le, hθ, back⟩ := exists_adjoin_nilpotent (S := S) (p := p) (e := e) (θ := v * (u - y) ^ l) (by rw [mul_pow, ← pow_mul, nil, mul_zero])
    (by rw [← mul_assoc, ← et]; exact mul_mem ht (pow_mem (sub_mem hu (natCast_mem ..)) _))
  have inv : w * (u ^ l - x) ∈ S' := mem_of_mul_eq_one (sub_mem (sub_mem hθ (one_mem _)) (le (mul_mem ht hq))) <| by
    linear_combination w * (u ^ l - x) * (v * eq - q * et + hv) + w * (x - y) * hv + hw
  refine adjoin_pair_le (U := ring (LocalRingAtPrime p) l m e t u x) (fun i k => ?_) <|
    back f (Algebra.adjoin_le (Set.pair_subset (le hu) (S'.neg_mem (by convert mul_mem (le ht) inv using 1; linear_combination -w * mul))) h)
  rw [← mul_one (_ * _), ← pow_zero x]
  exact below_mem_ring i (below_mono (by grind) <| mem_below_of_pow (c := (y : LocalRingAtPrime p)) (d := l * e) (by rwa [map_natCast])
    (pow_mem (Algebra.self_mem_adjoin_singleton _ u) k)) (pow_mem_below (Nat.succ_pos _))

namespace Net
variable {a b : Side n} {Z : Fin n → Fin n → Submodule (LocalRingAtPrime p) ((Fin Q → LocalRingAtPrime p) ⊗[LocalRingAtPrime p] (Fin Q' → LocalRingAtPrime p))} (N : Net e p a b Z)

theorem exists_inv (r c) : ∃ w, w * (N.x r c - a.pt r) = 1 := IsUnit.exists_left_inv <| by
  simpa using isUnit_pow_sub_pow (p := p) (l := 1) (m := 1) (x := (a.pt r : N.T r c)) (c := a.pt r) (d' := 1) (N.x_pow r c) (by simp) (by simpa using (N.ne r c).symm)

theorem mul_mem_adjoin {r c w} (hw : w * (N.x r c - a.pt r) = 1) (f : N.T r c) : (p : ℕ) ^ b.d * f ∈ Algebra.adjoin (LocalRingAtPrime p) {N.u r c, -((p : ℕ) * w)} := by
  obtain ⟨v, hv⟩ := (LocalRingAtPrime.isUnit_int (p := p) (m := a.pt r - b.pt c) (by simpa [sub_eq_zero] using N.ne r c)).exists_left_inv
  have hv := congrArg (algebraMap _ (N.T r c)) hv; simp only [map_mul, map_intCast, map_one] at hv; push_cast at hv
  obtain ⟨S, le, hθ, back⟩ := exists_adjoin_nilpotent (S := Algebra.adjoin (LocalRingAtPrime p) {N.u r c, -((p : ℕ) * w)}) (p := p) (e := b.d) (θ := w + algebraMap _ _ v)
    (zero_dvd_iff.1 <| N.x_pow r c ▸ pow_dvd_pow_of_dvd ⟨w * algebraMap _ _ v, by linear_combination -w * hv - algebraMap _ _ v * hw⟩ _) <| by
    rw [mul_add]; exact add_mem (neg_mem_iff.1 (Algebra.subset_adjoin (by simp))) (mul_mem (natCast_mem ..) (Subalgebra.algebraMap_mem ..))
  have := add_mem (mem_of_mul_eq_one ((add_mem_cancel_right (S.algebraMap_mem v)).1 hθ) hw) (natCast_mem S (a.pt r))
  exact back f (Algebra.adjoin_le (Set.pair_subset (le (Algebra.subset_adjoin (by simp))) (by simpa using this)) ((N.adjoin_eq r c).ge trivial))

include N in
theorem row_dominated (one : b.ℓ = 1) (l : a.d ≤ Q) (l' : n * b.d ≤ Q') (r) {z : Fin n → LocalRingAtPrime p} (hz : ∀ c, z c * (a.pt r - b.pt c) = LocalRingAtPrime.dir p) (s m) :
    letI U := (((p : ℕ) : LocalRingAtPrime p) ^ (e + e) • 1 : End (LocalRingAtPrime p) ((Fin Q → LocalRingAtPrime p) ⊗[LocalRingAtPrime p] (Fin Q' → LocalRingAtPrime p))).range
    letI Z' c := (TensorProduct.map (jet Q (a.pt r : LocalRingAtPrime p) a.d) (jet Q' (z c) b.d)).ker
    Dominated s m U (Z r) ⊤ Z' ∧ Dominated s m U Z' ⊤ (Z r) := by
  choose w hw using N.exists_inv r
  let ζ : ∀ c, N.T r c := -((p : ℕ) * w)
  obtain ⟨ε, hε⟩ := (LocalRingAtPrime.associated_dir p).symm
  have nil (c) : ((ε.1 • ζ) c - algebraMap _ _ (z c)) ^ b.d = 0 := zero_dvd_iff.1 <| N.x_pow r c ▸ pow_dvd_pow_of_dvd ⟨-(w c * algebraMap _ _ (z c)), by
    have hz := congrArg (algebraMap (LocalRingAtPrime p) (N.T r c)) ((hz c).trans hε.symm); simp only [map_mul, map_sub, map_natCast] at hz
    change ε.1 • -((p : ℕ) * w c) - _ = _; rw [Algebra.smul_def]; linear_combination w c * hz + algebraMap _ _ (z c) * hw c⟩ _
  have nil' (c) : (N.u r c - algebraMap _ _ (a.pt r : LocalRingAtPrime p)) ^ a.d = 0 := by rw [map_natCast, N.u_pow]
  have pow : (N.u r - a.pt r) ^ (a.ℓ * e) = 0 := funext fun c => pow_eq_zero_of_le N.row.le (N.u_pow r c)
  have inv : w * (N.x r - a.pt r) = 1 := funext hw
  have unit : IsUnit (N.u r ^ a.ℓ - N.x r ^ b.ℓ) := Pi.isUnit_iff.2 (N.isUnit r)
  obtain ⟨φ, E, eq, tmul, big⟩ := exists_jet_maps Q Q' (N.u r) (ε.1 • ζ) nil' nil
  simp only [Pi.smul_apply, adjoin_pair_smul] at big
  let S := Algebra.adjoin (LocalRingAtPrime p) {N.u r, ζ}
  obtain ⟨hu : N.u r ∈ S, hζ : ζ ∈ S⟩ := Set.pair_subset_iff.1 (Algebra.subset_adjoin (R := LocalRingAtPrime p) (s := {N.u r, ζ}))
  have range := mem_range_iff_adjoin (y := a.pt r) (N.u r) (ε.1 • ζ) E tmul (funext (N.u_pow r)) (exists_equation _ nil) l l'
  rw [show Algebra.adjoin (LocalRingAtPrime p) {N.u r, ε.1 • ζ} = S from adjoin_pair_smul ε (N.u r) ζ] at range
  rw [show Z r = _ from (funext (N.ker_eval r)).symm]; constructor
  · refine .of_maps (N.surjective r) (fun c => .mulLeft _ ((N.x r c - a.pt r) ^ e) ∘ₗ φ c) ?_
    rintro _ ⟨v, rfl⟩
    obtain ⟨v', h⟩ := (range _).2 <| mul_mem_of_mem_ring (S := S) (t := N.t r) (w := w) p.2 N.row.level N.col.level pow unit (funext (N.t_mul r))
      (by rwa [one, pow_one]) hu (fun _ l => mul_pow_mem_adjoin (N.u r) (N.x r) w inv (l.trans one.le))
      ((N.mem_ring_at (fun _ => r) id).2 ⟨v, fun _ => rfl⟩)
    refine ⟨v', trivial, fun c _ => ⟨0, ?_⟩⟩
    have h : E v' c = (p : ℕ) ^ (e + e) * w c ^ e * N.eval r c v := congrFun h c
    have := congrArg (· ^ e) (hw c); simp only [mul_pow, one_pow] at this
    rw [LinearMap.comp_apply, eq, h, LinearMap.smul_apply, map_smul, smul_zero, prime_pow_smul, LinearMap.mulLeft_apply, Module.End.one_apply]
    linear_combination (p : ℕ) ^ (e + e) * N.eval r c v * this
  obtain ⟨k, le⟩ := exists_add_of_le (one_mul e ▸ one ▸ N.col.le)
  choose g hg using fun c => exists_left_of_finrank (φ := φ c) (c := ((p : ℕ) : LocalRingAtPrime p) ^ e) (pow_ne_zero _ (mod_cast p.2.ne_zero)) (by simp) fun f =>
    big c _ (by rw [prime_pow_smul, congrArg (_ ^ ·) le, pow_add, mul_assoc]; exact N.mul_mem_adjoin (hw c) _)
  refine .of_maps (fun c => TensorProduct.map_surjective (jet_surjective l) (jet_surjective ((Nat.le_mul_of_pos_left _ r.pos).trans l'))) g ?_
  rintro _ ⟨v, rfl⟩
  obtain ⟨v', h⟩ := (N.mem_ring_at (fun _ => r) id).1 <| mul_mem_ring_of_adjoin (t := N.t r) (f := E v) N.row.level pow unit (funext (N.t_mul r)) one inv
    ((range _).1 ⟨v, rfl⟩)
  refine ⟨v', trivial, fun c _ => ⟨0, ?_⟩⟩
  rw [show N.eval r c v' = (p : ℕ) ^ e * E v c from h c, ← prime_pow_smul, ← eq, map_smul, hg]; simp [smul_smul, pow_add]

end Net

variable {K : Lin} [Tensor K] [ValuedField K] {B : Base} {S S' : Set Site} {M : ℕ} {E : Pair K B S S' M} {y x : Fin n → B.J → ℕ} (P : E.Plot y x)

theorem Pair.exc_top_space_eq_inv_mul_inv (r c) : exc ⊤ (E.both.space (P.Z r c)) = (n : ℝ)⁻¹ * (n : ℝ)⁻¹ :=
  E.both.exc_top_space_eq (T := fun j => Jet (B.p j) (y r j) (E.a.Q j / n) ⊗[LocalRingAtPrime (B.p j)] Jet (B.p j) (x c j) (E.b.Q j / n))
    (P.net.mono fun _ ⟨N⟩ => ⟨(N.iso r c).toLinearEquiv.symm ∘ₗ N.eval r c, (N.iso r c).symm.surjective.comp (N.surjective r c),
    (LinearEquiv.ker_comp ..).trans (N.ker_eval r c)⟩) (by simpa using P.ratio)

variable (E n) in
theorem Pair.space_jets (c c' : ∀ j, LocalRingAtPrime (B.p j)) :
    (E.both.space fun j => (TensorProduct.map (jet _ (c j) (E.a.Q j / n)) (jet _ (c' j) (E.b.Q j / n))).ker) = E.fst.zeros c n ⊔ E.snd.zeros c' n :=
  E.isProd.space_ker (fun _ => jet_surjective (Nat.div_le_self ..)) fun _ => jet_surjective (Nat.div_le_self ..)

theorem Pair.abs_row_le (one : ∀ j, E.b.ℓ j = 1) (r) {z : Fin n → ∀ j, LocalRingAtPrime (B.p j)} (hz : ∀ᶠ j in B.𝒱, ∀ c, z c j * (y r j - x c j) = LocalRingAtPrime.dir (B.p j))
    {Θ} (pos : 0 ≤ Θ) {Y} (l : Y ≤ ball 0) (o : Lies (S ∪ S')ᶜ Y) {A : _ → K.Sub Unit} (a : ∀ c, On (S ∪ S')ᶜ (A c)) :
    |n * lenAt univ Θ Y (fun c => E.both.space (P.Z r c) ⊔ A c) - lenAt univ Θ Y fun c => E.snd.zeros (z c) n ⊔ A c| ≤ 4 * M / n := by
  have h := (P.net.and hz).mono fun j h => h.1.some.row_dominated (one j) (Nat.div_le_self ..) (Nat.mul_div_le ..) r h.2 univ ((B.p j : ℕ) ^ B.nat Θ j)
  have d := B.ratio_nat (w := 2 * (M / n)); have := E.disjoint; have u := E.fst.on_zeros (y r ·) n; have v (c) := E.snd.on_zeros (z c) n
  have i := E.both.len_le_add (h.mono fun _ h => h.1) B.ratio_nat (B.ratio_add d d) l o a (exc_top_space_eq_inv_mul_inv P r)
  have j := E.both.len_le_add (μ := (n : ℝ)⁻¹ * (n : ℝ)⁻¹) (h.mono fun _ h => h.2) B.ratio_nat (B.ratio_add d d) l o a fun c => by
    rw [E.space_jets, ← inf_idem (⊤ : K.Sub Unit), Maass.excess_inf_sup_of_on_compl₂ (S := S) (by sites) u (by sites) (by sites), E.a.exc_top_zeros, E.b.exc_top_zeros]
  simp only [E.space_jets, Rep.mod_top, ball_mul_eq, twist_zero, sup_assoc, card_fin] at i j
  rw [lenAt_spectator l u (by sites) (by sites), E.a.exc_top_zeros] at i j
  have : (0 : ℝ) < n := mod_cast r.pos
  rw [abs_sub_le_iff]; field_simp at i j ⊢; constructor <;> linarith

end RankTwoForms.Points.Grid

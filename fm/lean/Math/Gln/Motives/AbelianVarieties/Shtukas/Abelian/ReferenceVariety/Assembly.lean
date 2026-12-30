import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.SuitablePrimes
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Spanning
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.ManyOrdinaryPrimes
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.ProductCanonicalLift
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Frames

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian.Reference
open Filter Matrix Polynomial Speed

variable {ℓ g : ℕ} [Fact ℓ.Prime] {V : WeightOne ℓ} {X : Family ℓ g}

theorem charpoly_conj_eq {Γ ι R : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [CommRing R] (π : Γ →* Matrix ι ι R) (γ k : Γ) :
    (π (γ⁻¹ * k * γ)).charpoly = (π k).charpoly := by
  rw [map_mul, charpoly_mul_comm, ← map_mul, mul_inv_cancel_left]

theorem congruent_of_fixed {m : ℕ} {v : AlgebraicPrime} {x y : Fin m → Qbar} (hp : v.p.Prime) (h : Near v.abs x y)
    (a : ∀ σ, v.IsFrob σ → σ ∘ x = x) (b : ∀ σ, v.IsFrob σ → σ ∘ y = y) (k) : v.abs (x k - y k) ≤ (v.p : ℝ)⁻¹ :=
  abs_le_inv_of_fixed hp (fun σ f => (map_sub σ _ _).trans (congrArg₂ _ (congrFun (a σ f) k) (congrFun (b σ f) k))) (h k).2

theorem isFrob_sym_conj {v : AlgebraicPrime} {k : pairs g V} (f : v.IsFrob (sym k)) (c : pairs g V) :
    (sym c • v).IsFrob (sym (c * k * c⁻¹)) := f.conj (sym c)

namespace Point
variable (A : Point V X) {v : AlgebraicPrime}

theorem frob_eq {k} (hk : k ∈ image V A.basic A.on) (f : v.IsFrob (sym k)) (n : v.p ∉ A.S) :
    v.frob ∈ A.G ∧ X.gal v.frob A.x = mat k ∧ V.order.ι (V.rep v.frob) = V.ρ (fst k) := by
  have m : sym k ∈ A.G := ⟨sym_mem k, hk.1⟩
  have f' := AlgebraicPrime.isFrob_frob f.1
  exact ⟨(A.tateModuleGaloisRep.isFrob_mem n f f').1 m, (A.tateModuleGaloisRep.isFrob_eq n f f' m).symm.trans hk.2,
    (congrArg V.order.ι (A.galoisRepOverStabilizer.isFrob_eq n f f' m)).symm.trans (V.ι_rep (sym_mem k))⟩

theorem ordinaryAt_T (Ar : X.Arithmetic) : ∃ C₀, ∀ (A : Point V X) (v : AlgebraicPrime) (C), C₀ ≤ C → v.p.Prime → v.p ∉ A.S → v.frob ∈ A.G →
    (∃ Q : ℤ[X], (X.gal v.frob A.x).charpoly = Q.map (Int.castRingHom _) ∧ Slopes v.p 1 Q) → OrdinaryAt A.tateModuleGaloisRep C v (g ^ 2) := by
  obtain ⟨C, hC⟩ := type_matrix ℓ g
  refine ⟨C, fun A v C' le p n m ⟨Q, c', sl⟩ => ⟨n, adjoint ℓ g (X.gal v.frob A.x), ?_⟩⟩
  obtain ⟨ss, P, c, w⟩ := Ar.weil (f := 1) (v.isPrimeOver p) (A.large n).1 A.on (A.integral v p n)
    (by simpa using (AlgebraicPrime.isFrob_frob p).toAbs) m.2
  obtain rfl : P = Q := Polynomial.map_injective _ Int.cast_injective (c.symm.trans c')
  exact type_mono (hC _ P _ _ p ((A.weightAt_T Ar p n m).1.trans (pow_one _)) ss c (by simpa using w) sl) le

end Point

set_option maxHeartbeats 800000 in
theorem exists_data [Chebotarev] (W : HeightedPlaceSystem) [W.HasShtukas] [StateTheory] [ElementFunctorNoiseTheory] [HeightAverageLaws]
    (ord : OrdinaryTheorem ℓ) (sep : SeparatedTheorem ℓ) (ap : Approximation)
    (fr : ∀ h > 0, ∀ c > 0, Nonempty (Order.Frames h c)) (M : Moduli ℓ) (con : V.Connected) (e) (b : ℕ → ℕ) :
    ∃ D : Data M V e, b D.h ≤ D.v₁.p ∧ ∀ a, b D.h ≤ (D.v a).p := by
  obtain ⟨C₁, t, h, h0, c, c0, many, thin⟩ := exists_suitable V W ord sep con
  obtain ⟨H⟩ := fr h h0 c c0
  have two : 2 ≤ 8 * h := by omega
  have B := M.basic (g := 8 * h) (by omega)
  have Ar := M.arithmetic (g := 8 * h) (by omega)
  have large (n) : ¬ Thin {p | n ≤ p ∧ ∃ v P, v.p = p ∧ Suitable V C₁ t h c v P} := fun k =>
    many (((thin_lt n).union k).mono fun p m => (lt_or_ge p n).imp_right fun l => ⟨l, m⟩)
  obtain ⟨b₀, point⟩ := exists_point V B ap Ar
  obtain ⟨_, le₁, v₁, P₁, rfl, s₁⟩ : ∃ p, b₀ + b h + (M.family (8 * h)).p₀ + 5 ≤ p ∧ ∃ (v : AlgebraicPrime) (P : ℤ[X]), v.p = p ∧ Suitable V C₁ t h c v P :=
    by_contra fun n => large _ ((thin_lt 0).mono fun p m => (n ⟨p, m⟩).elim)
  have f₁ := AlgebraicPrime.isFrob_frob s₁.prime
  obtain ⟨x₁, on₁, int₁, split⟩ := exists_split M two s₁.prime (by omega) (by omega)
  obtain ⟨fix₁, -, tr₁, deg₁, sl₁⟩ := split _ f₁
  obtain ⟨k₁, hk₁, e₁⟩ := exists_image B on₁ s₁.mem fix₁
  have r₁ := rational_of_fixed on₁ int₁ f₁ fix₁
  rw [← e₁, hk₁.2] at tr₁ deg₁ sl₁
  rw [← e₁] at f₁
  obtain ⟨n, span⟩ := exists_spanning two k₁ tr₁ deg₁
  obtain ⟨U, nU, oU, window⟩ := many_ordinary V W Ar
  obtain ⟨C₂, point⟩ := point v₁ x₁ (by omega) r₁ (firstLevel _ V ⊓ (Galois.level mat (ℓ ^ (n + 1)) ⊓ U))
    (isOpen_firstLevel.inter ((isOpen_level_mat _).inter oU))
  obtain ⟨C₃, ordT⟩ := Point.ordinaryAt_T (V := V) Ar
  have big := large (C₂ + b h + (M.family (8 * h)).p₀)
  generalize hS : {p | C₂ + b h + (M.family (8 * h)).p₀ ≤ p ∧ ∃ v P, v.p = p ∧ Suitable V C₁ t h c v P} = S at big
  choose le v P vp s using fun a : S => hS.ge a.2
  have l₂ (a) : C₂ ≤ (v a).p ∧ b h ≤ (v a).p ∧ (M.family (8 * h)).p₀ ≤ (v a).p := by have := le a; rw [vp]; omega
  choose j sq del using fun a => M.deligne e ((v a).isPrimeOver (s a).prime) (s a).ordinary
  let w (a) : Weil h c := ⟨(v a).p, P a, j a, (s a).prime, (s a).ordinary, (s a).degree, (s a).apart, sq a⟩
  choose x₀ f₀ lift ht₀ using fun a => del a (8 * h) (by omega) (l₂ a).2.2 (H.D (w a))
  have f (a) := AlgebraicPrime.isFrob_frob (s a).prime
  choose A deg ht ram dense at_v good₁ τ hτ near₁ fixed₁ using fun a => point (v a) (x₀ a) (l₂ a).1
    (rational_of_fixed (lift a).on (lift a).integral (f a) ((lift a).fixed (f a).toAbs))
  choose γ eγ hγ using fun a => conj_image B (A a).on on₁ (hτ a) (by omega) (near₁ a) hk₁ f₁ (fixed₁ a _ f₁)
  have f₂ (a) : (sym (γ a)⁻¹ • v₁).IsFrob (sym ((γ a)⁻¹ * k₁ * γ a)) := by
    have := isFrob_sym_conj f₁ (γ a)⁻¹
    rwa [inv_inv] at this
  have mem (a) : (v a).frob ∈ (A a).G := ⟨(s a).mem, (at_v a).2.2 _ (f a)⟩
  have more (a) : C₂ * Real.log (v a).p ≤ (C₁ + C₂ + C₃ : ℕ) * Real.log (v a).p :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (Real.log_natCast_nonneg _)
  have poly {I : Index} {a : I → S} (m : I.Moderate fun i => (v (a i)).p) : I.Poly fun i => Galois.logSum (A (a i)).S := by
    obtain ⟨r, -, k⟩ := m.exists_log_le
    exact ((Index.Poly.const C₂).mul ((Index.Poly.const r).mul .unit)).of_le <| k.mono fun i k =>
      (abs_of_nonneg (Galois.logSum_nonneg _)).trans_le ((ram _).trans (mul_le_mul_of_nonneg_left k C₂.cast_nonneg))
  refine ⟨{ h, c₀ := c, frames := H, C := C₁ + C₂ + C₃, primes := S, many := many_of_not_thin big, v, v_p := vp, w,
            w_p := fun _ => rfl, root := fun a => ?_, deligne := del, x₀, f₀, lift, height₀ := ht₀, A,
            good := fun a => (at_v a).1, frob := mem, near := fun a => (at_v a).2.1,
            congruent := fun a => congruent_of_fixed (s a).prime (at_v a).2.1 (at_v a).2.2 fun _ f => (lift a).fixed f.toAbs,
            degree := fun a => (deg a).trans (by omega), height := fun a => (ht a).trans (more a),
            conductor := fun a => (ram a).trans (more a), t, ordinary := fun a => ?_,
            along := fun a m => along_of Ar (by omega) ⟨C₂, .of_forall fun _ => deg _⟩ (poly m)
              fun _ => Point.Dense.mono (dense _) inf_le_left,
            limit := fun {I} a m b b0 => ?_, v₁, x₁, prime₁ := s₁.prime, on₁,
            hom₁ := fun σ f => ⟨(split σ f).1, (split σ f).2.1⟩, good₁, spanning := ⟨n, fun a => ?_⟩ },
    show b h ≤ v₁.p by omega, fun a => (l₂ a).2.1⟩
  · have l := le_of_add_le_left (s a).large
    have m := rep_mul_dag_of_isFrob (f a) l (s a).mem
    have u := ((Group.isUnit (v a).frob).map (cyc ℓ)).map (algebraMap ℤ_[ℓ] V.O)
    rw [cyc_frob (f a) (V.lt_p₀.trans_le l).ne', map_natCast] at u
    exact ⟨(s a).root, m.1, m.2, u⟩
  · refine ⟨⟨(at_v a).1, _, type_mono (s a).type (by omega)⟩, ordT _ _ _ (by omega) (s a).prime (at_v a).1 (mem a)
      ⟨_, Eq.trans ?_ (Split.charpoly_gal B (lift a) (f a).toAbs), Split.slopes (s a).prime (s a).ordinary _⟩⟩
    obtain ⟨k, hk, ek⟩ := exists_image B (lift a).on (s a).mem ((lift a).fixed (f a).toAbs)
    have fk : (v a).IsFrob (sym k) := ek ▸ f a
    obtain ⟨δ, one, m⟩ := conj_image B (A a).on (lift a).on V.H.one_mem (l₂ a).2.2 (at_v a).2.1 hk fk ((at_v a).2.2 _ fk)
    rw [((A a).frob_eq m (by rwa [map_mul, map_mul, map_inv, one, inv_one, one_mul, mul_one]) (at_v a).1).2.1, charpoly_conj_eq, ← ek, hk.2]
  · obtain ⟨x, hx, k⟩ := window I (fun i => A (a i)) (fun i => sym (γ (a i))⁻¹ • v₁) v₁.p ⟨C₂, .of_forall fun _ => deg _⟩ (poly m)
      (fun _ => Point.Dense.mono (dense _) (inf_le_right.trans inf_le_right)) s₁.prime (fun i => by
        obtain ⟨x, y, z⟩ := (A (a i)).frob_eq (hγ _) (f₂ _) (good₁ _)
        refine ⟨rfl, good₁ _, x, ?_, by rwa [y, charpoly_conj_eq]⟩
        have := s₁.slopes
        rw [← e₁, V.ι_rep (sym_mem _)] at this
        rw [z, ← MonoidHom.comp_apply, charpoly_conj_eq]
        exact this) b b0
    refine ⟨x, C₁ + C₃, hx, fun r => k ((r.union (thin.rare (hx.tendsto_atTop b0))).mono
      (((hx.tendsto_atTop b0).eventually_ge_atTop (V.p₀ + 4 : ℕ)).mono fun i big => ?_))⟩
    rintro _ win ⟨u, rfl, n, m, o⟩
    have p := (Galois.mem_window.1 win).1
    refine (em (∃ t' ≤ t, HasType V C₁ u t')).imp (fun ⟨t', l, ty⟩ => ⟨u, rfl, n, m, ⟨t', l, n, _, type_mono ty le_self_add⟩,
      _, le_rfl, ordT _ _ _ le_add_self p n m o.2⟩) fun k => ⟨u, rfl, ⟨p, ?_, m.1, o.1⟩, k⟩
    exact Nat.cast_le.1 (big.trans (Galois.mem_window.1 win).2.2.1)
  · obtain ⟨d, m, k⟩ := span (A a) (γ a) (Point.Dense.mono (dense _) (inf_le_right.trans inf_le_left))
    have eq (j) := (A a).frob_eq (mul_mem (mul_mem (m j) (hγ a)) (inv_mem (m j))) (isFrob_sym_conj (f₂ a) (d j)) (good₁ a)
    simp only [← mul_smul] at eq
    refine ⟨fun j => sym (d j) * sym (γ a)⁻¹, ⟨fun j => (eq j).1,
      k.trans_eq (congrArg (Submodule.span _ <| .range ·) (funext fun j => (eq j).2.1.symm))⟩, fun j i => ?_⟩
    refine le_of_eq_of_le ?_ (congruent_of_fixed s₁.prime (near₁ a) (fixed₁ a) (fun σ f => (split σ f).1) i)
    rw [AlgebraicPrime.smul_abs, map_sub, AlgEquiv.symm_apply_apply, ← eγ]
    exact congrArg (fun z => v₁.abs (sym (γ a) z - x₁ i)) (congrFun (inv_mem (m j)).1 i)

end ShtukaTheory.Abelian.Reference

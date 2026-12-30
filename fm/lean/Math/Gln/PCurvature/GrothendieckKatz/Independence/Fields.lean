import Gln.PCurvature.GrothendieckKatz.StatementIndependence
import Gln.PCurvature.GrothendieckKatz.Independence.Basic
import Gln.PCurvature.GrothendieckKatz.Independence.Descent
import Gln.PCurvature.GrothendieckKatz.Independence.PLinear
import Gln.PCurvature.GrothendieckKatz.Basic.Matrix
import Gln.PCurvature.GrothendieckKatz.Galois.Chevalley
import Gln.PCurvature.GrothendieckKatz.Galois.Contains

noncomputable section

open Filter Module
open scoped Matrix

namespace GrothendieckKatz

namespace Independence

variable {k L ι : Type} [Field k] [Field L] [Algebra k L] [Fintype ι] [DecidableEq ι]
  {A A' : Derivation k L L → Matrix ι ι L} {𝔥 𝔥' : Set (Matrix ι ι L)}

def AllPowersIn (A : Derivation k L L → Matrix ι ι L) (𝔥 : Set (Matrix ι ι L)) : Prop :=
  ∀ (d : ℕ) (x : Fin d → L) (δ : Fin d → Derivation k L L), IsTranscendenceBasis k x → IsDual x δ →
    ∀ i, PowersIn (δ i) (A (δ i)) 𝔥

theorem iterate_nabla_column {D : Derivation k L L} {N N' P : Matrix ι ι L}
    (hP : P * N' = P.map D + N * P) (t : ι) (m : ℕ) :
    (Contains.nabla D N)^[m] (fun s => P s t) = fun s => (P * iterMatrix D N' m) s t := by
  induction m with
  | zero => simp [iterMatrix]
  | succ m ih =>
    have e : P * iterMatrix D N' (m + 1) =
        (P * iterMatrix D N' m).map D + N * (P * iterMatrix D N' m) := by
      rw [iterMatrix, Frobenius.map_mul_derivation, mul_add, ← mul_assoc, hP]
      noncomm_ring
    rw [Function.iterate_succ_apply', ih, e]
    rfl

variable [CharZero k]

theorem AllPowersIn.conj (h : AllPowersIn A 𝔥) {P P' : Matrix ι ι L} (hinv : P' * P = 1)
    (hP : ∀ D : Derivation k L L, P * A' D = P.map D + A D * P)
    (h𝔥 : ∀ N ∈ 𝔥, P' * N * P ∈ 𝔥') : AllPowersIn A' 𝔥' := by
  intro d x δ hx hδ i ℓ hℓ
  obtain ⟨C, hC, hsub, hδC⟩ := exists_stable hx (δ i)
    ((Set.finite_range fun a : ι × ι => A (δ i) a.1 a.2).union
      (Set.finite_range fun a : ι × ι => P a.1 a.2))
  have hentry (s t : ι) : ZeroModP fun p =>
      (P * iterMatrix (δ i) (A' (δ i)) p - iterMatrix (δ i) (A (δ i)) p * P) s t := by
    have hleibniz : ZeroModP fun p => (P * iterMatrix (δ i) (A' (δ i)) p) s t -
        (δ i)^[p] (P s t) - (iterMatrix (δ i) (A (δ i)) p * P) s t := by
      refine ⟨C, 0, hC, fun p _ hp => ?_⟩
      obtain ⟨b, hb, e⟩ := Contains.mem_multiples.1 (Contains.iterate_nabla_sub_mem
        (B := C.toSubring) (D := δ i) (M := A (δ i)) (w := fun s => P s t) hp hδC
        (fun a b => hsub (.inl ⟨(a, b), rfl⟩)) (fun a => hsub (.inr ⟨(a, t), rfl⟩)) s)
      rw [iterate_nabla_column (hP (δ i))] at e
      exact ⟨b, hb, e.symm⟩
    refine zeroModP_congr (zeroModP_add hleibniz (zeroModP_dual hx hδ i (P s t))) fun p => ?_
    rw [Matrix.sub_apply]
    ring
  refine zeroModP_congr (zeroModP_add
    (Frobenius.zeroModP_linearForm (ℓ ∘ₗ LinearMap.mulLeft L P') hentry)
    (h d x δ hx hδ i (ℓ ∘ₗ LinearMap.mulRight L P ∘ₗ LinearMap.mulLeft L P')
      fun N hN => hℓ _ (h𝔥 N hN))) fun p => ?_
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  rw [mul_sub, ← mul_assoc, ← mul_assoc, hinv, one_mul, map_sub, sub_add_cancel]

variable [Algebra.EssFiniteType k L]

theorem zeroModP_pCurvature (hA : IsConnection A) {d : ℕ} {x : Fin d → L}
    {δ : Fin d → Derivation k L L} (hx : IsTranscendenceBasis k x) (hδ : IsDual x δ)
    (ℓ : Matrix ι ι L →ₗ[L] L) (h : ∀ i, ZeroModP fun p => ℓ (iterMatrix (δ i) (A (δ i)) p))
    {B : Subalgebra ℤ L} (hB : B.FG) (D D' : ℕ → Derivation k L L) (hD : ∀ p i, D p (x i) ∈ B)
    (hD' : ∀ i, ZeroModP fun p => (D p)^[p] (x i) - D' p (x i)) :
    ZeroModP fun p => ℓ (iterMatrix (D p) (A (D p)) p - A (D' p)) := by
  obtain ⟨s, rfl⟩ := hB
  obtain ⟨C, hC, hsub, hδC⟩ := exists_stable_dual hx hδ
    (s.finite_toSet.union (Set.finite_range fun a : Fin d × ι × ι => A (δ a.1) a.2.1 a.2.2))
  have hle : Algebra.adjoin ℤ (s : Set L) ≤ C := Algebra.adjoin_le fun z hz => hsub (.inl hz)
  choose! c W hc hW e using fun (p : ℕ) (hp : p.Prime) =>
    exists_iterMatrix_prime_eq hA hx hδ (C := C.toSubring) hδC
      (fun i a b => hsub (.inr ⟨(i, a, b), rfl⟩)) (D := D p) (fun i => hle (hD p i)) hp
  obtain ⟨R, p₀, hR, hdiv⟩ := zeroModP_add (zeroModP_add
    (zeroModP_sum fun i => zeroModP_mul (hD' i) (ℓ (A (δ i))))
    (zeroModP_sum fun i => zeroModP_mul_of_mem hC (a := fun p => c p i) (fun p hp => hc p hp i) (h i)))
    (Frobenius.zeroModP_linearForm ℓ (X := fun p => (p : L) • W p)
      fun a b => ⟨C, 0, hC, fun p _ hp => ⟨W p a b, hW p hp a b, rfl⟩⟩)
  refine ⟨R, p₀, hR, fun p hp₀ hp => ?_⟩
  obtain ⟨r, hr, er⟩ := hdiv p hp₀ hp
  refine ⟨r, hr, Eq.trans ?_ er⟩
  beta_reduce
  rw [e p hp, connection_eq_sum hA hx hδ (D' p)]
  simp only [map_sub, map_add, map_sum, map_smul, smul_eq_mul, mul_comm (ℓ (A (δ _))), sub_mul,
    Finset.sum_sub_distrib]
  ring

theorem allPowersIn_of_model (hA : IsConnection A) (h : MatrixPCurvaturesIn A 𝔥) :
    AllPowersIn A 𝔥 := by
  obtain ⟨d, x, δ, hx, hδ, h⟩ := h.exists_coordinates hA
  intro _ y ε hy hε j ℓ hℓ
  have hA₀ : A 0 = 0 := by simpa using hA.smul 0 0
  simpa only [hA₀, sub_zero] using zeroModP_pCurvature hA hx hδ ℓ (fun i => h i ℓ hℓ)
    (Subalgebra.fg_def.2 ⟨_, Set.finite_range fun i => ε j (x i), rfl⟩) (fun _ => ε j) (fun _ => 0)
    (fun _ i => Algebra.subset_adjoin ⟨i, rfl⟩)
    fun i => by simpa only [Derivation.zero_apply, sub_zero] using zeroModP_dual hy hε j (x i)

theorem eventually_forall_of_sequences {α : Type} {H P : ℕ → α → Prop} (hH : ∀ p, ∃ a, H p a)
    (h : ∀ f : ℕ → α, (∀ p, H p (f p)) → ∀ᶠ p in atTop, P p (f p)) :
    ∀ᶠ p in atTop, ∀ a, H p a → P p a := by
  have worst (p : ℕ) : ∃ b, H p b ∧ (P p b → ∀ a, H p a → P p a) := by
    by_contra! hcon
    obtain ⟨b, hb⟩ := hH p
    obtain ⟨a, ha, hPa⟩ := (hcon b hb).2
    exact hPa (hcon a ha).1
  choose f hf hworst using worst
  exact (h f hf).mono hworst

theorem AllPowersIn.pCurvatureMem {𝔥 : Submodule L (Matrix ι ι L)} (h : AllPowersIn A 𝔥)
    (hA : IsConnection A) (𝓜 : Model k L) (hdef : DefinedOver A 𝓜.B) :
    ∃ p₀ : ℕ, ∀ p ≥ p₀, p.Prime → PCurvatureMem A 𝔥 𝓜.B p := by
  obtain ⟨d, x, hx⟩ := Coordinates.exists_isTranscendenceBasis_coe 𝓜
  obtain ⟨δ, hδ⟩ := exists_dual hx
  obtain ⟨B, hB, eB⟩ := exists_fg_coe_eq 𝓜
  have hxB (i : Fin d) : (x i : L) ∈ B := eB.subset (x i).2
  rw [eB] at hdef ⊢
  suffices key : ∀ᶠ p : ℕ in atTop, ∀ D : Derivation k L L × Derivation k L L,
      (Set.MapsTo D.1 B B ∧ Set.MapsTo D.2 B B ∧
        (p.Prime → ∀ f ∈ B, ∃ b ∈ B, D.1^[p] f = D.2 f + p * b)) →
      p.Prime → ∃ N ∈ 𝔥, ∀ i j, ∃ b ∈ B, (iterMatrix D.1 (A D.1) p - A D.2) i j = N i j + p * b from
    eventually_atTop.1 (key.mono fun p h hp D D' hD hD' e => h (D, D') ⟨hD, hD', fun _ => e⟩ hp)
  refine eventually_forall_of_sequences (fun p => ⟨(0, 0), fun _ _ => B.zero_mem,
    fun _ _ => B.zero_mem, fun hp f _ => ⟨0, B.zero_mem, ?_⟩⟩) fun D hD => ?_
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one.2 hp.pos
    rw [Function.iterate_succ_apply']
    simp
  refine eventually_congr_mem hB 𝔥 (fun p i j => B.sub_mem
    (Contains.iterMatrix_apply_mem (B := B.toSubring) (hD p).1 (hdef _ (hD p).1) p i j)
    (hdef _ (hD p).2.1 i j)) fun ℓ hℓ => ?_
  refine zeroModP_pCurvature hA hx hδ ℓ (fun i => h d _ δ hx hδ i ℓ hℓ) hB (fun p => (D p).1)
    (fun p => (D p).2) (fun p i => (hD p).1 (hxB i)) fun i => ⟨B, 0, hB, fun p _ hp => ?_⟩
  obtain ⟨b, hb, e⟩ := (hD p).2.2 hp _ (hxB i)
  exact ⟨b, hb, sub_eq_of_eq_add' e⟩

end Independence

section Ring

variable {k A M : Type} [Field k] [CommRing A] [Algebra k A] [AddCommGroup M] [Module A M] {n : ℕ}
  (C : Connection k A M) (e : Basis (Fin n) A M)

theorem Connection.pCurvaturesIn_iff_exists_model (𝔥 : Set (Matrix (Fin n) (Fin n) A)) :
    C.PCurvaturesIn e 𝔥 ↔ ∃ 𝓜, C.IsDefinedOver e 𝓜 ∧ C.ModelPCurvaturesIn e 𝓜 𝔥 := Iff.rfl

theorem Connection.modelPCurvaturesIn_iff (𝓜 : Model k A) (𝔥 : Set (Matrix (Fin n) (Fin n) A)) :
    C.ModelPCurvaturesIn e 𝓜 𝔥 ↔
      ∃ p₀ : ℕ, ∀ p ≥ p₀, p.Prime → PCurvatureMem (C.matrix e) 𝔥 𝓜.B p := by
  have hpow (D : Derivation k A A) (m : ℕ) :
      (e.toMatrix fun j => (C.nabla D)^[m] (e j)) = iterMatrix D (C.matrix e D) m := by
    induction m with
    | zero => exact e.toMatrix_self
    | succ m ih =>
      simp only [Function.iterate_succ_apply', iterMatrix, ← ih]
      exact Matrix.ext fun i j => congrFun (C.repr_nabla e D _) i
  have h (p : ℕ) (D D' : Derivation k A A) :
      C.pCurvature e p D D' = iterMatrix D (C.matrix e D) p - C.matrix e D' := by
    rw [← hpow]
    ext i j
    simp [Connection.pCurvature, Connection.matrix, Basis.toMatrix_apply]
  simp only [Connection.ModelPCurvaturesIn, h]
  rfl

theorem Connection.toMatrix_mul_matrix (e' : Basis (Fin n) A M) (D : Derivation k A A) :
    e.toMatrix e' * C.matrix e' D = (e.toMatrix e').map D + C.matrix e D * e.toMatrix e' :=
  (e.toMatrix_mul_toMatrix e' _).trans (Matrix.ext fun i j => congrFun (C.repr_nabla e D (e' j)) i)

end Ring

section Field

open Independence

variable {k L V : Type} [Field k] [CharZero k] [Field L] [Algebra k L] [Algebra.EssFiniteType k L]
  [AddCommGroup V] [Module L V] {n : ℕ}

theorem Connection.exists_isDefinedOver (C : Connection k L V) (e : Basis (Fin n) L V) :
    ∃ 𝓜, C.IsDefinedOver e 𝓜 := by
  obtain ⟨u, hu, h⟩ := Contains.eventually_definedOver (C.isConnection_matrix e)
  obtain ⟨𝓜, h𝓜⟩ := exists_model_of_field k hu
  exact ⟨𝓜, h 𝓜.B.toSubring h𝓜⟩

theorem Connection.PCurvaturesIn.modelPCurvaturesIn {C : Connection k L V}
    {e e' : Basis (Fin n) L V} {𝔥 : Set (Matrix (Fin n) (Fin n) L)} (h : C.PCurvaturesIn e 𝔥)
    (𝔥' : Submodule L (Matrix (Fin n) (Fin n) L))
    (h𝔥 : ∀ N ∈ 𝔥, e'.toMatrix e * N * e.toMatrix e' ∈ 𝔥') {𝓜 : Model k L}
    (hdef : C.IsDefinedOver e' 𝓜) : C.ModelPCurvaturesIn e' 𝓜 𝔥' :=
  have h' : AllPowersIn (C.matrix e') 𝔥' :=
    (allPowersIn_of_model (C.isConnection_matrix e) ((C.pCurvaturesIn_iff e 𝔥).1 h)).conj
      (e'.toMatrix_mul_toMatrix_flip e) (C.toMatrix_mul_matrix e e') h𝔥
  (C.modelPCurvaturesIn_iff e' 𝓜 𝔥').2 (h'.pCurvatureMem (C.isConnection_matrix e') 𝓜 hdef)

end Field

theorem independenceOverFunctionFields : IndependenceOverFunctionFields := by
  intro k L V _ _ _ _ _ _ _ n e e' C 𝔥
  refine ⟨C.exists_isDefinedOver e', fun 𝓜 hdef => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact h.modelPCurvaturesIn
      (𝔥.map (LinearMap.mulRight L (e.toMatrix e') ∘ₗ LinearMap.mulLeft L (e'.toMatrix e)))
      (fun N hN => ⟨N, hN, rfl⟩) hdef
  obtain ⟨𝓝, h𝓝⟩ := C.exists_isDefinedOver e
  refine ⟨𝓝, h𝓝,
    ((C.pCurvaturesIn_iff_exists_model e' _).2 ⟨𝓜, hdef, h⟩).modelPCurvaturesIn 𝔥 ?_ h𝓝⟩
  rintro _ ⟨N, hN, rfl⟩
  rwa [← mul_assoc, ← mul_assoc, e.toMatrix_mul_toMatrix_flip, one_mul, mul_assoc,
    e.toMatrix_mul_toMatrix_flip, mul_one]

theorem lieAlgebraIsSubspace : LieAlgebraIsSubspace := by
  intro L _ n G
  obtain ⟨c, W, h⟩ := G.exists_subspace
  refine ⟨⨅ w ∈ W, W.comap ((Matrix.mulVecBilin L L).flip w ∘ₗ Contains.lieActLinear c),
    h.trans (Set.ext fun N => ?_)⟩
  simp only [SetLike.mem_coe, Submodule.mem_iInf]
  rfl

end GrothendieckKatz

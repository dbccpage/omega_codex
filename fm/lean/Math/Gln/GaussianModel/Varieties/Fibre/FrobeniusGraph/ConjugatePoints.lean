import Gln.GaussianModel.Varieties.Fibre.Value.FlatIdealProduct
import Gln.GaussianModel.Varieties.Jets.FinitelyManyPoints

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianVarieties.Fibre
open Filter Topology Module RamanujanBound RamanujanBound.Variety Function Finset Contract Local Local.Value TensorProduct

variable {A Λ : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [FaithfulSMul A Qbar] [Ring Λ] [BigLength Λ] {G : Local A} (Q : G.Value Λ)

def Null (z : G.I → Qbar) : Prop := ∃ (n : ℕ) (ω : Fin n → Qbar) (c : Fin n → G.I → A), (∀ i, ∑ k, c k i • ω k = z i) ∧
  ∑ k, Q.scalar (ω k) * (action Q .one).op (c k · • 1) = 0

theorem op_frame (𝔣 : G.Frame) [G.Has 𝔣] (c : G.I → A) : (action Q 𝔣).op (c · • 1) = (action Q .one).op (c · • 1) := by
  simp only [Matrix.smul_one_eq_diagonal]; exact congrArg (Q.op <| G.act ·) (𝔣.ker_diagonal .one c)

theorem pow_le_ideal {S : Blocks} {X : Variety A} (e : Embedded X S) {M : S.Mark} (σ : S.ι → Qbar →+* Qbar) (u : S.ι → ℕ) {k T s} (h : M k = [(T, s)]) (x : (S.factor k).Var → Qbar)
    (mem : ∀ a b, .X a * .C (x b) - .X b * .C (x a) ∈ T) : Ideal.span (.range fun t : _ × _ => σ k (x t.2) ⊗ₜ[A] (e.system k).val t.1 - σ k (x t.1) ⊗ₜ (e.system k).val t.2) ^ ⌈s * u k⌉₊ ≤
      ((M.turn σ).ideal u).map e.bar := by
  refine le_trans ?_ <| Ideal.map_mono <| le_iSup_of_le k <| Ideal.map_mono (I := (M.turn σ k).product (u k)) fun f m _ => ⟨0, by simpa using Ideal.mem_sup_left m⟩
  simp only [Blocks.Mark.turn, h, Factor.Mark.product, List.map_cons, List.map_nil, List.prod_singleton, Ideal.map_pow]
  refine Ideal.pow_right_mono (Ideal.span_le.2 <| Set.range_subset_iff.2 fun ⟨a, b⟩ => Set.mem_of_eq_of_mem ?_ <|
    Ideal.mem_map_of_mem _ <| Ideal.mem_map_of_mem _ <| Ideal.subset_span ⟨⟨_, mem a b, rfl⟩, 1 + 0,
      .map (.sub ((MvPolynomial.isHomogeneous_X ..).mul (MvPolynomial.isHomogeneous_C ..)) ((MvPolynomial.isHomogeneous_X ..).mul (MvPolynomial.isHomogeneous_C ..))) _⟩) _
  simp [Embedded.bar, Embedded.system]

variable {Q} (scalar : ∀ a : A, Q.scalar (algebraMap A _ a) = (action Q .one).op fun _ => a • 1)
include scalar

theorem sum_eq_zero_of_entries (𝔣 : G.Frame) [G.Has 𝔣] {J : Type} [Fintype J] (ω : J → Qbar) (m : J → 𝔣.Mat fun _ => A)
    (h : ∀ᶠ i in G.filter, ∀ a b, ∑ k, m k i a b • ω k = 0) : ∑ k, Q.scalar (ω k) * (action Q 𝔣).op (m k) = 0 := by
  have := Module.Finite.span_of_finite A (Set.finite_range ω)
  let B := finBasis A (Submodule.span A (.range ω))
  let v (k) : Submodule.span A (.range ω) := ⟨ω k, Submodule.subset_span ⟨k, rfl⟩⟩
  have (k : J) : Q.scalar (ω k) * (action Q 𝔣).op (m k) = ∑ j, Q.scalar (B j) * (action Q 𝔣).op (B.repr (v k) j • m k) := by
    rw [show ω k = _ from congr(($(B.sum_repr (v k))).1).symm, Submodule.coe_sum, map_sum, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [Submodule.coe_smul, Algebra.smul_def, Algebra.commutes, map_mul, scalar, ← op_frame Q 𝔣, mul_assoc, ← map_mul]; congr 2; ext; simp
  simp only [this]
  refine sum_comm.trans (sum_eq_zero fun j _ => ?_)
  rw [← mul_sum, ← map_sum, (action Q 𝔣).congr (n := 0) (h.mono fun i h => funext₂ fun a b => ?_), map_zero, mul_zero]
  simpa [Matrix.sum_apply, mul_comm] using congr(B.repr $(show ∑ k, m k i a b • v k = 0 from Subtype.ext (by simpa using h a b)) j)

theorem Null.kills {c : G.I → A} (h : Null Q (algebraMap A _ <| c ·)) (𝔣 : G.Frame) [G.Has 𝔣] : (action Q 𝔣).Kills c := by
  obtain ⟨n, ω, m, eq, z⟩ := h
  rw [Action.Kills, op_frame]
  simpa [z] using sum_eq_zero_of_entries scalar .one (fun k : Option _ => k.elim (-1) ω) (·.elim c m · • 1) (.of_forall (by simp [eq, Algebra.algebraMap_eq_smul_one]))

theorem sum_eq_zero_of_null (𝔣 : G.Frame) [G.Has 𝔣] {J K : Type} [Fintype J] [Fintype K] {z : K → G.I → Qbar} (null : ∀ j, Null Q (z j)) {Ω : Submodule A Qbar} (fg : Ω.FG)
    (ω : J → Qbar) (m : J → 𝔣.Mat fun _ => A) (h : ∀ᶠ i in G.filter, ∀ a b, ∃ y : K → Ω, ∑ k, m k i a b • ω k = ∑ j, z j i * y j) :
    ∑ k, Q.scalar (ω k) * (action Q 𝔣).op (m k) = 0 := by
  have := Module.Finite.of_fg fg
  let B := finBasis A Ω
  choose n x c eq zero using null
  obtain ⟨y, h⟩ := skolem.1 (h.mono fun i h => Classical.skolem.1 fun a => Classical.skolem.1 (h a))
  have := sum_eq_zero_of_entries scalar 𝔣 (J := J ⊕ Fin _ × Σ j, Fin (n j)) (Sum.elim ω fun t => -B t.1 * x t.2.1 t.2.2)
    (Sum.elim m fun t => (c t.2.1 t.2.2 · • 1) * fun i => .of fun a b => B.repr (y i a b t.2.1) t.1) <| h.mono fun i h a b => by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type_right, Fintype.sum_sigma]
      refine (congrArg (· + _) (h a b)).trans (sum_add_distrib.symm.trans (sum_eq_zero fun j _ => ?_))
      rw [← eq, ← congr(($(B.sum_repr (y i a b j))).1), Submodule.coe_sum, sum_mul_sum, ← sum_add_distrib]
      exact sum_eq_zero fun _ _ => sum_add_distrib.symm.trans (sum_eq_zero fun _ _ => by simp; simp [Algebra.smul_def]; ring)
  simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type, Fintype.sum_sigma, map_mul, op_frame Q 𝔣, mul_assoc (Q.scalar (-_)), ← mul_sum,
    ← mul_assoc (Q.scalar (x _ _)), ← sum_mul, zero, zero_mul, mul_zero, sum_const_zero, add_zero] using this

variable {P : Factor} {m : ℕ} (X : Variety A) [e : Embedded X (P.power m)] [Jets.Base X] {L : Layout ((P.power m).prod (P.power m)) G} {p j : ℕ} [Fact p.Prime] {N : G.I → ℕ}

set_option maxHeartbeats 400000 in
theorem times_le_mark {σ : Qbar →+* Qbar} (hu : L.u = (N · • Sum.elim (fun _ => p ^ j) 1)) (conj : L.conj = Sum.elim (fun _ => σ) fun _ => .id _) (big : Tendsto N G.filter atTop)
    {R : Subalgebra A Qbar} (fg : R.toSubmodule.FG) (x y : Fin m → P.Var → R) (hy : ∀ k a, σ (x k a) = y k a) (unit : ∀ k, ∃ a, IsCoprime (x k a) p)
    (null : ∀ h > (0 : ℝ), Null Q (p ^ ⌈h * N ·⌉₊) ∧ ∀ k a, Null Q ((y k a ^ p ^ j - x k a) ^ ⌈h * N ·⌉₊)) {s : Fin m ⊕ Fin m → ℝ} {δ : ℝ} (pos : 0 ≤ s) (small : ∑ k, s k < δ)
    (T : Fin m ⊕ Fin m → Set (MvPolynomial P.Var Qbar)) (mem : ∀ k a b, .X a * .C (x (k.elim id id) b).1 - .X b * .C (x (k.elim id id) a).1 ∈ T k) (c) :
    times L Q (fun i => e.graph (p ^ j) 1 ^ ⌈δ * N i⌉₊) c ≤ (L.mark (X.prod X) Q ⊥ fun | .inl k => [(T (.inl k), s (.inl k))] | .inr k => [(T (.inr k), s (.inr k))]).comap (.proj ()) := by
  set M : ((P.power m).prod (P.power m)).Mark := fun | .inl k => [(T (.inl k), s (.inl k))] | .inr k => [(T (.inr k), s (.inr k))]
  obtain ⟨B, _, _, r, ι, ψ, left, right, ind⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B) (r : R →+* B) (ι : (X.prod X).A →+* B) (ψ : B →ₐ[A] Qbar ⊗[A] (X.prod X).A),
      (∀ t, ψ (r t) = t.1 • 1) ∧ (∀ f, ψ (ι f) = 1 ⊗ₜ f) ∧ ∀ C : Submodule A (Qbar ⊗[A] (X.prod X).A), (∀ (t : R) f, t.1 ⊗ₜ f ∈ C) → ∀ b, ψ b ∈ C := by
    generalize X.prod X = Y
    exact ⟨R ⊗[A] Y.A, inferInstance, inferInstance, Algebra.TensorProduct.includeLeftRingHom, Algebra.TensorProduct.includeRight.toRingHom, Algebra.TensorProduct.map R.val (.id ..),
      fun t => Algebra.algebraMap_eq_smul_one t.1, fun _ => rfl, fun C h b => b.inductionOn h fun _ _ a b => by rw [map_add]; exact add_mem a b⟩
  let ξ (k : Fin m) (a b : P.Var) : B := ι ((e.two.system (.inl k)).val a) * r (y k b) - ι ((e.two.system (.inl k)).val b) * r (y k a)
  let η (k : Fin m) (a b : P.Var) : B := ι ((e.two.system (.inr k)).val a) * r (x k b) - ι ((e.two.system (.inr k)).val b) * r (x k a)
  let z : Option (Fin m × P.Var) → R := (·.elim p fun t => y t.1 t.2 ^ p ^ j - x t.1 t.2)
  let K (k : Fin m ⊕ Fin m) : Ideal B := .span (.range (uncurry (Sum.elim ξ η k)))
  let I := Sum.elim (fun k => K k ^ Sum.elim (fun _ => p ^ j) 1 k) fun t => Ideal.span {r (z t)}
  have graph : (e.graph (p ^ j) 1).map ι ≤ univ.sup I := Ideal.map_le_iff_le_comap.2 <| Ideal.span_le.2 <| Set.range_subset_iff.2 fun ⟨k, a, b⟩ => by
    obtain ⟨C, _, π, ker⟩ : ∃ (C : Type) (_ : CommRing C) (π : B →+* C), ∀ f, π f = 0 ↔ f ∈ univ.sup I := ⟨_, _, Ideal.Quotient.mk _, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩
    have zero (t) {f} (m : f ∈ I t) := (ker f).2 (le_sup (f := I) (mem_univ t) m)
    refine (ker (ι _)).1 ?_
    obtain _ | _ := subsingleton_or_nontrivial C
    · exact Subsingleton.elim ..
    have : CharP C p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa only [z, Option.elim, map_natCast] using zero (.inr none) (Ideal.mem_span_singleton_self _))
    obtain ⟨o, u⟩ := unit k
    replace u : IsUnit (π (r (x k o))) := by simpa only [map_natCast, CharP.cast_eq_zero, isCoprime_zero_right] using (u.map r).map π
    have f (a) : π (r (y k a)) ^ p ^ j = π (r (x k a)) := by
      simpa only [z, Option.elim, map_sub, map_pow, sub_eq_zero] using zero (.inr (some (k, a))) (Ideal.mem_span_singleton_self _)
    have l (a) := zero (.inl (.inl k)) (Ideal.pow_mem_pow (I := K (.inl k)) (x := ξ k a o) (Ideal.subset_span ⟨(a, o), rfl⟩) (p ^ j))
    have r (a) := zero (.inl (.inr k)) (Ideal.pow_mem_pow (I := K (.inr k)) (x := η k a o) (Ideal.subset_span ⟨(a, o), rfl⟩) 1)
    simp only [ξ, η, map_pow, map_sub, map_mul, sub_pow_char_pow, mul_pow, f, pow_one, sub_eq_zero] at l r
    simp only [Embedded.equation, ← Embedded.two_inl, ← Embedded.two_inr, map_pow, map_sub, map_mul]
    change _ * π (ι ((e.two.system (.inr k)).val b)) - _ * π (ι ((e.two.system (.inr k)).val a)) = 0
    exact (u.mul u).mul_right_eq_zero.1 (by linear_combination congr($(l a) * $(r b)) - congr($(l b) * $(r a)))
  have marks (i k) : I (.inl k) ^ ⌈s k * N i⌉₊ ≤ (((M.turn L.conj).ideal (L.u i)).map e.two.bar).comap ψ := by
    refine (pow_mul ..).ge.trans <| (Ideal.pow_le_pow_right (m := ⌈s k * L.u i k⌉₊) (Nat.ceil_le.2 ?_)).trans ?_
    · rw [congr_fun₂ hu, Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_mul, ← mul_assoc, mul_comm]; gcongr; exact Nat.le_ceil _
    obtain k | k := k
    on_goal 1 => have := pow_le_ideal e.two (M := M) L.conj (L.u i) (k := .inl k) rfl (fun a : P.Var => (x k a).1) (mem (.inl k))
    on_goal 2 => have := pow_le_ideal e.two (M := M) L.conj (L.u i) (k := .inr k) rfl (fun a : P.Var => (x k a).1) (mem (.inr k))
    all_goals
      rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
      refine le_trans (Ideal.pow_right_mono ?_ _) this
      refine Ideal.map_le_iff_le_comap.2 <| Ideal.span_le.2 <| Set.range_subset_iff.2 fun t => Ideal.mem_comap.2 <| Ideal.subset_span ⟨t, ?_⟩
      simp [ξ, η, Function.uncurry, left, right, smul_tmul', conj, hy, -Embedded.two_inl, -Embedded.two_inr]
  obtain ⟨h, ph, l⟩ := exists_pos_mul_lt (sub_pos.2 small) (Fintype.card (Option (Fin m × P.Var)))
  let n (i t) := ⌈Sum.elim s (fun _ : Option (Fin m × P.Var) => h) t * N i⌉₊
  have room : ∀ᶠ i in G.filter, ∑ t, n i t < ⌈δ * N i⌉₊ := by
    have := (tendsto_finsetSum univ fun t _ => tendsto_nat_ceil_mul_div_atTop (a := Sum.elim s (fun _ : Option (Fin m × P.Var) => h) t) (Sum.rec pos (fun _ => ph.le) t)).comp
      (tendsto_natCast_atTop_atTop.comp big)
    filter_upwards [this.eventually_lt_const (u := δ) (by simpa [lt_sub_iff_add_lt'] using l), big.eventually_gt_atTop 0] with i l p
    exact Nat.lt_ceil.2 ((div_lt_iff₀ (Nat.cast_pos.2 p)).1 (by rwa [Nat.cast_sum, sum_div]))
  refine (times_eq ..).trans_le <| iSup₂_le fun v hv => Set.range_subset_iff.2 fun q => mem_mark.2 fun _ ω l kill => ?_
  obtain ⟨Ω, fg, inside⟩ : ∃ Ω : Submodule A Qbar, Ω.FG ∧ ∀ (t : R) (c : _ → A), t * ∑ k, c k • ω k ∈ Ω :=
    ⟨_, fg.mul (Submodule.fg_span (Set.finite_range ω)), fun t c => Submodule.mul_mem_mul t.2 ((Submodule.mem_span_range_iff_exists_fun A).2 ⟨c, rfl⟩)⟩
  refine .trans (by simp [action, toVec]) <| LinearMap.congr_fun (sum_eq_zero_of_null scalar L.frame (z := fun t i => (z t).1 ^ ⌈h * N i⌉₊)
    (Option.rec (null h ph).1 fun _ => (null h ph).2 ..) fg ω (fun k => pair (l k) v) (room.mono fun i room a b => ?_)) q
  let φ : Qbar ⊗[A] (X.prod X).A →ₗ[Qbar] Qbar := ∑ k, ω k • (l k i a).baseChange Qbar
  have val (t f) : φ (t ⊗ₜ f) = t * ∑ k, l k i a f • ω k := by simp [φ, mul_sum, mul_comm]
  have : ι (v i b) ∈ (((M.turn L.conj).ideal (L.u i)).map e.two.bar).comap ψ ⊔ .span (.range fun t => r (z t) ^ ⌈h * N i⌉₊) :=
    ((Ideal.map_pow ..).trans_le <| (Ideal.pow_right_mono graph _).trans <| (Ideal.pow_le_pow_right room).trans <| (pow_iSup_le univ I (n i)).trans <| Finset.sup_le <|
      Sum.rec (fun k _ => le_sup_of_le_left (marks i k)) fun t _ => le_sup_of_le_right ((Ideal.span_singleton_pow ..).trans_le (Ideal.span_mono (Set.singleton_subset_iff.2 ⟨t, rfl⟩))))
      (Ideal.mem_map_of_mem ι (hv i b).2)
  obtain ⟨f, hf, _, hg, eq⟩ := Submodule.mem_sup.1 this
  obtain ⟨g, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hg
  replace ind (b) : φ (ψ b) ∈ Ω := ind (Ω.comap (φ.restrictScalars A)) (fun t f => show φ _ ∈ Ω by rw [val]; exact inside ..) b
  refine ⟨fun t => ⟨_, ind (g t)⟩, ?_⟩
  simpa [left, right, val, pair, smul_pow, show φ (ψ f) = 0 by simpa [φ] using kill i a _ hf] using congr(φ (ψ $eq.symm))

end GaussianVarieties.Fibre

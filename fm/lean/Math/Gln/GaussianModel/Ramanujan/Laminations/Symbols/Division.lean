import Gln.GaussianModel.Ramanujan.Laminations.Symbols.Jets
import Gln.GaussianModel.Ramanujan.Laminations.Symbols.MatrixLimit
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularAlong
import Gln.GaussianModel.Ramanujan.Variety.Dimension.IntegralVarieties
import Gln.GaussianModel.Ramanujan.Variety.Points.Ample

noncomputable section

namespace RamanujanBound.Symbols

open TensorProduct Variety Covering

variable {k Λ Γ ι : Type} [Field k] {X : Variety k} [Group Γ] {C : X.Covering Γ} [Ring Λ] [Algebra k Λ] [Fintype ι] {g h : X.G} {N : ℕ}

def HasDeg {y : X.Point} {J : Ideal X.A} (g : X.G) (z : y.Germ J) : Prop :=
  ∃ s : X.Form, s.val ∉ y.ideal ∧ ∃ a ∈ X.deg (g + s.deg), s.val • z = algebraMap X.A _ a

theorem exists_quotient {y : X.Point} (J : Ideal X.A) {s : X.Form} (hs : s.val ∉ y.ideal) (a) : ∃ z : y.Germ J, s.val • z = algebraMap X.A _ a := by
  simpa only [algebraMap_smul] using ((Point.isUnit_germ (J := J) hs).smul_bijective).2 (algebraMap X.A (y.Germ J) a)

theorem hasDeg_scalar {V : Type} [AddCommGroup V] [Module k V] {φ} (hφ : φ ∈ C.formal (X.const V) g) (l : V →ₗ[k] k) (y n γ) :
    HasDeg g (scalar l (φ y n γ)) := by
  obtain ⟨s, hs, m, hm, a⟩ := hφ y n γ
  refine ⟨s, hs, ?_⟩
  rw [← map_smul, show s.val • φ y n γ = 1 ⊗ₜ m from a.apply]
  exact constDeg_induction hm (fun b hb v => ⟨_, Submodule.smul_mem _ (l v) hb, by simp [Algebra.algebraMap_eq_smul_one]⟩)
    fun _ _ ⟨_, a, e⟩ ⟨_, b, f⟩ => ⟨_, add_mem a b, by simp [tmul_add, e, f]⟩

section
variable {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {y : X.Point} (χ : y.Germ (C.I ^ N) →ₗ[k] k) (γ : Γ)

def test : C.Germs (X.A ⊗[k] V) →ₗ[k] V := contract χ ∘ₗ (C.germ y N γ).restrictScalars k

theorem test_apply (φ : C.Germs (X.A ⊗[k] V)) : test χ γ φ = contract χ (φ y N γ) := rfl

theorem test_change (f : V →ₗ[k] W) (φ) : test χ γ (change C f φ) = f (test χ γ φ) := contract_change ..

attribute [irreducible] test

theorem eq_zero_of_mem_top [Module X.A V] {J : Ideal X.A} {f : V →ₗ[k] k} (h : ∀ a ∈ J, ∀ o, f (a • o) = 0) {z} (m : z ∈ (J • ⊤ : Submodule X.A V)) :
    f z = 0 := Submodule.smul_induction_on m (fun a ha o _ => h a ha o) fun _ _ a b => by simp [a, b]

end

structure Summand (Λ : Type) [Ring Λ] [Algebra k Λ] (S : Finset (Spot C)) (N : ℕ) (g : X.G) (m : ℕ) where
  u : Fin m → C.Germs (X.A ⊗[k] Λ)
  χ : Fin m → C.Germs (X.A ⊗[k] Λ) →ₗ[k] Λ
  u_mem (i) : u i ∈ C.formal (X.const Λ) g
  χ_mul (i φ a) : χ i (φ * constant C a) = χ i φ * a
  χ_near (i) {φ} : (∀ q ∈ S, φ ∈ q.near N) → χ i φ = 0
  χ_u (i j) : χ i (u j) = (1 : Matrix _ _ Λ) i j
  expand {φ} : φ ∈ C.formal (X.const Λ) g → ∀ q ∈ S, φ - ∑ i, u i * constant C (χ i φ) ∈ q.near N

set_option maxHeartbeats 600000 in
theorem Summand.of_scalars {S : Finset (Spot C)} {m : ℕ} (u : Fin m → C.Germs (X.A ⊗[k] k)) (χ : Fin m → ∀ q : S, q.1.pt.Germ (C.I ^ N) →ₗ[k] k)
    (hu : ∀ i, u i ∈ C.formal (X.const k) g) (kill : ∀ i (q : S), ∀ a ∈ q.1.pt.ideal ^ N, ∀ o, χ i q (a • o) = 0)
    (dual : ∀ i j, ∑ q, contract (χ i q) (u j q.1.pt N q.1.sheet) = if i = j then 1 else 0)
    (exp : ∀ (q : S) (v : C.Germs (X.A ⊗[k] k)), v ∈ C.formal (X.const k) g →
      scalar .id ((v - ∑ i, (∑ r, contract (χ i r) (v r.1.pt N r.1.sheet)) • u i) q.1.pt N q.1.sheet) ∈
        (q.1.pt.ideal ^ N • ⊤ : Submodule X.A (q.1.pt.Germ (C.I ^ N))).restrictScalars k) : Nonempty (Summand Λ S N g m) := by
  obtain ⟨f, e⟩ : ∃ f : Fin m → C.Germs (X.A ⊗[k] Λ) →ₗ[k] Λ, ∀ i φ, f i φ = ∑ q, test (χ i q) q.1.sheet φ :=
    ⟨fun i => ∑ q, test (χ i q) q.1.sheet, fun _ _ => LinearMap.sum_apply ..⟩
  simp only [← test_apply] at dual exp
  refine ⟨fun i => change C (Algebra.linearMap k Λ) (u i), f, fun i => change_mem _ (hu i), fun i φ a => ?_, fun i φ n => ?_, fun i j => ?_, fun {φ} h q s => ?_⟩
  · simp only [e, mul_constant, test_change, LinearMap.mulRight_apply, Finset.sum_mul]
  · exact (e ..).trans (Finset.sum_eq_zero fun q _ => (test_apply ..).trans (contract_eq_zero (kill i q) (mem_near.1 (n q q.2) N)))
  · simp only [e, test_change, ← map_sum, dual]; simp [Matrix.one_apply]
  refine mem_near_of_germ (sub_mem h (sum_mem fun i _ => mul_mem_formal (change_mem _ (hu i)) (constant_mem _) (add_zero g)))
    (mem_of_contract _ fun ξ z => (Module.forall_dual_apply_eq_zero_iff k _).1 fun l => ?_)
  have := eq_zero_of_mem_top (f := ξ) z (exp ⟨q, s⟩ _ (change_mem l h))
  rw [apply_scalar, ← test_apply] at this
  rw [← test_apply]
  simp only [mul_constant]
  simpa only [map_sub, map_sum, map_smul, test_change, e, LinearMap.id_apply, LinearMap.mulRight_apply, Algebra.linearMap_apply,
    ← Algebra.smul_def, smul_eq_mul, mul_comm] using this

def Slight (q : Spot C) (N : ℕ) (v : ι → C.Germs (X.A ⊗[k] Λ)) (ρ : ℝ) : Prop :=
  ∀ (κ : Type) [Fintype κ] (r : Λ →+* Λ) (f : κ → C.Germs (X.A ⊗[k] Λ) →+ Λ), (∀ α φ a, f α (φ * constant C a) = f α φ * r a) →
    (∀ α, ∀ φ ∈ q.near N, f α φ = 0) → RankLE (.of fun α β => f α (v β)) ρ

section
variable {q : Spot C} {v w : ι → C.Germs (X.A ⊗[k] Λ)} {ρ : ℝ}

theorem Slight.mul (s : Slight q N v ρ) (ψ) (e : ∀ β, w β - ψ * v β ∈ q.near N) : Slight q N w ρ := fun κ _ r f a b => by
  have (α : κ) β : f α (w β) = f α (ψ * v β) := sub_eq_zero.1 ((map_sub ..).symm.trans (b α _ (e β)))
  simp only [this]
  exact s κ r (fun α => (f α).comp (.mulLeft ψ)) (by simp [← mul_assoc, a]) fun α _ h => b α _ (mul_near ψ h)

theorem Slight.of_near (e : ∀ β, v β ∈ q.near N) : Slight q N v 0 := fun κ _ r f a b => by
  simp only [b _ _ (e _)]; exact RankLE.zero

end

theorem Summand.solve {S : Finset (Spot C)} {m n : ℕ} (A : Summand Λ S N h m) (B : Summand Λ S N (g + h) n) {τ τ' : C.Germs (X.A ⊗[k] Λ)}
    (hτ : τ ∈ C.formal (X.const Λ) g)
    (inv : ∀ q ∈ S, τ' * τ - 1 ∈ q.near N) {y : ι → C.Germs (X.A ⊗[k] Λ)} (hy : ∀ β, y β ∈ C.formal (X.const Λ) (g + h)) :
    ∃ w : ι → C.Germs (X.A ⊗[k] Λ), (∀ β, w β ∈ C.formal (X.const Λ) h) ∧ ∀ q ∈ S, Slight q N (fun β => τ * w β - y β) (n - m) := by
  let P : Matrix _ _ Λ := .of fun j i => B.χ j (τ * A.u i)
  let L : Matrix _ _ Λ := .of fun i j => A.χ i (τ' * B.u j)
  let Y : Matrix _ _ Λ := .of fun j β => B.χ j (y β)
  have left : L * P = 1 := by
    ext i j
    have a := A.χ_near i fun q s => mul_near τ' (B.expand (mul_mem_formal hτ (A.u_mem j)) q s)
    have b := A.χ_near i fun q s => near_mul (inv q s) (A.u j)
    simp only [mul_sub, sub_mul, one_mul, map_sub, sub_eq_zero, Finset.mul_sum, ← mul_assoc, map_sum, A.χ_mul, A.χ_u] at a b
    exact a.symm.trans b
  have hw β : ∑ i, A.u i * constant C ((L * Y) i β) ∈ C.formal (X.const Λ) h := sum_mem fun i _ => mul_mem_formal (A.u_mem i) (constant_mem _)
  refine ⟨_, hw, fun q s κ _ r f a b => ?_⟩
  have E j β : B.χ j (τ * ∑ i, A.u i * constant C ((L * Y) i β) - y β) = ((1 - P * L) * -Y : Matrix (Fin n) ι Λ) j β := by
    rw [Matrix.mul_neg, Matrix.sub_mul, neg_sub, Matrix.one_mul, Matrix.mul_assoc]
    simp only [map_sub, Finset.mul_sum, ← mul_assoc, map_sum, B.χ_mul]; rfl
  have : (Matrix.of fun α β => f α (τ * ∑ i, A.u i * constant C ((L * Y) i β) - y β)) =
      (Matrix.of fun α j => f α (B.u j)) * ((1 - P * L) * -Y).map r := by
    ext α β
    have := b α _ (B.expand (sub_mem (mul_mem_formal hτ (hw β)) (hy β)) q s)
    rw [map_sub, sub_eq_zero, map_sum] at this
    simp only [a, E] at this
    exact this
  rw [this]
  have : RankLE (1 - P * L) (Fintype.card (Fin n) - Fintype.card (Fin m)) := RankLE.one_sub left
  rw [Fintype.card_fin, Fintype.card_fin] at this
  exact RankLE.mul_left (RankLE.map (RankLE.mul_right this _) r) _

theorem exists_monomials {O : Type} [AddCommGroup O] [Module X.A O] [Module k O] [IsScalarTower k X.A O] {d : ℕ} {J : Ideal X.A} (l : Fin d → X.Form)
    (mem : ∀ i, (l i).val ∈ J) (D : X.G → O → Prop) (pos : 0 < N) (g : X.G)
    (H : ∀ g, ∃ u, ∀ z, D g z → ∃ (c : k) (w : Fin d → O), (∀ i, D (g - (l i).deg) (w i)) ∧ z = c • u + ∑ i, (l i).val • w i) :
    ∃ t : Finset O, t.card ≤ N ^ d ∧ ∀ z, D g z → z ∈ .span k t ⊔ (J ^ N • ⊤ : Submodule X.A O).restrictScalars k := by
  classical
  choose u H using H
  let mon (α : Fin d → ℕ) : X.Form := ∏ i, l i ^ α i
  refine ⟨(Fintype.piFinset fun _ => .range N).image fun α => (mon α).val • u (g - (mon α).deg), Finset.card_image_le.trans (by simp), ?_⟩
  set P : Submodule k O := _ ⊔ _
  have high {α} (b : N ≤ ∑ i, α i) z : (mon α).val • z ∈ P := by
    refine Submodule.mem_sup_right ((Submodule.restrictScalars_mem ..).2 (smul_mem_top (Ideal.pow_le_pow_right b ?_) z))
    rw [← Finset.prod_pow_eq_pow_sum, Form.val_prod]
    exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (mem i) _
  suffices ∀ n α, N ≤ ∑ i, α i + n → ∀ z, D (g - (mon α).deg) z → (mon α).val • z ∈ P by simpa [mon] using this N 0
  intro n
  induction n with
  | zero => exact fun _ b z _ => high b z
  | succ n ih =>
    intro α b z hz
    obtain c | low := le_or_gt N (∑ i, α i)
    · exact high c z
    obtain ⟨c, w, hw, rfl⟩ := H _ z hz
    rw [smul_add, smul_comm, Finset.smul_sum]
    refine add_mem (P.smul_mem c <| Submodule.mem_sup_left <| Submodule.subset_span <| Finset.mem_image.2 ⟨α, Fintype.mem_piFinset.2
      fun i => Finset.mem_range.2 ((Finset.single_le_sum (by simp) (Finset.mem_univ i)).trans_lt low), rfl⟩) (sum_mem fun i _ => ?_)
    have e : mon (α + Pi.single i 1) = mon α * l i := by simp only [mon, Pi.add_apply, pow_add, Finset.prod_mul_distrib]; simp [Pi.single_apply]
    rw [← mul_smul, ← Form.val_mul, ← e]
    exact ih (α + Pi.single i 1) (by simp [Finset.sum_add_distrib]; omega) (w i) (by rw [e, Form.deg_mul, ← sub_sub]; exact hw i)

theorem exists_dual_bases {U : Type} [AddCommGroup U] [Module k U] {O : ι → Type} [∀ q, AddCommGroup (O q)] [∀ q, Module k (O q)] (P : Submodule k U)
    (R : ∀ q, Submodule k (O q)) (jet : ∀ q, U →ₗ[k] O q) (H : ∀ q, ∃ t : Finset (O q), t.card ≤ N ∧ ∀ u ∈ P, jet q u ∈ .span k t ⊔ R q) :
    ∃ m ≤ Fintype.card ι * N, ∃ (u : Fin m → U) (χ : Fin m → ∀ q, O q →ₗ[k] k), (∀ i, u i ∈ P) ∧ (∀ i q, ∀ z ∈ R q, χ i q z = 0) ∧
      (∀ i j, ∑ q, χ i q (jet q (u j)) = if i = j then 1 else 0) ∧ ∀ q, ∀ v ∈ P, jet q (v - ∑ i, (∑ r, χ i r (jet r v)) • u i) ∈ R q := by
  classical
  choose t card span using H
  let j q := LinearMap.single k (fun q => O q ⧸ R q) q ∘ₗ (R q).mkQ
  let F := LinearMap.pi fun q => (R q).mkQ ∘ₗ jet q
  have sum v : ∑ q, j q (jet q v) = F v := Finset.univ_sum_single _
  let T := Finset.univ.biUnion fun q => (t q).image (j q)
  have le : P.map F ≤ .span k T := by
    rintro _ ⟨φ, h, rfl⟩
    rw [← sum]
    refine sum_mem fun q _ => ?_
    suffices Submodule.span k (t q) ⊔ R q ≤ Submodule.comap (j q) (.span k T) from this (span q _ h)
    refine sup_le ?_ fun z h => ?_
    · exact Submodule.span_le.2 fun z m => Submodule.subset_span (Finset.mem_biUnion.2 ⟨q, by simp, Finset.mem_image_of_mem _ m⟩)
    · simp [j, (Submodule.Quotient.mk_eq_zero _).2 h]
  have := Submodule.finiteDimensional_of_le le
  let b := Module.finBasis k (P.map F)
  choose u hu e using fun i => (b i).2
  choose f hf using fun i => LinearMap.exists_extend (b.coord i)
  replace hf i (w : P.map F) : f i w = b.repr w i := congr($(hf i) w)
  refine ⟨_, (Submodule.finrank_mono le).trans <| (finrank_span_finset_le_card T).trans <|
    Finset.card_biUnion_le_card_mul .univ _ _ fun q _ => Finset.card_image_le.trans (card q), u, fun i q => f i ∘ₗ j q, hu,
    fun i q z h => by simp [j, (Submodule.Quotient.mk_eq_zero _).2 h], fun i i' => ?_, fun q v h => ?_⟩ <;>
    simp only [LinearMap.comp_apply, ← map_sum, sum]
  · simp [e, hf, Finsupp.single_apply, eq_comm]
  · have c := congrArg Subtype.val (b.sum_repr ⟨F v, v, h, rfl⟩)
    simp only [← hf, Submodule.coe_sum, Submodule.coe_smul] at c
    have : F (v - ∑ i, f i (F v) • u i) = 0 := by simp only [map_sub, map_sum, map_smul, e, c, sub_self]
    exact (Submodule.Quotient.mk_eq_zero _).1 (congrFun this q)

variable [IsAlgClosed k] [X.Projective]

theorem exists_lead {y : X.Point} (max : IsMax y) {l} (E : y.Equations y.ideal l) (J : Ideal X.A) (g : X.G) : ∃ u : y.Germ J, ∀ z, HasDeg g z →
    ∃ (c : k) (w : Fin l.length → y.Germ J), (∀ i, HasDeg (g - (l.get i).deg) (w i)) ∧ z = c • u + ∑ i, (l.get i).val • w i := by
  obtain ⟨h, amp⟩ := X.exists_ample
  obtain ⟨g, h, -, hg, -, hh, rfl⟩ := amp.exists_sub g
  obtain ⟨x, hx, nx⟩ := hg y
  obtain ⟨x', hx', nx'⟩ := hh y
  obtain ⟨u, hu⟩ := exists_quotient J (s := ⟨h, x', hx'⟩) nx' x
  refine ⟨u, fun z ⟨s, hs, a, ha, hz⟩ => ?_⟩
  have a₁ : a * x' ∈ X.deg (g + s.deg) := X.mul_mem ha hx'
  obtain ⟨c, m⟩ := Point.exists_ratio max a₁ (X.mul_mem hx s.mem) (y.isPrime.mul_notMem nx hs)
  obtain ⟨b, hb, m⟩ := E.span _ m
  have a₂ := sub_mem a₁ (Submodule.smul_mem _ c (X.mul_mem hx s.mem rfl))
  obtain ⟨t, ht, m⟩ := exists_form_mul_mem (J := .span (.range fun i => (l.get i).val)) a₂ hb <| Ideal.span_mono (fun _ h => by
    obtain ⟨s, h', rfl⟩ := List.mem_map.1 h
    exact (List.get_of_mem h').imp fun _ => congrArg Form.val) m
  obtain ⟨r, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
  replace e := congrArg (X.O.proj (t.deg + (g + s.deg))) e
  have pr i d : X.O.proj d (r i * (l.get i).val) = X.O.proj (d - (l.get i).deg) (r i) * (l.get i).val := X.O.proj_smul_right (l.get i).mem d (r i)
  simp only [map_sum, pr, X.O.proj_of_mem (X.mul_mem t.mem a₂ rfl)] at e
  have n : (t * s * ⟨h, x', hx'⟩).val ∉ y.ideal := y.isPrime.mul_notMem (y.isPrime.mul_notMem ht hs) nx'
  choose w hw using fun i => exists_quotient J n (X.O.proj (t.deg + (g + s.deg) - (l.get i).deg) (r i))
  refine ⟨c, w, fun i => ⟨_, n, _, by convert X.O.proj_mem _ (r i) using 2; simp; abel_nf, hw i⟩, (Point.isUnit_germ n).mul_left_cancel ?_⟩
  simp only [Algebra.smul_def, IsScalarTower.algebraMap_apply k X.A (y.Germ J)] at hw hu hz e ⊢
  replace e := congrArg (algebraMap X.A (y.Germ J)) e
  simp only [map_sum, map_mul, map_sub, ← hw, mul_assoc, ← Finset.mul_sum, mul_comm (w _), Form.val_mul] at e ⊢
  linear_combination algebraMap _ _ t.val * algebraMap _ _ x' * hz - e -
    algebraMap _ _ t.val * algebraMap _ _ s.val * algebraMap X.A (y.Germ J) (algebraMap k _ c) * hu

variable [X.Integral] (smooth : X.SmoothAlong C.I)

include smooth

theorem exists_span (q : Spot C) (pos : 0 < N) (J : Ideal X.A) (g : X.G) : ∃ t : Finset (q.pt.Germ J), t.card ≤ N ^ X.dim ∧
    ∀ z, HasDeg g z → z ∈ .span k t ⊔ (q.pt.ideal ^ N • ⊤ : Submodule X.A (q.pt.Germ J)).restrictScalars k := by
  classical
  obtain ⟨l, E, len⟩ := Point.exists_equations (smooth.regular _ q.mem)
  rw [Point.height_eq, Nat.cast_inj] at len
  obtain ⟨t, c, H⟩ := exists_monomials l.get (fun i => E.mem _ (l.get_mem i)) HasDeg pos g (exists_lead q.isMax E J)
  exact ⟨t, c.trans (Nat.pow_le_pow_right pos (by omega)), H⟩

variable (Λ) in
theorem exists_summand (S : Finset (Spot C)) (pos : 0 < N) (g : X.G) : ∃ m ≤ S.card * N ^ X.dim, Nonempty (Summand Λ S N g m) := by
  obtain ⟨m, le, u, χ, hu, kill, dual, exp⟩ := exists_dual_bases (ι := S) (N := N ^ X.dim) (U := C.Germs (X.A ⊗[k] k))
    (O := fun q => q.1.pt.Germ (C.I ^ N)) (C.formal (X.const k) g) (fun q => (q.1.pt.ideal ^ N • ⊤ : Submodule X.A (q.1.pt.Germ (C.I ^ N))).restrictScalars k)
    (fun q => (scalar .id ∘ₗ C.germ q.1.pt N q.1.sheet).restrictScalars k)
    fun q => (exists_span smooth q.1 pos (C.I ^ N) g).imp fun _ H => ⟨H.1, fun _ h => H.2 _ (hasDeg_scalar h .id q.1.pt N q.1.sheet)⟩
  simp only [LinearMap.restrictScalars_apply, LinearMap.comp_apply, germ_apply, apply_scalar, LinearMap.id_apply] at dual exp
  exact ⟨m, by simpa using le, Summand.of_scalars u χ hu (fun i q a h o => kill i q (a • o) (smul_mem_top h o)) dual exp⟩

theorem exists_solution (S : Finset (Spot C)) (pos : 0 < N) {Q : ℕ} (hQ : 0 < Q) {a} {τ : C.Germs (X.A ⊗[k] Λ)} (ha : a ∈ X.deg g)
    (hτ : τ ∈ C.formal (X.const Λ) g)
    (inv : ∀ q : Spot C, ∃ x : X.Form, x.val ∉ q.pt.ideal ∧ ∃ τ', τ' * τ - x.val • 1 ∈ q.near N) {y : ι → C.Germs (X.A ⊗[k] Λ)}
    (hy : ∀ β, y β ∈ C.formal (X.const Λ) h) : ∃ w : ι → C.Germs (X.A ⊗[k] Λ), (∀ β, w β ∈ C.formal (X.const Λ) (Q • g + h - g)) ∧
      ∀ q ∈ S, Slight q N (fun β => τ * w β - a ^ Q • y β) (S.card * N ^ X.dim / Q) := by
  classical
  choose m le A using fun i : ℕ => exists_summand Λ smooth S pos (i • g + h)
  obtain ⟨i, hi, small⟩ : ∃ i ∈ Finset.range Q, (m (i + 1) - m i : ℝ) ≤ S.card * N ^ X.dim / Q := by
    refine Finset.exists_le_of_sum_le ⟨0, by simpa⟩ ?_
    rw [Finset.sum_range_sub (m · : ℕ → ℝ), Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
    exact (sub_le_self _ (by positivity)).trans (mod_cast le Q)
  obtain ⟨τ', inv⟩ : ∃ τ', ∀ q : Spot C, τ' * τ - 1 ∈ q.near N := by
    choose x hx σ e using inv
    choose ψ hψ using fun q n => ((Point.isUnit_germ (J := C.I ^ n) (hx q)).smul_bijective).2 (σ q q.pt n q.sheet)
    simp only [algebraMap_smul] at hψ
    refine ⟨fun y n γ => if z : y ∈ C.Z ∧ IsMax y then ψ ⟨y, γ, z.1, z.2⟩ n else 0, fun q => mem_near.2 fun n => (Point.germ_cancel_mem (hx q)).1 ?_⟩
    simp only [Pi.sub_apply, Pi.mul_apply, dite_eq_left (And.intro q.mem q.isMax), smul_sub, ← smul_mul_assoc]
    rw [hψ q n]; exact mem_near.1 (e q) n
  obtain ⟨w, hw, s⟩ := (A i).some.solve (show (i + 1) • g + h = g + (i • g + h) by module ▸ (A (i + 1)).some) hτ (fun q _ => inv q)
    fun β => smul_mem_formal (X.pow_mem ha (i + 1)) (hy β) (by module)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt (Finset.mem_range.1 hi))
  refine ⟨fun β => a ^ j • w β, fun β => smul_mem_formal (X.pow_mem ha j) (hw β) (by rw [Nat.succ_eq_add_one]; module), fun q hq κ _ r f b c => ?_⟩
  exact RankLE.mono ((s q hq).mul (a ^ j • 1) (fun β => by
    rw [mul_smul_comm, smul_mul_assoc, one_mul, pow_add a j, mul_smul, smul_sub, sub_self]; exact zero_mem _) κ r f b c) small

end RamanujanBound.Symbols

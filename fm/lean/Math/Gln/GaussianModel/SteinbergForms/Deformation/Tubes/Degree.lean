import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.GenericFreeness

noncomputable section

namespace SteinbergForms.Deform.Tube

open SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Half.Coef Submodule Filter Topology
open SteinbergRankThree.Datum (ℓ)
open Algebra (adjoin)
open Fintype (card)
open scoped Pointwise

variable [SteinbergRankThree.Datum] {𝕜 : Coef} {ι A : Type} [Fintype ι] [CommRing A] [Algebra 𝕜.int A] {w : ι → ℝ} {t t' : ℝ} {D D' c : ℕ} {x y : A} {a : ι →₀ ℕ}

def mon (T : ι → A) (a : ι →₀ ℕ) : A := ∏ i, T i ^ a i

@[simp] theorem mon_zero (T : ι → A) : mon T 0 = 1 := by simp [mon]

theorem mon_add (T : ι → A) (a b) : mon T (a + b) = mon T a * mon T b := by simp [mon, pow_add, Finset.prod_mul_distrib]

@[simp] theorem mon_single (T : ι → A) (i n) : mon T (.single i n) = T i ^ n := by classical simp [mon, Finsupp.single_apply]

@[elab_as_elim] theorem induction_single {P : (ι →₀ ℕ) → Prop} (a) (zero : P 0) (succ : ∀ i a, P a → P (.single i 1 + a)) : P a := by
  induction a using Finsupp.induction with
  | zero => exact zero
  | single_add i n a _ z h => clear z; induction n with
    | zero => simpa
    | succ n k => simpa only [add_comm n, Finsupp.single_add, add_assoc] using succ i _ k

theorem adjoin_eq_span_mon {R : Type} [CommRing R] [Algebra R A] (T : ι → A) : (adjoin R (.range T)).toSubmodule = span R (.range (mon T)) := by
  rw [Algebra.adjoin_eq_span]; congr 1; ext; simp [Submonoid.mem_closure_range_iff, mon, eq_comm]

theorem ell_smul (n : ℕ) (x : A) : (ℓ : 𝕜.int) ^ n • x = (ℓ : A) ^ n * x := by rw [Algebra.smul_def, map_pow, map_natCast]

variable (𝕜 ι A) in
structure Pair where
  E : Subalgebra 𝕜.int A
  T : ι → A

namespace Pair

variable (τ τ' : Pair 𝕜 ι A)

def cut (w : ι → ℝ) (D : ℕ) (t : ℝ) : Submodule 𝕜.int A := span 𝕜.int (insert ((ℓ : A) ^ D) (mon τ.T '' {a | t ≤ a.weight w})) * τ.E.toSubmodule

def len (w : ι → ℝ) (D : ℕ) (t : ℝ) : ℝ := ordLen τ.E.toSubmodule (τ.cut w D t)

def degree : ℝ := limUnder atTop fun t => τ.len 1 1 t / (low (1 : ι → ℝ) t).card

structure IsFinite : Prop where
  mem (i : ι) : τ.T i ∈ τ.E
  fin : ∃ S ≤ τ.E.toSubmodule, S.FG ∧ τ.E.toSubmodule ≤ (adjoin 𝕜.int (.range τ.T)).toSubmodule * S ⊔ (ℓ : 𝕜.int) • τ.E.toSubmodule

structure Isog (w : ι → ℝ) (t : ℝ) (c : ℕ) : Prop where
  le : τ.E ≤ τ'.E
  cut (D : ℕ) : τ.cut w D t ≤ τ'.cut w D t
  coker (D : ℕ) : (ℓ : 𝕜.int) ^ c • τ'.E.toSubmodule ≤ τ.E.toSubmodule ⊔ τ'.cut w D t
  ker (D : ℕ) : ∀ x ∈ τ.E, x ∈ τ'.cut w D t → (ℓ : 𝕜.int) ^ c • x ∈ τ.cut w D t

variable {τ τ'}

theorem smul_mem_cut (m : x ∈ τ.E) : (ℓ : 𝕜.int) ^ D • x ∈ τ.cut w D t := ell_smul (𝕜 := 𝕜) D x ▸ mul_mem_mul (subset_span (.inl rfl)) m

theorem mon_mem_cut (l : t ≤ a.weight w) (m : x ∈ τ.E) : mon τ.T a * x ∈ τ.cut w D t := mul_mem_mul (subset_span (.inr ⟨a, l, rfl⟩)) m

theorem cut_le {N : Submodule 𝕜.int A} (h : ∀ x ∈ τ.E, (ℓ : 𝕜.int) ^ D • x ∈ N) (k : ∀ a : ι →₀ ℕ, t ≤ a.weight w → ∀ x ∈ τ.E, mon τ.T a * x ∈ N) :
    τ.cut w D t ≤ N := mul_le.2 fun _ m x n => (span_le (p := N.comap (.mulRight _ x))).2 (by
      rintro _ (rfl | ⟨a, l, rfl⟩); exacts [(ell_smul (𝕜 := 𝕜) D x ▸ h x n :), k a l x n]) m

theorem mul_mem_of_cut {N : Submodule 𝕜.int A} (m : x ∈ τ.cut w D t) (h : ∀ x ∈ τ.E, (ℓ : 𝕜.int) ^ D • (y * x) ∈ N)
    (k : ∀ a : ι →₀ ℕ, t ≤ a.weight w → ∀ x ∈ τ.E, mon τ.T a * (y * x) ∈ N) : y * x ∈ N :=
  cut_le (N := N.comap (.mulLeft _ y)) (by simpa using h) (by simpa [mul_left_comm y] using k) m

theorem mul_mem_cut (n : y ∈ τ.E) (m : x ∈ τ.cut w D t) : y * x ∈ τ.cut w D t :=
  mul_mem_of_cut m (fun _ m => smul_mem_cut (mul_mem n m)) fun _ l _ m => mon_mem_cut l (mul_mem n m)

theorem cut_anti (l : t ≤ t') : τ.cut w D t' ≤ τ.cut w D t := cut_le (fun _ => smul_mem_cut) fun _ k _ => mon_mem_cut (l.trans k)

theorem mon_mem (h : ∀ i, τ.T i ∈ τ.E) (a) : mon τ.T a ∈ τ.E := prod_mem fun i _ => pow_mem (h i) _

theorem cut_le_self (h : ∀ i, τ.T i ∈ τ.E) : τ.cut w D t ≤ τ.E.toSubmodule :=
  cut_le (fun _ m => τ.E.smul_mem m _) fun a _ _ => τ.E.mul_mem (mon_mem h a)

@[simp] theorem len_zero : τ.len w 0 t = 0 := ordLen_of_le fun x m => by simpa using smul_mem_cut (τ := τ) (D := 0) (w := w) (t := t) m

theorem thin_of_span {b : Finset A} (s : ↑b ⊆ (τ.E : Set A)) (h : τ.E.toSubmodule ≤ span 𝕜.int b ⊔ τ.cut w D t) :
    Thin τ.E.toSubmodule (τ.cut w D t) (b.card * D) := (thin_finset fun _ m => smul_mem_cut (s m)).mono' h le_rfl

theorem isog_of_smul {E E' : Subalgebra 𝕜.int A} (l : E ≤ E') (h : ∀ x ∈ E', (ℓ : 𝕜.int) ^ c • x ∈ E) (T : ι → A) : Isog ⟨E, T⟩ ⟨E', T⟩ w t c where
  le := l
  cut _ := mul_le_mul_right (by exact l) _
  coker _ := by rintro _ ⟨x, m, rfl⟩; exact mem_sup_left (h x m)
  ker D x _ m := by
    simp only [ell_smul] at *
    exact mul_mem_of_cut m (fun x m => smul_mem_cut (h x m)) fun _ l x m => mon_mem_cut (τ := ⟨E, T⟩) l (h x m)

theorem cut_le_cut {κ : ℝ} (p : 0 ≤ κ) (e : τ'.E = τ.E) (m : ∀ i, τ.T i ∈ τ.E) (m' : ∀ i, τ'.T i ∈ τ'.E)
    (h : ∀ i, ∃ J : ℕ, w i ≤ κ * J ∧ τ'.T i ∈ span 𝕜.int (τ.T '' {j | w j = w i}) ⊔ (ℓ : 𝕜.int) ^ J • τ.E.toSubmodule) :
    τ'.cut w D t ≤ τ.cut w D (t - κ * D) := by
  refine cut_le (fun _ m => smul_mem_cut (e ▸ m)) fun a l x n => cut_anti (sub_le_sub_right l _) (mul_comm x _ ▸ mul_mem_cut (e ▸ n) ?_)
  clear l
  induction a using induction_single generalizing D with
  | zero => simpa using mon_mem_cut (τ := τ) (w := w) (D := D) (a := 0) (t := -(κ * D)) (by simpa using mul_nonneg p D.cast_nonneg) (one_mem _)
  | succ i a k =>
    obtain ⟨J, l, h⟩ := h i
    obtain ⟨y, p, _, ⟨z, q, rfl⟩, E⟩ := mem_sup.1 h
    simp only [mon_add, mon_single, pow_one, map_add, Finsupp.weight_single, one_smul, ← E, add_mul]
    refine add_mem ((span_le (p := (τ.cut ..).comap (.mulRight _ _))).2 ?_ p) ?_
    · rintro _ ⟨j, e : _ = _, rfl⟩
      refine mul_mem_of_cut (y := τ.T j) (k (D := D)) (fun x n => smul_mem_cut (mul_mem (m j) n)) fun b l x n => ?_
      rw [← mul_assoc, ← pow_one (τ.T j), ← mon_single, ← mon_add]
      exact mon_mem_cut (by simp only [map_add, Finsupp.weight_single, one_smul]; linarith) n
    rw [DistribSMul.toLinearMap_apply]
    obtain j | j := le_total D J <;> obtain ⟨D, rfl⟩ := exists_add_of_le j
    · rw [smul_mul_assoc, pow_add, mul_smul]; exact smul_mem_cut (τ.E.smul_mem (τ.E.mul_mem q (e ▸ mon_mem m' a)) _)
    refine mul_mem_of_cut (k (D := D)) (fun x n => ?_) fun b k x n => mon_mem_cut (by push_cast; linarith) (mul_mem (τ.E.smul_mem q _) n)
    rw [smul_mul_assoc, smul_smul, ← pow_add, add_comm D]; exact smul_mem_cut (τ.E.mul_mem q n)

namespace IsFinite

variable (h : τ.IsFinite)

include h

theorem extend {E : Subalgebra 𝕜.int A} (l : τ.E ≤ E) {S} (f : S.FG) (s : S ≤ E.toSubmodule) (k : E.toSubmodule ≤ τ.E.toSubmodule * S) : IsFinite ⟨E, τ.T⟩ := by
  obtain ⟨R, r, g, e⟩ := h.fin
  have m {X} (x : X ≤ τ.E.toSubmodule) : X * S ≤ E.toSubmodule := mul_le.2 fun _ a _ b => E.mul_mem (l (x a)) (s b)
  refine ⟨fun i => l (h.mem i), R * S, m r, g.mul f, k.trans ?_⟩
  nth_grw 1 [e]; rw [Submodule.sup_mul, mul_assoc, smul_mul_assoc]; exact sup_le_sup_left (smul_mono_right _ (m le_rfl)) _

theorem map (f : A →ₐ[𝕜.int] A) : IsFinite ⟨τ.E.map f, f ∘ τ.T⟩ := by
  obtain ⟨R, r, g, e⟩ := h.fin
  refine ⟨fun i => ⟨_, h.mem i, rfl⟩, R.map f.toLinearMap, map_mono r, g.map _, (map_mono (f := f.toLinearMap) e).trans ?_⟩
  simp only [Submodule.map_sup, Submodule.map_mul, map_pointwise_smul, Set.range_comp, ← AlgHom.map_adjoin, Subalgebra.map_toSubmodule, le_refl]

theorem exists_module : ∃ (M : Type) (_ : AddCommGroup M) (_ : Module 𝕜.int M) (_ : Module (MvPolynomial ι 𝕜.int) M) (_ : IsScalarTower 𝕜.int (MvPolynomial ι 𝕜.int) M)
    (j : M →ₗ[𝕜.int] A), Function.Injective j ∧ Submodule.map j ⊤ = τ.E.toSubmodule ∧ ∀ (p : MvPolynomial ι 𝕜.int) x, j (p • x) = MvPolynomial.aeval τ.T p * j x := by
  let f : MvPolynomial ι 𝕜.int →ₐ[𝕜.int] τ.E := MvPolynomial.aeval fun i => ⟨_, h.mem i⟩
  let := f.toAlgebra
  exact ⟨τ.E, inferInstance, inferInstance, Algebra.toModule, .of_algHom f, τ.E.val.toLinearMap, Subtype.val_injective, τ.E.toSubmodule.map_subtype_top,
    fun p x => congrArg (· * x.1) (MvPolynomial.comp_aeval_apply _ τ.E.val p)⟩

theorem map_cutIdeal {M : Type} [AddCommGroup M] [Module 𝕜.int M] [Module (MvPolynomial ι 𝕜.int) M] [IsScalarTower 𝕜.int (MvPolynomial ι 𝕜.int) M] {j : M →ₗ[𝕜.int] A}
    (top : Submodule.map j ⊤ = τ.E.toSubmodule) (sm : ∀ (p : MvPolynomial ι 𝕜.int) x, j (p • x) = MvPolynomial.aeval τ.T p * j x) (w D t) :
    ((cutIdeal 𝕜 w D t • ⊤ : Submodule (MvPolynomial ι 𝕜.int) M).restrictScalars 𝕜.int).map j = τ.cut w D t := by
  have k {p x} (m : p ∈ cutIdeal 𝕜 w D t) (n : x ∈ τ.E) :
      MvPolynomial.aeval τ.T p * x ∈ ((cutIdeal 𝕜 w D t • ⊤ : Submodule (MvPolynomial ι 𝕜.int) M).restrictScalars 𝕜.int).map j := by
    obtain ⟨y, -, rfl⟩ := top.ge n
    rw [← sm]; exact mem_map_of_mem ((restrictScalars_mem ..).2 (smul_mem_smul m mem_top))
  refine le_antisymm ?_ (cut_le (fun x m => by simpa only [ell_smul, map_pow, map_natCast] using k (subset_span (.inl rfl)) m)
    fun a l x m => by simpa only [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod_pow, mon] using k (subset_span (.inr ⟨a, l, rfl⟩)) m)
  rintro _ ⟨x, m, rfl⟩
  refine smul_induction_on (p := fun x => j x ∈ τ.cut w D t) ((restrictScalars_mem ..).1 m) (fun p m x _ => ?_) fun _ _ a b => by rw [map_add]; exact add_mem a b
  have n : j x ∈ τ.E := top.le ⟨x, trivial, rfl⟩
  rw [sm]
  induction m using span_induction with
  | mem p m =>
    obtain rfl | ⟨a, l, rfl⟩ := m
    · simpa [ell_smul] using smul_mem_cut (w := w) (D := D) (t := t) n
    · simpa [MvPolynomial.aeval_monomial, mon] using mon_mem_cut (D := D) l n
  | zero => simp
  | add _ _ _ _ a b => simpa [add_mul] using add_mem a b
  | smul p _ _ a =>
    simpa [mul_assoc] using mul_mem_cut (Algebra.adjoin_le (Set.range_subset_iff.2 h.mem) ((Algebra.adjoin_range_eq_range_aeval 𝕜.int τ.T).ge ⟨p, rfl⟩)) a

variable [Module.IsTorsionFree 𝕜.int A]

theorem exists_degree' : ∃ d : ℝ, ∀ w : ι → ℝ, (∀ i, 0 < w i) → ∃ b : ℝ → Finset A,
    (∀ t, ↑(b t) ⊆ (τ.E : Set A) ∧ ∀ D, τ.E.toSubmodule ≤ span 𝕜.int (b t) ⊔ τ.cut w D t) ∧
    Tendsto (fun t => ((b t).card / (low w t).card : ℝ)) atTop (𝓝 d) ∧
    Tendsto (fun p : ℝ × ℕ+ => τ.len w p.2 p.1 / (p.2 : ℕ) / (low w p.1).card) (atTop ×ˢ ⊤) (𝓝 d) := by
  classical
  obtain ⟨_, l, ⟨s, rfl⟩, k⟩ := h.fin
  let P := MvPolynomial ι 𝕜.int
  obtain ⟨M, _, _, _, _, j, inj, top, sm⟩ := h.exists_module
  have := inj.moduleIsTorsionFree j j.map_smul
  have e := h.map_cutIdeal top sm
  obtain ⟨d, a, H⟩ := exists_rank (𝕜 := 𝕜) (ι := ι) M (s.preimage j inj.injOn) <| by
    set N := span P (s.preimage j inj.injOn : Set M) ⊔ (ℓ : P) • ⊤
    have n {x} (m : x ∈ N) : j x ∈ (N.restrictScalars 𝕜.int).map j := ⟨x, m, rfl⟩
    refine fun x _ => (Submodule.map_le_map_iff_of_injective inj ⊤ (N.restrictScalars 𝕜.int)).1 (top.trans_le (k.trans (sup_le (mul_le.2 fun y m => ?_) ?_))) (mem_top (x := x))
    · obtain ⟨p, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval 𝕜.int τ.T).le m
      refine (span_le (p := ((N.restrictScalars 𝕜.int).map j).comap (.mulLeft _ (MvPolynomial.aeval τ.T p)))).2 fun x m => ?_
      obtain ⟨x, -, rfl⟩ := top.ge (l (subset_span m))
      exact Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (sm p x).symm (n (mem_sup_left (smul_mem _ p (subset_span (by simpa using m))))))
    · rintro _ ⟨x, m, rfl⟩
      obtain ⟨x, -, rfl⟩ := top.ge m
      exact Set.mem_of_eq_of_mem (by simp [Nat.cast_smul_eq_nsmul]) (n (mem_sup_right (mem_smul_top.2 ⟨x, rfl⟩)))
  refine ⟨d, fun w hw => ?_⟩
  choose b c H using H w hw
  have g (t) : ↑((b t).map ⟨j, inj⟩) ⊆ (τ.E : Set A) ∧ ∀ D, τ.E.toSubmodule ≤ span 𝕜.int ((b t).map ⟨j, inj⟩) ⊔ τ.cut w D t :=
    ⟨by rw [Finset.coe_map]; exact Set.image_subset_iff.2 fun x _ => top.le ⟨x, trivial, rfl⟩,
      fun D => by rw [← top, ← (H t D).1, Submodule.map_sup, e, map_span, Finset.coe_map]; rfl⟩
  have lo (t) (D : ℕ+) : d * ((low w t).card - (lowNondivisibleMonomials w t a).card) ≤ τ.len w D t / (D : ℕ) := by
    rw [le_div_iff₀ (by simp), len, ← top, ← e, ordLen_map, comap_map_eq_of_injective inj]; exact (H t D).2
  have hi (t) (D : ℕ+) : τ.len w D t / (D : ℕ) ≤ (b t).card := (div_le_iff₀ (by simp)).2 (by simpa using! (thin_of_span (g t).1 ((g t).2 D)).le)
  have o : Tendsto (fun t => ((low w t).card / (low w t).card : ℝ)) atTop (𝓝 1) := by simpa using tendsto_card_low_div hw one_pos 0
  have r : Tendsto (fun t => ((lowNondivisibleMonomials w t a).card / (low w t).card : ℝ)) atTop (𝓝 0) := by
    simpa [card_boundaryLayer_eq_sub hw, sub_div, ← sub_eq_add_neg] using o.sub (tendsto_card_low_div hw one_pos (-a.weight w))
  have A : Tendsto (fun t => (d * ((low w t).card - (lowNondivisibleMonomials w t a).card) / (low w t).card : ℝ)) atTop (𝓝 d) := by
    simpa [mul_div_assoc, sub_div] using (o.sub r).const_mul (d : ℝ)
  have B : Tendsto (fun t => ((b t).card / (low w t).card : ℝ)) atTop (𝓝 d) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le A (by simpa only [one_mul, zero_mul, add_zero] using (o.mul_const (d : ℝ)).add (r.mul_const ((s.preimage j inj.injOn).card : ℝ)))
      (fun t => by dsimp; grw [lo t 1, hi]) fun t => by dsimp only; grw [c]; push_cast; exact le_of_eq (by ring)
  exact ⟨_, g, by simpa using B, tendsto_of_tendsto_of_tendsto_of_le_of_le (A.comp tendsto_fst) (B.comp tendsto_fst)
    (fun p => by dsimp; grw [lo _ p.2]) fun p => by dsimp; grw [hi]⟩

variable (hw : ∀ i, 0 < w i)

include hw

theorem exists_degree : ∃ b : ℝ → Finset A, (∀ t, ↑(b t) ⊆ (τ.E : Set A) ∧ ∀ D, τ.E.toSubmodule ≤ span 𝕜.int (b t) ⊔ τ.cut w D t) ∧
    Tendsto (fun t => ((b t).card / (low w t).card : ℝ)) atTop (𝓝 τ.degree) ∧
    Tendsto (fun p : ℝ × ℕ+ => τ.len w p.2 p.1 / (p.2 : ℕ) / (low w p.1).card) (atTop ×ˢ ⊤) (𝓝 τ.degree) := by
  obtain ⟨d, k⟩ := h.exists_degree'
  obtain ⟨-, -, -, t⟩ := k 1 fun _ => one_pos
  rw [show τ.degree = d from Tendsto.limUnder_eq (by simpa [Function.comp_def] using t.comp (tendsto_id.prodMk (tendsto_top (f := fun _ => 1))))]
  exact k w hw

theorem thin (D t) : Thin τ.E.toSubmodule (τ.cut w D t) (τ.len w D t) :=
  let ⟨_, b, _⟩ := h.exists_degree hw; thin_of_fin (thin_of_span (b t).1 ((b t).2 D)).fin

theorem tendsto (D : ℝ → ℕ+) : Tendsto (fun t => τ.len w (D t) t / (D t : ℕ) / (low w t).card) atTop (𝓝 τ.degree) :=
  let ⟨_, _, _, k⟩ := h.exists_degree hw; (k.comp (tendsto_id.prodMk (tendsto_top (f := D))) :)

theorem tendsto_one : Tendsto (fun t => τ.len w 1 t / (low w t).card) atTop (𝓝 τ.degree) := by simpa using h.tendsto hw 1

theorem tendsto_len {I : Type*} {l : Filter I} {N t : I → ℝ} {D : I → ℕ} {θ ν : ℝ} (n : Tendsto N l atTop) (d : Tendsto (fun i => D i / N i) l (𝓝 θ))
    (k : Tendsto (fun i => t i / N i) l (𝓝 ν)) (p : 0 < ν) :
    Tendsto (fun i => τ.len w (D i) (t i) / (N i * N i ^ card ι)) l (𝓝 (θ * (τ.degree * (vol w * ν ^ card ι)))) := by
  obtain ⟨-, -, -, T⟩ := h.exists_degree hw
  refine (d.mul ((T.comp ((n.num p k).prodMk (tendsto_top (f := fun i => (D i).toPNat')))).mul (tendsto_card_low' hw n k p))).congr' ?_
  filter_upwards [(n.num p k).eventually_gt_atTop 0] with i p
  have := card_low_pos hw p
  obtain z | z := (D i).eq_zero_or_pos <;> simp [z]
  field_simp

theorem thin_smul (c D t) : Thin τ.E.toSubmodule ((ℓ : 𝕜.int) ^ c • τ.E.toSubmodule ⊔ τ.cut w D t) (τ.len w c t) :=
  (h.thin hw c t).mono le_rfl (cut_le (fun x m => mem_sup_left ⟨x, m, rfl⟩) fun _ l _ m => mem_sup_right (mon_mem_cut l m))

theorem thin_ker (i : τ.Isog τ' w t c) (D) : Thin (τ.E.toSubmodule ⊓ τ'.cut w D t) (τ.cut w D t) (τ.len w c t) :=
  (h.thin_smul hw c D t).torsion (h.thin hw D t).fin (cut_le_self h.mem) inf_le_left fun x m => i.ker D x m.1 m.2

theorem degree_eq_of_isog (h' : τ'.IsFinite) (i : ∀ t, ∃ c, τ.Isog τ' w t c) : τ.degree = τ'.degree := by
  choose c i using i
  have b (D t) : |τ.len w D t - τ'.len w D t| ≤ max (τ.len w (c t) t) (τ'.len w (c t) t) := abs_sub_le_iff.2 <| by
    refine ⟨le_max_of_le_left (sub_le_iff_le_add'.2 ?_), le_max_of_le_right (sub_le_iff_le_add.2 ?_)⟩
    · exact ((thin_inf_iff.2 ((h'.thin hw D t).mono (X' := τ.E.toSubmodule) (i t).le le_rfl)).trans (h.thin_ker hw (i t) D)).le
    · exact ((h'.thin_smul hw _ D t).trans ((h.thin hw D t).mono' (sup_le ((i t).coker D) le_sup_right) ((i t).cut D))).le
  choose D d using fun t => exists_nat_ge (max (τ.len w (c t) t) (τ'.len w (c t) t) * t)
  refine sub_eq_zero.1 (tendsto_nhds_unique ((h.tendsto hw fun t => (D t).succPNat).sub (h'.tendsto hw fun t => (D t).succPNat))
    (squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun t p => ?_) tendsto_inv_atTop_zero))
  simp only [← sub_div, norm_div, Real.norm_natCast, Nat.succPNat_coe]
  grw [div_le_self (by positivity) (mod_cast card_low_pos hw p), Real.norm_eq_abs, b, ← one_div, div_le_div_iff₀ (by positivity) p, d]; simp

theorem degree_le_of_cut (h' : τ'.IsFinite) (e : τ'.E = τ.E) {κ : ℝ} (k : ∀ t, τ'.cut w 1 t ≤ τ.cut w 1 (t - κ)) : τ.degree ≤ τ'.degree := by
  have := ((h'.tendsto_one hw).comp (tendsto_atTop_add_const_right _ κ tendsto_id)).mul (tendsto_card_low_div hw one_pos κ)
  rw [one_pow, mul_one] at this
  refine le_of_tendsto_of_tendsto (h.tendsto_one hw) this ((eventually_gt_atTop (-κ)).mono fun t p => ?_)
  have := card_low_pos hw (t := t + κ) (by linarith)
  dsimp; rw [one_mul, div_mul_div_cancel₀ (by positivity)]; gcongr
  exact ((h'.thin hw 1 (t + κ)).mono (by rw [e]) (by simpa using k (t + κ))).le

end IsFinite

end Pair

end SteinbergForms.Deform.Tube

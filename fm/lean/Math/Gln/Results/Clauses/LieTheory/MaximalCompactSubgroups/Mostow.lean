import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.Defs

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Kronecker

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

namespace MostowTheorem

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

def T (d : ℕ) (x : Matrix n n ℂ) : Matrix (Fin d → n ⊕ Unit) (Fin d → n ⊕ Unit) ℂ :=
  matrixTensorPower d (fromBlocks x 0 0 (1 : Matrix Unit Unit ℂ))

theorem T_mul (ht : St_Tens) (d : ℕ) (x y : Matrix n n ℂ) : T d (x * y) = T d x * T d y := by
  simp [T, ← ht.tensorPowerMul, fromBlocks_multiply]

theorem T_one (ht : St_Tens) (d : ℕ) : T d (1 : Matrix n n ℂ) = 1 := by
  simp [T, ht.tensorPowerOne]

omit [Fintype n] [DecidableEq n] in
theorem tensorPower_conjTranspose (d : ℕ) (x : Matrix n n ℂ) : matrixTensorPower d xᴴ = (matrixTensorPower d x)ᴴ := by
  ext i j
  simp [matrixTensorPower, conjTranspose_apply]

omit [Fintype n] [DecidableEq n] in
theorem T_star (d : ℕ) (x : Matrix n n ℂ) : T d xᴴ = (T d x)ᴴ := by
  simp [T, ← tensorPower_conjTranspose, fromBlocks_conjTranspose]

omit [Fintype n] [DecidableEq n] in
theorem poly_lin (p : MvPolynomial (n × n) ℂ) : ∃ d₀ : ℕ, ∀ d ≥ d₀,
    ∃ L : Matrix (Fin d → n ⊕ Unit) (Fin d → n ⊕ Unit) ℂ →ₗ[ℂ] ℂ,
      ∀ x : Matrix n n ℂ, p.eval (fun q => x q.1 q.2) = L (T d x) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun d _ => ⟨⟨⟨fun M => a * M (fun _ => Sum.inr ()) (fun _ => Sum.inr ()), ?_⟩, ?_⟩, ?_⟩⟩
    · intro M N; simp [mul_add]
    · intro c M; simp [mul_left_comm]
    · intro x; simp [T, matrixTensorPower]
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨max a b, fun d hd => ?_⟩
    obtain ⟨L, hL⟩ := ha d (le_of_max_le_left hd)
    obtain ⟨L', hL'⟩ := hb d (le_of_max_le_right hd)
    exact ⟨L + L', fun x => by simp [hL, hL']⟩
  | mul_X p q hp =>
    obtain ⟨a, ha⟩ := hp
    refine ⟨a + 1, fun d hd => ?_⟩
    obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    obtain ⟨L, hL⟩ := ha d (by omega)
    let S : Matrix (Fin (d + 1) → n ⊕ Unit) (Fin (d + 1) → n ⊕ Unit) ℂ →ₗ[ℂ]
        Matrix (Fin d → n ⊕ Unit) (Fin d → n ⊕ Unit) ℂ :=
      ⟨⟨fun M => Matrix.of fun i j => M (Fin.cons (Sum.inl q.1) i) (Fin.cons (Sum.inl q.2) j), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    refine ⟨L ∘ₗ S, fun x => ?_⟩
    have : S (T (d + 1) x) = x q.1 q.2 • T d x := by
      ext i j
      change T (d + 1) x (Fin.cons (Sum.inl q.1) i) (Fin.cons (Sum.inl q.2) j) = x q.1 q.2 * T d x i j
      simp [T, matrixTensorPower, Fin.prod_univ_succ]
    simp [this, hL, mul_comm]

theorem criterion (H : Subgroup (GL n ℂ)) (hH : IsAlg H) : ∃ d : ℕ, ∀ g : GL n ℂ,
    T d g.val ∈ Submodule.span ℂ (Set.range fun h : H => T d h.val.val) → g ∈ H := by
  let I : Ideal (MvPolynomial (n × n) ℂ) :=
    ⨅ h : H, RingHom.ker (MvPolynomial.eval fun q : n × n => h.val.val q.1 q.2)
  have hI : ∀ p, p ∈ I ↔ ∀ h : H, MvPolynomial.eval (fun q : n × n => h.val.val q.1 q.2) p = 0 := by
    intro p
    simp only [I, Ideal.mem_iInf, RingHom.mem_ker]
  obtain ⟨s, hs⟩ : I.FG := IsNoetherian.noetherian I
  choose D hD using fun p : MvPolynomial (n × n) ℂ => poly_lin p
  refine ⟨s.sup D, fun g hg => hH fun f hf => ?_⟩
  have hle : I ≤ RingHom.ker (MvPolynomial.eval fun q : n × n => g.val q.1 q.2) := by
    rw [← hs, Ideal.span_le]
    intro p hp
    obtain ⟨L, hL⟩ := hD p (s.sup D) (Finset.le_sup hp)
    have hpI : p ∈ I := hs ▸ Ideal.subset_span hp
    have : Submodule.span ℂ (Set.range fun h : H => T (s.sup D) h.val.val) ≤ LinearMap.ker L := by
      rw [Submodule.span_le]
      rintro _ ⟨h, rfl⟩
      exact (hL _).symm.trans ((hI p).1 hpI h)
    exact (hL _).trans (this hg)
  exact hle ((hI f).2 fun h => hf h.val h.2)

theorem finite_family {A V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (f : A → V) :
    ∃ (ι : Type) (_ : Fintype ι) (h : ι → A), ∀ a, f a ∈ Submodule.span ℂ (Set.range fun i => f (h i)) := by
  obtain ⟨b, hb, hsp, hli⟩ := exists_linearIndependent ℂ (Set.range f)
  have : Finite b := hli.finite
  choose h hh using fun v : b => hb v.2
  refine ⟨b, Fintype.ofFinite b, h, fun a => ?_⟩
  have : (Set.range fun i => f (h i)) = b := by
    simp only [hh, Subtype.range_coe]
  rw [this, hsp]
  exact Submodule.subset_span ⟨a, rfl⟩

theorem map_span {ι V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (L : V →ₗ[ℂ] W)
    {f : ι → V} {U : Submodule ℂ W} (hU : ∀ i, L (f i) ∈ U) {v : V} (hv : v ∈ Submodule.span ℂ (Set.range f)) : L v ∈ U := by
  have : Submodule.span ℂ (Set.range f) ≤ U.comap L := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hU i
  exact this hv

theorem adj (ho : St_Ops) (ha : St_Adjoint) {ι : Type} [Fintype ι] {h h' : ι → Matrix m m ℂ} (hh : IsHarmonic h h')
    (A : Submodule ℂ (Matrix m m ℂ)) (h1 : (1 : Matrix m m ℂ) ∈ A) (hA : ∀ i, ∀ M ∈ A, h i * M ∈ A) (i : ι) :
    (h i)ᴴ ∈ A := by
  let c : (m × m → ℂ) →ₗ[ℂ] Matrix m m ℂ := ⟨⟨fun v => Matrix.of fun a b => v (a, b), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hc : ∀ (x : Matrix m m ℂ) v, c ((x ⊗ₖ (1 : Matrix m m ℂ)) *ᵥ v) = x * c v := by
    intro x v
    ext a b
    change ((x ⊗ₖ (1 : Matrix m m ℂ)) *ᵥ v) (a, b) = ∑ j, x a j * v (j, b)
    simp [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]
  have hs := ha ι (m × m) _ _ (A.comap c) (ho.kron hh (ho.one ι m)) (by
    rintro _ ⟨i, rfl⟩ v hv
    rw [Submodule.mem_comap, hc]
    exact hA i _ hv)
  have e : c (fun q => (1 : Matrix m m ℂ) q.1 q.2) = 1 := rfl
  have := hs _ ⟨i, rfl⟩ (fun q => (1 : Matrix m m ℂ) q.1 q.2) (by rw [Submodule.mem_comap, e]; exact h1)
  rw [Submodule.mem_comap] at this
  simp only [conjTranspose_kronecker, conjTranspose_one] at this
  rwa [hc, e, Matrix.mul_one] at this

theorem blocks_sub {S S' : Set (Matrix n n ℂ)} {ι : Type} [Fintype ι] {d : ι → ℕ} {Q : ∀ i, Matrix (Fin (d i + 1)) n ℂ}
    {J : ∀ i, Matrix n (Fin (d i + 1)) ℂ} (hb : IsBlocks S Q J) (h1 : S' ⊆ S) (h2 : ∀ x ∈ S, x ∈ Submodule.span ℂ S') :
    IsBlocks S' Q J where
  same := hb.same
  other := hb.other
  total := hb.total
  comm i x hx := hb.comm i x (h1 hx)
  full i := by
    rw [eq_top_iff, ← hb.full i, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have := h2 x hx
    clear hx
    simp only [SetLike.mem_coe]
    induction this using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero => simp
    | add y z _ _ hy hz => rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem hy hz
    | smul a y _ hy => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ hy

end MostowTheorem

open MostowTheorem in
theorem mostowSelfAdjoint_of_parts : St_Zar → St_Tens → St_Blocks → St_HarmonicSum → St_Ops → St_Adjoint → MostowSelfAdjoint := by
  intro _ ht hb hs ho ha n _ _ H hH hss
  obtain ⟨d, hd⟩ := criterion H hH
  obtain ⟨κ, _, h, hh⟩ := finite_family fun x : H => (x.val.val, T d x.val.val)
  have hr : Set.range ((Units.coeHom (Matrix n n ℂ)).comp H.subtype) = subgroupMatrices H := by
    ext x
    simp [subgroupMatrices]
  obtain ⟨ι, _, e, Q, J, hB⟩ := hb H n ((Units.coeHom (Matrix n n ℂ)).comp H.subtype) (hr ▸ hss)
  have hB' : IsBlocks (Set.range fun i => (h i).val.val) Q J := by
    refine blocks_sub hB ?_ ?_
    · rintro _ ⟨i, rfl⟩
      exact ⟨h i, rfl⟩
    · rintro _ ⟨x, rfl⟩
      exact map_span (U := Submodule.span ℂ (Set.range fun i => (h i).val.val)) (LinearMap.fst ℂ _ _)
        (fun i => by exact Submodule.subset_span ⟨i, rfl⟩) (hh x)
  obtain ⟨g, hg⟩ := hs κ ι n (fun i => (h i).val) e Q J hB'
  have hT : IsHarmonic (fun i => T d (g * (h i).val * g⁻¹).val) fun i => T d (g * (h i).val * g⁻¹)⁻¹.val :=
    ho.pow d (ho.sum hg (ho.one κ Unit))
  set A := Submodule.span ℂ (Set.range fun x : H => T d x.val.val) with hA
  have hmul : ∀ x : H, ∀ M ∈ A, T d x.val.val * M ∈ A := fun x M hM =>
    map_span (U := A) (LinearMap.mulLeft ℂ (T d x.val.val))
      (fun y => by exact Submodule.subset_span ⟨x * y, T_mul ht d _ _⟩) hM
  let c := LinearMap.mulRight ℂ (T d g.val) ∘ₗ LinearMap.mulLeft ℂ (T d g⁻¹.val)
  have hc : ∀ M, c M = T d g⁻¹.val * M * T d g.val := fun _ => rfl
  have hgg : T d g⁻¹.val * T d g.val = 1 := by rw [← T_mul ht, Units.inv_mul, T_one ht]
  have hconj : ∀ x : GL n ℂ, T d (g * x * g⁻¹).val = T d g.val * T d x.val * T d g⁻¹.val := fun x => by
    rw [Units.val_mul, Units.val_mul, T_mul ht, T_mul ht]
  have h3 := adj ho ha hT (A.comap c)
    (by
      rw [Submodule.mem_comap, hc, Matrix.mul_one, hgg]
      exact Submodule.subset_span ⟨1, T_one ht d⟩)
    (by
      intro i M hM
      rw [Submodule.mem_comap, hc] at hM ⊢
      have := hmul (h i) _ hM
      rw [hconj]
      simp only [← Matrix.mul_assoc, hgg, Matrix.one_mul] at this ⊢
      exact this)
  have h4 : ∀ M ∈ Submodule.span ℂ (Set.range fun i => T d (h i).val.val),
      (T d g.val * M * T d g⁻¹.val)ᴴ ∈ A.comap c := by
    intro M hM
    induction hM using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      have := h3 i
      rwa [hconj] at this
    | zero => simp
    | add y z _ _ hy hz => rw [Matrix.mul_add, Matrix.add_mul, conjTranspose_add]; exact add_mem hy hz
    | smul a y _ hy => rw [Matrix.mul_smul, Matrix.smul_mul, conjTranspose_smul]; exact Submodule.smul_mem _ _ hy
  refine ⟨g, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨star (g * x * g⁻¹), ⟨g⁻¹ * star (g * x * g⁻¹) * g, hd _ ?_, ?_⟩, rfl⟩
  · have h5 := h4 (T d x.val)
      (map_span (U := Submodule.span ℂ (Set.range fun i => T d (h i).val.val)) (LinearMap.snd ℂ _ _)
        (fun i => by exact Submodule.subset_span ⟨i, rfl⟩) (hh ⟨x, hx⟩))
    rw [Submodule.mem_comap, hc, ← hconj, ← T_star] at h5
    rw [Units.val_mul, Units.val_mul, T_mul ht, T_mul ht]
    exact h5
  · change g * (g⁻¹ * star (g * x * g⁻¹) * g) * g⁻¹ = _
    group

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.PolarisedLatticeAction

noncomputable section
namespace ShtukaTheory.Abelian.Order
open Matrix Filter StarField
open Polynomial (aeval)

variable {ℓ : ℕ} [Fact ℓ.Prime] {O : Type} [Ring O] [Algebra ℤ_[ℓ] O] {T : Traced ℓ O} {I : Index} {h : ℕ} {c₀ : ℝ}
  {H : Frames h c₀} {w : I → Weil h c₀} {F : I → O} {Λ : Set (I → Matrix (HomologyBasisIndex (8 * h)) (HomologyBasisIndex (8 * h)) O)}

namespace Hull
variable (X : Hull T I) {ι : Type} [Fintype ι] [DecidableEq ι]

def casimirInverseMultiple : O := aeval (∑ k, X.D.a k * X.D.b k) X.D.q

def inv : X.E := ((X.D.n : X.K)⁻¹ * X.D.N) • X.π fun _ => X.casimirInverseMultiple

theorem N_ne : (X.D.N : X.K) ≠ 0 := by exact_mod_cast X.D.pos.ne'

theorem n_ne : (X.D.n : X.K) ≠ 0 := by exact_mod_cast X.D.n_pos.ne'

theorem S_fixed {M : Type} [Ring M] [Algebra X.K M] (φ : X.E →ₐ[X.K] M) (u : M) :
    ∑ k, φ (X.π fun _ => X.D.a k) * u * φ (X.π fun _ => X.D.b k) = (X.D.N : X.K) • X.A.S φ u := by
  simp only [X.fixed.S_eq, map_smul, mul_smul_comm, ← Finset.smul_sum, smul_inv_smul₀ X.N_ne]

theorem π_z : (X.π fun _ => ∑ k, X.D.a k * X.D.b k) = (X.D.N : X.K) • X.A.z := by
  simpa [hom_sum, hom_mul, X.A.S_one] using X.S_fixed (.id _ _) 1

theorem pi_casimirInverseMultiple : (X.π fun _ => X.casimirInverseMultiple) = ((X.D.N : X.K)⁻¹ * X.D.n) • X.inv := by
  simp only [inv, mul_smul, smul_inv_smul₀ X.n_ne, inv_smul_smul₀ X.N_ne]

theorem z_inv : X.A.z * X.inv = 1 := by
  have : (X.π fun _ => _ * X.casimirInverseMultiple) = _ := congrArg (fun x => X.π fun _ => x) X.D.inv
  simp only [hom_mul, π_z, π_int, X.ζ_const, Algebra.algebraMap_eq_smul_one, smul_mul_assoc] at this
  rw [inv, mul_smul_comm, mul_smul, this, inv_smul_smul₀ X.n_ne]

theorem eventually_ext {M N : Type} [AddCommGroup M] [Module.Finite ℤ M] [AddCommGroup N] [Module ℤ N] {f g : I → M →ₗ[ℤ] N}
    (e : ∀ u, ∀ᶠ i in I.𝒰, f i u = g i u) : ∀ᶠ i in I.𝒰, f i = g i := by
  obtain ⟨n, v, top⟩ := Module.Finite.exists_fin (R := ℤ) (M := M)
  exact (eventually_all.2 fun k => e (v k)).mono fun _ => LinearMap.ext_on_range top

theorem sum_single {K M : Type} [Field K] [AddCommGroup M] [Module K M] (f : Matrix ι ι K →ₗ[K] M) (u : Matrix ι ι K) :
    ∑ k : ι × ι, u k.1 k.2 • f (single k.1 k.2 1) = f u := by
  conv_rhs => rw [matrix_eq_sum_single u]
  simp only [← map_smul, smul_single, smul_eq_mul, mul_one, Fintype.sum_prod_type, map_sum]

variable {X}

theorem exists_projector (B : Lat F Λ X) (φ : X.E →ₐ[X.K] Matrix ι ι X.K) (int : ∀ d ∈ X.ord Λ, φ d ∈ X.Zn.matrix)
    {Φ ψ : I → Matrix ι ι ℤ} (mΦ : HasModerateEntries Φ) (mψ : HasModerateEntries ψ) (eΦ : mat X.ζ Φ = φ (X.π F))
    (inv : (mat X.ζ fun i => (ψ i)⁻¹) * mat X.ζ ψ = 1)
    (ad : ∀ d, (φ d)ᵀ = mat X.ζ ψ * (φ (X.A.dag d) * mat X.ζ fun i => (ψ i)⁻¹)) :
    (∃ (m : I → ℤ) (e : I → Module.End ℤ (Matrix ι ι ℤ)), Den m ∧ (∀ᶠ i in I.𝒰, Projector (Φ i) (ψ i) (m i) (e i)) ∧
      (∀ u, HasModerateEntries u → HasModerateEntries fun i => e i (u i)) ∧
      ∀ u, (mat X.ζ fun i => e i (u i)) = X.ζ m • (φ X.inv * X.A.S φ (mat X.ζ u))) ∧
    ∃ m Z, Den m ∧ HasModerateEntries Z ∧ mat X.ζ Z = X.ζ m • φ X.A.z ∧ (mat X.ζ fun i => adj (ψ i) (ψ i) (Z i)) = mat X.ζ Z := by
  have cancel (u : Matrix ι ι X.K) : (mat X.ζ fun i => (ψ i)⁻¹) * (mat X.ζ ψ * u) = u := by rw [← mul_assoc, inv, one_mul]
  have iS {u} (hu : u ∈ X.Zn.matrix) : X.A.S φ u ∈ X.Zn.matrix := by
    rw [(X.A.isDual_basis B.e).S_eq]
    exact sum_mem fun k _ => mul_mem (mul_mem (int _ (B.mem k)) hu) (int _ (B.dual_mem k))
  have iz : φ X.A.z ∈ X.Zn.matrix := X.A.S_one φ ▸ iS (one_mem _)
  have iw : φ X.inv ∈ X.Zn.matrix := by
    let R := subalgebraOfSubring (X.Zn.matrix.comap (φ.toRingHom.comp (X.π.comp (Pi.constRingHom I O))))
    have : φ (X.π fun _ => X.casimirInverseMultiple) ∈ X.Zn.matrix := Algebra.adjoin_le (S := R) (Set.singleton_subset_iff.2 <| by
      change φ (X.π fun _ => ∑ k, X.D.a k * X.D.b k) ∈ X.Zn.matrix
      rw [π_z, map_smul, Int.cast_smul_eq_zsmul]; exact zsmul_mem iz _)
      (Polynomial.aeval_mem_adjoin_singleton ℤ (∑ k, X.D.a k * X.D.b k) (p := X.D.q))
    rw [Hull.inv, map_smul]
    exact fun a b => X.Zn.mul_mem (X.Zn.mul_mem (X.ζ_const _ ▸ X.inv_mem (.const X.D.n_pos)) (intCast_mem _ _)) (this a b)
  refine ⟨?_, ?_⟩
  swap
  · obtain ⟨m, hm, Z, mZ, eZ⟩ := exists_mats (A := fun _ : Unit => φ X.A.z) fun _ => iz
    exact ⟨m, Z (), hm, mZ _, eZ _, by simp [adj, mat_mul, mat_transpose, eZ, ad, mul_assoc, cancel, inv, X.A.involution_z]⟩
  obtain ⟨m, hm, P, mP, eP⟩ := exists_mats (A := fun k : ι × ι => φ X.inv * X.A.S φ (single k.1 k.2 1)) fun k =>
    X.Zn.matrix.mul_mem iw (iS fun a b => by rw [single_apply]; split_ifs <;> simp)
  obtain ⟨e, he⟩ : ∃ e : I → Module.End ℤ (Matrix ι ι ℤ), ∀ i u, e i u = ∑ k : ι × ι, u k.1 k.2 • P k i :=
    ⟨fun i => ∑ k : ι × ι, (entryLinearMap ℤ ℤ k.1 k.2).smulRight (P k i), by simp⟩
  have me (u : I → Matrix ι ι ℤ) (hu : HasModerateEntries u) : HasModerateEntries fun i => e i (u i) := by
    simp only [he]; exact .sum' fun k => .smul' (hu _ _) (mP k)
  have ee (u : I → Matrix ι ι ℤ) : (mat X.ζ fun i => e i (u i)) = X.ζ m • (φ X.inv * X.A.S φ (mat X.ζ u)) := by
    simp only [he, mat_sum, mat_ζ_smul, eP]
    exact sum_single (X.ζ m • .mulLeft _ (φ X.inv) ∘ₗ X.A.S φ) (mat X.ζ u)
  have cw (d) : φ d * φ X.inv = φ X.inv * φ d := by rw [← map_mul, Frob.w_comm X.z_inv, map_mul]
  have mc (u) := me _ (.const' u)
  let A (i) : Module.End ℤ (Matrix ι ι ℤ) := (AddMonoidHom.mk' (adj (ψ i) (ψ i)) (by simp [adj, mul_add, add_mul])).toIntLinearMap
  refine ⟨m, e, hm, ?_, me, ee⟩
  have h₁ := eventually_ext (f := fun i => e i * e i) (g := fun i => m i • e i) fun u =>
    eq_of_mat (X := X.toStarField) (me _ (mc u)) (.smul' hm.1.moderate (mc u)) <| by
      simp only [Module.End.mul_apply, LinearMap.smul_apply, mat_ζ_smul, ee, map_smul, X.A.S_mul φ cw, X.A.S_S, mul_smul_comm]
      rw [← mul_assoc _ (φ X.A.z), ← cw, ← map_mul, z_inv, map_one, one_mul]
  have h₂ := eventually_ext (f := fun i => ((LinearMap.mul ℤ _).compr₂ (traceLinearMap ι ℤ ℤ)).compl₁₂ (e i) .id)
    (g := fun i => ((LinearMap.mul ℤ _).compr₂ (traceLinearMap ι ℤ ℤ)).compl₁₂ .id (e i)) fun u => eventually_ext fun v =>
    eq_of_ζ (X := X.toStarField) ((mc u).mul' (.const' v)).trace' ((HasModerateEntries.const' u).mul' (mc v)).trace' <| by
      change (X.ζ fun i => (e i u * v).trace) = X.ζ fun i => (u * e i v).trace
      simp only [hom_trace, mat_mul, ee, smul_mul_assoc, mul_smul_comm, trace_smul]
      rw [← X.A.S_mul φ cw (mat _ fun _ => v), X.A.S_comm, X.A.isDual.S_eq, X.A.isDual.symm.S_eq]
      simp only [Finset.sum_mul, Finset.mul_sum, trace_sum, mul_assoc, trace_mul_comm (φ (X.A.α _))]
  have h₃ := eventually_ext (f := fun i => e i * A i) (g := fun i => A i * e i) fun u =>
    eq_of_mat (X := X.toStarField) (me _ (modM_adj mψ mψ (.const' u))) (modM_adj mψ mψ (mc u)) <| by
      change (mat X.ζ fun i => e i (adj (ψ i) (ψ i) u)) = mat X.ζ fun i => adj (ψ i) (ψ i) (e i u)
      simp only [adj, mat_mul, mat_transpose, ee, transpose_smul, mul_smul_comm, smul_mul_assoc]
      rw [X.A.S_comm _ _ (mat _ fun _ => u), X.A.isDual.symm.dag.S_eq, X.A.isDual.S_eq]
      simp only [Finset.sum_mul, Finset.mul_sum, transpose_sum, transpose_mul, ad, Frob.involution_inverse_z X.z_inv, mul_assoc, cancel, inv, mul_one]
  have h₄ := eventually_ext (f := fun i => .mulLeft ℤ (Φ i) ∘ₗ e i) (g := fun i => .mulRight ℤ (Φ i) ∘ₗ e i) fun u =>
    eq_of_mul (X := X) mΦ (mc u) (mc u) mΦ <| by
      rw [ee, eΦ, mul_smul_comm, smul_mul_assoc, ← mul_assoc, cw, mul_assoc, X.A.S_comm, mul_assoc]
  filter_upwards [hm.2, h₁, h₂, h₃, h₄] with i pos a b c d
  exact ⟨pos, LinearMap.congr_fun a, LinearMap.congr_fun₂ b, LinearMap.congr_fun c, LinearMap.congr_fun d⟩

theorem acts (φ : X.E →ₐ[X.K] Matrix ι ι X.K) (tr : ∀ d, (φ d).trace = 8 * X.A.tr (d * X.A.z)) {c : I → Matrix ι ι O}
    {mc m d : I → ℤ} (hc : Den mc) (hm : Den m) (hd : Den d) (ec : ∀ z, X.A.app (mat X.π c) z = X.ζ mc • φ z)
    {e : I → Module.End ℤ (Matrix ι ι ℤ)} (ee : ∀ u, (mat X.ζ fun i => e i (u i)) = X.ζ m • (φ X.inv * X.A.S φ (mat X.ζ u)))
    {ε : I → ι × ι → Matrix ι ι ℤ} (sp : ∀ᶠ i in I.𝒰, ∀ u, d i • e i u ∈ Submodule.span ℤ (Set.range (ε i))) :
    ∃ B, I.Negligible B ∧ ∀ n, I.Modulus n → ∀ᶠ i in I.𝒰, T.Acts (n i) (B i) (c i) fun k => intMat ℤ_[ℓ] (ε i k) := by
  have d₂ := hc.mul (.const (n := 8 * X.D.n) (by have := X.D.n_pos; omega))
  have d₃ := (hd.mul hm).mul (.const X.D.n_pos)
  refine ⟨_, hc.1.max (d₂.1.max d₃.1), fun n hn => ?_⟩
  have h₁ : Null ℓ fun i => T.app (c i) 1 - mc i • 1 := X.mat_θ_eq_zero.1 <| by
    simp only [mat_sub, mat_app, ec, hom_one, map_one, mat_θ_zsmul, mat_one, sub_self]
  have h₂ (a : I → O × O) : Null ℓ fun i => T.app (c i) (a i).1 * T.app (c i) (a i).2 - mc i • T.app (c i) ((a i).1 * (a i).2) :=
    X.mat_θ_eq_zero.1 <| by
      simp only [mat_sub, mat_mul, mat_app, ec, hom_mul, map_mul, mat_θ_zsmul, smul_mul_assoc, mul_smul_comm, sub_self]
  have h₃ (a : I → O) : Null ℓ fun i => (T.app (c i) (X.D.N • X.casimirInverseMultiple * a i)).trace - (mc i * (8 * X.D.n)) • T.tr (a i) :=
    X.θ_eq_zero.1 <| by
      simp only [zsmul_eq_mul (T.tr _), hom_sub, hom_trace, mat_app, ec, hom_mul, π_zsmul, θ_int, θ_tr, ζ_const, pi_casimirInverseMultiple, trace_smul, tr,
        smul_mul_assoc, map_smul, smul_eq_mul]
      rw [X.A.z_comm, ← mul_assoc X.A.z, z_inv, one_mul]
      have := X.N_ne
      field_simp
      push_cast; ring
  have h₄ (u : I → Matrix ι ι ℤ_[ℓ]) : Null ℓ fun i => m i • ∑ k, T.app (c i) (X.D.a k) * u i * T.app (c i) (X.D.b k * X.casimirInverseMultiple) -
      (mc i * mc i * X.D.n) • ∑ k : ι × ι, u i k.1 k.2 • intMat ℤ_[ℓ] (e i (single k.1 k.2 1)) := X.mat_θ_eq_zero.1 <| by
    have s (k : ι × ι) : (mat X.ζ fun _ => single k.1 k.2 1) = single k.1 k.2 1 := by ext; simp [mat_apply, ζ_const, single_apply]
    have : ∑ k : ι × ι, (X.θ fun i => u i k.1 k.2) • X.ζ m • (φ X.inv * X.A.S φ (single k.1 k.2 1)) =
      X.ζ m • (φ X.inv * X.A.S φ (mat X.θ u)) := sum_single (X.ζ m • .mulLeft _ (φ X.inv) ∘ₗ X.A.S φ) (mat X.θ u)
    simp only [mat_sub, mat_θ_zsmul, mat_sum, mat_mul, mat_app, mat_θ_smul, mat_θ_int, ee, s, this, ec, hom_mul, ζ_const]
    simp only [map_mul, smul_mul_assoc, mul_smul_comm, ← Finset.smul_sum, ← mul_assoc, ← Finset.sum_mul, S_fixed, pi_casimirInverseMultiple, map_smul,
      X.A.S_comm]
    have := X.N_ne
    match_scalars
    field_simp
    ring
  filter_upwards [h₁ n hn, I.uniform (P := fun i (a : O × O) =>
      T.app (c i) a.1 * T.app (c i) a.2 - mc i • T.app (c i) (a.1 * a.2) ∈ mults ℤ_[ℓ] _ (n i)) (h₂ · n hn),
    I.uniform (P := fun i a =>
      (T.app (c i) (X.D.N • X.casimirInverseMultiple * a)).trace - (mc i * (8 * X.D.n)) • T.tr a ∈ mults ℤ_[ℓ] _ (n i)) (h₃ · n hn),
    I.uniform (P := fun i (u : Matrix ι ι ℤ_[ℓ]) => m i • ∑ k, T.app (c i) (X.D.a k) * u * T.app (c i) (X.D.b k * X.casimirInverseMultiple) -
      (mc i * mc i * X.D.n) • ∑ k : ι × ι, u k.1 k.2 • intMat ℤ_[ℓ] (e i (single k.1 k.2 1)) ∈ mults ℤ_[ℓ] _ (n i)) (h₄ · n hn),
    hc.2, d₂.2, d₃.2, sp] with i h₁ h₂ h₃ h₄ p₁ p₂ p₃ sp
  refine ⟨⟨_, p₁, le_max_left .., h₁, fun a b => h₂ (a, b)⟩, ⟨_, _, p₂, le_max_of_le_right (le_max_left ..), h₃⟩,
    _, _, X.D.a, fun k => (d i * m i) • (X.D.b k * X.casimirInverseMultiple), p₃, le_max_of_le_right (le_max_right ..), ?_, fun u => ?_⟩
  · simp only [mul_smul_comm, ← Finset.smul_sum, ← mul_assoc, ← Finset.sum_mul, casimirInverseMultiple, X.D.inv]; simp
  have : d i • (mc i * mc i * X.D.n) • ∑ k : ι × ι, u k.1 k.2 • intMat ℤ_[ℓ] (e i (single k.1 k.2 1)) ∈
      Submodule.span ℤ_[ℓ] (Set.range fun k => intMat ℤ_[ℓ] (ε i k)) := by
    rw [smul_comm, Finset.smul_sum]
    refine zsmul_mem (sum_mem fun k _ => ?_) _
    obtain ⟨t, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (sp (single k.1 k.2 1))
    have := congrArg (Int.castRingHom ℤ_[ℓ]).mapMatrix e
    simp only [map_sum, map_zsmul] at this
    rw [smul_comm]; erw [← this]
    exact Submodule.smul_mem _ _ (sum_mem fun l _ => zsmul_mem (Submodule.subset_span (Set.mem_range_self l)) _)
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 this
  have lin (s : ℤ) (a) : T.app (c i) (s • a) = s • T.app (c i) a := by
    ext1; simp only [Traced.app, map_apply, smul_mul_assoc, map_zsmul, Matrix.smul_apply]
  exact ⟨t, by simpa only [ht, lin, mul_smul, mul_smul_comm, ← Finset.smul_sum, smul_sub] using zsmul_mem (h₄ u) (d i)⟩

end Hull

open Hull in
theorem Vectors.coaction' (V : Vectors T H w F Λ) (pol : Polarises H w) (short : ShortSpan) (bound : TraceBound) :
    Nonempty (Coaction T H w Λ (4 * Module.finrank ℤ_[ℓ] O)) := by
  obtain ⟨X⟩ : Nonempty (Hull T I) := inferInstance
  obtain ⟨B⟩ := X.nonempty_lat V
  obtain ⟨Φ, ψ, mΦ, mψ, del, eΦ, ad⟩ := B.exists_variety V pol
  have int := fun d => B.φ_int V (d := d)
  have tr := X.A.trace_φ B.e
  rw [← X.rank, Module.finrank_eq_card_basis B.e, Fintype.card_fin]
  generalize X.A.φ B.e = φ at *
  have inv : (mat X.ζ fun i => (ψ i)⁻¹) * mat X.ζ ψ = 1 := by
    rw [← mat_mul, ← mat_one X.ζ]
    exact X.mat_congr (del.mono fun i ⟨D, _, e⟩ => nonsing_inv_mul _ (by simp [← e, D.principal]))
  replace ad (d) : (φ d)ᵀ = mat X.ζ ψ * (φ (X.A.dag d) * mat X.ζ fun i => (ψ i)⁻¹) := by
    rw [← mul_assoc, ← ad, mul_assoc, mul_eq_one_comm.1 inv, mul_one]
  obtain ⟨⟨m, e, hm, proj, me, ee⟩, mz, Z, hz, mZ, eZ, aZ⟩ := exists_projector B φ int mΦ mψ eΦ inv ad
  obtain ⟨c, mc, hc, ec⟩ := B.exists_tensor φ.toLinearMap int
  obtain ⟨C, short⟩ := short (4 * B.n)
  obtain ⟨ε, hε⟩ := I.skolem <| (del.and proj).mono (q := fun i => ∃ (ε : HomologyBasisIndex (4 * B.n) × HomologyBasisIndex (4 * B.n) → _) (d : ℤ),
    0 < d ∧ d ≤ C * m i ^ C ∧ (∀ k, Commute (Φ i) (ε k) ∧ |nsq (ψ i) (ψ i) (ε k)| ≤ C * m i ^ C) ∧
      ∀ u, d • e i u ∈ Submodule.span ℤ (Set.range ε)) fun i ⟨⟨D, a, b⟩, p⟩ => by
    rw [← a, ← b] at p ⊢; exact short _ D _ _ p
  obtain ⟨d, hd⟩ := I.skolem hε
  have neg := (hm.1.pow C).const_mul C
  refine ⟨⟨Φ, ψ, c, ε, del, mΦ, mψ, hd.mono fun i h k => (h.2.2.1 k).1,
    fun k => neg.of_le (hd.mono fun i h => by exact_mod_cast (h.2.2.1 k).2),
    acts φ tr hc hm ⟨neg.of_le (hd.mono fun i h => by exact_mod_cast (abs_of_pos h.1).trans_le h.2.1), hd.mono fun _ h => h.1⟩ ec ee
      (hd.mono fun _ h => h.2.2.2), ?_⟩⟩
  intro f f' a b mf mf' lin lin' sa sb
  have l := X.mat_congr lin
  have l' := X.mat_congr lin'
  simp only [mat_mul, eΦ] at l l'
  obtain ⟨χ, hχ⟩ : ∃ χ : X.E →ₗ[X.K] Matrix (HomologyBasisIndex (8 * h)) (HomologyBasisIndex (8 * h)) X.K, ∀ z, χ z = mat X.ζ f' * φ z * mat X.ζ f :=
    ⟨⟨⟨fun z => mat X.ζ f' * φ z * mat X.ζ f, by simp [Matrix.mul_add, Matrix.add_mul]⟩, by simp⟩, fun _ => rfl⟩
  obtain ⟨x, hx, mx, hmx, ex⟩ := B.exists_vector V χ
    (fun d hd a b => by
      simp only [hχ, Matrix.mul_apply]
      exact sum_mem fun k _ => mul_mem (sum_mem fun l _ => mul_mem (mat_mem_Zn mf' _ _) (int d hd _ _)) (mat_mem_Zn mf _ _))
    (fun z => by simp only [hχ, map_mul, ← Matrix.mul_assoc, l']) fun z => by simp only [hχ, map_mul, Matrix.mul_assoc, l]
  have nZ : I.Negligible fun i => nsq (ψ i) (ψ i) (Z i) := by
    obtain ⟨s, t, pos, cube⟩ := X.D.cube
    replace cube := congrArg (fun x => X.θ fun _ => x) cube
    simp only [pow_three', hom_mul X.θ, θ_int, θ_tr, ζ_const] at cube
    rw [hom_mul, hom_mul, π_z] at cube
    simp only [smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul] at cube
    have neg : I.Negligible fun i => (8 * s * (mz i * mz i) : ℤ) := by push_cast; exact (hz.1.mul hz.1).const_mul _
    have := eq_of_ζ (X := X.toStarField) (m := fun i => t * X.D.N ^ 3 * nsq (ψ i) (ψ i) (Z i))
      (by push_cast; exact (Index.Moderate.const _).mul ((modM_adj mψ mψ mZ).mul' mZ).trace') neg.moderate <| by
        simp only [hom_mul, ζ_const, nsq, hom_trace, mat_mul, aZ, eZ, smul_mul_assoc, mul_smul_comm, trace_smul, ← map_mul φ, tr,
          smul_eq_mul]
        push_cast; rw [← cube]; ring
    refine neg.of_abs_le (this.mono fun i e => ?_)
    have := X.D.pos
    rw [← e, ← Int.cast_abs, ← Int.cast_abs, Int.cast_le, abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs (by positivity))
  have size : I.SizeLE (fun i => (mc i * mx i * (mc i * mx i) *
      (adj (H.D (w i)).ψ (ψ i) (f i) * (Z i * e i (adj (ψ i) (H.D (w i)).ψ (f' i) * f' i)) * f i).trace : ℤ)) (a + b) := by
    push_cast
    refine .negligible_mul (((sa.abs.negligible_mul (hm.1.mul nZ.abs)).mul sb.abs).of_le ?_) ((hc.1.mul hmx.1).mul (hc.1.mul hmx.1))
    filter_upwards [del, proj, lin, lin', eq_of_mul (X := X) mΦ mZ mZ mΦ (by simp [eΦ, eZ, ← map_mul, X.A.z_comm])]
    rintro i ⟨D, a, b⟩
    rw [← a, ← b]
    exact fun p l l' z => by exact_mod_cast bound _ (H.D (w i)) D _ _ _ _ _ p z l l'
  have ex' (z) : X.A.app (mat X.π fun i => mc i • x i) z = (X.ζ mc * X.ζ mx) • χ z := by
    rw [mat_π_zsmul, X.A.app_smul, ex, mul_smul]
  refine ⟨_, V.smul hc.1.moderate hx, mx, _, _, hmx, X.mat_π_eq.1 (X.A.app_injective (funext fun z => ?_)),
    X.equals_iff.2 ⟨hm.mul hz, size.moderate, ?_⟩, size⟩
  · rw [ex', mat_π_zsmul, X.A.app_smul, mat_mul, mat_mul, mat_π_int, mat_π_int, X.A.app_sandwich, ec, hχ]
    simp [smul_smul, mul_comm]
  · rw [θ_quad _ ex']
    simp only [hom_mul, hom_trace, mat_mul, adj, mat_transpose, ee, eZ, Matrix.smul_mul, Matrix.mul_smul, trace_smul]
    rw [← mul_assoc (φ _), ← map_mul φ, z_inv, map_one, one_mul, X.A.isDual.S_eq, map_mul]
    simp only [hχ, transpose_mul, ad, X.A.daggerDagger, Matrix.mul_sum, Matrix.sum_mul, trace_sum, Matrix.mul_assoc, smul_eq_mul]
    ring

end ShtukaTheory.Abelian.Order

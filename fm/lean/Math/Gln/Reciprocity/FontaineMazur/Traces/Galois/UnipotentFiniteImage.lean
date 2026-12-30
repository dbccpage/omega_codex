import Gln.Reciprocity.FontaineMazur.Traces.Galois.MatrixCoefficients
import Gln.ForMathlib.LinearAlgebra.Nilpotent.Basic

noncomputable section

open Topology Module Filter

namespace FontaineMazurTheory.Traces.Galois

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : Type} [Group G]

variable (ℓ) in
theorem exists_exponential : ∃ E : AddChar ℤ_[ℓ] ℤ_[ℓ], Continuous E ∧ ∀ x, E x = 1 → x = 0 := by
  have small : Tendsto ((ℓ : ℤ_[ℓ]) ^ ·) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((PadicInt.norm_lt_one_iff_dvd _).2 dvd_rfl)
  obtain ⟨E, hE, one⟩ : ∃ E : AddChar ℤ_[ℓ] ℤ_[ℓ], Continuous E ∧ E 1 = 1 + ℓ :=
    ⟨_, PadicInt.continuous_addChar_of_value_at_one small, PadicInt.addChar_of_value_at_one_def _⟩
  refine ⟨E, hE, fun x hx => by_contra fun ne => ?_⟩
  have all (y : ℤ_[ℓ]) : E (y * x) = 1 := PadicInt.denseRange_natCast.induction_on y
    (isClosed_eq (by fun_prop) continuous_const) fun n => by
      rw [← nsmul_eq_mul, E.map_nsmul_eq_pow, hx, one_pow]
  have := all ↑(PadicInt.unitCoeff ne)⁻¹
  rw [(Units.inv_mul_eq_iff_eq_mul _).2 (PadicInt.unitCoeff_spec ne), ← Nat.cast_pow, ← nsmul_one,
    E.map_nsmul_eq_pow, one] at this
  have : (1 + ℓ) ^ ℓ ^ x.valuation = 1 := by exact_mod_cast this
  simp [hℓ.out.ne_zero] at this

def moves (U : Subgroup G) (f : G → ℚ_[ℓ]) : Submodule ℚ_[ℓ] (G → ℚ_[ℓ]) :=
  .span ℚ_[ℓ] ((fun u => (fun x => f (x * u)) - f) '' U)

section

variable {U : Subgroup G} {f w : G → ℚ_[ℓ]} {u : G}

theorem sub_mem_moves (f : G → ℚ_[ℓ]) (hu : u ∈ U) : (fun x => f (x * u)) - f ∈ moves U f :=
  Submodule.subset_span ⟨u, hu, rfl⟩

theorem moves_le {V : Submodule ℚ_[ℓ] (G → ℚ_[ℓ])} (h : ∀ u ∈ U, (fun x => f (x * u)) - f ∈ V) :
    moves U f ≤ V :=
  Submodule.span_le.2 (Set.image_subset_iff.2 h)

theorem moves_le_moves (hw : w ∈ moves U f) : moves U w ≤ moves U f := by
  refine moves_le fun u hu => Submodule.sub_mem _ ?_ hw
  refine moves_le (V := (moves U f).comap (LinearMap.funLeft ℚ_[ℓ] ℚ_[ℓ] (· * u)))
    (fun v hv => ?_) hw
  rw [Submodule.mem_comap]
  convert Submodule.sub_mem _ (sub_mem_moves f (U.mul_mem hu hv)) (sub_mem_moves f hu) using 1
  ext x
  simp [mul_assoc]

end

variable [TopologicalSpace G] {N : Subgroup G}

variable (ℓ N) in
def HasFinitelyManyTraces : Prop :=
  ∀ (r : ℕ) (ρ : G →* Matrix (Fin r) (Fin r) ℤ_[ℓ]), Continuous ρ → N ≤ ρ.ker → ¬ℓ ∣ r →
    (∀ g, (ρ g).det = 1) → (Set.range fun g => (ρ g).trace).Finite

namespace HasFinitelyManyTraces

variable [IsTopologicalGroup G] (few : HasFinitelyManyTraces ℓ N) {r : ℕ}
include few

theorem eventually_trace_add (ρ : G →* Matrix (Fin r) (Fin r) ℤ_[ℓ]) (hρ : Continuous ρ)
    (le : N ≤ ρ.ker) : ∀ᶠ g in 𝓝 1, (ρ g).trace + (ρ g⁻¹).det = r + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, ¬ℓ ∣ r + (k + 1) := by
    by_contra! h
    exact hℓ.out.not_dvd_one ((Nat.dvd_add_right (h 0)).1 (h 1))
  let d (g : G) : Fin (k + 1) → ℤ_[ℓ] := Pi.mulSingle 0 (ρ g⁻¹).det
  let m (g : G) := Matrix.fromBlocks (ρ g) 0 0 (.diagonal (d g))
  have triv (g) (hg : g ∈ N) : m g = 1 := by
    simp [m, d, MonoidHom.mem_ker.1 (le hg), MonoidHom.mem_ker.1 (le (N.inv_mem hg))]
  have mul (g g') : m (g * g') = m g * m g' := by
    have : d (g * g') = d g * d g' := by simp [d, ← Pi.mulSingle_mul, mul_comm]
    simp [m, Matrix.fromBlocks_multiply, this]
  let e := Matrix.reindexAlgEquiv ℤ_[ℓ] ℤ_[ℓ] (finSumFinEquiv (m := r) (n := k + 1))
  let σ := e.toMonoidHom.comp ⟨⟨m, triv 1 N.one_mem⟩, mul⟩
  have σ_eq (g) : σ g = (m g).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := rfl
  have hσ : Continuous σ := (hρ.matrix_fromBlocks continuous_const continuous_const
    ((continuous_mulSingle (A := fun _ : Fin (k + 1) => ℤ_[ℓ]) 0).comp
      (hρ.comp continuous_inv).matrix_det).matrix_diagonal).matrix_submatrix _ _
  have trace (g) : (σ g).trace = (ρ g).trace + (ρ g⁻¹).det + k := by
    refine (finSumFinEquiv.symm.sum_comp fun i => m g i i).trans ?_
    simp [m, d, Fin.sum_univ_succ, Matrix.trace, add_assoc]
  have finite := few _ σ hσ (fun g hg => by simp [σ_eq, triv g hg]) hk fun g => by
    simp [σ_eq, m, d, ← Matrix.det_mul, ← map_mul]
  filter_upwards [(hσ.matrix_trace.tendsto 1).eventually
    ((finite.diff (t := {(σ 1).trace})).isClosed.compl_mem_nhds fun h => h.2 rfl)] with g hg
  have : (σ g).trace = (σ 1).trace := by_contra fun ne => hg ⟨⟨g, rfl⟩, ne⟩
  rw [trace, trace] at this
  simpa using this

theorem eventually_trace (ρ : G →* Matrix (Fin r) (Fin r) ℤ_[ℓ]) (hρ : Continuous ρ)
    (le : N ≤ ρ.ker) : ∀ᶠ g in 𝓝 1, (ρ g).trace = r := by
  let δ : G →* Matrix (Fin 1) (Fin 1) ℤ_[ℓ] :=
    (Matrix.scalar (Fin 1)).toMonoidHom.comp (Matrix.detMonoidHom.comp ρ)
  filter_upwards [few.eventually_trace_add ρ hρ le, few.eventually_trace_add δ
    (continuous_pi fun _ => hρ.matrix_det).matrix_diagonal
    fun g hg => by simp [δ, MonoidHom.mem_ker.1 (le hg)]] with g h₁ h₂
  have h₂ : (ρ g).det + (ρ g⁻¹).det = 1 + 1 := by simpa [δ] using h₂
  have h₃ : (ρ g).det * (ρ g⁻¹).det = 1 := by simp [← Matrix.det_mul, ← map_mul]
  have : ((ρ g⁻¹).det - 1) ^ 2 = 0 := by linear_combination (ρ g⁻¹).det * h₂ - h₃
  linear_combination h₁ - (pow_eq_zero_iff two_ne_zero).1 this

variable [CompactSpace G] [TotallyDisconnectedSpace G] {V : Submodule ℚ_[ℓ] (G → ℚ_[ℓ])}

theorem exists_unipotent (hV : IsCoefficients N V) :
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧ N ≤ U ∧ ∀ f ∈ V, f ∈ moves U f → f = 0 := by
  obtain ⟨r, x, ρ, hρ, le, inj, act⟩ := hV.exists_matrix
  obtain ⟨s, hs, isOpen, one⟩ := _root_.eventually_nhds_iff.1 (few.eventually_trace ρ hρ le)
  obtain ⟨U₀, sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen one
  let U := U₀.toSubgroup ⊔ N
  refine ⟨U, Subgroup.isOpen_mono le_sup_left U₀.isOpen, le_sup_right, fun f hf self => ?_⟩
  let σ : G →* Matrix (Fin r) (Fin r) ℚ_[ℓ] := PadicInt.Coe.ringHom.mapMatrix.toMonoidHom.comp ρ
  let J := Submodule.span ℚ_[ℓ] ((σ · - 1) '' U)
  have mem {u} (hu : u ∈ U) : σ u - 1 ∈ J := Submodule.subset_span ⟨u, hu, rfl⟩
  have trace : J ≤ LinearMap.ker (Matrix.traceLinearMap _ ℚ_[ℓ] _) := by
    refine Submodule.span_le.2 (Set.image_subset_iff.2 fun u hu => ?_)
    obtain ⟨v, hv, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 hu
    have : (σ (v * n)).trace = PadicInt.Coe.ringHom (ρ (v * n)).trace :=
      (AddMonoidHom.map_trace PadicInt.Coe.ringHom (ρ (v * n))).symm
    rw [map_mul ρ, le hn, mul_one, hs v (sub hv), map_natCast] at this
    change (σ (v * n) - 1).trace = 0
    rw [Matrix.trace_sub, this]
    simp
  have mul : J * J ≤ J := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    rw [SetLike.mem_coe]
    convert J.sub_mem (J.sub_mem (mem (U.mul_mem hu hv)) (mem hu)) (mem hv) using 1
    simp only [map_mul]
    noncomm_ring
  obtain ⟨X, hX, fixed⟩ : ∃ X ∈ J, X.mulVec (f ∘ x) = f ∘ x := by
    refine moves_le (V := (J.map ((Matrix.mulVecBilin ℚ_[ℓ] ℚ_[ℓ]).flip (f ∘ x))).comap
      (LinearMap.funLeft ℚ_[ℓ] ℚ_[ℓ] x)) (fun u hu => ⟨_, mem hu, ?_⟩) self
    change (σ u - 1).mulVec (f ∘ x) = _
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    exact funext fun i => congrArg (· - f (x i)) (act f hf u i).symm
  obtain ⟨n, hn⟩ := Matrix.isNilpotent_of_trace_pow_eq_zero (f := X) fun n => trace <| by
    induction n with
    | zero => simpa using hX
    | succ n ih => exact pow_succ X _ ▸ mul (Submodule.mul_mem_mul ih hX)
  have all (n : ℕ) : (X ^ n).mulVec (f ∘ x) = f ∘ x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, fixed, ih]
  exact inj f hf fun i => by simpa [hn] using (congrFun (all n) i).symm

variable [N.Normal]

theorem exists_pow_eq_one {U : Subgroup G} (hU : IsOpen (U : Set G)) (ψ : U →* ℚ_[ℓ])
    (hψ : Continuous ψ) (le : N ≤ ψ.ker.map U.subtype) (u : U) : ∃ n > 0, ψ (u ^ n) = 1 := by
  obtain ⟨W, hW, all⟩ := exists_isCoefficients_ker (ℓ := ℓ) ψ hψ ⊤ fun _ => trivial
  obtain ⟨V, hV, extend⟩ := hW.exists_induced (i := U.subtype) hU.isOpenEmbedding_subtypeVal le
  obtain ⟨f, hf, inside, outside⟩ := extend _ (all .id)
  obtain ⟨U', hU', -, unipotent⟩ := few.exists_unipotent hV
  have := U'.quotient_finite_of_isOpen hU'
  obtain ⟨n, pos, -, hn⟩ := U'.exists_pow_mem_of_index_ne_zero U'.index_ne_zero_of_finite u
  refine ⟨n, pos, by_contra fun ne => ?_⟩
  have : (fun x => f (x * (u : G) ^ n)) - f = (ψ (u ^ n) - 1) • f := by
    ext x
    change f (x * U.subtype (u ^ n)) - f x = (ψ (u ^ n) - 1) * f x
    by_cases hx : x ∈ U.subtype.range
    · obtain ⟨x, rfl⟩ := hx
      simp only [← map_mul U.subtype, inside, LinearMap.id_apply, map_mul ψ]
      ring
    · rw [outside x hx, outside _ (mt (U.subtype.range.mul_mem_cancel_right ⟨_, rfl⟩).1 hx)]
      ring
  have zero := unipotent f hf
    ((Submodule.smul_mem_iff _ (sub_ne_zero.2 ne)).1 (this ▸ sub_mem_moves f hn))
  simpa [zero] using inside 1

theorem additive_eq_zero {U : Subgroup G} (hU : IsOpen (U : Set G)) (le : N ≤ U) {a : G → ℚ_[ℓ]}
    (ha : Continuous a) (add : ∀ u ∈ U, ∀ v ∈ U, a (u * v) = a u + a v) (zero : ∀ n ∈ N, a n = 0)
    {u : G} (hu : u ∈ U) : a u = 0 := by
  by_contra ne
  obtain ⟨E, hE, inj⟩ := exists_exponential ℓ
  obtain ⟨x, -, max⟩ := isCompact_univ.exists_isMaxOn ⟨u, trivial⟩ ha.norm.continuousOn
  have pos : 0 < ‖a x‖ := (norm_pos_iff.2 ne).trans_le (max (Set.mem_univ u))
  have bound (g) : ‖a g / a x‖ ≤ 1 := by
    rw [norm_div, div_le_one pos]
    exact max (Set.mem_univ g)
  obtain ⟨b, hb, coe⟩ : ∃ b : G → ℤ_[ℓ], Continuous b ∧ ∀ g, (b g : ℚ_[ℓ]) = a g / a x :=
    ⟨fun g => ⟨a g / a x, bound g⟩, (ha.div_const _).subtype_mk bound, fun _ => rfl⟩
  have b₀ (n) (hn : n ∈ N) : b n = 0 := PadicInt.ext (by simp [coe, zero n hn])
  have b₁ (u v : U) : b (u * v) = b u + b v := PadicInt.ext (by simp [coe, add u u.2 v v.2, add_div])
  let ψ : U →* ℚ_[ℓ] := ⟨⟨fun u => E (b u), by simp [b₀ 1 N.one_mem]⟩, fun u v => by
    simp [b₁, E.map_add_eq_mul]⟩
  obtain ⟨n, hn, one⟩ := few.exists_pow_eq_one hU ψ
    (continuous_subtype_val.comp (hE.comp (hb.comp continuous_subtype_val)))
    (fun n hn => ⟨⟨n, le hn⟩, by simp [ψ, b₀ n hn], rfl⟩) ⟨u, hu⟩
  rw [map_pow] at one
  have : b u = 0 := by
    simpa [hn.ne'] using inj (n • b u) (by rw [E.map_nsmul_eq_pow]; exact PadicInt.ext one)
  exact div_ne_zero ne (norm_pos_iff.1 pos) (by rw [← coe, this]; rfl)

theorem exists_fixing (hV : IsCoefficients N V) :
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧ ∀ f ∈ V, ∀ u ∈ U, ∀ x, f (x * u) = f x := by
  obtain ⟨U, hU, le, unipotent⟩ := few.exists_unipotent hV
  have := hV.finite
  refine ⟨U, hU, fun f => ?_⟩
  induction hd : finrank ℚ_[ℓ] (moves U f) using Nat.strong_induction_on generalizing f with
  | _ d ih =>
  intro hf u hu x
  have sub : moves U f ≤ V := moves_le fun u _ => V.sub_mem (hV.translate_mem f hf u) hf
  have := Submodule.finiteDimensional_of_le sub
  have fixed (w) (hw : w ∈ moves U f) (u) (hu : u ∈ U) : w (x * u) = w x := by
    rcases (moves_le_moves hw).lt_or_eq with lt | eq
    · exact ih _ (hd ▸ Submodule.finrank_lt_finrank_of_lt lt) w rfl (sub hw) u hu x
    · simp [unipotent w (sub hw) (eq ▸ hw)]
  have := hV.continuous f hf
  refine sub_eq_zero.1 (few.additive_eq_zero hU le (a := fun u => f (x * u) - f x) (by fun_prop)
    (fun u hu v hv => ?_) (fun n hn => sub_eq_zero.2 (hV.invariant f hf x n hn)) hu)
  have := fixed _ (sub_mem_moves f hv) u hu
  simp only [Pi.sub_apply, mul_assoc] at this
  linear_combination this

theorem isOpen_ker {H A : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Ring A]
    [Algebra ℚ_[ℓ] A] [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul ℚ_[ℓ] A]
    [T2Space A] {i : H →* G} (hi : IsOpenEmbedding i) (ρ : H →* A) (hρ : Continuous ρ)
    (S : Submodule ℚ_[ℓ] A) [FiniteDimensional ℚ_[ℓ] S] (mem : ∀ h, ρ h ∈ S)
    (le : N ≤ ρ.ker.map i) : IsOpen (ρ.ker : Set H) := by
  obtain ⟨W, hW, all⟩ := exists_isCoefficients_ker ρ hρ S mem
  obtain ⟨V, hV, extend⟩ := hW.exists_induced hi le
  obtain ⟨U, hU, fixed⟩ := few.exists_fixing hV
  refine Subgroup.isOpen_mono (H₁ := U.comap i) (fun h hh => ?_) (hU.preimage hi.continuous)
  refine Module.eval_apply_injective ℚ_[ℓ] (LinearMap.ext fun φ => ?_)
  obtain ⟨f, hf, inside, -⟩ := extend _ (all φ)
  have := fixed f hf _ hh (i 1)
  rw [← map_mul, inside, inside] at this
  simpa using this

end HasFinitelyManyTraces

end FontaineMazurTheory.Traces.Galois

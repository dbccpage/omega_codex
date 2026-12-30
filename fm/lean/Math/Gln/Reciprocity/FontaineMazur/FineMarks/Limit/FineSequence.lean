import Gln.Reciprocity.FontaineMazur.FineMarks.Limit.FamiliesOfPoints
import Gln.Reciprocity.FontaineMazur.FineMarks.Limit.Fineness
import Gln.Reciprocity.FontaineMazur.Character.Cover.Sheets.Defs
import Gln.Reciprocity.FontaineMazur.Marks.FrobeniusLaw

noncomputable section

open Filter Real NumberField FontaineMazurTheory.Boxes FontaineMazurTheory.Registers FontaineMazurTheory.Character FontaineMazurTheory.Monodromy
open FontaineMazurTheory.Traces.Galois (restrict)
open scoped BigOperators

namespace FontaineMazurTheory.Fine

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {bad : Finset ℕ} {Λ : DepthSpace} {G : Ground Λ} [Registers G]
  {V : Places Λ} {B : Base} {C : ℕ × ℕ} {ℓ : ℕ} [Fact ℓ.Prime] {H U : Subgroup Gal(Ω/ℚ)} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ}
  {σ : PadicAlgCl ℓ →+* ℂ} {κ : ℂ} {Q : Type} [Group Q] {q : Gal(Ω/ℚ) →* Q} {w : (Gal(Ω/ℚ) → PadicAlgCl ℓ) → ℕ}
  {list : Set (Gal(Ω/ℚ) → PadicAlgCl ℓ)}

theorem norm_ind_sub_le [H.FiniteIndex] (h : IsList bad q w list) (mem : τ ∈ list) {p : ℕ} {ε : ℝ} {φ}
    (near : p ∈ nearPrimes σ bad w list U ε) (good : IsGoodFrobenius bad p φ) :
    ‖σ (ind H τ φ) / (√p : ℝ) ^ w τ - σ (ind H τ 1)‖ ≤ H.index * ε := by
  have := Fintype.ofFinite (Gal(Ω/ℚ) ⧸ H)
  simp only [ind, finsum_eq_sum_of_fintype, map_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le (n := fun _ => ε) _ fun x _ => ?_).trans_eq (by simp [Subgroup.index])
  simpa only [h.weight_conj τ mem] using (near.2.2 φ good).2 _ (h.conj_mem τ mem x.out)

variable (T : Member B (galoisSystem Ω bad C)) (ι : InfinitePlace B.E)

variable (G V) in
def Member.movedMark (t n : ℕ) (γ : Gal(fieldOf (T.kernel n)/ℚ)) (u : ℝ) : RealFiltration G.Sub :=
  ((T.groundMark G V ι t n u).relabel (markAct T.toAdicRep t n (liftFrob Ω 0 γ))⁻¹).filt

variable {T ι}

theorem Member.IsLatticeOf.exists_isFineSeq (h : T.IsLatticeOf bad H (w τ) τ σ ι κ) (isList : IsList bad q w list)
    (mem : τ ∈ list) (fibres : G.HasGaloisFibres Ω V C) (t : ℕ) : ∃ n : ℕ → ℕ, (∀ k, t ≤ n k) ∧ Tendsto n atTop atTop ∧
      IsFineSeq atTop (nearOne σ bad w list) (fun k => (V.galoisIn Ω (fieldOf (T.kernel (n k)))).toPlaces)
        fun k => T.movedMark G V ι t (n k) := by
  obtain ⟨r, hr, weil⟩ := h.exists_weil
  obtain ⟨n, far, fine⟩ := T.exists_fine_levels ι t r
  obtain ⟨k₀, le⟩ := eventually_atTop.1 (far.eventually_ge_atTop t)
  replace le (k : ℕ) := le (k + k₀) le_add_self
  obtain ⟨L, tame⟩ := h.exists_isTameCentre_mark G V t
  refine ⟨fun k => n (k + k₀), le, far.comp (tendsto_add_atTop_nat k₀), fun ε pos => ?_, fun ε pos => .of_forall fun k γ => ?_,
    fun ε pos => ?_⟩
  · exact (exists_truncate_of_isTameCentre G L pos).imp fun R hR => .of_forall fun k γ => hR ((tame _ (le k)).relabel _)
  · obtain ⟨r, hr, near⟩ := T.exists_dist_fineMark_le ι (le k) pos
    refine ⟨r, hr, ?_⟩
    filter_upwards [tendsto_exp_atTop.eventually near, eventually_forall_ge_atTop.2 (h.eventually_fineMark fibres (le k))]
      with u near mark v hv
    obtain ⟨U, l, a, b, b'⟩ := h.exists_stage fibres (near (v - u) ⟨by linarith [hv.1], by linarith [hv.2]⟩)
      ((mark u le_rfl).and (mark v hv.1))
    rw [← exp_add, sub_add_cancel, b l, b' l] at a
    exact (G.points.dist_relabel _ _ _).trans_le a
  obtain ⟨η, hη, fine⟩ := fine (2 * ε) (by positivity)
  have : H.FiniteIndex := Subgroup.finiteIndex_of_le h.coarse_le
  have index : (0 : ℝ) < H.index := mod_cast Nat.pos_of_ne_zero this.index_ne_zero
  refine ⟨_, nearPrimes_mem σ bad w list T.normal h.isOpen_coarse h.inertia_le_coarse (div_pos hη index), ?_⟩
  filter_upwards [(tendsto_add_atTop_nat k₀).eventually fine] with k
  replace le := le k
  let n := n (k + k₀)
  refine fun ⟨θ, hθ, fine⟩ => ⟨θ, hθ, .of_forall fun p near hp γ => ?_⟩
  obtain ⟨P, weil⟩ := weil p
  replace fine := fine (P := P) hp near.2.1 fun φ good => by
    obtain ⟨a, b, c⟩ := weil φ good
    rw [h.w_eq, c]
    exact ⟨(near.2.2 φ good).1, a, b, by
      simpa [hr, mul_div_cancel₀ _ index.ne'] using norm_ind_sub_le (H := H) isList mem near good⟩
  have mark := h.eventually_fineMark fibres le
  have level := h.isLevel_kernel n
  filter_upwards [tendsto_exp_atTop.eventually fine, mark,
    (tendsto_atTop_add_const_right _ (log p) tendsto_id).eventually mark] with u a b b'
  obtain ⟨U, l, a, b, b', -, deep⟩ := h.exists_stage fibres a (b.and (b'.and (eventually_le_level level)))
  have eq : p * exp u = exp (id u + log p) := by rw [exp_add, exp_log (mod_cast hp.pos), mul_comm, id]
  rw [eq, b l, b' l] at a
  have lift (φ) : markAct T.toAdicRep t n (liftFrob Ω 0 (restrict Ω _ φ * γ)) = markAct T.toAdicRep t n (φ * liftFrob Ω 0 γ) := by
    have := level.apply_liftFrob (f := T.act n) (fun k hk g => by rw [map_mul, T.act_eq_one hk, one_mul]) (φ * liftFrob Ω 0 γ)
    rw [(restrict Ω _).map_mul, restrict_liftFrob] at this
    exact congrArg (Equiv.prodCongr · (.refl _)) this
  have sum := l.mul_expect_localDistance_sq_eq_sum_defect (G := G) (V := V) (deep.trans level.ker.ge) hp near.2.1
    (y := fun _ => G.points.relabel (markAct T.toAdicRep t n (liftFrob Ω 0 γ))⁻¹ (T.groundMark G V ι t n u))
    (x := fun v => G.points.relabel (markAct T.toAdicRep t n (liftFrob Ω 0 γ))⁻¹
      (G.points.relabel (markAct T.toAdicRep t n (spotFrob v)⁻¹) (T.groundMark G V ι t n (u + log p))))
    (y' := fun _ => T.movedMark G V ι t n γ u) (x' := fun g => T.movedMark G V ι t n (g * γ) (u + log p))
    (mul_pos hθ (exp_pos u)) (fun _ => rfl) fun v => by
      rw [movedMark, lift, ← G.points.relabel_mul, map_mul, mul_inv_rev, map_inv]
  simp only [PlaceDepths.toPlaces_above_singleton]
  refine le_of_mul_le_mul_left (sum.ge.trans ((mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) a) (by positivity)).trans_eq
    (by ring))) two_pos
  exact Finset.expect_congr rfl fun v _ => congrArg (· ^ 2) (Traces.Points.Pairing.dis_relabel_relabel (P := G.points) _ _ _ _)

end FontaineMazurTheory.Fine

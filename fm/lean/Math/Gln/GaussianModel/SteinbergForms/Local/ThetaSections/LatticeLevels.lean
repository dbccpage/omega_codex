import Gln.GaussianModel.SteinbergForms.Local.ThetaSections.LatticeFrames

noncomputable section
namespace SteinbergForms.Local.LocalThetaSections
open Abelian Filter Topology Maass SteinbergRankThree.Half NumberField
open SteinbergRankThree.Datum (ℓ)
open Fintype (card)
open scoped Matrix ComplexOrder
set_option linter.unusedSectionVars false

variable [SteinbergRankThree.Datum] {V ι κ R J K : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Fintype κ] [Fintype R] {A : Torus V ι} [A.Algebraic] [Field K] [NumberField K]
  [IsCMField K] {α : Setup K A} {Λ Λ' W : Submodule ℤ V} {π π' μ : V →+ κ → ℚ_[ℓ]} {ρ : V →+ R → ℚ_[ℓ]} {d : V}

variable (W π) in
def cut : Submodule ℤ V := W ⊓ ((lev κ 0).comap π).toIntSubmodule
theorem mem_cut : d ∈ cut W π ↔ d ∈ W ∧ π d ∈ lev κ 0 := .rfl

theorem norm_dot_le {a b : κ → ℚ_[ℓ]} (h : a ∈ lev κ 0) (k : b ∈ lev κ 0) : ‖a ⬝ᵥ b‖ ≤ 1 :=
  sum_le zero_le_one fun j _ => by simpa using norm_mul_le_of_le (mem_lev.1 h j) (mem_lev.1 k j)
theorem eventually_nsmul_lev (a : κ → ℚ_[ℓ]) : ∀ᶠ k : ℕ in atTop, ℓ ^ k • a ∈ lev κ 0 := (eventually_le_pow ‖a‖).mono fun k h =>
  mem_lev.2 fun j => by simpa [inv_mul_le_one₀ (pow_pos p_pos k)] using mem_lev.1 h j

instance [Λ.IsLattice ℚ] : (cut Λ π).IsLattice ℚ := lattice_of_nsmul ((Submodule.IsLattice.fg (A := ℚ) (M := Λ)).of_le inf_le_left) fun a => by
  obtain ⟨n, p, m⟩ := Tame.exists_nsmul_mem Λ a
  obtain ⟨k, l⟩ := (eventually_nsmul_lev (π (n • a))).exists
  exact ⟨ℓ ^ k * n, mul_pos (pow_pos (NeZero.pos ℓ) k) p, mul_smul (ℓ ^ k) n a ▸ mem_cut.2 ⟨nsmul_mem m _, by rwa [map_nsmul]⟩⟩

theorem Setup.Linear.smul (h : α.Linear π) (c : ℚ_[ℓ]) : α.Linear (c • π) := fun x d => (congrArg (c • ·) (h x d)).trans (smul_comm ..)

theorem Setup.Linear.stable (h : α.Linear π) {x} (i : IsIntegral ℤ x) (l : π d ∈ lev κ 0) : π (α.act x d) ∈ lev κ 0 := by
  have : ‖toP α.num _‖ ≤ 1 := (placeOf α.num ∅).v_emb_le (α.type α.nonempty.some) i
  rw [toP, RingHom.comp_apply, α.num_type, ← IsScalarTower.algebraMap_apply, norm_algebraMap'] at this
  exact mem_lev.2 fun j => by simpa [h x d] using norm_mul_le_of_le this (mem_lev.1 l j)

theorem Setup.Framed.level (h : α.Framed Λ π) (k : ℕ) : α.Framed (cut Λ ((ℓ : ℚ_[ℓ])⁻¹ ^ k • π)) ((ℓ : ℚ_[ℓ])⁻¹ ^ k • π) where
  stable x i a m := ⟨h.stable x i a m.1, (h.linear.smul _).stable i m.2⟩
  linear := h.linear.smul _
  span f l := let ⟨c, e⟩ := h.span f l; ⟨(ℓ : ℚ_[ℓ]) ^ k • c, by simp [e, p_ne]⟩
  int _ := And.right
  dual c l := h.dual c fun d m => by
    have : ((ℓ : ℚ_[ℓ])⁻¹ ^ k • π) (ℓ ^ k • d) = π d := by ext; simp [p_ne]
    exact this ▸ l _ (mem_cut.2 ⟨nsmul_mem m _, this.symm ▸ h.int d m⟩)

variable (α W ρ) in
structure Setup.Rest : Prop where
  linear : α.Linear ρ
  int : ∀ d ∈ W, ρ d ∈ lev R 0
  span (f : V →+ ℚ_[ℓ]) : α.Linear f → (∀ d ∈ W, ‖f d‖ ≤ 1) → ∃ c ∈ lev R 0, ∀ d, c ⬝ᵥ ρ d = f d
  indep {c c'} : (∀ d, c ⬝ᵥ ρ d = c' ⬝ᵥ ρ d) → c = c'

variable (α) in
theorem Setup.exists_rest [Λ.IsLattice ℚ] (l : Λ ≤ W) : ∃ (r : ℕ) (ρ : V →+ Fin r → ℚ_[ℓ]), α.Rest W ρ := by
  let M : Submodule ℤ_[ℓ] (V →+ ℚ_[ℓ]) := ⟨⟨⟨{f | α.Linear f ∧ ∀ d ∈ W, ‖f d‖ ≤ 1}, fun a b => ⟨fun x d => by simp [a.1 x d, b.1 x d, mul_add], fun d m => add_le (a.2 d m) (b.2 d m)⟩⟩,
    by simp [Linear]⟩, fun c f a => ⟨fun x d => (congrArg (c • ·) (a.1 x d)).trans (smul_comm ..), fun d m => (norm_mul_le_of_le c.2 (a.2 d m)).trans (one_mul _).le⟩⟩
  obtain ⟨n, b, e, -⟩ := A.exists_basis Λ
  have : Module.Finite ℤ_[ℓ] M := .of_injective (show M →ₗ[ℤ_[ℓ]] Fin n → ℤ_[ℓ] from ⟨⟨fun f j => ⟨f.1 (b j), f.2.2 _ (l (e ▸ Submodule.subset_span ⟨j, rfl⟩))⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩)
    fun f g e => Subtype.ext (AddMonoidHom.toRatLinearMap_injective (b.ext fun j => congr(($e j).1)))
  have : Module.IsTorsionFree ℤ_[ℓ] (V →+ ℚ_[ℓ]) := .trans_faithfulSMul ℤ_[ℓ] ℚ_[ℓ] _
  let c := Module.finBasis ℤ_[ℓ] M
  refine ⟨_, .pi fun j => (c j).1, fun x d => funext fun j => (c j).2.1 x d, fun d m => mem_lev.2 fun j => (c j).2.2 d m,
    fun f a b => ⟨fun j => (c.repr ⟨f, a, b⟩ j).1, mem_lev.2 fun j => PadicInt.norm_le_one _, fun d => .trans ?_ congr(($(c.sum_repr ⟨f, a, b⟩)).1 d)⟩, fun e => ?_⟩
  · rw [Submodule.coe_sum, AddMonoidHom.finsetSum_apply]; rfl
  · exact funext (Fintype.linearIndependent_iffₛ.1 ((LinearIndependent.iff_fractionRing ℤ_[ℓ] ℚ_[ℓ]).1 (c.linearIndependent.map' _ M.ker_subtype)) _ _
      (AddMonoidHom.ext fun d => by simpa [dotProduct] using e d))

@[simps!] def dot (c : κ → ℚ_[ℓ]) (π : V →+ κ → ℚ_[ℓ]) : V →+ ℚ_[ℓ] := .mk' (c ⬝ᵥ π ·) (by simp)
theorem Setup.Linear.dot (h : α.Linear π) (c) : α.Linear (dot c π) := fun x d => by simp [h x d]

def join (μ : V →+ κ → ℚ_[ℓ]) (ρ : V →+ R → ℚ_[ℓ]) : V →+ κ ⊕ R → ℚ_[ℓ] := .mk' (fun d => Sum.elim (μ d) (ρ d)) (by simp [Sum.elim_add_add])
theorem join_apply : join μ ρ d = Sum.elim (μ d) (ρ d) := rfl
theorem elim_lev {a : κ → ℚ_[ℓ]} {b : R → ℚ_[ℓ]} : Sum.elim a b ∈ lev _ 0 ↔ a ∈ lev _ 0 ∧ b ∈ lev _ 0 := by simp [mem_lev]

section
variable (dense : ∀ m, ∃ d ∈ W, μ d - m ∈ lev κ 0)
include dense

theorem eq_zero_of_bounded {L : Type} [NormedField L] [NormedAlgebra ℚ_[ℓ] L] {c : κ → L} {B} (h : ∀ d ∈ W, ‖∑ j, μ d j • c j‖ ≤ B) : c = 0 := funext fun j => by_contra fun z => by
  classical
  obtain ⟨t, l⟩ := NormedField.exists_lt_norm ℚ_[ℓ] ((B + ∑ j, ‖c j‖) / ‖c j‖)
  obtain ⟨d, m, n⟩ := dense (Pi.single j t)
  refine ((div_lt_iff₀ (norm_pos_iff.2 z)).1 l).not_ge ?_
  simpa [sub_smul, Pi.single_apply, norm_smul] using norm_sub_le_of_le (h d m)
    (norm_sum_le_of_le .univ fun j _ => (norm_smul _ (c j)).trans_le (mul_le_of_le_one_left (norm_nonneg _) (mem_lev.1 n j)))

theorem exists_component {f : V →+ ℚ_[ℓ]} (h : ∀ d ∈ cut W μ, ‖f d‖ ≤ 1) : ∃ c ∈ lev κ 0, ∀ d ∈ W, ‖f d - c ⬝ᵥ μ d‖ ≤ 1 := by
  classical
  choose e m n using fun (k : ℕ) (j : κ) => dense (Pi.single j ((ℓ : ℚ_[ℓ])⁻¹ ^ k))
  have int (k) : (fun j => f (ℓ ^ k • e k j)) ∈ lev κ 0 := mem_lev.2 fun j => h _ (mem_cut.2 ⟨nsmul_mem (m k j) _, by
    convert add_mem (nsmul_mem (n k j) (ℓ ^ k)) (show Pi.single j 1 ∈ lev κ 0 from show ‖_‖ ≤ _ by simp [Pi.norm_single]) using 1
    ext i; by_cases e : i = j <;> simp [e, mul_sub, p_ne]⟩)
  obtain ⟨c, o, s, mono, t⟩ := (isCompact_closedBall _ _).tendsto_subseq fun k => mem_closedBall_zero_iff.2 (int k)
  refine ⟨c, mem_closedBall_zero_iff.1 o, fun d w => le_of_tendsto (((show Continuous fun c => ‖f d - c ⬝ᵥ μ d‖ by fun_prop).tendsto c).comp t)
    ((mono.tendsto_atTop.eventually (eventually_nsmul_lev (μ d))).mono fun k => ?_)⟩
  simp only [Function.comp]; generalize s k = k; intro l
  obtain ⟨_, ⟨u, rfl⟩, v⟩ := Metric.mem_closure_iff.1 (mem_closure_nat (mem_lev.1 l)) _ (inv_pos.2 (pow_pos p_pos k))
  have near : (fun j => μ d j - u j * (ℓ : ℚ_[ℓ])⁻¹ ^ k) ∈ lev κ 0 := mem_lev.2 fun j => by
    convert norm_mul_le_of_le ((dist_eq_norm ..).ge.trans ((dist_le_pi_dist _ _ j).trans v.le)) (le_refl ‖(ℓ : ℚ_[ℓ])⁻¹ ^ k‖) using 2
    · simp [sub_mul, mul_right_comm _ (μ d j), p_ne]
    · simp [p_pos.ne']
  convert sub_le (h (d - ∑ j, u j • e k j) (mem_cut.2 ⟨sub_mem w (sum_mem fun j _ => nsmul_mem (m k j) _), ?_⟩)) (norm_dot_le (int k) near) using 2
  · simp only [map_sub, map_sum, sub_sub, dotProduct, ← Finset.sum_add_distrib, map_nsmul, nsmul_eq_mul, Nat.cast_pow, inv_pow]
    congr! 2; field_simp [p_ne]; ring
  · convert sub_mem near (sum_mem (t := .univ) fun j _ => nsmul_mem (n k j) (u j)) using 1
    ext; simp [mul_sub, Pi.single_apply]

theorem Setup.Rest.framed (h : α.Rest W ρ) (l : α.Linear μ) (s : ∀ x, IsIntegral ℤ x → ∀ a ∈ W, α.act x a ∈ W) [(cut W μ).IsLattice ℚ] : α.Framed (cut W μ) (join μ ρ) where
  stable x i a m := ⟨s x i a m.1, l.stable i m.2⟩
  linear x d := by ext (_ | _) <;> simp [join_apply, l x d, h.linear x d]
  int d m := elim_lev.2 ⟨m.2, h.int d m.1⟩
  span f o := by
    obtain ⟨n, b, e, -⟩ := A.exists_basis (cut W μ)
    obtain ⟨k, i⟩ := (eventually_nsmul_lev fun j => f (b j)).exists
    obtain ⟨c, -, u⟩ := exists_component dense (f := ℓ ^ k • f) fun d m =>
      (Submodule.span_le (p := ((PadicInt.subring ℓ).toAddSubgroup.comap (ℓ ^ k • f)).toIntSubmodule)).2 (Set.range_subset_iff.2 (mem_lev.1 i)) (e.le m)
    obtain ⟨c', -, e⟩ := h.span (ℓ ^ k • f - dot c μ) (fun x d => by simp [o x d, l x d]; ring) u
    exact ⟨(ℓ : ℚ_[ℓ])⁻¹ ^ k • Sum.elim c c', fun d => by rw [smul_dotProduct]; simp [join_apply, e, p_ne]⟩
  dual c o := by
    obtain ⟨a, b, rfl⟩ : ∃ a b, Sum.elim a b = c := ⟨_, _, Sum.elim_comp_inl_inr c⟩
    obtain ⟨c, i, u⟩ := exists_component dense (f := dot (Sum.elim a b) (join μ ρ)) o
    obtain rfl : a = c := sub_eq_zero.1 <| eq_zero_of_bounded dense fun d m => le_trans (le_of_eq (congrArg _ (by
      simp [join_apply, dotProduct, sub_mul, mul_comm]; ring))) (norm_sub_le_of_le (u d m)
      (norm_sum_le_of_le .univ fun j _ => norm_mul_le_of_le (le_refl ‖b j‖) (mem_lev.1 (h.int d m) j)))
    obtain ⟨c, j, e⟩ := h.span _ (h.linear.dot b) (by simpa [join_apply] using u)
    exact elim_lev.2 ⟨i, h.indep e ▸ j⟩

end

variable [Λ.IsLattice ℚ] [Λ'.IsLattice ℚ] [DecidableEq κ] {Q Q' : Matrix ι κ ℂ_[ℓ]} {φ : A.Hom A} {B : GL κ ℚ_[ℓ]} {σ : Scale} {L L' : Matrix ι ι ℂ} {ε : ℝ}

open Classical in
variable (Λ d) in
def site : V := if Λ.mkQ d ∈ tame Λ ℓ then d else (toTame Λ ℓ d).1.out
theorem site_eq (h : Λ.mkQ d ∈ tame Λ ℓ) : site Λ d = d := ite_eq_left h
theorem mkQ_site : Λ.mkQ (site Λ d) = toTame Λ ℓ d := by unfold site; split_ifs with h; exacts [by rw [toTame_eq h], Submodule.Quotient.mk_out _]
theorem site_tame : Λ.mkQ (site Λ d) ∈ tame Λ ℓ := mkQ_site (Λ := Λ) ▸ Subtype.prop _
@[simp] theorem toTame_site : toTame Λ ℓ (site Λ d) = toTame Λ ℓ d := (toTame_eq site_tame).trans (Subtype.ext mkQ_site)

theorem map_site {a a'} (l : ∀ a ∈ Λ', φ.map a ∈ Λ) (e : toTame Λ ℓ (φ.map a') = toTame Λ ℓ a) : φ.map (site Λ' a') - site Λ a ∈ Λ := by
  obtain ⟨j, m⟩ := toTame_eq_zero.1 (show toTame Λ' ℓ (site Λ' a' - a') = 0 by simp)
  have := (toTame_eq_zero (p := ℓ)).2 ⟨j, map_nsmul φ.map .. ▸ l _ m⟩
  rw [map_sub, map_sub, sub_eq_zero, e, toTame_eq (tame_map l site_tame)] at this
  exact (Submodule.Quotient.eq Λ).1 (congr($this.1).trans mkQ_site.symm)

theorem Setup.Framed.covers (h : α.Framed Λ π) (h' : α.Framed Λ' π') (q : α.Coord π Q) (q' : α.Coord π' Q') (b : Function.Bijective φ.map) (e : ∀ d, B.1 *ᵥ π' d = π (φ.map d))
    (l : ∀ d, π' d ∈ lev κ 0 → (d ∈ Λ' ↔ φ.map d ∈ Λ)) : Covers α.num Λ Λ' Q Q' φ B where
  int i := mem_lev.1 (h'.dual _ fun d m => mem_lev.1 (e d ▸ h.int _ ((l d (h'.int d m)).1 m)) i)
  mat := h'.ext fun d => by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, q', map_mulVec, map_mulVec, e, q, α.coord_map]
  bijective := b
  frame := ⟨π', fun d => ⟨fun m => e d ▸ h.int _ m, fun m => ⟨(l d (h'.int d m)).1 m, h'.int d m⟩, fun m => (l d m.2).2 m.1⟩⟩

variable (A ε L L') in
def Close : Prop := ∃ M ∈ Submodule.span ℝ {H | A.Rational H}, (M - L).PosDef ∧ (M - L').PosDef ∧
  ∀ (Λ : Submodule ℤ V) [Λ.IsLattice ℚ], A.vol Λ M < (1 + ε) * A.vol Λ L ∧ A.vol Λ M < (1 + ε) * A.vol Λ L'

theorem Setup.Framed.compares [Finite J] (h : α.Framed Λ π) (h' : α.Framed Λ' π') (q : α.Coord π Q) (q' : α.Coord π' Q') {Z : Atlas A α.num α.curve Λ Q}
    {Z' : Atlas A α.num α.curve Λ' Q'} (S : System Z σ L) (S' : System Z' σ L') (b : Function.Bijective φ.map) (e : ∀ d, B.1 *ᵥ π' d = π (φ.map d))
    (l : ∀ᶠ d in comap π' (𝓝 0), d ∈ Λ' ↔ φ.map d ∈ Λ) (p : 0 < ε) (c : Close A (φ.cls L) L' ε) {a a' : J → V} (s : ∀ j, toTame Λ ℓ (φ.map (a' j)) = toTame Λ ℓ (a j)) :
    Compares B ε (fun j => S.fn (site Λ (a j))) fun j => S'.fn (site Λ' (a' j)) := by
  obtain ⟨k, -, l⟩ := ((Metric.nhds_basis_closedBall_pow (inv_pos.2 p_pos) (inv_lt_one_of_one_lt₀ one_lt_p)).comap π').eventually_iff.1 l
  obtain ⟨Q'', q'', ⟨Y⟩⟩ := (h'.level k).exists_atlas
  obtain ⟨M, real, u, u', v⟩ := c
  let C : GL κ ℚ_[ℓ] := .scalar κ (.mk0 (ℓ ^ k) (pow_ne_zero k p_ne))
  have f (d) : C.1 *ᵥ ((ℓ : ℚ_[ℓ])⁻¹ ^ k • π') d = π' d := by ext; simp [C, Matrix.mulVec_diagonal, p_ne]
  have id : (Torus.Hom.id A).cls L' = L' := by classical simp [Torus.Hom.cls]
  rw [← mul_inv_cancel_right B C]
  exact S.compares S' Y (φ' := .id A) (h.covers (h'.level k) q q'' b (fun d => by rw [Units.val_mul, ← Matrix.mulVec_mulVec, f, e]) fun d m => (and_iff_left m).trans (l (by
      simpa [norm_smul, ← le_div_iff₀' (pow_pos p_pos k)] using show ‖_‖ ≤ _ from m)))
    (h'.covers (h'.level k) q' q'' Function.bijective_id f fun _ => and_iff_left) real u (id.symm ▸ u') p (v _).1 (id.symm ▸ (v _).2) (b := fun j => site _ (a' j))
    (fun _ => site_tame) (fun j => map_site (fun d m => (l (by simpa [norm_smul, ← le_div_iff₀' (pow_pos p_pos k)] using show ‖_‖ ≤ _ from (mem_cut.1 m).2)).1 m.1) (s j))
    (fun _ => map_site (fun _ => And.left) rfl) fun _ => site_tame

end SteinbergForms.Local.LocalThetaSections

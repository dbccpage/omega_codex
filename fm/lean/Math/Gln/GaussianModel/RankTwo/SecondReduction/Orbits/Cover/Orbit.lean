import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Cover.ArcCover
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.Defs

noncomputable section
namespace RankTwoForms.Points.Far
open GaussianFoundations Maass Planes Filter Polynomial Topology RankTwoForms.Integers.Orbits RankTwoForms.Integers.Orbits.Cover
open GaussianFoundations.Motives (Qbar)
open Angle (Jordan tile node jordan_tile jordan_univ volume_tile)
open MeasureTheory (volume)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} [Sheaves L] [Places L] {F : Far W} [F.Principal] [Countable F.I] {a a' : F.I → Qbar} {α : Qbar} {s : Set Angle} {ε m : ℝ}
  {κ 𝔸 : Type} [Finite κ]

abbrev Polys.chart (P : F.Polys) : F.Chart := ⟨P, 1, F.eventually_not_dvd one_ne_zero⟩

theorem Polys.mem_zeros_of_steps (P : F.Polys) (h : a ∈ F.integralSequences) (z : 0 ≤ ε) {d : ℕ} (p : 0 < d) {y} (m : ∀ r < d, y ∈ P.zeros a (tile d r) ε) :
    y ∈ P.zeros a .univ ε := by
  suffices ∀ n, 1 ≤ n → n ≤ d → y ∈ P.zeros a {θ | Angle.index d θ < n} ε by simpa only [Angle.index_lt p, Set.ofPred_true] using this d p le_rfl
  exact Nat.le_induction (fun _ => by simpa using! m 0 p) fun n _ k l =>
    Angle.index_lt_succ ▸ (P.mem_zeros_iff h Angle.jordan_index_lt jordan_tile disjoint_index_lt z).2 ⟨k (by omega), m n l⟩

namespace Chart
variable {P : F.Chart}

theorem isMonic_root (α) (z : 0 ≤ ε) : IsMonic F.Integral F.low (F.low.root α ε) ε := .root (fun _ => F.integral_pow (F.const_mem α)) z

theorem Over.ker_eq (h : P.Over a fun _ => α) (z : 0 ≤ ε) (l : ε ≤ Nat.card κ) : (P.low.res.rem κ (F.low.root α ε)).ker = P.arc a .univ ε κ :=
  eq_of_le_of_rk_le (h.ker_le jordan_univ z) (by rw [Acts.rk_ker_rem' _ (isMonic_root α z) l, P.rk_arc h.2.1 jordan_univ z (by simpa)]; simp)

theorem Over.quo_mem (h : P.Over a fun _ => α) (h' : a' ∈ F.integralSequences) (d : F.Apart a a') (l : Jordan s) (z : 0 ≤ ε) (z' : 0 ≤ m) (k : ε + m * volume.real s ≤ Nat.card κ) {x}
    (i : x ∈ (P.low.res.rem κ (F.low.root α ε)).ker ⊓ P.arc a' s m κ) : P.low.res.quo κ (F.low.root α ε) x ∈ P.arc a' s m κ := by
  have q := isMonic_root (F := F) α z
  have q' := isMonic_high q
  have n := mul_nonneg z' (MeasureTheory.measureReal_nonneg (μ := volume) (s := s))
  suffices e : (P.low.res.rem κ (F.low.root α ε)).ker ⊓ (P.low.res.quo κ (F.low.root α ε)).preimage (P.arc a' s m κ) = _ ⊓ P.arc a' s m κ from
    Lin.Map.mem_preimage.1 (Lin.Sub.mem_inf.1 (e.ge i)).2
  refine eq_of_le_of_rk_le (le_inf inf_le_left fun x i => ?_) ?_
  · obtain ⟨i, j⟩ := Lin.Sub.mem_inf.1 i
    rw [(P.rem_high q).2, ← Acts.emb_mem_ideal _ q'] at i
    obtain ⟨w, e⟩ := i
    have p := isPoly_pow (sub_mem P.u_mem (C_mem_bases h.1)) ε
    rw [Lin.Map.mem_preimage, P.mem_arc h' l z', toZ, AddMonoidHom.comp_apply, Acts.quo, (P.oper_eq q.quo q'.quo fun i j _ l => (expand_div_mod l (q.monic i) j).1).2,
      Acts.emb_oper_of_le _ q'.quo (fun _ _ => degree_divByMonic_le ..), ← e, Acts.smul, Acts.run_run _ q'.quo (.mul q'.poly)] at j
    simp only [mul_divByMonic_cancel_left _ (q'.monic _), Acts.run_id] at j
    rw [P.mem_arc h' l z', toZ, AddMonoidHom.comp_apply, ← e, Acts.run_smul _ P.isOper_Φ q'.poly p (.of_forall fun i p => by
      rw [Φ, ofDigitBasis_expand_mul _ _ (two_le_q _)]; simp [Width.root, pow, u])]
    exact P.closed_zeros h' l z' p j
  have c := d.comaximal h.2.1 h' jordan_univ l z z'
  have e := (P.hermite (κ := κ) .univ (a := ![a, a']) (s := ![.univ, s]) (m := ![ε, m]) (Fin.forall_fin_two.2 ⟨h.2.1, h'⟩)
    (Fin.forall_fin_two.2 ⟨jordan_univ, l⟩) (Fin.forall_fin_two.2 ⟨z, z'⟩) (by simp [Set.Pairwise, Fin.forall_fin_two, c, c.symm]) (by simpa)).1
  simp [Finset.univ_fin2, excess_of_ge₂ le_top] at e
  rw [h.ker_eq z (by linarith)]
  have := (excess_mono₃ (le_top (a := P.arc a .univ ε κ)) le_rfl).trans (by simpa using (P.low.res.quo κ (F.low.root α ε)).excess_preimage_le₄ ⊤ (P.arc a' s m κ) :
    exc ⊤ ((P.low.res.quo κ (F.low.root α ε)).preimage (P.arc a' s m κ)) ≤ exc ⊤ (P.arc a' s m κ))
  rw [excess_of_ge₂ le_top, rk_top, excess_eq_rank_sub_rank_inf₂, P.rk_arc h' l z' (by linarith), P.rk_arc h.2.1 jordan_univ z (by simp; linarith), MeasureTheory.probReal_univ] at this
  linarith

variable (P)

variable (κ) in
def dilate : F.K.Res.Map κ κ := P.low.res.oper κ κ (F.subst (P.c ·) 0)

theorem digits_ofDigitBasis_one {q r : ℕ} (h : 2 ≤ q) (c : ℤ) (j) (l : r < q) :
    digits q c (ofDigitBasis q 1 (X ^ (r + q * j))) = X ^ r * expand _ q ((X ^ j : Qbar[X]).comp (C (c : Qbar) * X + C 0)) := by
  have := map_comp_mul (X ^ r) (X ^ j) (T := digits q c) (a := coord q 1) (b := C (c : Qbar) * X ^ q) fun f =>
    eq_of_X_pow f (digits q c ∘ₗ .mulLeft _ (coord q 1)) (.mulLeft _ (C (c : Qbar) * X ^ q) ∘ₗ digits q c) fun n => by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, coord, Int.cast_one, inv_one, C_1, one_mul]
      rw [sub_mul, ← pow_add, ← pow_succ', map_sub, digits_X_pow_add h, sub_sub_cancel, mul_assoc]
  rw [digits_X_pow l, X_pow_comp, X_pow_comp, mul_comm, mul_comm _ (X ^ r)] at this
  simpa [ofDigitBasis, Nat.mod_eq_of_lt l, Nat.add_mul_div_left _ _ (show 0 < q by omega), Nat.div_eq_of_lt l] using this

theorem toZ_dilate (x) : P.toZ κ (P.dilate κ x) = P.chart.toZ κ x := by
  rw [dilate, (P.oper_eq (isOper_subst (F.int_mem P.c) (zero_mem _)) (P.isOper_Ψ.comp P.chart.isOper_Φ) fun i j r l => digits_ofDigitBasis_one (two_le_q i.1) (P.c i.1) j l).2,
    ← Acts.oper_oper _ P.isOper_Ψ P.chart.isOper_Φ P.chart.degree_Φ, toZ_Ψ, toZ_eq]

theorem isAt [Zero 𝔸] {𝒜 : Leaf.Polys τ F.K.Res} {o : 𝔸 → F.I → Qbar} (e : P.chart.Agrees 𝒜) (O : F.Origins o) {a} (h : P.Over (o a) fun _ => α) (v : ℕ) :
    (P.chart.cover e O).IsAt a α (P.dilate (Fin v)) :=
  have k {a d r m} (z : 0 ≤ m) {x} : x ∈ (P.chart.cover e O).arc v a d r m ↔ P.dilate _ x ∈ P.arc (o a) (tile d r) m (Fin v) := by
    rw [cover_arc, max_eq_left z, mem_arc _ (O.int a) jordan_tile z, mem_arc _ (O.int a) jordan_tile z, toZ_dilate]
  have ker {m} (z : 0 ≤ m) : 𝒜.kernel (Fin v) v α m = (P.low.res.rem _ (F.low.root α m)).ker := by
    rw [e.kernel, Acts.kernel_eq _ (fun _ => F.integral_pow (F.const_mem α)) z, Acts.multiples, Acts.polys_eq_top _ (by simp), top_inf_eq]
  have i : Function.Injective (P.dilate (Fin v)) := fun x y e => by rw [← P.chart.toU_toZ x, ← toZ_dilate, e, toZ_dilate, toU_toZ]
  { on_graph := e.sites ▸ P.low.on_res_oper (isOper_subst (F.int_mem _) (zero_mem _))
    bijective := ⟨i, (Lin.Map.injective_iff_surjective _ rfl).1 i⟩
    inf_le := fun p z l m => by
      rw [ker z, h.ker_eq z (by simpa), P.mem_arc (O.int a) jordan_univ z]
      exact P.mem_zeros_of_steps (O.int a) z p fun r l => (P.mem_arc (O.int a) jordan_tile z).1 ((k z).1 (m r l))
    quo := fun {a' d r m s x y} n _ z z' l i q j => by
      rw [k z, ← q, e.quo _ _ z']
      exact h.quo_mem (O.int _) (O.apart n.symm) jordan_tile z' z (by rw [Nat.card_fin]; nlinarith [MeasureTheory.measureReal_le_one (μ := volume) (s := tile d r)]) ⟨ker z' ▸ i, (k z).1 j⟩ }

end Chart
end RankTwoForms.Points.Far

import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Translates.SpreadFamilies
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Translates.Corner

namespace SteinbergForms.Canonical.Folding.Based
open GaussianFoundations Maass RankTwoForms ValuedField Lin.Sub Filter Finset Filling Filling.FilledFibreForms Cover.Flags Matrix
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Filling.Divisor (deg)
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {n m : ℕ} [n.AtLeastTwo]
set_option linter.unusedSectionVars false

theorem exists_side (k : Fin 2) (A : SL(n, ℚ_[ℓ])) : ∃ b : SL(n, ℚ_[ℓ]), Wall.mat k b = A.1 ∧ (Bound 0 A → Bound 0 b) := by
  have e : ((A⁻¹).transpose)⁻¹ = A.transpose := inv_eq_of_mul_eq_one_left (Subtype.ext ((transpose_mul (A⁻¹).1 A.1).symm.trans (congr(($(inv_mul_cancel A)).1ᵀ).trans transpose_one)))
  have one : Wall.mat 1 (A⁻¹).transpose = A.1 := congr(($e).1ᵀ)
  fin_cases k
  exacts [⟨A, rfl, id⟩, ⟨_, one, fun h => Fin.forall_fin_two.2 ⟨h 1, one ▸ h 0⟩⟩]

theorem exists_wall (k : Fin 2) (s : ℕ) : ∃ b : SL(n, ℚ_[ℓ]), Bound 0 b ∧ (b • Wall.coord k (0 : Fin n)).form = fun j => (s : ℚ_[ℓ]) ^ j.1 := by
  let A : SL(n, ℤ) := ⟨updateCol 1 0 fun j => s ^ j.1, by rw [← cramer_apply, cramer_one]; simp⟩
  obtain ⟨b, e, h⟩ := exists_side k (A.map (Int.castRingHom _))
  refine ⟨b, h (Fin.forall_fin_two.2 ⟨fun i j => (Padic.norm_int_le_one _).trans_eq (by simp), fun i j => ?_⟩), funext fun j => ?_⟩
  · change ‖((A.map (Int.castRingHom ℚ_[ℓ]))⁻¹).1 j i‖ ≤ _
    rw [← map_inv]; exact (Padic.norm_int_le_one _).trans_eq (by simp)
  · simp [Wall.form_smul, e, Wall.coord]; simp [A]

theorem exists_basis (k : Fin 2) {f : Fin n → ℕ} (inj : f.Injective) :
    ∃ b : SL(n, ℚ_[ℓ]), ∀ i, ∃ c : ℚ_[ℓ], (b • Wall.coord k i).form = c • fun j : Fin n => (f i : ℚ_[ℓ]) ^ j.1 := by
  let V := vandermonde fun i => (f i : ℚ_[ℓ])
  have ne : V.det ≠ 0 := det_vandermonde_ne_zero_iff.2 (Nat.cast_injective.comp inj)
  obtain ⟨b, e, _⟩ := exists_side k ⟨Vᵀ * diagonal (Pi.mulSingle 0 V.det⁻¹), by simp [ne]⟩
  exact ⟨b, fun i => ⟨(Pi.mulSingle 0 V.det⁻¹ : Fin n → _) i, funext fun j => by simp [Wall.form_smul, e, V, Wall.coord, mul_comm]⟩⟩

section
variable {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {Γ : Type} [Group Γ] (T : Y.Toric Γ) {D : Filling.Divisor n} {x : ℝ} {k : Fin 2}

noncomputable def cost (size : Fin 2 → ℝ) (m : ℕ) (w : Fin 2 → ℝ) : ℝ := ∑ k, w k * (m * size k)

theorem cost_wallBound_mono {v w} (l : v ≤ w) : cost T.size m v ≤ cost T.size m w := sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (l k) (mul_nonneg m.cast_nonneg (T.size_pos k).le)

theorem cost_wallBound_nonneg {w} (l : 0 ≤ w) : 0 ≤ cost T.size m w := (cost_wallBound_mono T l).trans' (by simp [cost])

include T in
theorem part_le_part {l l' : Wall n} {c : ℚ_[ℓ]} (side : l'.side = l.side) (form : l'.form = c • l.form) (p : 0 ≤ x) : Y.part D (.single l' x) ≤ Y.part D (.single l x) := by
  have h := (Frames.List.Integral.one (v := Y.gauss.toList)).vanishes.vanishes_power_mul (-(x * (c.valuation * T.size l.side)))
  obtain ⟨b, int, off, e⟩ := T.exists_integral (D := .single l' x - .single l x) Y.countable ⟨_, h.mem⟩ (Off.pw.mul .one) <| by
    filter_upwards [h.le, T.ord_smul side form] with y a e
    exact a.trans_eq (congrArg _ (by simp [Forms.weight, e]; ring))
  have one (l : Wall n) : Y.Acts (D - .single l x) D 1 := .one (sub_le_self _ (Finsupp.single_nonneg.2 p))
  have acts : Y.Acts (D - .single l' x) (D - .single l x) b := .of_mem int.mem off
  rw [← image_scalarMap (-(x * (c.valuation * T.size l.side))) (Y.part D (.single l' x)), Frames.part, Lin.Map.range, ← Lin.Map.image_comp, ← (one l').act_power_mul,
    ← Y.gauss.act_congr ((one l).mul acts) ((one l').acts_power_mul _) (by rwa [one_mul]), (one l).act_mul acts, Lin.Map.image_comp]
  exact Lin.Map.image_mono _ le_top

theorem twist_le_parts {b : SL(n, ℚ_[ℓ])} (h : Bound m b) (p : 0 ≤ x) (wide : n * x ≤ deg D k) :
    twist (2 * cost T.size m (deg D)) (Y.gauss.lattice D) ≤ univ.sup fun i => Y.gauss.lattice D ⊓ sub (Y.part D (.single (b • .coord k i) x)) := by
  have a := twist_le_iff.2 (lattice_le_twist T _ (h.inv.le T (β := b) (β' := 1)) D)
  have c := twist_le_iff.2 (lattice_le_twist T _ (h.le T (β := 1) (β' := b)) D)
  rw [T.vertex_zero] at a c
  rw [(T.graded b 0).lattice_eq (k := k) (e := fun _ => x) (fun _ => rfl) (fun _ => p) (by simpa)] at a
  grw [two_mul, ← twist_twist, cost, a, GaussianFoundations.Hom.map_finsetSup]
  exact sup_mono_fun fun i _ => by rw [Hom.map_inf, twist_sub]; exact inf_le_inf_right _ c

include T in
theorem lattice_inf_wall {b : SL(n, ℚ_[ℓ])} (h : Bound 0 b) (p : 0 ≤ x) (i) :
    Y.gauss.lattice D ⊓ sub (Y.part D (.single (b • .coord k i) x)) = (Y.act (D - .single (b • .coord k i) x) D 1).act (Y.gauss.lattice _) := by
  have e (D) : Y.gauss.lattice D = (T.vertex b 0).lattice D := le_antisymm (by simpa [T.vertex_zero] using lattice_le_twist T _ (h.inv.le T (β := b) (β' := 1)) D)
    (by simpa [T.vertex_zero] using lattice_le_twist T _ (h.le T (β := 1) (β' := b)) D)
  rw [e, e, (T.vertex b 0).lattice_inf_part (Finsupp.single_nonneg.2 p) (sub_add_cancel ..), Cover.Flags.height_single, ht_basis]; simp

end

variable (n) in
theorem exists_walls (k : Fin 2) {γ : ℝ} (pγ : 0 < γ) : ∃ (r m : ℕ) (g : Fin (r + n) → SL(n, ℚ_[ℓ])), (∀ i, Bound 0 (g i)) ∧
    ∀ {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {Γ : Type} [Group Γ] (T : Y.Toric Γ) {F x} (Θ), 0 ≤ x → (r + n) * x ≤ deg F k → 0 ≤ deg F →
      Spread (Y.gauss.lattice F) Θ γ (r * (2 * cost T.size m (deg F)) * rk (Y.frame F))
        fun i => (Y.act (F - .single (g i • .coord k 0) x) F 1).act (Y.gauss.lattice _) := by
  obtain ⟨r, many⟩ := exists_nat_ge (n / γ)
  choose g uni form using fun i : Fin (r + n) => exists_wall (n := n) k i
  choose b c basis using fun f : Fin n ↪ Fin (r + n) => exists_basis k (Fin.val_injective.comp f.injective)
  obtain ⟨m, bound⟩ := (eventually_bound (Set.finite_range b).isCompact).exists
  refine ⟨r, m, g, uni, fun {K _ _ Y Γ _} T F x Θ p wide nef => ?_⟩
  let E (s : Finset _) : Filling.Divisor n := ∑ i ∈ s, .single (g i • .coord k 0) x
  have each (i) : (0 : Filling.Divisor n) ≤ .single (g i • .coord k 0) x := Finsupp.single_nonneg.2 p
  have eff (s) : 0 ≤ E s := sum_nonneg fun i _ => each i
  have side (b : SL(n, ℚ_[ℓ])) : (b • Wall.coord k (0 : Fin n)).side = k := rfl
  let P (s) := Y.gauss.lattice F ⊓ sub (Y.part F (E s))
  have key (j) (l : j ≤ r) : twist (j * (2 * cost T.size m (deg F))) (Y.gauss.lattice F) ≤ (powersetCard j univ).sup P := by
    induction j with
    | zero => simpa [P, E, Frames.part_eq (add_zero F)] using Y.gauss.lattice_le_sub F
    | succ j ih =>
      grw [Nat.cast_succ, add_one_mul, add_comm, ← twist_twist, ih (by omega), GaussianFoundations.Hom.map_finsetSup]
      refine Finset.sup_le fun s mem => ?_
      obtain rfl := mem_powersetCard_univ.1 mem
      obtain ⟨f, out⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin n) (s := sᶜ) (by simp [card_compl]; omega)
      have e : P s = _ := Y.gauss.lattice_inf_part (eff s) (sub_add_cancel F _)
      have gen := (twist_le_twist (mul_le_mul_of_nonneg_left (cost_wallBound_mono T (Filling.Divisor.deg_le (sub_le_self F (eff s)))) two_pos.le) le_rfl).trans
        (twist_le_parts T (k := k) (D := F - E s) (bound _ ⟨f, rfl⟩) p (by simp [E, side]; nlinarith [Nat.cast_le (α := ℝ).2 (Nat.le_of_succ_le l)]))
      grw [e, twist_comm, ← act_twist, gen, twist_le_iff, act_le_iff]
      refine Finset.sup_le fun i _ => act_le_iff.1 (twist_le_iff.1 ?_)
      have new : f i ∉ s := mem_compl.1 (out ⟨i, rfl⟩)
      refine le_sup_of_le (b := insert (f i) s) (by simp [new]) (le_inf (((twist _).mono (act_mono _ inf_le_left)).trans (e.ge.trans inf_le_left)) ?_)
      grw [inf_le_right, part_le_part T (l := g (f i) • .coord k 0) (l' := b f • .coord k i) rfl ((basis f i).trans (congrArg _ (form (f i)).symm)) p, act_sub, twist_sub,
        Frames.image_part (eff s) (each _)]
      simp only [E, sum_insert new, le_rfl]
  refine .vote_spread_of_nearly_spanning_parts (P := P) (Z := compl) (s := powersetCard r univ) pγ.le (fun s mem => ⟨inf_le_left, ?_, fun i h => ?_⟩) ?_
  · rw [div_le_iff₀ pγ] at many
    simp [card_compl, mem_powersetCard_univ.1 mem]; nlinarith [n.cast_nonneg (α := ℝ)]
  · rw [← lattice_inf_wall T (uni i) p]
    exact inf_le_inf_left _ (sub.mono (Frames.part_anti (each i) (single_le_sum (fun i _ => each i) (by simpa using h))))
  · have := cost_wallBound_nonneg T (m := m) nef
    simpa using len_le_mul_rk (by positivity) (le_sup_of_le_left (b := twist Θ (Y.gauss.lattice F)) (key r le_rfl))

end SteinbergForms.Canonical.Folding.Based

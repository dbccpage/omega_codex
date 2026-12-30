import Gln.GaussianModel.Ramanujan.Lattice.Cone
import Gln.GaussianModel.Ramanujan.Lattice.StratumBoundary

noncomputable section

namespace RamanujanBound.Pair

open Filter
open scoped MatrixGroups

variable {F : Local} {k : Type} [Field k] [IsAlgClosed k] [Algebra F.𝔽 k] {n a b : ℕ} {U : Set (Pair F k n)} {f : Marked F k n → k}
  {B : Lat F.O F.K n}

theorem IsForm.extend_component (h : IsForm U a b f) (l : a < b) (l' : b < F.q * a) (u : Closed U) (B : Lat F.O F.K n) :
    ∃ (e : ℕ) (g : _), IsForm (U ∪ {z | z.LiesOnComponent₂ B}) (F.p ^ e * a) (F.p ^ e * b) g ∧ ∀ m, m.pair ∈ U → g m = f m ^ F.p ^ e := by
  classical
  obtain ⟨ι, _, c, i⟩ := exists_embeds (k := k) l l' B
  have w := h.mono (Set.inter_subset_left (t := {z | z.LiesOnComponent₂ B}))
  obtain ⟨e, _, g⟩ := i.eventually_eval l.pos (u.inter (closed_between _ B)) Set.inter_subset_right one_pos w.of_eq
  obtain ⟨G, d, g⟩ := exists_homogeneous (fun j => (i.isForm j).mono Set.inter_subset_right) l.pos (w.pow (F.p ^ e)) g
  exact ⟨e, fun m => if m.pair ∈ U then f m ^ F.p ^ e else G.eval (c · m), .union ((h.pow _).congr (by simp +contextual))
    ((isForm_eval i.isForm d).congr fun m o => by split_ifs with t; exacts [g m ⟨t, o⟩, rfl]) u (closed_between _ _), by simp +contextual⟩

theorem IsForm.extend (h : IsForm U a b f) (l : a < b) (l' : b < F.q * a) (u : Closed U) (I : Finset (Lat F.O F.K n))
    (all : ∀ z, z ∈ U ∨ ∃ B ∈ I, z.LiesOnComponent₂ B) : ∃ (e : ℕ) (g : _), IsForm .univ (F.p ^ e * a) (F.p ^ e * b) g ∧ ∀ m, m.pair ∈ U → g m = f m ^ F.p ^ e := by
  induction I using Finset.cons_induction generalizing U a b f with
  | empty => exact ⟨0, f, (h.mono fun z _ => by simpa using all z).of_eq, by simp⟩
  | cons B I _ ih =>
    obtain ⟨e, g, h, p⟩ := h.extend_component l l' u B
    have := pow_pos F.p_pos e
    obtain ⟨e', g', h, q⟩ := ih h (by gcongr) (by nlinarith) (u.union (closed_between _ _)) (by simpa [or_assoc] using all)
    exact ⟨e + e', g', h.of_eq, fun m t => by rw [q m (.inl t), p m t]; ring⟩

variable (Γ : Subgroup SL(n, F.K))

structure IsModular (a b : ℕ) (f : Marked F k n → k) : Prop extends IsForm .univ a b f where
  invariant : ∀ γ ∈ Γ, ∀ m, f (γ • m) = f m

variable {Γ} in
theorem IsModular.eq_zero (h : IsModular Γ a b f) {m m' : Marked F k n} {γ} (g : γ ∈ Γ) (e : γ • m.pair = m'.pair) : f m = 0 ↔ f m' = 0 := by
  rw [← h.invariant γ g m, h.weight.eq_zero (m' := γ • m) trivial e]

variable [IsSmallLattice Γ]

theorem IsForm.poincare (h : IsForm U a b f) (l : a < b) (l' : b < F.q * a) (u : Closed U) (o : ∀ z ∈ U, z.LiesOnComponent₂ B) {J : Set (Lat F.O F.K n)}
    (meet : ∀ C ∈ J, ∃ z : Pair F k n, z.LiesOnComponent₂ B ∧ z.LiesOnComponent₂ C) (supp : ∀ m C, m.pair ∈ U → f m ≠ 0 → m.pair.LiesOnComponent₂ C → C ∈ J) :
    ∀ᶠ e : ℕ in atTop, ∃ g, IsModular Γ (F.p ^ e * a) (F.p ^ e * b) g ∧ (∀ m, m.pair ∈ U → g m = f m ^ F.p ^ e) ∧
      ∀ m, g m ≠ 0 → ∃ γ ∈ Γ, ∀ C, (γ • m.pair).LiesOnComponent₂ C → C ∈ J := by
  classical
  obtain ⟨e, g, w, v⟩ := (union (U := {z | ∃ C ∈ Jᶜ, z.LiesOnComponent₂ C}) (f := fun m => if m.pair ∈ U then f m else 0) (h.congr (by simp +contextual))
    (zero.congr fun m ⟨C, j, c⟩ => by split_ifs with t; exacts [(by_contra fun z => j (supp m C t z c) : f m = 0).symm, rfl]) u (closed_components Jᶜ)).extend
    l l' (u.union (closed_components _)) (.Icc (B.scale 1) (B.scale (-1))) fun z => (em' (z.top ∈ J)).imp (fun j => .inr ⟨_, j, z.on_top⟩)
      fun j => let ⟨_, p, q⟩ := meet _ j; ⟨_, p.mem_Icc q, z.on_top⟩
  have s {m C} (z : g m ≠ 0) (c : m.pair.LiesOnComponent₂ C) : C ∈ J := by
    by_contra j
    obtain ⟨t, z⟩ : m.pair ∈ U ∧ f m ≠ 0 := by simpa [v m (.inr ⟨C, j, c⟩)] using z
    exact j (supp m C t z c)
  let P m := ∑ᶠ γ : Γ, g (γ.1 • m)
  have form : IsForm .univ (F.p ^ e * a) (F.p ^ e * b) P := of_components fun C => by
    have fin := (Finset.Icc ((B.scale 1).scale 1) ((B.scale (-1)).scale (-1))).finite_toSet.preimage (f := fun γ : Γ => γ.1 • C)
      fun γ _ δ _ (e : γ.1 • C = δ.1 • C) => inv_mul_eq_one.1 <| Subtype.ext <| IsSmallLattice.small _ (γ⁻¹ * δ).2 C <| by
        simpa [mul_smul, ← e] using C.scale_anti (by simp : (0 : ℤ) ≤ 4)
    refine (sum (I := fin.toFinset) fun γ _ => w.smul γ.1).congr fun m c => (Finset.sum_apply ..).trans (finsum_eq_sum_of_support_subset _ fun γ z => ?_).symm
    obtain ⟨_, p, q⟩ := meet _ (s z (on_smul.2 c))
    simpa using Finset.Icc_subset_Icc Lat.scale_le_self (Lat.scale_le_iff.1 Lat.scale_le_self) (p.mem_Icc q)
  filter_upwards [eventually_ge_atTop e] with _ le
  obtain ⟨j, rfl⟩ := exists_add_of_le le
  refine ⟨P ^ F.p ^ j, ⟨(form.pow _).of_eq, fun γ i m => congrArg (· ^ F.p ^ j : k → k) ?_⟩, fun m t => ?_, fun m z => ?_⟩
  · simpa [mul_smul] using finsum_comp_equiv (.mulRight (⟨γ, i⟩ : Γ)) (f := fun δ => g (δ.1 • m))
  · simp only [P, Pi.pow_apply]
    have one (γ : Γ) (z : g (γ.1 • m) ≠ 0) : γ = 1 := by
      obtain ⟨_, p, q⟩ := meet _ (s z (γ.1 • m).pair.on_top)
      rw [Marked.pair_smul] at q
      exact Subtype.ext (eq_one_of_on γ.2 p q (o _ t) (γ.1 • m.pair).on_top)
    rw [finsum_eq_single (fun γ : Γ => g (γ.1 • m)) 1 fun γ => not_imp_comm.1 (one γ)]
    simp [v m (.inl t), t, pow_add, pow_mul]
  · obtain ⟨γ, z⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero (ne_zero_pow (pow_ne_zero j F.p_ne_zero) z))
    exact ⟨γ, γ.2, fun _ => s z⟩

theorem IsForm.eventually_modular (h : IsForm {z | z.LiesOnComponent₂ B} a b f) (l : a < b) (l' : b < F.q * a) :
    ∀ᶠ e : ℕ in atTop, ∃ g, IsModular Γ (F.p ^ e * a) (F.p ^ e * b) g ∧ ∀ m, m.pair.LiesOnComponent₂ B → g m = f m ^ F.p ^ e :=
  (h.poincare Γ l l' (closed_between _ _) (fun _ => id) (J := {C | ∃ z : Pair F k n, z.LiesOnComponent₂ B ∧ z.LiesOnComponent₂ C}) (fun _ => id)
    fun _ _ o _ c => ⟨_, o, c⟩).mono fun _ => .imp fun _ => .imp_right And.left

theorem eventually_peak (l : a < b) (l' : b < F.q * a) (z : Pair F k n) :
    ∀ᶠ e : ℕ in atTop, ∃ g : Marked F k n → k, IsModular Γ (F.p ^ e * a) (F.p ^ e * b) g ∧ (∀ m, m.pair.Near z → z.Near m.pair → g m ≠ 0) ∧
      ∀ m, g m ≠ 0 → ∃ γ ∈ Γ, z.Near (γ • m.pair) := by
  obtain ⟨e, f, h, i⟩ := z.exists_boundary l l'
  have := pow_pos F.p_pos e
  have o (w) (h : Near w z) := h.between z.on_top
  rw [← map_add_atTop_eq_nat e, eventually_map]
  filter_upwards [(h.mono (U := {w | w.Near z}) o).poincare Γ (by gcongr) (by nlinarith) (closed_between _ _) o (J := {C | z.LiesOnComponent₂ C})
    (fun _ c => by exact ⟨z, z.on_top, c⟩) fun m _ t n => ((i m t).1 n).between] with j ⟨g, w, p, q⟩
  exact ⟨g, ⟨w.of_eq, w.2⟩, fun m t n => p m t ▸ pow_ne_zero _ ((i m t).2 n), fun m z => (q m z).imp fun _ => .imp_right near_iff.2⟩

end RamanujanBound.Pair

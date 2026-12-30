import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Flows.Lengths
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Flows.Units
import Gln.GaussianModel.FormsAsCovers.HallTheorem.RankRings

noncomputable section

namespace FormsAsCovers.Blur.Flows
open GaussianFoundations.Laurent QuaternionForms Set Filter Topology Grand Grand.Variety FormsAsCovers.Blur.True
open scoped Pointwise ENNReal
open Model (slow along)

variable {K F σ ι : Type} [OpField K] [OpField F] [Consts K F] [Fintype σ] [Fintype ι] {d : ℕ} {X : Tower K F late σ d} {D t t' : σ → ℝ}
  {V W : Submodule (Values K)ᵐᵒᵖ X.AmbientFunctions} {E : Fin 2 → Fin 2 → UltraPower F late} {u m : ι → UltraPower F late}
local notation "R" => UltraPower F late
local notation "𝕜" => UltraPower K late

theorem le_two_mul (h : Hall.IsUnits E) (i) (l : ∀ k, V ≤ W.comap (X.act (E i k))) : Rk V ⊥ ≤ 2 * Rk W ⊥ := by
  have : V ≤ ⨆ k, W.map (X.act (E k i)) := fun ξ m => by
    rw [← one_smul R ξ, ← h.sum, Finset.sum_smul]
    exact sum_mem fun k _ => Submodule.mem_iSup_of_mem k ⟨_, l k m, by simp [← mul_smul, h.mul]⟩
  refine (Rk.mono_left this).trans ((Rk.iSup_le_sum ..).trans ((Finset.sum_le_card_nsmul _ _ (Rk W ⊥) fun k _ => ?_).trans (by simp)))
  simpa only [Submodule.map_bot] using Rk.map_le (X.act (E k i)) W ⊥

theorem block (h : Hall.IsUnits E) (const : ∀ i j, E i j ∈ X.𝒜 0) (a : ∀ l i j, u l * E i j = E i j * u l) (b : ∀ l i j, m l * E i j = E i j * m l)
    (ker : ∀ y ∈ V, ∃ ξ : ι → X.AmbientFunctions, (∀ l, ξ l ∈ X.Γ t) ∧ ∑ l, u l • ξ l = 0 ∧ ∑ l, m l • ξ l = y) :
    Rk (spread X (range u) (X.Γ t)) ⊥ + Rk (spread X (range u) (X.Γ t) ⊔ V) ⊥ ≤ 2 * Rk (spread X (range fun l => u l + m l * E 0 1) (X.Γ t)) ⊥ := by
  generalize e : spread X (range fun l => u l + m l * E 0 1) (X.Γ t) = W
  have U (l i k) {ξ} (x : ξ ∈ X.Γ t) : ((u l + m l * E 0 1) * E i k) • ξ ∈ W := by
    rw [mul_smul, ← e]; exact mem_spread (mem_range_self l) (zero_add t ▸ const i k _ _ x)
  have x₀ (l k) : (u l + m l * E 0 1) * E 0 k = E 0 k * u l := by simp [add_mul, mul_assoc, h.mul, a]
  have x₁ (l k) : (u l + m l * E 0 1) * E 1 k = E 1 k * u l + E 0 k * m l := by simp [add_mul, mul_assoc, h.mul, a, ← b]
  rw [← Rk.map_add_ker (X.act (E 1 1)) W, mul_add]
  refine add_le_add (le_two_mul h 1 fun k => spread_le_iff.2 (forall_mem_range.2 fun l ξ x => ⟨_, U l 1 k x, ?_⟩)) (le_two_mul h 0 fun k => ?_)
  · simp [x₁, ← mul_smul, mul_add, h.mul']
  rw [Submodule.comap_inf]
  refine le_inf (sup_le (spread_le_iff.2 (forall_mem_range.2 fun l ξ x => ?_)) fun y i => ?_) fun ξ _ => by simp [← mul_smul, h.mul]
  · simpa only [x₀, mul_smul, Submodule.mem_comap, DistribSMul.toLinearMap_apply] using U l 0 k x
  · obtain ⟨ξ, x, z, rfl⟩ := ker y i
    simpa only [x₁, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, z, smul_zero, zero_add, Submodule.mem_comap, DistribSMul.toLinearMap_apply]
      using W.sum_mem (t := .univ) fun l _ => U l 1 k (x l)

def combo (N : Finset R) (c : R → 𝕜) : R := ∑ x ∈ N, x * emb 𝕜 R (c x)

theorem combo_mul (N : Finset R) (c : R → 𝕜) (k) : combo N c * emb 𝕜 R k = combo N (c · * k) := by simp [combo, Finset.sum_mul, mul_assoc]

theorem combo_add (N : Finset R) (c c' : R → 𝕜) : combo N c + combo N c' = combo N (c + c') := by simp [combo, mul_add, Finset.sum_add_distrib]

theorem combo_mem {N : Finset R} (sub : ↑N ⊆ (X.𝒜 D : Set R)) (c : R → 𝕜) : combo N c ∈ X.𝒜 D := sum_mem fun _ m => add_zero D ▸ X.mul_mem (sub m) (X.const_mem _)

theorem along_emb (c : ℕ → 𝕜) : ∀ᶠ κ in slow, along κ (fun n => emb 𝕜 R (c n)) = emb 𝕜 R (along κ c) := by
  obtain ⟨z, rfl⟩ := Model.exists_terms c
  filter_upwards [Model.along_mk z, Model.along_mk fun n m => emb K F (z n m)] with κ a b
  simp only [a, emb_mk, b]

theorem along_combo (N : Finset R) (c : ℕ → R → 𝕜) : ∀ᶠ κ in slow, along κ (fun n => combo N (c n)) = combo N fun x => along κ (c · x) := by
  classical
  induction N using Finset.induction with
  | empty => exact Model.along_const 0
  | insert x N no i =>
    filter_upwards [i, Model.along_add (fun n => x * emb 𝕜 R (c n x)) fun n => combo N (c n), Model.along_mul (fun _ => x) fun n => emb 𝕜 R (c n x),
      Model.along_const x, along_emb (F := F) (c · x)] with κ i a b e f
    simp only [combo, Finset.sum_insert no, Pi.add_def, Pi.mul_def] at *
    rw [a, i, b, e, f]

variable [NeZero d]

theorem exists_longest (ι : Type) [Fintype ι] {N : Finset R} (sub : ↑N ⊆ (X.𝒜 D : Set R)) (t) :
    ∃ c : ι → R → 𝕜, ∀ c' : ι → R → 𝕜, size X (range fun l => combo N (c' l)) t ≤ size X (range fun l => combo N (c l)) t := by
  have bdd : BddAbove (range fun c : ι → R → 𝕜 => size X (range fun l => combo N (c l)) t) :=
    ⟨_, forall_mem_range.2 fun _ => size_le_len (range_subset_iff.2 fun _ => combo_mem sub _)⟩
  obtain ⟨v, -, lim, m⟩ := exists_seq_tendsto_sSup (range_nonempty _) bdd
  choose c e using m
  obtain ⟨κ, a, b⟩ := ((X.tendsto_len (x := fun l n => combo N (c n l)) (a := D + t) (t := fun _ => t) fun _ _ => by simpa using combo_mem sub _).and
    (eventually_all.2 fun l => along_combo N (c · l))).exists
  simp only [b, ← size_range, e] at a
  exact ⟨_, fun c' => (le_csSup bdd (mem_range_self c')).trans_eq (tendsto_nhds_unique (lim.mono_left Nat.hyperfilter_le_atTop) a)⟩

variable [Serves K F]

theorem exists_relation (m : ∀ l, u l ∈ X.𝒜 D) (many : X.len (D + t) < Fintype.card ι * X.len t) : ∃ b : ι → R, (∀ l, b l ∈ X.𝒜 t) ∧ ∑ l, u l * b l = 0 ∧ ∃ l, b l ≠ 0 := by
  classical
  by_cases h : ∃ ξ : ι → X.AmbientFunctions, (∀ l, ξ l ∈ X.Γ t) ∧ ∑ l, u l • ξ l = 0 ∧ ∃ l, ξ l ≠ 0
  · obtain ⟨ξ, x, z, l, ne⟩ := h
    obtain ⟨b, y, e, n⟩ := X.kernel (g := fun _ : Unit => u) (p := fun j => if j = l then 1 else 0) x (fun _ => z) (by simpa)
    exact ⟨b, y, e (), l, by simpa using n⟩
  push Not at h
  let f : (ι → X.AmbientFunctions) →ₗ[(Values K)ᵐᵒᵖ] X.AmbientFunctions := ∑ l, X.act (u l) ∘ₗ .proj l
  have e (ξ) : f ξ = ∑ l, u l • ξ l := LinearMap.sum_apply ..
  have zero : (Submodule.pi univ fun _ => X.Γ t) ⊓ f.ker ≤ ⊥ := fun ξ x => (Submodule.mem_bot _).2 (funext (h ξ (x.1 · trivial) ((e ξ).symm.trans x.2)))
  have := (Rk.map_add_ker f (.pi univ fun _ => X.Γ t)).ge.trans (add_le_add (Rk.mono_left (X' := X.Γ (D + t)) (Submodule.map_le_iff_le_comap.2 fun ξ x =>
    Submodule.mem_comap.2 (e ξ ▸ sum_mem fun l _ => m l _ _ (x l trivial)))) (Rk.eq_zero zero).le)
  rw [← Submodule.pi_univ_bot, Rk.pi, add_zero, X.Rk_Γ, X.Rk_Γ, Finset.sum_const, ← ENNReal.ofReal_nsmul, ENNReal.ofReal_le_ofReal_iff (X.len_nonneg _)] at this
  exact (many.not_ge (by simpa using this)).elim

omit [Serves K F] in
theorem absorb {N : Finset R} (sub : ↑N ⊆ (X.𝒜 D : Set R)) {c : ι → R → 𝕜}
    (max : ∀ c' : ι → R → 𝕜, size X (range fun l => combo N (c' l)) t ≤ size X (range fun l => combo N (c l)) t) {b : ι → R} (mem : ∀ l, b l ∈ X.𝒜 (t - t'))
    (rel : ∑ l, combo N (c l) * b l = 0) (l) (k : R → 𝕜) : Rk (X.im (combo N k * b l) t') (spread X (range fun l => combo N (c l)) (X.Γ t)) = 0 := by
  classical
  let m (j) := combo N (if j = l then k else 0)
  obtain ⟨S, count, lies⟩ := exists_lies fun j => (combo N (c j), m j)
  obtain ⟨E, T, units, -, disj, on⟩ := Hall.exists_units (ι := Fin 2) («R» := 𝕜) count
  have apart (j i k) := prod_apart.1 ((lies.apart ((OpHom.lies_iff (emb 𝕜 R)).2 (on i k)) disj).apply j)
  have := block (X := X) (t := t) (V := X.im (combo N k * b l) t') (u := fun l => combo N (c l)) (m := m) (E := fun i j => emb 𝕜 R (E i j)) (units.map (emb 𝕜 R).toRingHom)
    (fun _ _ => X.const_mem _) (fun _ _ _ => (apart ..).1.commute) (fun _ _ _ => (apart ..).2.commute) (by
      rintro _ ⟨ξ, x, rfl⟩
      refine ⟨fun j => b j • ξ, fun j => sub_add_cancel t t' ▸ mem j _ _ x, by simp only [← mul_smul, ← Finset.sum_smul, rel, zero_smul], ?_⟩
      rw [Fintype.sum_eq_single l fun j ne => by simp [m, ne, combo]]; simp [m, mul_smul])
  simp only [m, combo_mul, combo_add] at this
  have fin (c : ι → R → 𝕜) := ne_top (W := ⊥) (spread_le (t := t) (range_subset_iff.2 fun l => combo_mem sub (c l)) le_rfl)
  replace this := this.trans (mul_le_mul' le_rfl ((ENNReal.toReal_le_toReal (fin _) (fin _)).1 (max _)))
  rw [two_mul, ENNReal.add_le_add_iff_left (fin _), Rk.sup_left, sup_bot_eq] at this
  exact nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_left (fin c)).1 (this.trans_eq (add_zero _).symm))

variable (X) in
theorem exists_combos (D) (p : Pos (t - t')) : ∃ r : ℕ, ∀ N : Finset R, ↑N ⊆ (X.𝒜 D : Set R) → ∃ c : Fin r → R → 𝕜, ∀ P, IsIdeal X P →
    size X (N * P) t' ≤ size X (range (fun l => combo N (c l)) * P) t := by
  classical
  obtain ⟨r, many⟩ := exists_nat_gt (X.len (D + (t - t')) / X.len (t - t'))
  refine ⟨r, fun N sub => (exists_longest (Fin r) sub t).imp fun c max P ideal => le_of_forall_lt fun v lt => ?_⟩
  obtain ⟨b, mem, rel, l, ne⟩ := exists_relation (t := t - t') (fun l => combo_mem sub (c l)) (by simpa using (div_lt_iff₀ (len_pos X p)).1 many)
  have key := absorb sub max mem rel l
  have graded : Graded X (range fun l => combo N (c l)) := ⟨D, range_subset_iff.2 fun _ => combo_mem sub _⟩
  have fin := finite_range fun l => combo N (c l)
  generalize (range fun l => combo N (c l)) = U at key graded fin
  let J : AddSubgroup R := {
    carrier := {τ | ∀ k : R → 𝕜, ∀ ξ ∈ X.Γ t', (combo N k * τ) • ξ ∈ Rk.closure (spread X U (X.Γ t))}
    zero_mem' := by simp
    add_mem' := fun a b k ξ x => by rw [mul_add, add_smul]; exact add_mem (a k ξ x) (b k ξ x)
    neg_mem' := by simp }
  obtain ⟨τ, unit, good⟩ := exists_unit 𝕜 J (fun a b f m k ξ x => by
    simpa only [← combo_mul, mul_smul] using m (k · * a) _ (zero_add t' ▸ X.const_mem b _ _ x)) (fun k ξ x => Rk.le_closure_iff.2 (key k) ⟨ξ, x, rfl⟩) ne
  obtain ⟨g, apart⟩ := exists_copy (finite_singleton τ) N.finite_toSet
  have small : Rk (spread X (N * {g • τ}) (X.Γ t')) (spread X U (X.Γ t)) = 0 := Rk.le_closure_iff.1 <| spread_le_iff.2 <| by
    rintro _ ⟨f, m, _, rfl, rfl⟩
    have : combo N (fun x => if x = f then (1 : 𝕜) else 0) = f := by simp [combo, Finset.mem_coe.1 m]
    simpa only [this] using good g fun x => if x = f then 1 else 0
  obtain ⟨M, le, comm, lt⟩ := ideal.exists_apart ⟨D, sub⟩ N.finite_toSet ((N.finite_toSet.mul (finite_singleton (g • τ))).union fin) lt
  rw [← size_unit (u := g • τ) (by simpa [isUnit_iff_rank] using unit), ← mul_assoc, mul_comm_of (M := {g • τ}) (by rintro _ rfl y m; exact (apart τ rfl y m).commute),
    ← comm _ subset_union_left, size, spread_mul] at lt
  refine lt.trans_le (le_trans ?_ ((graded.mul ideal.1).size_le (mul_subset_mul_left le)))
  obtain ⟨_, sec⟩ := (ideal.1.mono le).mul graded
  rw [← comm _ subset_union_right]
  refine length_le (spread_le sec le_rfl) (Rk.iSup_eq_zero.2 fun f => Rk.iSup_eq_zero.2 fun m => nonpos_iff_eq_zero.1 ?_)
  rw [spread_mul (M := M)]
  exact (Rk.anti_right (le_spread m)).trans ((Rk.map_le ..).trans small.le)

end FormsAsCovers.Blur.Flows

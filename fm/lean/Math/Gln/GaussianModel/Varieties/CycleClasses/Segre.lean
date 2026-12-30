import Gln.GaussianModel.Varieties.CycleClasses.KoszulDefect

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GaussianVarieties.Class
open GaussianCohomology RamanujanBound RamanujanBound.Variety Function CategoryTheory Jets Finset
open Fintype (card)

variable {k R ι σ σ' τ : Type} [Field k] [Ring R] [Algebra k R] [Norm R] [Neumann R] {X : Variety k} {A B : X.Rep R} (M : X.Rep R) {g : X.G} {ε : ℝ}
  [Fintype σ] [LinearOrder σ] [Fintype σ'] [LinearOrder σ'] [Fintype τ] [LinearOrder τ] (z : τ → X.Form) [Spaced M]

theorem defect_of_subsingleton (h : Subsingleton M) (g) : defect M z g = 0 :=
  (congrArg ENNReal.toReal (gap_eq_zero (Subsingleton.le ..))).trans rfl

theorem defect_congr [Spaced A] [Spaced B] (f : A ⟶ B) (b : Bijective f.hom) (g) : defect A z g = defect B z g := by
  have := (seq_ker f b.2).defect z g
  rw [defect_of_subsingleton (Rep.ker f) z ⟨fun m n => Subtype.ext (b.1 (m.2.trans n.2.symm))⟩] at this
  linarith

theorem defect_pi [Fintype ι] (L : ι → X.Rep R) [s : ∀ i, Spaced (L i)] (g) : defect (Rep.pi L) z g ≤ ∑ i, defect (L i) z g := by
  revert L
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ (L : ι → X.Rep R) [∀ i, Spaced (L i)], defect (Rep.pi L) z g ≤ ∑ i, defect (L i) z g)
    (fun α β _ e h L _ => ?_) (fun L _ => ?_) (fun α _ h L _ => ?_) ι
  · let _ := Fintype.ofEquiv β e.symm
    rw [← e.sum_comp, defect_congr z (Rep.piLift fun a => Rep.piProj L (e a)) (Equiv.piCongrLeft (L ·) e).symm.bijective]
    exact h _
  · simp [defect_of_subsingleton (Rep.pi L) z (inferInstanceAs (Subsingleton (∀ i, L i)))]
  · have : Seq (Rep.pi fun a => L (some a)) (Rep.pi L) (L none) :=
      ⟨Rep.piLift fun | none => 0 | some a => Rep.piProj (fun a => L (some a)) a, Rep.piProj L none, fun _ _ e => funext fun a => congrFun e (some a),
        fun m => ⟨fun e => ⟨fun a => m (some a), funext fun | none => e.symm | some _ => rfl⟩, fun ⟨_, e⟩ => (congrFun e none).symm⟩, surjective_eval none⟩
    linarith [(this.defect z g).2.1, h fun a => L (some a), Fintype.sum_option fun i => defect (L i) z g]

theorem defect_le_of_subset (x : X.System σ) (sub : ∀ j, ∃ t, (z t).val = x.val j)
    (h : ∀ q : ℤ, |q| ≤ card σ → ∀ T : Finset τ, defect M x.form (g + q • x.deg + ∑ t ∈ T, (z t).deg) ≤ ε) : defect M z g ≤ loss σ 1 * (2 * (2 ^ card τ * ε)) := by
  let K := Rep.pi fun T : Finset τ => M.twist (∑ t ∈ T, (z t).deg)
  have mem {g} {c : K} : c ∈ K.deg g ↔ c ∈ chains M z g := Mod.mem_pi.trans ⟨fun h T _ => h T, fun h T => h T trivial⟩
  have D (c) : Koszul.d (fun t => (z t).val) c = diff M z c := funext fun T => by simp [kos_apply, Koszul.d_apply]
  let d : K ⟶ K := ⟨⟨Koszul.d (M := M) fun t => (z t).val, fun h => mem.2 (D _ ▸ diff_mem M z _ (mem.1 h))⟩, fun r => Koszul.d_comp _ (M.act r)⟩
  let ι (t) (e : (z t).val ≠ 0) (m : (z t).val ∈ X.deg x.deg) : K ⟶ K.twist (1 • x.deg) :=
    ⟨⟨⟨⟨Koszul.contract (M := M) t, fun a b => funext fun T => by
        change _ = Koszul.contract (M := M) t a T + Koszul.contract (M := M) t b T
        by_cases h : t ∈ T <;> simp [Koszul.contract, h]; exact smul_add (Koszul.sign t T) (a _) (b _)⟩,
      fun a b => funext fun T => by
        change _ = a • Koszul.contract (M := M) t b T
        by_cases h : t ∈ T <;> simp [Koszul.contract, h]; exact smul_comm ..⟩, fun {g c} h => Mod.mem_pi.2 fun T => by
        change (if _ then _ else _ : M) ∈ M.deg _
        split
        · exact zero_mem _
        · have : _ ∈ M.deg (g + ∑ j ∈ insert t T, (z j).deg) := zsmul_mem (mem.1 h (insert t T) trivial) (Koszul.sign t T)
          rwa [sum_insert ‹_›, DirectSum.degree_eq_of_mem_mem X.deg (z t).mem m e, ← add_assoc, ← one_nsmul x.deg] at this⟩,
      fun r c => funext fun T => show (if _ then _ else _ : M) = M.act r (if _ then _ else _) by split <;> simp; rfl⟩
  have := exact_le (g := g) (c := 1) (ε := 2 * (2 ^ card τ * ε)) x d d (Koszul.d_d (M := M) _) (fun j => by
    obtain ⟨t, e⟩ := sub j
    by_cases n : x.val j = 0
    · exact ⟨0, 0, fun m => by simp [n]⟩
    · exact ⟨ι t (e ▸ n) (e ▸ x.mem j), ι t (e ▸ n) (e ▸ x.mem j), fun m => funext fun T => 
        (add_comm ..).trans ((Koszul.d_contract (M := M) (fun t => (z t).val) t m T).trans (by rw [pow_one, e]; rfl))⟩) fun q l => by
      have := (defect_pi x.form (fun T : Finset τ => M.twist (∑ t ∈ T, (z t).deg)) (g + q • x.deg)).trans
        (sum_le_card_nsmul _ _ ε fun T _ => by simpa using h q (by simpa using l) T)
      simp at this; linarith
  rw [dim, ← realModuleDim_congr (levelPart K g), ← rdim_map_level_eq_lrank, show level K g = chains M z g from Submodule.ext fun _ => mem,
    show d.lin = diff M z from LinearMap.ext D] at this
  rw [(defect_eq ..).2, two_mul, sub_le_iff_le_add']
  exact this

variable (σ σ' τ) in
theorem exists_segre : ∃ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ (M : X.Rep R) [Spaced M] (x : X.System σ) (y : X.System σ') (z : X.System τ) (p : τ → σ × σ'),
    (∀ i j, ∃ t, x.val (p t).1 = x.val i ∧ y.val (p t).2 = y.val j) →
    z.deg = x.deg + y.deg → (∀ t, z.val t = x.val (p t).1 * y.val (p t).2) → ∀ g ε,
    (∀ a b : ℤ, |a| ≤ n → |b| ≤ n → defect M x.form (g + a • x.deg + b • y.deg) ≤ ε ∧ defect M y.form (g + a • x.deg + b • y.deg) ≤ ε) → defect M z.form g ≤ C * ε := by
  have := loss_pos (σ := σ) 1
  have := loss_pos (σ := σ') 1
  refine ⟨card σ + card σ' + 2 * card τ, 2 ^ card τ * ((loss σ 1 + loss σ' 1) * (2 * 2 ^ card τ)), by positivity, fun M _ x y z p onto deg val g ε h => ?_⟩
  have ε0 := (defect_nonneg ..).trans (h 0 0 (Int.natCast_nonneg _) (Int.natCast_nonneg _)).1
  suffices ∀ (s : Finset τ) (w : τ → X.Form) (m : ℕ), m + #s ≤ card τ → (∀ t ∈ s, w t = z.form t) → (∀ t ∉ s, w t = x.form (p t).1 ∨ w t = y.form (p t).2) →
      defect M w (g + m • x.deg) ≤ 2 ^ #s * ((loss σ 1 + loss σ' 1) * (2 * (2 ^ card τ * ε))) by
    simpa [mul_assoc] using this univ z.form 0 (by simp) (by simp) (by simp)
  intro s
  induction s using Finset.induction with
  | empty =>
    intro w m l _ hw
    have k (T : Finset τ) : ∃ a b : ℕ, a + b = #T ∧ ∑ t ∈ T, (w t).deg = a • x.deg + b • y.deg := by
      induction T using Finset.induction with
      | empty => exact ⟨0, 0, by simp⟩
      | insert t T n ih =>
        obtain ⟨a, b, c, e⟩ := ih
        rw [sum_insert n, card_insert_of_notMem n, e]
        obtain e | e := hw t (by simp) <;> simp only [e, System.form]
        exacts [⟨a + 1, b, by omega, by module⟩, ⟨a, b + 1, by omega, by module⟩]
    rw [card_empty, pow_zero, one_mul]
    by_cases all : ∀ j, ∃ t, (w t).val = x.val j
    · refine (defect_le_of_subset (ε := ε) M w x all fun q b T => ?_).trans (by gcongr; linarith)
      obtain ⟨a, b, c, e⟩ := k T
      have := T.card_le_univ
      convert (h (m + q + a) b (by grind) (by grind)).1 using 2; rw [e]; module
    · obtain ⟨i, n⟩ := not_forall.1 all
      refine (defect_le_of_subset (ε := ε) M w y (fun j => (onto i j).imp fun t e => ?_) fun q b T => ?_).trans (by gcongr; linarith)
      · obtain c | c := hw t (by simp)
        exacts [(n ⟨t, (congrArg Form.val c).trans e.1⟩).elim, (congrArg Form.val c).trans e.2]
      obtain ⟨a, b, c, e⟩ := k T
      have := T.card_le_univ
      convert (h (m + a) (q + b) (by grind) (by grind)).2 using 2; rw [e]; module
  | insert t s n ih =>
    intro w m l a b
    rw [card_insert_of_notMem n] at l ⊢
    have := defect_mul M w t (x.form (p t).1) (y.form (p t).2) (z.form t) (val t) deg (g + m • x.deg)
    rw [← a t (by simp), update_eq_self, show g + m • x.deg + (x.form _).deg = g + (m + 1) • x.deg by rw [succ_nsmul, add_assoc]; rfl] at this
    grw [this, ih _ _ (by omega) (by grind) (by grind), ih _ _ (by omega) (by grind) (by grind)]
    exact le_of_eq (by ring)

end GaussianVarieties.Class

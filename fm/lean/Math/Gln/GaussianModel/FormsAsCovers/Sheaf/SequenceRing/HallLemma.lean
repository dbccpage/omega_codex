import Gln.GaussianModel.QuaternionForms.Length.Gauge

noncomputable section

namespace FormsAsCovers.Sheaf.Ring

open QuaternionForms Submodule Function
open scoped ENNReal

variable {A Λ Λ' M M' N Δ ι β : Type} [Ring A] [Ring Λ] [Ring Λ'] [AddCommGroup M] [Module Λ M] [Module A M] [SMulCommClass A Λ M]
  [AddCommGroup M'] [Module Λ' M'] [Module A M'] [SMulCommClass A Λ' M'] [AddCommGroup N] [Module Λ N] [Fintype ι]

variable (Λ M) in
abbrev act (a : A) : M →ₗ[Λ] M := DistribSMul.toLinearMap Λ M a

def row (p : ι → A) : (ι → M) →ₗ[Λ] M := ∑ j, act Λ M (p j) ∘ₗ .proj j

@[simp] theorem row_apply (p : ι → A) (ξ : ι → M) : row (Λ := Λ) p ξ = ∑ j, p j • ξ j := by simp [row]

abbrev col {ι : Type} (b : ι → A) : M →ₗ[Λ] ι → M := .pi fun j => act Λ M (b j)

def sols (Γ : Δ → Submodule Λ M) (D : ι → Δ) (g : β → ι → A) : Submodule Λ (ι → M) := .pi .univ (Γ ∘ D) ⊓ ⨅ k, (row (g k)).ker

@[simp] theorem mem_sols {Γ : Δ → Submodule Λ M} {D : ι → Δ} {g : β → ι → A} {ξ} :
    ξ ∈ sols Γ D g ↔ (∀ j, ξ j ∈ Γ (D j)) ∧ ∀ k, ∑ j, g k j • ξ j = 0 := by simp [sols]

structure SectionFormula (A Δ : Type) where
  ι : Type
  β : Type
  [fintype : Fintype ι]
  [finite : Finite β]
  D : ι → Δ
  g : β → ι → A
  p : ι → A

namespace SectionFormula

attribute [instance] fintype finite

variable (F F' : SectionFormula A Δ) (Γ : Δ → Submodule Λ M)

def eval : Submodule Λ M := (sols Γ F.D F.g).map (row F.p)

theorem mem_eval {x} : x ∈ F.eval Γ ↔ ∃ ξ : F.ι → M, ((∀ j, ξ j ∈ Γ (F.D j)) ∧ ∀ k, ∑ j, F.g k j • ξ j = 0) ∧ ∑ j, F.p j • ξ j = x := by simp [eval]

abbrev sup : SectionFormula A Δ :=
  ⟨F.ι ⊕ F'.ι, F.β ⊕ F'.β, Sum.elim F.D F'.D, Sum.elim (fun k => Sum.elim (F.g k) 0) fun k => Sum.elim 0 (F'.g k), Sum.elim F.p F'.p⟩

abbrev inf : SectionFormula A Δ := ⟨F.ι ⊕ F'.ι, Option (F.β ⊕ F'.β), Sum.elim F.D F'.D, (·.elim (Sum.elim F.p (-F'.p)) (F.sup F').g), Sum.elim F.p 0⟩

abbrev smul (a : A) : SectionFormula A Δ := { F with p := (a * F.p ·) }

theorem eval_sup : (F.sup F').eval Γ = F.eval Γ ⊔ F'.eval Γ := by
  ext x
  simp only [mem_sup, mem_eval]
  constructor
  · rintro ⟨ξ, ⟨m, e⟩, rfl⟩
    exact ⟨_, ⟨(ξ <| .inl ·), ⟨(m <| .inl ·), fun k => by simpa using e (.inl k)⟩, rfl⟩, _,
      ⟨(ξ <| .inr ·), ⟨(m <| .inr ·), fun k => by simpa using e (.inr k)⟩, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨ξ, a, rfl⟩, _, ⟨ζ, b, rfl⟩, rfl⟩
    exact ⟨Sum.elim ξ ζ, by simp [a, b]⟩

theorem eval_inf : (F.inf F').eval Γ = F.eval Γ ⊓ F'.eval Γ := by
  ext x
  simp only [mem_inf, mem_eval]
  constructor
  · rintro ⟨ξ, ⟨m, e⟩, rfl⟩
    exact ⟨⟨(ξ <| .inl ·), ⟨(m <| .inl ·), fun k => by simpa using e (some (.inl k))⟩, by simp⟩,
      (ξ <| .inr ·), ⟨(m <| .inr ·), fun k => by simpa using e (some (.inr k))⟩, .symm (by simpa [add_neg_eq_zero] using e none)⟩
  · rintro ⟨⟨ξ, a, rfl⟩, ζ, b, e⟩
    exact ⟨Sum.elim ξ ζ, by simp [a, b, e, Option.forall]⟩

theorem eval_smul (a : A) : (F.smul a).eval Γ = (F.eval Γ).map (act Λ M a) := by
  rw [eval, eval, ← map_comp]; congr 1; exact LinearMap.ext fun _ => by simp [mul_smul]

end SectionFormula

variable (A) in
def IsPair (Γ : Δ → Submodule Λ M) (Γ' : Δ → Submodule Λ' M') (Z : Submodule Λ M) (Z' : Submodule Λ' M') : Prop :=
  ∃ F : SectionFormula A Δ, F.eval Γ = Z ∧ F.eval Γ' = Z'

namespace IsPair

variable {Γ : Δ → Submodule Λ M} {Γ' : Δ → Submodule Λ' M'} {Y Z : Submodule Λ M} {Y' Z' : Submodule Λ' M'}

theorem sup : IsPair A Γ Γ' Y Y' → IsPair A Γ Γ' Z Z' → IsPair A Γ Γ' (Y ⊔ Z) (Y' ⊔ Z') := by
  rintro ⟨F, rfl, rfl⟩ ⟨G, rfl, rfl⟩; exact ⟨F.sup G, F.eval_sup .., F.eval_sup ..⟩

theorem inf : IsPair A Γ Γ' Y Y' → IsPair A Γ Γ' Z Z' → IsPair A Γ Γ' (Y ⊓ Z) (Y' ⊓ Z') := by
  rintro ⟨F, rfl, rfl⟩ ⟨G, rfl, rfl⟩; exact ⟨F.inf G, F.eval_inf .., F.eval_inf ..⟩

theorem map (a : A) : IsPair A Γ Γ' Y Y' → IsPair A Γ Γ' (Y.map (act Λ M a)) (Y'.map (act Λ' M' a)) := by
  rintro ⟨F, rfl, rfl⟩; exact ⟨F.smul a, F.eval_smul .., F.eval_smul ..⟩

theorem proj [Finite β] (D : ι → Δ) (g : β → ι → A) (j : ι) : IsPair A Γ Γ' ((sols Γ D g).map (.proj j)) ((sols Γ' D g).map (.proj j)) := by
  classical
  refine ⟨⟨ι, β, D, g, Pi.single j 1⟩, ?_, ?_⟩ <;> ext <;> simp [SectionFormula.mem_eval, Pi.single_apply]

end IsPair

theorem gauge_split (G : Gauge Λ) (X Y : Submodule Λ M) : G X ⊥ = G X Y + G (Y ⊓ X) ⊥ := by simpa [inf_comm X] using G.inf_right X Y ⊥

theorem gauge_map_le (G : Gauge Λ) (f : M →ₗ[Λ] N) (X : Submodule Λ M) : G (X.map f) ⊥ ≤ G X ⊥ := by simpa using G.map_le f X ⊥

theorem gauge_map_eq (G : Gauge Λ) {f : M →ₗ[Λ] N} (i : Injective f) (X : Submodule Λ M) : G (X.map f) ⊥ = G X ⊥ := by simpa using G.map_eq i X ⊥

theorem exists_step (G : Gauge Λ) {X : ℕ → Submodule Λ M} (h : Monotone X) {n : ℕ} (p : n ≠ 0) {c : ℝ≥0∞} (l : G (X n) ⊥ ≤ n * c) :
    ∃ k < n, G (X (k + 1)) (X k) ≤ c := by
  simpa using ENNReal.exists_le_of_sum_le (Finset.nonempty_range_iff.2 p) (g := fun _ => c)
    ((G.sum_chain' h n).trans_le ((G.anti_right bot_le).trans (by simpa using l)))

theorem pencil (G : Gauge Λ) (u : ∀ n : ℕ, n ≠ 0 → IsUnit (n : Λ)) (fin : G (⊤ : Submodule Λ M) ⊥ ≠ ∞) {f g : M →ₗ[Λ] N} {ε : ℝ≥0∞}
    (h : ∀ t : ℕ, G (f + t • g).range ⊥ ≤ G f.range ⊥ + ε) : G (f.ker.map g) f.range ≤ ε := by
  have fin' (X : Submodule Λ M) : G X ⊥ ≠ ∞ := ne_top_of_le_ne_top fin (G.mono_left le_top)
  have div {Y : Submodule Λ N} {y} {n : ℕ} (p : n ≠ 0) (m : n • y ∈ Y) : y ∈ Y := (Y.smul_mem_iff_of_isUnit (u n p)).1 (by rwa [Nat.cast_smul_eq_nsmul])
  have swap {f F : M →ₗ[Λ] N} {X ε} (l : G (map F X) ⊥ ≤ G (X.map f) ⊥ + ε) : G (X ⊓ f.ker) ⊥ ≤ G (X ⊓ F.ker) ⊥ + ε := by
    refine ENNReal.le_of_add_le_add_left (ne_top_of_le_ne_top (fin' X) (gauge_map_le G f X)) ?_
    grw [G.map_add_ker, ← G.map_add_ker F X, l]; exact le_of_eq (by ring)
  let S (n : ℕ) := (Finset.range n).sup fun i => (f + (i + 1) • g).ker
  refine ENNReal.le_of_forall_pos_le_add fun δ pos _ => ?_
  obtain ⟨m, l⟩ := ENNReal.exists_nat_mul_gt (a := δ) (by positivity) fin
  obtain ⟨n, -, step⟩ := exists_step G (X := S) (fun _ _ l => Finset.sup_mono (by simpa)) (n := m) (by rintro rfl; simp at l) ((G.mono_left le_top).trans l.le)
  rw [show S (n + 1) = (f + (n + 1) • g).ker ⊔ S n by simp [S, Finset.range_add_one], G.sup_self] at step
  have key : S n ≤ f.range.comap g ⊓ ((S n).map (f + (n + 1) • g)).comap f := Finset.sup_le fun i m x z => by
    have e : f x = -((i + 1) • g x) := eq_neg_of_add_eq_zero_left z
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 m)
    refine mem_inf.2 ⟨mem_comap.2 (div i.succ_ne_zero ⟨-x, by simp [e]⟩), ?_⟩
    rw [mem_comap, e]
    refine neg_mem (nsmul_mem (div k.succ_ne_zero (mem_map.2 ⟨x, Finset.le_sup (α := Submodule Λ M) m z, ?_⟩)) _)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, e]; module
  have a := swap (f := f + (n + 1) • g) (F := f) (X := S n) (ε := 0) (le_add_right (G.mono_left (map_le_iff_le_comap.2 (key.trans inf_le_right))))
  have b := swap (f := f) (F := f + (n + 1) • g) (X := ⊤) (ε := ε) (by simpa only [Submodule.map_top] using h _)
  rw [top_inf_eq, top_inf_eq, gauge_split G f.ker (S n), gauge_split G (f + _).ker (S n)] at b
  grw [a, step] at b
  rw [G.map_left]
  exact (G.anti_right (key.trans inf_le_left)).trans (ENNReal.le_of_add_le_add_right (fin' _) (b.trans_eq (by ring)))

theorem pencil' (G : Gauge Λ) (u : ∀ n : ℕ, n ≠ 0 → IsUnit (n : Λ)) {X : Submodule Λ M} (fin : G X ⊥ ≠ ∞) {f g : M →ₗ[Λ] N} {Y} {ε : ℝ≥0∞}
    (h : ∀ t : ℕ, G (X.map (f + t • g)) Y ≤ G (X.map f) Y + ε) : G ((X ⊓ Y.comap f).map g) (Y ⊔ X.map f) ≤ ε := by
  have e (f : M →ₗ[Λ] N) : (Y.mkQ ∘ₗ f ∘ₗ X.subtype).range = (X.map f).map Y.mkQ := by simp [LinearMap.range_comp]
  have := pencil G u (M := X) (by simpa) (f := Y.mkQ ∘ₗ f ∘ₗ X.subtype) (g := Y.mkQ ∘ₗ g ∘ₗ X.subtype) (ε := ε) fun t => by
    rw [show Y.mkQ ∘ₗ f ∘ₗ X.subtype + t • Y.mkQ ∘ₗ g ∘ₗ X.subtype = Y.mkQ ∘ₗ (f + t • g) ∘ₗ X.subtype by ext; simp]
    simpa only [e, G.map_bot, ker_mkQ] using h t
  rw [e, map_comp, G.map_left, comap_map_mkQ] at this
  refine le_trans (G.mono_left ?_) this
  rintro _ ⟨x, m, rfl⟩; exact ⟨⟨x, m.1⟩, by simpa using m.2, rfl⟩

end FormsAsCovers.Sheaf.Ring

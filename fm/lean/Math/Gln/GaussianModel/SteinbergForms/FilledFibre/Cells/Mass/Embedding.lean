import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.Mass.PolydiscModel

noncomputable section
namespace SteinbergForms.Filling.Cells.Mass
open SteinbergRankThree.Half Set MvPolynomial SteinbergForms.Local
open Filter hiding map
open SteinbergForms.Leaf (toC norm_toC)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (zeta)
open scoped Topology

variable [SteinbergRankThree.Datum] {S α ι J : Type} [Fintype ι] [Fintype J] {n k j : ℕ} [NeZero n] {Y : Set S} {u : α → S → Cl} {P : S → Set (Leaf.Pt n)}
  {Z : ι → S × Leaf.Pt n → Cl} {ϱ : Cl}

def shrunk (ϱ : Cl) (x : Fin n × Fin n ⊕ J → Cl) (p : Fin n × Fin n) : Cl := 1 + ϱ * x (.inl p)

def valueAt (u : α → S → Cl) (ϱ : Cl) (F : MvPolynomial (Fin n × Fin n ⊕ α) Cl) (p : S × (Fin n × Fin n ⊕ J → Cl)) : Cl := eval (Sum.elim (shrunk ϱ p.2) (u · p.1)) F

variable (u k j ϱ) (φ : J → MvPolynomial (Fin n × Fin n ⊕ α) Cl)

def embed (y : S) (i : Fin n × Fin n ⊕ J) (z : Leaf.Pt n) : Cl := Sum.elim (fun p => (zeta k p z - 1) / ϱ) (fun j => eval (coords n u k · (y, z)) (φ j)) i

def relations (y : S) : Corner n ⊕ J → (Fin n × Fin n ⊕ J → Cl) → Cl :=
  Sum.elim (fun q x => minor j q.1.1 q.2 (logs k (shrunk ϱ x))) fun j x => valueAt u ϱ (φ j) (y, x) - x (.inr j)

variable {u k j ϱ φ}

section
omit [Fintype J] [NeZero n]

theorem shrunk_embed (z : 0 < ‖ϱ‖) (y x) : shrunk ϱ (embed k u ϱ φ y · x) = (zeta k · x) := by ext; simp [shrunk, embed, mul_div_cancel₀ _ (norm_pos_iff.1 z)]

theorem valueAt_embed (z : 0 < ‖ϱ‖) (F y x) : valueAt u ϱ F (y, (embed k u ϱ φ y · x)) = eval (coords n u k · (y, x)) F := by simp only [valueAt, shrunk_embed z, coords]

theorem shrunk_le {x} (m : x ∈ cube (Fin n × Fin n ⊕ J)) (p) : ‖shrunk ϱ x p - 1‖ ≤ ‖ϱ‖ := by simpa [shrunk] using mul_le_of_le_one_right (norm_nonneg ϱ) (m (.inl p))

theorem shrunk_mem (p) : (fun q => shrunk ϱ q.2 p) ∈ ring (amb (Fin n × Fin n ⊕ J) u) :=
  add_mem (one_mem _) (Subalgebra.smul_mem _ (mem_ring (amb (Fin n × Fin n ⊕ J) u) (.inl (.inl p))) ϱ)

theorem valueAt_mem (F) : valueAt u ϱ F ∈ ring (amb (Fin n × Fin n ⊕ J) u) :=
  eval_mem_alg (v := fun i (q : S × (_ ⊕ J → Cl)) => Sum.elim (shrunk ϱ q.2) (u · q.1) i) (by rintro (p | a); exacts [shrunk_mem p, mem_ring (amb _ u) (.inr a)]) F

theorem embed_sub (z : 0 < ‖ϱ‖) (y x r p) : (zeta k p r - shrunk ϱ x p) * ϱ⁻¹ = embed k u ϱ φ y (.inl p) r - x (.inl p : _ ⊕ J) := by
  have := norm_pos_iff.1 z
  simp only [embed, shrunk, Sum.elim_inl]; field_simp; ring

theorem logs_fam (sat : Saturated Y u) (l : ‖ϱ‖ < 1) (a b) : (fun q => logs k (shrunk ϱ q.2) a b) ∈ fam (Fin n × Fin n ⊕ J) Y u :=
  (eventually_all.2 fun p => ring_le_fam sat (shrunk_mem (ϱ := ϱ) (J := J) p)).mono fun _ h =>
    logs_mem (t := fun q : S × _ => shrunk ϱ q.2) h l (fun _ m => shrunk_le m.2) a b

end

theorem relations_mem (sat : Saturated Y u) (l : ‖ϱ‖ < 1) (i) : (fun q => relations k j u ϱ φ q.1 i q.2) ∈ fam _ Y u := by
  obtain q | i := i
  exacts [minor_mem (logs_fam sat l) j q.1.1 q.2, sub_mem (ring_le_fam sat (valueAt_mem (φ i))) (fam_coord (Sum.inr i))]

section
variable (sat : Saturated Y u) (ϱ₀ : 0 < ‖ϱ‖) (ϱ₁ : ‖ϱ‖ < 1) {I : MvPolynomial (Fin n × Fin n ⊕ α) Cl}
  (inv : ∀ y ∈ Y, ∀ δ ≤ 1, ∀ x ∈ thin (relations k j u ϱ φ y) δ, ‖1 - form (logs k (shrunk ϱ x)) j * valueAt u ϱ I (y, x)‖ ≤ 1 / 2)
include sat ϱ₀ ϱ₁ inv

theorem exists_back : ∃ ρ : _ → Leaf.Pt n, (∀ ε > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ y ∈ Y, ∀ x ∈ thin (relations k j u ϱ φ y) δ, ∀ p, ‖embed k u ϱ φ y (.inl p) (ρ x) - x (.inl p)‖ ≤ ε) ∧
    ∀ᶠ δ in 𝓝[>] 0, ∀ y ∈ Y, ∀ p, (fun x => zeta k p (ρ x) - shrunk ϱ x p) ∈ null (thin (relations k j u ϱ φ y) δ) (ring fun j x => x j) (relations k j u ϱ φ y) := by
  obtain ⟨ρ, H⟩ := exists_retract n k j
  obtain ⟨N, N₀, b⟩ := (regular.closed (ring_le_fam sat (valueAt_mem (J := J) (ϱ := ϱ) I))).1
  have good (y) (m : y ∈ Y) {δ} (l : δ ≤ 1) (x) (o : x ∈ thin (relations k j u ϱ φ y) δ) :
      (∀ p, ‖shrunk ϱ x p - 1‖ < 1) ∧ 1 / N ≤ ‖form (logs k (shrunk ϱ x)) j‖ ∧ ∀ q : Corner n, ‖minor j q.1.1 q.2 (logs k (shrunk ϱ x))‖ ≤ δ := by
    refine ⟨fun p => (shrunk_le o.1 p).trans_lt ϱ₁, ?_, fun q => o.2 (.inl q)⟩
    grw [div_le_iff₀ N₀, ← b (y, x) ⟨m, o.1⟩, ← norm_mul, norm_eq_of_near (y := 1) (x := _ * valueAt u ϱ I (y, x)) (by grw [norm_sub_rev, inv y m δ l x o]; norm_num), norm_one]
  refine ⟨fun x => ρ (shrunk ϱ x), fun ε p => ?_, ?_⟩
  · filter_upwards [H _ (one_div_pos.2 N₀) _ (mul_pos p ϱ₀), Ioc_mem_nhdsGT one_pos] with δ H l y m x o p
    grw [← embed_sub ϱ₀, norm_mul, (H _ _ (shrunk ϱ) (good y m l.2) p).1 x o, norm_inv, mul_inv_cancel_right₀ ϱ₀.ne']
  filter_upwards [H _ (one_div_pos.2 N₀) 1 one_pos, Ioc_mem_nhdsGT one_pos] with δ H l y m p
  have fibre {f} (h : f ∈ fam _ Y u) := closed.mono (Z := thin (relations k j u ϱ φ y) δ) (fam_fibre h m) (sep_subset _ _)
  refine (H _ _ (shrunk ϱ) (good y m l.2) p).2 _ _ _ (fun i => ?_) ?_ ?_ fun q => null.gen (w := relations k j u ϱ φ y) (Sum.inl q)
  · exact (fibre (relations_mem (k := k) (j := j) (φ := φ) sat ϱ₁ i) :)
  · exact (fibre (ring_le_fam sat (shrunk_mem (ϱ := ϱ) p)) :)
  · exact (closed.inv (fibre (form_mem (logs_fam (k := k) sat ϱ₁) j)) (fibre (ring_le_fam sat (valueAt_mem (ϱ := ϱ) I))) (inv y m δ l.2) :)

theorem exists_back' : ∃ ρ : _ → Leaf.Pt n, (∀ ε > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ y ∈ Y, ∀ x ∈ thin (relations k j u ϱ φ y) δ, ∀ i, ‖embed k u ϱ φ y i (ρ x) - x i‖ ≤ ε) ∧
    ∀ᶠ δ in 𝓝[>] 0, ∀ y ∈ Y, ∀ i, (fun x => embed k u ϱ φ y i (ρ x) - x i) ∈ null (thin (relations k j u ϱ φ y) δ) (ring fun j x => x j) (relations k j u ϱ φ y) := by
  obtain ⟨ρ, a, b⟩ := exists_back sat ϱ₀ ϱ₁ inv
  refine ⟨ρ, fun ε p => ?_, b.mono fun δ nul y m => ?_⟩
  · obtain ⟨η, unif, η₀, η₁⟩ := ((eventually_all.2 fun j => fam_unif sat (ring_le_fam sat (valueAt_mem (J := J) (ϱ := ϱ) (φ j))) p).and (Ioc_mem_nhdsGT (lt_min p one_pos))).exists
    rw [le_min_iff] at η₁
    filter_upwards [a η η₀, Ioc_mem_nhdsGT p] with δ near d y m x o
    rintro (p | i); · exact (near y m x o p).trans η₁.1
    have all : ∀ i, ‖Sum.elim (fun p => embed k u ϱ φ y (.inl p) (ρ x)) (fun j => x (.inr j)) i - x i‖ ≤ η := Sum.rec (near y m x o) (by simp [η₀.le])
    refine near_trans (y := valueAt u ϱ (φ i) (y, x)) ?_ ((o.2 (.inr i)).trans d.2)
    rw [embed, Sum.elim_inr, ← valueAt_embed (φ := φ) ϱ₀]
    exact (unif i y m _ (fun i => le_of_near ((all i).trans η₁.2) (o.1 i)) x o.1 all :)
  have fibre {f} (h : f ∈ fam _ Y u) := closed.mono (Z := thin (relations k j u ϱ φ y) δ) (fam_fibre h m) (sep_subset _ _)
  rintro (p | i); · exact null.congr (null.mul (nul y m p) (closed.const ϱ⁻¹)) fun x _ => embed_sub ϱ₀ y x _ p
  have := null.eval (w := relations k j u ϱ φ y) (fun i => (fibre (relations_mem (k := k) (j := j) (φ := φ) sat ϱ₁ i) :))
    (x := fun x => Sum.elim (shrunk ϱ x) (u · y)) (y := fun x => (coords n u k · (y, ρ x)))
    (by rintro (p | a); exacts [(fibre (ring_le_fam sat (shrunk_mem (ϱ := ϱ) p)) :), closed.const (u a y)])
    (by rintro (p | a); exacts [nul y m p, null.congr (zero_mem _) (by simp [coords])]) (φ i)
  exact null.congr (add_mem this (null.gen (Sum.inr i))) fun x _ => by simp [relations, embed, valueAt]

end

theorem nonempty_model (sat : Saturated Y u) (card : Fintype.card ι + 1 = 2 * n) (bdd : ∃ R < 1, ∀ y ∈ Y, ∀ z ∈ P y, ‖z.entry‖ ≤ R)
    (mem : ∀ i, Z i ∈ ring (coords n u k)) (ϱ₀ : 0 < ‖ϱ‖) (ϱ₁ : ‖ϱ‖ < 1) (φ : J → MvPolynomial (Fin n × Fin n ⊕ α) Cl) (I)
    (sub : ∀ y ∈ Y, ∀ z, (∀ p, ‖zeta k p z - 1‖ ≤ ‖ϱ‖) → (∀ j, ‖eval (coords n u k · (y, z)) (φ j)‖ ≤ 1) → (∀ i, ‖Z i (y, z)‖ ≤ 1) → z ∈ P y)
    (strict : ∀ y ∈ Y, ∀ z ∈ P y, (∀ p, ‖zeta k p z - 1‖ < ‖ϱ‖) ∧ (∀ j, ‖eval (coords n u k · (y, z)) (φ j)‖ < 1) ∧ ∀ i, ‖Z i (y, z)‖ ≤ 1)
    (smooth : ∀ y ∈ Y, ∀ t, (∀ p, ‖t p - 1‖ ≤ ‖ϱ‖) → (∀ j, ‖eval (Sum.elim t (u · y)) (φ j)‖ ≤ 1) → ‖1 - form (logs k t) j * eval (Sum.elim t (u · y)) I‖ ≤ 1 / 2) :
    Nonempty (Model Y u P Z k) := by
  obtain ⟨ρ, close, ideal⟩ := exists_back' (φ := φ) (k := k) (j := j) (I := I) sat ϱ₀ ϱ₁ fun y m δ l x o =>
    smooth y m _ (shrunk_le o.1) fun j => le_of_near (y := x (.inr j)) ((o.2 (.inr j)).trans l) (o.1 _)
  choose W hW using fun i => exists_of_mem_ring (mem i)
  have lt (y) (m : y ∈ Y) (x) (o : x ∈ P y) : ∀ i, ‖embed k u ϱ φ y i x‖ < 1 := by
    simpa [embed, div_lt_one ϱ₀] using (strict y m x o).imp_right And.left
  refine ⟨⟨_, _, fun i => valueAt u ϱ (W i), relations k j u ϱ φ, embed k u ϱ φ, ρ, ϱ, sat, bdd, ?_, fun _ => valueAt_mem _, relations_mem sat ϱ₁, ?_,
    fun p => ⟨.inl p, fun y x => congrFun (shrunk_embed ϱ₀ y x) p⟩, fun i y x => (valueAt_embed ϱ₀ _ y x).trans (hW i _), ?_,
    fun y m x => ⟨fun o => ⟨fun i => (lt y m x o i).le, (strict y m x o).2.2⟩, fun o =>
      sub y m x (fun p => by simpa [embed, div_le_one ϱ₀] using o.1 (.inl p)) (fun j => o.1 (.inr j)) o.2⟩, lt, close, ideal⟩⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    simp at card ⊢; nlinarith
  · rintro (p | i); swap; · exact eval_mem_alg (mem_ring (coords n u k)) (φ i)
    simp only [embed, Sum.elim_inl, div_eq_inv_mul]
    exact Subalgebra.smul_mem _ (sub_mem (mem_ring (coords n u k) (.inl p)) (one_mem _)) ϱ⁻¹
  · rintro y (q | i) x
    · simp only [relations, Sum.elim_inl, shrunk_embed ϱ₀, logs_zeta]; exact minor_eq_zero (L := .of x.log) x.minor ..
    · simp only [relations, Sum.elim_inr, valueAt_embed ϱ₀]; exact sub_self _

end SteinbergForms.Filling.Cells.Mass

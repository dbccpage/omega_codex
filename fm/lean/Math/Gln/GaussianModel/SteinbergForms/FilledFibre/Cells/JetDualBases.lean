import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.Mass.Main

noncomputable section
namespace SteinbergForms.Filling.Cells
open SteinbergRankThree.Half Filter Finset SteinbergForms.Leaf
open SteinbergForms.Local (add_le sub_le sum_le p_pos p_rpow_pos p_rpow_le one_lt_p)
open SteinbergRankThree.Datum (ℓ)
variable [SteinbergRankThree.Datum] {n m : ℕ} {α ι ν V : Type}

theorem exists_pivots [DecidableEq α] [AddCommGroup V] [Module Cl V] (𝕜 : Coef) (c : α → V →ₗ[Cl] Cl) (F : Finset α) (A : Submodule 𝕜.field V)
    (h : ∀ x, ∀ f ∈ A, c x f ∈ 𝕜) : ∃ J ⊆ F, ∃ a : α → V, (∀ x ∈ J, a x ∈ A ∧ (∀ y ∈ F, ‖c y (a x)‖ ≤ 1) ∧ ∀ y ∈ J, c y (a x) = if y = x then 1 else 0) ∧
      ∀ f ∈ A, ∀ y ∈ F, c y f = ∑ x ∈ J, c x f * c y (a x) := by
  induction F using Finset.strongInduction generalizing A with | H F I
  by_cases! z : ∀ f ∈ A, ∀ y ∈ F, c y f = 0
  · exact ⟨∅, empty_subset _, 0, by simp, z⟩
  obtain ⟨x, i, g, k, one, l⟩ : ∃ x ∈ F, ∃ g ∈ A, c x g = 1 ∧ ∀ y ∈ F, ‖c y g‖ ≤ 1 := by
    obtain ⟨f, m, y, j, z⟩ := z
    obtain ⟨x, i, l⟩ := F.exists_max_image (‖c · f‖) ⟨y, j⟩
    have p := (norm_pos_iff.2 z).trans_le (l y j)
    exact ⟨x, i, (c x f)⁻¹ • f, A.smul_mem (⟨_, h x f m⟩ : 𝕜.field)⁻¹ m, by simp [norm_pos_iff.1 p], fun y j => by simpa [inv_mul_le_one₀ p] using l y j⟩
  obtain ⟨J, s, a, H, E⟩ := I _ (erase_ssubset i) (A ⊓ (c x).ker.restrictScalars _) fun y f m => h y f m.1
  have N : x ∉ J := fun m => notMem_erase x F (s m)
  have O (y) (m : y ∈ J) : c x (a y) = 0 := (H y m).1.2
  have B (y) (m : y ∈ J) (w) (j : w ∈ F) : ‖c w (a y)‖ ≤ 1 := by by_cases e : w = x; exacts [by simp [e, O y m], (H y m).2.1 w (mem_erase.2 ⟨e, j⟩)]
  have U (v y) (m : y ∈ J) : Function.update a x v y = a y := Function.update_of_ne (ne_of_mem_of_not_mem m N) ..
  refine ⟨insert x J, insert_subset i (s.trans (erase_subset ..)), Function.update a x (g - ∑ y ∈ J, c y g • a y), ?_, fun f m w j => ?_⟩
  · simp +contextual only [forall_mem_insert, U, Function.update_self, map_sub, map_sum, map_smul, smul_eq_mul]
    refine ⟨⟨sub_mem k (sum_mem fun y m => A.smul_mem ⟨_, h y g k⟩ (H y m).1.1), fun w j => sub_le (l w j) (sum_le zero_le_one fun y m => ?_),
      by simp +contextual [O, one], fun w j => by simp +contextual [fun y m => (H y m).2.2 w j, j, ne_of_mem_of_not_mem j N]⟩,
      fun y m => ⟨(H y m).1.1, B y m, by simp [O y m, (ne_of_mem_of_not_mem m N).symm], (H y m).2.2⟩⟩
    grw [norm_mul, B y m w j, l y (mem_of_mem_erase (s m)), one_mul]
  simp +contextual only [sum_insert N, U, Function.update_self, map_sub, map_sum, map_smul, smul_eq_mul]
  by_cases e : w = x; · simp +contextual [e, O, one]
  have := E (f - c x f • g) ⟨sub_mem m (A.smul_mem ⟨_, h x f m⟩ k), by simp [one]⟩ w (mem_erase.2 ⟨e, j⟩)
  simp only [map_sub, map_smul, smul_eq_mul, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum] at this
  linear_combination this

variable [Fintype ι]

def ofStage (s : Leaf.Stage) (P : Set (Pt n)) : Subalgebra s.1.field (Pt n → Cl) where
  carrier := {f | s.Analytic P f}
  algebraMap_mem' c := .const c.2
  add_mem' := .add
  mul_mem' := .mul

structure Split (s : Leaf.Stage) (P : Set (Pt n)) (Z : ι → Pt n → Cl) (m : ℕ) where
  ν : Type
  [fintype : Fintype ν]
  β : ν → Pt n → Cl
  c : ν → (ι →₀ ℕ) → (Pt n → Cl) →ₗ[Cl] Cl
  C : ℝ → ℝ
  split : IsSplit P Z s.2 m β c C
  Z_mem (i) : Z i ∈ s.polys n
  β_mem (a) : β a ∈ s.polys n
  rational {f} : s.Analytic P f → ∀ a J, c a J f ∈ s.1
  fixes : s.Fixes (· ∈ P)

def depths (P : Set (Pt n)) (Z : ι → Pt n → Cl) (u : ι → ℝ) : Set (Pt n) := inner P (‖Z · ·‖) fun i => (ℓ : ℝ) ^ (-u i)

def Val (Y : Set (Pt n)) (t : ℝ) (f : Pt n → Cl) : Prop := ∀ z ∈ Y, ‖f z‖ ≤ (ℓ : ℝ) ^ (-t)

def wt (u : ι → ℝ) (J : ι →₀ ℕ) : ℝ := ∑ i, u i * J i

variable {s : Leaf.Stage} {P Y : Set (Pt n)} {Z : ι → Pt n → Cl} {u v : ι → ℝ} {f g : Pt n → Cl} {t t' κ : ℝ} {F F' : Finset (ι →₀ ℕ)}

theorem Val.mono (h : Val Y t f) (l : t' ≤ t := by linarith) : Val Y t' f := fun z m => (h z m).trans (by simpa)
theorem Val.sub (h : Val Y t f) (k : Val Y t g) : Val Y t (f - g) := fun z m => sub_le (h z m) (k z m)

theorem power_rpow (u : ι → ℝ) (J) : power (fun i => (ℓ : ℝ) ^ (-u i)) J = (ℓ : ℝ) ^ (-wt u J) := by
  simp only [power, wt, ← sum_neg_distrib, Real.rpow_sum_of_pos p_pos, ← neg_mul, Real.rpow_mul_natCast p_pos.le]

theorem power_le {z} (m : z ∈ depths P Z u) (J) : power (‖Z · z‖) J ≤ (ℓ : ℝ) ^ (-wt u J) := by rw [← power_rpow, power, power]; gcongr; exact m.2 _

theorem exists_cauchy (C : ℝ → ℝ) (p : 0 ≤ u) : ∀ᶠ κ in atTop, ∀ {ν : Type} [Fintype ν] {P : Set (Pt n)} {Z k m} {β : ν → _} {c f t}, IsSplit P Z k m β c C →
    f ∈ ofLevel k P → Val (depths P Z u) t f → ∀ a J, ‖c a J f‖ ≤ (ℓ : ℝ) ^ (wt u J + κ - t) := by
  obtain ⟨K, k⟩ := (eventually_all.2 fun i => eventually_ge_atTop (u i)).exists
  filter_upwards [Local.exists_le_rpow (C ((ℓ : ℝ) ^ (-K)))] with κ l ν _ P Z j m β c f t X a h b J
  have := X.le a (p_rpow_pos (-K))
    (fun i => ⟨by simpa using k i, Real.rpow_le_one_of_one_le_of_nonpos one_lt_p.le (neg_nonpos.2 (p i))⟩) (p_rpow_pos _).le h b J
  replace l := l (t - κ)
  rw [sub_add_cancel] at l
  grw [l, power_rpow, ← le_div_iff₀ (p_rpow_pos _), ← Real.rpow_sub p_pos] at this
  exact this.trans (p_rpow_le.2 (by linarith))

namespace Split
attribute [instance] fintype
variable (X : Split s P Z m)

abbrev JetIndex₂ := X.ν × (ι →₀ ℕ)
def mon (x : X.JetIndex₂) : Pt n → Cl := power Z x.2 * X.β x.1

def trunc (F : Finset (ι →₀ ℕ)) : Module.End Cl (Pt n → Cl) := ∑ x ∈ univ ×ˢ F, (X.c x.1 x.2).smulRight (X.mon x)

theorem trunc_apply (F f) : X.trunc F f = ∑ x ∈ univ ×ˢ F, X.c x.1 x.2 f • X.mon x := by simp [trunc]
theorem mon_mem (x) : X.mon x ∈ s.polys n := mul_mem (prod_mem fun i _ => pow_mem (X.Z_mem i) _) (X.β_mem _)
theorem norm_mon (x z) : ‖X.mon x z‖ = power (‖Z · z‖) x.2 * ‖X.β x.1 z‖ := by simp [mon, power]

theorem trunc_mem (h : s.Analytic P f) (F) : X.trunc F f ∈ s.polys n :=
  X.trunc_apply F f ▸ sum_mem fun x _ => (s.polys n).smul_mem (X.mon_mem x) ⟨_, X.rational h ..⟩

theorem c_trunc [NeZero n] (l : IsLowerSet (F : Set (ι →₀ ℕ))) (h : s.Analytic P f) (a) {J} (i : J ∈ F) : X.c a J (X.trunc F f) = X.c a J f := by
  rw [trunc_apply, sum_product]; exact (X.split.jets l).1 f (mem_ofLevel.2 ⟨_, h⟩) a J i

theorem trunc_congr (h : ∀ a, ∀ J ∈ F, X.c a J f = X.c a J g) : X.trunc F f = X.trunc F g := by
  simp +contextual [trunc_apply, sum_product, h]

def Cauchy (u : ι → ℝ) (κ : ℝ) : Prop := ∀ ⦃f t⦄, s.Analytic P f → Val (depths P Z u) t f → ∀ a J, ‖X.c a J f‖ ≤ (ℓ : ℝ) ^ (wt u J + κ - t)

theorem eventually_cauchy (p : 0 ≤ u) : ∀ᶠ κ in atTop, X.Cauchy u κ := (exists_cauchy X.C p).mono fun _ h _ _ a => h X.split (mem_ofLevel.2 ⟨_, a⟩)

variable {X}

theorem Cauchy.sub_trunc (c : X.Cauchy u κ) (p : 0 ≤ κ) (a : s.Analytic P f) (h : Val (depths P Z u) t f) (F) : Val (depths P Z u) (t - κ) (f - X.trunc F f) :=
  h.mono.sub fun z i => by
    rw [trunc_apply, Finset.sum_apply]; refine sum_le (p_rpow_pos _).le fun x _ => ?_
    grw [Pi.smul_apply, _root_.norm_smul, c a h, norm_mon, power_le i, X.split.β_le _ z i.1, mul_one, ← Real.rpow_add p_pos]; exact p_rpow_le.2 (by linarith)

theorem Cauchy.term (c : X.Cauchy u κ) (a : s.Analytic P f) (h : Val (depths P Z u) t f) {z} (i : z ∈ depths P Z v) (b) {J}
    (l : t' + κ ≤ t + wt v J - wt u J) : ‖X.c b J f‖ * power (‖Z · z‖) J ≤ (ℓ : ℝ) ^ (-t') := by
  grw [power_le i, c a h, ← Real.rpow_add p_pos]; exact p_rpow_le.2 (by linarith)

theorem val_rest (a : s.Analytic P f) (h : ∀ z ∈ depths P Z v, ∀ b, ∀ J ∉ F, ‖X.c b J f‖ * power (‖Z · z‖) J ≤ (ℓ : ℝ) ^ (-t)) :
    Val (depths P Z v) t (f - X.trunc F f) := fun z i => by
  simpa [trunc_apply, sum_product, mon, power] using X.split.rest F (mem_ofLevel.2 ⟨_, a⟩) (p_rpow_pos _).le z i.1 (h z i)

variable (X)

theorem card_eq {J : Finset α} (q : α → (Pt n → Cl) →ₗ[Cl] Cl) (e : α → Pt n → Cl) (h : ∀ x ∈ J, q x (X.trunc F (e x)) = 1)
    (k : ∀ f, s.Analytic P f → ∀ a, ∀ I ∈ F, X.c a I f = X.c a I (∑ x ∈ J, q x f • e x)) : #J = m * #F := by
  have : ∑ y ∈ univ ×ˢ F, X.c y.1 y.2 (X.mon y) = (m * #F : ℕ) := by
    simp [mon, X.split.shift (mem_ofLevel.2 ⟨_, .of_polys (X.β_mem _)⟩), sum_product_right, X.split.trace, mul_comm (m : Cl)]
  rw [← Nat.cast_inj (R := Cl), ← this, cast_card, ← sum_congr rfl h, sum_congr rfl fun y i => k _ (.of_polys (X.mon_mem y)) y.1 y.2 (mem_product.1 i).2]
  simp only [trunc_apply, map_sum, map_smul, smul_eq_mul, mul_comm (q _ _)]; exact sum_comm

open Classical in
def test (d : (ι →₀ ℕ) → Cl) (F' : Finset (ι →₀ ℕ)) (x : X.JetIndex₂) : (Pt n → Cl) →ₗ[Cl] Cl :=
  d x.2 • X.c x.1 x.2 ∘ₗ if x.2 ∈ F' then 1 else 1 - X.trunc F'

open Classical in
structure Basis (d : (ι →₀ ℕ) → Cl) (F F' : Finset (ι →₀ ℕ)) where
  all : Finset X.JetIndex₂
  e : X.JetIndex₂ → Pt n → Cl
  mem : ∀ x ∈ all, x.2 ∈ F ∧ e x ∈ s.polys n
  card_all : #all = m * #F
  card_low : #{x ∈ all | x.2 ∈ F'} = m * #F'
  dual : ∀ x ∈ all, ∀ y ∈ all, X.test d F' x (e y) = if x = y then 1 else 0
  sum_eq {f : Pt n → Cl} : s.Analytic P f → ∑ x ∈ all, X.test d F' x f • e x = X.trunc F' f + X.trunc F (f - X.trunc F' f)
  le : ∀ x ∈ all, ∀ z, ∀ B ≥ 0, (∀ y : X.JetIndex₂, y.2 ∈ F → (x.2 ∈ F' → y.2 ∈ F') → ‖X.mon y z‖ ≤ ‖d y.2‖ * B) → ‖e x z‖ ≤ B

theorem nonempty_basis [NeZero n] {d : (ι →₀ ℕ) → Cl} (r : ∀ J, d J ∈ s.1) (z : ∀ J, d J ≠ 0) (l : IsLowerSet (F : Set (ι →₀ ℕ)))
    (l' : IsLowerSet (F' : Set (ι →₀ ℕ))) (o : F' ⊆ F) : Nonempty (X.Basis d F F') := by
  classical
  have key {F : Finset (ι →₀ ℕ)} (l : IsLowerSet (F : Set (ι →₀ ℕ))) (A : Submodule s.1.field (Pt n → Cl)) (h : ∀ f ∈ A, s.Analytic P f) :
      ∃ (J : Finset X.JetIndex₂) (a : X.JetIndex₂ → _), (∀ x ∈ J, x.2 ∈ F ∧ a x ∈ A) ∧ (∀ x ∈ J, ∀ y ∈ J, d y.2 * X.c y.1 y.2 (a x) = if y = x then 1 else 0) ∧
      (∀ f ∈ A, ∑ x ∈ J, (d x.2 * X.c x.1 x.2 f) • X.trunc F (a x) = X.trunc F f) ∧
      ∀ x ∈ J, ∀ z, ∀ B ≥ 0, (∀ y : X.JetIndex₂, y.2 ∈ F → ‖X.mon y z‖ ≤ ‖d y.2‖ * B) → ‖X.trunc F (a x) z‖ ≤ B := by
    obtain ⟨J, i, a, H, E⟩ := exists_pivots s.1 (fun x : X.JetIndex₂ => d x.2 • X.c x.1 x.2) (univ ×ˢ F) A fun x f m => mul_mem (r _) (X.rational (h f m) ..)
    simp only [LinearMap.smul_apply, smul_eq_mul, mem_product, mem_univ, true_and] at H E
    refine ⟨J, a, fun x m => ⟨(mem_product.1 (i m)).2, (H x m).1⟩, fun x m => (H x m).2.2, fun f m => ?_, fun x m w B p k => ?_⟩
    · simp only [← map_smul, ← map_sum]
      exact X.trunc_congr fun b I j => mul_left_cancel₀ (z I) (by rw [E f m (b, I) j]; simp [mul_sum, mul_left_comm (d I)])
    rw [trunc_apply, Finset.sum_apply]; refine sum_le p fun y j => ?_
    grw [Pi.smul_apply, _root_.norm_smul, k y (mem_product.1 j).2, mul_left_comm, ← mul_assoc, ← norm_mul, (H x m).2.1 y (mem_product.1 j).2, one_mul]
  obtain ⟨I, a, A, Ad, As, Al⟩ := key l' (ofStage s P).toSubmodule fun _ => id
  obtain ⟨J, b, B, Bd, Bs, Bl⟩ := key l ((ofStage s P).toSubmodule ⊓ (X.trunc F').ker.restrictScalars _) fun _ => And.left
  have idem {f} (h : s.Analytic P f) : X.trunc F' (X.trunc F' f) = X.trunc F' f := X.trunc_congr fun _ _ => X.c_trunc l' h _
  have low {f} (h : s.Analytic P f) : X.trunc F' (X.trunc F f) = X.trunc F' f := X.trunc_congr fun _ _ m => X.c_trunc l h _ (o m)
  have B₀ (x) (m : x ∈ J) : X.trunc F' (b x) = 0 := (B x m).2.2
  have B₁ (x) (m : x ∈ J) (c K) (k : K ∈ F') : X.c c K (b x) = 0 := by rw [← X.c_trunc l' (B x m).2.1 c k, B₀ x m, map_zero]
  have N (x) (m : x ∈ J) : x.2 ∉ F' := fun k => by simpa [B₁ x m _ _ k] using Bd x m x m
  have M (x) (m : x ∈ I) := (A x m).1
  let e (x : X.JetIndex₂) := if x.2 ∈ F' then X.trunc F' (a x) else X.trunc F (b x)
  have mem : ∀ x ∈ I ∪ J, x.2 ∈ F ∧ e x ∈ s.polys n := forall_mem_union.2
    ⟨fun x m => ⟨o (M x m), by simpa [e, M x m] using X.trunc_mem (A x m).2 _⟩, fun x m => ⟨(B x m).1, by simpa [e, N x m] using X.trunc_mem (B x m).2.1 _⟩⟩
  have dual (x) (i : x ∈ I ∪ J) (y) (j : y ∈ I ∪ J) : X.test d F' x (e y) = if x = y then 1 else 0 := by
    rcases mem_union.1 i with i | i <;> rcases mem_union.1 j with j | j
    · simpa [test, e, M _ i, M _ j, X.c_trunc l' (A y j).2] using Ad y j x i
    · simp [test, e, M _ i, N _ j, X.c_trunc l (B y j).2.1 _ (o (M _ i)), B₁ y j, show x ≠ y by grind]
    · simp [test, e, N _ i, M _ j, idem (A y j).2, show x ≠ y by grind]
    · simpa [test, e, N _ i, N _ j, low (B y j).2.1, B₀ y j, X.c_trunc l (B y j).2.1 _ (B x i).1] using Bd y j x i
  have S {f} (h : s.Analytic P f) : ∑ x ∈ I ∪ J, X.test d F' x f • e x = X.trunc F' f + X.trunc F (f - X.trunc F' f) := by
    rw [sum_union (disjoint_left.2 fun x i j => N x j (M x i))]; congr 1
    · exact (sum_congr rfl fun x m => by simp [test, e, M x m]).trans (As f h)
    · exact (sum_congr rfl fun x m => by simp [test, e, N x m]).trans (Bs (f - X.trunc F' f) ⟨h.sub (.of_polys (X.trunc_mem h _)), by simp [idem h]⟩)
  refine ⟨I ∪ J, e, mem, X.card_eq (X.test d F') e (fun x m => ?_) fun f h c K k => ?_, ?_, by convert dual, S, forall_mem_union.2
    ⟨fun x m z B p k => by simpa [e, M x m] using Al x m z B p fun y j => k y (o j) fun _ => j,
      fun x m z B p k => by simpa [e, N x m] using Bl x m z B p fun y j => k y j (by simp [N x m])⟩⟩
  · have h : s.Analytic P _ := .of_polys (mem x m).2
    have := dual x m x m
    by_cases i : x.2 ∈ F' <;> simpa [test, i, low h, X.c_trunc l h _ (mem x m).1] using this
  · rw [S h, map_add, X.c_trunc l (h.sub (.of_polys (X.trunc_mem h _))) _ k]; simp
  convert X.card_eq (F := F') (J := I) (fun x => d x.2 • X.c x.1 x.2) (X.trunc F' <| a ·) (fun x m => ?_) fun f h c K k => ?_ using 2
  · ext x; have := M x; have := N x; simp only [mem_filter, mem_union]; tauto
  · simpa [idem (A x m).2, X.c_trunc l' (A x m).2 _ (M x m)] using Ad x m x m
  · exact (X.c_trunc l' h c k).symm.trans (congrArg _ (As f h).symm)

end Split
end SteinbergForms.Filling.Cells

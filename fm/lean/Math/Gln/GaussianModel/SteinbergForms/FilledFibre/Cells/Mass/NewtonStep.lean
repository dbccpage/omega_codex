import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.Mass.PerturbedDualBases

noncomputable section
namespace SteinbergForms.Filling.Cells.Mass
open SteinbergRankThree.Half Set MvPolynomial SteinbergForms.Local
open Filter hiding map
open SteinbergForms.Leaf (toC norm_toC)
open SteinbergRankThree.Datum (ℓ)

variable [SteinbergRankThree.Datum] {μ κ ν ν' : Type} [Fintype κ] [Fintype ν] [Fintype ν'] {U : Set (μ → Cl)} {e : κ → (μ → Cl) → Cl} {B K L N η δ : ℝ}
  {f g : MvPolynomial μ Cl} {q : ν → MvPolynomial μ Cl →ₗ[Cl] Cl} {β : ν → MvPolynomial μ Cl} {q' : ν' → MvPolynomial μ Cl →ₗ[Cl] Cl} {β' : ν' → MvPolynomial μ Cl}

variable (U e B f) in
def Low : Prop := ∃ G : κ → MvPolynomial μ Cl, ∀ x ∈ U, ‖eval x f - ∑ j, e j x * eval x (G j)‖ ≤ B

theorem Low.mono (h : Low U e B f) (l : B ≤ N) : Low U e N f := h.imp fun _ k x m => (k x m).trans l

theorem Small.low (h : Small U B f) : Low U e B f := ⟨0, fun x m => by simpa using h x m⟩

theorem Small.sub (h : Small U B f) (k : Small U B g) : Small U B (f - g) := fun x m => map_sub (eval x) f g ▸ sub_le (h x m) (k x m)

theorem Low.add : Low U e B f → Low U e B g → Low U e B (f + g)
  | ⟨F, h⟩, ⟨G, k⟩ => ⟨F + G, fun x m => by simpa [mul_add, Finset.sum_add_distrib, add_sub_add_comm] using add_le (h x m) (k x m)⟩

variable (q β) in
def rebuild : Module.End Cl (MvPolynomial μ Cl) := ∑ i, (q i).smulRight (β i)

theorem rebuild_apply : rebuild q β f = ∑ i, q i f • β i := by simp [rebuild]

theorem small_rebuild (p : 0 ≤ B) (h : ∀ i, ‖q i f‖ ≤ B) (k : ∀ i, Small U 1 (β i)) : Small U B (rebuild q β f) := fun x m => by
  rw [rebuild_apply, map_sum]; exact sum_le p fun i => by grw [smul_eval, norm_mul, h, k i x m, mul_one]

structure Reads (U : Set (μ → Cl)) (e : κ → (μ → Cl) → Cl) (K η : ℝ) (q : ν → MvPolynomial μ Cl →ₗ[Cl] Cl) (β : ν → MvPolynomial μ Cl) : Prop where
  int (i) : Small (cube μ) 1 (β i)
  le : ∀ {f N B}, Small (cube μ) N f → Low U e B f → N * η ≤ B → ∀ i, ‖q i f‖ ≤ K * B
  dual : ∀ {f N}, Small (cube μ) N f → Low (cube μ) e (K * (N * η)) (f - rebuild q β f)

theorem IsDual.reads {E} (h : IsDual U E K η q β) (sub : U ⊆ cube μ) (K₁ : 1 ≤ K) (p : 0 < η) (l : η ≤ 1)
    (near : ∀ j, ∀ x ∈ cube μ, ‖eval x (E j) - e j x‖ ≤ η) (H : ∀ δ > 0, ∃ η ∈ Ioc 0 δ, ∃ (ν : Type) (_ : Fintype ν) (E : κ → _) (q : ν → _) (β : ν → _),
      IsDual U E K η q β ∧ ∀ j, ∀ x ∈ cube μ, ‖eval x (E j) - e j x‖ ≤ η) : Reads U e (K * K) η q β := by
  have K₀ := one_pos.trans_le K₁
  refine ⟨h.int, fun {f N A} s low o i => ?_, fun {f N} s => ?_⟩ <;> have N₀ := s.nonneg
  · refine (div_le_iff₀' (by positivity)).1 (le_of_forall_gt_imp_ge_of_dense fun B lt => (div_le_iff₀' (by positivity)).2 ?_)
    have B₀ : 0 < B := lt_of_le_of_lt (le_trans (by positivity) o) lt
    replace o := o.trans lt.le
    obtain ⟨G, low⟩ := low.mono lt.le
    obtain ⟨L, L₁, fL, gL, EL⟩ := ((eventually_ge_atTop 1).and ((eventually_small f).and ((eventually_all.2 (eventually_small <| G ·)).and
      (eventually_all.2 (eventually_small <| E ·))))).exists
    obtain ⟨δ, ⟨δ₀, δ₁⟩, ν', _, E', q', β', h', near'⟩ := H (min η (B / (L * L))) (by positivity)
    rw [le_min_iff, le_div_iff₀' (by positivity)] at δ₁
    have EE (j x) (m : x ∈ cube μ) : ‖eval x (E' j) - eval x (E j)‖ ≤ η := by simpa using sub_le ((near' j x m).trans δ₁.1) (near j x m)
    have LB : L * δ ≤ B := le_trans (by gcongr; nlinarith) δ₁.2
    have Q (a) : ‖q' a f‖ ≤ K * B := by
      refine le_of_near (y := q' a (∑ j, E' j * G j)) ?_ (by rw [map_sum]; exact sum_le (by positivity) fun j => by grw [h'.kill (gL j), LB])
      rw [← map_sub]
      refine h'.le (fun x m => ?_) (fun x m => ?_) δ₁.2 a <;> simp only [map_sub, map_sum, map_mul]
      · exact sub_le ((fL x m).trans (by nlinarith)) (sum_le (by positivity) fun j => norm_mul_le_of_le (le_of_near (by grw [EE j x m, l, L₁]) (EL j x m)) (gL j x m))
      refine le_of_near' ?_ (low x m)
      rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
      exact sum_le B₀.le fun j => by grw [← sub_mul, norm_mul, near' j x (sub m), gL j x (sub m), mul_comm, LB]
    obtain ⟨G, a, b⟩ := h'.dual s
    have big {g} (k : Small (cube μ) (K * B) g) : ‖q i g‖ ≤ K * (K * B) := h.le k (fun x m => k x (sub m)) (mul_le_of_le_one_right (by positivity) l) i
    have := big (b.mono (by grw [δ₁.1, o]))
    simp only [map_sub, map_sum, map_smul] at this
    rw [mul_assoc]
    refine le_of_near (le_of_near this (sum_le (by positivity) fun j => ?_)) (sum_le (by positivity) fun a => ?_)
    · refine le_of_near (y := q i (E j * G j)) ?_ (by grw [h.kill (a j), mul_assoc, o])
      rw [← map_sub, ← sub_mul]
      exact big fun x m => by grw [map_mul, map_sub, norm_mul, EE j x m, a j x m, ← o]; linarith
    · grw [norm_smul, Q, h.le (h'.int a) (fun x m => h'.int a x (sub m)) (by simpa)]; linarith
  · obtain ⟨G, a, b⟩ := h.dual s
    rw [rebuild_apply]
    refine Low.mono (B := K * (N * η)) ⟨G, fun x m => near_trans (map_sub (eval x) .. ▸ b x m) ?_⟩ (by gcongr; nlinarith)
    rw [map_sum, ← Finset.sum_sub_distrib]
    exact sum_le (by positivity) fun j => by grw [map_mul, ← sub_mul, norm_mul, near j x m, a j x m]; linarith

theorem Reads.small (h : Reads U e K η q β) (K₀ : 0 ≤ K) (p : 0 ≤ η) (s : Small (cube μ) N f) (o : Low U e B f) (l : N * η ≤ B) :
    Small (cube μ) (K * B) (rebuild q β f) := small_rebuild (mul_nonneg K₀ ((mul_nonneg s.nonneg p).trans l)) (h.le s o l) h.int

structure Approx (e : κ → (μ → Cl) → Cl) (K δ : ℝ) (q : ν → MvPolynomial μ Cl →ₗ[Cl] Cl) (β : ν → MvPolynomial μ Cl) : Prop where
  int (i) : Small (cube μ) 1 (β i)
  bound : ∀ {f N}, Small (cube μ) N f → ∀ i, ‖q i f‖ ≤ K * N
  le : ∀ {f N B}, Small (cube μ) N f → Low (cube μ) e B f → N * δ ≤ B → ∀ i, ‖q i f‖ ≤ K * (K * B)
  dual : ∀ {f N}, Small (cube μ) N f → Low (cube μ) e (N * δ) (f - rebuild q β f)

theorem Reads.approx (h : Reads (cube μ) e K η q β) (K₁ : 1 ≤ K) (p : 0 ≤ η) (l : K * η ≤ δ) (o : δ ≤ 1) : Approx e K δ q β where
  int := h.int
  bound s := h.le s s.low (mul_le_of_le_one_right s.nonneg (by nlinarith))
  le {f N B} s a b i := by
    have N₀ := s.nonneg
    replace b : N * η ≤ B := le_trans (by gcongr; nlinarith) b
    exact (h.le s a b i).trans (by gcongr; nlinarith [mul_nonneg N₀ p])
  dual s := (h.dual s).mono (by nlinarith [s.nonneg])

theorem Approx.rest (h : Approx e K δ q β) (R : Reads U e L η q' β') (L₁ : 1 ≤ L) (p : 0 ≤ η) (l : η ≤ δ) (o : δ ≤ 1) (sub : U ⊆ cube μ)
    (s : Small (cube μ) N f) (i) : ‖q i f - q i (rebuild q' β' f)‖ ≤ K * (K * (L * (N * δ))) := by
  have N₀ := s.nonneg
  rw [← map_sub]
  exact h.le ((s.mono (by nlinarith)).sub (R.small (by linarith) p s (Small.low fun x m => s x (sub m)) (by nlinarith))) ((R.dual s).mono (by gcongr))
    (mul_assoc ..).le i

theorem Approx.le' (h : Approx e K δ q β) (R : Reads U e L η q' β') (K₁ : 1 ≤ K) (L₁ : 1 ≤ L) (p : 0 ≤ η) (l : η ≤ δ) (o : δ ≤ 1) (sub : U ⊆ cube μ)
    (s : Small (cube μ) N f) (a : Low U e B f) (b : N * δ ≤ B) (i) : ‖q i f‖ ≤ K * (K * (L * B)) := by
  have N₀ := s.nonneg
  have t := R.small (by linarith) p s a (by grw [l, b])
  exact le_of_near (by grw [h.rest R L₁ p l o sub s, b]) (h.bound (t.mono (le_mul_of_one_le_left t.nonneg K₁)) i)

variable (q β q' β') in
def newton (i : ν) : MvPolynomial μ Cl →ₗ[Cl] Cl := q i ∘ₗ rebuild q' β' ∘ₗ (.id + (.id - rebuild q β ∘ₗ rebuild q' β'))

theorem Approx.step (h : Approx e K δ q β) (R : Reads (cube μ) e K η q' β') (K₁ : 1 ≤ K) (p : 0 ≤ η) (δ₀ : 0 < δ) (o : K * K * δ ≤ 1 / 2)
    (l : K * K * η ≤ δ * δ * (δ / 2)) : Approx e K (δ / 2) (newton q β q' β') β ∧
      ∀ {f N}, Small (cube μ) N f → ∀ i, ‖newton q β q' β' i f - q i f‖ ≤ K * (K * (K * (N * δ))) := by
  have K₀ := one_pos.trans_le K₁
  have KK : 1 ≤ K * K := by nlinarith
  have δ₁ : δ ≤ 1 := by nlinarith
  have ηδ : η ≤ δ * δ * (δ / 2) := (le_mul_of_one_le_left p KK).trans l
  let T (f) := f - rebuild q β (rebuild q' β' f)
  have E (i f) : newton q β q' β' i f = q i (rebuild q' β' f) + q i (rebuild q' β' (T f)) := by simp [newton, T]
  have one {f N B} (s : Small (cube μ) N f) (a : Low (cube μ) e B f) (b : N * η ≤ B * δ) :
      Small (cube μ) (K * B) (rebuild q' β' f) ∧ Low (cube μ) e (K * B * δ) (T f) := by
    have B₀ := nonneg_of_mul_nonneg_left ((mul_nonneg s.nonneg p).trans b) δ₀
    have t := R.small K₀.le p s a (b.trans (mul_le_of_le_one_right B₀ δ₁))
    exact ⟨t, by simpa using ((R.dual s).mono (by grw [b, mul_assoc])).add (h.dual t)⟩
  have η₁ : η ≤ δ := ηδ.trans (by nlinarith [(mul_le_of_le_one_left δ₀.le δ₁).trans δ₁])
  have two {f N B} (s : Small (cube μ) N f) (a : Low (cube μ) e B f) (b : N * (δ / 2) ≤ B) : Small (cube μ) (K * B) (rebuild q' β' f) ∧
      Small (cube μ) (K * (K * B * δ)) (rebuild q' β' (T f)) ∧ Low (cube μ) e (K * (K * B * δ) * δ) (T (T f)) := by
    have N₀ := s.nonneg
    have k := one s a (by grw [← b, ηδ, mul_le_of_le_one_left δ₀.le δ₁]; linarith)
    refine ⟨k.1, one ((s.mono (by nlinarith)).sub (small_rebuild (by positivity) (h.bound (R.small K₀.le p s s.low (mul_le_of_le_one_right N₀ (η₁.trans δ₁)))) h.int)) k.2 ?_⟩
    rw [show K * (K * N) * η = N * (K * K * η) by ring]
    grw [l, ← b, ← K₁]; linarith
  have diff {f N} (s : Small (cube μ) N f) (i) : ‖newton q β q' β' i f - q i f‖ ≤ K * (K * (K * (N * δ))) := by
    rw [E, add_sub_right_comm]
    exact add_le (norm_sub_rev (q i f) _ ▸ h.rest R K₁ p η₁ δ₁ le_rfl s i) ((h.bound (two s s.low (by nlinarith [s.nonneg])).2.1 i).trans (by linarith))
  refine ⟨⟨h.int, fun s i => le_of_near ((diff s i).trans (by nlinarith [mul_nonneg K₀.le s.nonneg])) (h.bound s i), fun s a b i => ?_, fun {f N} s => ?_⟩, diff⟩
  · obtain ⟨x, y, -⟩ := two s a b
    exact E .. ▸ add_le (h.bound x i) (h.bound (y.mono (by nlinarith [x.nonneg, show K * δ ≤ 1 by nlinarith [mul_pos K₀ δ₀]])) i)
  · have N₀ := s.nonneg
    convert (two s s.low (by nlinarith)).2.2.mono (N := N * (δ / 2)) (by nlinarith [mul_nonneg N₀ δ₀.le]) using 1
    rw [rebuild_apply]
    simp only [E, add_smul, Finset.sum_add_distrib, ← rebuild_apply, ← sub_sub, T]

end SteinbergForms.Filling.Cells.Mass

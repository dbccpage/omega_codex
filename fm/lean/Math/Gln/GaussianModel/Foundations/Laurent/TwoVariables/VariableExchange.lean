import Gln.GaussianModel.Foundations.Laurent.TwoVariables.Evaluation

noncomputable section
namespace GaussianFoundations.Laurent.Ser
open Set Function Filter Topology

variable {F F' : Type} [OpField F] [OpField F'] {φ : F →ₒ F'} {s u : Scalar (Ser F')} {X Y : Ser (Ser F)} {Z : Ser F} {x : F} {a b : ℝ} {i j : ℤ} {g : Sym}
  {γ : Type*} [MulAction Sym γ] {z : γ}

theorem eq_of_monomials (f : Ser F → Ser F') (ψ : Ser F →ₒ Ser F') [q : Adic ψ] {r : ℝ} (p : 0 < r) (v : ∀ a, ∀ Z ∈ Val a, f Z ∈ Val (r * a))
    (e : ∀ (n : ℤ) x, f (t F ^ n • C x) = ψ (t F ^ n • C x)) (h : Z ∈ series F) (add : ∀ X Y, f (X + Y) = f X + f Y := by simp) : f Z = ψ Z :=
  eq_of_val fun c => by
    obtain ⟨m, h⟩ := exists_val h
    obtain ⟨b, k⟩ := q.small c
    obtain ⟨n, l⟩ := exists_int_ge (max b (c / r))
    rw [max_le_iff, div_le_iff₀' p] at l
    have w := Val.sub_sum h n
    change Z ∈ (Val c).comap (AddMonoidHom.mk' f add - (ψ : Ser F →+ Ser F'))
    exact sub_add_cancel Z _ ▸ add_mem (sub_mem (H := Val c) (Val.mono (v _ _ w) l.2) (k _ (Val.mono w l.1))) (sum_mem fun i _ => by simp [e])

@[simp] theorem eval_C (p : 0 < ord s) (h : Z ∈ series F) : eval φ s u (C Z) = subst s (map φ Z) :=
  eq_of_monomials (fun Z => eval φ s u (C Z)) ((subst s).comp (map φ)) (Eval.depth_pos s) (fun _ _ v => by simpa using eval_mem_val (Val₂.C v))
    (fun n x => by simpa [monomial₂, p] using eval_monomial₂ (φ := φ) (s := s) (u := u) (i := n) (j := 0) (x := x)) h

@[simp] theorem eval_map_C (q : 0 < ord u) (h : Z ∈ series F) : eval φ s u (map C Z) = subst u (map φ Z) :=
  eq_of_monomials (fun Z => eval φ s u (map C Z)) ((subst u).comp (map φ)) (Eval.depth_pos u) (fun _ _ v => by simpa using eval_mem_val (Val₂.map_C v))
    (fun n x => by simpa [monomial₂, q] using eval_monomial₂ (φ := φ) (s := s) (u := u) (i := 0) (j := n) (x := x)) h

@[simp] theorem eval_mulVar (p : 0 < ord s) (q : 0 < ord u) (h : Z ∈ series F) : eval φ s u (mulVar Z) = subst (s * u) (map φ Z) :=
  have o : 0 < ord (s * u) := by rw [ord_mul (ne_zero_of_ord p) (ne_zero_of_ord q)]; omega
  eq_of_monomials (fun Z => eval φ s u (mulVar Z)) ((subst (s * u)).comp (map φ)) (add_pos (Eval.depth_pos s) (Eval.depth_pos u))
    (fun _ _ v => add_mul (R := ℝ) .. ▸ eval_mem_val (Val₂.mulVar v))
    (fun n x => by simpa [monomial₂_eq, p, q, o, mul_zpow] using eval_monomial₂ (φ := φ) (s := s) (u := u) (i := n) (j := n) (x := x)) h

theorem eval_zero_right (p : 0 < ord s) (h : X ∈ plane F) : eval φ s 0 X = subst s (map φ (coeff 0 X)) := by
  rw [← eval_C (u := 0) p (plane_coeff h), eval_eq_adicSum h, eval_eq_adicSum (C_mem_plane (plane_coeff h))]
  congr 1; ext1 k; by_cases z : k.2 = 0 <;> simp [z, zero_zpow]

namespace Swap

variable (F) in
theorem exists_flip : ∃ f : Ser (Ser F) →+ Ser (Ser F), ∀ X ∈ plane F, f X ∈ plane F ∧ ∀ i j, coeff i (coeff j (f X)) = coeff j (coeff i X) := by
  have (X) (h : X ∈ plane F) : ∃ Y ∈ plane F, ∀ i j, coeff i (coeff j Y) = coeff j (coeff i X) :=
    (exists_coeff₂_eq fun _ _ l => Val₂.coeff_eq_zero h.choose_spec l.symm).imp fun _ => .imp_left Val₂.plane
  choose! f p e using this
  obtain ⟨g, k⟩ := exists_additive_plane f fun X h Y k => ext₂ (p _ (add_mem h k)) (add_mem (p _ h) (p _ k)) (by simp [e, h, k, add_mem])
  exact ⟨g, fun X h => k X h ▸ ⟨p X h, e X h⟩⟩

def flip : Ser (Ser F) →+ Ser (Ser F) := (exists_flip F).choose

theorem mem (h : X ∈ plane F) : flip X ∈ plane F := ((exists_flip F).choose_spec X h).1
theorem coeff_flip (h : X ∈ plane F) : coeff i (coeff j (flip X)) = coeff j (coeff i X) := ((exists_flip F).choose_spec X h).2 i j

theorem val (h : X ∈ Val₂ a b) : flip X ∈ Val₂ b a :=
  (mem_val₂_iff (mem (Val₂.plane h))).2 fun _ _ l => (coeff_flip (Val₂.plane h)).trans (Val₂.coeff_eq_zero h l.symm)

theorem eq (h : X ∈ plane F) (k : Y ∈ plane F) (e : ∀ i j, coeff j (coeff i X) = coeff i (coeff j Y)) : flip X = Y :=
  ext₂ (mem h) k (by simpa [coeff_flip h])

theorem mul (h : X ∈ plane F) (k : Y ∈ plane F) : flip (X * Y) = flip X * flip Y := eq (mul_mem h k) (mul_mem (mem h) (mem k)) fun i j => by
  obtain ⟨⟨m, v⟩, n, w⟩ := And.intro (exists_val₂ h) (exists_val₂ k)
  rw [coeff₂_mul v w, coeff₂_mul (val v) (val w), Finset.sum_comm]; simp only [coeff_flip h, coeff_flip k]

theorem eval_flip (h : X ∈ plane F) : eval φ s u (flip X) = eval φ u s X := by
  rw [eval_eq_adicSum h, eval_eq_adicSum (mem h), ← adicSum_equiv (.prodComm ℤ ℤ)]; simp [coeff_flip h, mul_comm]

end Swap

def swap : PartialHom (Ser (Ser F)) (Ser (Ser F)) where
  toAddMonoidHom := Swap.flip
  dom n := Val₂ (-n) (-n)
  closed _ := isClosed_val₂ ..
  one_mem _ := Val₂.mono Val₂.one (by simp) (by simp)
  mul_mem h k := by simpa [add_comm] using Val₂.mul h k
  copy_mem _ _ _ := Val₂.copy
  map_one' := Swap.eq (one_mem _) (one_mem _) fun i j => by by_cases i = 0 <;> by_cases j = 0 <;> simp [*]
  map_mul' h k := Swap.mul ⟨_, h⟩ ⟨_, k⟩
  map_smul' g n X h := have p := Val₂.plane h; Swap.eq (copy_mem_plane p) (copy_mem_plane (Swap.mem p)) (by simp [coeff₂_smul, p, Swap.mem, Swap.coeff_flip])
  small n ε p := ⟨ε, p, fun E h i l => by
    have c := contracts_eval (φ := .id F) (s := t F) (u := t F)
    rwa [← c.rank_idem (n := n) (by simpa using Swap.val h) (by rw [← Swap.mul ⟨n, h⟩ ⟨n, h⟩, i]), Swap.eval_flip ⟨n, h⟩, c.rank_idem (n := n) (by simpa) i]⟩

@[simp] theorem dom_swap {n} : (swap (F := F)).dom n = Val₂ (-n) (-n) := rfl
@[simp] theorem ring_swap : (swap (F := F)).ring = plane F := rfl
protected theorem Val₂.swap (h : X ∈ Val₂ a b) : Ser.swap X ∈ Val₂ b a := Swap.val h
@[simp] theorem swap_mem_plane (h : X ∈ plane F) : Ser.swap X ∈ plane F := Swap.mem h

macro_rules | `(tactic| in_plane) => `(tactic| with_reducible (apply swap_mem_plane; in_plane))

@[simp] theorem coeff_swap (h : X ∈ plane F) : coeff i (coeff j (Ser.swap X)) = coeff j (coeff i X) := Swap.coeff_flip h
theorem swap_eq (h : X ∈ plane F) (k : Y ∈ plane F) (e : ∀ i j, coeff j (coeff i X) = coeff i (coeff j Y)) : Ser.swap X = Y := Swap.eq h k e
theorem swap_mul (h : X ∈ plane F) (k : Y ∈ plane F) : Ser.swap (X * Y) = Ser.swap X * Ser.swap Y := Swap.mul h k
theorem swap_apart (h : X ∈ plane F) (k : X ⫫ z) : Ser.swap X ⫫ z := Ser.swap.apart h.choose_spec k
@[simp] theorem swap_swap (h : X ∈ plane F) : Ser.swap (Ser.swap X) = X := swap_eq (by in_plane) h (by simp [h])
@[simp] theorem eval_swap (h : X ∈ plane F) : eval φ s u (Ser.swap X) = eval φ u s X := Swap.eval_flip h
theorem swap_mem_val₂_iff (h : X ∈ plane F) : Ser.swap X ∈ Val₂ a b ↔ X ∈ Val₂ b a := ⟨fun k => swap_swap h ▸ Val₂.swap k, Val₂.swap⟩
theorem swap_eq_zero (h : X ∈ plane F) : Ser.swap X = 0 ↔ X = 0 := ⟨fun e => by rw [← swap_swap h, e, map_zero], by simp +contextual⟩

@[simp] theorem swap_C (h : Z ∈ series F) : Ser.swap (C Z) = map C Z := swap_eq (by in_plane) (by in_plane) fun i j => by by_cases i = 0 <;> simp [*]
@[simp] theorem swap_map_C (h : Z ∈ series F) : Ser.swap (map C Z) = C Z := by rw [← swap_C h, swap_swap (by in_plane)]
@[simp] theorem swap_monomial₂ : Ser.swap (monomial₂ i j x) = monomial₂ j i x := swap_eq (by in_plane) (by in_plane) (by simp [and_comm])

@[simp] theorem swap_mulVar (h : Z ∈ series F) : Ser.swap (mulVar Z) = mulVar Z :=
  swap_eq (by in_plane) (by in_plane) fun i j => by simp [coeff_mulVar h]; grind

theorem swap_map (h : X ∈ plane F) : Ser.swap (map (map φ) X) = map (map φ) (Ser.swap X) :=
  swap_eq (by in_plane) (by in_plane) (by simp [plane_series h, plane_coeff h, plane_series (swap_mem_plane h), plane_coeff (swap_mem_plane h), h])

theorem swap_C_smul {s : Scalar (Ser F)} (h : X ∈ plane F) : Ser.swap (C.scalar s • X) = (map C).scalar s • Ser.swap X := by
  simp [Algebra.smul_def, swap_mul, h]

theorem swap_map_C_smul {s : Scalar (Ser F)} (h : X ∈ plane F) : Ser.swap ((map C).scalar s • X) = C.scalar s • Ser.swap X := by
  simp [Algebra.smul_def, swap_mul, h]

theorem mem_val₂_iff_swap (h : X ∈ plane F) : X ∈ Val₂ a b ↔ Ser.swap X ∈ Val a ∧ X ∈ Val b :=
  ⟨fun k => ⟨(Val₂.swap k).1, k.1⟩, fun k => ⟨k.2, ((swap_mem_val₂_iff h).1 ⟨k.1, (swap_mem_plane h).choose_spec.2⟩).2⟩⟩

theorem rank_coeff_le_swap {m : ℤ} (h : X ∈ Val₂ a m) : ‖coeff 0 X‖ ≤ ‖Ser.swap X‖ + ∑ j ∈ .Ico m 0, ‖coeff j X‖ := by
  have v := Val₂.sub_sum h 0
  have := contracts_eval (φ := .id F) (s := 0) (u := t F) (n := ⌈-a⌉₊)
    (Val₂.mono (Val₂.swap v) (by simp [Eval.pole]) (by simpa [Eval.pole, neg_le] using Nat.le_ceil (-a)))
  rw [eval_swap (Val₂.plane v), eval_zero_right (by simp) (Val₂.plane v), map_sub Ser.swap.toAddMonoidHom, map_sum] at this
  refine le_trans (by simp) (this.trans (norm_sub_le_of_le le_rfl (norm_sum_le_of_le _ fun j _ => ?_)))
  have s := Val.series (h.2 j)
  grw [← map_t C, ← map_zpow₀, swap_map_C_smul (C_mem_plane s), swap_C s, Algebra.smul_def, rank_mul_le_right, OpHom.rank_map]

theorem rank_le_swap (h : X ∈ plane F) : ‖X‖ ≤ ‖Ser.swap X‖ := le_of_tendsto' (tendsto_rk_atTop X) fun a => by
  obtain ⟨m, v⟩ := exists_val₂ h
  obtain ⟨Y, s⟩ := exists_smith a X
  obtain ⟨n, w⟩ := exists_val (Val.series s.inverse)
  obtain ⟨P, p, l⟩ := exists_plane_tendsto w
  have c (j) : Tendsto (fun k => ‖coeff j (X * P k)‖) atTop (𝓝 ‖coeff j (X * Y)‖) := by
    simp only [coeff_mul v.1 w, coeff_mul v.1 (p _).1]; exact (tendsto_finsetSum _ fun _ _ => (l _).const_mul _).norm
  have := le_of_tendsto_of_tendsto' (c 0) ((tendsto_finsetSum (.Ico (m + n) 0) fun j _ => c j).const_add ‖Ser.swap X‖) fun k => by
    grw [rank_coeff_le_swap (m := m + n) (mod_cast Val₂.mul v (p k)), swap_mul h (Val₂.plane (p k)), rank_mul_le_left]
  rwa [rank_coeff_idem s.idem s.image, s.rank_image, Finset.sum_eq_zero fun j o => norm_eq_zero.2 (Val.coeff_eq_zero s.image (by simp_all)), add_zero] at this

@[simp] theorem rank_swap (h : X ∈ plane F) : ‖Ser.swap X‖ = ‖X‖ := (rank_le_swap h).antisymm' (by simpa [h] using rank_le_swap (swap_mem_plane h))
theorem contracts_swap : (swap (F := F)).Contracts := fun n _ h => (rank_swap ⟨n, h⟩).le

end GaussianFoundations.Laurent.Ser

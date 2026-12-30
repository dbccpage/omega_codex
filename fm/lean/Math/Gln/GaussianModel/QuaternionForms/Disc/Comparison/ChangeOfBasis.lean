import Gln.GaussianModel.QuaternionForms.Disc.Comparison.LengthRescaling

noncomputable section
namespace QuaternionForms.DiscComparison
open GaussianFoundations.Laurent Function Filter MulOpposite
open PowerSeries (X C coeff)
open scoped PowerSeries ENNReal Pointwise

variable {R R' k : Type} [Ring R] [Ring R'] [OpField k] {m : ℕ}

variable (R m) in
@[ext] structure Split where
  e : R
  α : Fin m → Row R
  β : Fin m → Row R
  sum : ∑ i, α i * β i = 1
  orth (i j) : β i * α j = if i = j then toeplitzHom (C e) else 0

namespace Split

variable (S : Split R m) {φ ψ : ℕ → R} {I J : RIdeal R⟦X⟧} {f : R⟦X⟧} {A : (ℕ → R) → ℕ → R}

theorem sum_apply (φ) : ∑ i, S.α i (S.β i φ) = φ := by simpa using congr($S.sum φ)

theorem orth_apply (i j) : ser (S.β i (S.α j φ)) = if i = j then C S.e * ser φ else 0 := by
  rw [← Row.mul_apply, S.orth]; split_ifs <;> simp

theorem eq_of (h : ∀ i, ser (S.β i φ) = ser (S.β i ψ)) : φ = ψ := by
  rw [← S.sum_apply φ, ← S.sum_apply ψ]; simp only [fun i => ser.injective (h i)]

theorem e_mul (i) : C S.e * ser (S.β i φ) = ser (S.β i φ) := by nth_rw 2 [← S.sum_apply φ]; simp [orth_apply]

@[simps] def map (c : R →+* R') : Split R' m := ⟨c S.e, fun i => Row.map c (S.α i), fun i => Row.map c (S.β i),
  by simpa using congrArg (Row.map c) S.sum, fun i j => by simpa [apply_ite (Row.map c)] using congrArg (Row.map c) (S.orth i j)⟩

def pull (I : RIdeal R⟦X⟧) : Submodule Rᵐᵒᵖ (ℕ → R) := (Submodule.pi .univ fun _ => vecs I).comap (.pi fun i => (S.β i).lin)

theorem mem_pull : φ ∈ S.pull I ↔ ∀ i, ser (S.β i φ) ∈ I := by simp [pull]
theorem pull_mono : Monotone S.pull := fun _ _ l _ h => S.mem_pull.2 fun i => l (S.mem_pull.1 h i)
@[simp] theorem pull_top : S.pull ⊤ = ⊤ := by ext; simp [mem_pull]
theorem pull_inf : S.pull (I ⊓ J) = S.pull I ⊓ S.pull J := by ext; simp [mem_pull, forall_and]

theorem α_mem (h : C S.e ∈ RIdeal.stab I) (k : ser φ ∈ I) (j) : S.α j φ ∈ S.pull I := S.mem_pull.2 fun i => by
  rw [orth_apply]; split_ifs; exacts [h _ k, zero_mem _]

theorem pull_sup (h : C S.e ∈ RIdeal.stab I) (k : C S.e ∈ RIdeal.stab J) : S.pull (I ⊔ J) = S.pull I ⊔ S.pull J := by
  refine le_antisymm (fun φ m => S.sum_apply φ ▸ sum_mem fun i _ => ?_) (S.pull_mono.le_map_sup ..)
  obtain ⟨a, p, b, q, e⟩ := Submodule.mem_sup.1 (S.mem_pull.1 m i)
  rw [← ser.symm_apply_eq.2 e, map_add, map_add]
  exact Submodule.add_mem_sup (S.α_mem h (by simpa) i) (S.α_mem k (by simpa) i)

theorem gauge_pull (G : Gauge Rᵐᵒᵖ) (I) : G ⊤ (S.pull I) = m * G.along MvPowerSeries.C (img (C S.e)) I := by
  have : (LinearMap.pi fun i => (S.β i).lin).range = .pi .univ fun _ => vecs (img (C S.e)) := by
    refine le_antisymm (fun _ ⟨φ, e⟩ i _ => e ▸ mem_img.2 ⟨_, (S.e_mul i).symm⟩) fun x h => ?_
    choose q e using fun i => mem_img.1 (mem_vecs.1 (h i trivial))
    exact ⟨∑ j, S.α j (ser.symm (q j)), funext fun i => ser.injective (by simp [orth_apply, e])⟩
  rw [pull, ← G.range_left, this, along_eq]; simp

theorem apply_α (c : Commute (C S.e) f) (h : ∀ i φ, ser (S.β i (A φ)) = f * ser (S.β i φ)) (j) : A (S.α j φ) = S.α j (toeplitzHom f φ) :=
  S.eq_of fun i => by simp [h, orth_apply, c.left_comm]

theorem range_eq (c : Commute (C S.e) f) (h : ∀ i φ, ser (S.β i (A φ)) = f * ser (S.β i φ)) : Set.range A = S.pull (img f) := by
  refine subset_antisymm (Set.range_subset_iff.2 fun φ => S.mem_pull.2 (by simp [h])) fun φ m => ?_
  choose q e using fun i => mem_img.1 (S.mem_pull.1 m i)
  exact ⟨∑ j, S.α j (ser.symm (q j)), S.eq_of fun i => by simp [h, orth_apply, ← c.left_comm, ← e, e_mul]⟩

theorem comp_mem_pull (c : R →+* R') {I} : c ∘ φ ∈ (S.map c).pull I ↔ ∀ i, PowerSeries.map c (ser (S.β i φ)) ∈ I := by
  rw [mem_pull]; congr! 2; ext; simp [Row.map_apply]

variable [MulSemiringAction 𝔖 R] {g : 𝔖} {γ : Type*} [MulAction 𝔖 γ] {z : γ}

instance : SMul 𝔖 (Split R m) := ⟨fun g S => S.map (MulSemiringAction.toRingHom 𝔖 R g)⟩

@[simp] theorem smul_e : (g • S).e = g • S.e := rfl
@[simp] theorem smul_α (i) : (g • S).α i = g • S.α i := rfl
@[simp] theorem smul_β (i) : (g • S).β i = g • S.β i := rfl

instance : MulAction 𝔖 (Split R m) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_smul]

instance [Nominal R] : Nominal (Split R m) := ⟨fun S => (Nominal.lies (S.e, S.α, S.β)).of fun _ e => Split.ext congr($e.1) congr($e.2.1) congr($e.2.2)⟩

theorem smul_map [MulSemiringAction 𝔖 R'] (c : R →ᵣ R') : g • S.map c.toRingHom = (g • S).map c.toRingHom := by ext <;> simp

theorem smul_pull : g • (S.pull I : Set (ℕ → R)) = (g • S).pull (g • I) := by
  ext; simp [Set.mem_smul_set_iff_inv_smul_mem, mem_pull, Row.smul_apply, RIdeal.mem_copy]

variable {S}

theorem α_apart {i} (h : S ⫫ z) : S.α i ⫫ z := h.of fun _ e => by rw [← smul_α, e]
theorem β_apart {i} (h : S ⫫ z) : S.β i ⫫ z := h.of fun _ e => by rw [← smul_β, e]

end Split

theorem exists_coordinates {V : Type} [AddCommGroup V] [Module kᵐᵒᵖ V] {J : ℕ → Submodule kᵐᵒᵖ V} (B : (ℕ → k) →ₗ[kᵐᵒᵖ] V) (zero : J 0 = ⊤)
    (step : ∀ n, (kᵐᵒᵖ ∙ B (unit n)) ⊔ J (n + 1) = J n) (rk : ∀ n, Rk (J n) (J (n + 1)) = 1) (c : ∀ n, ∃ N, ∀ φ ∈ tail N, B φ ∈ J n) :
    (∀ n φ, B φ ∈ J n ↔ φ ∈ tail n) ∧ ∃ a : V →ₗ[kᵐᵒᵖ] ℕ → k, (∀ φ, a (B φ) = φ) ∧ ∀ x n, x - B (a x) ∈ J n := by
  have anti : Antitone J := antitone_nat_of_succ_le fun n => le_sup_right.trans (step n).le
  have into n φ (h : φ ∈ tail n) : B φ ∈ J n := by
    obtain ⟨N, c⟩ := c n
    have := c _ (sub_mem_tail φ N)
    rw [map_sub, map_sum] at this
    refine (Submodule.sub_mem_iff_left _ (sum_mem fun l _ => ?_)).1 this
    obtain p | p := lt_or_ge l n
    · simp [mem_tail.1 h l p]
    · rw [map_smul]; exact Submodule.smul_mem _ _ (anti p ((step l).le (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))))
  have out n φ (h : B φ ∈ J n) : φ ∈ tail n := by
    induction n with
    | zero => simp [mem_tail]
    | succ n i =>
      have i := mem_tail.1 (i (anti n.le_succ h))
      have := into _ _ (sub_mem_tail φ (n + 1))
      rw [Finset.sum_range_succ, Finset.sum_eq_zero (by simp +contextual [i]), zero_add, map_sub, Submodule.sub_mem_iff_right _ h, map_smul] at this
      have := Bezout.Rk_span_le this
      rw [← Gauge.sup_self, step, rk] at this
      exact mem_tail.2 (Nat.forall_lt_succ_right.2 ⟨i, by simpa using this⟩)
  have near x n : ∃ φ, x - B φ ∈ J n := by
    induction n with
    | zero => simp [zero]
    | succ n i =>
      obtain ⟨φ, h⟩ := i
      obtain ⟨_, p, y, q, e⟩ := Submodule.mem_sup.1 ((step n).ge h)
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 p
      exact ⟨φ + r • unit n, by simpa [← sub_sub, ← e]⟩
  have ex x : ∃ φ, ∀ n, x - B φ ∈ J n := by
    choose φ h using near x
    refine ⟨fun n => φ (n + 1) n, fun n => ?_⟩
    simpa using add_mem (h n) (into n (φ n - fun n => φ (n + 1) n) (mem_tail.2 fun l p =>
      mem_tail.1 (out (l + 1) (φ n - φ (l + 1)) (by simpa using sub_mem (h (l + 1)) (anti p (h n)))) l (by simp)))
  choose a h using ex
  have uniq {x φ} (k : ∀ n, x - B φ ∈ J n) : a x = φ := funext fun n =>
    sub_eq_zero.1 (mem_tail.1 (out (n + 1) (a x - φ) (by simpa using sub_mem (k (n + 1)) (h x _))) n (by simp))
  refine ⟨fun n φ => ⟨out n φ, into n φ⟩, ⟨⟨a, fun x y => uniq fun n => ?_⟩, fun r x => uniq fun n => ?_⟩, fun φ => uniq (by simp), h⟩
  · simpa [sub_add_sub_comm] using add_mem (h x n) (h y n)
  · simpa [smul_sub] using Submodule.smul_mem _ r (h x n)

theorem exists_split {J : ℕ → Submodule kᵐᵒᵖ (Fin m → ℕ → k)} {u : ℕ → Fin m → ℕ → k} {e : k} (zero : J 0 = ⊤)
    (step : ∀ n, (kᵐᵒᵖ ∙ u n) ⊔ J (n + 1) = J n) (rk : ∀ n, Rk (J n) (J (n + 1)) = 1) (large : ∀ n, ∃ N, ∀ x, (∀ i, x i ∈ tail N) → x ∈ J n)
    (small : ∀ N, ∀ᶠ n in atTop, ∀ x ∈ J n, ∀ i, ∀ l < N, e * x i l = 0) (fix : ∀ n i l, e * u n i l = u n i l) :
    ∃ S : Split k m, S.e = e ∧ (∀ n i, S.β i (unit n) = u n i) ∧ ∀ n φ, (S.β · φ) ∈ J n ↔ φ ∈ tail n := by
  choose β b using fun i => Row.exists_entry (fun l n => u n i l) fun l => (small (l + 1)).mono fun n h =>
    fix n i l ▸ h _ ((step n).le (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))) i l (by simp)
  replace b n i : β i (unit n) = u n i := funext fun l => congrFun₂ (b i) l n
  let B := LinearMap.pi fun i => (β i).lin
  obtain ⟨mem, a, inv, h⟩ := exists_coordinates B zero (fun n => by rw [show B (unit n) = u n from funext (b n), step]) rk fun n =>
    let ⟨N, l⟩ := large n; (eventually_all.2 fun i => (β i).eventually N).exists.imp fun _ h φ t => l _ fun i => h i φ t
  have back x i l : β i (a x) l = e * x i l := by
    obtain ⟨n, s⟩ := (small (l + 1)).exists
    have f : toeplitzHom (C e) * β i = β i := Row.ext (by simp [Row.entry, b, fix])
    rw [← f]; symm; simpa [mul_sub, sub_eq_zero, B] using s _ (h x n) i l
  let α i : Row k := ⟨a ∘ₗ .single _ (fun _ => ℕ → k) i, fun n => let ⟨N, l⟩ := large n; (eventually_ge_atTop N).mono fun _ p φ t =>
    (mem ..).1 ((Submodule.sub_mem_iff_right _ (l _ fun j => by
      obtain rfl | d := eq_or_ne j i; simpa using tail_anti p t; simp [d])).1 (h _ n))⟩
  have α_apply i φ : α i φ = a (Pi.single i φ) := rfl
  refine ⟨⟨e, α, β, DFunLike.ext _ _ fun φ => ?_, fun i j => DFunLike.ext _ _ fun φ => funext fun l => ?_⟩, rfl, b, mem⟩
  · simp only [Row.sum_apply, Row.mul_apply, α_apply, ← map_sum, Finset.univ_sum_single (β · φ)]; exact inv φ
  · split_ifs with d <;> simp [α_apply, back, d]

end QuaternionForms.DiscComparison

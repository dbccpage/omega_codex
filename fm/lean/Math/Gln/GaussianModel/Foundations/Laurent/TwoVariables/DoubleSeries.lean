import Gln.GaussianModel.Foundations.Laurent.Series.Substitution
import Gln.GaussianModel.Foundations.Laurent.Series.SmithForm

noncomputable section
namespace GaussianFoundations.Laurent.Ser
open Set Function Filter Topology

variable {F F' : Type} [OpField F] [OpField F'] {ι : Type*} {X Y : Ser (Ser F)} {Z : Ser F} {x : F} {a b c a' b' : ℝ} {i j m n : ℤ} {g : Sym}

def Val₂ (a b : ℝ) : AddSubgroup (Ser (Ser F)) where
  carrier := {X | X ∈ Val b ∧ ∀ n, coeff n X ∈ Val a}
  zero_mem' := by simp
  add_mem' := by simp +contextual [add_mem]
  neg_mem' := by simp

theorem mem_val₂ : X ∈ Val₂ a b ↔ X ∈ Val b ∧ ∀ n, coeff n X ∈ Val a := .rfl
@[simp] theorem val₂_ceil (a b : ℝ) : Val₂ (F := F) ⌈a⌉ ⌈b⌉ = Val₂ a b := by ext; simp [mem_val₂]

theorem isClosed_val₂ (a b : ℝ) : IsClosed (Val₂ (F := F) a b : Set (Ser (Ser F))) := IsSeqClosed.isClosed fun _ _ h l =>
  have k := Eventually.of_forall (f := atTop) fun i => (h i).1
  ⟨Val.of_tendsto l k, fun n => Val.of_tendsto (tendsto_coeff l k n) (.of_forall fun i => (h i).2 n)⟩

@[simp] theorem map_mem_val₂_iff {φ : F →ₒ F'} : map (map φ) X ∈ Val₂ a b ↔ X ∈ Val₂ a b := by
  rw [mem_val₂, map_mem_val_iff]; exact and_congr_right fun h => by simp [Val.series h]

namespace Val₂

theorem mono (h : X ∈ Val₂ a b) (l : a' ≤ a := by linarith) (k : b' ≤ b := by linarith) : X ∈ Val₂ a' b' :=
  ⟨Val.mono h.1 k, fun n => Val.mono (h.2 n) l⟩

protected theorem mul (h : X ∈ Val₂ a b) (k : Y ∈ Val₂ a' b') : X * Y ∈ Val₂ (a + a') (b + b') := ⟨Val.mul h.1 k.1, fun n => by
  rw [coeff_mul (val_ceil (F := Ser F) b ▸ h.1) (val_ceil (F := Ser F) b' ▸ k.1)]; exact sum_mem fun _ _ => Val.mul (h.2 _) (k.2 _)⟩

protected theorem C (h : Z ∈ Val a) : C Z ∈ Val₂ a 0 := ⟨Val.C, fun n => by rw [coeff_C]; split_ifs <;> simp [h]⟩
protected theorem map_C (h : Z ∈ Val b) : map C Z ∈ Val₂ 0 b := ⟨Val.map h, by simp [Val.series h]⟩
@[simp] protected theorem one : (1 : Ser (Ser F)) ∈ Val₂ 0 0 := by simpa using Val₂.C (Val.one (F := F))

protected theorem pow {n : ℕ} (h : X ∈ Val₂ a b) : X ^ n ∈ Val₂ (n * a) (n * b) := by
  induction n with
  | zero => simp
  | succ n k => simpa [add_mul, pow_succ] using Val₂.mul k h

theorem copy (h : X ∈ Val₂ a b) : g • X ∈ Val₂ a b := ⟨Val.copy h.1, by simp [coeff_smul (Val.series h.1), h.2]⟩
theorem zpow_smul (h : X ∈ Val₂ a b) : t (Ser F) ^ n • X ∈ Val₂ a (b + n) := ⟨Val.zpow_smul h.1, by simp [h.2]⟩

theorem C_smul {s : Scalar (Ser F)} (h : X ∈ Val₂ a b) : C.scalar s • X ∈ Val₂ (ord s + a) b :=
  ⟨by simpa using Val.smul (s := C.scalar s) h.1, fun n => by rw [coeff_C_smul]; exact Val.smul (h.2 n)⟩

protected theorem adicSum {f : ι → Ser (Ser F)} (h : ∀ i, f i ∈ Val₂ a b) : adicSum f ∈ Val₂ a b := by
  by_cases c : Converges f
  · exact ⟨Val.adicSum fun i => (h i).1, fun n => coeff_adicSum c n ▸ finsum_induction (· ∈ Val a) (zero_mem _) (fun _ _ => add_mem) fun i => (h i).2 n⟩
  · simp [adicSum_of_not_converges c]

theorem coeff_eq_zero (h : X ∈ Val₂ a b) (l : i < a ∨ j < b) : coeff i (coeff j X) = 0 :=
  l.elim (Val.coeff_eq_zero (h.2 j)) fun l => by simp [Val.coeff_eq_zero h.1 l]

theorem sub_sum (h : X ∈ Val₂ a m) (n : ℤ) : X - ∑ j ∈ .Ico m n, t (Ser F) ^ j • C (coeff j X) ∈ Val₂ a n := ⟨Val.sub_sum h.1 n, fun k => by
  rw [map_sub, map_sum]; exact sub_mem (h.2 k) (sum_mem fun j _ => (zpow_smul (Val₂.C (h.2 j))).2 k)⟩

end Val₂

def monomial₂ (i j : ℤ) (c : F) : Ser (Ser F) := t (Ser F) ^ j • C (t F ^ i • C c)

theorem monomial₂_eq : monomial₂ i j x = (C.scalar (t F) ^ i * t (Ser F) ^ j) • C (C x) := by simp [monomial₂, smul_smul, mul_comm]

@[simp] theorem coeff_monomial₂ : coeff m (coeff n (monomial₂ i j x)) = if m = i ∧ n = j then x else 0 := by
  rw [monomial₂, coeff_zpow_smul, coeff_C]; by_cases n = j <;> simp [*, sub_eq_zero]

@[simp] theorem monomial₂_mul {y : F} : monomial₂ i j x * monomial₂ m n y = monomial₂ (i + m) (j + n) (x * y) := by
  simp [monomial₂_eq, zpow_add₀, smul_smul]; congr 1; ring

protected theorem Val₂.monomial₂ : monomial₂ i j x ∈ Val₂ i j := Val₂.mono (Val₂.zpow_smul (Val₂.C (Val.zpow_smul Val.C)))

def mulVar : Ser F →ₒ Ser (Ser F) := (subst (C.scalar (t F) * t (Ser F))).comp (map C)

theorem scales_mulVar : Scales (mulVar (F := F)) 1 := by simpa [mulVar] using (scales_subst (s := C.scalar (t F) * t (Ser F)) (by simp)).comp (scales_map C)
instance : Adic (mulVar (F := F)) := scales_mulVar.adic
@[simp] theorem mulVar_C : mulVar (C x) = C (C x) := by simp [mulVar]
@[simp] theorem mulVar_t : mulVar.scalar (t F) = C.scalar (t F) * t (Ser F) := by simp [mulVar]
@[simp] theorem mulVar_mem_val_iff : mulVar Z ∈ Val a ↔ Z ∈ Val a := by simp [scales_mulVar.mem_val_iff]
theorem coeff_mulVar (h : Z ∈ series F) : coeff n (mulVar Z) = t F ^ n • C (coeff n Z) := by simp [mulVar, coeff_rotate, h]

protected theorem Val₂.mulVar (h : Z ∈ Val a) : mulVar Z ∈ Val₂ a a := ⟨by simpa, fun n => by
  rw [coeff_mulVar (Val.series h)]
  obtain l | l := lt_or_ge (n : ℝ) a
  · simp [Val.coeff_eq_zero h l]
  · val⟩

variable (F) in
def plane : Subring (Ser (Ser F)) where
  carrier := {X | ∃ n : ℕ, X ∈ Val₂ (-n) (-n)}
  zero_mem' := by simp
  one_mem' := ⟨0, by simp⟩
  neg_mem' := by simp
  add_mem' := fun ⟨m, h⟩ ⟨n, k⟩ => ⟨m + n, add_mem (Val₂.mono h (by simp) (by simp)) (Val₂.mono k (by simp) (by simp))⟩
  mul_mem' := fun ⟨m, h⟩ ⟨n, k⟩ => ⟨n + m, by simpa using Val₂.mul h k⟩

theorem mem_plane : X ∈ plane F ↔ ∃ n : ℕ, X ∈ Val₂ (-n) (-n) := .rfl

protected theorem Val₂.plane (h : X ∈ Val₂ a b) : X ∈ plane F :=
  (exists_nat_ge (max (-a) (-b))).imp fun _ l => Val₂.mono h (by grind) (by grind)

theorem exists_val₂ (h : X ∈ plane F) : ∃ n : ℤ, X ∈ Val₂ n n := let ⟨n, k⟩ := h; ⟨-n, by simpa⟩
theorem plane_series (h : X ∈ plane F) : X ∈ series (Ser F) := Val.series h.choose_spec.1
theorem plane_coeff (h : X ∈ plane F) : coeff n X ∈ series F := Val.series (h.choose_spec.2 n)
@[simp] theorem C_mem_plane (h : Z ∈ series F) : C Z ∈ plane F := Val₂.plane (Val₂.C (exists_val h).choose_spec)
@[simp] theorem map_C_mem_plane (h : Z ∈ series F) : map C Z ∈ plane F := Val₂.plane (Val₂.map_C (exists_val h).choose_spec)
@[simp] theorem mulVar_mem_plane (h : Z ∈ series F) : mulVar Z ∈ plane F := Val₂.plane (Val₂.mulVar (exists_val h).choose_spec)
@[simp] theorem monomial₂_mem_plane : monomial₂ i j x ∈ plane F := Val₂.plane Val₂.monomial₂
@[simp] theorem copy_mem_plane (h : X ∈ plane F) : g • X ∈ plane F := h.imp fun _ => Val₂.copy
@[simp] theorem zpow_smul_mem_plane (h : X ∈ plane F) : t (Ser F) ^ n • X ∈ plane F := Val₂.plane (Val₂.zpow_smul h.choose_spec)
@[simp] theorem C_smul_mem_plane {s : Scalar (Ser F)} (h : X ∈ plane F) : C.scalar s • X ∈ plane F := Val₂.plane (Val₂.C_smul h.choose_spec)
@[simp] theorem map_mem_plane_iff {φ : F →ₒ F'} : map (map φ) X ∈ plane F' ↔ X ∈ plane F := by simp [mem_plane]

syntax "in_plane" : tactic

macro_rules | `(tactic| in_plane) => `(tactic| with_reducible first
  | assumption | (apply Val₂.plane; assumption) | exact zero_mem _ | exact one_mem _ | exact monomial₂_mem_plane
  | (apply Subring.mul_mem <;> in_plane) | (apply Subring.add_mem <;> in_plane) | (apply Subring.sub_mem <;> in_plane)
  | (apply Subring.neg_mem; in_plane) | (apply Subring.pow_mem; in_plane) | (apply Subring.sum_mem; intro _ _; in_plane)
  | (apply copy_mem_plane; in_plane) | (apply zpow_smul_mem_plane; in_plane) | (apply C_smul_mem_plane; in_plane)
  | (apply map_mem_plane_iff.2; in_plane) | (apply C_mem_plane; is_series) | (apply map_C_mem_plane; is_series)
  | (apply mulVar_mem_plane; is_series) | (focus (apply_assumption -exfalso -symm; done)))

theorem ext₂ (h : X ∈ plane F) (k : Y ∈ plane F) (e : ∀ i j, coeff i (coeff j X) = coeff i (coeff j Y)) : X = Y :=
  ext (plane_series h) (plane_series k) fun j => ext (plane_coeff h) (plane_coeff k) (e · j)

theorem mem_val₂_iff (h : X ∈ plane F) : X ∈ Val₂ a b ↔ ∀ i j : ℤ, i < a ∨ j < b → coeff i (coeff j X) = 0 :=
  ⟨fun k _ _ => Val₂.coeff_eq_zero k, fun k => ⟨mem_val.2 ⟨plane_series h, fun j l => ext (plane_coeff h) (zero_mem _) (by simp [k, l])⟩,
    fun j => mem_val.2 ⟨plane_coeff h, fun i l => k i j (.inl l)⟩⟩⟩

theorem coeff₂_smul (h : X ∈ plane F) : coeff i (coeff j (g • X)) = g • coeff i (coeff j X) := by
  rw [coeff_smul (plane_series h), coeff_smul (plane_coeff h)]

theorem coeff₂_mul (h : X ∈ Val₂ m m) (k : Y ∈ Val₂ n n) : coeff i (coeff j (X * Y)) =
    ∑ q ∈ .Icc m (j - n), ∑ p ∈ .Icc m (i - n), coeff p (coeff q X) * coeff (i - p) (coeff (j - q) Y) := by
  simp only [coeff_mul h.1 k.1, map_sum, coeff_mul (h.2 _) (k.2 _)]

theorem exists_coeff₂_eq {f : ℤ → ℤ → F} (h : ∀ i j : ℤ, i < a ∨ j < b → f i j = 0) : ∃ X ∈ Val₂ a b, ∀ i j, coeff i (coeff j X) = f i j := by
  choose Z v e using fun j => exists_coeff_eq fun i l => h i j (.inl l)
  obtain ⟨X, w, k⟩ := exists_coeff_eq (a := b) (f := Z) fun j l => ext (Val.series (v j)) (zero_mem _) (by simp [e, h, l])
  exact ⟨X, ⟨w, by simp [k, v]⟩, by simp [k, e]⟩

theorem rank_coeff₂_le (h : X ∈ Val₂ m n) : ‖coeff i (coeff j X)‖ ≤ (i + 1 - m).toNat * ((j + 1 - n).toNat * ‖X‖) := by
  grw [rank_coeff_le (h.2 j) (lt_add_one _), rk_le_rank, rank_coeff_le h.1 (lt_add_one _), rk_le_rank]; simp

theorem exists_plane_tendsto (h : X ∈ Val b) :
    ∃ Y : ℕ → Ser (Ser F), (∀ k : ℕ, Y k ∈ Val₂ (-k) b) ∧ ∀ n, Tendsto (fun k => coeff n (Y k)) atTop (𝓝 (coeff n X)) := by
  choose Z v e using fun (k : ℕ) n => exists_rk_eq (-k) (coeff n X)
  choose Y w f using fun k => exists_coeff_eq (a := b) (f := Z k) fun n l => by simpa [Val.coeff_eq_zero h l] using e k n
  refine ⟨Y, fun k => ⟨w k, by simp [f, v]⟩, fun n => tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  simp only [f, norm_sub_rev (Z _ _), e]
  exact (tendsto_rk_atBot _).comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)

theorem Val₂.split (h : X ∈ Val₂ m n) (N : ℤ) : ∃ P ∈ Val₂ N n, ∃ Q ∈ Val₂ m N,
    ∑ j ∈ .Ico n N, ∑ i ∈ .Ico m N, monomial₂ i j (coeff i (coeff j X)) + P + Q = X := by
  refine ⟨∑ j ∈ .Ico n N, t (Ser F) ^ j • C (coeff j X - ∑ i ∈ .Ico m N, t F ^ i • C (coeff i (coeff j X))),
    sum_mem fun j l => Val₂.mono (Val₂.zpow_smul (Val₂.C (Val.sub_sum (h.2 j) N))) le_rfl (by simp_all), _, Val₂.sub_sum h N, ?_⟩
  simp only [map_sub, map_sum, smul_sub, Finset.smul_sum, Finset.sum_sub_distrib, monomial₂]; abel

structure Adic₂ (f : Ser (Ser F) → Ser F') : Prop where
  add (X Y : Ser (Ser F)) : f (X + Y) = f X + f Y
  small (a c : ℝ) : ∀ᶠ N in atTop, ∀ X, X ∈ Val₂ N a ∨ X ∈ Val₂ a N → f X ∈ Val c

namespace Adic₂
variable {f f' : Ser (Ser F) → Ser F'}

theorem of_linear {p q : ℝ} (c : ℝ) (hp : 0 < p) (hq : 0 < q) (h : ∀ a b X, X ∈ Val₂ a b → f X ∈ Val (p * a + q * b + c))
    (add : ∀ X Y, f (X + Y) = f X + f Y := by simp [mul_add, add_mul]) : Adic₂ f := ⟨add, fun a d => by
  filter_upwards [eventually_ge_atTop ((d - c - q * a) / p), eventually_ge_atTop ((d - c - p * a) / q)] with N k l X v
  rw [div_le_iff₀ ‹_›] at k l
  obtain v | v := v <;> exact Val.mono (h _ _ _ v) (by linarith)⟩

theorem comp {F'' : Type} [OpField F''] (h : Adic₂ f) (φ : Ser F' →ₒ Ser F'') [q : Adic φ] : Adic₂ fun X => φ (f X) :=
  ⟨by simp [h.add], fun a c => let ⟨b, k⟩ := q.small c; (h.small a b).mono fun _ l X v => k _ (l X v)⟩

theorem eq_of_val (h : Adic₂ f) (k : Adic₂ f') (v : X ∈ Val₂ a b)
    (e : ∀ (i j : ℤ) x, a ≤ i → b ≤ j → f (monomial₂ i j x) = f' (monomial₂ i j x)) : f X = f' X := Ser.eq_of_val fun c => by
  obtain ⟨N, ⟨h₁, h₂⟩, k₁, k₂⟩ := (tendsto_intCast_atTop_atTop.eventually (((h.small ⌈b⌉ c).and (h.small ⌈a⌉ c)).and ((k.small ⌈b⌉ c).and (k.small ⌈a⌉ c)))).exists
  obtain ⟨P, p, Q, q, s⟩ := Val₂.split (val₂_ceil (F := F) a b ▸ v) N
  change X ∈ (Val c).comap (AddMonoidHom.mk' f h.add - .mk' f' k.add)
  refine s ▸ add_mem (add_mem (sum_mem fun j l => sum_mem fun i m => ?_) (sub_mem (H := Val c) (h₁ _ (.inl p)) (k₁ _ (.inl p))))
    (sub_mem (H := Val c) (h₂ _ (.inr q)) (k₂ _ (.inr q)))
  simp [e i j _ (Int.ceil_le.1 (Finset.mem_Ico.1 m).1) (Int.ceil_le.1 (Finset.mem_Ico.1 l).1)]

theorem eq (h : Adic₂ f) (k : Adic₂ f') (v : X ∈ plane F) (e : ∀ i j x, f (monomial₂ i j x) = f' (monomial₂ i j x)) : f X = f' X :=
  h.eq_of_val k v.choose_spec fun _ _ _ _ _ => e ..

end Adic₂

theorem _root_.GaussianFoundations.Laurent.exists_additive {k R M : Type*} [Field k] [Ring R] [AddCommGroup M] (A : Subring R) (e : k →+* R) (h : ∀ c, e c ∈ A)
    (f : R → M) (add : ∀ x ∈ A, ∀ y ∈ A, f (x + y) = f x + f y) : ∃ g : R →+ M, ∀ x ∈ A, g x = f x := by
  let _ := Module.compHom R e
  let S : Submodule k R := ⟨A.toAddSubmonoid, fun c _ m => A.mul_mem (h c) m⟩
  obtain ⟨r, q⟩ := LinearMap.exists_extend (.id : S →ₗ[k] S)
  exact ⟨.mk' (fun x => f (r x)) fun x y => by simpa using add _ (r x).2 _ (r y).2, fun x m => congrArg (fun l : S →ₗ[k] S => f (l ⟨x, m⟩).1) q⟩

theorem exists_additive_plane {M : Type*} [AddCommGroup M] (f : Ser (Ser F) → M) (add : ∀ X ∈ plane F, ∀ Y ∈ plane F, f (X + Y) = f X + f Y) :
    ∃ g : Ser (Ser F) →+ M, ∀ X ∈ plane F, g X = f X :=
  exists_additive (plane F) ((C.comp C).toRingHom.comp (algebraMap (Scalar F) F)) (by simp) f add

end GaussianFoundations.Laurent.Ser

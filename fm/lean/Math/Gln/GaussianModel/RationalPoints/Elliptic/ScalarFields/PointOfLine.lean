import Gln.GaussianModel.RationalPoints.Elliptic.ScalarFields.LineOfPoint
import Gln.GaussianModel.RationalPoints.Elliptic.PencilGeneration

noncomputable section
namespace GaussianFoundations.Points.Fields
open Polynomial
variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k V] {m n : ℕ} {f g : M k → k}

def degree (d : Idx (M k) →₀ ℕ) : ℕ := d ()

@[simp] theorem degree_single (j : Idx (M k)) (n) : degree (.single j n) = n := Finsupp.single_eq_same
theorem degree_add (d e : Idx (M k) →₀ ℕ) : degree (d + e) = degree d + degree e := rfl
theorem isForm_iff {d : Idx (M k) →₀ ℕ} : IsForm d f ↔ Sec (degree d) f := iff_of_eq (congrArg (IsForm · f) (Finsupp.unique_single (α := Unit) d))

theorem mon_mul (a b c d) : mon (k := k) a b * mon c d = mon (c + a) (d + b) := by simp only [mon]; ring
theorem s_mul (a b) : s * mon (k := k) a b = mon (a + 1) b := by simp only [mon]; ring
theorem t_mul (a b) : t * mon (k := k) a b = mon a (b + 1) := by simp only [mon]; ring

variable [Ground k]

theorem y_mul (a b) : y * (y * mon (k := k) a b) = mon (a + 1) (b + 3) - mon (a + 3) (b + 1) := by
  rw [← mul_assoc, ← sq, y_sq]; simp only [mon]; ring

theorem Sec.mem (h : Sec n f) (T : Submodule k (M k → k)) (h₀ : ∀ a b, a + b = n → mon a b ∈ T) (h₁ : ∀ a b, a + b + 2 = n → y * mon a b ∈ T) :
    f ∈ T := by
  obtain ⟨d, rfl, F⟩ : ∃ d, degree (k := k) d = n ∧ IsForm d f := ⟨_, degree_single _ _, h⟩
  clear h
  induction F generalizing T with
  | const c => convert T.smul_mem c (h₀ 0 0 rfl); simp [mon]
  | zero => exact T.zero_mem
  | pen j a => fin_cases a; exacts [show s ∈ T by simpa [mon] using h₀ 1 0 (by simp), show t ∈ T by simpa [mon] using h₀ 0 1 (by simp)]
  | y j => show y ∈ T; simpa [mon] using h₁ 0 0 (by simp)
  | add _ _ h h' => exact T.add_mem (h T h₀ h₁) (h' T h₀ h₁)
  | @mul d e f g _ _ h h' =>
    simp only [degree_add] at h₀ h₁
    refine h (T.comap (.mulRight k g)) (fun a b p => h' (T.comap (.mulLeft k (mon a b))) (fun c d q => ?_) fun c d q => ?_)
      fun a b p => h' (T.comap (.mulLeft k (y * mon a b))) (fun c d q => ?_) fun c d q => ?_ <;>
      simp only [Submodule.mem_comap, LinearMap.mulLeft_apply, mul_assoc, mul_left_comm (mon _ _) y, mon_mul, y_mul]
    exacts [h₀ _ _ (by omega), h₁ _ _ (by omega), h₁ _ _ (by omega), sub_mem (h₀ _ _ (by omega)) (h₀ _ _ (by omega))]

variable (k) in
theorem exists_linear (u e : ℕ → V) : ∃ φ : (M k → k) →ₗ[k] V, (∀ a b, φ (mon a b) = u b) ∧ ∀ a b, φ (y * mon a b) = e b := by
  let A := {p : M k // s p = 1}
  have pt (a b : k) (h : b ^ 2 = a ^ 3 - a) : ∃ p : A, t p.1 = a ∧ y p.1 = b := ⟨⟨.mk a b h, rfl⟩, rfl, rfl⟩
  let T : k[X] × k[X] →ₗ[k] A → k := .pi fun p => (leval (t p.1)).coprod (y p.1 • leval (t p.1))
  obtain ⟨G, h⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun (F, G) h => by
    have e (a : k) : F.eval a = 0 ∧ ((X ^ 3 - X) * G).eval a = 0 := by
      obtain ⟨b, e⟩ := IsAlgClosed.exists_pow_nat_eq (a ^ 3 - a) two_pos
      obtain ⟨p, hp⟩ := pt a b e
      obtain ⟨q, hq⟩ := pt a (-b) (by simpa)
      have h₁ := congrFun h p
      have h₂ := congrFun h q
      have := Ground.two_ne (k := k)
      simp [T, hp, hq, -mul_eq_zero, ← e] at h₁ h₂ ⊢; grind
    have n : (X ^ 3 - X : k[X]) ≠ 0 := fun h => by simpa using congrArg (coeff · 1) h
    exact Prod.ext (zero_of_eval_zero _ fun a => (e a).1) ((mul_eq_zero.1 (zero_of_eval_zero _ fun a => (e a).2)).resolve_left n))
  have h (x) {f} (e : T x = f) : G f = x := e ▸ LinearMap.congr_fun h x
  refine ⟨(lsum fun n => .toSpanSingleton k V (u n)).coprod (lsum fun n => .toSpanSingleton k V (e n)) ∘ₗ G ∘ₗ .funLeft k k Subtype.val,
    fun a b => ?_, fun a b => ?_⟩ <;> simp only [LinearMap.comp_apply]
  · rw [h (monomial b 1, 0) (by ext p; simp [T, mon, p.2])]; simp
  · rw [h (0, monomial b 1) (by ext p; simp [T, mon, p.2])]; simp

variable (W : Submodule k V) (Y : Submodule k (Fin 4 → V)) {φ ψ : (M k → k) →ₗ[k] V}

def steps : Submodule k (Fin 2 → V) := Y.map (.funLeft k V ![0, 1]) ⊔ Y.map (.funLeft k V ![1, 2])

theorem mem_steps {x} : x ∈ steps Y ↔ LineStep Y (x 0) (x 1) := by
  simp only [steps, Submodule.mem_sup, Submodule.mem_map, exists_exists_and_eq_and]; simp [funext_iff, LineStep]

def col {ι : Type} (c : ι → M k → k) : ((M k → k) →ₗ[k] V) →ₗ[k] (M k → k) →ₗ[k] ι → V :=
  .mk₂ k (fun φ f i => φ (c i * f)) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (by intros; ext; simp [mul_add]) (by intros; ext; simp)

@[simp] theorem col_apply {ι : Type} (c : ι → M k → k) (i) : col c φ f i = φ (c i * f) := rfl

def quad : Fin 4 → M k → k := ![mon 2 0, mon 1 1, mon 0 2, y]

theorem col_quad : col quad φ f = ![φ (mon 2 0 * f), φ (mon 1 1 * f), φ (mon 0 2 * f), φ (y * f)] := by ext i; fin_cases i <;> rfl

def moments (n : ℕ) : Submodule k ((M k → k) →ₗ[k] V) := (⨅ (f) (_ : Sec n f), W.comap (.applyₗ f)) ⊓
  ((⨅ (m) (_ : m + 1 = n) (f) (_ : Sec m f), (steps Y).comap ((col ![s, t]).flip f)) ⊓
    ⨅ (m) (_ : m + 2 = n) (f) (_ : Sec m f), Y.comap ((col quad).flip f))

variable {W Y}

theorem mem_moments : φ ∈ moments W Y n ↔ (∀ f, Sec n f → φ f ∈ W) ∧ (∀ m, m + 1 = n → ∀ f, Sec m f → col ![s, t] φ f ∈ steps Y) ∧
    ∀ m, m + 2 = n → ∀ f, Sec m f → col quad φ f ∈ Y := by simp [moments]

theorem mul_mem (h : φ ∈ moments W Y (n + m)) (hg : Sec m g) : φ ∘ₗ .mulLeft k g ∈ moments W Y n := by
  have e {ι : Type} (c : ι → M k → k) (f) : col c (φ ∘ₗ .mulLeft k g) f = col c φ (g * f) := by ext; simp [mul_left_comm]
  simp only [mem_moments, e] at h ⊢
  exact ⟨fun f s => h.1 _ (hg.mul s).cast, fun _ _ f s => h.2.1 _ (by omega) _ (hg.mul s), fun _ _ f s => h.2.2 _ (by omega) _ (hg.mul s)⟩

theorem step_of_mem (h : φ ∈ moments W Y n) (a b) (e : a + b + 1 = n) : LineStep Y (φ (mon (a + 1) b)) (φ (mon a (b + 1))) := by
  simpa [mem_steps, s_mul, t_mul] using (mem_moments.1 h).2.1 _ e _ (sec_mon a b)

theorem chain_of_mem (h : φ ∈ moments W Y n) : LineChain Y n fun b => φ (mon (n - b) b) := fun b l => by
  convert step_of_mem h (n - (b + 1)) b (by omega) using 3; omega

variable (H : IsLine (W : Set V) Y)
include H

theorem eq_of_mon (h : φ ∈ moments W Y n) (h' : ψ ∈ moments W Y n) (e : ∀ a b, a + b = n → φ (mon a b) = ψ (mon a b)) (s : Sec n f) : φ f = ψ f :=
  s.mem (LinearMap.eqLocus φ ψ) e fun a b l => sub_eq_zero.1 <| H.unique_y <| by
    simpa (disch := omega) [col_quad, mon_mul, e, -map_sub] using (mem_moments.1 (sub_mem h h')).2.2 _ l _ (sec_mon a b)

theorem exists_mem {u : ℕ → V} (w : u 0 ∈ W) (c : LineChain Y n u) : ∃ φ ∈ moments W Y n, ∀ a b, φ (mon a b) = u b := by
  choose! e he using fun b (l : b + 2 ≤ n) => H.exists_y (c b (by omega)) (c (b + 1) l)
  obtain ⟨φ, h₀, h₁⟩ := exists_linear k u e
  refine ⟨φ, mem_moments.2 ⟨fun f s => s.mem (W.comap φ) ?_ ?_, fun m _ f s => s.mem ((steps Y).comap (col _ φ)) ?_ ?_,
    fun m _ f s => s.mem (Y.comap (col _ φ)) ?_ ?_⟩, h₀⟩ <;> intro a b l <;>
    simp only [Submodule.mem_comap, mem_steps, col_apply, col_quad, Matrix.cons_val, mul_left_comm (mon _ _) y, mul_left_comm Fields.s y,
      mul_left_comm t y, s_mul, t_mul, mon_mul, y_mul, map_sub, h₀, h₁]
  · obtain _ | b := b
    · exact w
    obtain ⟨v, hv, w, hw, -, e⟩ := c b (by omega)
    exact e ▸ add_mem (H.mem hv 1) (H.mem hw 2)
  exacts [H.mem (he b (by omega)) 3, c b (by omega), H.comm (he b (by omega)) (he _ (by omega)), he b (by omega),
    H.sq (he b (by omega)) (he _ (by omega)) (he _ (by omega))]

theorem exists_mem_succ {u : ℕ → V} (c : LineChain Y (n + 1) u) : ∃ φ ∈ moments W Y (n + 1), ∀ a b, φ (mon a b) = u b :=
  let ⟨_, hv, _, hw, e, _⟩ := c 0 n.succ_pos
  exists_mem H (e ▸ add_mem (H.mem hv 0) (H.mem hw 1)) c

theorem middle (h : φ ∈ moments W Y (n + 1)) (h' : ψ ∈ moments W Y (n + 1)) (e : ∀ f, Sec n f → φ (t * f) = ψ (s * f)) :
    ∃ u ∈ moments W Y (n + 1 + 1), ∀ f, Sec (n + 1) f → φ f = u (s * f) ∧ ψ f = u (t * f) := by
  obtain ⟨w, p, q⟩ : ∃ w : ℕ → V, (∀ a b, a + b = n + 1 → φ (mon a b) = w b) ∧ ∀ a b, a + b = n + 1 → ψ (mon a b) = w (b + 1) := by
    refine ⟨fun | 0 => φ (mon (n + 1) 0) | b + 1 => ψ (mon (n + 1 - b) b), fun a b l => ?_, fun a b l => by simp [← l]⟩
    obtain _ | b := b
    · simp [← l]
    · simpa [s_mul, t_mul, show n + 1 - b = a + 1 by omega] using e _ (sec_mon a b).cast
  obtain ⟨u, m, e⟩ := exists_mem_succ H (n := n + 1) (u := w) fun b l => by
    obtain _ | b := b
    · simpa [p] using step_of_mem h n 0 rfl
    · simpa (disch := omega) only [q] using step_of_mem h' (n - b) b (by omega)
  exact ⟨u, m, fun f s => ⟨eq_of_mon H h (mul_mem m sec_s) (by simpa [s_mul, e]) s, eq_of_mon H h' (mul_mem m sec_t) (by simpa [t_mul, e]) s⟩⟩

theorem right (h : φ ∈ moments W Y n) : ∃ a ∈ moments W Y (n + 1), ∃ b ∈ moments W Y (n + 1), ∀ f, Sec n f → φ f = a (s * f) + b (t * f) := by
  obtain ⟨u, v, hu, hv, e⟩ := H.onto (d := n) (u := fun b => φ (mon (n - b) b)) ((mem_moments.1 h).1 _ (sec_mon n 0)) (chain_of_mem h)
  obtain ⟨a, ha, p⟩ := exists_mem_succ H hu
  obtain ⟨b, hb, q⟩ := exists_mem_succ H hv
  exact ⟨a, ha, b, hb, fun f => eq_of_mon H h (add_mem (mul_mem ha sec_s) (mul_mem hb sec_t)) fun i j l => by
    simpa [s_mul, t_mul, p, q, ← l] using e j (by omega)⟩

def graded : Graded (M k) V where
  N d := moments W Y (degree d)
  null {d φ} h := by
    simp only [isForm_iff] at h
    refine mem_moments.2 ⟨fun f s => by simp [h f s], fun m e f s => ?_, fun m e f s => ?_⟩
    · convert zero_mem (steps Y); ext i; fin_cases i; exacts [h _ (sec_s.mul s).cast, h _ (sec_t.mul s).cast]
    · convert zero_mem Y; ext i; fin_cases i
      exacts [h _ ((sec_mon 2 0).mul s).cast, h _ ((sec_mon 1 1).mul s).cast, h _ ((sec_mon 0 2).mul s).cast, h _ (sec_y.mul s).cast]
  mul g h := mul_mem h (isForm_iff.1 g)
  left j m d u := by
    simp only [isForm_iff, degree_add, degree_single]
    refine fun h e f => eq_of_mon H h (zero_mem _) fun a b l => ?_
    have e₀ : u (s ^ m * _) = 0 := e 0 _ (sec_s.pow _)
    have e₁ : u (t ^ m * _) = 0 := e 1 _ (sec_t.pow _)
    simpa [← l] using H.eq_zero (chain_of_mem h) (by simpa [mon, pow_add, mul_comm] using e₀) (by simpa [mon, pow_add, mul_comm] using e₁) b (by omega)
  middle j d a b := by simp only [isForm_iff, degree_add, degree_single]; exact middle H
  right j d φ := by simp only [isForm_iff, degree_add, degree_single]; exact right H

theorem _root_.GaussianFoundations.Points.IsLine.exists_vpoint : ∃ P : VPoint (M k) V, P.base = W ∧ P line = Y := by
  have : Subsingleton (Idx (M k)) := inferInstanceAs (Subsingleton Unit)
  have j : Idx (M k) := ()
  obtain ⟨P, h⟩ := (graded H).exists_point
  refine ⟨P, SetLike.ext fun v => ?_, SetLike.ext fun x => ?_⟩
  · have := h (ι := Unit) (α := Unit) (u := fun _ _ _ => 1) (.const ⊤) (fun _ _ => .const 1) (fun p => by
      ext; simp [mem_span_iff (u := fun _ => (1 : k)) () rfl]) fun _ => v
    simp only [PrePoint.mem_top, forall_const, Fintype.sum_unique] at this
    rw [this]
    refine ⟨fun ⟨φ, m, e⟩ => e ▸ (mem_moments.1 (m _)).1 _ sec_one, fun w => ?_⟩
    obtain ⟨φ, m, e⟩ := exists_mem H (n := 0) (u := fun _ => v) w nofun
    exact ⟨fun _ => φ, fun _ => m, show v = φ 1 by simpa [mon] using (e 0 0).symm⟩
  · rw [h (α := Unit) (d := .single j 2) (u := fun _ p i => quad i p) .line
      (fun _ i => by fin_cases i; exacts [sec_mon 2 0, sec_mon 1 1, sec_mon 0 2, sec_y])
      fun p => by rw [Set.range_const, line]; congr 2; ext i; cases p using M.cases <;> fin_cases i <;> simp [quad, mon, s, t, y]]
    simp only [graded, degree_single, Fintype.sum_unique]
    refine ⟨fun ⟨φ, m, e⟩ => ?_, fun w => ?_⟩
    · convert (mem_moments.1 (m ())).2.2 0 rfl _ sec_one; ext; simp [e]
    obtain ⟨φ, m, e⟩ := exists_mem_succ H (n := 1) (u := ([x 0, x 1, x 2].getD · 0)) fun n l => by
      interval_cases n; exacts [⟨x, w, 0, zero_mem Y, by simp⟩, ⟨0, zero_mem Y, x, w, by simp⟩]
    have : x 3 = φ y := sub_eq_zero.1 <| H.unique_y <| by
      rw [SetLike.mem_coe]; convert sub_mem w ((mem_moments.1 m).2.2 0 rfl _ sec_one); ext i; fin_cases i <;> simp [quad, e]
    exact ⟨fun _ => φ, fun _ => m, fun i => by fin_cases i <;> simp [quad, e, this]⟩

end GaussianFoundations.Points.Fields

import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.SequenceRing

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand RamanujanBound Filter Matrix Tests.Filtration
open Grand.Limit (Divisors)
open Pole (step step_step)
local notation "Cvx" => Grand.Limit.IsConvex
variable {P K σ : Type} [OpField K] [Divisors P] {d : ℕ} {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {n : Deg H → ℕ} {a b a' b' : Deg H} {s : σ → 𝕐.Ring}
  {C : Weak.Cone K 𝕐 n} {z : Subring.center 𝕐.Ring}
local notation "𝐡" => Tests.Space.polar H

theorem val_step {s} (p : Cvx a.1) (q : Cvx b.1) (m : s ∈ 𝕐.all.sec ↑(b - a)) (v) : C.val q (step C.module a b s v) = C.act a b s *ᵥ C.val p v := by
  rw [Pole.step, C.mul_eq m]; exact C.val_step p q m v

theorem exists_axes (reg : C.IsRegular) : ∃ z : Fin (d + 1) → Subring.center 𝕐.Ring, (∀ i a, (z i).1 ∈ 𝕐.all.sec ↑(a + 𝐡 - a)) ∧
    (∀ {a v w}, (∀ i, step C.module a (a + 𝐡) (z i) v = step C.module a (a + 𝐡) (z i) w) → v = w) ∧ ∀ {a} (w : _ → C.module.obj (a + 𝐡)),
      (∀ i j, step C.module _ (a + 𝐡 + 𝐡) (z j) (w i) = step C.module _ (a + 𝐡 + 𝐡) (z i) (w j)) → ∃ v, ∀ i, step C.module a (a + 𝐡) (z i) v = w i := by
  obtain ⟨z, m, k⟩ := reg.exists_kernel
  refine ⟨z, m, ?_⟩; simp only [Pole.step, fun i a => C.mul_eq (m i a)]; exact ⟨fun e => (k _).1 (funext e), fun w => (k _).2 w⟩

theorem separates (reg : C.IsRegular) {v w} (h : ∀ᶠ k : ℕ in atTop, ∀ z : Subring.center 𝕐.Ring, z.1 ∈ 𝕐.all.sec ↑(k • 𝐡) →
    step C.module a (a + k • 𝐡) z v = step C.module a (a + k • 𝐡) z w) : v = w := by
  obtain ⟨⟨z, m, inj, -⟩, k, e⟩ := And.intro (exists_axes reg) h.exists
  clear h
  induction k generalizing a with
  | zero => have := e 1 (𝕐.all.one (zero_nsmul 𝐡).ge); rwa [zero_smul, add_zero, Pole.step, sub_self, OneMemClass.coe_one, of_one, GrMod.act_one] at this
  | succ k ih =>
    refine inj fun i => ih fun y l => ?_
    simp only [step_step (m i a) (Model.Over.mem_step l (a + 𝐡))]
    rw [add_assoc, ← succ_nsmul']; exact e (y * z i) (by have := 𝕐.all.mul l (m i a); rwa [add_sub_cancel_left] at this)

variable (σ C) in
structure Seqs where
  act (a b : Deg H) : (σ → 𝕐.Ring) → Matrix (Fin (n b)) (Fin (n a)) K
  add {a b : Deg H} {s t} : Cvx a.1 → Cvx b.1 → s ∈ (seqs σ 𝕐.all).sec ↑(b - a) → t ∈ (seqs σ 𝕐.all).sec ↑(b - a) → act a b (s + t) = act a b s + act a b t
  mul {a b c : Deg H} {s t} : Cvx a.1 → Cvx b.1 → Cvx c.1 → s ∈ (seqs σ 𝕐.all).sec ↑(b - a) → t ∈ (seqs σ 𝕐.all).sec ↑(c - b) → act b c t * act a b s = act a c (t * s)
  const {a b : Deg H} {s} : Cvx a.1 → Cvx b.1 → s ∈ 𝕐.all.sec ↑(b - a) → act a b (fun _ => s) = C.act a b s

namespace Seqs
variable (T : Seqs σ C) (reg : C.IsRegular) {v : C.module.obj a} {w x : C.module.obj b}

theorem comm (p : Cvx a.1) (q : Cvx b.1) (p' : Cvx a'.1) (q' : Cvx b'.1) (m : s ∈ (seqs σ 𝕐.all).sec ↑(b - a)) (k : z.1 ∈ 𝕐.all.sec ↑(a' - a)) (e : b' - b = a' - a) (v) :
    C.act b b' z *ᵥ T.act a b s *ᵥ C.val p v = T.act a' b' s *ᵥ C.val p' (step C.module a a' z v) := by
  have l : z.1 ∈ 𝕐.all.sec ↑(b' - b) := e ▸ k
  rw [val_step p p' k, mulVec_mulVec, mulVec_mulVec, ← T.const p p' k, ← T.const q q' l, T.mul p q q' m fun _ => l, T.mul p p' q' (fun _ => k) (sub_eq_sub_iff_sub_eq_sub.1 e ▸ m)]
  exact congrArg (T.act a b' · *ᵥ _) (funext fun i => (Subring.mem_center_iff.1 z.2 (s i)).symm)

variable (s v w) in
def Sends : Prop := ∀ ⦃a' b' : Deg H⦄ ⦃z : Subring.center 𝕐.Ring⦄ (p : Cvx a'.1) (q : Cvx b'.1), z.1 ∈ 𝕐.all.sec ↑(a' - a) → b' - b = a' - a →
  C.val q (step C.module b b' z w) = T.act a' b' s *ᵥ C.val p (step C.module a a' z v)

variable {T}

theorem Sends.next (h : T.Sends s v w) (k : z.1 ∈ 𝕐.all.sec ↑(a' - a)) (e : b' - b = a' - a) : T.Sends s (step C.module a a' z v) (step C.module b b' z w) :=
  fun a₂ b₂ y p q l f => by
    rw [step_step k l, step_step (e ▸ k) (f ▸ l)]; exact h (z := y * z) p q (𝕐.all.mul_mem_sub k l) (by rw [← sub_add_sub_cancel b₂ b', e, f, sub_add_sub_cancel])

theorem Sends.late (h : T.Sends s v w) {k : ℕ} (p : Cvx (a + k • 𝐡).1) (q : Cvx (b + k • 𝐡).1) (m : z.1 ∈ 𝕐.all.sec ↑(k • 𝐡)) :
    C.val q (step C.module b _ z w) = T.act _ _ s *ᵥ C.val p (step C.module a _ z v) := h p q (Model.Over.mem_step m a) (by simp)

include reg

theorem Sends.eq (h : T.Sends s v w) (e : ∀ᶠ k : ℕ in atTop, ∀ (p : Cvx (a + k • 𝐡).1) (q : Cvx (b + k • 𝐡).1) (z : Subring.center 𝕐.Ring), z.1 ∈ 𝕐.all.sec ↑(k • 𝐡) →
    C.val q (step C.module b _ z x) = T.act _ _ s *ᵥ C.val p (step C.module a _ z v)) : w = x := separates reg <| by
  filter_upwards [e, Weak.eventually_convex a, Weak.eventually_convex b] with k e p q z m using C.val_injective q ((h.late p q m).trans (e p q z m).symm)

variable (T)

theorem exists_sends (m : s ∈ (seqs σ 𝕐.all).sec ↑(b - a)) (v : C.module.obj a) : ∃ w : C.module.obj b, T.Sends s v w := by
  obtain ⟨⟨z, mem, inj, glue⟩, k, p, q⟩ := And.intro (exists_axes reg) ((Weak.eventually_convex a).and (Weak.eventually_convex b)).exists
  induction k generalizing a b with
  | zero =>
    rw [zero_smul, add_zero] at p q
    obtain ⟨w, e⟩ := (C.range_val q).ge ⟨T.act a b s *ᵥ C.val p v, rfl⟩
    rw [Mx.lin_apply, mulVec_mulVec, ← T.const q q (𝕐.all.one_mem_sub b), T.mul p q q m fun _ => 𝕐.all.one_mem_sub b, show (fun _ => 1) * s = s from one_mul s] at e
    exact ⟨w, fun _ _ _ p' q' k f => by rw [val_step q q' (f ▸ k), e, T.comm p q p' q' m k f]⟩
  | succ k ih =>
    rw [succ_nsmul', ← add_assoc] at p q
    choose w h using fun i => ih (Runs.shift m 𝐡) (step C.module a (a + 𝐡) (z i) v) p q
    have swap {a b : Deg H} {y : Subring.center 𝕐.Ring} (l : y.1 ∈ 𝕐.all.sec ↑(b - a)) (i v) :
        step C.module b (b + 𝐡) (z i) (step C.module a b y v) = step C.module _ (b + 𝐡) y (step C.module a (a + 𝐡) (z i) v) := by
      rw [step_step l (mem i b), step_step (mem i a) (Runs.shift l 𝐡), Subring.mem_center_iff.1 y.2]
    have next (i j) := Sends.next (b' := b + 𝐡 + 𝐡) (h i) (mem j _) (by simp)
    obtain ⟨x, e⟩ := glue w fun i j => Sends.eq reg (next i j) (.of_forall fun _ p q _ l => by rw [swap (mem i a) j v]; exact Sends.late (next j i) p q l)
    refine ⟨x, fun a' b' y p q l f => ?_⟩
    have m' : s ∈ (seqs σ 𝕐.all).sec ↑(b' - a') := sub_eq_sub_iff_sub_eq_sub.1 f ▸ m
    obtain ⟨r, val⟩ := (C.range_val q).ge ⟨T.act a' b' s *ᵥ C.val p (step C.module a a' y v), rfl⟩
    rw [Mx.lin_apply, mulVec_mulVec, ← T.const q q (𝕐.all.one_mem_sub b'), T.mul p q q m' fun _ => 𝕐.all.one_mem_sub b', show (fun _ => 1) * s = s from one_mul s] at val
    have p' : Cvx (a' + 𝐡).1 := p.add H.2; have q' : Cvx (b' + 𝐡).1 := q.add H.2
    refine (congrArg _ (inj fun i => C.val_injective q' ?_)).trans val
    rw [swap (f ▸ l), e, h i p' q' (Runs.shift l 𝐡) (by simpa using f), val_step q q' (mem i b'), val, T.comm p q p' q' m' (mem i a') (by simp), swap l]

theorem exists_runs : ∃ ρ : Runs σ C.module, ∀ {a b : Deg H} {s} (p : Cvx a.1) (q : Cvx b.1), s ∈ (seqs σ 𝕐.all).sec ↑(b - a) →
    ∀ v, C.val q (ρ.step a b s v) = T.act a b s *ᵥ C.val p v := by
  have each (a b : Deg H) (s) : ∃ f : C.module.obj a →ₗ[Kᵐᵒᵖ] C.module.obj b, s ∈ (seqs σ 𝕐.all).sec ↑(b - a) → ∀ v, T.Sends s v (f v) := by
    by_cases m : s ∈ (seqs σ 𝕐.all).sec ↑(b - a); swap; exact ⟨0, (absurd · m)⟩
    choose f h using T.exists_sends reg m
    exact ⟨⟨⟨f, fun v w => Sends.eq reg (h _) (.of_forall fun _ p q _ l => by simp only [LinearMap.map_add, Sends.late (h _) p q l, mulVec_add])⟩,
      fun r v => Sends.eq reg (h _) (.of_forall fun _ p q _ l => by
        simp only [RingHom.id_apply, LinearMap.map_smul, Sends.late (h _) p q l]; exact ((Mx.lin (T.act _ _ s)).map_smul r _).symm)⟩, fun _ => h⟩
  choose f h using each
  have one {a : Deg H} (v) : step C.module a a (1 : Subring.center 𝕐.Ring) v = v := by rw [Pole.step, sub_self, OneMemClass.coe_one, of_one, GrMod.act_one]; rfl
  refine ⟨⟨f, fun x y v => Sends.eq reg (h _ _ _ (add_mem x y) v) (.of_forall fun _ p q _ l => ?_),
    fun {_ b _ _ _} x y v => .symm <| Sends.eq reg (h _ _ _ ((seqs σ 𝕐.all).mul_mem_sub x y) v) ((Weak.eventually_convex b).mono fun _ c p q _ l => ?_),
    fun {a b s} m => LinearMap.ext fun v => Sends.eq (x := step C.module a b s v) reg (h _ _ _ (fun _ => m) v) (.of_forall fun k p q z l => ?_)⟩,
    fun {a _ _} p q m v => by simpa only [one] using h _ _ _ m v (z := 1) p q (𝕐.all.one_mem_sub a) (by simp)⟩
  · rw [LinearMap.map_add, LinearMap.map_add, Sends.late (h _ _ _ x v) p q l, Sends.late (h _ _ _ y v) p q l, T.add p q (Runs.shift x _) (Runs.shift y _), add_mulVec]
  · rw [Sends.late (h _ _ _ y _) c q l, Sends.late (h _ _ _ x v) p c l, mulVec_mulVec, T.mul p c q (Runs.shift x _) (Runs.shift y _)]
  rw [T.const p q (Runs.shift m _), ← val_step p q (Runs.shift m _), step_step m (Model.Over.mem_step l b), step_step (Model.Over.mem_step l a) (Runs.shift m _),
    Subring.mem_center_iff.1 z.2 s]

end Seqs

namespace Runs
variable {M : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (ρ : Runs σ M) (Z : ∀ a, Submodule Kᵐᵒᵖ (M.obj a))

def core : Generic.Part M where
  row a := ⨅ (b : Deg H) (_ : Cvx b.1) (s ∈ (seqs σ 𝕐.all).sec ↑(b - a)), (Z b).comap (ρ.step a b s)
  keeps a b x m v l := by
    simp only [Submodule.mem_comap, Submodule.mem_iInf] at l ⊢
    intro c q t k
    rw [← of_value m, ← ρ.const (value_mem m), ρ.mul (fun _ => value_mem m) k]; exact l c q _ ((seqs σ 𝕐.all).mul_mem_sub (fun _ => value_mem m) k)

variable {Z}

theorem row_core (h : ∀ ⦃b : Deg H⦄ ⦃s⦄, Cvx b.1 → s ∈ (seqs σ 𝕐.all).sec ↑(b - a) → ∀ v ∈ Z a, ρ.step a b s v ∈ Z b) (p : Cvx a.1) : (ρ.core Z).row a = Z a :=
  Submodule.ext fun v => by
    simp only [core, Submodule.mem_comap, Submodule.mem_iInf]
    refine ⟨fun k => ?_, fun i b q s m => h q m v i⟩
    have := k a p (fun _ => 1) fun _ => 𝕐.all.one_mem_sub a
    rwa [ρ.const (𝕐.all.one_mem_sub a), sub_self, of_one, GrMod.act_one] at this

theorem keeps_core {Φ : Pole 𝕐.all H} (h : ∀ (b : Deg H) (w : ℕ) v, Cvx b.1 → Pole.step M b (b + w • Φ.g) (Φ.y ^ w).1 v ∈ Z _ → v ∈ Z b) : ρ.Keeps Φ (ρ.core Z) := by
  constructor <;> simp only [core, Submodule.mem_comap, Submodule.mem_iInf]
  · exact fun a b s m v l c q t k => ρ.mul m k v ▸ l c q _ ((seqs σ 𝕐.all).mul_mem_sub m k)
  refine fun b w v l c q t k => h c w _ q ?_
  have := l (c + w • Φ.g) (Φ.convex_add q w) t (shift k _)
  rwa [← ρ.step_pow, ρ.mul ((pole σ Φ).one_mem b w) (shift k _), Subring.mem_center_iff.1 ((pole σ Φ).y ^ w).2, ← ρ.mul k ((pole σ Φ).one_mem c w), ρ.step_pow] at this

end FormsAsCovers.Summit.Prime.Strong.Runs

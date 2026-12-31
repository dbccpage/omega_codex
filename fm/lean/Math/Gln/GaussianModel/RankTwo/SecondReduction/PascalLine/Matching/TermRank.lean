import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.Matching.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.Matching.UniformTests
import Gln.GaussianModel.Foundations.Moduli.Tripod.Defs

noncomputable section
namespace RankTwoForms.Integers.Pascal.Matching
open GaussianFoundations GaussianFoundations.Moduli Maass Planes Points.Levels Lin.Sub Filter Topology Real

variable {τ : Scale} {L K : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Θ : Integers.Theta L} {O : Θ.Over} {Λ : Levels W} {ι κ : Type} [Finite ι] [Finite κ] {ε : ℝ}

namespace Test
variable (T : Test ι O Λ) (T' : Test κ O Λ) (φ : Lax L K) (a t : ℝ)

def prod : Test (ι ⊕ κ) O Λ := ⟨Sum.elim T.s T'.s, Sum.elim T.y T'.y, T.X.prod T'.X, T.left.prod T'.left, T.right.prod T'.right,
  Class.prod _ T.old T'.old, Class.prod _ T.off T'.off⟩

@[simp] theorem sub_prod : (T.prod T').sub φ a t = (T.sub φ a t).prod (T'.sub φ a t) := by
  have : kernels Λ (Sum.elim T.s T'.s) (Sum.elim T.y T'.y) (exp a) = (kernels Λ T.s T.y (exp a)).prod (kernels Λ T'.s T'.y (exp a)) := by ext; simp [kernels]
  simp only [sub_eq]; simp [prod, this, T.mem, T'.mem, Lin.Sub.prod_sup, Lin.Sub.prod_map]

def add (f : Mat κ ι) : Test ι O Λ :=
  ⟨T.s, T.y, T.X.prod ⊤, T.left, (Mat.fst + .snd).comp (T.right.prod f), Class.prod _ T.old (Class.top _), Class.prod _ T.off (Class.top _)⟩

@[simp] theorem sub_add (f : Mat κ ι) : (T.add f).sub φ a t = T.sub φ a t ⊔ .map f ⊤ := by
  simp only [sub_eq]; rw [sup_assoc, sup_eq_map (Lin.Sub.map T.right _)]; simp [add, T.mem, Class.top, Lin.Sub.prod_map, Lin.Sub.map_map]

def loss [Ranked K] (φ : Spec L K) (a t : ℝ) : ℝ := rk (T.sub (Hom.id L).toLax a t) - rk (T.sub φ.toLax a t)

theorem loss_nonneg [Ranked K] (φ : Spec L K) (a t) : 0 ≤ T.loss φ a t := sub_nonneg.2 ((rk_mono (φ.map_le ..)).trans_eq (φ.rk_eq _))

theorem loss_prod [Ranked K] (φ : Spec L K) : (T.prod T').loss φ a t = T.loss φ a t + T'.loss φ a t := by simp only [loss, sub_prod, rk_prod]; ring

end Test

variable (O Λ) in
def Natural (N : ∀ K : Lin, Lax L K → ℝ → ℝ → K.Sub ι) : Prop :=
  ∃ (ν : Type) (_ : Finite ν) (T : Test ν O Λ) (c : Mat ι ν), ∀ K φ a t, N K φ a t = (T.sub φ a t).comap c

namespace Natural
variable {N N' : ∀ K : Lin, Lax L K → ℝ → ℝ → K.Sub ι}

theorem const {X : L.Sub ι} (m : O.old.field X) (o : On Λ.sitesᶜ X) : Natural O Λ fun _ φ _ t => φ (Θ.trNorm t X) :=
  ⟨_, inferInstance, ⟨Empty.elim, 0, X, 0, (1 : Mat ι ι), m, o⟩, (1 : Mat ι ι), by simp [Test.sub_eq]⟩

theorem kernel (s) (y : ℤ) : Natural O Λ fun _ φ a _ => φ (explicit Λ (exp a) s y) := by
  have this (l) : kernels Λ (fun _ : Unit => s) (fun _ => ↑y) l = explicit Λ l s y := by ext; simp [kernels, Unique.forall_iff]
  exact ⟨_, inferInstance, ⟨fun _ => s, fun _ => y, ⊥, (1 : Mat Unit Unit), (0 : Mat Unit Unit), Class.bot _, Class.bot _⟩, (1 : Mat Unit Unit), by simp [Test.sub_eq, this]⟩

theorem comap (f : Mat κ ι) : Natural O Λ N → Natural O Λ fun K φ a t => (N K φ a t).comap f
  | ⟨_, _, T, c, h⟩ => ⟨_, inferInstance, T, c.comp f, fun _ _ _ _ => by ext; simp [h]⟩

theorem inf : Natural O Λ N → Natural O Λ N' → Natural O Λ fun K φ a t => N K φ a t ⊓ N' K φ a t
  | ⟨_, _, T, c, h⟩, ⟨_, _, T', c', h'⟩ => ⟨_, inferInstance, T.prod T', c.pair c', fun _ _ _ _ => by ext; simp [h, h']⟩

theorem sup : Natural O Λ N → Natural O Λ N' → Natural O Λ fun K φ a t => N K φ a t ⊔ N' K φ a t
  | ⟨_, _, T, c, h⟩, ⟨_, _, T', c', h'⟩ => ⟨_, inferInstance, (T.prod T').add (c.pair c'), c.pair 0, fun K _ _ _ => by
    have {ι : Type} [Finite ι] (X Y : K.Sub ι) (z) : z ∈ X ⊔ Y ↔ ∃ y ∈ Y, z - y ∈ X := by simp only [Lin.Sub.mem_sup, ← eq_sub_iff_add_eq]; grind
    ext; simp only [Test.sub_add, Lin.Sub.mem_comap, this, Lin.Sub.mem_map, exists_exists_and_eq_and]; simp [h, h', and_comm]; rfl⟩

theorem inter {N : κ → ∀ K : Lin, Lax L K → ℝ → ℝ → K.Sub ι} (h : ∀ k, Natural O Λ (N k)) : Natural O Λ fun K φ a t => .inter (N · K φ a t) := by
  have := Fintype.ofFinite κ
  suffices ∀ s : Finset κ, Natural O Λ fun K φ a t => s.inf (N · K φ a t) by convert this .univ; ext; simp
  refine Finset.cons_induction ?_ fun k _ _ H => by simpa only [Finset.inf_cons] using (h k).inf H
  simpa using const (O := O) (Λ := Λ) (ι := ι) (Class.top _) (Class.top _)

theorem left (h : Natural O Λ N) : Natural O Λ fun K φ a t => (N K φ a t).left κ := by convert inter fun k : κ => h.comap (.pull (·, k)); ext; simp

theorem right (h : Natural O Λ N) : Natural O Λ fun K φ a t => (N K φ a t).right κ := by convert inter fun k : κ => h.comap (.pull (k, ·)); ext; simp

theorem exists_rk : Natural O Λ N → ∃ (ν : Type) (_ : Finite ν) (T T' : Test ν O Λ), ∀ K [Ranked K] φ a t,
    rk (N K φ a t) = Nat.card ι - (rk (T'.sub φ a t) - rk (T.sub φ a t))
  | ⟨_, _, T, c, h⟩ => ⟨_, inferInstance, T, T.add c, fun _ _ _ _ _ => by rw [h, rk_comap, exc, Test.sub_add, sup_comm]⟩

theorem exists_loss {α : Type} {N : α → ∀ K : Lin, Lax L K → ℝ → ℝ → K.Sub ι} (h : ∀ i, Natural O Λ (N i)) (s : Finset α) :
    ∃ (ν : Type) (_ : Finite ν) (T : Test ν O Λ), ∀ i ∈ s, ∀ K [Ranked K] (φ : Spec L K) a t,
      |rk (N i K φ.toLax a t) - rk (N i L (Hom.id L).toLax a t)| ≤ T.loss φ a t := by
  induction s using Finset.cons_induction with
  | empty => obtain ⟨_, _, T, -⟩ := const (O := O) (Λ := Λ) (ι := ι) (Class.top _) (Class.top _); exact ⟨_, inferInstance, T, by simp⟩
  | cons i s _ H =>
    obtain ⟨_, _, U, H⟩ := H; obtain ⟨_, _, T, T', e⟩ := (h i).exists_rk
    refine ⟨_, inferInstance, U.prod (T.prod T'), fun j m K _ φ a t => ?_⟩
    have := U.loss_nonneg φ a t; have := T.loss_nonneg φ a t; have := T'.loss_nonneg φ a t; rw [Test.loss_prod, Test.loss_prod]
    obtain rfl | m := Finset.mem_cons.1 m
    · rw [e, e, abs_le]; unfold Test.loss at *; constructor <;> linarith
    · linarith [H j m K φ a t]

theorem eventually_rk (h : Natural O Λ N) (same : ∀ p, Θ.primes.div p = W.primes.div p) (e : 0 < ε) : ∀ᶠ η in 𝓝 0, ∀ ω, ∀ a ∈ logs, ∀ a' ∈ logs,
    |rk (N L (Hom.id L).toLax a (ω + a)) - rk (N L (Hom.id L).toLax a' (ω + a' + η))| ≤ ε := by
  obtain ⟨ν, _, T, T', h⟩ := h.exists_rk
  have (T : Test ν O Λ) : ∀ᶠ η in 𝓝 0, ∀ ω, ∀ a ∈ logs, ∀ a' ∈ logs,
      |rk (T.sub (Hom.id L).toLax a (ω + a)) - rk (T.sub (Hom.id L).toLax a' (ω + a' + η))| ≤ ε / 2 := by
    obtain ⟨δ, d, H⟩ := T.exists_dist_le (half_pos e)
    filter_upwards [eventually_abs_sub_lt 0 d] with η l ω a m a' m'
    rw [show rk (T.sub _ a _) = _ from T.rk_level same (sub_mem m' m) ω]
    exact (abs_rk_sub_le ..).trans ((dist_map_le ..).trans (H _ _ _ (by simpa using l.le)))
  filter_upwards [this T, this T'] with η u v ω a m a' m'
  replace u := abs_le.1 (u ω a m a' m'); replace v := abs_le.1 (v ω a m a' m')
  rw [h, h, abs_le]; constructor <;> linarith

theorem eval {V : Rough L ι} (m : V.In O.old.field.toClass) (o : V.In (On Λ.sitesᶜ)) (c σ) :
    Natural O Λ fun _ φ a t => ((line Unit (Λ.frame (exp a)) c).map (φ ·)).eval (V.map fun X => φ (Θ.trNorm t X)) σ := by
  have null : Natural O Λ fun _ φ a t => ((line Unit (Λ.frame (exp a)) c).map (φ ·)).null (V.map fun X => φ (Θ.trNorm t X)) :=
    sup (left (by simpa [line, Rough.map] using const (O := O) (Λ := Λ) (ι := Unit) (Class.bot _) (Class.bot _))) (right (const m.1 o.1))
  have l (t) : clamp Unit t ≤ Nat.card Unit := by simp [clamp]
  have k (t) := kernel (O := O) (Λ := Λ) ⟨_, _, le_max_left .., l t, by simp⟩
  induction σ with
  | zero => exact null
  | box p q =>
    refine sup (inf (left (inf (inf ?_ ?_) ?_)) (right (((const (m.2 _).1 (o.2 _).1).inf (const (m.2 _).2.1 (o.2 _).2.1)).inf (const (m.2 _).2.2 (o.2 _).2.2)))) null
    · have := kernel (O := O) (Λ := Λ) ⟨clamp Unit (c * p.1), 0, le_rfl, le_max_left .., by simpa using l _⟩ 0; rwa [Int.cast_zero] at this
    · have := k (c * p.2.1) 0; rwa [Int.cast_zero] at this
    · have := k (c * p.2.2) 1; rwa [Int.cast_one] at this
  | sup _ _ a b => exact a.sup b
  | inf _ _ a b => exact a.inf b

end Natural
end RankTwoForms.Integers.Pascal.Matching

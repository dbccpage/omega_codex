import Gln.GaussianModel.FormsAsCovers.Period.Local.InverseOfDirectImage
import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.FibreCompletion
import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.Fibre

noncomputable section

namespace FormsAsCovers.Period.Local
open RamanujanBound RamanujanBound.Axes Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Filtration
open PowerSeries (coeff C)

variable {P A A' ι : Type} [Ring A] [Ring A'] {Y : Space P} {d : ℕ} {F : Filtration Y d A} {w v D : P → ℝ} {t : A}

variable (F w D t) in
def Divides : Prop := ∃ p ∈ F.sec (D - w), ∃ e ∈ F.sec D, p + F.X • e = t

variable (F w) in
def IsFree : Prop := ∀ D, ∀ t ∈ F.sec D, ∀ e ∈ F.sec (w + D), t = F.X • e → ∃ e ∈ F.sec D, t = F.X • e

theorem mul_mem {U V s} (a : s ∈ F.sec U) (b : t ∈ F.sec V) (e : U + V = D := by abel) : s * t ∈ F.sec D := e ▸ F.mul a b

theorem Divides.all : Divides F w 0 1 → t ∈ F.sec D → Divides F w D t :=
  fun ⟨p, a, e, b, o⟩ m => ⟨p * t, mul_mem a m, e * t, mul_mem b m, by rw [← smul_mul_assoc, ← add_mul, o, one_mul]⟩
theorem Divides.isFree : Divides F w 0 1 → IsFree F w := fun ⟨p, a, q, b, o⟩ _ t m e k z =>
  ⟨p * e + q * t, add_mem (mul_mem a k) (mul_mem b m), by rw [smul_add, ← mul_smul_comm, ← z, ← smul_mul_assoc, ← add_mul, o, one_mul]⟩

section
variable {H : Y.Convex} {g a : Y.under H} (p : 0 ≤ g.1)
include p

theorem form_x : ((F.cox H).form g).x = F.of g 1 := ite_eq_left p

theorem dvd_iff (m : t ∈ F.sec a) : ((F.cox H).form g).x ∣ F.of a t ↔ Divides F g a t := by
  have up {s} (k : s ∈ F.sec ↑(a - g)) : s ∈ F.sec a ∧ F.of a s = ((F.cox H).form g).x * F.of (a - g) s :=
    ⟨by simpa using F.mul (F.one p) k, by simpa [form_x p] using of_mul (F.one p) k (add_sub_cancel g a)⟩
  constructor
  · intro d
    obtain ⟨_, k₀, e⟩ := exists_mem (of_mem a t) d
    obtain ⟨s, k, rfl⟩ := exists_of k₀
    have n := sub_mem m (up k).1
    obtain ⟨f, o, e⟩ := exists_X n (by simpa [e, (up k).2] using of_add n (up k).1)
    exact ⟨s, k, f, o, by simp [← e]⟩
  · rintro ⟨s, k, f, o, rfl⟩
    exact ⟨_, by rw [of_add (up k).1 (X_mem o), of_X o, add_zero, (up k).2]⟩

theorem IsFree.isRegular (h : IsFree F g) : IsRegular ((F.cox H).form g) := fun a _ m₀ z => by
  obtain ⟨t, m, rfl⟩ := exists_of m₀
  rw [form_x p, ← of_mul (F.one p) m rfl] at z
  obtain ⟨e, k, z⟩ := exists_X (g := g + a) (F.mul (F.one p) m) z
  obtain ⟨f, o, rfl⟩ := h _ t m e k (by rwa [one_mul] at z)
  exact of_X o

end

variable (F w) in
structure Equation : Prop where
  mem : F.X.1 ∈ F.sec (-w)
  inv : ∃ s ∈ F.sec w, s * F.X.1 = 1
  convex : -w ∈ Y.Convex

theorem C_mem {reg} (m : t ∈ F.sec D) : C t ∈ (F.complete reg).sec D := F.mem_complete.2 fun j => by rw [PowerSeries.coeff_C]; split; exacts [m, zero_mem _]
theorem gap_smul {reg} (s : PowerSeries A) : (F.complete reg).X • s = (C F.X.1 - .X) * s := rfl

namespace Equation
variable (h : Equation F w)
include h

theorem reg : IsLeftRegular F.X.1 := isLeftRegular_of_mul_eq_one h.inv.choose_spec.2

theorem divides_iff {t} (m : t ∈ (F.complete h.reg).sec D) : Divides (F.complete h.reg) w D t ↔ coeff 0 t ∈ F.sec (D - w) := by
  constructor
  · rintro ⟨p, a, e, b, rfl⟩
    simpa [gap_smul] using add_mem (F.mem_complete.1 a 0) (mul_mem (D := D - w) h.mem (F.mem_complete.1 b 0))
  intro k
  have n : PowerSeries.mk (fun j => coeff (j + 1) t) ∈ (F.complete h.reg).sec D := F.mem_complete.2 fun j => by simpa using F.mem_complete.1 m _
  refine ⟨_, add_mem (C_mem k) (mul_mem (C_mem h.mem) n), _, neg_mem n, .trans ?_ t.eq_X_mul_shift_add_const.symm⟩
  simp [gap_smul, sub_mul]; abel

theorem isFree : IsFree (F.complete h.reg) w := fun D t m e k z => ⟨e, F.mem_complete.2 fun j => by
  simpa [z, gap_smul, sub_mul] using sub_mem (mul_mem (D := D) h.mem (F.mem_complete.1 k (j + 1))) (F.mem_complete.1 m (j + 1)), z⟩

theorem divides_one (c : -v ∈ Y.Convex) (z : v ⊓ w = 0) : Divides (F.complete h.reg) v 0 1 := by
  have := F.skoda (s := 1) c h.convex
  simp only [← neg_inf, z, neg_zero, smul_zero, add_zero] at this
  obtain ⟨a, p, b, q, e⟩ : ∃ a ∈ F.sec (-v), ∃ b ∈ F.sec 0, a + F.X.1 * b = 1 := by
    obtain ⟨⟨a, p, b, q, f, k, e⟩, s, m, o⟩ := And.intro (this (F.one le_rfl)) h.inv
    exact ⟨a, p, s * b + f, add_mem (mul_mem m q) k, by rwa [mul_add, ← mul_assoc, ← Subring.mem_center_iff.1 F.X.2 s, o, one_mul, ← add_assoc]⟩
  have n : PowerSeries.mk (b ^ ·) ∈ (F.complete h.reg).sec 0 := F.mem_complete.2 fun j => by
    rw [PowerSeries.coeff_mk]
    induction j with
    | zero => exact (pow_zero b).symm ▸ F.one le_rfl
    | succ j ih => rw [pow_succ]; exact mul_mem ih q
  refine ⟨_, mul_mem (C_mem p) n, _, mul_mem (C_mem q) n, ?_⟩
  rw [gap_smul, sub_mul, ← add_sub_assoc, ← mul_assoc, ← add_mul, ← map_mul, ← map_add, e]
  ext (_ | j) <;> simp [pow_succ', PowerSeries.coeff_one]

end Equation

section
variable {G : ι → Filtration Y d A} {w : ι → P → ℝ} (h : ∀ i, Equation (G i) (w i))

def formal : Filtration Y d (ι → PowerSeries A) := .pi fun i => (G i).complete (h i).reg

variable (apart : Pairwise fun i j => w i ⊓ w j = 0) (i : ι)
include apart

theorem divides_formal {t} (m : t ∈ (formal h).sec D) : Divides (formal h) (w i) D t ↔ coeff 0 (t i) ∈ (G i).sec (D - w i) := by
  rw [← (h i).divides_iff (m i trivial)]
  refine ⟨fun ⟨p, a, e, b, o⟩ => ⟨p i, a i trivial, e i, b i trivial, congrFun o i⟩, fun k => ?_⟩
  have (j : ι) : Divides ((G j).complete (h j).reg) (w i) D (t j) := by
    obtain rfl | n := eq_or_ne i j
    exacts [k, ((h j).divides_one (h i).convex (apart n)).all (m j trivial)]
  choose p a e b o using this
  exact ⟨p, fun j _ => a j, e, fun j _ => b j, funext o⟩

theorem isFree_formal : IsFree (formal h) (w i) := fun D t m e k z => by
  have (j : ι) : IsFree ((G j).complete (h j).reg) (w i) := by
    obtain rfl | n := eq_or_ne i j
    exacts [(h i).isFree, ((h j).divides_one (h i).convex (apart n)).isFree]
  choose f a o using fun j => this j D _ (m j trivial) _ (k j trivial) (congrFun z j)
  exact ⟨f, fun j _ => a j, funext o⟩

end

variable (Ω : Set P) (H : Y.Convex)

def polarOn : (Y.onSet Ω).Convex := ⟨H.1 ∘ Subtype.val, _, H.2, rfl⟩
def degOn : Y.under H →+ (Y.onSet Ω).under (polarOn Ω H) := .mk' (fun g => ⟨g.1 ∘ Subtype.val, g.2.imp fun _ h => ⟨⟨_, h.1, rfl⟩, _, h.2, rfl⟩⟩) fun _ _ => rfl

variable {Ω} {F' : Filtration (Y.onSet Ω) d A'} {f : A →+* A'} (zero : F.X = 0) (mem : ∀ {D t}, t ∈ F.sec D → f t ∈ F'.sec (D ∘ Subtype.val))
include zero mem

theorem exists_map : ∃ ψ : F.Alg H →+* F'.Alg (polarOn Ω H), ∀ g : Y.under H, ∀ t ∈ F.sec g, ψ (F.of g t) = F'.of (degOn Ω H g) (f t) := by
  obtain ⟨ψ, e⟩ := Rees.exists_lift (F'.part (polarOn Ω H)) (Rees.deg (F.part H)) (degOn Ω H) (f.comp (Rees.val _)) fun _ _ m => mem (Rees.val_mem (F := F.part H) m)
  have k g t m : (Ideal.Quotient.mk (F'.ideal _)).comp ψ (Rees.of (F.part H) g t m) = F'.of (degOn Ω H g) (f t) := by
    rw [RingHom.comp_apply, e g _ (Rees.of_mem ..)]
    exact (Filtration.of_eq _).symm.trans (by rw [RingHom.comp_apply, Rees.val_of])
  refine ⟨Ideal.Quotient.lift (F.ideal H) ((Ideal.Quotient.mk _).comp ψ) fun _ m => ?_, fun g t m => by rw [of_eq m]; exact k g t m⟩
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 m
  rw [map_mul, k]
  exact mul_eq_zero_of_right _ (by simpa [zero] using of_X (F := F') (g := degOn Ω H 0) (zero_mem _))

end FormsAsCovers.Period.Local

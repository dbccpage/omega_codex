import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.WeakModuleSubquotients
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.RowExtension
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.EvenSites

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent RamanujanBound Filter Finset Tests.Filtration
open Grand.Limit (Divisors)
local notation "Cvx" => Grand.Limit.IsConvex
variable {P R : Type} [Ring R] [Divisors P] {d : ℕ} {X : Model P d} (Y : X.Over) {H : (convex P).Convex} {a b c g : Deg H} {s t : Y.Ring}

structure Pole {A : Type} [Ring A] (F : Tests.Filtration (convex P) d A) (H : (convex P).Convex) where
  g : Deg H
  cvx : Cvx g.1
  y : Subring.center A
  unit : IsUnit y
  mem : y.1 ∈ F.sec g

section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]

theorem pow_mem_of {𝔹 : Axes 𝒜 d} {z : B} {I : Ideal B} {n : ℕ} (c : ∀ y, Commute z y) (m : z ^ n ∈ Ideal.span (.range 𝔹.x)) (h : ∀ j, ∃ k : ℕ, 𝔹.x j ^ k ∈ I) : ∃ k : ℕ, z ^ k ∈ I := by
  choose k h using h
  obtain ⟨u, e⟩ := (Submodule.mem_span_range_iff_exists_fun B).1 m
  have this (N : ℕ) : ∀ (k : Fin (d + 1) → ℕ) (y : B), ∑ j, k j < N → (∀ j, 𝔹.x j ^ k j * y ∈ I) → (z ^ n) ^ N * y ∈ I := by
    induction N with | zero => simp | succ N ih => ?_
    intro k y l h
    by_cases! zero : ∃ j, k j = 0
    · obtain ⟨j, e⟩ := zero; exact I.mul_mem_left _ (by simpa [e] using h j)
    rw [pow_succ, mul_assoc]; nth_rw 2 [← e]; rw [sum_mul, mul_sum]
    refine I.sum_mem fun j _ => ?_
    rw [smul_eq_mul, mul_assoc, (((c _).pow_left n).pow_left N).left_comm]
    refine I.mul_mem_left _ (ih (Function.update k j (k j - 1)) _ ((sum_lt_sum (g := k) (by grind) ⟨j, by grind⟩).trans_le (by omega)) fun i => ?_)
    obtain rfl | ne := eq_or_ne i j
    · rw [Function.update_self, ← mul_assoc, pow_sub_one_mul (zero i)]; exact h i
    rw [Function.update_of_ne ne, ← (𝔹.central j _).left_comm]; exact I.mul_mem_left _ (h i)
  exact ⟨_, by simpa only [mul_one, ← pow_mul] using this _ k 1 (lt_add_one _) (by simpa)⟩

end

namespace Pole
section
variable {A : Type} [Ring A] {F : Tests.Filtration (convex P) d A} [F.IsWhole] (Φ : Pole F H) {s : A}

theorem pow_mem (w : ℕ) : (Φ.y ^ w).1 ∈ F.sec (w • Φ.g.1) := by
  induction w with | zero => simpa using F.one le_rfl | succ w m => rw [pow_succ, succ_nsmul]; exact F.mul m Φ.mem

theorem up {D} (k : ℕ) (m : Φ.y ^ k • s ∈ F.sec (D + k • Φ.g.1)) : ∀ᶠ w : ℕ in atTop, Φ.y ^ w • s ∈ F.sec (D + w • Φ.g.1) := (eventually_ge_atTop k).mono fun w l => by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' l
  rw [pow_add, mul_smul, add_smul, add_left_comm]; exact F.mul (Φ.pow_mem w) m

theorem onto {M : Type} [MulAction (Subring.center A) M] (w : ℕ) : Function.Surjective (Φ.y ^ w • · : M → M) := (Φ.unit.pow w).smul_bijective.2

theorem convex_add {D} (c : Cvx D) (w : ℕ) : Cvx (D + w • Φ.g.1) := c.add ((convex P).Convex.nsmul_mem Φ.cvx w)

def away : Tests.Filtration (convex P) d A where
  sec D := ⟨⟨⟨{s | ∀ᶠ w : ℕ in atTop, Φ.y ^ w • s ∈ F.sec (D + w • Φ.g.1)}, fun x y => (x.and y).mono fun _ k => by rw [smul_add]; exact add_mem k.1 k.2⟩, by simp⟩,
    fun x => Eventually.mono x (by simp)⟩
  one p := Φ.up 0 (by simpa using F.one p)
  mul {D D' _ _} x y := by
    obtain ⟨⟨k, x⟩, l, y⟩ := And.intro (Eventually.exists x) (Eventually.exists y)
    exact Φ.up (k + l) (by rw [add_smul, add_add_add_comm, pow_add, ← smul_mul_smul_comm]; exact F.mul x y)
  X := 0
  mem := zero_mem _
  IsChart _ _ := True
  params {L} h := by
    obtain ⟨x, -, mem, ex⟩ := F.params h
    simp only [IsWhole.zero (F := F), zero_smul, add_zero] at ex
    refine ⟨x, trivial, fun i => Φ.up 0 (by simpa using mem i), fun Q q c _ m _ z => ?_⟩
    obtain ⟨w, m⟩ := (eventually_all.2 m).exists
    obtain ⟨b, _, k, -, e⟩ := ex _ (Φ.convex_add q w) (Φ.y ^ w • c) 0 (fun T => add_right_comm Q .. ▸ m T) (fun _ => zero_mem _) (by simp [z])
    obtain ⟨b, rfl⟩ := Φ.onto w b
    exact ⟨b, 0, fun T => Φ.up w (add_right_comm Q .. ▸ k T), fun _ => zero_mem _, by simpa [(Φ.unit.pow w).smul_left_cancel] using e⟩
  skoda {U V s} u v m := by
    obtain ⟨w, m⟩ := ((tendsto_id.const_mul_atTop' d.succ_pos).eventually m).exists
    have sup : (U + w • Φ.g.1) ⊔ (V + w • Φ.g.1) = U ⊔ V + w • Φ.g.1 := (sup_add ..).symm
    obtain ⟨a, x, b, y, _, -, e⟩ := F.skoda (s := Φ.y ^ ((d + 1) * w) • s) (Φ.convex_add u w) (Φ.convex_add v w) (by rwa [sup, smul_add, smul_smul])
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (Φ.onto ((d + 1) * w) a) (Φ.onto ((d + 1) * w) b)
    have up (D) : D + w • Φ.g.1 + d • (U ⊔ V + w • Φ.g.1) = D + d • (U ⊔ V) + ((d + 1) * w) • Φ.g.1 := by module
    rw [sup, up] at x y
    exact ⟨a, Φ.up _ x, b, Φ.up _ y, 0, zero_mem _, by simpa [IsWhole.zero (F := F), -smul_add, ← smul_add, (Φ.unit.pow _).smul_left_cancel] using e⟩

instance : Φ.away.IsWhole := ⟨rfl⟩

theorem mem_away {D} : s ∈ Φ.away.sec D ↔ ∀ᶠ w : ℕ in atTop, Φ.y ^ w • s ∈ F.sec (D + w • Φ.g.1) := .rfl

theorem le {D} (m : s ∈ F.sec D) : s ∈ Φ.away.sec D := Φ.up 0 (by simpa)

theorem exists_inv (w : ℕ) : ∃ t ∈ Φ.away.sec ↑(-(w • Φ.g)), t * (Φ.y ^ w).1 = 1 := (Φ.onto w (1 : A)).imp fun t (e : _ • t = 1) =>
  ⟨Φ.up w (by simpa [e] using F.one le_rfl), (Subring.mem_center_iff.1 (Φ.y ^ w).2 t).trans e⟩

attribute [irreducible] away

theorem one_mem (b : Deg H) (w : ℕ) : (Φ.y ^ w).1 ∈ F.sec ↑(b + w • Φ.g - b) := by rw [add_sub_cancel_left]; exact Φ.pow_mem w

theorem late (m : s ∈ Φ.away.sec ↑(b - a)) : ∀ᶠ w : ℕ in atTop, (Φ.y ^ w).1 * s ∈ F.sec ↑(b + w • Φ.g - a) := (Φ.mem_away.1 m).mono fun _ k => by rwa [add_sub_right_comm]

variable (M : GrMod (F.deg H) (ModuleCat.{0} R))

def step (a b : Deg H) (s : A) : M.obj a →ₗ[R] M.obj b := (M.act a b (F.of (b - a) s)).hom

def Inverts : Prop := ∀ (b : Deg H) (w : ℕ), Function.Bijective (step M b (b + w • Φ.g) (Φ.y ^ w).1)

variable {M}

theorem step_step {t : A} (m : s ∈ F.sec ↑(b - a)) (k : t ∈ F.sec ↑(c - b)) (v) : step M b c t (step M a b s v) = step M a c (t * s) v := by
  rw [step.eq_def M a c, of_mul k m (sub_add_sub_cancel ..), Generic.act_comp M (of_mem (b - a) s)]; rfl

def Divides (z : Axes.Form (F.deg H)) : Prop := F.value z.x ∈ Subring.center _ ∧ ∃ t ∈ Φ.away.sec ↑(-z.g), F.value z.x * t = 1

end

end Pole

variable (H) in
theorem axes_central (i) : ∃ z : Subring.center Y.Ring, Y.all.value ((Y.all.axes H).x i) = z :=
  let ⟨y, _, sec, same⟩ := (Y.all.exists_params (g' := Tests.Space.polar H) H.2).choose_spec.2.1; ⟨y i, (congrArg _ (same i)).trans (value_of (sec i))⟩

end FormsAsCovers.Summit.Prime.Strong

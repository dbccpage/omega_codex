import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.ChartSubmodules

noncomputable section
namespace FormsAsCovers.Summit.Robustness
open GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks Set
open QuaternionForms (Gauge consts)
open Grand.Variety (ev od)
open FormsAsCovers.Blur.True (IsScalar)
open scoped ENNReal NNReal

variable {R Λ ι : Type} [Sections R] [Ring Λ] {G : Gauge Λ}
open Ambient (self)

variable (R) in
structure Atlas (k l j : ℕ) extends Scheme R k l where
  C : Chart R j
  ϑ : Powers R
  𝓡 : Graded ℚ R
  π : ℚ → ℚ → R → consts R
  (T τ B : ℚ)
  𝔞 : Set (ℚ × R)
  (L s s' : R)
  rep : IsRep 𝓡 π
  powers {t : ℚ} : 0 ≤ t → ϑ t ∈ 𝓡.sec t
  order : 0 < w ∧ 2 * w < ω ∧ ω ≤ τ ∧ 0 ≤ T ∧ T + ω ≤ τ
  kills : ∀ p ∈ 𝔞, p.2 ∈ (sections R).sec p.1 ∧ L * p.2 = 0
  chart {t : ℚ} : t ≤ τ → C.L t = ϑ (t - ω) * (L * π t (τ + 2 * ω) (ϑ (τ + 2 * ω - t)))

namespace Atlas
variable {k l l' j : ℕ} (X : Atlas R k l j) (Y : Space R) {a b c t T : ℚ} {x y z : R} {ε δ : ℝ≥0∞} {A : Ambient R Λ} {m : ℝ≥0} {Z : ℚ → Submodule Λ A.V} {𝒢 : Finset ℚ}

def up (t : ℚ) : R := X.π t (X.τ + 2 * X.ω) (X.ϑ (X.τ + 2 * X.ω - t))

def basis : R := X.up X.ω * X.π (X.ω - 2 * X.w) X.ω (od (X.s * X.s')) * X.C.E 0 0

abbrev lat (x : R) (T : ℚ) : Submodule Y.Λ Y.Amb := (self Y).lat X.ϑ (self Y).Γ x T

abbrev null : Submodule Y.Λ Y.Amb := Ambient.null X.ϑ Y X.𝔞 X.B

theorem mul {d e} (h : x ∈ X.𝓡.sec d) (k : y ∈ X.𝓡.sec e) (p : d = c - b := by ring) (q : e = b - a := by ring) : (X.π b c x : R) * X.π a b y = X.π a c (x * y) :=
  congrArg Subtype.val (X.rep.mul (p ▸ h) (q ▸ k)).symm

theorem up_mul {d} (p : 0 ≤ d) (l : b ≤ X.τ + 2 * X.ω) (e : d = b - a := by ring) : X.up b * X.π a b (X.ϑ d) = X.up a := by
  rw [up, X.mul (X.powers (sub_nonneg.2 l)) (X.powers p) rfl e, e, X.ϑ.mul (c := X.τ + 2 * X.ω - a), up]

theorem basis_const : X.basis ∈ consts R := mul_mem (mul_mem (X.π ..).2 (X.π ..).2) (X.C.const ..).1

theorem im_chart (l : t ≤ X.τ) {e} (eq : a + X.ω = t + T + e := by ring) : A.im (X.ϑ a) (A.lat X.ϑ Z (X.L * (X.up t * x * X.ϑ (-e))) T) = A.im (X.C.L t * x) (Z T) := by
  rw [A.im_lat, X.chart l, (X.ϑ.comm ..).eq]; simp only [mul_assoc]; rw [X.ϑ.mul (c := t - X.ω) (by linarith), (X.ϑ.comm ..).eq, up]

theorem im_chart' (l : t ≤ X.τ) (eq : a + X.ω = t + T := by ring) : A.im (X.ϑ a) (A.lat X.ϑ Z (X.L * (X.up t * x)) T) = A.im (X.C.L t * x) (Z T) := by
  simpa using X.im_chart (A := A) (Z := Z) (x := x) (a := a) (T := T) (e := 0) l (by simpa)

structure Close (D v : ℚ) (σ : R) (r : ProportionalRows R l') (δ : ℝ≥0∞) : Prop where
  pos : 0 ≤ D
  den : od σ ∈ X.𝓡.sec v ∧ shared r.σ ∈ (sections R).sec X.w
  num (i : Fin l') : od (r.q i) ∈ X.𝓡.sec (D + v) ∧ shared (r.p i) ∈ (sections R).sec (D + X.w)
  near {t T : ℚ} : t ≤ X.τ + 2 * X.ω → T ≤ X.τ + 2 * X.ω → Y.G (⨆ i, X.lat Y (X.up t * (X.π (t - (D + v)) t (od (r.q i)) * (X.ϑ D * shared r.σ) -
    X.π (t - (D + v)) t (X.ϑ D * od σ) * shared (r.p i)) * X.ϑ (-(D + X.w))) T) (X.null Y) ≤ δ

structure Good (𝓣 : Set ℚ) (ε : ℝ≥0∞) : Prop where
  empty {t : ℚ} : t ≤ 0 → Y.Γ t = ⊥ ∧ (X.π t t 1 : R) = 0
  basis : X.L * X.basis = X.C.E 0 0
  row : X.Close Y X.T X.w X.s X.row (ε / (j + 1))
  lifts : ∀ t ∈ 𝓣, X.Close Y (t - X.ω) (2 * X.w) (X.s * X.s') (X.lifts t) (ε / (j + 1))
  factor : ∀ t ∈ 𝓣, ∀ i, ∃ q ∈ X.𝓡.sec (t - X.ω + X.w), od ((X.lifts t).q i) = od X.s * q ∧
    ∀ {a b d}, X.ϑ d * q ∈ X.𝓡.sec (b - a) → ∀ n, Commute (X.π a b (X.ϑ d * q)).1 (shared (X.row.p n))
  grid {n : ℕ} : n * X.ω ∈ Icc X.ω (X.τ + 2 * X.ω) → n * X.ω ∈ 𝓣
  fills : ∀ t ∈ 𝓣, ∀ T ∈ 𝓣, Y.G ((self Y).Γ (t - X.ω + T)) (⨆ i, (self Y).im (shared ((X.lifts t).p i)) ((self Y).Γ (T - X.w))) ≤ ε
  fill : X.l' * Y.G ((self Y).Γ (X.T + X.ω)) (X.reach (self Y) X.row) ≤ ε
  upper {t T T' : ℚ} : t ∈ Icc X.ω (X.τ + 2 * X.ω) → T ∈ Icc X.ω (X.τ + X.ω) → t + T ≤ T' + 6 * X.ω → Y.G (X.lat Y (X.up t) T) (X.null Y) ≤ (Y.G (Y.Γ T') ⊥ + ε) / (j + 1)
  step {T T' : ℚ} : T ≤ X.τ → T' ∈ Icc (T - X.ω) T → Y.G (X.lat Y 1 T) (X.lat Y 1 T') ≤ ε
  even {a b : ℚ} {s : R} : ev s ∈ X.𝓡.sec (b - a) → ∀ z, Commute (X.π a b (ev s)).1 (ev (od z))
  mem (r i : Fin k) : od (X.eqs.q r i) ∈ X.𝓡.sec (X.eqs.deg r)
  rels {t : ℚ} : t ≤ X.τ → Y.G (⨆ r, X.lat Y (X.up t * X.eqs.row X.π t r * X.ϑ (-X.eqs.deg' r)) (X.ω - X.eqs.deg' r)) (X.null Y) ≤ ε / (j + 1)

variable {X Y}

theorem transfer (h : A.IsThick G Y 𝒢 m Z) (two : 𝒢.card ≤ 2) {κ : Type} [Finite ι] [Finite κ] {x : κ → R} {y : ι → R} {T : κ → ℚ} {t : ι → ℚ} (mx : ∀ i, X.ϑ.IsAffine (x i))
    (my : ∀ i, X.ϑ.IsAffine (y i)) (le : ∀ g ∈ 𝒢, Y.G (⨆ i, X.lat Y (x i) (T i - g)) ((⨆ i, X.lat Y (y i) (t i - g)) ⊔ X.null Y) ≤ δ) (a) :
    G (⨆ i, A.im (X.ϑ a) (A.lat X.ϑ Z (X.L * x i) (T i))) (⨆ i, A.im (X.ϑ a) (A.lat X.ϑ Z (X.L * y i) (t i))) ≤ m * (2 * δ) := by
  simp only [← Submodule.map_iSup]; grw [G.map_le, Ambient.transfer h.thick X.kills mx my le, two]; rfl

theorem Close.moves {D v σ} {r : ProportionalRows R l'} (h : X.Close Y D v σ r δ) (free : A.IsThick G Y {0} m A.Γ) (l : t ≤ X.τ) :
    X.Moves G A r (fun i => X.C.L t * X.π (t - (D + v)) t (od (r.q i))) (X.C.L (t - D) * X.π (t - (D + v)) (t - D) (od σ)) (m * (2 * (δ + δ))) := by
  obtain ⟨_, _, _, _⟩ := X.order; have p := h.pos
  have := transfer (X := X) (δ := δ + δ) (T := fun _ => X.ω - X.w) (y := Empty.elim) (t := 0) free (by simp) (fun i => X.ϑ.isAffine (const_mul_mem (X.π ..).2
    (sub_mem (const_mul_mem (X.π ..).2 (Graded.mul_mem _ (X.ϑ.mem p) h.den.2)) (const_mul_mem (X.π ..).2 (h.num i).2)))) nofun
      (by simpa [-neg_add_rev, up] using le_add_right (c := δ) (h.near (t := t) (T := X.ω - X.w) (by linarith) (by linarith))) t
  rw [iSup_of_empty (ι := Empty)] at this
  refine le_of_eq_of_le (congrArg (G · ⊥) (iSup_congr fun i => .symm ((A.im_lat ..).trans (congrArg (A.im · _) ?_)))) this
  dsimp only; rw [X.chart l, X.chart (t := t - D) (by linarith), ← up, ← up,
    ← X.up_mul (a := t - D) (b := t) p (by linarith), ← X.mul (b := t - D) (X.powers p) h.den.1, ← X.ϑ.mul (a := t - D - X.ω) (b := D) (c := t - X.ω),
    ← mul_assoc X.L, mul_assoc _ (X.ϑ _), X.ϑ.mul (c := t - D - X.ω), ← (X.ϑ.comm ..).eq]
  simp only [mul_sub, mul_assoc, (X.ϑ.comm D _).left_comm]

theorem Moves.mul {r : ProportionalRows R l'} {q} (h : X.Moves G A r q z δ) (c : y ∈ consts R) (comm : ∀ s, Commute y (shared s)) : X.Moves G A r (q · * y) (z * y) δ :=
  (G.mono_left (iSup_mono fun i => by rw [(comm _).right_comm, (comm _).right_comm, ← sub_mul]; exact (A.holds c _).le _)).trans h

theorem coker_le (free : A.IsThick G Y {0} m A.Γ) {f : ι → R} {a : ι → ℚ} (c : x ∈ consts R) (mem : ∀ i, f i ∈ (sections R).sec (t - a i)) :
    G (A.im x (A.Γ t)) (⨆ i, A.im (f i) (A.Γ (a i))) ≤ m * Y.G ((self Y).im x ((self Y).Γ t)) (⨆ i, (self Y).im (f i) ((self Y).Γ (a i))) := by
  have := free.thick.le (Ω := Unit) (Gen := {(0, fun _ => x)}) (Rel := range fun i => (t - a i, fun _ => f i)) t (by
    rintro _ (rfl | ⟨i, rfl⟩) _; exacts [by simpa [sections] using const_mem c, mem i])
  simp only [SubquotientModule₂.span, spanOf, iSup_singleton, iSup_range, Finset.sum_singleton, sub_zero, sub_sub_cancel, Pi.bot_apply, Submodule.pi_univ_bot, sup_bot_eq] at this
  refine le_trans (le_trans (le_of_eq ?_) (G.map_le (.proj ()) ..)) (this.trans (mul_le_mul_right (le_trans (le_of_eq ?_) (Y.G.map_le (.pi fun _ : Unit => .id) ..)) _)) <;>
    simp only [Submodule.map_iSup, ← Submodule.map_comp] <;> rfl

namespace Good
variable {𝓣 : Set ℚ} (h : X.Good Y 𝓣 ε)
include h

theorem moves {D T} (mD : D + X.ω ∈ 𝓣) (mT : T ∈ 𝓣) (a : D + X.ω ≤ X.τ + 2 * X.ω) (b : T ≤ X.τ + X.ω) : Y.G (X.lat Y X.basis (D + T))
    ((⨆ i, X.lat Y (X.up (D + X.ω) * X.π (X.ω - 2 * X.w) (D + X.ω) (od ((X.lifts (D + X.ω)).q i)) * X.C.E 0 0) T) ⊔ X.null Y) ≤ ε / (j + 1) + ε / (j + 1) := by
  obtain ⟨_, _, _, _⟩ := X.order
  have fills := h.fills _ mD _ mT; have close := h.lifts _ mD
  rw [add_sub_cancel_right] at fills close; generalize X.lifts (D + X.ω) = r at *
  have near := close.near (T := T - X.w) a (by linarith)
  rw [show D + X.ω - (D + 2 * X.w) = X.ω - 2 * X.w by ring, ← X.mul (b := X.ω) (X.powers close.pos) close.den.1] at near
  simp only [mul_sub, ← mul_assoc, X.up_mul (a := X.ω) close.pos a] at near
  have comm := aside_shared (X.C.const 0 0).2
  rw [Atlas.basis]; generalize X.up X.ω * _ = u at *
  refine near_trans ((Y.G.mono_left ?_).trans ((Y.G.map_le ((self Y).act (u * X.ϑ (-(D + T)))) ..).trans (X.C.corner_le (A := self Y) (fun _ _ => (self Y).holds (X.C.const ..).1 _)
    (fun _ _ => .iSup fun _ => ((self Y).holds (X.C.const ..).1 _).im (aside_shared (X.C.const ..).2 _)) fills))) ((Y.G.mono_left ?_).trans
      ((near_sup (A := self Y) (Y.G.eq_zero le_sup_left).le ((Y.G.anti_right le_sup_right).trans near)).trans_eq (zero_add _)))
  · exact le_of_eq (.trans (by rw [(X.ϑ.comm ..).right_comm]; rfl) ((self Y).im_mul ..))
  simp only [Submodule.map_iSup, ← iSup_sup_eq]
  refine iSup_mono fun i => ?_
  rintro _ ⟨_, ⟨_, ⟨ξ, m, rfl⟩, rfl⟩, rfl⟩
  refine mem_of_eq_of_mem ?_ (Submodule.sub_mem_sup ⟨_, (self Y).maps (b := T) (by rw [sub_sub_cancel]; exact close.den.2) ξ m, rfl⟩ ⟨_, (self Y).holds (X.C.const 0 0).1 _ ξ m, rfl⟩)
  simp only [(self Y).act_mul, ← LinearMap.sub_apply, ← map_sub]; congr 2
  rw [← X.ϑ.mul (a := -(D + X.w)) (b := -(T - X.w)) (c := -(D + T)), ← X.ϑ.mul (a := D + -(D + X.w)) (b := -(T - X.w)) (c := -T), ← X.ϑ.mul (a := D) (b := -(D + X.w)) rfl]
  simp only [sub_mul, mul_assoc, (X.ϑ.comm _ (X.C.E 0 0)).eq, (X.ϑ.comm _ (shared _)).eq, (X.ϑ.comm _ (X.C.E 0 0)).left_comm, (X.ϑ.comm _ (shared _)).left_comm, (comm _).left_comm, sub_sub_cancel]

theorem lattices : Lattices (Fin X.l') X.ϑ Y (X.null Y) X.up X.basis
    (fun t => (fun y : consts R => X.π (t - X.w) t (od X.s) * y * X.C.E 0 0) '' {y | ∀ n, Commute y.1 (shared (X.row.p n))}) X.ω X.τ (ε / (j + 1) + ε / (j + 1)) := by
  obtain ⟨_, _, _, _⟩ := X.order
  have st (T a b) : (self Y).Holds (X.lat Y 1 T) (X.C.E a b) := ((self Y).holds (X.C.const ..).1 _).im (.mul_right (.one_right _) (X.ϑ.comm ..).symm)
  refine ⟨by linarith, fun {t} l => ⟨(h.empty l).1, ?_⟩, fun l k => ⟨_, (X.π ..).2, X.up_mul (sub_nonneg.2 l) k rfl⟩, fun _ => ⟨0, by simp, by simp⟩,
    fun _ => image_subset_iff.2 fun y _ => mul_mem (mul_mem (X.π ..).2 y.2) (X.C.const ..).1, fun {t T T'} a b c => (h.upper a b c).trans ?_, fun a b => le_add_right ?_, fun {k n t} a b => ?_⟩
  · rw [← X.up_mul (a := t) (b := t) le_rfl (by linarith), AddChar.map_zero_eq_one, (h.empty l).2, mul_zero]
  · rw [ENNReal.add_div]; refine add_le_add ((X.C.le_corner (A := self Y) fun _ _ => (self Y).holds (X.C.const ..).1 T').trans
      (le_trans (Y.G.mono (le_of_eq ?_) ?_) ((Y.G.map_le ((self Y).act (X.ϑ T')) ..).trans (Y.G.map_le ((self Y).act X.L) ..)))) le_self_add
    · rw [← Ambient.im, ← Ambient.im, ← Ambient.lat_mul, h.basis, Ambient.im_lat]; simp
    simp only [null, Ambient.null, Submodule.map_iSup]
    exact iSup₂_le fun p m => (Submodule.map_mono ((self Y).lat_mul ..).ge).trans (by rw [← mul_assoc, (X.kills p m).2, Ambient.lat, zero_mul, zero_mul, Ambient.im_zero]; simp)
  · have e (T) : X.lat Y X.basis T = (self Y).im (X.up X.ω * X.π (X.ω - 2 * X.w) X.ω (od (X.s * X.s'))) ((self Y).im (X.C.E 0 0) (X.lat Y 1 T)) := by
      rw [← Ambient.lat_mul, ← Ambient.lat_mul, mul_one]; rfl
    exact (congrArg₂ Y.G.of (e _) (e _)).trans_le <|
      (Y.G.map_le ((self Y).act (X.up X.ω * X.π (X.ω - 2 * X.w) X.ω (od (X.s * X.s')))) ..).trans (X.C.corner_le (st _) (st _) (h.step a b))
  have : 0 ≤ k * X.ω := mul_nonneg k.cast_nonneg (by linarith)
  have mk : k * X.ω + X.ω ∈ 𝓣 := by simpa [add_mul] using h.grid (n := k + 1) (by push_cast; constructor <;> linarith [a.1, a.2])
  choose q mq eq comm using h.factor _ mk
  have p := sub_nonneg.2 a.1
  have mx (i) := X.𝓡.mul_mem (X.powers p) (mq i)
  refine ⟨_, fun i => ⟨X.π (X.ω - 2 * X.w) (t - X.w) (X.ϑ (t - (k * X.ω + X.ω)) * q i), comm i (by convert mx i using 2; ring), rfl⟩, ?_⟩
  convert h.moves mk (h.grid ⟨b.1, by linarith [b.2]⟩) (a.1.trans a.2) b.2 using 5 with i
  dsimp only
  rw [← X.up_mul (a := k * X.ω + X.ω) p a.2 rfl, mul_assoc (X.up t), X.mul (X.powers p) ((h.lifts _ mk).num i).1, X.mul h.row.den.1 (mx i), eq, (X.ϑ.comm ..).left_comm, mul_assoc]

theorem im_basis (t) : A.im (X.ϑ t) (A.lat X.ϑ Z (X.L * X.basis) t) = A.im (X.C.E 0 0) (Z t) := by simp [A.im_lat, h.basis]

theorem into (z : A.IsThick G Y 𝒢 m Z) (sub : 𝒢 ⊆ {0, X.T}) (a : t ≤ X.τ) (b : T ≤ X.τ) :
    G (A.im (X.C.L t) (Z T)) (A.im (X.C.E 0 0) (Z (t + T - X.ω))) ≤ 8 * m * (ε / (j + 1)) := by
  obtain ⟨_, _, le, p, _⟩ := X.order
  have := transfer (X := X) (δ := ε / (j + 1) + ε / (j + 1) + (ε / (j + 1) + ε / (j + 1)))
    (x := fun _ : Unit => X.up t * 1) (y := fun _ : Unit => X.basis) (T := fun _ => T) (t := fun _ => t + T - X.ω) z ((Finset.card_le_card sub).trans Finset.card_le_two)
    (fun _ => X.ϑ.const (X.π .. * 1).2) (fun _ => X.ϑ.const X.basis_const) (fun g m => by
      rw [iSup_const, iSup_const, mul_one, show t + T - X.ω - g = t + (T - g) - X.ω by ring]; exact h.lattices.into le a (by have := sub m; grind)) (t + T - X.ω)
  rw [iSup_const, iSup_const, h.im_basis, X.im_chart' a, mul_one] at this; exact this.trans_eq (by ring)

theorem link (free : A.IsShort G Y m) (l : t ≤ X.τ) (mem : ∀ s ∈ X.few, shared s ∈ (sections R).sec (X.ω - X.e))
    (upper : Y.G (X.top (self Y) X.π t) (X.rels (self Y) X.π t) ≤ (Y.G (Y.Γ t) ⊥ + ε) / (j + 1))
    (few : Y.G (X.lat Y (X.up t) X.ω) ((⨆ s : X.few, X.lat Y (X.up t * shared s.1 * X.ϑ (-(X.ω - X.e))) X.e) ⊔ X.null Y) ≤ ε / (j + 1)) (le : 8 * m * (ε / (j + 1)) ≤ δ) :
    Link X.toScheme X.C A G Y X.π (fun t => X.π (t - X.w) t (od X.s)) X.T m δ t := by
  obtain ⟨_, _, _, p, _⟩ := X.order
  have thick : A.IsThick G Y {0} m A.Γ := ⟨free.thick, le_rfl⟩
  have le₄ : m * (2 * (ε / (j + 1) + ε / (j + 1))) ≤ δ := le_self_add.trans (le_of_eq_of_le (show _ + 4 * m * (ε / (j + 1)) = _ by ring) le)
  have le₂ : m * (2 * (ε / (j + 1))) ≤ δ := le_trans (by gcongr; exact le_self_add) le₄
  have le₁ : m * (ε / (j + 1)) ≤ δ := le_trans (by rw [two_mul]; gcongr; exact le_self_add) le₂
  have row (r) : X.eqs.row X.π t r ∈ (sections R).sec (X.eqs.deg' r) := sum_mem fun i _ => const_mul_mem (X.π ..).2 (Image.move_mem _ (Image.move_mem _ (Image.move_mem _ (X.eqs.mem' r i))))
  refine ⟨?_, fun z g m => ?_, ?_, by simpa only [sub_sub] using! le_trans (h.row.moves thick l) le₄, ?_, ?_, iSup_le fun r => ?_, ?_,
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (Y.ne_top (Submodule.map_le_iff_le_comap.2 ((self Y).holds (X.C.const 0 0).1 t))))
      ((G.anti_right (by simp)).trans (coker_le (f := Empty.elim) (a := 0) thick (X.C.const 0 0).1 nofun)), ⟨iSup₂_le fun s m => Submodule.map_le_iff_le_comap.2 (A.maps (mem s m)), ?_⟩, thick,
    ⟨free.thick.1, fun _ _ _ _ t m => (free.thick.le t m).trans (by gcongr; simp)⟩, le_rfl⟩
  · have := X.up_mul (a := t) (b := t) le_rfl (by linarith)
    rw [AddChar.map_zero_eq_one, up] at this; simp only [X.chart l, mul_assoc, this]
  · simpa [← add_assoc] using (h.into z subset_rfl (t := t - g) (T := g + X.ω) (by grind) (by grind)).trans le
  · have this (g) := h.lattices.onto (t := min (t - g) X.τ) (by linarith) (min_le_right ..)
    choose _ y onto using this; choose y comm e using y
    refine ⟨y, comm, fun 𝒢 sub Z z => ?_⟩
    have low {g} (m : g ∈ 𝒢) : t - g ≤ X.τ := by have := sub m; grind
    have := transfer (X := X) (x := fun _ : Unit => X.basis) (y := fun i : 𝒢 × Fin X.l' => X.up (t - i.1) * (X.π (t - i.1 - X.w) (t - i.1) (od X.s) * y i.1 i.2 * X.C.E 0 0)) (T := fun _ => t)
      (t := fun i => i.1 + X.ω) z ((Finset.card_le_card sub).trans Finset.card_le_two) (fun _ => X.ϑ.const X.basis_const)
      (fun _ => X.ϑ.const (mul_mem (X.π ..).2 (mul_mem (X.π .. * y ..).2 (X.C.const ..).1))) (fun g m => le_trans (by
        simp only [← e, min_eq_left (low m), iSup_const]
        exact Y.G.anti_right (sup_le_sup_right (iSup_le fun i => le_iSup_of_le (⟨g, m⟩, i) (by rw [add_sub_cancel_left])) _)) (onto g)) t
    rw [iSup_const, h.im_basis] at this
    refine (G.anti_right (iSup_le fun i => le_iSup₂_of_le i.1.1 i.1.2 (le_iSup_of_le i.2 ?_))).trans (this.trans (le_of_eq_of_le (by ring) le))
    rw [X.im_chart' (low i.1.2)]; simp only [mul_assoc, le_rfl]
  · have := coker_le (x := 1) (t := X.T + X.ω) (a := fun _ => X.ω - X.w) thick (one_mem _) fun i => by convert (h.row.num i).2 using 2; ring
    simp only [Ambient.im, map_one, Module.End.one_eq_id, Submodule.map_id] at this
    refine le_trans ?_ le₁; rw [← mul_div_assoc, ← mul_div_assoc]; gcongr ?_ / _; exact (mul_le_mul_right this _).trans ((mul_left_comm ..).trans_le (mul_le_mul_right h.fill _))
  · have := transfer (X := X) (δ := ε / (j + 1)) (T := (X.ω - X.eqs.deg' ·)) (y := Empty.elim) (t := 0) thick (by simp)
      (fun r => X.ϑ.isAffine (x := X.up t * _) (const_mul_mem (X.π ..).2 (row r))) nofun (by simpa using h.rels l) t
    refine le_trans (G.mono ((Submodule.map_iSup ..).trans_le (iSup_mono fun r => ?_)) (by simp)) (this.trans le₂)
    rw [X.im_chart l, A.im_mul]
  · have : X.π t t 1 * X.eqs.row X.π t r = X.eqs.row X.π t r := by
      simp only [Stencil.row, Finset.mul_sum, ← mul_assoc, fun i => X.mul (c := t) (b := t) (a := t - X.eqs.deg r) X.𝓡.one_mem (h.mem r i), one_mul]
    rintro _ ⟨ξ, m, rfl⟩; exact ⟨_, A.maps (b := X.ω) (by rw [sub_sub_cancel]; exact row r) ξ m, by rw [A.act_mul, this]⟩
  · obtain ⟨n, less, free⟩ := free
    replace le₁ : n * (ε / (j + 1)) ≤ δ := by grw [less, le₁]
    refine (coker_le ⟨free.thick, le_rfl⟩ (X.π ..).2 fun r => by rw [sub_sub_cancel]; exact row r).trans ((mul_le_mul_right upper _).trans ?_)
    grw [ENNReal.add_div, mul_add, le₁, ← mul_div_assoc, free.len, X.C.le_corner fun _ _ => A.holds (X.C.const ..).1 _]
  have := transfer (X := X) (δ := ε / (j + 1)) (x := fun _ : Unit => X.up t * 1) (T := fun _ => X.ω) (t := fun _ => X.e) thick (by simp) (fun _ => X.ϑ.const (X.π .. * 1).2)
    (fun s : X.few => X.ϑ.isAffine (x := X.up t * _) (const_mul_mem (X.π ..).2 (mem s s.2))) (by simpa [-neg_sub] using few) t
  rw [iSup_const, X.im_chart' l, mul_one] at this
  refine (G.anti_right (iSup_le fun s => ?_)).trans (this.trans le₂)
  rw [X.im_chart l, A.im_mul]; exact Submodule.map_mono (le_iSup₂_of_le s.1 s.2 le_rfl)

theorem liftable {Rel : ℚ → Submodule Λ A.V} (thick : A.IsThick G Y {0} m A.Γ) (mt : t ∈ 𝓣) (l : t ≤ X.τ) (sub : Rel t ≤ A.Γ t) (holds : ∀ a b, A.Holds (Rel t) (X.C.E a b))
    (le : 8 * m * (ε / (j + 1)) ≤ δ) : Liftable X.toScheme X.C A G X.π Rel δ t := by
  obtain ⟨_, _, low, _⟩ := X.order
  have close := h.lifts t mt
  refine ⟨sub, holds, ?_, ?_, ?_⟩
  · have := le_trans (Moves.mul (close.moves thick l) (X.C.const 0 0).1 (aside_shared (X.C.const ..).2)) (le_self_add.trans (le_of_eq_of_le (show _ + 4 * m * (ε / (j + 1)) = _ by ring) le))
    rw [sub_sub_cancel, show t - (t - X.ω + 2 * X.w) = X.ω - 2 * X.w by ring, X.chart low, sub_self, AddChar.map_zero_eq_one, one_mul, mul_assoc X.L, mul_assoc X.L, ← up, ← Atlas.basis, h.basis] at this
    simpa only [Scheme.Moves, mul_assoc] using this
  · have := coker_le (x := 1) (t := t) (a := fun _ => X.ω - X.w) thick (one_mem _) fun i => by convert (close.num i).2 using 2; ring
    have fills := h.fills t mt X.ω (by simpa using h.grid (n := 1) (by simp; linarith))
    simp only [Ambient.im, map_one, Module.End.one_eq_id, Submodule.map_id, sub_add_cancel] at this fills
    grw [this.trans (mul_le_mul_right fills _), mul_div_assoc, ← le]; gcongr; exact le_mul_of_one_le_left' (by simp)
  rintro _ ⟨_, ⟨ξ, m, rfl⟩, rfl⟩
  rw [A.row_apply]; refine sum_mem fun i _ => ⟨_, A.holds (mul_mem (X.π (X.ω - 2 * X.w) t (od ((X.lifts t).q i))).2 (X.C.const 0 0).1) _ _
    (A.maps (b := X.ω) (by rw [sub_sub_cancel]; exact close.den.2) _ (m.1 i trivial)), ?_⟩
  rw [A.act_mul, ← mul_assoc, X.mul X.𝓡.one_mem (close.num i).1, one_mul]; rfl

end Good
end Atlas
end FormsAsCovers.Summit.Robustness

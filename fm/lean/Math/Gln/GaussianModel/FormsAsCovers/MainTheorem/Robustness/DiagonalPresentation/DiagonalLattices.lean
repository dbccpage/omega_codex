import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.Defs

noncomputable section
namespace FormsAsCovers.Summit.Robustness
open GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks Set
open QuaternionForms (Gauge consts)
open Grand.Variety (ev od)
open FormsAsCovers.Blur.True (IsScalar)
open scoped ENNReal NNReal

variable {R Λ ι : Type} [Sections R] [Ring Λ] {G : Gauge Λ}

section
variable {V : Type} [AddCommGroup V] [Module Λ V] {X Y Z N : Submodule Λ V} {a b c : ℝ≥0∞}

theorem near_trans (h : G X Y ≤ a) (k : G Y Z ≤ b) : G X Z ≤ a + b := (G.triangle ..).trans (add_le_add h k)

theorem near_symm (h : G Y (X ⊔ N) ≤ a) (k : G X N ≤ G Y N + b) (fin : G Y N ≠ ∞) : G X (Y ⊔ N) ≤ b + a := by
  grw [← ENNReal.add_le_add_iff_left fin, ← G.sup_left, sup_comm, G.sup_left, h, k, add_assoc]

end

variable (R) in
structure Powers extends AddChar ℚ R where
  scalar (t : ℚ) : IsScalar (toAddChar t)
  mem {t : ℚ} : 0 ≤ t → toAddChar t ∈ (sections R).sec t

instance : CoeFun (Powers R) fun _ => ℚ → R := ⟨(·.toAddChar)⟩

namespace Powers
variable (ϑ : Powers R)

theorem comm (t x) : Commute (ϑ t) x := (ϑ.scalar t).commute x

theorem mul {a b c : ℚ} (e : a + b = c := by ring) : ϑ a * ϑ b = ϑ c := e ▸ (ϑ.toAddChar.map_add_eq_mul ..).symm

def IsAffine (x : R) : Prop := ∀ᶠ e in atTop, x * ϑ e ∈ (sections R).sec e

theorem isAffine {x e} (m : x ∈ (sections R).sec e) : ϑ.IsAffine (x * ϑ (-e)) := (eventually_ge_atTop e).mono fun d l => by
  rw [mul_assoc, ϑ.mul (c := d - e)]; simpa using Graded.mul_mem _ m (ϑ.mem (sub_nonneg.2 l))

theorem const {x} (m : x ∈ consts R) : ϑ.IsAffine x := (eventually_ge_atTop 0).mono fun _ p => const_mul_mem m (ϑ.mem p)

end Powers

namespace Ambient
variable (A : Ambient R Λ) (ϑ : Powers R) {Z : ℚ → Submodule Λ A.V} {x y : R} {T T' : ℚ}

theorem im_mul (x y X) : A.im (x * y) X = A.im x (A.im y X) := by rw [im, map_mul]; exact X.map_comp ..

@[simp] theorem im_zero (X) : A.im 0 X = ⊥ := by simp [im]

abbrev self (Y : Space R) : Ambient R Y.Λ := ⟨Y.Amb, Module.toModuleEnd .., (Y.Γ ·), fun _ _ _ m _ x => by simpa using Y.smul_mem m x⟩

def lat (Z : ℚ → Submodule Λ A.V) (x : R) (T : ℚ) : Submodule Λ A.V := A.im (x * ϑ (-T)) (Z T)

theorem lat_mul (Z x y T) : A.lat ϑ Z (x * y) T = A.im x (A.lat ϑ Z y T) := by rw [lat, mul_assoc, im_mul, lat]

theorem im_lat (Z x t T) : A.im (ϑ t) (A.lat ϑ Z x T) = A.im (x * ϑ (t - T)) (Z T) := by rw [lat, ← im_mul, (ϑ.comm ..).left_comm, ϑ.mul (c := t - T)]

theorem lat_le (c : y ∈ consts R) (l : T ≤ T') : A.lat ϑ A.Γ (x * y) T ≤ A.lat ϑ A.Γ x T' := by
  rw [lat, ← ϑ.mul (a := -T') (b := T' - T), (ϑ.comm ..).symm.mul_mul_mul_comm, im_mul]
  exact Submodule.map_mono (Submodule.map_le_iff_le_comap.2 (A.maps (const_mul_mem c (ϑ.mem (sub_nonneg.2 l)))))

variable (Y : Space R)

def null (𝔞 : Set (ℚ × R)) (B : ℚ) : Submodule Y.Λ Y.Amb := ⨆ p ∈ 𝔞, (self Y).lat ϑ (self Y).Γ (p.2 * ϑ (-p.1)) (B - p.1)

variable {Y A ϑ} {𝔞 : Set (ℚ × R)} {B e : ℚ} {L : R} {𝒢 : Finset ℚ} {m : ℝ≥0} {δ : ℝ≥0∞}

theorem transfer (h : (A.submoduleFamilyModule Z).Thick (sections R) G Y 𝒢 m) (kills : ∀ p ∈ 𝔞, p.2 ∈ (sections R).sec p.1 ∧ L * p.2 = 0) {κ : Type} [Finite ι] [Finite κ]
    {x : κ → R} {y : ι → R} {T : κ → ℚ} {t : ι → ℚ} (mx : ∀ i, ϑ.IsAffine (x i)) (my : ∀ i, ϑ.IsAffine (y i))
    (le : ∀ g ∈ 𝒢, Y.G (⨆ i, (self Y).lat ϑ (self Y).Γ (x i) (T i - g)) ((⨆ i, (self Y).lat ϑ (self Y).Γ (y i) (t i - g)) ⊔ null ϑ Y 𝔞 B) ≤ δ) :
    G (⨆ i, A.lat ϑ Z (L * x i) (T i)) (⨆ i, A.lat ϑ Z (L * y i) (t i)) ≤ m * (𝒢.card * δ) := by
  have far (t : ℚ) : Tendsto (· - t) atTop atTop := by simpa only [sub_eq_add_neg] using! tendsto_atTop_add_const_right _ (-t) tendsto_id
  obtain ⟨S, a, b, c⟩ := ((eventually_all.2 fun i => (far (T i)).eventually (mx i)).and <| (eventually_all.2 fun i => (far (t i)).eventually (my i)).and
    (𝒢.eventually_all.2 fun g _ => eventually_ge_atTop (B + g))).exists
  let col (x T) : ℚ × (Unit → R) := (S - T, fun _ => x * ϑ (S - T))
  have key {Λ : Type} [Ring Λ] (A : Ambient R Λ) (Z : ℚ → Submodule Λ A.V) (x d S) :
      (Z (S - d)).map (.pi fun _ : Unit => A.act (x * ϑ d)) = (A.lat ϑ Z x (S - d)).map (.pi fun _ => A.act (ϑ S)) := by
    rw [lat, ← Submodule.map_comp]; congr 1; ext ξ
    exact (congrArg (A.act · ξ) (by rw [(ϑ.comm ..).left_comm, ϑ.mul (c := d)])).trans (DFunLike.congr_fun (map_mul A.act (ϑ S) _) ξ)
  have back (p : ℚ × R) : p.2 * ϑ (-p.1) * ϑ p.1 = p.2 := by simp [mul_assoc, ϑ.mul (a := -p.1) (b := p.1) (c := 0)]
  have := h.le (Gen := range fun i => col (x i) (T i)) (Rel := (range fun i => col (y i) (t i)) ∪ (fun p => (p.1, fun _ => p.2 * ϑ (-p.1) * ϑ p.1)) '' 𝔞) S <| by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨p, m, rfl⟩) _; exacts [a i, b i, mem_of_eq_of_mem (back p) (kills p m).1]
  simp only [SubquotientModule₂.span, spanOf, iSup_union, iSup_range, iSup_image, col] at this
  refine le_trans (le_trans (le_of_eq ?_) (G.map_le (A.act (L * ϑ (-S)) ∘ₗ .proj ()) ..)) (this.trans (mul_le_mul_right
    ((Finset.sum_le_card_nsmul _ _ δ fun g m => le_trans ?_ ((Y.G.map_le (.pi fun _ : Unit => (self Y).act (ϑ (S - g))) ..).trans (le g m))).trans_eq (nsmul_eq_mul ..)) _))
  · have e : (A.act (L * ϑ (-S)) ∘ₗ .proj ()) ∘ₗ (.pi fun _ : Unit => A.act (ϑ S)) = A.act L := (map_mul A.act ..).symm.trans (congrArg _ (back (S, L)))
    simp only [key, Submodule.map_sup, Submodule.map_iSup, ← Submodule.map_comp, e]
    simp only [sub_sub_cancel, lat_mul _ _ _ L]; congr 1
    simp only [Pi.bot_apply, Submodule.pi_univ_bot, Submodule.map_bot, sup_bot_eq]
    exact (sup_eq_left.2 (iSup₂_le fun p m => (lat_mul ..).ge.trans (by simp [lat, ← mul_assoc, (kills p m).2]))).symm
  have key (x d) : (Y.Γ (S - g - d : ℚ)).map (column Y.Λ Y.Amb fun _ : Unit => x * ϑ d) = _ := key (self Y) (self Y).Γ x d (S - g)
  simp only [key, null, Submodule.map_sup, Submodule.map_iSup]; simp only [sub_sub_sub_cancel_left]
  exact Y.G.anti_right (sup_le_sup_left (iSup₂_mono fun p _ => Submodule.map_mono (by simpa using (self Y).lat_le ϑ (one_mem _) (show B - p.1 ≤ S - g - p.1 by linarith [c g m]))) _)

end Ambient

open Ambient in
structure Lattices (ι : Type) (ϑ : Powers R) (Y : Space R) (N : Submodule Y.Λ Y.Amb) (p : ℚ → R) (u : R) (𝓨 : ℚ → Set R) (ω τ : ℚ) (δ : ℝ≥0∞) : Prop where
  pos : 0 < ω
  empty {t : ℚ} : t ≤ 0 → Y.Γ t = ⊥ ∧ p t = 0
  mono {t t' : ℚ} : t ≤ t' → t' ≤ τ + 2 * ω → ∃ y ∈ consts R, p t' * y = p t
  zero (t : ℚ) : 0 ∈ 𝓨 t
  sub (t : ℚ) : 𝓨 t ⊆ consts R
  upper {t T T' : ℚ} : t ∈ Icc ω (τ + 2 * ω) → T ∈ Icc ω (τ + ω) → t + T ≤ T' + 6 * ω → Y.G ((self Y).lat ϑ (self Y).Γ (p t) T) N ≤ Y.G ((self Y).lat ϑ (self Y).Γ u T') N + δ
  step {T T' : ℚ} : T ≤ τ → T' ∈ Icc (T - ω) T → Y.G ((self Y).lat ϑ (self Y).Γ u T) ((self Y).lat ϑ (self Y).Γ u T') ≤ δ
  moves {k l : ℕ} {t : ℚ} : t ∈ Icc (k * ω + ω) (τ + 2 * ω) → l * ω ∈ Icc ω (τ + ω) → ∃ y : ι → R, (∀ i, y i ∈ 𝓨 t) ∧
    Y.G ((self Y).lat ϑ (self Y).Γ u (k * ω + l * ω)) ((⨆ i, (self Y).lat ϑ (self Y).Γ (p t * y i) (l * ω)) ⊔ N) ≤ δ

namespace Lattices
open Ambient
variable {ϑ : Powers R} {Y : Space R} {N : Submodule Y.Λ Y.Amb} {p : ℚ → R} {u : R} {𝓨 : ℚ → Set R} {ω τ t T : ℚ} {δ : ℝ≥0∞} (h : Lattices ι ϑ Y N p u 𝓨 ω τ δ)
include h

theorem into (le : ω ≤ τ) (a : t ≤ τ) (b : T ≤ τ) : Y.G ((self Y).lat ϑ (self Y).Γ (p t) T) ((self Y).lat ϑ (self Y).Γ u (t + T - ω) ⊔ N) ≤ δ + δ := by
  have pω := h.pos
  obtain l | pt := le_or_gt t 0; · simp [lat, (h.empty l).2]
  obtain l | pT := le_or_gt T 0; · simp [lat, (h.empty l).1]
  have up (t : ℚ) (p : 0 < t) (l : t ≤ τ) : ∃ k : ℕ, t ≤ k * ω ∧ k * ω ≤ t + ω ∧ ω ≤ k * ω :=
    ⟨⌈t / ω⌉₊, (div_le_iff₀ pω).1 (Nat.le_ceil _), by grw [Nat.ceil_lt_add_one (by positivity)]; field_simp; rfl, le_mul_of_one_le_left pω.le (by simp [*])⟩
  obtain ⟨k, _, _, _⟩ := up t pt a; obtain ⟨l, lT, _, _⟩ := up T pT b
  obtain ⟨y, m, moves⟩ := h.moves (k := k) (l := l) ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
  obtain ⟨c, const, e⟩ := h.mono (t := t) (t' := k * ω + ω) (by linarith) (by linarith)
  refine (Y.G.mono_left (e ▸ (self Y).lat_le ϑ const lT)).trans (near_symm ((Y.G.mono ?_ (sup_le_sup_right (iSup_le fun i => (self Y).lat_le ϑ (h.sub _ (m i)) le_rfl) _)).trans moves)
    (h.upper ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)) (ne_top_of_le_ne_top (Y.finite _) ((Y.G.anti_right (by simp)).trans (Y.G.map_le _ _ ⊥))))
  simpa using (self Y).lat_le ϑ (x := u) (one_mem _) (show t + T - ω ≤ k * ω + l * ω by linarith)

theorem onto (le : 0 ≤ τ) (a : t ≤ τ) : ∃ y : ι → R, (∀ i, y i ∈ 𝓨 t) ∧ Y.G ((self Y).lat ϑ (self Y).Γ u t) ((⨆ i, (self Y).lat ϑ (self Y).Γ (p t * y i) ω) ⊔ N) ≤ δ + δ := by
  have pω := h.pos
  obtain l | l := le_total (t - ω) 0
  · exact ⟨0, fun _ => h.zero t, le_add_right ((Y.G.anti_right (by simp [lat, (h.empty l).1, -Rat.cast_sub])).trans (h.step a ⟨le_rfl, by linarith⟩))⟩
  have b := (le_div_iff₀ pω).1 (Nat.floor_le (div_nonneg l pω.le)); have c := (div_lt_iff₀ pω).1 (Nat.lt_floor_add_one ((t - ω) / ω))
  obtain ⟨y, m, moves⟩ := h.moves (k := ⌊(t - ω) / ω⌋₊) (l := 1) (t := t) ⟨by linarith, by linarith⟩ (by simpa)
  rw [Nat.cast_one, one_mul] at moves
  exact ⟨y, m, near_trans (h.step a ⟨by linarith, by linarith⟩) moves⟩

end Lattices
end FormsAsCovers.Summit.Robustness

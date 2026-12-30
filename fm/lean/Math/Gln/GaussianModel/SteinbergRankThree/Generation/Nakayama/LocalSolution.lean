import Gln.GaussianModel.SteinbergRankThree.Generation.Nakayama.Defs
import Gln.GaussianModel.SteinbergRankThree.Generation.Nakayama.Extension
import Gln.GaussianModel.SteinbergRankThree.Generation.Nakayama.NefWeightProducts

noncomputable section

namespace SteinbergRankThree.CoordinateGeneration.Global
open Half Function
open Filter hiding mul_mem_mul mem_sup
open Submodule (span mul_mem_mul mem_sup subset_span span_le)
open scoped NNReal MatrixGroups

variable [Datum] {𝕜 : Coef}

section
variable {U P Q : Type} [Leaf P] [Leaf Q] {π : U → U} {Y Y' : Set P} {ρ σ : U → P → ℝ≥0}

variable (𝕜 π Y ρ) in
def Fam : Submodule 𝕜.int (U × P → Cl) where
  carrier := {f | ∀ u, (fun y => f (u, y)) ∈ Sec 𝕜 Y (ρ u) ∧ ∀ y, f (π u, y) = f (u, y)}
  zero_mem' _ := ⟨zero_mem _, fun _ => rfl⟩
  add_mem' a b u := ⟨add_mem (a u).1 (b u).1, by simp [(a u).2, (b u).2]⟩
  smul_mem' c f a u := ⟨Submodule.smul_mem _ c (a u).1, by simp [(a u).2]⟩

theorem Fam_mono (s : Y' ⊆ Y) (h : ∀ u y, ρ u y ≤ σ u y) : Fam 𝕜 π Y ρ ≤ Fam 𝕜 π Y' σ :=
  fun _ a u => ⟨Sec_mono s (fun y _ => h u y) (a u).1, (a u).2⟩

theorem mul_le_Fam {M N} (a : M ≤ Fam 𝕜 π Y ρ) (b : N ≤ Fam 𝕜 π Y σ) : M * N ≤ Fam 𝕜 π Y fun u y => ρ u y * σ u y :=
  Submodule.mul_le.2 fun f x g y u => ⟨mul_mem_Sec (a x u).1 (b y u).1, by simp [(a x u).2, (b y u).2]⟩

theorem pull_le_Fam {φ : P → Q} (h : IsFn 𝕜 φ) {Z τ} (l : Set.MapsTo φ Y Z) :
    pull (fun a : U × P => φ a.2) (Sec 𝕜 Z τ) ≤ Fam 𝕜 π Y fun _ y => τ (φ y) := by
  rintro _ ⟨f, m, rfl⟩ u; exact ⟨⟨m.1.comp h, fun y k => m.2 _ (l k)⟩, fun _ => rfl⟩

theorem choices_le_Fam {V : Type} {φ : U → V} (h : ∀ u, φ (π u) = φ u) : choices 𝕜 (fun a : U × P => φ a.1) ≤ Fam 𝕜 π Y fun _ _ => 1 := by
  refine span_le.2 ?_
  rintro _ ⟨v, rfl⟩ u
  by_cases e : φ u = v <;> simp [h, e, mem_Sec, isFn_one, isFn_zero]

open scoped Classical in
variable (𝕜) in
@[simps] def single (v : U) : (P → Cl) →ₗ[𝕜.int] U × P → Cl where
  toFun f a := if a.1 = v then f a.2 else 0
  map_add' f g := by ext a; by_cases e : a.1 = v <;> simp [e]
  map_smul' c f := by ext; simp

theorem single_mem {v f} (h : f ∈ Sec 𝕜 Y (ρ v)) : single 𝕜 v f ∈ Fam 𝕜 id Y ρ := fun u => by
  by_cases e : u = v <;> simp [e, h, ← Pi.zero_def]

theorem Fam_le [Fintype U] {L} (h : ∀ v, Sec 𝕜 Y (ρ v) ≤ .comap (single 𝕜 v) L) : Fam 𝕜 π Y ρ ≤ L := fun f m => by
  classical
  convert L.sum_mem (t := .univ) fun v _ => h v (m v).1; ext; simp

theorem nef_ell (n : ℕ) : Nef 𝕜 fun _ : P => (ℓ : ℝ≥0) ^ n := by simpa using Nef.ell (P := P) (𝕜 := 𝕜) n

theorem nef_inv_ell (n : ℕ) : Nef 𝕜 fun _ : P => (ℓ : ℝ≥0)⁻¹ ^ n := by simpa using Nef.ell (P := P) (𝕜 := 𝕜) (-n)

theorem pow_le_Sec {M τ} (h : M ≤ Sec 𝕜 Y τ) : ∀ n : ℕ, M ^ n ≤ Sec 𝕜 Y (τ ^ n)
  | 0 => Submodule.one_le.2 ⟨isFn_one, by simp⟩
  | n + 1 => by rw [pow_succ τ, pow_succ M]; exact Submodule.mul_le.2 fun _ a _ b => mul_mem_Sec (pow_le_Sec h n a) (h b)

end

variable {m R : ℕ} {t : Fin m → Plot} (p : Patch t)

def pair (i : Fin m) (y : Factor m → Hs) : Hs × Hs := (y (some (.inl i)), y (some (.inr i)))

@[fun_prop] theorem isFn_pair (i : Fin m) : IsFn 𝕜 (pair i) := by unfold pair; is_fn

theorem pair_mem (i : Fin m) : Set.MapsTo (pair i) (region _ R) (region _ R) := fun _ m => mem_region_prod.2 ⟨mem_region_pi.1 m _, mem_region_pi.1 m _⟩

theorem nef_canon₂ (𝕜) : Nef 𝕜 canon₂ := ((nef_canon 𝕜).comp isFn_fst).mul ((nef_canon 𝕜).comp isFn_snd)

def metric (y : Factor m → Hs) : ℝ≥0 := ∏ k, canon₂ (pair (p.test k) y) ^ (t (p.test k)).width

variable (𝕜 R) in
def sources (ρ : (Factor m → Hs) → ℝ≥0) (E : (∀ i, (t i).U) → (Factor m → Hs) → ℝ≥0) :=
  Fam 𝕜 (update · (p.test 0) default) (region _ R) (fun _ => ρ) ⊔ Fam 𝕜 (update · (p.test 1) default) (region _ R) (fun _ => ρ) ⊔
    Fam 𝕜 id (region _ R) fun u y => ρ y * E u y

def place (v : ∀ i, (t i).U) (f : (Factor m → Hs) → Cl) : (∀ i, (t i).U) × (Factor m → Hs) → Cl :=
  (∏ k, ((·.1 (p.test k)) ⁻¹' {v (p.test k)}).indicator 1) * f ∘ Prod.snd

theorem mem_sources {v f g ρ σ} {E : _ → _ → ℝ≥0} (a : IsFn 𝕜 f) (b : g ∈ Sec 𝕜 (region _ R) σ)
    (h : place p v f ∈ Fam 𝕜 (update · (p.test 0) default) (region _ R) (fun _ => ρ) ⊔ Fam 𝕜 (update · (p.test 1) default) (region _ R) (fun _ => ρ) ⊔
      Bd 𝕜 {a | a.2 ∈ region _ R} fun a => ρ a.2 * E a.1 a.2) : single 𝕜 v (f * g) ∈ sources 𝕜 R p (fun y => σ y * ρ y) E := by
  classical
  obtain ⟨_, h, e, B, s⟩ := mem_sup.1 h
  obtain ⟨q, x, r, y, rfl⟩ := mem_sup.1 h
  let μ (a : (∀ i, (t i).U) × _) := if ∀ i, (∀ k, i ≠ p.test k) → a.1 i = v i then g a.2 else 0
  have M (k) : μ ∈ Fam 𝕜 (update · (p.test k) default) (region _ R) fun _ => σ := fun u =>
    ⟨by dsimp only [μ]; split_ifs; exacts [b, zero_mem _], fun _ => if_congr (forall₂_congr fun i n => by simp [n k]) rfl rfl⟩
  have I (u) : IsFn 𝕜 fun y => e (u, y) := by
    rw [eq_sub_of_add_eq' s]
    refine IsFn.sub (.mul ?_ a) ((x u).1.1.add (y u).1.1)
    simp only [Finset.prod_apply]
    exact .prod fun k _ => (choices_le_Fam (π := id) (Y := ∅) (φ := fun u : ∀ i, (t i).U => u (p.test k)) (fun _ => rfl) (subset_span ⟨_, rfl⟩) u).1.1
  have S : single 𝕜 v (f * g) = μ * place p v f := by
    ext ⟨u, y⟩
    by_cases e : u = v
    · simp [μ, place, e, mul_comm]
    simp only [single_apply, e, ite_false, Pi.mul_apply, μ]
    split_ifs with c
    · obtain ⟨i, n⟩ := ne_iff.1 e
      obtain ⟨k, rfl⟩ := not_forall_not.1 (mt (c i) n)
      rw [place, Pi.mul_apply, Finset.prod_apply, Finset.prod_eq_zero (Finset.mem_univ k)] <;> simp [n]
    · simp
  rw [S, ← s, mul_add, mul_add]
  refine Submodule.add_mem_sup (Submodule.add_mem_sup (mul_le_Fam le_rfl le_rfl (mul_mem_mul (M 0) x)) (mul_le_Fam le_rfl le_rfl (mul_mem_mul (M 1) y)))
    fun u => ⟨?_, fun _ => rfl⟩
  simp only [mul_assoc]; exact mul_mem_Sec (M 0 u).1 ⟨I u, fun y => B (u, y)⟩

variable (𝕜) in
def products (c R : ℕ) (z : Hs) (γ : SL(3, ℚ_[ℓ])) : Submodule 𝕜.int ((Factor m → Hs) → Cl) :=
  mult _ _ (ℓ ^ c) * pull (γ • · none) (linear 𝕜 p.radius z) ^ p.order *
    ∏ k, pull (pair (p.test k)) (Sec 𝕜 (region _ R) (canon₂ ^ (t (p.test k)).width))

theorem exists_products {z R'} (c γ) (h : 𝕜.Has z) (i : z ∈ region Hs p.radius) (l : R ≤ R') : ∃ (J : Type) (_ : Fintype J) (θ : J → _),
    (∀ j, θ j ∈ products 𝕜 p c R z γ) ∧ (∀ j, θ j ∈ Sec 𝕜 (region _ R') fun y => swell p.radius (γ • y none) ^ p.order * metric p y) ∧
      ∀ y ∈ region _ R', ∃ j, (ℓ : ℝ≥0)⁻¹ ^ (c + 2 * p.radius * p.order) * (gap z (γ • y none) ^ p.order * metric p y) ≤ ‖θ j y‖₊ := by
  obtain ⟨s, f, e⟩ := nef_canon₂ 𝕜 R'
  have S (g : s) : g.1 ∈ Sec 𝕜 (region _ R') canon₂ := ⟨f g g.2, fun y m => e m ▸ Finset.le_sup (f := (‖· y‖₊)) g.2⟩
  have N (j y) : ‖scaled p.radius j y - scaled p.radius j z‖₊ = (ℓ : ℝ≥0)⁻¹ ^ p.radius * ‖coord y j - coord z j‖₊ := by
    simp [scaled, ← mul_sub, Hs.coord_eq]
  have o := ell_pos
  refine ⟨Fin 2 × (Fin 2 → s), inferInstance, fun j => ((ℓ ^ c : ℕ) : (Factor m → Hs) → Cl) *
    (fun y : Factor m → Hs => scaled p.radius j.1 (γ • y none) - scaled p.radius j.1 z) ^ p.order *
    ∏ k, fun y => (j.2 k).1 (pair (p.test k) y) ^ (t (p.test k)).width, fun j => ?_, fun j => ⟨?_, fun y m => ?_⟩, fun y m => ?_⟩
  · refine mul_mem_mul (mul_mem_mul (subset_span rfl) (Submodule.pow_mem_pow _ ?_ _)) (prod_mem_prod fun k _ => ?_)
    exacts [⟨_, subset_span ⟨j.1, rfl⟩, rfl⟩, ⟨_, pow_mem_Sec (Sec_mono (region_mono l) (fun _ _ => le_rfl) (S (j.2 k))) _, rfl⟩]
  · simp only [Finset.prod_fn]
    exact ((isFn_natCast _).mul (.pow (.sub (by unfold scaled; is_fn) (isFn_const (mul_mem (pow_mem (natCast_mem ..) _) (h j.1)))) _)).mul
      (.prod fun k _ => ((S _).1.comp (isFn_pair _)).pow _)
  · simp only [Pi.mul_apply, Pi.pow_apply, Pi.natCast_apply, Nat.cast_pow, Finset.prod_apply, nnnorm_mul, nnnorm_pow, nnnorm_prod, nnnorm_ell, N, metric]
    grw [coord_sub_le i, pow_le_one' (inv_le_one_of_one_le₀ one_lt_ell.le) c, one_mul, inv_pow, inv_mul_cancel_left₀ (by positivity)]
    gcongr; exact (S _).2 _ (pair_mem _ m)
  have G (k) : ∃ g : s, canon₂ (pair (p.test k) y) ≤ ‖g.1 (pair (p.test k) y)‖₊ := by
    simpa using (Finset.le_sup_iff (a := canon₂ _) (mul_pos (canon_pos _) (canon_pos _))).1 (e (pair_mem (p.test k) m)).ge
  choose g G using G
  obtain ⟨j, J⟩ := Finite.exists_max fun j : Fin 2 => ‖coord (γ • y none) j - coord z j‖₊
  have V : ‖z.vec - (γ • y none).vec‖₊ ≤ ‖coord (γ • y none) j - coord z j‖₊ := by
    rw [← nnnorm_neg, neg_sub]; exact pi_nnnorm_le_iff.2 (Fin.forall_fin_succ'.2 ⟨J, by simp⟩)
  refine ⟨(j, g), ?_⟩
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.natCast_apply, Nat.cast_pow, Finset.prod_apply, nnnorm_mul, nnnorm_pow, nnnorm_prod, nnnorm_ell, N, metric]
  grw [gap_le_height, V, mem_region_iff_height.1 i, ← mul_assoc]
  refine mul_le_mul' (le_of_eq ?_) (by gcongr; apply G)
  simp only [mul_pow, inv_pow]; field_simp; ring

def error (z : Hs) (γ : SL(3, ℚ_[ℓ])) (N : ∀ k, (t (p.test k)).U → Hs → Hs × Hs → ℝ≥0) (M : ℕ) (ε : ℝ≥0) (u : ∀ i, (t i).U) (y : Factor m → Hs) : ℝ≥0 :=
  ε ⊔ (N 0 (u _) (γ • y none) (pair (p.test 0) y) ⊔ N 1 (u _) (γ • y none) (pair (p.test 1) y)) ⊔ (ℓ : ℝ≥0)⁻¹ ^ M * gap z (γ • y none) ^ p.order

variable (𝕜) in
def source (n R : ℕ) (k : Fin 2) :=
  pull (fun a : (∀ i, (t i).U) × _ => pair (p.test k) a.2) (Sec 𝕜 (region _ R) (canon₂ ^ ((t (p.test k)).width * n)))

variable (𝕜) in
def target (n R : ℕ) (k : Fin 2) := choices 𝕜 (fun a : (∀ i, (t i).U) × (Factor m → Hs) => a.1 (p.test k)) * source 𝕜 p n R k

theorem source_mul_le (𝕜 n R j k) (d : j ≠ k) :
    source 𝕜 p n R j * target 𝕜 p n R k ≤ Fam 𝕜 (update · (p.test j) default) (region _ R) fun _ y => metric p y ^ n := by
  refine (mul_le_Fam (pull_le_Fam (isFn_pair _) (pair_mem _)) (mul_le_Fam (choices_le_Fam (φ := fun u : ∀ i, (t i).U => u (p.test k))
    fun u => update_of_ne (p.test.injective.ne d.symm) ..) (pull_le_Fam (isFn_pair _) (pair_mem _)))).trans (Fam_mono le_rfl fun _ y => ?_)
  rw [metric, Fintype.prod_eq_mul j k d fun _ _ => by omega]; simp [mul_pow, pow_mul]

theorem place_mem {c z γ n f} (v) (h : f ∈ products 𝕜 p c R z γ ^ n) : place p v f ∈ mult 𝕜.int _ (ℓ ^ (c * n)) *
    pull (fun a : (∀ i, (t i).U) × (Factor m → Hs) => γ • a.2 none) (linear 𝕜 p.radius z) ^ (p.order * n) * (target 𝕜 p n R 0 * target 𝕜 p n R 1) := by
  let π : (∀ i, (t i).U) × (Factor m → Hs) → _ := Prod.snd
  have M : place p v f ∈ (∏ k, choices 𝕜 fun a : (∀ i, (t i).U) × (Factor m → Hs) => a.1 (p.test k)) * pull π (products 𝕜 p c R z γ ^ n) :=
    mul_mem_mul (prod_mem_prod fun k _ => subset_span ⟨_, rfl⟩) ⟨f, h, rfl⟩
  refine SetLike.le_def.1 ?_ M
  have C {Q} (φ : _ → Q) (M : Submodule 𝕜.int _) : pull π (pull φ M) = pull (φ ·.2) M := (Submodule.map_comp ..).symm
  have D : pull π (mult 𝕜.int _ ℓ) = mult _ _ ℓ := (Submodule.map_span ..).trans (congrArg _ Set.image_singleton)
  simp only [target, source, pow_mul, mult_pow]
  grw [← pow_le_Sec le_rfl n, ← pow_le_Sec le_rfl n]
  have A (M N : Submodule 𝕜.int ((Factor m → Hs) → Cl)) : pull π (M * N) = pull π M * pull π N := Submodule.map_mul ..
  have B {X Q} (φ : X → Q) (M : Submodule 𝕜.int (Q → Cl)) (n : ℕ) : pull φ (M ^ n) = pull φ M ^ n := Submodule.map_pow ..
  simp only [products, Fin.prod_univ_two, mult_pow, A, B, C, D]; apply le_of_eq; ring

theorem place_le (v f a) : ‖place p v f a‖₊ ≤ ‖f a.2‖₊ := by
  classical
  rw [place, Pi.mul_apply, nnnorm_mul, Finset.prod_apply, nnnorm_prod]
  refine mul_le_of_le_one_left' (Finset.prod_le_one fun k _ => ?_)
  rw [Set.indicator_apply]; split_ifs <;> simp

theorem exists_solution : ∃ c : ℕ, ∀ M, ∃ k ≥ p.order, ∀ R, ∃ R', ∀ z : Hs, ℓ * height z ≤ ℓ ^ p.radius → ∀ 𝕜 : Coef, 𝕜.Has z →
    ∀ N : ∀ _, _, (∀ k, (t (p.test k)).Bounds p.apart z (N k)) → ∀ᶠ n : ℕ in atTop, ∀ γ v, ∀ ε > 0, ∀ f ∈ products 𝕜 p c R' z γ ^ n,
      (f ∈ Sec 𝕜 (region _ R) fun y => (swell p.radius (γ • y none) ^ p.order * metric p y) ^ n) → ∀ σ, ∀ g ∈ Sec 𝕜 (region _ R) σ,
        single 𝕜 v (f * g) ∈ sources 𝕜 R p (fun y => σ y * (swell p.radius (γ • y none) ^ k * metric p y) ^ n) (error p z γ N M ε · · ^ (7 * n)) := by
  refine p.solves.imp fun c H M => ?_
  obtain ⟨k, l, G⟩ := exists_extend p.radius (7 * M) (7 * p.order) p.order
  refine ⟨k, l, fun R => (H R).imp fun R' H z i 𝕜 h N b => ?_⟩
  filter_upwards [H z (mem_of_inside i) 𝕜 h N b, G 𝕜] with n H G γ v ε e f x F σ g y
  replace H := H (ε ^ (7 * n)) (by positivity) ((∀ i, (t i).U) × (Factor m → Hs)) (γ • ·.2 none) (fun k a => a.1 _) (fun k a => pair (p.test k) a.2)
    (place_mem p v x)
  have Q := source_mul_le p 𝕜 n R 0 1 (by simp)
  have Q' := source_mul_le p 𝕜 n R 1 0 (by simp)
  rw [mul_comm (source 𝕜 p n R 1)] at Q'
  have B {π : (∀ i, (t i).U) → _} : (Fam 𝕜 π (region _ R) fun _ y => metric p y ^ n) ≤ Bd 𝕜 {a | a.2 ∈ region _ R} (metric p ·.2 ^ n) :=
    fun _ m a => (m a.1).1.2 a.2
  replace G := G z i h (γ • ·.2 none) (E := fun a : _ × _ => error p z γ N M ε a.1 a.2 ^ (7 * n)) (sup_le (Q.trans B) (Q'.trans B)) (place p v f)
    (fun a m => (place_le ..).trans ((F.2 _ m).trans_eq (by ring))) <| by
      refine SetLike.le_def.1 (sup_le_sup_left (Bd_mono ?_ fun a _ => ?_) _) H
      · exact fun a m => ⟨m.1, fun k => pair_mem _ m.2⟩
      refine mul_le_mul' (by simp only [metric, pow_mul, Finset.prod_pow, le_rfl]) (sup_le ?_ ?_) <;> refine pow_le_pow_left' (le_sup_of_le_left ?_) _
      exacts [le_sup_left, le_sup_right]
  refine mem_sources p F.1 y (SetLike.le_def.1 (sup_le_sup ?_ (Bd_mono le_rfl fun a _ => ?_)) G)
  · have I : IsFn 𝕜 fun y : Factor m → Hs => γ • y none := by is_fn
    rw [Submodule.mul_sup]
    refine sup_le_sup ((mul_le_Fam (pull_le_Fam I (Set.mapsTo_univ ..)) Q).trans ?_) ((mul_le_Fam (pull_le_Fam I (Set.mapsTo_univ ..)) Q').trans ?_) <;>
      simp only [mul_pow, pow_mul, le_rfl]
  · refine mul_le_mul' (le_of_eq (by ring)) (sup_le le_rfl ?_)
    grw [error, ← le_sup_right]; apply le_of_eq; ring

theorem exists_local : ∃ c : ℕ, ∀ M, ∃ k : ℕ, ∀ R, ∀ᶠ R' in atTop, ∀ z : Hs, ℓ * height z ≤ ℓ ^ p.radius → ∀ 𝕜 : Coef, 𝕜.Has z →
    ∀ N : ∀ _, _, (∀ k, (t (p.test k)).Bounds p.apart z (N k)) → ∀ (γ : SL(3, ℚ_[ℓ])) {ι} {τ : ι → _}, Tame 𝕜 (region _ R') τ →
      ∃ d, ∀ᶠ n : ℕ in atTop, ∀ i v, ∀ ε > 0, (Sec 𝕜 (region _ R') fun y => τ i y * (gap z (γ • y none) ^ p.order * metric p y) ^ (d + n)) ≤
        .comap (single 𝕜 v) (sources 𝕜 R p (fun y => τ i y * (ℓ ^ c * swell p.radius (γ • y none) ^ k * metric p y) ^ (d + n))
          (error p z γ N M ε · · ^ (7 * n))) := by
  obtain ⟨c, H⟩ := exists_solution p
  refine ⟨c + 2 * p.radius * p.order, fun M => (H M).imp fun k ⟨l, H⟩ R => ?_⟩
  obtain ⟨R₁, H⟩ := H R
  filter_upwards [eventually_ge_atTop R, eventually_ge_atTop R₁] with R' r r' z i 𝕜 h N b γ ι τ T
  obtain ⟨J, _, θ, A, B, C⟩ := exists_products p c γ h (mem_of_inside i) r'
  generalize c + 2 * p.radius * p.order = c' at C
  obtain ⟨d, G⟩ := (((T.reindex Prod.fst).mul ((Tame.const (nef_ell c' R')).pow Prod.snd)).generate (domain_region ..) B C).exists
  refine ⟨d, (H z i 𝕜 h N b).mono fun n H j v ε e => ?_⟩
  have o := ell_pos
  have L (y) := pow_le_pow_right₀ (one_le_swell p.radius y) l
  refine (Sec_mono le_rfl fun y _ => ?_).trans ((G (j, d + n) n (ε ^ (7 * n)) (by positivity)).trans (sup_le (Submodule.mul_le.2 fun f x g y => ?_)
    fun f x => Submodule.mem_sup_right (single_mem (Sec_mono (region_mono r) (fun y _ => ?_) x))))
  · apply le_of_eq; simp only [mul_pow, inv_pow]; field_simp
  · rw [Submodule.mem_comap]
    convert H γ v ε e f (pow_le_pow_left' (span_le.2 (Set.range_subset_iff.2 A)) n x)
      (Sec_mono (region_mono r) (fun _ _ => le_rfl) (pow_le_Sec (span_le.2 (Set.range_subset_iff.2 B)) n x))
      (fun y => τ j y * (ℓ ^ c') ^ (d + n) * (swell p.radius (γ • y none) ^ k * metric p y) ^ d) g
      (Sec_mono (region_mono r) (fun y _ => by dsimp only; grw [L]) y) using 3
    ring
  · dsimp only; grw [L, error, ← le_sup_left, ← le_sup_left]; apply le_of_eq; simp only [mul_pow]; ring

end SteinbergRankThree.CoordinateGeneration.Global

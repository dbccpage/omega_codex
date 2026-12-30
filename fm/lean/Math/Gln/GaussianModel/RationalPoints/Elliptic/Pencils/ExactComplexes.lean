import Gln.GaussianModel.RationalPoints.Elliptic.Pencils.DiagonalBundleMaps

noncomputable section
namespace GaussianFoundations.Points.Pencils
open Filter Variety Matrix
variable {k : Type} [Field k] {X ι κ α D D' : Type} [Variety k X] [AddCommGroup D] [Module (X → k) D] [AddCommGroup D'] [Module (X → k) D']
  [Fintype α] [Fintype ι] [Fintype κ] {a b c c' : Idx X →₀ ℕ} {A : X → Matrix ι α k} {B : X → Matrix κ ι k} {g g' : X → k}

def Mod.Exact (F : Mod X D) : Prop := ∀ j, F.Square (fun p => pen (proj p j) 0) (fun p => pen (proj p j) 1) (.single j 1) (.single j 1)

structure Mod.Shift (F : Mod X D) (F' : Mod X D') (π : D' →ₗ[X → k] D) (m : Idx X →₀ ℕ) : Prop where
  exact : F'.Exact
  maps : F'.Maps F π m
  onto (d) {v} : v ∈ F.N d → ∃ w ∈ F'.N (d + m), v - π w ∈ F.Z d
  inj (d) {w} : w ∈ F'.N (d + m) → π w ∈ F.Z d → w ∈ F'.Z (d + m)

def Mod.Extends (F : Mod X D) : Prop := ∃ᶠ m in atTop, ∃ (D' : Type) (_ : AddCommGroup D') (_ : Module (X → k) D') (F' : Mod X D') (π : _), F.Shift F' π m

theorem chart_induction {K : (X → k) → (Idx X →₀ ℕ) → Prop} (full : ∀ c, K (chart c) (uniform X 1))
    (step : ∀ g c j, IsForm c g → (∀ a, K (g * fun p => pen (proj p j) a) (c + .single j 1)) → K g c) : K 1 0 := by
  classical
  have := Fintype.ofFinite (Idx X)
  suffices ∀ T : Finset (Idx X), (∀ c : Idx X → Fin 2, K (fun p => ∏ j ∈ T, pen (proj p j) (c j)) (∑ j ∈ T, .single j 1)) → K 1 0 from
    this .univ fun c => by convert full c <;> [rw [chart_eq]; (ext; simp [Finsupp.single_apply])]
  intro T h
  induction T using Finset.induction with
  | empty => exact h 0
  | insert j T n i =>
    refine i fun c => step _ _ j (.prod fun _ _ => .pen ..) fun a => ?_
    convert h (Function.update c j a) using 1
    · ext p; rw [Finset.prod_insert n, mul_comm]; simp only [Pi.mul_apply, Function.update_self]
      congr! 3 with l hl; rw [Function.update_of_ne (by grind)]
    · rw [Finset.sum_insert n, add_comm]

theorem eventually_add {p : (Idx X →₀ ℕ) → Prop} (c) : (∀ᶠ d in atTop, p (d + c)) ↔ ∀ᶠ d in atTop, p d := by
  simp only [eventually_atTop]
  refine ⟨fun ⟨a, h⟩ => ⟨a + c, fun d l => ?_⟩, fun ⟨a, h⟩ => ⟨a, fun d l => h _ (le_add_right l)⟩⟩
  obtain ⟨e, rfl⟩ := exists_add_of_le l
  rw [add_right_comm]; exact h _ le_self_add

def Kills (A : X → Matrix ι α k) (a : Idx X →₀ ℕ) (B : X → Matrix κ ι k) (b : Idx X →₀ ℕ) (g : X → k) (c : Idx X →₀ ℕ) : Prop :=
  ∀ᶠ d in atTop, ∀ ⦃D : Type⦄ [AddCommGroup D] [Module (X → k) D] ⦃F : Mod X D⦄, F.Exact → ∀ v ∈ (F.pi ι).N (d + c + b),
    matrixAction₂ B v ∈ (F.pi κ).Z (d + c) → g • v ∈ ((F.pi α).coker (F.pi ι) (matrixAction₂ A) a).Z (d + b)

omit [Fintype κ] in
theorem Kills.mul (h : Kills A a B b g c) (h' : IsForm c' g') : Kills A a B b (g * g') (c + c') := h.mono fun d h _ _ _ F e v m z =>
  as (h e (g' • v) (Mod.mulN _ h' m _) (by rw [map_smul]; exact Mod.mulZ _ h' z _))

variable [Ground k]

theorem kills_chart (hA : Steady A a) (hB : Steady B b) (e : ∀ p, (A p).mulVecLin.range = (B p).mulVecLin.ker) (c) :
    ∃ r : ℕ, Kills A a B b (chart c ^ r) (r • uniform X 1) := by
  classical
  obtain ⟨N, ⟨h, H, q, dH, s⟩, h', H', q', dH', s'⟩ := ((hA.split c).and (hB.split c)).exists
  have dg : Deg (fun p => chart c p ^ N • (1 : Matrix ι ι k)) (uniform X N) := .scalar (.chart_pow c N)
  have d₁ := dH.mul dg
  have d₂ : Deg (fun p => (chart c p ^ N • 1 - A p * H p) * H' p) (uniform X N + h') :=
    Deg.mul (fun i j => (dg i j).sub (q ▸ hA.deg.mul dH i j)) dH'
  refine ⟨N + N, .of_forall fun d D _ _ F _ v m z => ?_⟩
  rw [smul_uniform, mul_one, uniform_add] at m z
  refine ⟨_, (d₁.maps F).N _ (v := v) (as m (by rw [← q]; module)), as ((d₂.maps F).Z _ (as z (by rw [← q']; module) rfl)) rfl ?_⟩
  rw [eq_sub_iff_add_eq, matrixAction_matrixAction, matrixAction_matrixAction, ← matrixAction_add, ← matrixAction_scalar]
  congr! 3 with p
  have z : B p * (chart c p ^ N • 1 - H' p * B p) = 0 := by simp [Matrix.mul_sub, ← Matrix.mul_assoc, s' p _ le_rfl]
  have := s p (chart c p ^ N • 1 - H' p * B p) (by rw [e, LinearMap.range_le_ker_iff, ← mulVecLin_mul, z, mulVecLin_zero])
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc, Pi.pow_apply] at this ⊢
  linear_combination (norm := module) this

theorem kills_one (hA : Steady A a) (hB : Steady B b) (e : ∀ p, (A p).mulVecLin.range = (B p).mulVecLin.ker) : Kills A a B b 1 0 := by
  suffices ∀ {ι α κ : Type} [Fintype ι] [Fintype α] [Fintype κ] {A : X → Matrix ι α k} {B : X → Matrix κ ι k} {a b}, Steady A a → Steady B b →
      (∀ p, (A p).mulVecLin.range = (B p).mulVecLin.ker) → ∃ r : ℕ, Kills A a B b (1 ^ r) (r • 0) by simpa using this hA hB e
  refine chart_induction (K := fun g c => ∀ {ι α κ : Type} [Fintype ι] [Fintype α] [Fintype κ] {A : X → Matrix ι α k} {B : X → Matrix κ ι k} {a b},
    Steady A a → Steady B b → (∀ p, (A p).mulVecLin.range = (B p).mulVecLin.ker) → ∃ r : ℕ, Kills A a B b (g ^ r) (r • c))
    (fun c _ _ _ _ _ _ _ _ _ _ hA hB e => kills_chart hA hB e c) fun g c j hg h ι α κ _ _ _ A B a b hA hB e => ?_
  replace h l {ι α κ : Type} [Fintype ι] [Fintype α] [Fintype κ] {A : X → Matrix ι α k} {B : X → Matrix κ ι k} {a b} (hA : Steady A a) (hB : Steady B b)
      (e : ∀ p, (A p).mulVecLin.range = (B p).mulVecLin.ker) :
      ∀ᶠ r : ℕ in atTop, Kills A a B b ((g * fun p => pen (proj p j) l) ^ r) (r • (c + .single j 1)) := by
    obtain ⟨r, h⟩ := h l hA hB e
    filter_upwards [eventually_ge_atTop r] with _ le
    obtain ⟨n, rfl⟩ := exists_add_of_le le
    rw [pow_add, add_smul]; exact h.mul ((hg.mul (.pen j l)).pow n)
  obtain ⟨N, n, A', hA', e'⟩ := hA.ker.exists_steady.exists
  obtain ⟨r, h₀, h₁, h'⟩ := ((h 0 hA hB e).and ((h 1 hA hB e).and (h 0 hA' hA e'))).exists
  simp only [mul_pow, smul_add] at h₀ h₁ h'
  set ε : Idx X →₀ ℕ := r • .single j 1
  refine ⟨r + r, (eventually_add (4 • ε)).1 ?_⟩
  filter_upwards [(eventually_add (3 • ε + r • c)).2 h₀, (eventually_add (3 • ε + r • c)).2 h₁, (eventually_add (b + ε)).2 h'] with d h₀ h₁ h' D _ _ F x v m z
  have q ι : (F.pi ι).Square _ _ ε ε := ((x j).pow r).pi ι
  have o p : A p * A' p = 0 := by
    classical
    exact toLin'.injective (by rw [toLin'_mul, map_zero]; exact LinearMap.range_le_ker_iff.1 (e' p).le)
  rw [pow_add]
  exact as (e' := rfl) <| Mod.step (d := d + b) (g := g ^ r) (hg.pow r) (q _) (q _) (q _) (hA.deg.maps F) (hA'.deg.maps F) (by simp [matrixAction_matrixAction, o])
    (fun w m z => as (h' x w (as m) (as z)) (e' := rfl)) (v := v) (as m) (as (h₀ x v (as m) (as z)) (e' := rfl)) (as (h₁ x v (as m) (as z)) (e' := rfl))

variable {F : Mod X D}

theorem Mod.Extends.exact (h : F.Extends) (hA : Steady A a) (hB : Steady B b) (e : ∀ p, (A p).mulVecLin.range = (B p).mulVecLin.ker) {d v}
    (m : v ∈ (F.pi ι).N (d + b)) (z : matrixAction₂ B v ∈ (F.pi κ).Z d) : ∃ u ∈ (F.pi α).N (d + b + a), v - matrixAction₂ A u ∈ (F.pi ι).Z (d + b) := by
  obtain ⟨n, ⟨D', _, _, F', π, s⟩, h⟩ := (h.and_eventually ((eventually_add d).2 (kills_one hA hB e))).exists
  choose w hw p using fun i => s.onto _ (F.mem_pi_N_iff.1 m i)
  have hw := F'.mem_pi_N_iff.2 hw
  have z := F.mem_pi_Z_iff.1 (sub_mem z ((hB.deg.maps F).Z d (F.mem_pi_Z_iff.2 p)))
  obtain ⟨u, hu, q⟩ := h s.exact w (as hw) <| F'.mem_pi_Z_iff.2 fun i => as (e' := rfl) <|
    s.inj d (F'.mem_pi_N_iff.1 ((hB.deg.maps F').N (d + n) (v := w) (as hw)) i) (by simpa [matrixAction_apply, smul_sub] using z i)
  refine ⟨fun i => π (u i), F.mem_pi_N_iff.2 fun i => s.maps.N _ (as (F'.mem_pi_N_iff.1 hu i)), F.mem_pi_Z_iff.2 fun i => ?_⟩
  simpa [matrixAction_apply] using add_mem (p i) (s.maps.Z (d + b) (as (F'.mem_pi_Z_iff.1 q i) (e' := rfl)))

theorem Mod.Exact.lift (x : F.Exact) (hA : Steady A a) {U : X → Matrix ι κ k} (hU : Deg U b) (l : ∀ p, (U p).mulVecLin.range ≤ (A p).mulVecLin.range)
    {d v} (m : v ∈ (F.pi κ).N (d + b)) : ∃ u ∈ (F.pi α).N (d + a), matrixAction₂ U v - matrixAction₂ A u ∈ (F.pi ι).Z d := by
  classical
  let G := (F.pi α).coker (F.pi ι) (matrixAction₂ A) a
  suffices ∀ᶠ r : ℕ in atTop, ∀ d, ∀ v ∈ (F.pi κ).N (d + r • 0 + b), (1 : X → k) ^ r • matrixAction₂ U v ∈ G.Z d by
    obtain ⟨r, h⟩ := this.exists
    exact as (N := G.Z) (h d v (as m)) rfl (by simp)
  refine chart_induction (K := fun g c => ∀ᶠ r : ℕ in atTop, ∀ d, ∀ v ∈ (F.pi κ).N (d + r • c + b), g ^ r • matrixAction₂ U v ∈ G.Z d) (fun c => ?_)
    fun g c j hg h => ?_
  · filter_upwards [hA.split c] with r ⟨h, H, q, dH, s⟩ d v m
    rw [smul_uniform, mul_one, ← q] at m
    refine ⟨_, ((dH.mul hU).maps F).N _ (v := v) (as m), ?_⟩
    rw [← matrixAction_scalar]; simp [matrixAction_matrixAction, ← Matrix.mul_assoc, s _ _ (l _)]
  · filter_upwards [h 0, h 1] with r h₀ h₁ d v m
    obtain ⟨u, hu, w, hw, z⟩ := (((x j).pow r).pi κ).right _ m
    have le : (F.pi ι).Z d ≤ G.Z d := fun _ h => ⟨0, by simpa using h⟩
    have z := le (Mod.smulZ (g := g ^ r) _ (hg.pow r) ((hU.maps F).Z _ z))
    simp only [map_sub, map_smul, mul_pow] at z h₀ h₁
    exact as (add_mem z (sub_mem (h₁ d u (as hu)) (h₀ d w (as hw))))

end GaussianFoundations.Points.Pencils

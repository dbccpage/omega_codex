import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.MarkovInequality

noncomputable section

namespace SteinbergForms.Round
open CategoryTheory Cx Filter Topology
open scoped NNReal

variable {σ : Type} {𝔅 : Bundles σ} {F G H : Cx 𝔅} {w m : ℝ} {N N' a b : ℝ≥0} {n c : ℕ}

variable (𝔅) in
abbrev Grid (w : ℝ) := ℕ → ℕ → 𝔅.Hom (𝔅.O 0) (𝔅.O fun _ => w)

abbrev Grid.corner (x : Grid 𝔅 w) (p q : ℕ) [NeZero p] (h : (q : ℝ≥0) = p * N) : Sec 𝔅 w N where
  A := free (𝔅.O 0) (Fin q) 0
  B := free (𝔅.O fun _ => w) (Fin p) 0
  x := hom (.of fun i j => x i j) (fun i j => ⟨(x i j).2, fun _ => rfl⟩) (by simp)
  source := pure_free ..
  target := pure_free ..
  ratio := by simpa

def Grid.Beats (x : Grid 𝔅 w) (t : Sec 𝔅 w N) : Prop := ∀ p q [NeZero p] h, (x.corner p q h).Beats t

class Bundles.Perfect (𝔅 : Bundles σ) : Prop where
  exists_beats {w : ℝ} (T : Set (Σ N, Sec 𝔅 w N)) : T.Countable → ∃ x : Grid 𝔅 w, ∀ t ∈ T, x.Beats t.2
  exists_factor {w w' : ℝ} {A B : Cx 𝔅} (x : A ⟶ B) : A.Pure 0 0 → B.Pure (fun _ => w) 0 → 0 < w' → w' ≤ w →
    ∃ (C : Cx 𝔅) (y : A ⟶ C) (z : C ⟶ B), C.Pure (fun _ => w') 0 ∧ y ≫ z = x

def generic : Filter (Grid 𝔅 w) := .ofCountableInter {S | ∃ T : Set (Σ N, Sec 𝔅 w N), T.Countable ∧ ∀ x : Grid 𝔅 w, (∀ t ∈ T, x.Beats t.2) → x ∈ S}
  (fun _ c h => by
    choose! T d e using h
    exact ⟨_, c.biUnion d, fun x b S m => e m x fun t k => b t (Set.mem_biUnion m k)⟩)
  fun _ _ ⟨T, c, h⟩ l => ⟨T, c, fun x b => l (h x b)⟩

instance : CountableInterFilter (generic : Filter (Grid 𝔅 w)) := countableInter_ofCountableInter ..

theorem Sec.eventually_generic_beats (t : Sec 𝔅 w N) : ∀ᶠ x in generic, Grid.Beats x t := ⟨{⟨N, t⟩}, by simp, fun _ h => h ⟨N, t⟩ rfl⟩

instance [h : 𝔅.Perfect] : (generic : Filter (Grid 𝔅 w)).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨T, c, l⟩ => (h.exists_beats T c).imp l

def η (i : ℕ) : ℝ := (2 ^ i)⁻¹

theorem η_pos (i) : 0 < η i := by simp [η]
theorem η_le (i) : η i ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
theorem abs_η (i) : |-η i| ≤ (1 : ℕ) := by simpa [abs_of_pos (η_pos i)] using η_le i
theorem mul_η (i) : (2 ^ i : ℕ) * η i = 1 := by simp [η]
theorem exists_mul_η {i j} (l : i ≤ j) : ∃ k : ℕ, k * η j = η i := ⟨2 ^ (j - i), by simp [η, pow_sub₀ _ _ l]; field_simp⟩

theorem tendsto_η : Tendsto η atTop (𝓝 0) := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).inv_tendsto_atTop

def shape (a : ℝ≥0) (i : ℕ) : ℝ≥0 := 1 + ⌊(a : ℝ) * 2 ^ i⌋₊ / (2 ^ i) ^ 2

theorem one_le_shape (a i) : 1 ≤ shape a i := le_self_add
theorem shape_le (a i) : shape a i ≤ a * η i + 1 := by unfold shape η; push_cast; grw [Nat.floor_le (by positivity)]; apply le_of_eq; field_simp; ring

theorem tendsto_shape (a) : Tendsto (fun i => (shape a i - 1) / η i) atTop (𝓝 a) :=
  ((tendsto_nat_floor_mul_div_atTop a.coe_nonneg).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).congr fun i => by simp [shape, η]; field_simp

theorem shape_pow_le (a) {i k : ℕ} (l : k * η i ≤ 1) : (shape a i : ℝ) ^ k ≤ Real.exp a := by
  grw [shape_le, Real.add_one_le_exp, ← Real.exp_nat_mul, mul_left_comm, l, mul_one]; have := η_pos i; positivity

variable (𝔅) in
abbrev Stage := Σ i, Grid 𝔅 (η i)

def Stage.sec (v : Stage 𝔅) (a : ℝ≥0) : Sec 𝔅 (η v.1) (shape a v.1) :=
  v.2.corner ((2 ^ v.1) ^ 2) ((2 ^ v.1) ^ 2 + ⌊(a : ℝ) * 2 ^ v.1⌋₊) (by simp [shape]; field_simp)

namespace Theory
variable (K : Theory 𝔅) (s : Sec 𝔅 w N)

theorem tri_corner (x : Grid 𝔅 w) {p q q' : ℕ} [NeZero p] (h : (q : ℝ≥0) = p * N) (h' : (q' : ℝ≥0) = p * N') (l : q ≤ q') :
    Tri (K.cut (x.corner p q h)) (K.cut (x.corner p q' h')) ((N' - N) • K.tw 1 0) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le l
  have e : Extension (cone (x.corner p q h).x) (cone (x.corner p _ h').x) (free (𝔅.O 0) (Fin r) (-1)) :=
    Within.exists_cone (a := Sum.map id (Fin.castAdd r)) (c := fun i => .inr (Fin.natAdd q i))
      ⟨Function.injective_id.sumMap (Fin.castAdd_injective _ _), by simp, by simp, by rintro (i | i) (j | j) <;> rfl⟩
      { inj _ _ := by simp, d := by simp } (by rintro (i | i) j <;> simp [Fin.ext_iff]; omega)
      (Sum.rec (fun i => .inl ⟨.inl i, rfl⟩) (Fin.addCases (fun i => .inl ⟨.inr i, rfl⟩) fun i => .inr ⟨i, rfl⟩))
  have k : N' - N = (p : ℝ≥0)⁻¹ * r := by rw [eq_inv_mul_iff_mul_eq₀ (NeZero.ne _), mul_tsub, ← h, ← h']; simp
  simpa [K.tensor_time (t := 0) (pure_free 0 (Fin r) (-1)), cut, k, mul_smul] using (K.tri e).smul (p : ℝ≥0)⁻¹

def wide : Theory 𝔅 := w.toNNReal⁻¹ • (K.cut s).tw (-1) (-w)

theorem wide_ρ (p : 0 < w) (f : F ⟶ G) : (K.wide s).ρ f = ((K.cut s).tw (-1) (-w)).ρ f / w := by simp [wide, p.le, inv_mul_eq_div]
@[simp] theorem wide_tensor (Z) : (K.wide s).tensor Z = (K.tensor Z).wide s := by simp [wide]
@[simp] theorem smul_wide (c : ℝ≥0) : (c • K).wide s = c • K.wide s := by simp [wide, smul_comm c]
theorem tw_wide (j t) : (K.tw j t).wide s = (K.wide s).tw j t := (K.wide_tensor s _).symm

variable {K s} {K₁ K₂ K₃ : Theory 𝔅}

theorem Nil.wide {w' N'} (h : Nil s n K) (t : Sec 𝔅 w' N') : Nil s n (K.wide t) := ((h.cut t).tw ..).smul _
theorem Dim.wide (h : K.Dim n) (s : Sec 𝔅 w N) : (K.wide s).Dim n := ((h.cut s).tw _ _).smul _

theorem Nil.small_wide {i} {s : Sec 𝔅 (η i) 1} (h : Nil s n K) (b : K.Small F (c + (reach n + 1)) m) : (K.wide s).Small F c (cost n * m) := fun j u t v => by
  rw [← tw_wide, Theory.h, wide_ρ _ _ (η_pos i), div_le_iff₀' (η_pos i), ← tw_cut]
  exact ((h.tw ..).tw ..).markov (mul_η i) ((b.tw j c v (k := reach n + 1)).tw _ 1 (abs_η i))

theorem Nil.small_stage {v : Stage 𝔅} {s : Sec 𝔅 (η v.1) 1} (h : Nil s n K) (g : v.2.Beats s) (b : K.Small F (c + (reach n + 1)) m) (a) :
    (K.wide (v.sec a)).Small F c ((cost n + a) * m) := fun j u t l => by
  have x := (h.beats (g ((2 ^ v.1) ^ 2) _ (mul_one _).symm)).small_wide b j u t l
  have y : (((K.tw j t).cut (v.sec a)).tw (-1) (-η v.1)).ρ (𝟙 F) ≤ _ :=
    (((K.tw j t).tri_corner v.2 (mul_one _).symm (N' := shape a v.1) (by simp [shape]; field_simp) (Nat.le_add_right _ ⌊(a : ℝ) * 2 ^ v.1⌋₊)).snd.tw ..).ρ_le _
  have z := ((b.tw j c l (k := 1)).tw 0 1 (abs_η v.1) (k := 0)).h
  rw [← tw_wide, Theory.h, wide_ρ _ _ (η_pos _), div_le_iff₀' (η_pos _)] at x ⊢
  rw [smul_tw, tw_tw _ 1, add_neg_cancel, zero_add, Theory.h, smul_ρ] at y
  have := b.nonneg
  grw [y, x, show ρ _ (𝟙 F) ≤ m from z, NNReal.coe_sub (one_le_shape ..), shape_le]; push_cast; linarith

theorem Dim.lipschitz (h : K.Dim n) (b : K.Small F (reach n + 2) m) (i) :
    (∀ f : F ⟶ G, K.ρ f ≤ (K.tw 0 (-η i)).ρ f + η i * (cost n * m)) ∧ ∀ f : G ⟶ F, (K.tw 0 (-η i)).ρ f ≤ K.ρ f + η i * (cost n * m) := by
  obtain ⟨s, k⟩ := h.exists (η_pos i).le
  have t := (K.tw 0 (-η i)).tri_cut s
  have x := (k.tw ..).markov (mul_η i) (b.tw 0 1 (abs_η i))
  have y := (k.tw ..).markov (mul_η i) (b.tw (-1) 1 (abs_η i))
  simp at x y
  exact ⟨fun f => by have := t.snd.ρ_le f; simp at this; linarith, fun f => by have := t.fst f (𝟙 F); simp at this; linarith⟩

class Tame (K : Theory 𝔅) : Prop where
  out : ∃ n, K.Dim n

theorem Dim.tame (h : K.Dim n) : K.Tame := ⟨n, h⟩

instance [h : K.Tame] (Z) : (K.tensor Z).Tame := ⟨h.out.imp fun _ h => h.tensor Z⟩
instance [h : K.Tame] (c : ℝ≥0) : (c • K).Tame := ⟨h.out.imp fun _ h => h.smul c⟩
instance [h : K.Tame] (j t) : (K.tw j t).Tame := ⟨h.out.imp fun _ h => h.tw j t⟩
instance [h : K.Tame] : (K.cut s).Tame := ⟨h.out.imp fun _ h => h.cut s⟩
instance [h : K.Tame] : (K.wide s).Tame := ⟨h.out.imp fun _ h => h.wide s⟩

end Theory

variable [𝔅.Perfect]

def stages : Ultrafilter (Stage 𝔅) := (hyperfilter ℕ).bind fun i => (Ultrafilter.of generic).map (⟨i, ·⟩)

theorem eventually_stages {p : Stage 𝔅 → Prop} (h : ∀ᶠ i in atTop, ∀ᶠ x in generic, p ⟨i, x⟩) : ∀ᶠ v in stages.1, p v :=
  Nat.hyperfilter_le_atTop (h.mono fun _ h => Ultrafilter.of_le _ h)

theorem tendsto_stages : Tendsto (fun v : Stage 𝔅 => v.1) stages.1 atTop := fun _ h => eventually_stages (Eventually.mono h fun _ h => .of_forall fun _ => h)

namespace Theory

def Conv (W : Stage 𝔅 → Theory 𝔅) (L : Theory 𝔅) : Prop := ∀ ⦃F G : Cx 𝔅⦄ (f : F ⟶ G), Tendsto (fun v => (W v).ρ f) stages.1 (𝓝 (L.ρ f))

section
variable {W W₁ W₂ W₃ : Stage 𝔅 → Theory 𝔅} {K K₁ K₂ K₃ : Theory 𝔅}

theorem Conv.tensor (h : Conv W K) (Z) : Conv (fun v => (W v).tensor Z) (K.tensor Z) := fun _ _ _ => h _
theorem Conv.unique (h : Conv W K₁) (k : Conv W K₂) : K₁ = K₂ := ext fun _ _ f => tendsto_nhds_unique (h f) (k f)

theorem Conv.mid (a : Conv W₁ K₁) (b : Conv W₂ K₂) (c : Conv W₃ K₃) (h : ∀ v, Mid (W₁ v) (W₂ v) (W₃ v)) : Mid K₁ K₂ K₃ := fun _ _ _ f g =>
  le_of_tendsto_of_tendsto' (b _) ((c _).add (a _)) fun v => h v f g

theorem Conv.tri (a : Conv W₁ K₁) (b : Conv W₂ K₂) (c : Conv W₃ K₃) (h : ∀ v, Tri (W₁ v) (W₂ v) (W₃ v)) : Tri K₁ K₂ K₃ :=
  ⟨(c.tensor _).mid a b fun v => (h v).fst, a.mid b c fun v => (h v).snd, b.mid c (a.tensor _) fun v => (h v).trd⟩

end

open Classical in
def D (a : ℝ≥0) (K : Theory 𝔅) : Theory 𝔅 := if h : ∃ L, Conv (fun v => K.wide (v.sec a)) L then h.choose else K

variable (K : Theory 𝔅) [T : K.Tame]

theorem conv (a) : Conv (fun v => K.wide (v.sec a)) (K.D a) := by
  obtain ⟨n, h⟩ := T
  have : ∃ L, Conv (fun v => K.wide (v.sec a)) L := (exists_limit stages (fun v => K.wide (v.sec a)) fun F =>
    have ⟨m, b⟩ := h.exists_small F (0 + (reach n + 1))
    ⟨_, eventually_stages <| .of_forall fun i =>
      have ⟨s, k⟩ := h.exists (η_pos i).le; s.eventually_generic_beats.mono fun x g => (k.small_stage (v := ⟨i, x⟩) g b a).h⟩).imp fun _ h => by exact fun _ _ f => h f
  rw [D, dite_eq_left this]; exact this.choose_spec

@[simp] theorem D_tensor (a Z) : (K.D a).tensor Z = (K.tensor Z).D a := ((K.conv a).tensor Z).unique (by simpa using conv _ a)
@[simp] theorem tw_D (a j t) : (K.tw j t).D a = (K.D a).tw j t := (K.D_tensor a _).symm
@[simp] theorem smul_D (a) (c : ℝ≥0) : (c • K).D a = c • K.D a := (conv _ a).unique fun _ _ f => by simpa using (K.conv a f).const_mul (c : ℝ)
theorem cut_D (a) (s : Sec 𝔅 w N) : (K.cut s).D a = (K.D a).cut s := by simp [cut]
theorem wide_D (a) (s : Sec 𝔅 w N) : (K.wide s).D a = (K.D a).wide s := by simp [wide, cut_D]

theorem nil_D {s : Sec 𝔅 w N} (h : Nil s n K) (a) : Nil s n (K.D a) := by
  induction n generalizing K with
  | zero => exact fun F => le_of_tendsto' (K.conv a _) fun v => h.wide _ F
  | succ n i => simpa [Nil, cut_D] using i (K.cut s) h

omit T in
variable {K} in
theorem Dim.D (h : K.Dim n) (a) : (K.D a).Dim n := have := h.tame; fun t w l => (h t w l).imp fun _ k => ⟨K.nil_D k.1 a, k.2⟩

instance : (K.D a).Tame := ⟨T.out.imp fun _ h => h.D a⟩

theorem tendsto_tw (f : F ⟶ G) : Tendsto (fun i => (K.tw 0 (-η i)).ρ f) atTop (𝓝 (K.ρ f)) :=
  have ⟨n, h⟩ := T.out; have ⟨m, b⟩ := h.exists_small F (reach n + 2)
  have ⟨_, c⟩ := h.exists_small G (reach n + 2)
  tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using (tendsto_η.mul_const _).const_sub (K.ρ f)) (by simpa using (tendsto_η.mul_const _).const_add (K.ρ f))
    (fun i => sub_le_iff_le_add.2 ((h.lipschitz b i).1 f)) fun i => (h.lipschitz c i).2 f

theorem tri_D (l : a ≤ b) : Tri (K.D a) (K.D b) ((b - a) • K) := by
  refine (K.conv a).tri (K.conv b) (W₃ := fun v => (η v.1).toNNReal⁻¹ • (shape b v.1 - shape a v.1) • K.tw 0 (-η v.1)) (fun _ _ f => ?_) fun v => ?_
  · have e i : shape a i ≤ shape b i := by unfold shape; gcongr
    convert (((tendsto_shape b).sub (tendsto_shape a)).mul (K.tendsto_tw f)).comp tendsto_stages using 2 <;> simp [l, e, (η_pos _).le]; ring
  · have : Tri (K.cut (v.sec a)) (K.cut (v.sec b)) ((shape b v.1 - shape a v.1) • K.tw 1 0) := by unfold Stage.sec; apply tri_corner; gcongr
    simpa [wide] using (this.tw (-1) (-η v.1)).smul _

theorem D_le (a) (F : Cx 𝔅) : ∃ C, ∀ i {G H : Cx 𝔅} (f : F ⟶ G) (g : G ⟶ H) r, (∀ᶠ v : Stage 𝔅 in stages.1, ∀ k : ℕ, k * η v.1 = η i →
    (K.tw 0 (-η i)).nullity f ((v.sec a).pow k) + (K.tw (-1) (-η i)).corank g ((v.sec a).pow k) ≤ η i * r) → (K.D a).ρ (f ≫ g) ≤ r + η i * C := by
  obtain ⟨n, h⟩ := T.out
  obtain ⟨m, b⟩ := h.exists_small F (2 + (reach n + 1) + (reach n + 1))
  have z := b.nonneg
  refine ⟨Real.exp a * ((cost n + a) * ((cost n + a) * m)), fun i G H f g r e => le_of_tendsto (K.conv a _) ?_⟩
  have : ∀ᶠ v : Stage 𝔅 in stages.1, ((K.wide (v.sec a)).wide (v.sec a)).Small F 2 ((cost n + a) * ((cost n + a) * m)) :=
    eventually_stages <| .of_forall fun i => have ⟨s, k⟩ := h.exists (η_pos i).le
      s.eventually_generic_beats.mono fun x g => (k.wide _).small_stage (v := ⟨i, x⟩) g (k.small_stage (v := ⟨i, x⟩) g b a) a
  filter_upwards [e, this, tendsto_stages.eventually_ge_atTop i] with v e b l
  obtain ⟨k, o⟩ := exists_mul_η l
  have p := η_pos v.1; have q := η_pos i
  have x := (K.tw (-1) (-η i)).remainder_pow (f ≫ g) (v.sec a) (one_le_shape ..) (m := η v.1 ^ 2 * ((cost n + a) * ((cost n + a) * m)))
    (by positivity) k fun j u => by
      have u : (j + 1 : ℝ) ≤ k := mod_cast u
      grw [← b 1 (by simp) (-η i + j * η v.1 + 2 * η v.1) (by rw [abs_le]; constructor <;> push_cast <;> nlinarith [η_le i, j.cast_nonneg (α := ℝ)])]
      apply le_of_eq; simp [wide, Theory.h, p.le]; field_simp; congr 2; ring
  have y := (K.tw (-1) (-η i)).cut_comp f g ((v.sec a).pow k)
  simp only [tw_tw, neg_add_cancel, add_zero] at y
  grw [y, e k o, shape_pow_le a (o ▸ η_le i)] at x
  simp [o, sub_eq_add_neg] at x
  rw [wide_ρ _ _ p]; refine le_of_mul_le_mul_left ?_ q
  convert x using 1 <;> rw [← o] <;> field_simp

def IteratedDerivative (γ : List ℝ≥0) (K : Theory 𝔅) : Theory 𝔅 := γ.foldr D K

omit T in @[simp] theorem iteratedDerivative_nil : K.IteratedDerivative [] = K := rfl
omit T in @[simp] theorem iteratedDerivative_cons (a γ) : K.IteratedDerivative (a :: γ) = (K.IteratedDerivative γ).D a := rfl

omit T in
variable {K} in
theorem Dim.dim_iteratedDerivative (h : K.Dim n) : ∀ γ, (K.IteratedDerivative γ).Dim n := List.rec h fun a _ i => i.D a

instance (γ) : (K.IteratedDerivative γ).Tame := ⟨T.out.imp fun _ h => h.dim_iteratedDerivative γ⟩

@[simp] theorem iteratedDerivative_tw (γ j t) : (K.tw j t).IteratedDerivative γ = (K.IteratedDerivative γ).tw j t := by induction γ <;> simp [*]
theorem iteratedDerivative_wide (γ) (s : Sec 𝔅 w N) : (K.wide s).IteratedDerivative γ = (K.IteratedDerivative γ).wide s := by induction γ <;> simp [wide_D, *]

theorem tri_iteratedDerivative_append_cons (l : a ≤ b) (u v) : Tri (K.IteratedDerivative (u ++ a :: v)) (K.IteratedDerivative (u ++ b :: v)) ((b - a) • K.IteratedDerivative (u ++ v)) := by
  induction u with
  | nil => exact (K.IteratedDerivative v).tri_D l
  | cons c u i => simpa using (conv _ c).tri (conv _ c) (conv _ c) fun v => (((i.tensor _).smul _).tw ..).smul _

omit T in
variable {K} in
theorem Dim.small_dim_iteratedDerivative (h : K.Dim n) {γ : List ℝ≥0} {M : ℝ≥0} (l : ∀ a ∈ γ, a ≤ M) (b : K.Small F (c + γ.length * (reach n + 1)) m) :
    (K.IteratedDerivative γ).Small F c ((cost n + M) ^ γ.length * m) := by
  have := h.tame; have := b.nonneg
  induction γ generalizing c with
  | nil => simpa using b
  | cons a γ i =>
    rw [List.forall_mem_cons] at l
    replace i := @i (c + (reach n + 1)) l.2 (b.mono (by simp; linarith))
    refine fun j u t v => le_of_tendsto (((K.IteratedDerivative γ).conv a).tensor _ (𝟙 F)) (eventually_stages <| .of_forall fun r => ?_)
    have ⟨s, k⟩ := (h.dim_iteratedDerivative γ).exists (η_pos r).le
    refine s.eventually_generic_beats.mono fun x g => (k.small_stage (v := ⟨r, x⟩) g i a j u t v).trans ?_
    grw [l.1, List.length_cons, pow_succ', mul_assoc]

end Theory
end SteinbergForms.Round

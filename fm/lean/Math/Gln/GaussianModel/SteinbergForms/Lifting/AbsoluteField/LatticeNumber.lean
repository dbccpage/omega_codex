import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.NearlyFlatModules
import Gln.GaussianModel.SteinbergForms.Crossing.Depth.DeepLattice
import Gln.GaussianModel.SteinbergForms.Lifting.Functionals.FunctionalProperties

noncomputable section

namespace SteinbergForms.Lifting
open Filter Topology Finset CategoryTheory Limits RamanujanBound Degrees

variable {ι κ : Type} [Fintype κ] [DecidableEq κ] {n W : ℕ} {A : Nets κ n}

namespace Nets
variable (A) (W)

theorem koszul_mem {a} {x : Fin n → A.B} (k : A.degrees.IsChain a x) (I K : Finset (Fin n)) (i : K) :
    (if K.erase i = I then (-1 : ℤ) ^ #(K.filter (· < i.1)) • x i else 0) ∈ A.degrees.hom (a #I) (a #K) := by
  split_ifs with e; exacts [zsmul_mem (e ▸ k.erase i.2) _, zero_mem _]

def koszulBlock {a} {x : Fin n → A.B} (k : A.degrees.IsChain a x) : A.degrees.Block := ⟨fun I : Finset (Fin n) => a #I, fun K : Finset (Fin n) => a #K,
  fun I K => ∑ i : K, if K.erase i = I then (-1 : ℤ) ^ #(K.filter (· < i.1)) • x i else 0, fun I K => sum_mem fun i _ => A.koszul_mem k I K i⟩

def oneBlock (a : κ → ℕ) : A.degrees.Block := ⟨fun _ : Unit => a, fun _ : Unit => a, 1, fun _ _ => A.degrees.one_mem a⟩

@[irreducible] def defectOf : (A.degrees.Block → ℝ) →L[ℝ] ℝ := ∑ a ∈ window κ W, ∑ k,
  (∑ I : Finset (Fin n), .proj (A.oneBlock (a + Pi.single k #I)) - (2 : ℝ) • .proj (A.koszulBlock (A.isChain a k)))

@[simp] theorem defectOf_ranks {C : Type*} [Category* C] [Abelian C] [SemiLength C] (N : A.Mod C) : A.defectOf W N.ranks = A.defect W N := by
  have one a : len (N.obj a) = N.ranks (A.oneBlock a) :=
    .trans (b := rank (biproduct.matrix fun _ _ : Unit => N.act a a 1)) (.trans (b := rank (𝟙 (⨁ fun _ : Unit => N.obj a))) (by simp) (congrArg rank (by ext; simp))) rfl
  have e {a x} (k : A.degrees.IsChain a x) : rank (N.koszul a x) = N.ranks (A.koszulBlock k) := by
    unfold koszulBlock
    refine congrArg (fun m => rank (biproduct.matrix m)) (funext₂ fun I K => ?_)
    rw [Mod.act_sum _ _ (A.koszul_mem k I K), ← sum_coe_sort]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with e
    exacts [((N.actHom (a #I) (a #K)).map_zsmul _ ⟨_, e ▸ k.erase i.2⟩).symm, (map_zero (N.actHom _ _)).symm]
  simp only [defect, Mod.homology, fun a k => e (A.isChain a k), one]; simp [defectOf]

end Nets

namespace Field
open GaussianFoundations (Lin Tensor)
open RankTwoForms (ValuedField)
open RankTwoForms.ValuedField hiding len
open Nets IntegralOperators

variable {K : Lin} [Tensor K] [ValuedField K] {S : ι → A.Parts} {ν : Sides ι κ} {F : Functional S ν W} {D : LenCat ℚ} {t θ ε : ℝ} {I : Type} {l : Filter I}
  {C : Type} [SmallCategory C] [Abelian C] [SemiLength C] {σ : (κ → ℕ) → Type} [∀ a, Fintype (σ a)]

section
variable {α β α' β' : Type} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']

def matMap (a : α → β → IntegralOperators K) : K.Map α β := ((GaussianFoundations.Lin.Map.ofMat (.pull (⟨·, ()⟩))).comp (blockMap fun i j => val (a i j))).comp (.ofMat (.pull (·.1)))

@[simp] theorem matMap_apply (a : α → β → IntegralOperators K) (x j) : matMap a x j = ∑ i, val (a i j) (fun _ => x i) () := by simp [matMap]

theorem len_act_congr {f : K.Map α β} {g : K.Map α' β'} (p : α ≃ α') (q : β ≃ β') (h : ∀ x j, f (x ∘ p) j = g x (q j))
    (w : f.act (ball 0) ≤ ball 0) :
    Data.len (f.act (ball 0)) (ball θ) = Data.len (g.act (ball 0)) (ball θ) := by
  have e {α β : Type} [Fintype α] [Fintype β] (p : α ≃ β) t : (ball t : K.Mod β).map (.pull p) = ball t :=
    (map_ball_le _ t).antisymm fun x m => ⟨_, map_ball_le (.pull p.symm) t ⟨x, m, rfl⟩, by simp⟩
  obtain rfl : f = ((GaussianFoundations.Lin.Map.ofMat (.pull q)).comp g).comp (.ofMat (.pull p.symm)) := by ext x j; simp [← h, Function.comp_def]
  simp only [act_comp, act_ofMat, e] at w ⊢
  rw [len_map _ _ _ (by within [w])]
  congr 1; refine le_antisymm (fun x m => map_ball_le (.pull q.symm) θ ⟨_, m, by simp⟩) (GaussianFoundations.Lin.Sub.map_le_iff.1 (map_ball_le _ θ))

theorem blockMap_le (a : α → β → IntegralOperators K) : (blockMap fun i j => val (a i j)).act (ball 0) ≤ ball 0 := by
  have sum {γ : Type} [Fintype γ] (f : γ → K.Map (Σ _ : α, Unit) (Σ _ : β, Unit)) (h : ∀ i, (f i).act (ball 0) ≤ ball 0) : (∑ i, f i).act (ball 0) ≤ ball 0 :=
    sum_induction f (·.act (ball 0) ≤ ball 0) (fun _ _ a b => (act_add_le _ _ _).trans (sup_le a b)) (by simp) fun i _ => h i
  refine sum _ fun i => sum _ fun j => ?_
  grw [act_comp, act_comp, act_ofMat, act_ofMat, map_ball_le, ← lattice, lattice_le, map_ball_le]

end

theorem exists_reduce (q : ℚ →+* IntegralOperators K) (p : 0 < θ) : ∃ (D : LenCat ℚ) (E : Coef (IntegralOperators K) D), ∀ {α β : Type} [Fintype α] [Fintype β] (a : α → β → IntegralOperators K),
    rank (biproduct.matrix fun i j => E.hom (a i j)) = Data.len ((blockMap fun i j => val (a i j)).act (ball 0)) (ball θ) :=
  let ⟨D, Y, f, h⟩ := Lifting.exists_reduce q p; ⟨D, ⟨Y, f⟩, h⟩

def Coef.Torsion (E : Coef (IntegralOperators K) C) : Prop := ∃ t ≥ 0, E.rk (power K t) = 0

theorem Coef.rk_anti (E : Coef (IntegralOperators K) C) (p : 0 ≤ t) (l : t ≤ θ) : E.rk (power K θ) ≤ E.rk (power K t) :=
  E.isRank.mono (dvd_iff.2 (by rw [lattice_power p, lattice_power (p.trans l)]; gcongr))

theorem Coef.rk_le {R : Type} [Ring R] (E : Coef R C) (a) : E.rk a ≤ len E.obj := rank_le_src _

namespace Action
variable (ρ : Action A.degrees σ (IntegralOperators K))

variable (S) in
def Small : Prop := ∀ t : ℝ, ∃ k : ℕ, ∀ i a x y, power K t ∣ ρ.act a a x y ((S i).ϖ ^ k)

variable {ρ} in
theorem act_eq_zero {E : Coef (IntegralOperators K) D} {x a b s} (z : E.rk x = 0) (m : s ∈ A.degrees.hom a b) (d : ∀ i j, x ∣ ρ.act a b i j s) :
    (ρ.on E).act a b s = 0 := (ρ.frame E).ext fun j => (ρ.frame E).ext' fun i => by
  obtain ⟨y, e⟩ := d i j
  simp [(ρ.frame E).entry m, e, ← E.hom_comp, rank_eq_zero_iff.1 z]

variable {ρ} in
theorem Small.tors (h : ρ.Small S) {E : Coef (IntegralOperators K) D} : E.Torsion → Tors S (ρ.on E) := fun ⟨t, _, z⟩ i => (h t).imp fun _ d a => act_eq_zero z ((S i).pow_hom _ a) (d i a)

variable (A K σ) in
theorem exists_bound (V : ℕ) : ∃ c : ℕ, ∀ (ρ : Action A.degrees σ (IntegralOperators K)) {C : Type} [SmallCategory C] [Abelian C] [SemiLength C] (E : Coef (IntegralOperators K) C),
    A.size V (ρ.on E) ≤ c * len E.obj ∧ A.defect V (ρ.on E) ≤ c * len E.obj := by
  refine ⟨max (∑ a ∈ window κ V, Fintype.card (σ a)) (∑ a ∈ window κ V, ∑ k, ∑ I : Finset (Fin n), Fintype.card (σ (a + Pi.single k #I))), fun ρ _ _ _ _ E => ?_⟩
  have := len_nonneg E.obj
  constructor
  · grw [size, ρ.len_le E, ← le_max_left]; simp [sum_mul]
  simp only [defect, Mod.homology]; grw [ρ.len_le E, ← rank_nonneg, ← le_max_right]; simp [sum_mul]

theorem tendsto_ranks (q : ℚ →+* IntegralOperators K) {D : I → LenCat ℚ} {E : ∀ i, Coef (IntegralOperators K) (D i)} {E' : Coef (IntegralOperators K) C} {c : I → ℝ} {c'}
    (h : ∀ a, Tendsto (fun i => c i * (E i).rk a) l (𝓝 (c' * E'.rk a))) : Tendsto (fun i => c i • (ρ.on (E i)).ranks) l (𝓝 (c' • (ρ.on E').ranks)) :=
  tendsto_pi_nhds.2 fun m => by
    obtain ⟨k, x, e⟩ := (big_integers_of_ringHom_rat q).exists_rank fun (i : Σ i, σ (m.src i)) (j : Σ j, σ (m.tgt j)) => ρ.act _ _ i.2 j.2 (m.entry i.1 j.1)
    have {C : Type} [SmallCategory C] [Abelian C] [SemiLength C] (E : Coef (IntegralOperators K) C) : (ρ.on E).ranks m = k * E.rk x := (ρ.ranks_on E m).trans (e E.act)
    simpa [this, mul_left_comm k] using (h x).const_mul k

def defect (V : ℕ) : ℝ := A.defect V (ρ.on (generic K))

abbrev depthRanks : ℝ → A.degrees.Block → ℝ := A.degrees.depthRanks (fun a b s => matMap (ρ.act a b · · s)) fun _ => ⊤

end Action

theorem Coef.exists_rescale {R : Type} [Ring R] (E : Coef R D) (p : 0 < t) : ∃ (D' : LenCat ℚ) (E' : Coef R D'), ∀ a, E'.rk a = t * E.rk a :=
  ⟨_, ⟨_, (Amalgam.mapEnd (D.toRescale t p).toFunctor _).comp E.act⟩, fun _ => rank_map (D.toRescale t p).toFunctor _⟩

theorem len_ball_unit (l : t ≤ θ) : Data.len (ball t : K.Mod Unit) (ball θ) = θ - t := by
  simpa using len_twist_self (ball t : K.Mod Unit) (sub_nonneg.2 l)

theorem exists_standard (q : ℚ →+* IntegralOperators K) (p : 0 < θ) : ∃ (D : LenCat ℚ) (E : Coef (IntegralOperators K) D), len E.obj = 1 ∧
    (∀ t ∈ Set.Icc 0 θ, E.rk (power K t) = 1 - t / θ) ∧ ∀ ρ : Action A.degrees σ (IntegralOperators K), (ρ.on E).ranks = θ⁻¹ • ρ.depthRanks θ := by
  obtain ⟨_, E₀, h⟩ := exists_reduce q p
  obtain ⟨D, E, e⟩ := E₀.exists_rescale (inv_pos.2 p)
  have v {a : IntegralOperators K} {t} (k : a.lattice = ball t) (m : t ∈ Set.Icc 0 θ) : E.rk a = 1 - t / θ := by
    have : E₀.rk a = rank (biproduct.matrix fun _ _ : Unit => E₀.hom a) :=
      .trans (b := rank (biproduct.map fun _ : Unit => E₀.hom a)) (by simp [Coef.rk]) (congrArg rank (by ext; simp))
    rw [e, this, h, len_act_congr (g := val a) (.sigmaPUnit _) (.sigmaPUnit _) (fun x ⟨_, _⟩ => by simp) (blockMap_le _), ← lattice, k, len_ball_unit m.2]; field_simp
  refine ⟨D, E, by simpa using @v 1 0 (by simp [lattice]) ⟨le_rfl, p.le⟩, fun t m => v (lattice_power m.1) m, fun ρ => ?_⟩
  have := ρ.tendsto_ranks q (l := pure ()) (E := fun _ => E) (E' := E₀) (c := fun _ => 1) (c' := θ⁻¹) (by simp [e])
  rw [one_smul, tendsto_const_nhds_iff] at this
  refine this.trans (congrArg _ (funext fun m => (ρ.ranks_on E₀ m).trans ((h _).trans ?_)))
  refine (len_act_congr (g := blockMap fun i j => matMap (ρ.act (m.src i) (m.tgt j) · · (m.entry i j))) (.sigmaPUnit _) (.sigmaPUnit _)
    (fun x ⟨⟨_, _⟩, _⟩ => by simp [Fintype.sum_sigma]) (blockMap_le _)).trans ?_
  simp [Degrees.depthRanks, show GaussianFoundations.Lin.Sub.sigma (fun i => (⊤ : K.Sub (σ (m.src i)))) = ⊤ by ext; simp]

variable (l) in
structure Deep {D : I → LenCat ℚ} (E : ∀ i, Coef (IntegralOperators K) (D i)) : Prop where
  torsion (i) : (E i).Torsion
  len_eq (i) : len (E i).obj = 1
  tendsto : ∀ t ≥ 0, Tendsto (fun i => (E i).rk (power K t)) l (𝓝 1)

theorem Deep.tendsto_rk {D : I → LenCat ℚ} {E : ∀ i, Coef (IntegralOperators K) (D i)} (h : Deep l E) (a) : Tendsto (fun i => (E i).rk a) l (𝓝 ((generic K).rk a)) :=
  rk_generic a ▸ tendsto_generic (fun i => (E i).isRank) (by simp [h.len_eq]) h.tendsto a

theorem Deep.tendsto_defect {D : I → LenCat ℚ} {E : ∀ i, Coef (IntegralOperators K) (D i)} (h : Deep l E) (q : ℚ →+* IntegralOperators K) (ρ : Action A.degrees σ (IntegralOperators K)) (V) :
    Tendsto (fun i => A.defect V (ρ.on (E i))) l (𝓝 (ρ.defect V)) := by
  simpa [Function.comp_def, Action.defect] using ((A.defectOf V).continuous.tendsto _).comp
    (ρ.tendsto_ranks q (c := fun _ => 1) (c' := 1) fun a => (h.tendsto_rk a).const_mul 1)

variable (A σ) in
theorem exists_deep (q : ℚ →+* IntegralOperators K) : ∃ (D : ℝ → LenCat ℚ) (E : ∀ θ, Coef (IntegralOperators K) (D θ)), Deep atTop E ∧ ∀ θ ≥ 1,
    (∀ t ∈ Set.Icc 0 θ, (E θ).rk (power K t) = 1 - t / θ) ∧ ∀ ρ : Action A.degrees σ (IntegralOperators K), (ρ.on (E θ)).ranks = θ⁻¹ • ρ.depthRanks θ := by
  have p (θ : ℝ) : 0 < max θ 1 := by positivity
  choose D E one r e using fun θ => exists_standard (A := A) (σ := σ) q (p θ)
  refine ⟨D, E, ⟨fun θ => ⟨_, (p θ).le, by simp [r θ _ ⟨(p θ).le, le_rfl⟩, (p θ).ne']⟩, one, fun t z => ?_⟩, fun θ l => by
    simpa only [max_eq_left l] using And.intro (r θ) (e θ)⟩
  refine Tendsto.congr' (f₁ := fun θ => 1 - t / max θ 1) ((eventually_ge_atTop t).mono fun θ l => (r θ t ⟨z, le_max_of_le_left l⟩).symm) ?_
  simpa using ((tendsto_atTop_mono (le_max_left · (1 : ℝ)) tendsto_id).const_div_atTop t).const_sub 1

variable (σ)
variable [Finite ι] [NeZero n] (q : ℚ →+* IntegralOperators K)
include q

variable (F) in
theorem exists_layer : ∃ V : ℕ, ∀ ρ : Action A.degrees σ (IntegralOperators K), ρ.Small S → ∀ ε > 0, ∃ t > 0, ∃ x : ℝ, ∃ Λ : ℕ, ∀ {D : LenCat ℚ} (E : Coef (IntegralOperators K) D),
    E.rk (power K t ^ 2) = 0 → |F (ρ.on E).ranks - x * len E.obj| + W * A.defect W (ρ.on E) ≤
      min (V * len E.obj) ((V * ρ.defect V + ε) * len E.obj + Λ * (len E.obj - 2 * E.rk (power K t))) := by
  obtain ⟨V, cont⟩ := Functional.continuous.{0} ι κ n W
  obtain ⟨c, bound⟩ := Action.exists_bound A K σ W
  refine ⟨2 * (V + W) + 3 * W * c, fun ρ small ε p => ?_⟩
  obtain ⟨D₀, E₀, deep, std⟩ := exists_deep A σ q
  obtain ⟨θ, lt, one⟩ := (((((deep.tendsto_defect q ρ V).const_mul (V : ℝ)).add ((deep.tendsto_defect q ρ W).const_mul (W : ℝ))).eventually_lt_const
    (lt_add_of_pos_right _ (half_pos p))).and (eventually_ge_atTop 1)).exists
  obtain ⟨t, rfl⟩ : ∃ t, θ = 2 * t := ⟨θ / 2, by ring⟩
  have pos : 0 < t := by linarith
  have abs {D : LenCat ℚ} {E : Coef (IntegralOperators K) D} (h : E.Torsion) : |F (ρ.on E).ranks| ≤ W * (c * len E.obj) := by
    grw [← (bound ρ E).1]; exact F.valid.abs_le (small.tors h)
  set x := F (ρ.on (E₀ (2 * t))).ranks
  have easy {D : LenCat ℚ} (E : Coef (IntegralOperators K) D) (z : E.rk (power K t ^ 2) = 0) :
      |F (ρ.on E).ranks - x * len E.obj| + W * A.defect W (ρ.on E) ≤ 3 * W * c * len E.obj := by
    have := len_nonneg E.obj
    grw [abs_sub, abs_mul, abs (deep.torsion _), deep.len_eq, abs ⟨_, by positivity, (E.isRank.power_pow pos.le 2).symm.trans z⟩, (bound ρ E).2, abs_of_nonneg this]
    linarith
  have le : V * ρ.defect V + W * ρ.defect W ≤ (2 * (V + W) + 3 * W * c : ℕ) * ρ.defect (2 * (V + W) + 3 * W * c) := by
    simp only [Action.defect]
    have m U (l : U ≤ V + W) : A.defect U (ρ.on (generic K)) ≤ A.defect (2 * (V + W) + 3 * W * c) (ρ.on (generic K)) := A.defect_mono _ (by omega)
    grw [m V (by simp), m W (by simp), ← add_mul]
    exact mul_le_mul_of_nonneg_right (by norm_cast; omega) (defect_nonneg ..)
  suffices ∃ Λ : ℕ, ∀ (D : LenCat ℚ) (E : Coef (IntegralOperators K) D), E.rk (power K t ^ 2) = 0 → |F (ρ.on E).ranks - x * len E.obj| + W * A.defect W (ρ.on E) ≤
      (V * ρ.defect V + W * ρ.defect W + ε) * len E.obj + Λ * (len E.obj - 2 * E.rk (power K t)) from
    ⟨t, pos, x, this.imp fun _ h D E z => le_min ((easy E z).trans (by gcongr; simp; norm_cast; omega)) ((h D E z).trans (by gcongr; simp))⟩
  by_contra! h
  choose D E z bad using h
  have flaw j : 0 ≤ len (E j).obj - 2 * (E j).rk (power K t) := by have := (E j).isRank.antitone (power K t) zero_le_one; simp [z] at this; linarith
  have nn j : 0 ≤ (V * ρ.defect V + W * ρ.defect W + ε) * len (E j).obj := by
    unfold Action.defect; positivity [defect_nonneg A V (ρ.on (generic K)), defect_nonneg A W (ρ.on (generic K)), len_nonneg (E j).obj]
  have key (j : ℕ) : j * (len (E j).obj - 2 * (E j).rk (power K t)) < 3 * W * c * len (E j).obj := by linarith [easy _ (z j), bad j, nn j]
  have size j : 0 < len (E j).obj := pos_of_mul_pos_right ((mul_nonneg j.cast_nonneg (flaw j)).trans_lt (key j)) (by positivity)
  have lim := ρ.tendsto_ranks q (l := atTop) (E := E) (E' := E₀ (2 * t)) (c := fun j => (len (E j).obj)⁻¹) (c' := 1) <| by
    refine tendsto_flat (fun j => (E j).isRank.const_mul (by simp)) ((E₀ _).isRank.const_mul zero_le_one) pos.le (by simp [(size _).ne']) (fun i m => ?_) fun i m => ?_
    · interval_cases i; simp [(size _).ne']; swap; simp [z]
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (by simp) ((eventually_gt_atTop 0).mono fun j p => ?_) (tendsto_const_div_atTop_nhds_zero_nat (3 * W * c / 2 : ℝ)))
      have := size j
      rw [pow_one, dist_comm, Real.dist_eq, abs_of_nonneg] <;> push_cast <;> field_simp <;> linarith [key j, flaw j]
    rw [(E₀ _).isRank.power_pow pos.le, (std _ one).1 _ ⟨by positivity, by gcongr; exact_mod_cast m⟩]; field_simp
  rw [one_smul] at lim
  obtain ⟨k, d⟩ := small ((2 : ℕ) * t)
  have near := cont F (ρ.on (E₀ (2 * t))) atTop (fun j => (ρ.on (E j)).map ((D j).toRescale _ (inv_pos.2 (size j))).toFunctor) k
    (fun j i a => by simp [Action.act_eq_zero (((E j).isRank.power_pow pos.le 2).symm.trans (z j)) ((S i).pow_hom _ a) (d i a)])
    (by simpa only [Mod.ranks_map] using tendsto_pi_nhds.1 lim) (ε / 4) (by positivity)
  obtain ⟨j, a, b⟩ := (near.and (((((A.defectOf W).continuous.tendsto _).comp lim).const_mul (W : ℝ)).eventually_lt_const
    (lt_add_of_pos_right _ (show 0 < ε / 4 by positivity)))).exists
  simp only [Mod.ranks_map, F.smul, Function.comp, map_smul, defectOf_ranks, smul_eq_mul] at a b
  refine (bad j).not_ge (le_add_of_le_of_nonneg ((div_le_iff₀ (size j)).1 ?_) (mul_nonneg j.cast_nonneg (flaw j)))
  rw [add_div, ← abs_of_pos (size j), ← abs_div, abs_of_pos (size j), sub_div, mul_div_cancel_right₀ _ (size j).ne', mul_div_assoc, div_eq_inv_mul, div_eq_inv_mul]
  linarith

theorem exists_near' (long : F.IsLong) : ∃ V : ℕ, ∀ ρ : Action A.degrees σ (IntegralOperators K), ρ.Small S → ∀ ε > 0, ∃ t ≥ 0, ∃ x : ℝ, ∀ {D : LenCat ℚ} (E : Coef (IntegralOperators K) D),
    E.Torsion → |F (ρ.on E).ranks - x * len E.obj| ≤ (V * ρ.defect V + ε) * len E.obj + V * (len E.obj - E.rk (power K t)) := by
  refine (exists_layer F σ q).imp fun V h ρ small ε p => ?_
  obtain ⟨t, pos, x, Λ, h⟩ := h ρ small _ (half_pos p)
  obtain ⟨J, big⟩ := exists_nat_ge (Λ / ε)
  refine ⟨(2 * J : ℕ) * t, by positivity, x, fun {D} E tors => ?_⟩
  choose P next ext a b using fun E : Coef (IntegralOperators K) D => E.exists_step (fun x => (commute_power t x).pow_left 2) ρ
  obtain ⟨H, e⟩ : ∃ H : ℕ → ℝ, ∀ i, E.rk (power K t ^ i) = H i := ⟨_, fun _ => rfl⟩
  have rk j i : (next^[j] E).rk (power K t ^ i) = H (2 * j + i) := by
    induction j generalizing i with
    | zero => simp [e]
    | succ j h => rw [Function.iterate_succ_apply', a, ← pow_add, h]; ring_nf
  have part j i (l : i ≤ 2) : (P (next^[j] E)).rk (power K t ^ i) = H (2 * j + i) - H (2 * (j + 1)) := by rw [b _ _ _ (pow_sub_mul_pow _ l), rk, rk]; rfl
  obtain ⟨k, z⟩ : ∃ k, H (2 * (J + k)) = 0 := by
    obtain ⟨s, p, z⟩ := tors
    refine (exists_nat_ge (s / t)).imp fun k l => e _ ▸ (E.isRank.nonneg _).antisymm' ?_
    rw [E.isRank.power_pow pos.le, ← z]; rw [div_le_iff₀ pos] at l
    exact E.rk_anti p (l.trans (by gcongr; omega))
  have chain := long _ (J + k) (fun j => ρ.on (next^[j] E)) _ (small.tors tors) fun j _ => Function.iterate_succ_apply' next j E ▸ ext _
  have zero : (ρ.on (next^[J + k] E)).ranks = (0 : ℝ) • 0 := funext fun m => by
    have := rk (J + k) 0
    simp [z] at this
    rw [Action.ranks_on, smul_zero]; exact (rank_nonneg _).antisymm' ((rank_le_src _).trans (by simp [this]))
  dsimp only at chain
  rw [← defectOf_ranks, zero, F.smul, map_smul, zero_mul, zero_smul, sub_zero, zero_add, mul_sum] at chain
  have step j := h (P (next^[j] E)) ((part j 2 le_rfl).trans (sub_self _))
  have one j := part j 1 (by simp)
  have size j := part j 0 (by simp)
  simp only [pow_one, pow_zero, Coef.rk_one, add_zero] at one size
  simp only [one, size, le_min_iff] at step
  have anti := E.isRank.antitone (power K t)
  have mono i : H (i + 1) ≤ H i := by simpa only [← pow_succ, e] using E.isRank.left (power K t ^ i) (power K t)
  simp only [e] at anti
  have s₁ := sum_le_sum fun j (_ : j ∈ range J) => (step j).1
  have s₂ := sum_le_sum fun j (_ : j ∈ range k) => (step (J + j)).2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (c := (H (2 * (J + j)) - H (2 * (J + j) + 1)) - (H (2 * (J + (j + 1))) - H (2 * (J + (j + 1)) + 1)))
      (by have := anti (2 * (J + j) + 1).le_succ; simp only [Nat.succ_eq_add_one] at this; ring_nf at this ⊢; linarith) Λ.cast_nonneg))
  have tail : Λ * (H (2 * J) - H (2 * J + 1)) ≤ ε / 2 * H 0 := by
    have := card_nsmul_le_sum (range (2 * J)) _ _ fun i m => anti (Finset.mem_range.1 m).le
    simp only [sum_range_sub' H, card_range, nsmul_eq_mul] at this; push_cast at this
    nlinarith [(div_le_iff₀ p).1 big, mono (2 * J), e (2 * J) ▸ E.isRank.nonneg _]
  have tri := abs_sum_le_sum_abs (fun j => F (ρ.on (P (next^[j] E))).ranks - x * (H (2 * j) - H (2 * (j + 1)))) (range (J + k))
  rw [sum_sub_distrib, ← mul_sum, sum_range_sub' fun j => H (2 * j), z, sum_range_add fun j => |_|] at tri
  rw [← mul_sum, sum_range_sub' fun j => H (2 * j), sum_add_distrib] at s₁
  simp only [add_assoc J] at s₂ tri
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum _ _ (Λ : ℝ), ← mul_sum _ _ (_ + _), sum_range_sub' fun j => H (2 * (J + j)),
    sum_range_sub' fun j => H (2 * (J + j)) - H (2 * (J + j) + 1), z] at s₂
  rw [sum_range_add fun j => (W : ℝ) * _] at chain
  rw [← E.isRank.power_pow pos.le, e, show len E.obj = H 0 by simp [← e]]
  simp only [mul_zero, add_zero, sub_zero, Function.iterate_zero, id] at tri s₁ s₂ chain
  have drop : (V * ρ.defect V + ε / 2) * H (2 * J) ≤ (V * ρ.defect V + ε / 2) * H 0 :=
    mul_le_mul_of_nonneg_left (antitone_nat_of_succ_le mono (by simp)) (by unfold Action.defect; positivity [defect_nonneg A V (ρ.on (generic K))])
  grw [abs_sub_le _ (∑ j ∈ range (J + k), F (ρ.on (P (next^[j] E))).ranks)]
  linarith [mul_nonneg Λ.cast_nonneg (sub_nonneg.2 ((mono (2 * (J + k))).trans z.le))]

theorem exists_near (long : F.IsLong) : ∃ V : ℕ, ∀ ρ : Action A.degrees σ (IntegralOperators K), ρ.Small S → ∀ ε > 0, ∃ t ≥ 0, ∀ {D : LenCat ℚ} (E : Coef (IntegralOperators K) D), E.Torsion →
    |F (ρ.on E).ranks - F.number ρ.depthRanks * len E.obj| ≤ (2 * V * ρ.defect V + ε) * len E.obj + V * (len E.obj - E.rk (power K t)) := by
  refine (exists_near' σ q long).imp fun V h ρ small ε p => ?_
  obtain ⟨t, pos, x, h⟩ := h ρ small (ε / 3) (by positivity)
  obtain ⟨_, E, deep, std⟩ := exists_deep A σ q
  have ev : ∀ᶠ θ in atTop, F (ρ.depthRanks θ) / θ ∈ Metric.closedBall x (V * ρ.defect V + 2 * ε / 3) := by
    filter_upwards [eventually_ge_atTop 1, (((deep.tendsto t pos).const_sub 1).const_mul (V : ℝ)).eventually_lt_const (u := ε / 3) (by simpa)] with θ l s
    have := h _ (deep.torsion θ)
    rw [(std θ l).2, F.smul, deep.len_eq, mul_one, inv_mul_eq_div] at this
    exact this.trans (by linarith)
  rw [Real.closedBall_eq_Icc] at ev
  have near : |x - F.number ρ.depthRanks| ≤ V * ρ.defect V + 2 * ε / 3 := by
    rw [← Real.dist_eq, ← Metric.mem_closedBall', Real.closedBall_eq_Icc]
    obtain ⟨a, b⟩ := eventually_and.1 ev
    exact ⟨le_limsup_of_frequently_le a.frequently ⟨_, b⟩, limsup_le_of_le (.of_frequently_ge a.frequently) b⟩
  refine ⟨t, pos, fun E tors => ?_⟩
  have := len_nonneg E.obj
  grw [abs_sub_le _ (x * len E.obj), h E tors, ← sub_mul, abs_mul, near, abs_of_nonneg this]; linarith

theorem exists_eventually (long : F.IsLong) : ∃ V : ℕ, ∀ ρ : Action A.degrees σ (IntegralOperators K), ρ.Small S → ∀ {I : Type} {l : Filter I} {D : I → LenCat ℚ}
    {E : ∀ i, Coef (IntegralOperators K) (D i)}, Deep l E → ∀ ε > 0, ∀ᶠ i in l, |F (ρ.on (E i)).ranks - F.number ρ.depthRanks| ≤ 2 * V * ρ.defect V + ε := by
  refine (exists_near σ q long).imp fun V h ρ small I l D E deep ε p => ?_
  obtain ⟨t, pos, h⟩ := h ρ small _ (half_pos p)
  filter_upwards [(((deep.tendsto t pos).const_sub 1).const_mul (V : ℝ)).eventually_lt_const (u := ε / 2) (by simpa)] with i s
  have := h _ (deep.torsion i)
  rw [deep.len_eq, mul_one] at this; linarith

end Field
end SteinbergForms.Lifting

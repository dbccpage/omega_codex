import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.Completion
import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.Filtration
import Gln.ForMathlib.Topology.Ultralimit

open Filter Topology ValuedModule RankModule MetricLattice

noncomputable section
namespace FontaineMazurTheory.Release

local notation "𝒰" => (Filter.hyperfilter ℕ : Filter ℕ)

theorem exists_diagonal {α : ℕ → Type*} [∀ k, Nonempty (α k)] {P : ℝ → ∀ k, α k → Prop}
    (mono : ∀ {ε ε' k a}, ε ≤ ε' → P ε k a → P ε' k a) (h : ∀ ε > 0, ∀ᶠ k in 𝒰, ∃ a, P ε k a) :
    ∃ A : ∀ k, α k, ∀ ε > 0, ∀ᶠ k in 𝒰, P ε k (A k) := by
  classical
  let Q (k n : ℕ) := ∃ a, P (1 / (n + 1)) k a
  choose! A hA using fun k (h : Q k (Nat.findGreatest (Q k) k)) => h
  refine ⟨A, fun ε pos => ?_⟩
  obtain ⟨n, lt⟩ := exists_nat_one_div_lt pos
  filter_upwards [h (1 / (n + 1)) (by positivity), Nat.hyperfilter_le_atTop (eventually_ge_atTop n)]
    with k (hk : Q k n) (le : n ≤ k)
  exact mono ((Nat.one_div_le_one_div (Nat.le_findGreatest le hk)).trans lt.le)
    (hA k (Nat.findGreatest_spec le hk))

variable {K : ℕ → Type} [∀ k, Field (K k)] [∀ k, CharZero (K k)] (M : ∀ k, RankModule (K k))
  {ι κ : Type} [Fintype ι] [Fintype κ]

omit [∀ k, CharZero (K k)] in
variable {M} in
theorem tendsto_limUnder_val (A : ∀ k, (M k).Sub ι) :
    Tendsto (fun k => val (A k)) 𝒰 (𝓝 (limUnder 𝒰 fun k => val (A k))) :=
  Ultrafilter.tendsto_limUnder_of_norm_le _ (M := Fintype.card ι) <| .of_forall fun k => by
    rw [Real.norm_of_nonneg (CompleteMetricLattice.val_nonneg _)]
    exact (dim_mono le_top).trans_eq dim_top

def families : Premodule ℚ where
  Obj ι _ := ∀ k, (M k).Sub ι
  hom A B :=
    { carrier := {t | ∀ k, t.map (Rat.castHom (K k)) ∈ (A k).hom (B k)}
      zero_mem' k := by simp
      add_mem' hs ht k := by
        rw [Matrix.map_add _ (map_add _)]
        exact add_mem (hs k) (ht k)
      smul_mem' c t ht k := by
        convert Submodule.smul_mem _ (c : K k) (ht k)
        ext
        simp }
  mapSup A t B k := (A k).mapSup (t.map (Rat.castHom _)) (B k)
  infComap A t B k := (A k).infComap (t.map (Rat.castHom _)) (B k)
  val A := limUnder 𝒰 fun k => val (A k)
  nonempty _ _ := inferInstance
  one_mem A k := by simp [Sub.one_mem_hom_iff_le]
  mul_mem hs ht k := by
    rw [Matrix.map_mul]
    exact Sub.mul_mem_hom (hs k) (ht k)
  mem_mapSup := (forall_congr' fun k => by rw [Sub.mem_mapSup_hom, Matrix.map_mul]).trans forall_and
  mem_infComap :=
    (forall_congr' fun k => by rw [Sub.mem_hom_infComap_iff, Matrix.map_mul]).trans forall_and
  val_mono h := le_of_tendsto_of_tendsto' (tendsto_limUnder_val _) (tendsto_limUnder_val _) fun k =>
    val_mono (by simpa [Sub.one_mem_hom_iff_le] using h k)
  modular A t B := tendsto_nhds_unique
    (((tendsto_limUnder_val _).add (tendsto_limUnder_val _)).congr fun _ =>
      val_mapSup_add_val_infComap ..) ((tendsto_limUnder_val A).add (tendsto_limUnder_val B))

theorem toSub_mono {A B : ∀ k, (M k).Sub ι} (le : A ≤ B) :
    (families M).toSub A ≤ (families M).toSub B := by
  classical
  exact Sub.one_mem_hom_iff_le.1 (Premodule.mem_toSub_hom (C := families M) fun k => by
    simpa [Sub.one_mem_hom_iff_le] using le k)

theorem tendsto_val_toSub (A : ∀ k, (M k).Sub ι) :
    Tendsto (fun k => val (A k)) 𝒰 (𝓝 (val ((families M).toSub A))) :=
  Premodule.val_toSub (C := families M) A ▸ tendsto_limUnder_val A

def ultraproduct : RankModule ℚ where
  toValuedModule := (families M).completion
  boundedOrder ι _ :=
    { bot := (families M).toSub (⊥ : ∀ k, (M k).Sub ι)
      top := (families M).toSub (⊤ : ∀ k, (M k).Sub ι)
      bot_le S := (Premodule.denseRange_toSub ι _).induction_on S isClosed_Ici fun _ =>
        toSub_mono M bot_le
      le_top S := (Premodule.denseRange_toSub ι _).induction_on S isClosed_Iic fun _ =>
        toSub_mono M le_top }
  valuation_bot ι _ := tendsto_nhds_unique (tendsto_val_toSub M ⊥)
    (tendsto_const_nhds.congr fun k => ((M k).valuation_bot ι).symm)
  val_top ι _ := tendsto_nhds_unique (tendsto_val_toSub M ⊤)
    (tendsto_const_nhds.congr fun k => ((M k).val_top ι).symm)

def ulim (A : ∀ k, (M k).Sub ι) : (ultraproduct M).Sub ι := (families M).toSub A

variable {M} (A A' : ∀ k, (M k).Sub ι) (t : Matrix κ ι ℚ) (B : ∀ k, (M k).Sub κ)

theorem ultralimit_mapSup :
    ulim M (fun k => (A k).mapSup (t.map (Rat.castHom _)) (B k)) = (ulim M A).mapSup t (ulim M B) :=
  Premodule.toSub_mapSup (C := families M) A B t

theorem ultralimit_infComap : ulim M (fun k => (A k).infComap (t.map (Rat.castHom _)) (B k)) =
    (ulim M A).infComap t (ulim M B) :=
  Premodule.toSub_infComap (C := families M) A B t

@[simp] theorem ultralimit_bot : ulim M (fun _ => ⊥) = (⊥ : (ultraproduct M).Sub ι) := rfl

@[simp] theorem ultralimit_top : ulim M (fun _ => ⊤) = (⊤ : (ultraproduct M).Sub ι) := rfl

theorem tendsto_val_ultralimit : Tendsto (fun k => val (A k)) 𝒰 (𝓝 (val (ulim M A))) :=
  tendsto_val_toSub M A

theorem denseRange_ultralimit : DenseRange (ulim M (ι := ι)) := Premodule.denseRange_toSub ι (families M)

attribute [irreducible] ulim ultraproduct

theorem tendsto_dim_ultralimit : Tendsto (fun k => dim (A k)) 𝒰 (𝓝 (dim (ulim M A))) := tendsto_val_ultralimit A

theorem ultralimit_sup : ulim M (fun k => A k ⊔ A' k) = ulim M A ⊔ ulim M A' := by
  classical simpa using ultralimit_mapSup A 1 A'

theorem ultralimit_inf : ulim M (fun k => A k ⊓ A' k) = ulim M A ⊓ ulim M A' := by
  classical simpa using ultralimit_infComap A 1 A'

theorem tendsto_dist_ultralimit :
    Tendsto (fun k => dist (A k) (A' k)) 𝒰 (𝓝 (dist (ulim M A) (ulim M A'))) := by
  simp only [MetricLattice.dist_eq, ← ultralimit_sup, ← ultralimit_inf]
  exact (tendsto_val_ultralimit _).sub (tendsto_val_ultralimit _)

variable {A A' t B}

theorem ultralimit_eq_iff_tendsto_dist : ulim M A = ulim M A' ↔ Tendsto (fun k => dist (A k) (A' k)) 𝒰 (𝓝 0) :=
  ⟨fun h => by simpa [h] using tendsto_dist_ultralimit A A',
    fun h => dist_eq_zero.1 (tendsto_nhds_unique (tendsto_dist_ultralimit A A') h)⟩

theorem ultralimit_eq_of_dist_le (h : ∀ ε > 0, ∀ᶠ k in 𝒰, dist (A k) (A' k) ≤ ε) : ulim M A = ulim M A' :=
  eq_of_forall_dist_le fun ε pos => le_of_tendsto (tendsto_dist_ultralimit A A') (h ε pos)

theorem ultralimit_congr₃ (h : ∀ᶠ k in 𝒰, A k = A' k) : ulim M A = ulim M A' :=
  ultralimit_eq_of_dist_le fun ε pos => h.mono fun k eq => by simp [eq, pos.le]

theorem mem_hom_ultralimit (h : ∀ k, t.map (Rat.castHom _) ∈ (A k).hom (B k)) :
    t ∈ (ulim M A).hom (ulim M B) := by
  convert Sub.mem_hom_mapSup (ulim M A) t (ulim M B) using 2
  rw [← ultralimit_mapSup]
  exact congrArg _ (funext fun k => le_antisymm (Sub.right_le_mapSup ..) (Sub.mapSup_le_iff.2 ⟨h k, le_rfl⟩))

theorem ultralimit_mono₃ (h : ∀ k, A k ≤ A' k) : ulim M A ≤ ulim M A' := by
  simp only [← inf_eq_left, ← ultralimit_inf] at h ⊢
  simp only [h]

theorem ultralimit_pi {J : Type} [Fintype J] {μ : J → Type} [∀ j, Fintype (μ j)] (e : (Σ j, μ j) ≃ ι)
    (A : ∀ j k, (M k).Sub (μ j)) :
    ulim M (fun k => Sub.pi e (A · k)) = Sub.pi e fun j => ulim M (A j) := by
  classical
  refine Sub.eq_pi_iff.2 fun j => ⟨mem_hom_ultralimit fun k => ?_, mem_hom_ultralimit fun k => ?_⟩
  · simpa [← Matrix.submatrix_map] using ((Sub.eq_pi_iff (e := e) (S := (A · k))).1 rfl j).1
  · rw [Matrix.selectionMatrix_map]
    exact ((Sub.eq_pi_iff (e := e) (S := (A · k))).1 rfl j).2

theorem ultralimit_box (A : ι → ∀ k, (M k).Sub Unit) :
    ulim M (fun k => Sub.box (A · k)) = Sub.box fun j => ulim M (A j) := ultralimit_pi ..

theorem ultralimit_surjective₂ : Function.Surjective (ulim M (ι := ι)) := fun S => by
  choose A near using fun n : ℕ =>
    (denseRange_ultralimit (M := M)).exists_dist_lt S (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨D, hD⟩ := exists_diagonal (α := fun k => (M k).Sub ι)
    (P := fun ε k a => ∀ n : ℕ, ε ≤ 1 / (n + 1) → dist a (A n k) ≤ 2 * (1 / (n + 1)))
    (fun le h n hn => h n (le.trans hn)) fun ε pos => by
      obtain ⟨m, lt⟩ := exists_nat_one_div_lt pos
      have close (n) (hn : n ∈ Finset.Iic m) : ∀ᶠ k in 𝒰, dist (A m k) (A n k) ≤ 2 * (1 / (n + 1)) :=
        (tendsto_dist_ultralimit (A m) (A n)).eventually_le_const <| by
          linarith [dist_triangle_left (ulim M (A m)) (ulim M (A n)) S, near m, near n,
            Nat.one_div_le_one_div (α := ℝ) (Finset.mem_Iic.1 hn)]
      filter_upwards [(eventually_all_finset _).2 close] with k hk
      refine ⟨A m k, fun n le => hk n (Finset.mem_Iic.2 (le_of_not_gt fun gt => ?_))⟩
      linarith [Nat.one_div_le_one_div (α := ℝ) gt.le]
  refine ⟨D, eq_of_forall_dist_le fun ε pos => ?_⟩
  obtain ⟨n, lt⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
  linarith [dist_triangle_right (ulim M D) S (ulim M (A n)), near n, le_of_tendsto
    (tendsto_dist_ultralimit D (A n)) ((hD _ Nat.one_div_pos_of_nat).mono fun k h => h n le_rfl)]

theorem exists_ultralimit_eq_of_dense {D : ∀ k, Set ((M k).Sub ι)} (dense : ∀ k, Dense (D k))
    (S : (ultraproduct M).Sub ι) : ∃ A : ∀ k, (M k).Sub ι, (∀ k, A k ∈ D k) ∧ ulim M A = S := by
  obtain ⟨B, rfl⟩ := ultralimit_surjective₂ S
  choose A mem near using fun k => (dense k).exists_dist_lt (B k) (Nat.one_div_pos_of_nat (n := k))
  exact ⟨A, mem, .symm <| ultralimit_eq_iff_tendsto_dist.2 <| squeeze_zero (fun _ => dist_nonneg) (near · |>.le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop)⟩

theorem exists_ultralimitHom₃ (φ : ∀ k, (M k).Hom (M k)) : ∃ ψ : (ultraproduct M).Hom (ultraproduct M),
    ∀ {ι : Type} [Fintype ι] (A : ∀ k, (M k).Sub ι),
      ψ.app (ulim M A) = ulim M fun k => (φ k).app (A k) := by
  choose out eq using fun (ι : Type) [Fintype ι] => ultralimit_surjective₂ (M := M) (ι := ι)
  have key {ι : Type} [Fintype ι] (A : ∀ k, (M k).Sub ι) :
      (ulim M fun k => (φ k).app (out ι (ulim M A) k)) = ulim M fun k => (φ k).app (A k) := by
    simpa only [ultralimit_eq_iff_tendsto_dist, (Hom.isometry_app _).dist_eq] using eq ι (ulim M A)
  have keeps {ι : Type} [Fintype ι] (A : ∀ k, (M k).Sub ι) :
      val (ulim M fun k => (φ k).app (A k)) = val (ulim M A) :=
    tendsto_nhds_unique (tendsto_val_ultralimit _) ((tendsto_val_ultralimit A).congr fun k => ((φ k).dim_app _).symm)
  have exact {ι κ : Type} [Fintype ι] [Fintype κ] (S) (t : Matrix κ ι ℚ) (T) :
      (ulim M fun k => (φ k).app (out ι (Sub.infComap S t T) k)) =
        (ulim M fun k => (φ k).app (out ι S k)).infComap t (ulim M fun k => (φ k).app (out κ T k)) := by
    obtain ⟨A, rfl⟩ := ultralimit_surjective₂ S
    obtain ⟨B, rfl⟩ := ultralimit_surjective₂ T
    simp only [key]
    simp only [← ultralimit_infComap, key, Hom.app_infComap]
  exact ⟨{ app S := ulim M fun k => (φ k).app (out _ S k)
           val_sub S T := by rw [keeps, keeps, eq, eq]
           app_infComap := exact }, key⟩

def ultralimitHom₃ (φ : ∀ k, (M k).Hom (M k)) : (ultraproduct M).Hom (ultraproduct M) :=
  (exists_ultralimitHom₃ φ).choose

theorem ultralimitHom₃_app (φ : ∀ k, (M k).Hom (M k)) (A : ∀ k, (M k).Sub ι) :
    (ultralimitHom₃ φ).app (ulim M A) = ulim M fun k => (φ k).app (A k) := (exists_ultralimitHom₃ φ).choose_spec A

def ultralimitAction {G : Type} [Monoid G] (a : ∀ k, (M k).Action G) : (ultraproduct M).Action (ℕ → G) where
  toFun g := ultralimitHom₃ fun k => a k (g k)
  map_one' := Hom.ext fun _ _ => ultralimit_surjective₂.forall.2 fun A => by simp [ultralimitHom₃_app]
  map_mul' _ _ := Hom.ext fun _ _ => ultralimit_surjective₂.forall.2 fun A => by simp [ultralimitHom₃_app]

theorem ultralimitAction_app {G : Type} [Monoid G] (a : ∀ k, (M k).Action G) (g : ℕ → G)
    (A : ∀ k, (M k).Sub ι) :
    (ultralimitAction a g).app (ulim M A) = ulim M fun k => (a k (g k)).app (A k) := ultralimitHom₃_app ..

end FontaineMazurTheory.Release

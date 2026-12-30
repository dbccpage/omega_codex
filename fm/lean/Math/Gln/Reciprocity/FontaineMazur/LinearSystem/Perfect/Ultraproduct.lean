import Gln.Reciprocity.FontaineMazur.LinearSystem.Basic
import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.Completion
import Gln.ForMathlib.Topology.Ultralimit

noncomputable section

open Filter Topology ValuedModule MetricLattice

namespace FontaineMazurTheory.System

variable {Λ : DepthSpace} {J : Type 1} {ι κ : Type} [Fintype ι] [Fintype κ]

structure Ultraproduct (U : Ultrafilter J) (M : J → System Λ) where
  W : RankModule ℚ
  lim : ∀ {ι : Type} [Fintype ι], (∀ j, (M j).Sub ι) → W.Sub ι
  tendsto_val : ∀ {ι : Type} [Fintype ι] (A : ∀ j, (M j).Sub ι), Tendsto (fun j => val (A j)) U (𝓝 (val (lim A)))
  lim_mapSup : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : ∀ j, (M j).Sub ι) (t : Matrix κ ι ℚ)
    (B : ∀ j, (M j).Sub κ), lim (fun j => (A j).mapSup t (B j)) = (lim A).mapSup t (lim B)
  lim_infComap : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : ∀ j, (M j).Sub ι) (t : Matrix κ ι ℚ)
    (B : ∀ j, (M j).Sub κ), lim (fun j => (A j).infComap t (B j)) = (lim A).infComap t (lim B)
  lim_bot : ∀ {ι : Type} [Fintype ι], lim (fun _ => ⊥) = (⊥ : W.Sub ι)
  lim_top : ∀ {ι : Type} [Fintype ι], lim (fun _ => ⊤) = (⊤ : W.Sub ι)
  denseRange : ∀ {ι : Type} [Fintype ι], DenseRange (lim (ι := ι))
  exists_tendsto : ∃ n : J → ℕ, Tendsto n U atTop

namespace Ultraproduct

section Existence

variable (U : Ultrafilter J) (M : J → System Λ)

variable {M} in
theorem tendsto_limUnder_val (A : ∀ j, (M j).Sub ι) :
    Tendsto (fun j => val (A j)) U (𝓝 (limUnder U fun j => val (A j))) :=
  Ultrafilter.tendsto_limUnder_of_norm_le _ (M := Fintype.card ι) <| .of_forall fun j => by
    rw [Real.norm_of_nonneg (CompleteMetricLattice.val_nonneg _)]
    exact val_le_card _

def families : Premodule ℚ where
  Obj ι _ := ∀ j, (M j).Sub ι
  hom A B :=
    { carrier := {t | ∀ j, t ∈ (A j).hom (B j)}
      zero_mem' _ := zero_mem _
      add_mem' hs ht j := add_mem (hs j) (ht j)
      smul_mem' c _ ht j := Submodule.smul_mem _ c (ht j) }
  mapSup A t B j := (A j).mapSup t (B j)
  infComap A t B j := (A j).infComap t (B j)
  val A := limUnder U fun j => val (A j)
  nonempty _ _ := inferInstance
  one_mem _ _ := Sub.one_mem_hom_iff_le.2 le_rfl
  mul_mem hs ht j := Sub.mul_mem_hom (hs j) (ht j)
  mem_mapSup := (forall_congr' fun _ => Sub.mem_mapSup_hom).trans forall_and
  mem_infComap := (forall_congr' fun _ => Sub.mem_hom_infComap_iff).trans forall_and
  val_mono h := le_of_tendsto_of_tendsto' (tendsto_limUnder_val U _) (tendsto_limUnder_val U _) fun j =>
    val_mono (Sub.one_mem_hom_iff_le.1 (h j))
  modular A t B := by
    have := (tendsto_limUnder_val U fun j => (A j).mapSup t (B j)).add
      (tendsto_limUnder_val U fun j => (A j).infComap t (B j))
    simp only [val_mapSup_add_val_infComap] at this
    exact tendsto_nhds_unique this ((tendsto_limUnder_val U A).add (tendsto_limUnder_val U B))

theorem toSub_mono {A B : ∀ j, (M j).Sub ι} (le : A ≤ B) : (families U M).toSub A ≤ (families U M).toSub B := by
  classical
  exact Sub.one_mem_hom_iff_le.1 (Premodule.mem_toSub_hom (C := families U M) fun j =>
    Sub.one_mem_hom_iff_le.2 (le j))

theorem tendsto_val_toSub (A : ∀ j, (M j).Sub ι) :
    Tendsto (fun j => val (A j)) U (𝓝 (val ((families U M).toSub A))) :=
  Premodule.val_toSub (C := families U M) A ▸ tendsto_limUnder_val U A

def rankModule : RankModule ℚ where
  toValuedModule := (families U M).completion
  boundedOrder ι _ :=
    { bot := (families U M).toSub (⊥ : ∀ j, (M j).Sub ι)
      top := (families U M).toSub (⊤ : ∀ j, (M j).Sub ι)
      bot_le S := (Premodule.denseRange_toSub ι _).induction_on S isClosed_Ici fun _ => toSub_mono U M bot_le
      le_top S := (Premodule.denseRange_toSub ι _).induction_on S isClosed_Iic fun _ => toSub_mono U M le_top }
  valuation_bot ι _ := tendsto_nhds_unique (tendsto_val_toSub U M ⊥)
    (tendsto_const_nhds.congr fun j => ((M j).valuation_bot ι).symm)
  val_top ι _ := tendsto_nhds_unique (tendsto_val_toSub U M ⊤)
    (tendsto_const_nhds.congr fun j => ((M j).val_top ι).symm)

theorem nonempty {n : J → ℕ} (hn : Tendsto n U atTop) : Nonempty (Ultraproduct U M) :=
  ⟨{ W := rankModule U M
     lim A := (families U M).toSub A
     tendsto_val := tendsto_val_toSub U M
     lim_mapSup A t B := Premodule.toSub_mapSup (C := families U M) A B t
     lim_infComap A t B := Premodule.toSub_infComap (C := families U M) A B t
     lim_bot := rfl
     lim_top := rfl
     denseRange := Premodule.denseRange_toSub _ (families U M)
     exists_tendsto := ⟨n, hn⟩ }⟩

end Existence

variable {U : Ultrafilter J} {M : J → System Λ} (P : Ultraproduct U M) (A A' : ∀ j, (M j).Sub ι)

include P in
theorem exists_diagonal {R : ℝ → ∀ j, (M j).Sub ι → Prop} (mono : ∀ {ε ε' j a}, ε ≤ ε' → R ε j a → R ε' j a)
    (h : ∀ ε > 0, ∀ᶠ j in U, ∃ a, R ε j a) : ∃ A : ∀ j, (M j).Sub ι, ∀ ε > 0, ∀ᶠ j in U, R ε j (A j) := by
  classical
  obtain ⟨N, hN⟩ := P.exists_tendsto
  let Q (j : J) (n : ℕ) := ∃ a, R (1 / (n + 1)) j a
  choose! A hA using fun j (h : Q j (Nat.findGreatest (Q j) (N j))) => h
  refine ⟨A, fun ε pos => ?_⟩
  obtain ⟨n, lt⟩ := exists_nat_one_div_lt pos
  filter_upwards [h (1 / (n + 1)) (by positivity), hN.eventually_ge_atTop n] with j (hj : Q j n) le
  exact mono ((Nat.one_div_le_one_div (Nat.le_findGreatest le hj)).trans lt.le) (hA j (Nat.findGreatest_spec le hj))

theorem lim_sup : P.lim (fun j => A j ⊔ A' j) = P.lim A ⊔ P.lim A' := by
  classical simpa using P.lim_mapSup A 1 A'

theorem lim_inf : P.lim (fun j => A j ⊓ A' j) = P.lim A ⊓ P.lim A' := by
  classical simpa using P.lim_infComap A 1 A'

theorem tendsto_dist : Tendsto (fun j => dist (A j) (A' j)) U (𝓝 (dist (P.lim A) (P.lim A'))) := by
  simp only [MetricLattice.dist_eq, ← lim_sup, ← lim_inf]
  exact (P.tendsto_val _).sub (P.tendsto_val _)

variable {A A'}

theorem lim_eq_lim : P.lim A = P.lim A' ↔ Tendsto (fun j => dist (A j) (A' j)) U (𝓝 0) :=
  ⟨fun h => by simpa [h] using P.tendsto_dist A A',
    fun h => dist_eq_zero.1 (tendsto_nhds_unique (P.tendsto_dist A A') h)⟩

theorem lim_eq_of_dist_le (h : ∀ ε > 0, ∀ᶠ j in U, dist (A j) (A' j) ≤ ε) : P.lim A = P.lim A' :=
  eq_of_forall_dist_le fun ε pos => le_of_tendsto (P.tendsto_dist A A') (h ε pos)

theorem lim_congr (h : ∀ᶠ j in U, A j = A' j) : P.lim A = P.lim A' :=
  P.lim_eq_of_dist_le fun ε pos => h.mono fun j eq => by simp [eq, pos.le]

theorem mem_hom {t : Matrix κ ι ℚ} {B : ∀ j, (M j).Sub κ} (h : ∀ᶠ j in U, t ∈ (A j).hom (B j)) :
    t ∈ (P.lim A).hom (P.lim B) := by
  refine (Sub.mapSup_le_iff (B := P.lim B)).1 ?_ |>.1
  rw [← lim_mapSup]
  exact (P.lim_congr (h.mono fun j h => (Sub.mapSup_le_iff.2 ⟨h, le_rfl⟩).antisymm (Sub.right_le_mapSup ..))).le

theorem lim_pi {μ : κ → Type} [∀ k, Fintype (μ k)] (e : (Σ k, μ k) ≃ ι) (A : ∀ k j, (M j).Sub (μ k)) :
    P.lim (fun j => Sub.pi e (A · j)) = Sub.pi e fun k => P.lim (A k) := by
  classical
  exact Sub.eq_pi_iff.2 fun k =>
    ⟨P.mem_hom (.of_forall fun j => ((Sub.eq_pi_iff (e := e) (S := (A · j))).1 rfl k).1),
      P.mem_hom (.of_forall fun j => ((Sub.eq_pi_iff (e := e) (S := (A · j))).1 rfl k).2)⟩

theorem lim_onFst (A : ∀ j, (M j).Sub ι) : P.lim (fun j => onFst κ (A j)) = onFst κ (P.lim A) :=
  P.lim_pi _ fun _ => A

theorem lim_onSnd (A : ∀ j, (M j).Sub ι) : P.lim (fun j => onSnd κ (A j)) = onSnd κ (P.lim A) :=
  P.lim_pi _ fun _ => A

theorem lim_surjective : Function.Surjective (P.lim (ι := ι)) := fun S => by
  choose A near using fun n : ℕ => P.denseRange.exists_dist_lt S (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨D, hD⟩ := P.exists_diagonal
    (R := fun ε j a => ∀ n : ℕ, ε ≤ 1 / (n + 1) → dist a (A n j) ≤ 2 * (1 / (n + 1)))
    (fun le h n hn => h n (le.trans hn)) fun ε pos => by
      obtain ⟨m, lt⟩ := exists_nat_one_div_lt pos
      have close (n) (hn : n ∈ Finset.Iic m) : ∀ᶠ j in U, dist (A m j) (A n j) ≤ 2 * (1 / (n + 1)) :=
        (P.tendsto_dist (A m) (A n)).eventually_le_const <| by
          linarith [dist_triangle_left (P.lim (A m)) (P.lim (A n)) S, near m, near n,
            Nat.one_div_le_one_div (α := ℝ) (Finset.mem_Iic.1 hn)]
      filter_upwards [(eventually_all_finset _).2 close] with j hj
      refine ⟨A m j, fun n le => hj n (Finset.mem_Iic.2 (le_of_not_gt fun gt => ?_))⟩
      linarith [Nat.one_div_le_one_div (α := ℝ) gt.le]
  refine ⟨D, eq_of_forall_dist_le fun ε pos => ?_⟩
  obtain ⟨n, lt⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
  linarith [dist_triangle_right (P.lim D) S (P.lim (A n)), near n, le_of_tendsto
    (P.tendsto_dist D (A n)) ((hD _ Nat.one_div_pos_of_nat).mono fun j h => h n le_rfl)]

theorem exists_hom (φ : ∀ j, (M j).toValuedModule.Hom (M j).toValuedModule) : ∃ ψ : P.W.Hom P.W,
    ∀ {ι : Type} [Fintype ι] (A : ∀ j, (M j).Sub ι), ψ.app (P.lim A) = P.lim fun j => (φ j).app (A j) := by
  choose out eq using fun (ι : Type) [Fintype ι] => P.lim_surjective (ι := ι)
  have key {ι : Type} [Fintype ι] (A : ∀ j, (M j).Sub ι) :
      (P.lim fun j => (φ j).app (out ι (P.lim A) j)) = P.lim fun j => (φ j).app (A j) := by
    simpa only [lim_eq_lim, (Hom.isometry_app _).dist_eq] using eq ι (P.lim A)
  have keeps {ι : Type} [Fintype ι] (A : ∀ j, (M j).Sub ι) : val (P.lim fun j => (φ j).app (A j)) = val (P.lim A) :=
    tendsto_nhds_unique (P.tendsto_val _) ((P.tendsto_val A).congr fun j => (val_hom_app ..).symm)
  have comap {ι κ : Type} [Fintype ι] [Fintype κ] (S) (t : Matrix κ ι ℚ) (T) :
      (P.lim fun j => (φ j).app (out ι (Sub.infComap S t T) j)) =
        (P.lim fun j => (φ j).app (out ι S j)).infComap t (P.lim fun j => (φ j).app (out κ T j)) := by
    obtain ⟨A, rfl⟩ := P.lim_surjective S
    obtain ⟨B, rfl⟩ := P.lim_surjective T
    simp only [key]
    simp only [← lim_infComap, key, Hom.app_infComap]
  exact ⟨{ app S := P.lim fun j => (φ j).app (out _ S j)
           val_sub S T := by rw [keeps, keeps, eq, eq]
           app_infComap := comap }, key⟩

def act (m : Move) : P.W.Hom P.W := (P.exists_hom fun j => (M j).act m).choose

theorem lim_act (m) (A : ∀ j, (M j).Sub ι) : P.lim (fun j => ((M j).act m).app (A j)) = (P.act m).app (P.lim A) :=
  ((P.exists_hom fun j => (M j).act m).choose_spec A).symm

theorem laws (ι : Type) [Fintype ι] : Move.Laws fun m (S : P.W.Sub ι) => (P.act m).app S :=
  (Move.Laws.pi fun j => (M j).laws ι).of_surjective P.lim_surjective fun m A => (P.lim_act m A).symm

end Ultraproduct

end FontaineMazurTheory.System

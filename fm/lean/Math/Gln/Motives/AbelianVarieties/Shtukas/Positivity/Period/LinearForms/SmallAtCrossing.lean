import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.LinearForms.RoundedFormsOnNoises
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.LinearForms.LiouvilleInequality
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.ChangeOfFrequency
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Vectors
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Positive.Forms
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology Fibre
open scoped ENNReal
open scoped Matrix

variable {W : HeightedPlaceSystem} {I : Index} {m : Motive} (S : Setting W I m)

theorem flat_dot (A B : Matrix (Fin S.F.d) (Fin S.F.d) ℝ) : ∑ l, S.flat Bᵀ l * S.flat A l = (A * B).trace := by
  refine (finProdFinEquiv.symm.sum_comp fun x : Fin S.F.d × Fin S.F.d => B x.2 x.1 * A x.1 x.2).trans ?_
  simp [Fintype.sum_prod_type, Matrix.trace, Matrix.mul_apply, mul_comm]

theorem abs_π (γ : S.X.G) (k l) : |S.F.π γ k l| ≤ 1 := Setting.abs_le_one_of_orthogonal (S.F.orthogonal γ) k l

theorem size_π (γ : I → S.X.G) (k l) : I.SizeLE (fun i => S.F.π (γ i) k l) 0 :=
  (Index.SizeLE.const 1).of_le (.of_forall fun _ => abs_π S _ k l)

structure Usual (x' : I → ℝ) (ω : I → W.Place) : Prop where
  window : ∀ᶠ i in I.𝒰, W.char (ω i) ∈ Galois.window ∅ (x' i)
  sees : ∀ᶠ i in I.𝒰, S.X.g (ω i) ∈ S.F.H ↔ W.frob (ω i) ∈ m.V.G
  trace : S.Over (fun i => S.X.lab (ω i)) → ∃ u : I → ℤ, ∀ᶠ i in I.𝒰, m.tr (m.V.ρ (W.frob (ω i))) = u i ∧
    W.char (ω i) * (S.F.π (S.X.g (ω i))).trace = 2 * u i
  poly : S.Over (fun i => S.X.lab (ω i)) → ∃ Q : I → Polynomial ℤ, ∀ᶠ i in I.𝒰,
    ((W.char (ω i) : ℝ) • S.F.π (S.X.g (ω i))).charpoly = (Q i).map (Int.castRingHom ℝ) ∧
      Polynomial.aeval (m.V.ρ (W.frob (ω i))) (Q i) = 0

theorem nearly_usual {x' : I → ℝ} (hx : Tendsto x' I.𝒰 atTop) :
    ∀ᶠ ω in I.nearly fun i => windowLaw W (x' i), Usual S x' ω := by
  filter_upwards [nearly_window hx (S.F.sees.2.mp (S.F.frob.mono fun _ a b => b.and a))] with ω h
  exact ⟨h.mono fun _ h => h.1, h.mono fun _ h => h.2.1,
    fun o => (o.mp (h.mono fun _ h o => (h.2.2 o.2).1)).choice, fun o => (o.mp (h.mono fun _ h o => (h.2.2 o.2).2)).choice⟩

theorem comp_dir (i : I) (f : S.A →ₗ[ℤ_[2]] ℤ_[2]) {z : S.A} {c : ℤ} (h : f z = c) :
    (Res.map (S.n i) f).comp (S.dir S.rid i z) = c • .id _ := by
  rw [S.dir_rid, ← Res.map_comp, ← Setting.map_zsmul_id]
  congr 1
  exact LinearMap.ext_ring (by simp [h])

def IsInt (x : I → ℤ_[2]) (σ : ℝ) : Prop := ∃ c : I → ℤ, (∀ᶠ i in I.𝒰, x i = c i) ∧ I.SizeLE (fun i => c i) σ

theorem form_unit {z : I → m.O} {w : I → Fin S.k → ℝ} {b : ℝ} (hb : 0 ≤ b) (hw : ∀ l, I.SizeLE (w · l) b) (l) :
    IsInt (fun i => S.form i (z i) (w i) (S.unit l)) (3 + S.a + b) :=
  ⟨fun i => -round (S.M i * S.x i * w i l), .of_forall fun i => by simp only [form_eq, lin_unit],
    (size_rounded ((sizeLE_M_mul_x S).mul (hw l)) (by positivity)).neg.cast (by simp) le_rfl⟩

theorem form_point {z z' : I → m.O} {w v : I → Fin S.k → ℝ} {u : I → ℤ} {b : ℝ} (hb : 0 ≤ b)
    (hw : ∀ l, I.SizeLE (w · l) b) (hv : ∀ l, I.SizeLE (v · l) 3)
    (hu : ∀ᶠ i in I.𝒰, m.tr (z' i * z i) = u i ∧ S.x i * ∑ l, w i l * v i l = 2 * S.M i * u i) :
    IsInt (fun i => S.form i (z i) (w i) (z' i, fun l => (round (v i l) : ℤ))) (3 + S.a + b) := by
  obtain ⟨c, e, h⟩ := form_value S hb hw hv (hu.mono fun _ h => h.1)
  exact ⟨c, e, h.congr (hu.mono fun i h => by simp [h.2])⟩

theorem size_point {x' : I → ℝ} {a : ℝ} {ω : I → W.Place} (hx : I.HasSize x' a) (h : Usual S x' ω) (γ : I → S.X.G) (l) :
    I.SizeLE (fun i => S.M i * (W.char (ω i) / x' i) * S.flat (S.F.π (γ i)) l) 3 :=
  ((S.size_M.mul ((size_window hx h.window).div hx)).sizeLE.mul (size_π S γ _ _)).mono (by simp)

variable [StateTheory] [HeightAverageLaws] [ElementFunctorNoiseTheory] [Chebotarev] [W.HasShtukas] [S.HasAverages]
  {φ : W.Fibre I} {τ b σ : ℝ} {s δ : I → ℝ} {y : φ.E fun i => Res ℤ_[2] S.A (S.n i)}

theorem averages (τ : ℝ) : S.Averages S.rid (S.β τ) := Setting.HasAverages.averages _ (S.state_β _ τ)

theorem fit_one_one (hs : ∀ i, 0 < s i) : S.Fit (fun i => S.x i) s 1 1 := .of_over hs .one .one

theorem state_avg {x' a b} (h : S.Fit x' s a b) (φ : W.Fibre I) (τ : ℝ) : φ.State (S.avg S.rid (S.β τ) x' s a b) :=
  (W.generic_finer φ).state ((averages S τ).state h)

theorem mor_dir (φ : W.Fibre I) {f : I → S.A →ₗ[ℤ_[2]] ℤ_[2]} {z : I → S.A} (h : IsInt (fun i => f i (z i)) b) (h0 : 0 ≤ τ)
    (le : τ + b ≤ σ) (hi : σ ≤ 100 * S.top) :
    φ.Mor (S.β τ) (S.β σ) fun i => (Res.map (S.n i) (f i)).comp (S.dir S.rid i (z i)) := by
  obtain ⟨c, e, h⟩ := h
  have := S.mor_β φ h h0 le (le.trans hi)
  rw [(S.state_β φ τ).mor_iff (S.state_β φ σ)] at this ⊢
  rwa [hom_congr (e.mono fun i e => comp_dir S i _ e)]

theorem out_β {x' : I → ℝ} {θ : I → S.X.Γ} {f : I → S.A →ₗ[ℤ_[2]] ℤ_[2]} (h : S.Fit x' s 1 θ)
    (hy : y ∈ φ.N (S.avg S.rid (S.β τ) x' s 1 θ)) (h0 : 0 ≤ τ) (le : τ + b ≤ σ) (hi : σ ≤ 100 * S.top)
    (unit : ∀ l, IsInt (fun i => f i (S.unit l)) b) (vec : ∀ ω, Usual S x' ω → S.Over (fun i => S.X.lab (ω i)) →
      IsInt (fun i => f i (S.vec i (W.char (ω i) / x' i) (S.X.lab (ω i) * θ i))) b) :
    φ.hom (fun i => Res.map (S.n i) (f i)) y ∈ φ.N (S.β σ) := by
  obtain ⟨c, p, hx⟩ := h.size
  refine ((state_avg S h φ τ).mor_iff (S.state_β φ σ)).1 ((W.generic_finer φ).mor ?_) y hy
  refine (averages S τ).out (Δ := fun i => s i * I.U i ^ 3 / x' i) h (S.state_β _ σ) (S.light_β σ s)
    (.of_forall fun _ => le_rfl) ?_
  filter_upwards [nearly_usual S (hx.tendsto_atTop p)] with ω u o
  exact ⟨fun l => mor_dir S _ (unit l) h0 le hi, mor_dir S _ (by simpa only [Pi.one_apply, one_mul] using vec ω u o) h0 le hi⟩

theorem hom_mem_N_of_mem_Un {f : I → S.A →ₗ[ℤ_[2]] ℤ_[2]} (hy : y ∈ φ.N (S.ResidueFlag τ)) (h0 : 0 ≤ τ) (le : τ + b ≤ σ) (hi : σ ≤ 100 * S.top)
    (h : IsInt (fun i => f i (S.one i)) b) : φ.hom (fun i => Res.map (S.n i) (f i)) y ∈ φ.N (S.β σ) := by
  rw [S.N_Un_eq_map] at hy
  obtain ⟨e, he, rfl⟩ := hy
  have st := S.state_β φ τ
  have p := inv_nonneg.2 (Setting.rank_pos m).le
  have := ((st.smul p).N_le_iff st).2 (by simpa only [GaussianFoundations.Flag.one_smul] using st.mor_smul p (Setting.inv_rank_le m)) he
  rw [hom_hom]
  exact (st.mor_iff (S.state_β φ σ)).1 (mor_dir S φ h h0 le hi) e this

theorem digits_P (hs : ∀ i, 0 < s i) (h0 : 0 ≤ τ) (hi : τ ≤ 10 * S.top) (hy : y ∈ φ.N (S.P s τ)) : Digits S τ y := fun l => by
  have := bounds S
  refine out_β S (fit_one_one S hs) hy h0 le_rfl (by linarith) (fun l' => ?_) fun ω u _ =>
    ⟨_, .of_forall fun _ => rfl, size_rounded (size_point S S.size_x u _ l) (by norm_num)⟩
  exact ⟨fun _ => if l = l' then 1 else 0, by simp [Setting.unit, Pi.single_apply], (Index.SizeLE.const _).mono (by norm_num)⟩

theorem size_one (l) : I.SizeLE (fun i => S.M i * S.flat 1 l) 3 := S.size_M.sizeLE.mul_negligible (Index.SizeLE.const _)

theorem digits_of_mem_residueFlag (h0 : 0 ≤ τ) (hi : τ ≤ 10 * S.top) (hy : y ∈ φ.N (S.ResidueFlag τ)) : Digits S τ y := fun l => by
  have := bounds S
  exact hom_mem_N_of_mem_Un S hy h0 le_rfl (by linarith) ⟨_, .of_forall fun _ => rfl, size_rounded (size_one S l) (by norm_num)⟩

theorem of_Lo (hδ : ∀ i, 0 < δ i) (hy : y ∈ φ.N (S.Lo δ τ)) :
    φ.hom S.flags.y₂ y ∈ φ.N (S.Z δ (τ + S.a - 3)) ∧ ∀ l, φ.hom (S.flags.yr l) y = 0 := by
  rw [S.N_Lo hδ] at hy
  obtain ⟨e, he, rfl⟩ := hy
  simp [hom_hom, Flags.y₂, Flags.yr, ← Res.map_comp, LinearMap.comp_assoc, Res.map_zero]
  exact he

theorem digits_Lo (hδ : ∀ i, 0 < δ i) (hy : y ∈ φ.N (S.Lo δ τ)) : Digits S τ y := fun l => by
  rw [(of_Lo S hδ hy).2]; exact zero_mem _

def Covector (m : Motive) (φ : W.Fibre I) (δ : I → ℝ) (z : I → m.O) (b : ℝ) : Prop :=
  φ.Bdd (Shtuka.Z W (fun _ => m.V) δ) (fun _ => W.β ℤ_[2]) (fun i => formAt m.tr (z i)) b

def Form (φ : W.Fibre I) (δ : I → ℝ) (z : I → m.O) (σ b : ℝ) : Prop :=
  φ.Mor (S.Z δ σ) (S.β (σ + b)) fun i => Res.map (S.n i) (formAt m.tr (z i))

theorem Covector.form {z : I → m.O} (h : Covector m φ δ z b) (hδ : ∀ i, 0 < δ i) (h0 : 0 ≤ σ) (hi : σ + b ≤ 100 * S.top) :
    Form S φ δ z σ b := by
  have st := (W.generic_finer φ).state (S.state_box ((Setting.zFacts W I m).low hδ).toIsLattice σ)
  have := ((S.state_Z hδ φ σ).N_le_iff st).2
    (by have := st.mor_smul (inv_nonneg.2 (Setting.rank_pos m).le) (Setting.inv_rank_le m)
        simp only [GaussianFoundations.Flag.one_smul] at this
        exact this)
  exact ((S.state_Z hδ φ σ).mor_iff (S.state_β φ _)).2 fun y hy =>
    (st.mor_iff (S.state_β φ _)).1 (S.mor_of_bdd h h0 le_rfl hi) y (this hy)

theorem Form.mem {z : I → m.O} {y} (h : Form S φ δ z σ b) (hδ : ∀ i, 0 < δ i) (hy : y ∈ φ.N (S.Z δ σ)) :
    φ.hom (fun i => Res.map (S.n i) (formAt m.tr (z i))) y ∈ φ.N (S.β (σ + b)) :=
  ((S.state_Z hδ φ σ).mor_iff (S.state_β φ _)).1 h y hy

theorem kills_Lo {z : I → m.O} (w) (h : Form S φ δ z (τ + S.a - 3) b) (hδ : ∀ i, 0 < δ i) (hy : y ∈ φ.N (S.Lo δ τ))
    (h0 : 0 ≤ τ) (hb : 0 ≤ b) (hi : τ + b ≤ 50 * S.top) : Kills S τ b y z w := by
  have := bounds S
  obtain ⟨a, z0⟩ := of_Lo S hδ hy
  have e (z N N') : ev S y z N = ev S y z N' := by simp [ev_eq, z0]
  rw [kills_iff, e _ _ fun i _ => (2 * (S.M i : ℤ) ^ 2) * 0, ev_smul]
  refine S.times_β φ (τ := τ + S.a - 3 + b) (b := 6) (((S.size_M.sizeLE.pow 2).const_mul 2).cast (by simp) (by norm_num))
    (by linarith) (by linarith) (by linarith) _ ?_
  simpa [ev_eq, z0] using h.mem S hδ a

theorem kills_upper {ν : I → ℝ} {θ : I → S.X.Γ} (hν : I.HasSize ν b) (hθ : S.Over θ)
    (h : S.Fit (fun i => ν i * S.x i) s 1 θ⁻¹) (hy : y ∈ φ.N (S.avg S.rid (S.β τ) (fun i => ν i * S.x i) s 1 θ⁻¹))
    (h0 : 0 ≤ τ) (hb : 0 ≤ b) (hi : τ + b ≤ 50 * S.top) :
    Kills S τ b y (fun i => m.V.ρ (θ i).2) fun i l => ν i * S.flat (S.F.π (θ i).1)ᵀ l := by
  have := bounds S
  have hw (l) : I.SizeLE (fun i => ν i * S.flat (S.F.π (θ i).1)ᵀ l) b := hν.sizeLE.mul_negligible (size_π S _ _ _)
  refine out_β S (b := 3 + S.a + b) h hy h0 (by linarith) (by linarith) (form_unit S hb hw) fun ω us o => ?_
  obtain ⟨u, hu⟩ := us.trace o
  refine form_point S (u := u) (w := fun i l => ν i * S.flat (S.F.π (θ i).1)ᵀ l) hb hw (size_point S (hν.mul S.size_x) us _) ?_
  filter_upwards [hu, o, hθ, hν.pos] with i hu o hθ p
  have x0 : (0 : ℝ) < S.x i := mod_cast S.x_pos i
  have e : S.F.π (S.X.lab (ω i) * θ⁻¹ i).1 * S.F.π (θ i).1 = S.F.π (S.X.g (ω i)) :=
    (S.F.map_mul _ (mul_mem o.1 (inv_mem hθ.1)) _ hθ.1).symm.trans (by simp [Colours.lab])
  have e' : m.V.ρ (S.X.lab (ω i) * θ⁻¹ i).2 * m.V.ρ (θ i).2 = m.V.ρ (W.frob (ω i)) :=
    (m.V.map_mul _ (mul_mem o.2 (inv_mem hθ.2)) _ hθ.2).symm.trans (by simp [Colours.lab])
  refine ⟨by rw [e', hu.1], ?_⟩
  rw [Finset.sum_congr rfl fun l _ => mul_mul_mul_comm _ _ _ _, ← Finset.mul_sum, flat_dot, e]
  field_simp
  linear_combination S.M i * hu.2

def TwoAdicPartInSpreadFlag : Prop := ∀ (s : I → ℝ) (τ : ℕ) (φ : W.Fibre I), (∀ i, 0 < s i) → τ ≤ 4 * S.top →
  φ.N (S.RescaledSpreadFlag s τ) ≤ φ.N (S.Z s (τ + S.a))

theorem TwoAdicPartInSpreadFlag.mem {τ : ℕ} (h : TwoAdicPartInSpreadFlag S) (hs : ∀ i, 0 < s i) (hi : τ ≤ 3 * S.top) (hy : y ∈ φ.N (S.P s τ)) :
    φ.hom S.flags.y₂ y ∈ φ.N (S.Z s (τ + S.a)) := h s τ φ hs (by omega) <|
  ((state_avg S (fit_one_one S hs) φ τ).mor_iff (S.state_rescaledSpreadFlag hs φ τ)).1 ((W.generic_finer φ).mor (Setting.HasAverages.adic _ hs)) y hy

theorem lin_step (i : I) (z : m.O) (N) (κ : ℝ) (β : S.X.Γ) :
    lin S z N ∘ₗ S.stride i κ 1 β = lin S ((S.M i : ℤ) ^ 2 • (m.V.ρ β.2 * z)) fun l' => ∑ l, N l * S.stretched i κ 1 β l l' :=
  LinearMap.ext fun y => by
    rw [LinearMap.comp_apply, lin_apply, lin_apply]
    congr 1
    · congr 1
      simp only [Setting.stride, Setting.turn, LinearMap.prodMap_apply, LinearMap.smul_apply, LinearMap.mulLeftRight_apply,
        Prod.snd_one, m.V.map_one, one_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
    · simp [Setting.stride, Setting.turn, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm

theorem kills_of_same {ν κ : I → ℝ} {γ θ : I → S.X.Γ} {τ : ℕ} (hZ : TwoAdicPartInSpreadFlag S) (hν : I.HasSize ν b) (hθ : S.Over θ)
    (κ1 : ∀ i, 1 ≤ κ i) (hκ : Tendsto κ I.𝒰 (𝓝 1)) (hγ : Tendsto γ I.𝒰 (𝓝 1)) (hs : ∀ i, 0 < s i)
    (same : φ.Same (fun i => S.X.graph (S.x i) (s i) (S.marks S.rid (S.β (τ + 6)) i) (κ i) (γ i))
      fun i => S.X.graph (S.x i) (s i) (S.marks S.rid (S.β (τ + 6)) i) (ν i * κ i) (γ i * θ i))
    (form : Form S φ s (fun i => m.V.ρ (θ i).2) (τ + S.a) b) (hy : y ∈ φ.N (S.P s τ))
    (hτ : τ ≤ 3 * S.top) (hb : 0 ≤ b) (hi : b ≤ 10 * S.top) :
    Kills S τ b y (fun i => m.V.ρ (θ i).2) fun i l => ν i * S.flat (S.F.π (θ i).1)ᵀ l := by
  have := bounds S
  have h0 : (0 : ℝ) ≤ τ := by positivity
  have h1 : (τ : ℝ) ≤ 3 * S.top := mod_cast hτ
  have k : S.Keeps γ := .of_tendsto hγ
  have κ0 (i) : 0 < κ i := one_pos.trans_le (κ1 i)
  have sκ : I.HasSize κ 0 := Index.Negligible.hasSize (size_of_tendsto hκ) (.of_forall κ1)
  let s' (i : I) := if 0 < ν i then ν i * κ i * s i else 1
  have f₁ : S.Fit (fun i => κ i * S.x i) (fun i => κ i * s i) 1 γ⁻¹ :=
    ⟨⟨_, by linarith, sκ.mul S.size_x⟩, fun i => mul_pos (κ0 i) (hs i), .one, k.inv.over⟩
  have f₂ : S.Fit (fun i => ν i * κ i * S.x i) s' 1 (γ * θ)⁻¹ := ⟨⟨_, by linarith, (hν.mul₀ sκ).mul S.size_x⟩,
    fun i => by have := hs i; have := κ0 i; simp only [s']; split_ifs <;> positivity, .one, (k.over.mul hθ).inv⟩
  have same' : φ.Same (S.avg S.rid (S.β (τ + 6)) (fun i => κ i * S.x i) (fun i => κ i * s i) 1 γ⁻¹)
      (S.avg S.rid (S.β (τ + 6)) (fun i => ν i * κ i * S.x i) s' 1 (γ * θ)⁻¹) := fun ε hε =>
    (same ε hε).mono fun c h => (h.and hν.pos).mono fun i h => by
      simpa only [Colours.graph, Setting.avg, s', if_pos h.2, one_mul, Pi.one_apply, Pi.inv_apply, Pi.mul_apply] using h.1
  have step := (W.generic_finer φ).mor <| (averages S τ).stride (S.state_β _ (τ + 6))
    (fun z hz => S.mor_β _ hz h0 le_rfl (by linarith)) (fit_one_one S hs) .one k.inv (one_mul 1).symm (one_mul _).symm
    κ0 hκ (fun _ => rfl) fun _ => rfl
  have hy' := ((state_avg S (fit_one_one S hs) φ τ).mor_iff (state_avg S f₂ φ _)).1 (step.congr (.refl _) same') y hy
  have up := kills_upper S (hν.mul₀ sκ) (k.over.mul hθ) f₂ hy' (by linarith) hb (by linarith)
  simp only [Kills, hom_hom, Setting.conj_rid, ← Res.map_comp, form_eq, Pi.one_apply, lin_step] at up
  have hw (θ : I → S.X.Γ) (l) : I.SizeLE (fun i => ν i * S.flat (S.F.π (θ i).1)ᵀ l) b :=
    hν.sizeLE.mul_negligible (size_π S _ _ _)
  rw [← ev, ev_congr (z' := fun i => (S.M i : ℤ) ^ 2 • (2 * (S.M i : ℤ) ^ 2) • m.V.ρ (θ i).2),
    show τ + 6 + 3 + S.a + b = τ + 3 + S.a + b + 6 by ring] at up
  swap
  · filter_upwards [k.over, hθ] with i a b
    rw [mul_smul_comm]
    congr 2
    exact (m.V.map_mul _ (inv_mem a.2) _ (mul_mem a.2 b.2)).symm.trans (by simp)
  refine (digits_P S hs h0 (by linarith) hy).kills (Setting.size_sq (S := S)) (hw θ) (form.mem S hs (hZ.mem S hs hτ hy))
    (fun l' => ?_) up h0 hb (by norm_num) (by linarith)
  refine (Index.SizeLE.sum (s := Finset.univ) fun l _ => size_product (b := 6 + S.a + b)
    (g := fun i => (S.M i : ℝ) ^ 2 * ((κ i)⁻¹ * S.twoSidedMulMatrix₂ (S.F.π 1) (S.F.π (γ i).1⁻¹) l l'))
    (f := fun i => S.M i * S.x i * (ν i * κ i * S.flat (S.F.π ((γ * θ) i).1)ᵀ l))
    (((sizeLE_M_mul_x S).mul ((hν.mul₀ sκ).sizeLE.mul_negligible (size_π S _ _ _))).mono (by linarith))
    (((S.size_M.sizeLE.pow 2).mul_negligible (sκ.inv₀.sizeLE.mul_negligible <| (Index.SizeLE.const 1).of_le (.of_forall fun i =>
      Setting.abs_le_one_of_orthogonal (S.twoSidedMul_orthogonal _ _) l l'))).mono (by push_cast; linarith)) (by linarith)).congr ?_
  filter_upwards [k.over, hθ] with i a b
  have e : ∑ l, S.twoSidedMulMatrix₂ (S.F.π 1) (S.F.π (γ i).1⁻¹) l l' * S.flat (S.F.π ((γ * θ) i).1)ᵀ l = S.flat (S.F.π (θ i).1)ᵀ l' := by
    change ((S.twoSidedMulMatrix₂ _ _)ᵀ.mulVec (S.flat (S.F.π ((γ i).1 * (θ i).1))ᵀ)) l' = _
    rw [S.twoSidedMul_transpose, S.twoSidedMul_mulVec_flat, S.π_one, S.π_inv a.1, S.F.map_mul _ a.1 _ b.1]
    simp [mul_assoc, S.F.orthogonal]
  push_cast
  rw [← e, Finset.sum_sub_distrib]
  congr 1
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by have := κ0 i; field_simp

theorem form_window {x' Δ : I → ℝ} {a : ℝ} (z : W.Place → m.O) (hx : I.HasSize x' a) (ha : 0 < a) (hδ : ∀ i, 0 < δ i)
    (hΔ : ∀ i, 0 ≤ Δ i) (le : ∀ᶠ i in I.𝒰, Δ i * I.U i ≤ δ i) (h0 : 0 ≤ σ) (hi : σ + b ≤ 100 * S.top)
    (h : ∀ q : I → ℕ, Shtuka.Good (fun _ => m.V) q → I.HasSize (fun i => q i) a →
      Shtuka.HoldsAtPlacesOverPrimeSequence W (fun _ => m.V) q fun ω => Covector m (W.fibre I ω δ) δ (fun i => z (ω i)) b) :
    ∀ᶠ ω in I.nearly fun i => windowLaw W (x' i), S.Over (fun i => S.X.lab (ω i)) →
      Form S (W.fibre I ω Δ) δ (fun i => z (ω i)) σ b := by
  refine (window_same (P := fun ω => W.frob ω ∈ m.V.G)
    (y := fun i ω => W.move (shear (Res.map (S.n i) (formAt m.tr (z ω)))) (W.oplus (S.Z δ σ i) (S.β (σ + b) i)))
    (z := fun i _ => W.oplus (S.Z δ σ i) (S.β (σ + b) i)) (large_of_size hx ha) hΔ fun q hq => ?_).mono
    fun ω k o => k (o.mono fun _ o => o.2)
  have sz := size_window hx hq
  have good : Shtuka.Good (fun _ => m.V) q := ⟨hq.mono fun _ h => (Galois.mem_window.1 h).1,
    ((sz.tendsto_atTop ha).eventually_ge_atTop S.X.q₀).mono fun i h k =>
      (S.X.lt _ (S.F.ramified ▸ k)).not_ge (mod_cast h), sz.moderate⟩
  filter_upwards [h q good sz] with ω h o
  exact (W.fibre_finer ω 1 zero_le_one (by simpa using le)).mor ((h o).form S hδ h0 hi)

theorem covector_pow {q : I → ℕ} {a : ℝ} (j : ℕ) (good : Shtuka.Good (fun _ => m.V) q) (sz : I.HasSize (fun i => q i) a)
    (ha : 0 ≤ a) (hδ : ∀ i, 0 < δ i) :
    Shtuka.HoldsAtPlacesOverPrimeSequence W (fun _ => m.V) q fun ω => Covector m (W.fibre I ω δ) δ (fun i => m.V.ρ (W.frob (ω i)) ^ j) (j * a) := by
  have ad := I.admissible_exp_sqrt
  obtain ⟨C, hC⟩ := m.traces
  refine (Shtuka.facts_β (W := W) (m.small I) hδ).form m.tr q (fun _ => j) _ δ (j * a) good (sz.pow j).moderate ad
    (by positivity) ?_ (Shtuka.standard_self hδ).sizeLE |>.mono fun ω h => Shtuka.covec_Z.2 h
  simpa using Shtuka.smallOn_of_rpow (V := fun _ => m.V) (l := m.tr) (θ := 1)
    (ad.toLarge.mul_left (m := fun i => (q i : ℝ) ^ j) (good.prime.mono fun i h => one_le_pow₀ (mod_cast h.one_le)))
    ((sz.pow j).mul₀ ad.hasSize).sizeLE zero_le_one ⟨C, .of_forall fun _ => by simpa using hC⟩

def depth (δ : I → ℝ) (i : I) : ℝ := δ i * Real.exp (-S.K * I.U i)

theorem depth_le (hs : ∀ i, 0 < s i) (n : I.Negligible (δ / s)) :
    ∀ᶠ i in I.𝒰, depth S δ i * I.U i ≤ s i ∧ depth S δ i ≤ s i * Real.exp (-(S.K * 3 / 4) * I.U i) := by
  have := bounds S
  have k := Index.SizeLE.mul n (Index.SizeLE.exp (-S.K))
  filter_upwards [Index.HasSize.one.gt_of_sizeLE (k.mul I.hasSize_U.sizeLE) (by linarith),
    k.eventually_lt (b := -(S.K * 3 / 4)) (by linarith)] with i a b
  rw [← div_le_one (hs i), ← div_le_iff₀' (hs i)]
  exact ⟨le_of_eq_of_le (by simp [depth]; ring) (le_of_abs_le a.le), le_of_eq_of_le (by simp [depth]; ring) (le_of_abs_le b.le)⟩

theorem depth_nonneg (hδ : ∀ i, 0 < δ i) (i) : 0 ≤ depth S δ i := (mul_pos (hδ i) (Real.exp_pos _)).le

theorem kills_P {x' : I → ℝ} {a : ℝ} {τ : ℕ} (j : ℕ) (hZ : TwoAdicPartInSpreadFlag S) (hx : I.HasSize x' a) (ha : S.a ≤ a) (hs : ∀ i, 0 < s i)
    (hδ : ∀ i, 0 < δ i) (n : I.Negligible (δ / s)) (hτ : τ ≤ 3 * S.top) (hi : j * a ≤ 10 * S.top) :
    ∀ᶠ ω in I.nearly fun i => windowLaw W (x' i), S.Over (fun i => S.X.lab (ω i)) →
      ∀ y ∈ (W.fibre I ω (depth S δ)).N (S.P s τ), Kills S τ (j * a) y (fun i => m.V.ρ (W.frob (ω i) ^ j))
        fun i l => (W.char (ω i) : ℝ) ^ j * S.flat (S.F.π (S.X.g (ω i) ^ j))ᵀ l := by
  have := bounds S
  have h0 : (0 : ℝ) ≤ τ := by positivity
  have h1 : (τ : ℝ) ≤ 3 * S.top := mod_cast hτ
  have a0 : 0 < a := by linarith
  rcases j.eq_zero_or_pos with rfl | hj
  · refine .of_forall fun ω _ y hy => ?_
    simpa using kills_upper S (y := y) (s := s) (τ := τ) .one .one (by simpa using fit_one_one S hs) (by simpa [Setting.P] using hy) h0 le_rfl
      (by linarith)
  have le := depth_le S hs n
  filter_upwards [nearly_usual S (hx.tendsto_atTop a0),
    S.cover.graphs (averages S (τ + 6)).regular ((averages S _).neutral (S.height_β _)) S.size_x hx (by linarith)
      (by linarith) hs hj,
    form_window S (σ := τ + S.a) (b := j * a) (fun ω => m.V.ρ (W.frob ω) ^ j) hx a0 hs (depth_nonneg S hδ)
      (le.mono fun _ h => h.1) (by linarith) (by linarith) fun q g sz => covector_pow j g sz a0.le hs]
    with ω u ⟨κ, γ, κ1, hκ, hγ, same⟩ f o y hy
  refine kills_of_same S (θ := fun i => S.X.lab (ω i) ^ j) hZ ((size_window hx u.window).pow j) (o.pow _) κ1 hκ hγ hs
    ((W.fibre_finer ω 1 zero_le_one (le.mono fun _ h => by simpa using h.2)).same same) ?_ hy hτ (by positivity) hi
  refine ((S.state_Z hs _ _).mor_iff (S.state_β _ _)).2 fun y hy => ?_
  rw [hom_congr (f' := fun i => Res.map (S.n i) (formAt m.tr (m.V.ρ (W.frob (ω i)) ^ j)))
    (o.mono fun i o => by rw [← m.V.map_pow (g := W.frob (ω i)) o.2]; rfl)]
  exact (f o).mem S hs hy

end ShtukaTheory.Positive.Forms

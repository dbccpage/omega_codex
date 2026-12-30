import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.Pullback
import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.ConfigurationSequences

noncomputable section

namespace SteinbergForms.Deform.Tube

open SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Half.Coef Submodule Filter Topology Abelian Pair
open Algebra (adjoin)
open Fintype (card)
open Maass (Scale)
open scoped Pointwise NNReal

structure Orders (ι α : Type) where
  w : ι → ℝ
  ν : α → ℝ
  H : ℝ
  w_pos (i : ι) : 0 < w i
  ν_pos : ∃ a, 0 < ν a
  ν_le (a : α) : ν a ≤ H
  one_le : 1 ≤ H

variable [SteinbergRankThree.Datum] {𝕜 : Coef} {ι α : Type} [Fintype ι] [Fintype α] {w : ι → ℝ} {σ : Scale} {θ ε κ u d : ℝ} {Θ Θ' : σ → Set (α → MvPowerSeries ι Cl)}

namespace Pair

variable {τ τ' : Tub 𝕜 ι}

theorem Isog.mono {t c c'} (h : τ.Isog τ' w t c) (l : c ≤ c') : τ.Isog τ' w t c' where
  __ := h
  coker D := by rw [← pow_sub_mul_pow _ l, mul_smul]; exact (smul_le_self_of_tower ..).trans (h.coker D)
  ker D x m n := by rw [← pow_sub_mul_pow _ l, mul_smul]; exact smul_mem _ _ (h.ker D x m n)

def Akin (τ τ' : Tub 𝕜 ι) (w : ι → ℝ) (κ : ℝ) : Prop :=
  ∀ i, ∃ J : ℕ, w i ≤ κ * J ∧ ∃ f ∈ span 𝕜.int (τ.T '' {j | w j = w i}), ∀ x ∈ τ.points, ‖ev (τ'.T i) x - ev f x‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ J

structure Same (τ τ' : Tub 𝕜 ι) (w : ι → ℝ) (κ : ℝ) : Prop where
  left : τ.IsTube
  right : τ'.IsTube
  points : τ.points = τ'.points
  nonneg : 0 ≤ κ
  akin : τ.Akin τ' w κ
  akin' : τ'.Akin τ w κ

namespace Same

variable (h : τ.Same τ' w κ)

include h

theorem symm : τ'.Same τ w κ := ⟨h.right, h.left, h.points.symm, h.nonneg, h.akin', h.akin⟩

theorem exists_ring : ∃ E, IsRing E ∧ τ.E ≤ E ∧ τ.points ⊆ pts E ∧ ∀ F, E ≤ F → τ'.E ≤ F → ∀ D t, cut ⟨F, τ'.T⟩ w D t ≤ cut ⟨F, τ.T⟩ w D (t - κ * D) := by
  choose J l f m k using h.akin
  have b (i) : f i ∈ bdd ι 𝕜 := h.left.bdd ((span_le (p := τ.E.toSubmodule)).2 (Set.image_subset_iff.2 fun j _ => h.left.mem j) (m i))
  have b' (i) := h.right.bdd (h.right.mem i)
  have B : ∀ g ∈ Set.range fun i => ((ℓ : Cl) ^ J i)⁻¹ • (τ'.T i - f i), g ∈ bdd ι 𝕜 :=
    Set.forall_mem_range.2 fun i => smul_mem_frac (inv_mem (pow_mem (natCast_mem ..) _)) (sub_mem (b' i) (b i))
  refine ⟨_, h.left.add (Set.finite_range _) B, le_sup_right, fun x m => (h.left.pts_add B).ge ⟨⟨m.1, Set.forall_mem_range.2 fun i => ?_⟩, m⟩, fun F e e' D t =>
    cut_le_cut h.nonneg rfl (fun i => e (Algebra.mem_sup_right (h.left.mem i))) (fun i => e' (h.right.mem i)) fun i =>
      ⟨J i, l i, mem_sup.2 ⟨_, m i, _, mem_ell_smul.2 (e (Algebra.mem_sup_left (Algebra.subset_adjoin (Set.mem_range_self i)))), by simp⟩⟩⟩
  grw [ev_smul, ev_sub (analytic_of_bdd (b' i)) (analytic_of_bdd (b i)) m.1, nnnorm_mul, k i x m]; simp [(Fact.out : ℓ.Prime).ne_zero]

theorem exists_common : ∃ E, (IsTube ⟨E, τ.T⟩ ∧ ∃ c, ∀ w t, τ.Isog ⟨E, τ.T⟩ w t c) ∧ (IsTube ⟨E, τ'.T⟩ ∧ ∃ c, ∀ w t, τ'.Isog ⟨E, τ'.T⟩ w t c) ∧
    ∀ D t, cut ⟨E, τ'.T⟩ w D t ≤ cut ⟨E, τ.T⟩ w D (t - κ * D) ∧ cut ⟨E, τ.T⟩ w D t ≤ cut ⟨E, τ'.T⟩ w D (t - κ * D) := by
  obtain ⟨E, r, l, p, c⟩ := h.exists_ring
  obtain ⟨E', r', l', p', c'⟩ := h.symm.exists_ring
  have : τ.points ⊆ pts (E' ⊔ E : Subalgebra ..) := by
    rw [← Algebra.adjoin_eq E', r.pts_add r'.bdd]; exact Set.subset_inter (h.points ▸ p') p
  exact ⟨_, h.left.of_le (r.sup r') (le_sup_of_le_right l) this, h.right.of_le (r.sup r') (le_sup_of_le_left l') (h.points ▸ this),
    fun D t => ⟨c _ le_sup_right (le_sup_of_le_left l') D t, c' _ le_sup_left (le_sup_of_le_right l) D t⟩⟩

theorem degree (hw : ∀ i, 0 < w i) : τ.degree = τ'.degree := by
  obtain ⟨E, ⟨a, c, i⟩, ⟨b, d, j⟩, k⟩ := h.exists_common
  rw [h.left.degree_eq_of_isog hw a.1 fun t => ⟨c, i w t⟩, h.right.degree_eq_of_isog hw b.1 fun t => ⟨d, j w t⟩]
  exact (a.degree_le_of_cut hw b.1 rfl fun t => (k 1 t).1).antisymm (b.degree_le_of_cut hw a.1 rfl fun t => (k 1 t).2)

end Same

end Pair

open Classical in
def part (b : Option α) : (α → MvPowerSeries ι Cl) →ₗ[Cl] α → MvPowerSeries ι Cl := .pi fun a => if ∀ x ∈ b, x = a then .proj a else 0

theorem part_apply (b : Option α) (f : α → MvPowerSeries ι Cl) (a) [Decidable (∀ x ∈ b, x = a)] : part b f a = if ∀ x ∈ b, x = a then f a else 0 := by
  rw [part, LinearMap.pi_apply]; split_ifs <;> rfl

abbrev sys (w : ι → ℝ) (ν : α → ℝ) (τ : α → Tub 𝕜 ι) (Θ : σ → Set (α → MvPowerSeries ι Cl)) (u : ℝ) (D : ℕ) (i : σ) : Configuration₂ 𝕜 (Option α) :=
  ⟨α → MvPowerSeries ι Cl, .pi .univ fun a => (τ a).E.toSubmodule, .pi .univ fun a => (τ a).cut w D (ν a * σ.N i), fun b => span 𝕜.int (part b '' Θ i), u * σ.N i ^ card ι⟩

def HasIntegralCoeffs (𝕜 : Coef) (Θ : σ → Set (α → MvPowerSeries ι Cl)) : Prop := ∀ i, ∀ f ∈ Θ i, ∀ a, f a ∈ integralSeries₃ ι 𝕜

variable {τ τ' : α → Tub 𝕜 ι}

theorem part_mem {f : α → MvPowerSeries ι Cl} (h : ∀ a, f a ∈ integralSeries₃ ι 𝕜) (b a) : part b f a ∈ integralSeries₃ ι 𝕜 := by
  classical rw [part_apply]; split; exacts [h a, zero_mem _]

theorem valid_sys {ν D i} (h : ∀ a, (τ a).IsTube) (k : HasIntegralCoeffs 𝕜 Θ) : (sys w ν τ Θ u D i).Valid :=
  ⟨Submodule.pi_mono fun a _ => cut_le_self (h a).mem, fun b => span_le.2 (Set.image_subset_iff.2 fun f m a _ => (h a).integralSeries_le (part_mem (k i f m) b a))⟩

theorem close_of_tendsto {β : Type} {s s' : ℕ → σ → Configuration₂ 𝕜 β} {e : σ → ℝ} {L : ℝ} {g : ℕ} (p : 0 < u)
    (v : ∀ᶠ i in σ.𝒰, (s (depth θ i) i).Valid ∧ (s' (depth θ i) i).Valid) (t : Tendsto (fun i => e i / (σ.N i * σ.N i ^ g)) σ.𝒰 (𝓝 L)) (l : L ≤ ε * u)
    (h : ∀ᶠ i in σ.𝒰, (s (depth θ i) i).Near (s' (depth θ i) i) (e i))
    (a : ∀ D i, (s D i).unit = u * σ.N i ^ g := by exact fun _ _ => rfl) (b : ∀ D i, (s' D i).unit = u * σ.N i ^ g := by exact fun _ _ => rfl) : Close s s' θ ε :=
  fun ε' k => ⟨1, by
    filter_upwards [v, h, N_pos σ, t.eventually_le_const (l.trans_lt (mul_lt_mul_of_pos_right k p))] with i v h n c
    rw [div_le_iff₀ (by positivity)] at c
    exact (h.mono (by rw [a]; linarith)).like v.1 v.2 (by rw [a]; positivity) (by rw [a, b])⟩

theorem tendsto_order (σ : Scale) (ν : ℝ) : Tendsto (fun i => ν * σ.N i / σ.N i) σ.𝒰 (𝓝 ν) :=
  tendsto_const_nhds.congr' ((N_pos σ).mono fun _ p => (mul_div_cancel_right₀ _ p.ne').symm)

theorem thin_sys {ν} (hw : ∀ i, 0 < w i) (h : ∀ a, (τ a).IsTube) (D i) :
    Thin (sys w ν τ Θ u D i).top (sys w ν τ Θ u D i).bot (∑ a, (τ a).len w D (ν a * σ.N i)) := .pi fun a => (h a).thin hw ..

theorem Pair.le_cut {τ : Tub 𝕜 ι} {D t} (l : t ≤ 0) : τ.E.toSubmodule ≤ τ.cut w D t := fun _ m => by
  simpa using mon_mem_cut (w := w) (D := D) (t := t) (a := 0) (by simpa) m

theorem tendsto_sys [Nonempty ι] (ν : α → ℝ) {D : σ → ℕ} (hw : ∀ i, 0 < w i) (h : ∀ a, (τ a).IsTube) (e : ∀ a, (τ a).degree = d)
    (t : Tendsto (fun i => (D i / σ.N i : ℝ)) σ.𝒰 (𝓝 θ)) :
    Tendsto (fun i => (∑ a, (τ a).len w (D i) (ν a * σ.N i)) / (σ.N i * σ.N i ^ card ι)) σ.𝒰 (𝓝 (θ * (d * (vol w * ∑ a, (ν a)⁺ ^ card ι)))) := by
  simp only [Finset.sum_div, Finset.mul_sum]
  refine tendsto_finsetSum _ fun a _ => ?_
  obtain p | p := lt_or_ge 0 (ν a)
  · rw [posPart_eq_self.2 p.le, ← e a]; exact (h a).tendsto_len hw (tendsto_N σ) t (tendsto_order ..) p
  · simp [posPart_eq_zero.2 p, len, ordLen_of_le (le_cut (mul_nonpos_of_nonpos_of_nonneg p (Nat.cast_nonneg _)))]

theorem Pair.IsTube.degree_nonneg {τ : Tub 𝕜 ι} (h : τ.IsTube) : 0 ≤ τ.degree :=
  ge_of_tendsto' (h.tendsto_one (w := 1) fun _ => one_pos) fun _ => div_nonneg (ordLen_nonneg ..) (by simp)

namespace Orders

variable (o : Orders ι α)

def C : ℝ := vol o.w * (card α * ((card ι + 1) * o.H ^ card ι))

theorem C_nonneg : 0 ≤ o.C := by have := vol_nonneg o.w; have := o.one_le; rw [C]; positivity

def mass : ℝ := vol o.w * ∑ a, (o.ν a)⁺ ^ card ι

theorem mass_pos : 0 < o.mass :=
  mul_pos (vol_pos o.w_pos) (Finset.sum_pos' (fun _ _ => by positivity) (o.ν_pos.imp fun _ p => ⟨Finset.mem_univ _, pow_pos (posPart_pos p) _⟩))

theorem posPart_le (a) : (o.ν a)⁺ ≤ o.H := max_le (o.ν_le a) (zero_le_one.trans o.one_le)

theorem mass_le : o.mass ≤ o.C := by
  rw [mass, C, ← Finset.card_univ (α := α), ← nsmul_eq_mul, ← Finset.sum_const]
  have := vol_nonneg o.w; have := o.one_le; gcongr with a
  exact (pow_le_pow_left₀ (posPart_nonneg _) (o.posPart_le a) _).trans (le_mul_of_one_le_left (by positivity) (by simp))

theorem mass_sub_le {η : ℝ} (p : 0 ≤ η) : o.mass - vol o.w * ∑ a, (o.ν a - η)⁺ ^ card ι ≤ η * o.C := by
  rw [mass, ← mul_sub, ← Finset.sum_sub_distrib, C, mul_left_comm, mul_left_comm η, ← Finset.card_univ (α := α), ← nsmul_eq_mul, ← Finset.sum_const]
  have := vol_nonneg o.w; have := o.one_le; gcongr with a
  refine (le_abs_self _).trans ((abs_pow_sub_pow_le ..).trans ?_)
  have x : |(o.ν a)⁺ - (o.ν a - η)⁺| ≤ η := (abs_max_sub_max_le_abs ..).trans (by simp [abs_of_nonneg p])
  have y : max |(o.ν a)⁺| |(o.ν a - η)⁺| ≤ o.H := by
    simp only [abs_of_nonneg (posPart_nonneg (α := ℝ) _)]; exact max_le (o.posPart_le a) ((posPart_mono (sub_le_self _ p)).trans (o.posPart_le a))
  grw [x, y, mul_assoc, Nat.sub_le]; gcongr; simp

variable [Nonempty α] [Nonempty ι]

theorem close_of_isog (h : ∀ a, (τ a).IsTube) (h' : ∀ a, (τ' a).IsTube) (e : ∀ a, (τ a).degree = d) (e' : ∀ a, (τ' a).degree = d) (m : HasIntegralCoeffs 𝕜 Θ) (p : 0 < u)
    {c : σ → ℕ} (t : Tendsto (fun i => (c i / σ.N i : ℝ)) σ.𝒰 (𝓝 κ)) (k : ∀ i a, (τ a).Isog (τ' a) o.w (o.ν a * σ.N i) (c i)) :
    Close (sys o.w o.ν τ Θ u) (sys o.w o.ν τ' Θ u) θ (2 * κ * (d / u * o.C)) := by
  have T := (tendsto_sys o.ν o.w_pos h e t).add (tendsto_sys o.ν o.w_pos h' e' t)
  simp only [← add_div] at T
  refine close_of_tendsto p (.of_forall fun _ => ⟨valid_sys h m, valid_sys h' m⟩) T ?_ (.of_forall fun i => ?_)
  · have : 0 ≤ κ := ge_of_tendsto' t fun _ => by positivity
    have := e (Classical.arbitrary α) ▸ (h _).degree_nonneg
    grw [← mass, o.mass_le]; exact le_of_eq (by field_simp; ring)
  have x := Thin.pi fun a => (h' a).thin_smul o.w_pos (c i) (depth θ i) (o.ν a * σ.N i)
  have y := Thin.pi fun a => (h a).thin_ker o.w_pos (k i a) (depth θ i)
  refine Configuration₂.Hom.near (f := .id) (t := ℓ ^ c i) ⟨(valid_sys h m).2, (valid_sys h' m).1, (Submodule.map_id _).trans_le (Submodule.pi_mono fun a _ => (k i a).le),
    (Submodule.map_id _).trans_le (Submodule.pi_mono fun a _ => (k i a).cut _), by simp⟩ ?_ ?_
    ((y.weaken (le_add_of_nonneg_right x.nonneg)).mono (fun f m a n => ⟨m.1 a n, m.2 a n⟩) le_rfl)
  · simpa only [Submodule.map_id, pi_sup, pi_smul] using Submodule.pi_mono (s := .univ) fun a _ => (k i a).coker (depth θ i)
  · simpa only [pi_sup, pi_smul] using x.weaken (le_add_of_nonneg_left y.nonneg)

theorem close_of_bounded (h : ∀ a, (τ a).IsTube) (h' : ∀ a, (τ' a).IsTube) (e : ∀ a, (τ a).degree = d) (m : HasIntegralCoeffs 𝕜 Θ) (p : 0 < u)
    (k : ∀ a, ∃ c, ∀ w t, (τ a).Isog (τ' a) w t c) : (∀ a, (τ' a).degree = d) ∧ Close (sys o.w o.ν τ Θ u) (sys o.w o.ν τ' Θ u) θ 0 := by
  choose c k using k
  have e' (a) := ((h a).degree_eq_of_isog o.w_pos (h' a).1 fun t => ⟨_, k a _ t⟩).symm.trans (e a)
  exact ⟨e', by simpa using o.close_of_isog (θ := θ) h h' e e' m p (c := fun _ => Finset.univ.sup c) (tendsto_const_nhds.div_atTop (tendsto_N σ)) fun _ a =>
    (k a _ _).mono (Finset.le_sup (by simp))⟩

theorem exists_thin (h : ∀ a, (τ a).IsTube) (e : ∀ a, (τ a).degree = d) (t : 0 ≤ θ) {η : ℝ} (p : 0 ≤ η) : ∃ (e : σ → ℝ) (L : ℝ),
    Tendsto (fun i => e i / (σ.N i * σ.N i ^ card ι)) σ.𝒰 (𝓝 L) ∧ L ≤ θ * (d * (η * o.C)) ∧
    ∀ i, Thin (.pi .univ fun a => (τ a).cut o.w (depth θ i) ((o.ν a - η) * σ.N i)) (.pi .univ fun a => (τ a).cut o.w (depth θ i) (o.ν a * σ.N i)) (e i) := by
  have := e (Classical.arbitrary α) ▸ (h _).degree_nonneg
  have T := (tendsto_sys o.ν o.w_pos h e (tendsto_depth (σ := σ) t)).sub (tendsto_sys (o.ν · - η) o.w_pos h e (tendsto_depth t))
  simp only [← sub_div, ← Finset.sum_sub_distrib] at T
  refine ⟨_, _, T, by grw [← o.mass_sub_le p, mul_sub, mul_sub, mass], fun i => .pi fun a => ?_⟩
  exact ((Tube.thin_ker .id (Z' := (τ a).cut o.w (depth θ i) ((o.ν a - η) * σ.N i)) ((h a).thin o.w_pos _ (o.ν a * σ.N i)).fin (cut_anti (by gcongr; linarith))).mono
    (le_inf (cut_le_self (h a).mem) le_rfl) le_rfl).weaken (by rw [Submodule.map_id]; rfl)

theorem close_of_same (h : ∀ a, (τ a).Same (τ' a) o.w κ) (e : ∀ a, (τ a).degree = d) (m : HasIntegralCoeffs 𝕜 Θ) (p : 0 < u) (t : 0 ≤ θ) :
    Close (sys o.w o.ν τ Θ u) (sys o.w o.ν τ' Θ u) θ (2 * (κ * θ ^ 2) * (d / u * o.C)) := by
  choose E x y c using fun a => (h a).exists_common
  have z := (h (Classical.arbitrary α)).nonneg
  obtain ⟨e₁, A⟩ := o.close_of_bounded (θ := θ) (fun a => (h a).left) (fun a => (x a).1) e m p fun a => (x a).2
  obtain ⟨e₂, B⟩ := o.close_of_bounded (θ := θ) (fun a => (h a).right) (fun a => (y a).1) (fun a => ((h a).degree o.w_pos).symm.trans (e a)) m p fun a => (y a).2
  have k {T T' : α → ι → MvPowerSeries ι Cl} (x : ∀ a, IsTube ⟨E a, T a⟩) (y : ∀ a, IsTube ⟨E a, T' a⟩) (e : ∀ a, degree ⟨E a, T a⟩ = d)
      (c : ∀ a D t, cut ⟨E a, T' a⟩ o.w D t ≤ cut ⟨E a, T a⟩ o.w D (t - κ * D)) : Close (sys o.w o.ν (fun a => ⟨E a, T a⟩) Θ u)
      (fun D i => { sys o.w o.ν (fun a => ⟨E a, 0⟩) Θ u D i with bot := (sys o.w o.ν (fun a => ⟨E a, T' a⟩) Θ u D i).bot ⊔ (sys o.w o.ν (fun a => ⟨E a, T a⟩) Θ u D i).bot })
      θ (κ * θ ^ 2 * (d / u * o.C)) := by
    obtain ⟨e, L, T, l, k⟩ := o.exists_thin (σ := σ) x e t (mul_nonneg z t)
    have v {D i} := sup_le (valid_sys (w := o.w) (ν := o.ν) (u := u) (D := D) (i := i) y m).1 (valid_sys (w := o.w) (ν := o.ν) (u := u) (D := D) (i := i) x m).1
    refine close_of_tendsto p (.of_forall fun i => ⟨valid_sys x m, v, (valid_sys (w := o.w) (ν := o.ν) (u := u) (D := 0) x m).2⟩) T (l.trans_eq (by field_simp)) (.of_forall fun i => ?_)
    refine Configuration₂.Hom.near_of_onto (f := .id) ⟨(valid_sys x m).2, v, by simp, by simp, by simp⟩ (by simp) ((k i).mono' (inf_le_right.trans (sup_le_sup_right ?_ _)) le_rfl)
    exact Submodule.pi_mono fun a _ => (c ..).trans (cut_anti (by grw [depth, Nat.floor_le (by positivity)]; linarith))
  have K := k (fun a => (y a).1) (fun a => (x a).1) e₂ fun a D t => (c a D t).2
  dsimp only at K
  conv at K => enter [2, D, i, 3]; rw [sup_comm]
  exact ((A.trans ((k (fun a => (x a).1) (fun a => (y a).1) e₁ fun a D t => (c a D t).1).trans K.symm)).trans B.symm).mono (by linarith)

end Orders

end SteinbergForms.Deform.Tube

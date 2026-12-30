import Gln.GaussianModel.FormsAsCovers.Sheaf.SequenceRing.BoundedGeneration
import Gln.GaussianModel.FormsAsCovers.Sheaf.FreeMatrices
import Gln.GaussianModel.AllRanks.Complexes.ReesAlgebra

noncomputable section

namespace FormsAsCovers.Sheaf

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Function Filter Topology FormsAsCovers.Sheaf.Ring CategoryTheory
open Grand.Toric (seg)
open Grand.GradedComplexes (Rees)
open scoped ENNReal

structure Tower (I G : Type) [AddCommGroup G] [Module ℚ G] where
  𝒰 : Ultrafilter I
  K : Type
  [field : OpField K]
  [algebra : Algebra ℚ K]
  E : I → Type
  [group : ∀ i, AddCommGroup (E i)]
  [module : ∀ i, Module ℚ (E i)]
  d : ℕ
  Y (i) : Variety K (E i) d
  deg (i) : G →+ Val (E i) → ℝ
  H : G
  f : G
  φ (i) : E i
  deg_f (i) : deg i f = seg (φ i)
  polytope (i) : IsPolytope (deg i H)
  absorbs (i) : Ring.Absorbs (Y i) (deg i H)
  le (a) : ∃ n : ℕ, ∀ i, deg i a ≤ (n : ℝ) • deg i (H + f)
  huge : Tendsto (fun i => (Y i).vol (deg i H) / (Y i).vol (deg i (H + f))) 𝒰 (𝓝 0)

namespace Tower

attribute [instance] field algebra group module

variable {I G ι κ : Type} [AddCommGroup G] [Module ℚ G] [Fintype ι] (T : Tower I G) {a b w : G} {q : ℚ} {n : ℕ} {r s ε : ℝ}

@[simp] theorem deg_smul (i) (q : ℚ) (a) : T.deg i (q • a) = (q : ℝ) • T.deg i a := map_ratCast_smul _ ℚ ℝ q a

theorem H_nonneg (i v) : 0 ≤ T.deg i T.H v := (T.absorbs i).nonneg v
theorem f_nonneg (i v) : 0 ≤ T.deg i T.f v := T.deg_f i ▸ Toric.seg_nonneg _ v

abbrev h (J : ℕ) : G := T.H + (J : ℚ)⁻¹ • T.f

def Nef (a : G) : Prop := ∀ i, IsPolytope (T.deg i a)

def Pos : Set G := {a | ∀ᶠ q : ℚ in 𝓝[>] 0, T.Nef (a - q • (T.H + T.f))}

variable {T} in theorem Nef.add (h : T.Nef a) (k : T.Nef b) : T.Nef (a + b) := fun i => by simpa using (h i).add (k i)
variable {T} in theorem Nef.smul (h : T.Nef a) (z : 0 ≤ q := by positivity) : T.Nef (q • a) := fun i => by simpa using (h i).ratCast_smul z
variable {T} in theorem Nef.congr (h : T.Nef a) (e : a = b := by module) : T.Nef b := e ▸ h

theorem nef_H : T.Nef T.H := T.polytope
theorem nef_f : T.Nef T.f := fun i => by simp [deg_f]
theorem nef_one : T.Nef (T.H + T.f) := T.nef_H.add T.nef_f
theorem nef_h (J) : T.Nef (T.h J) := T.nef_H.add T.nef_f.smul

theorem absorbs_h (i J) : Ring.Absorbs (T.Y i) (T.deg i (T.h J)) := (T.absorbs i).mono fun v => by have := T.f_nonneg i v; simp; positivity
theorem absorbs_one (i) : Ring.Absorbs (T.Y i) (T.deg i (T.H + T.f)) := by simpa using T.absorbs_h i 1

theorem mem_Pos : a ∈ T.Pos ↔ ∃ q > (0 : ℚ), T.Nef (a - q • (T.H + T.f)) := ⟨fun h => (eventually_mem_nhdsWithin.and h).exists, fun ⟨_, p, h⟩ =>
  Eventually.mono (Ioo_mem_nhdsGT p) fun _ l => (h.add (T.nef_one.smul (sub_nonneg.2 l.2.le))).congr⟩

theorem nef_of_pos (h : a ∈ T.Pos) : T.Nef a := let ⟨_, p, h⟩ := T.mem_Pos.1 h; (h.add (T.nef_one.smul p.le)).congr
theorem add_mem_Pos (h : a ∈ T.Pos) (k : T.Nef b) : a + b ∈ T.Pos := let ⟨q, p, h⟩ := T.mem_Pos.1 h; T.mem_Pos.2 ⟨q, p, (h.add k).congr⟩

theorem smul_h_mem_Pos {J} (j : 0 < J) (p : 0 < q) : q • T.h J ∈ T.Pos :=
  T.mem_Pos.2 ⟨q * (J : ℚ)⁻¹, by positivity, (T.nef_H.smul (mul_nonneg p.le (sub_nonneg.2 (Nat.cast_inv_le_one J)))).congr⟩

theorem eventually_le (a) : ∀ᶠ n : ℕ in atTop, ∀ i, T.deg i a ≤ (n : ℝ) • T.deg i (T.H + T.f) :=
  let ⟨n, h⟩ := T.le a; (eventually_ge_atTop n).mono fun _ l i => (h i).trans (smul_le_smul_of_nonneg_right (mod_cast l) (T.absorbs_one i).nonneg)

abbrev Seq : Type := ∀ i, (T.Y i).Lim

def filt (a : G) : AddSubgroup T.Seq where
  carrier := {s | ∀ i, s i ∈ (T.Y i).𝒜 (T.deg i a)}
  zero_mem' _ := zero_mem _
  add_mem' h k i := add_mem (h i) (k i)
  neg_mem' h i := neg_mem (h i)

instance : SetLike.GradedMonoid T.filt where
  one_mem i := by simpa using (T.Y i).const_mem 1
  mul_mem _ _ _ _ h k i := by simpa using (T.Y i).mul_mem (h i) (k i)

def ξ (J : ℕ) : T.Seq := fun i => (T.Y i).unit ((J : ℚ)⁻¹ • T.φ i)

theorem seg_eq (i) (J : ℕ) : seg ((J : ℚ)⁻¹ • T.φ i) = (J : ℝ)⁻¹ • T.deg i T.f := by rw [Toric.seg_smul (by simp), deg_f]; simp

abbrev size (i : I) : ℝ := (T.Y i).vol (T.deg i (T.H + T.f))

theorem size_pos (i) : 0 < T.size i := (T.absorbs_one i).vol_pos

structure Tends (x : I → ℝ≥0∞) (r : ℝ) : Prop where
  fin (i) : x i ≠ ∞
  lim : Tendsto (fun i => (x i).toReal / T.size i) T.𝒰 (𝓝 r)

def lim (x : I → ℝ≥0∞) : ℝ := limUnder T.𝒰 fun i => (x i).toReal / T.size i

variable {x y : I → ℝ≥0∞}

theorem tends_const (z : 0 ≤ r) : T.Tends (fun i => .ofReal (r * T.size i)) r :=
  ⟨fun _ => ENNReal.ofReal_ne_top, tendsto_const_nhds.congr fun i => by have := T.size_pos i; rw [ENNReal.toReal_ofReal (by positivity)]; field_simp⟩

theorem tends_lim (z : 0 ≤ r) (h : ∀ i, x i ≤ .ofReal (r * T.size i)) : T.Tends x (T.lim x) := ⟨fun i => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h i),
  tendsto_nhds_limUnder <| ((isCompact_Icc (a := 0) (b := r)).ultrafilter_le_nhds' (T.𝒰.map fun i => (x i).toReal / T.size i) <| Ultrafilter.mem_map.2 <| univ_mem' fun i =>
    have := T.size_pos i; ⟨by positivity, (div_le_iff₀ this).2 (ENNReal.toReal_le_of_le_ofReal (by positivity) (h i))⟩).imp fun _ => And.right⟩

variable {T} in
theorem Tends.add (h : T.Tends x r) (k : T.Tends y s) : T.Tends (fun i => x i + y i) (r + s) :=
  ⟨by simp [h.1, k.1], by simpa only [ENNReal.toReal_add (h.1 _) (k.1 _), add_div] using h.2.add k.2⟩

theorem tends_sum {x : ι → I → ℝ≥0∞} {r : ι → ℝ} (h : ∀ j, T.Tends (x j) (r j)) : T.Tends (fun i => ∑ j, x j i) (∑ j, r j) :=
  ⟨by simp [(h _).1], by simpa only [ENNReal.toReal_sum fun j _ => (h j).1 _, Finset.sum_div] using tendsto_finsetSum .univ fun j _ => (h j).2⟩

variable {T} in
theorem Tends.le (h : T.Tends x r) (k : T.Tends y s) (l : ∀ᶠ i in T.𝒰, x i ≤ y i) : r ≤ s :=
  le_of_tendsto_of_tendsto h.2 k.2 (l.mono fun i l => div_le_div_of_nonneg_right (ENNReal.toReal_mono (k.1 i) l) (T.size_pos i).le)

theorem vol_le {i D} (l : D ≤ (n : ℝ) • T.deg i (T.H + T.f)) : (T.Y i).vol D ≤ n ^ T.d * T.size i := (vol_mono _ l).trans (vol_nat_smul _ (T.nef_one i) n).le

def vol (a : G) : ℝ := T.lim fun i => Rk ((T.Y i).Γ (T.deg i a)) ⊥

theorem tends_vol (a) : T.Tends (fun i => Rk ((T.Y i).Γ (T.deg i a)) ⊥) (T.vol a) :=
  let ⟨n, l⟩ := T.le a; T.tends_lim (r := n ^ T.d) (by simp) fun i => by grw [Rk_Γ, T.vol_le (l i)]

theorem eventually_vol (p : a ∈ T.Pos) (n : ℕ) (pos : 0 < ε) : ∀ᶠ q : ℚ in 𝓝[>] 0, ∀ w, T.Nef w → (∀ i, T.deg i w ≤ (n : ℝ) • T.deg i (T.H + T.f)) →
    T.vol (a + w) ≤ T.vol (a - q • (T.H + T.f) + w) + ε := by
  obtain ⟨k, l⟩ := T.le a
  filter_upwards [p, Ioo_mem_nhdsGT one_pos, nhdsWithin_le_nhds
    (((Rat.continuous_coe_real.tendsto 0).mul_const ((((k + n : ℕ) : ℝ) + 1) ^ T.d)).eventually_le_const (u := ε) (by simpa))] with q nef ⟨q0, q1⟩ small w hw lw
  refine (T.tends_vol _).le ((T.tends_vol _).add (T.tends_const pos.le)) (.of_forall fun i => ?_)
  have := vol_add_le (T.Y i) (nef.add hw i) (T.nef_one i) (n := k + n) (fun v => by
    have := l i v; have := lw i v; have := mul_nonneg (a := (q : ℝ)) (by positivity) ((T.absorbs_one i).nonneg v); simp at *; linarith) q0.le q1.le
  rw [← deg_smul, ← map_add, add_right_comm, sub_add_cancel, ← mul_assoc] at this
  grw [Rk_Γ, Rk_Γ, ← ENNReal.ofReal_add_le, this]
  gcongr; simp

def image (m : κ → ι → T.Seq) (D : ι → G) (i : I) : Submodule (Values T.K)ᵐᵒᵖ (κ → (T.Y i).Amb) :=
  (Submodule.pi .univ fun j => (T.Y i).Γ (T.deg i (D j))).map (.pi fun k => row (m k · i))

def rank (m : κ → ι → T.Seq) (D : ι → G) : ℝ := T.lim fun i => Rk (T.image m D i) ⊥

theorem tends_rank (m : κ → ι → T.Seq) (D) : T.Tends (fun i => Rk (T.image m D i) ⊥) (T.rank m D) := by
  obtain ⟨n, l⟩ := (eventually_all.2 fun j => T.eventually_le (D j)).exists
  refine T.tends_lim (r := Fintype.card ι * n ^ T.d) (by positivity) fun i => (gauge_map_le ..).trans ?_
  rw [Rk_pi, mul_assoc, ENNReal.ofReal_mul (by simp), ENNReal.ofReal_natCast, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun j _ => by grw [Rk_Γ, T.vol_le (l j i)]

theorem image_eq (m : κ → ι → T.Seq) (w i) : T.image m (fun _ => w) i = gens (T.Y i) (T.deg i w) (.range fun j k => m k j i) := by
  classical
  refine le_antisymm ?_ (gens_le.2 (Set.forall_mem_range.2 fun j ξ k =>
    ⟨Pi.single j ξ, fun l _ => by by_cases e : l = j <;> simp [e, k], by ext; simp [Pi.single_apply]⟩))
  rintro _ ⟨ξ, k, rfl⟩
  convert sum_mem (t := .univ) fun j _ => mem_gens (Set.mem_range_self (f := fun j k => m k j i) j) (k j trivial) using 1
  ext; simp

theorem rank_one [DecidableEq ι] (D : ι → G) : T.rank (1 : Matrix ι ι T.Seq) D = ∑ j, T.vol (D j) := by
  have e i : Rk (T.image (1 : Matrix ι ι T.Seq) D i) ⊥ = ∑ j, Rk ((T.Y i).Γ (T.deg i (D j))) ⊥ := by
    rw [← Rk_pi]; congr 1; ext; simp [image, Matrix.one_apply, ite_apply, funext_iff]; simp [← funext_iff]
  have h := T.tends_sum fun j => T.tends_vol (D j)
  exact le_antisymm ((T.tends_rank _ D).le h (.of_forall (e · |>.le))) (h.le (T.tends_rank _ D) (.of_forall (e · |>.ge)))

theorem exists_solutions [Finite κ] (g : κ → ι → T.Seq) {D : ι → G} (p : ∀ j, D j ∈ T.Pos) (pos : 0 < ε) : ∃ w ∈ T.Pos, ∃ (m : ℕ) (k : ι → Fin m → T.Seq),
    (∀ j l, k j l ∈ T.filt (D j - w)) ∧ (∀ c l, ∑ j, g c j * k j l = 0) ∧ ∑ j, T.vol (D j) ≤ T.rank k (fun _ => w) + T.rank g D + ε := by
  obtain ⟨δ, d0, small⟩ := exists_pos_mul_lt pos (Fintype.card ι + 1)
  obtain ⟨n, n1, l⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 fun j => T.eventually_le (D j))).exists
  obtain ⟨q, ⟨q0, q1⟩, h⟩ := (Eventually.and (Ioo_mem_nhdsGT one_pos) (eventually_all.2 fun j => (T.eventually_vol (p j) 0 d0).and (p j))).exists
  obtain ⟨m, few⟩ := exists_bound ι T.d n (half_pos q0) d0
  have le i j : T.deg i (D j - q • (T.H + T.f)) ≤ T.deg i (D j) := by
    rw [map_sub, deg_smul]; exact sub_le_self _ (smul_nonneg (by positivity) (T.absorbs_one i).nonneg)
  choose b mem big using fun i => few (W := ((q / 2 : ℚ) : ℝ) • T.deg i (T.H + T.f)) (sols (secs (T.Y i)) (fun j => T.deg i (D j - q • (T.H + T.f))) (g · · i))
    (T.nef_one i) (T.absorbs_one i) le_rfl (smul_le_smul_of_nonneg_right (mod_cast (half_le_self q0.le).trans (q1.le.trans (mod_cast n1))) (T.absorbs_one i).nonneg)
    fun b m j => Pads.𝒜_mono _ ((le i j).trans (l j i)) ((mem_sols.1 m).1 j)
  refine ⟨q • (T.H + T.f), by simpa using T.smul_h_mem_Pos one_pos q0, m, fun j l i => b i l j, fun j l i => (mem_sols.1 (mem i l)).1 j,
    fun c l => funext fun i => by simpa using (mem_sols.1 (mem i l)).2 c, ?_⟩
  have one := (T.tends_sum fun j => T.tends_vol (D j - q • (T.H + T.f))).le
    ((T.tends_rank g D).add ((T.tends_rank (fun j l i => b i l j) fun _ => q • (T.H + T.f)).add (T.tends_const d0.le))) <| .of_forall fun i => by
      rw [← Rk_pi, ← Rk.map_add_ker (LinearMap.pi fun k => row (Λ := (Values T.K)ᵐᵒᵖ) (M := (T.Y i).Amb) (g k · i)), image_eq]
      refine add_le_add (Rk.mono_left (Submodule.map_mono (Submodule.pi_mono fun j _ => Pads.Γ_mono _ (le i j)))) ?_
      rw [LinearMap.ker_pi]
      refine ((sols_le_gens (fun j => (h j).2 i) ((T.absorbs_one i).smul (by positivity)) (g · · i)).trans (big i)).trans_eq ?_
      rw [← add_smul, ← Rat.cast_add, add_halves, deg_smul]
  have two := Finset.sum_le_sum (s := .univ) fun j _ => (h j).1 0 (by simp [Nef]) (by simp)
  simp only [add_zero, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at two
  linarith

variable [DecidableEq G]

abbrev ring := Rees.deg T.filt

def ρ ⦃V W : Free T.ring⦄ (f : V ⟶ W) : ℝ := T.rank (fun k j => Rees.val _ (Free.mat f k j)) V.deg

theorem ρ_id (V : Free T.ring) : T.ρ (𝟙 V) = ∑ j, T.vol (V.deg j) := by
  rw [← rank_one, ρ]; congr 1; funext k j; simp [Matrix.one_apply]

theorem flat {V W : Free T.ring} (g : V ⟶ W) (p : V.In T.Pos) (pos : 0 < ε) :
    ∃ (N : Free T.ring) (k : N ⟶ V), N.In T.Pos ∧ k ≫ g = 0 ∧ T.ρ (𝟙 V) ≤ T.ρ k + T.ρ g + ε := by
  obtain ⟨w, hw, m, k, mem, z, l⟩ := T.exists_solutions (fun k j => Rees.val _ (Free.mat g k j)) p pos
  refine ⟨.cells _ (Fin m) w, Free.homMk (fun j l => .of _ _ _ (mem j l)) fun _ _ => Rees.of_mem .., fun _ => hw, ?_, by rw [ρ_id]; simpa [ρ] using l⟩
  ext c l
  exact Rees.ext (Free.mat_mem ..) (zero_mem _) (by simpa [Free.mat_comp] using z c l)

end Tower

end FormsAsCovers.Sheaf

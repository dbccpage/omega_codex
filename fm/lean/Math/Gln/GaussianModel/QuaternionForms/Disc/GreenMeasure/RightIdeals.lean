import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.Theorems

noncomputable section
namespace QuaternionForms.Green
open GaussianFoundations.Laurent Set Function Filter Topology MulOpposite
open PowerSeries (X C coeff)
open scoped ENNReal PowerSeries

section
variable {B κ : Type} [Ring B] [Fintype κ] {I J : RIdeal B⟦X⟧} {p : κ → B} {b : κ → B⟦X⟧} {f : B⟦X⟧}

theorem op_smul (c : Bᵐᵒᵖ) (f : B⟦X⟧) : c • f = f * C c.unop := by ext n; rw [PowerSeries.coeff_mul_C]; rfl

def sub (I : RIdeal B⟦X⟧) : Submodule Bᵐᵒᵖ B⟦X⟧ := ⟨I.toAddSubmonoid, fun c f h => op_smul c f ▸ RIdeal.mul_mem (I := I) h _⟩

@[simp] theorem mem_sub : f ∈ sub I ↔ f ∈ I := .rfl
@[simp] theorem sub_top : sub (⊤ : RIdeal B⟦X⟧) = ⊤ := rfl
@[simp] theorem sub_le_sub : sub I ≤ sub J ↔ I ≤ J := .rfl
theorem sub_sup : sub (I ⊔ J) = sub I ⊔ sub J := by ext; simp [Submodule.mem_sup]

theorem along_eq (G : Gauge Bᵐᵒᵖ) (I J : RIdeal B⟦X⟧) : G.along MvPowerSeries.C I J = G (sub I) (sub J) :=
  G.comap_apply (φ := (C : B →+* B⟦X⟧).op) (X := sub I) ⟨AddHom.id B⟦X⟧, op_smul⟩ (fun _ m => Submodule.mem_sup_left (S := I) m)
    fun y m => ⟨y, m, show y - y ∈ J by simp⟩

def remainderLinearMap (h : IsBasisMod C I p b) : B⟦X⟧ →ₗ[Bᵐᵒᵖ] κ → B := ⟨h.rem.toAddHom, fun c f => funext fun i => by rw [op_smul]; exact h.rem_mul ..⟩

@[simp] theorem remainderLinearMap_apply (h : IsBasisMod C I p b) : remainderLinearMap h f = h.rem f := rfl
theorem ker_remainderLinearMap (h : IsBasisMod C I p b) : (remainderLinearMap h).ker = sub I := Submodule.ext fun _ => h.rem_eq_zero

def comb (b : κ → B⟦X⟧) : (κ → B) →ₗ[Bᵐᵒᵖ] B⟦X⟧ :=
  ⟨⟨fun r => ∑ i, b i * C (r i), by simp [mul_add, Finset.sum_add_distrib]⟩, fun _ _ => by simp [op_smul, Finset.sum_mul, mul_assoc]⟩

theorem comb_apply (r) : comb b r = ∑ i, b i * C (r i) := rfl
theorem rem_comb (h : IsBasisMod C I p b) (r i) : h.rem (comb b r) i = p i * r i := h.rem_eq (by simp [comb_apply]) i

theorem range_remainderLinearMap (h : IsBasisMod C I p b) : (remainderLinearMap h).range = .pi univ fun i => img (p i) := by
  refine le_antisymm ?_ fun r m => ⟨comb b r, funext fun i => (rem_comb h r i).trans ((mem_img_idem (h.idem i)).1 (m i trivial))⟩
  rintro _ ⟨f, rfl⟩ i -
  exact (mem_img_idem (h.idem i)).2 (h.idem_rem f i)

theorem isLat (h : IsBasisMod C I p b) : IsLat B (B⟦X⟧ ⧸ sub I) :=
  .of_split ((sub I).liftQ (remainderLinearMap h) (ker_remainderLinearMap h).ge) ((sub I).mkQ ∘ₗ comb b) <| (sub I).mkQ_surjective.forall.2 fun f =>
    ((Submodule.Quotient.eq (sub I)).2 (h.sub_rem f)).symm

theorem basis_cons {m} {p : Fin m → B} {b} (h : IsBasisMod C I p b) : IsBasisMod C I (Fin.cons 0 p : Fin (m + 1) → B) (Fin.cons 0 b) where
  idem := Fin.cases (by simp) (by simpa using h.idem)
  mul := Fin.cases (by simp) (by simpa using h.mul)
  span f := let ⟨r, k⟩ := h.span f; ⟨Fin.cons 0 r, by simpa [Fin.sum_univ_succ] using k⟩
  free r k := Fin.cases (by simp) (by simpa using h.free (r ·.succ) (by simpa [Fin.sum_univ_succ] using k))

end

section
variable {B κ : Type} [NRing B] [Fintype κ] {I J : RIdeal B⟦X⟧} {p : κ → B} {b : κ → B⟦X⟧}

variable [HasRank B] [Bezout B]

theorem rk_basis (h : IsBasisMod C I p b) : SRk ⊤ I = ∑ i, .ofReal (rkOf (p i)) := by
  rw [along_eq, sub_top, ← ker_remainderLinearMap h, ← Rk.map_bot, Submodule.map_top, range_remainderLinearMap, ← Submodule.pi_univ_bot, Rk.pi]; simp

theorem le_of_rk (h : IsBasisMod C I p b) (k : SRk J I = 0) : J ≤ I :=
  have := isLat h
  sub_le_sub.1 (saturated_of_isLat ((along_eq ..).symm.trans k))

end

variable {E : Type} [VField E] {I J : RIdeal (𝒪 E)⟦X⟧} {s : ℝ}

abbrev Cofinite (I : RIdeal (𝒪 E)⟦X⟧) : Prop := Module.FinitePresentation (𝒪 E)ᵐᵒᵖ ((𝒪 E)⟦X⟧ ⧸ sub I)

theorem sub_level [Cofinite I] : sub (I ⊔ deep s) = mulϖ s ⊤ ⊔ sub I := by
  rw [sup_comm, sub_sup]
  refine le_antisymm ?_ (sup_le_sup_right (mulϖ_le_iff.2 fun (f : (𝒪 E)⟦X⟧) _ => mem_divϖ.2 fun c h =>
    mem_sub.2 (mem_deep.2 fun n => h.trans (v_le_mul_left (𝒪.v_nonneg (f n)) _))) _)
  rw [← iInf_level_lt]
  refine le_iInf₂ fun r l => sup_le_sup_right (fun f m => ?_) _
  obtain p | p := le_total r 0
  · simp [mulϖ_of_nonpos p]
  obtain ⟨w, h⟩ := Levels.exists_near (E := E) p l
  choose q _ e using fun n => Levels.exists_quotient h (m n) le_rfl
  exact (funext e : op w • (q : (𝒪 E)⟦X⟧) = f) ▸ smul_mem_mulϖ (M := (𝒪 E)⟦X⟧) h.le trivial

theorem len_le_of_levels [Cofinite I] {r} (h : ∀ s, SLen J (I ⊔ deep s) ≤ r) : SLen J I ≤ r := by
  simp only [along_eq, sub_level] at h ⊢
  exact le_of_tendsto' (tendsto_Len_level _) h

theorem le_of_levels [Cofinite I] (h : ∀ s, SLen J (I ⊔ deep s) = 0) : J ≤ I := by
  simp only [along_eq, sub_level] at h
  exact sub_le_sub.1 ((le_iInf fun s => closed_level s (h s)).trans_eq iInf_level)

theorem cofinite_sup {m n : ℕ} {I' k p b p' b'} [Cofinite I] (h : IsBasisMod (κ := Fin m) C J p b) (h' : IsBasisMod (κ := Fin n) C I' p' b')
    (l : I' ≤ img k) (i : k ∈ I) (j : k ∈ RIdeal.stab J) : Cofinite (I ⊔ J) := by
  have := isLat h
  let Z := (comb b').range ⊔ (comb fun i => k * b i).range
  have e : sub (I ⊔ J) = Z ⊓ sub J ⊔ sub I := by
    rw [sup_comm, sub_sup]
    refine le_antisymm (sup_le (fun f m => ?_) le_sup_right) (sup_le_sup_right inf_le_right _)
    obtain ⟨q, e⟩ := mem_img.1 (l (h'.sub_rem f))
    refine Submodule.mem_sup.2 ⟨_, ⟨Submodule.mem_sup.2 ⟨_, ⟨h'.rem f, rfl⟩, _, ⟨h.rem q, rfl⟩, ?_⟩, J.sub_mem m (j _ (h.sub_rem q))⟩, _,
      RIdeal.mul_mem i _, sub_add_cancel ..⟩
    simp only [comb_apply, mul_sub, ← e, Finset.mul_sum, mul_assoc]; abel
  rw [Cofinite, e]
  exact finitePresentation_sup (fg_inf_of_quotient ((Submodule.fg_range _).sup (Submodule.fg_range _)))

theorem exists_pull_eq (I : RIdeal (𝒪 E)⟦X⟧) [Cofinite I] : ∃ u, RIdeal.pull (C (R := 𝒪 E)) I = img u := by
  let f : 𝒪 E →ₗ[(𝒪 E)ᵐᵒᵖ] (𝒪 E)⟦X⟧ := ⟨⟨C, map_add _⟩, by simp [op_smul]⟩
  have := Bezout.fg_ker ((sub I).mkQ ∘ₗ f)
  rw [LinearMap.ker_comp, Submodule.ker_mkQ] at this
  exact exists_eq_img this

end QuaternionForms.Green

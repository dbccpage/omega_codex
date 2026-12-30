import Gln.GaussianModel.RankTwo.Points.FarLegs
import Gln.GaussianModel.RankTwo.Planes.Basic
import Gln.GaussianModel.RankTwo.Lattices.Hecke

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations Maass Lattices Planes
open GaussianFoundations.Motives (Qbar)
variable (p : RayPrime) {g B : G} {s w : Leg} {α α' : Qbar} {e e' : Cls}

theorem Sheets.exists_avoid (e : Cls) (α : Qbar) :
    ∃ ω : Matrix.SpecialLinearGroup (Fin 2) AuxInt, Carries (ofAux ω) e 0 ∧ ∀ i, datum.emb (ω i 0) * α + datum.emb (ω i 1) ≠ 0 := by
  obtain ⟨ω, c⟩ : ∃ ω, Carries (ofAux ω) e 0 := ⟨(omegaMat e)⁻¹, by rw [map_inv]; exact (carries_sheetMatrix e).inv⟩
  have d : datum.emb (ω 0 0) * datum.emb (ω 1 1) - datum.emb (ω 0 1) * datum.emb (ω 1 0) = 1 := by simpa using congr(datum.emb $(det_eq ω))
  by_cases u : datum.emb (ω 0 0) * α + datum.emb (ω 0 1) = 0
  · refine ⟨upper 1 * ω, (map_mul ofAux _ ω).symm ▸ Carries.mul (carries_zero.2 (by convert ofInt_mem (.upper 1); entries [])) c, ?_⟩
    simp [mul_entry, -Matrix.SpecialLinearGroup.coe_mul]; grind
  by_cases v : datum.emb (ω 1 0) * α + datum.emb (ω 1 1) = 0
  · refine ⟨lower (algebraMap _ _ auxMu) * ω, (map_mul ofAux _ ω).symm ▸ Carries.mul (carries_zero.2 (by convert ofInt_mem (.slide 1); entries [])) c, ?_⟩
    have : datum.emb auxMu ≠ 0 := by simp
    simp [mul_entry, -Matrix.SpecialLinearGroup.coe_mul]; grind
  exact ⟨ω, c, Fin.forall_fin_two.2 ⟨u, v⟩⟩

private theorem near_zero (l : (w : ℝ) ≤ s) (c : Carries g 0 e) (A : Matrix (Fin 2) (Fin 2) Fld) (t : Arch) (h : ∀ i j, (g i j).1 = t * toArch (A i j)) (z : α ≠ 0)
    (m : (datum.emb (A 1 0) * α + datum.emb (A 1 1)) * α' = datum.emb (A 0 0) * α + datum.emb (A 0 1)) : Near 0 (.on 0 (B * g) s w α) (.on e B s w α') := by
  obtain ⟨a, b, n⟩ : ∃ a b, A a b ≠ 0 := by by_contra! z; simpa [h, z] using congr($(det_eq g).1)
  have key (D : Matrix (Fin 2) (Fin 2) Fld) (u : Arch) (k : ∀ i j, toArch (D i j) = u * (g i j).1) :
      (datum.emb (D 1 0) * α + datum.emb (D 1 1)) * α' = datum.emb (D 0 0) * α + datum.emb (D 0 1) := by
    obtain ⟨r, e⟩ : ∃ r, ∀ i j, D i j = r * A i j := ⟨D a b / A a b, fun i j => by
      rw [div_mul_eq_mul_div, eq_div_iff n]; exact toArch.injective (by simp only [map_mul, k, h]; ring)⟩
    simp only [e, map_mul]; linear_combination datum.emb r * m
  obtain ⟨δ, rfl | rfl⟩ := c.exists_aux
  · exact .carry δ l c (key (.of fun i j => δ i j) 1 (by simp))
  have k := key !![δ 0 1 * auxMu, -δ 0 0; δ 1 1 * auxMu, -δ 1 0] IntMat.fricke.leg.root.1 fun i j => by
    rw [← Prod.fst_mul, ← ofInt_fricke, mul_entry, mul_add, mul_left_comm, mul_left_comm _ (ofAux δ i 1), ← IntMat.coe_apply, ← IntMat.coe_apply]
    fin_cases i <;> fin_cases j <;> simp
  obtain ⟨β, b⟩ : ∃ β, datum.emb auxMu * α * β = -1 := ⟨_, mul_div_cancel₀ _ (by simpa)⟩
  simpa [mul_assoc] using (Near.basis (B := B * ofAux δ) (α := α) (α' := β) .fricke l (by simpa [intEmb] using b)).trans
    (Near.carry (e := 0) (e' := e) (α' := α') δ l (by simpa [Carries] using c.mul (carries_zero.2 (inv_mem fricke_mem))) <| by
      simp at k; linear_combination -β * k + (datum.emb (δ 1 1) * α' - datum.emb (δ 0 1)) * b)

theorem near_carries (l : (w : ℝ) ≤ s) (c : Carries g e e') (A : Matrix (Fin 2) (Fin 2) Fld) (t : Arch) (h : ∀ i j, (g i j).1 = t * toArch (A i j))
    (m : (datum.emb (A 1 0) * α + datum.emb (A 1 1)) * α' = datum.emb (A 0 0) * α + datum.emb (A 0 1)) : Near 0 (.on e (B * g) s w α) (.on e' B s w α') := by
  obtain ⟨ω, o, n⟩ := Sheets.exists_avoid e α
  obtain ⟨β, b⟩ : ∃ β, (datum.emb (ω 1 0) * α + datum.emb (ω 1 1)) * β = datum.emb (ω 0 0) * α + datum.emb (ω 0 1) := ⟨_, mul_div_cancel₀ _ (n 1)⟩
  have := (Near.carry ω l o b).trans <| near_zero (B := B) (α' := α') l (c.mul o.inv) (.of fun i j => A i 0 * ω⁻¹ 0 j + A i 1 * ω⁻¹ 1 j) t
    (fun i j => by
      simp only [← map_inv, mul_entry, ofAux_apply, Prod.fst_add, Prod.fst_mul, h, auxAdele_fst, Matrix.of_apply, map_add, map_mul]; ring)
    (right_ne_zero_of_mul (b ▸ n 0)) (mul_left_cancel₀ (n 1) <| by clear * - m b; simp [Matrix.adjugate_fin_two, -mul_eq_mul_left_iff]; grind)
  simpa only [mul_assoc B, inv_mul_cancel_right, add_zero] using this

theorem carries_row {γ : IntMat} (m : γ 1 0 ∈ p.asIdeal) : Carries ((dil p.leg⁻¹)⁻¹ * ofInt γ * dil p.leg⁻¹) (-p.cls) (-p.cls) := by
  have k (a b : IntMat) (i j) (h : a i 0 * b 0 j + a i 1 * b 1 j ∈ p.asIdeal) : (a * b) i j ∈ p.asIdeal :=
    (p.ideal.isPrime.mem_or_mem (a.mul_entry b i j ▸ h)).resolve_left fun h => p.mu_notMem (Ideal.mem_of_dvd _ (a.carry_dvd b) h)
  have c := conj_heckeMatrix_mem_iff.1 ((conj_mem_iff p (γ := .fricke * (γ * .fricke⁻¹))).2 (mem_keeps.2 (k _ _ _ _ (by simpa using k γ .fricke⁻¹ 1 1 (by simpa)))))
  convert (neg_neg p.cls ▸ carries_fricke (-p.cls)).inv.mul (c.mul (neg_neg p.cls ▸ carries_fricke (-p.cls) : Carries _ (-p.cls) p.cls)) using 1
  have e := dil_mul_fricke p.leg
  rw [← dil_inv] at e
  rw [eq_mul_inv_of_mul_eq e]; simp [mul_assoc]

theorem near_row (γ : IntMat) (m : γ 1 0 ∈ p.asIdeal) (l : (w : ℝ) ≤ s)
    (e : (intEmb (γ 1 0) / intEmb p.gen * α + intEmb (γ 1 1)) * α' = intEmb (γ 0 0) * α + intEmb p.gen * intEmb (γ 0 1)) :
    Near 0 (.on (-p.cls) (g * ofInt γ * dil p.leg⁻¹) s w α) (.on (-p.cls) (g * dil p.leg⁻¹) s w α') := by
  have := near_carries (B := g * dil p.leg⁻¹) (α := α) (α' := α') l (carries_row p m) !![γ 0 0, p.gen * γ 0 1; γ 1 0 / p.gen, γ 1 1] γ.leg⁻¹.root.1 (fun i j => ?_)
    (by simpa [intEmb] using e)
  · simpa [mul_assoc] using this
  have v : p.leg⁻¹.val.1 = toArch (p.gen : Fld)⁻¹ := left_inv_eq_right_inv (a := toArch p.gen) (congrArg Prod.fst (p.val_leg ▸ p.leg.val_inv_mul))
    (by simp [← map_mul, -map_inv₀])
  rw [conj_dil]
  fin_cases i <;> fin_cases j <;> simp [ofInt_apply, v, div_eq_mul_inv] <;> ring

end RankTwoForms.Points

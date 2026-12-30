import Gln.GaussianModel.SteinbergForms.FactorTheorem.Rotation.PartialLinearOperators
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Ideal

namespace SteinbergForms.Rotation
open SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergForms.Lam Filter Function

noncomputable section
variable [SteinbergRankThree.Datum] {m n : ℕ} {P V ι Λ : Type} [Leaf P] [CommRing Λ] [Algebra Cl Λ] [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] {𝕜₀ 𝕜 : Coef}
  {A B : (P → Cl) → P → Cl}

def taylorHom (z : P) : Reg P →ₐ[Cl] MvPowerSeries (Var P) Cl where
  toFun f := taylor z f.1
  map_one' := (taylor_const ..).trans (map_one _)
  map_zero' := (taylor_const ..).trans (map_zero _)
  map_mul' f g := let ⟨_, a, b⟩ := (Eventually.and f.2 g.2).exists; a.taylor_mul b _
  map_add' f g := let ⟨_, a, b⟩ := (Eventually.and f.2 g.2).exists; a.taylor_add b _
  commutes' _ := taylor_const ..

theorem exists_series {τ : Type} (z : P) (x : Var P → MvPowerSeries τ Cl) (h : ∀ v, (x v).constantCoeff = coord z v) : ∃ φ : Reg P →ₐ[Cl] _, ∀ v, φ (co v) = x v :=
  exists_hom x fun q w => by
    have e (q : MvPolynomial _ Cl) : (q.aeval x).constantCoeff = q.eval (coord z) := by
      induction q using MvPolynomial.induction_on <;> simp [*, MvPowerSeries.algebraMap_apply]
    rw [MvPowerSeries.isUnit_iff_constantCoeff, e]; exact (wall_ne_zero w z).isUnit

theorem sub_mem_of_co {φ ψ : Reg P →ₐ[Cl] Λ} {I : Ideal Λ} (h : ∀ v, φ (co v) - ψ (co v) ∈ I) (f) : φ f - ψ f ∈ I :=
  Ideal.Quotient.eq.1 (DFunLike.congr_fun (hom_ext (φ := (Ideal.Quotient.mkₐ Cl I).comp φ) (ψ := (Ideal.Quotient.mkₐ Cl I).comp ψ) fun v => Ideal.Quotient.eq.2 (h v)) f)

theorem exists_kernel (I : Ideal Λ) : ∃ (Q : Type) (_ : CommRing Q) (_ : Algebra Cl Q) (π : Λ →ₐ[Cl] Q), RingHom.ker π = I :=
  ⟨Λ ⧸ I, inferInstance, inferInstance, Ideal.Quotient.mkₐ Cl I, I.mk_ker⟩

def OperatorRelatesPoints (φ ψ : Reg P →ₐ[Cl] Λ) (A : (P → Cl) → P → Cl) : Prop := ∀ f : Reg P, ∃ g : Reg P, g.1 = A f ∧ φ g = ψ f

theorem OperatorRelatesPoints.comp {φ ψ χ : Reg P →ₐ[Cl] Λ} (a : OperatorRelatesPoints φ ψ A) (b : OperatorRelatesPoints ψ χ B) : OperatorRelatesPoints φ χ fun f => A (B f) := fun f =>
  let ⟨g, x, y⟩ := b f; (a g).imp fun _ h => ⟨h.1.trans (congrArg A x), h.2.trans y⟩

theorem isLinear_onFactors (h : ∀ 𝕜 ≥ 𝕜₀, IsLinear 𝕜 A) (l : 𝕜₀ ≤ 𝕜) : IsLinear 𝕜 (onFactors (P := fun _ : ι => P) fun _ => A) := by
  unfold onFactors
  induction (Finset.univ : Finset ι).toList with
  | nil => exact .id
  | cons a _ k => exact (isLinear_onFactor (P := fun _ => P) (a := a) h l).comp k

def fromFactor (a : ι) : Reg P →ₐ[Cl] Reg (ι → P) := (isFn_apply (𝕜 := ⊥) (A := fun _ => P) a).isReg.pull

theorem ties_onFactors_of_isLinear {φ ψ : Reg (ι → P) →ₐ[Cl] Λ} (h : ∀ 𝕜 ≥ 𝕜₀, IsLinear 𝕜 A) (t : ∀ a, OperatorRelatesPoints (φ.comp (fromFactor a)) (ψ.comp (fromFactor a)) A) :
    OperatorRelatesPoints φ ψ (onFactors (P := fun _ : ι => P) fun _ => A) := by
  rintro ⟨f, r⟩
  obtain ⟨𝕜, k, l⟩ := (Eventually.and r (eventually_ge_atTop 𝕜₀)).exists
  have lin := isLinear_onFactors (ι := ι) h l
  refine outer_induction (p := fun f => ∀ r : f ∈ Reg (ι → P), ∃ g : Reg _, g.1 = onFactors (fun _ => A) f ∧ φ g = ψ ⟨f, r⟩) k
    (fun c mem f k r => ?_) (fun f g a b x y _ => ?_) r
  · choose g e q using fun a => t a ⟨f a, (k a).isReg⟩
    refine ⟨c • ∏ a, fromFactor a (g a), ?_, ?_⟩
    · rw [lin.smul mem (isFn_outer fun a => (k a).mono bot_le), onFactors_outer (fun _ => h) k]; ext; simp [fromFactor, outer, e]
    rw [show (⟨_, r⟩ : Reg _) = c • ∏ a, fromFactor a ⟨f a, (k a).isReg⟩ by ext; simp [fromFactor, outer]]
    simp only [map_smul, map_prod]; exact congrArg _ (Finset.prod_congr rfl fun a _ => q a)
  obtain ⟨⟨f', e, x⟩, g', e', y⟩ := And.intro (x a.isReg) (y b.isReg)
  exact ⟨f' + g', (congrArg₂ _ e e').trans (lin.add a b).symm, by rw [map_add, x, y, ← map_add]; rfl⟩

variable {φ ψ : Reg (V → Fin 2 → Hs m) →ₐ[Cl] Λ} {a : V} {j : Fin 2} {I : Ideal Λ}

def entry (a : V) (j : Fin 2) (v : Fin m) : Reg (V → Fin 2 → Hs m) := co (Sigma.mk a ⟨j, v⟩)

@[simp] theorem entry_apply (v : Fin m) (z) : (entry a j v).1 z = coord (z a j) v := rfl

theorem ties_poly_of_nilpotent {b : _ → Hs m} (r : IsReg b) (e : ∀ z y, b ((slot a j).set z y) = b z) (nil : I ^ n = ⊥) (h : ∀ v, φ (entry a j v) - φ (r.pull (co v)) ∈ I) :
    OperatorRelatesPoints φ φ ((slot a j).poly n b) := fun f => by
  obtain ⟨𝕜, k, l⟩ := (Eventually.and r f.2).exists
  have cur : IsFn 𝕜 (curry : (V × Fin 2 → Hs m) → _) := isFn_pi fun _ => isFn_pi fun _ => isFn_apply _
  have unc : IsFn 𝕜 (uncurry : (V → Fin 2 → Hs m) → _) := isFn_pi fun e => (isFn_apply e.2).comp (isFn_apply e.1)
  have G : IsGraph (P := fun _ => Hs m) 𝕜 (a, j) fun z => b (curry z) := ⟨k.comp cur, fun z y => by rw [curry_update]; exact e _ y⟩
  let ρ : Fn 𝕜 (V × Fin 2 → Hs m) →+* Reg (V → Fin 2 → Hs m) :=
    ⟨⟨⟨fun g => ⟨_, ((mem_Fn.1 g.2).comp unc).isReg⟩, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩
  refine ⟨ρ (G.tay n ⟨_, mem_Fn.2 (l.comp cur)⟩), funext fun z => ?_, ?_⟩
  · change taylorPoly _ _ _ _ = _; simp only [curry_update]; rfl
  have le : G.ideal ≤ I.comap (φ.toRingHom.comp ρ) := Ideal.span_le.2 (Set.range_subset_iff.2 fun v => (congrArg (· ∈ I) (map_sub φ ..)).mpr (h v))
  have := Ideal.le_comap_pow _ n (Ideal.pow_right_mono le n (G.sub_tay_mem n ⟨_, mem_Fn.2 (l.comp cur)⟩))
  rw [nil, Ideal.mem_comap, map_sub, Ideal.mem_bot, sub_eq_zero] at this
  exact this.symm

theorem ties_shear_of_nilpotent {c : Fin 2 → Hs m} (u : Fin m → Reg (V → Fin 2 → Hs m)) (nil : I ^ n = ⊥) (h : ∀ v, ψ (entry a j v) - algebraMap _ _ (coord (c j) v) ∈ I)
    (e : ∀ b s v, ψ (entry b s v) = φ (entry b s v) + if b = a ∧ s = j then φ (u v) else 0) : OperatorRelatesPoints φ ψ (shear c a j n fun z v => (u v).1 z) := fun f => by
  let p (d) : Reg _ := ⟨part c a j d f, (Eventually.and f.2 (Coef.eventually_has (c j))).mono fun _ h => isFn_part h.1 h.2 d⟩
  have r : IsReg fun z => (slot a j).set z (c j) :=
    (Coef.eventually_has (c j)).mono fun _ h => ((slot a j).isFn_set.mono bot_le).comp (f := fun z => (z, c j)) (isFn_id.prodMk (isFn_point h))
  have same : φ.comp r.pull = ψ.comp r.pull := hom_ext fun ⟨b, s, v⟩ => by
    change φ (r.pull (entry b s v)) = ψ (r.pull (entry b s v))
    by_cases q : b = a ∧ s = j
    · rw [show r.pull (entry b s v) = algebraMap _ _ (coord (c j) v) by ext; simp [slot_set, q], φ.commutes, ψ.commutes]
    · rw [show r.pull (entry b s v) = entry b s v by ext; by_cases x : b = a <;> simp_all [slot_set], e, ite_eq_right q, add_zero]
  replace same (d) : φ (p d) = ψ (p d) := (show r.pull (p d) = p d from Subtype.ext (funext fun _ => part_set ..)) ▸ DFunLike.congr_fun same (p d)
  obtain ⟨g, x, y⟩ := ties_poly_of_nilpotent (φ := ψ) (a := a) (j := j) (isReg_const (c j)) (fun _ _ => rfl) nil (fun v => by simpa only [← ψ.commutes] using! h v) f
  refine ⟨∑ d ∈ low m n, p d * ∏ v, (entry a j v - algebraMap _ _ (coord (c j) v) + u v) ^ d v, by ext; simp [shear, mix, p, centredCoordinate], ?_⟩
  rw [← y, show g = ∑ d ∈ low m n, p d * ∏ v, (entry a j v - algebraMap _ _ (coord (c j) v)) ^ d v by ext; simp [x, poly_eq_mix, mix, p, centredCoordinate]]
  simp [same, e, add_sub_right_comm]

end
end SteinbergForms.Rotation

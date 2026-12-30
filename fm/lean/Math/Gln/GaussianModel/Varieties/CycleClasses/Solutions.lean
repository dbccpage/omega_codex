import Gln.GaussianModel.Varieties.CycleClasses.GradedSubspaces
import Gln.GaussianModel.Varieties.Germ.Basic

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GaussianVarieties.Class
open GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Function CategoryTheory TensorProduct
open Omega (rows)

variable {R α β : Type} [OpField R] [Algebra Qbar R] {X : Variety Qbar} {S : Blocks} [e : Embedded X S] [Fintype α] [Fintype β] (u : S.ι → ℕ) {W V : Problem S R α}

def sols (W : Problem S R α) : Submodule R (α → R ⊗[Qbar] S.Ring) :=
  ⨅ c ∈ W, ((((c.1.ideal u).map S.reduce).restrictScalars Qbar).baseChange R).comap (∑ a, LinearMap.mulRight R (c.2 a ⊗ₜ 1) ∘ₗ .proj a)

theorem mem_sols {x} : x ∈ sols u W ↔ ∀ c ∈ W, ∑ a, x a * c.2 a ⊗ₜ 1 ∈ (((c.1.ideal u).map S.reduce).restrictScalars Qbar).baseChange R := by simp [sols, -Prod.forall]

theorem stable_sols (W : Problem S R α) : Stable (sols u W) := fun f v h => (mem_sols u).2 fun c m => by
  have k {B : Type} [CommRing B] [Algebra Qbar B] (I : Ideal B) (f : B) (v : α → R ⊗[Qbar] B) : ∑ a, v a * c.2 a ⊗ₜ 1 ∈ (I.restrictScalars Qbar).baseChange R →
      ∑ a, v a * 1 ⊗ₜ f * c.2 a ⊗ₜ 1 ∈ (I.restrictScalars Qbar).baseChange R := fun ⟨z, k⟩ => by
    rw [show ∑ a, v a * 1 ⊗ₜ f * c.2 a ⊗ₜ 1 = (∑ a, v a * c.2 a ⊗ₜ 1) * 1 ⊗ₜ f by simp [Finset.sum_mul, mul_assoc], ← k]
    refine z.inductionOn (fun r a => ?_) fun _ _ a b => by rw [map_add, add_mul]; exact add_mem a b
    exact ⟨(r * 1) ⊗ₜ ⟨_, Ideal.mul_mem_right f I a.2⟩, by simp⟩
  exact k _ f v ((mem_sols u).1 h c m)

theorem finite_sol (h : W.Finite) (g) : Module.Finite R (W.sol u g) := by
  induction W, h using Set.Finite.induction_on with
  | empty => rw [Problem.sol_empty]; exact .equiv (piEquiv _).symm
  | @insert c W _ _ ih =>
    let I := ((c.1.ideal u).map S.reduce).restrictScalars Qbar
    let f : Problem.sol W u g →ₗ[R] R ⊗[Qbar] (S.Ring ⧸ I) := I.mkQ.baseChange R ∘ₗ (∑ a, LinearMap.mulRight R (c.2 a ⊗ₜ 1) ∘ₗ .proj a) ∘ₗ (Problem.sol W u g).subtype
    have k (z) : I.mkQ.baseChange R z = 0 ↔ z ∈ I.baseChange R := lTensor_exact R (LinearMap.exact_subtype_mkQ I) I.mkQ_surjective z
    rw [show Problem.sol (insert c W) u g = f.ker.map (Problem.sol W u g).subtype from Submodule.ext fun x => by
      simp only [f, ← LinearMap.comp_assoc, LinearMap.ker_comp, Submodule.map_comap_subtype]
      simp [Problem.mem_sol, k, -map_sum, -Prod.forall, I]; tauto]
    infer_instance

variable (X) in
theorem exists_rep (W : Problem S R α) : ∃ M : X.Rep R, Spaced M ∧ (W.Finite → ∃ ι, Realises M (sols u W) ι) := by
  have k {W : Problem S R α} (h : W.Finite) := ((stable_sols u W).exists_realises X).imp fun _ r => And.intro (r.choose_spec.spaced (finite_sol u h)) r
  by_cases h : W.Finite
  exacts [(k h).imp fun _ => .imp_right fun r _ => r, (k Set.finite_empty).imp fun _ => .imp_right fun _ f => (h f).elim]

variable (X) in
@[irreducible] def rep (W : Problem S R α) : X.Rep R := (exists_rep X u W).choose

instance : Spaced (rep X u W) := by rw [rep]; exact (exists_rep X u W).choose_spec.1

variable (X) in
theorem realises_rep (h : W.Finite) : ∃ ι, Realises (rep X u W) (sols u W) ι := by rw [rep]; exact (exists_rep X u W).choose_spec.2 h

theorem zsmul_unit (j : ℤ) : j • (e.axes u).deg = e.degree fun k => ⌈(j : ℝ) * u k⌉ :=
  (map_zsmul e.degree ..).symm.trans (congrArg _ (funext fun k => mod_cast (Int.ceil_intCast (R := ℝ) (j * u k)).symm))

theorem dim_rep (h : W.Finite) (j : ℤ) : dim (rep X u W) (j • (e.axes u).deg) = W.size (fun _ => j) u := by
  rw [zsmul_unit]; exact (realises_rep X u h).choose_spec.dim _

theorem defect_rep (h : W.Finite) (g) : defect (rep X u W) (e.axes u).form (e.degree g) = W.homology u g := by
  have : Problem.koszul S R α u = Jets.kos fun j => (LinearMap.mulRight R (1 ⊗ₜ S.reduce (S.axes Qbar u j))).compLeft α := LinearMap.ext fun x => funext₂ fun U a => by
    simp only [Problem.koszul_apply, Koszul.coef, map_sum, tmul_sum, Finset.mul_sum, Jets.kos_apply, Finset.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => (Finset.sum_eq_single_of_mem (U.erase j) (by simp) fun T _ n => by simp [n.symm]).trans ?_
    simp only [ite_true, map_zsmul, tmul_smul, mul_smul_comm]; rfl
  rw [Problem.homology, this]
  exact (realises_rep X u h).choose_spec.defect u g

variable (X) in
theorem exists_injective (h : W.Finite) (l : V ⊆ W) : ∃ f : rep X u W ⟶ rep X u V, Injective f.hom := by
  obtain ⟨ι, r⟩ := realises_rep X u h
  obtain ⟨ι', r'⟩ := realises_rep X u (h.subset l)
  exact (r.exists_hom r' .id (fun _ _ _ => rfl) fun _ _ m => Problem.sol_anti l m).imp fun f k a b q => r.inj ((k a).symm.trans ((congrArg ι' q).trans (k b)))

variable (X) in
theorem exists_exact (pos : ∀ k, 0 < u k) {W' : Problem S R β} (h : W.Finite) (h' : W'.Finite) (G : Matrix α β R) :
    ∃ v : rep X u (W ∪ W'.comap G) ⟶ rep X u W', Seq (rep X u (W ∪ .ker G)) (rep X u (W ∪ W'.comap G)) (Rep.image v) := by
  classical
  obtain ⟨ι₁, r₁⟩ := realises_rep X u (W := W ∪ .ker G) (h.union (Set.finite_range _))
  obtain ⟨ι₂, r₂⟩ := realises_rep X u (W := W ∪ W'.comap G) (h.union (h'.image _))
  obtain ⟨ι₃, r₃⟩ := realises_rep X u h'
  let φ : (α → R ⊗[Qbar] S.Ring) →ₗ[R] β → R ⊗[Qbar] S.Ring := .pi fun b => ∑ a, LinearMap.mulRight R (G a b ⊗ₜ 1) ∘ₗ .proj a
  have hφ (x b) : φ x b = ∑ a, x a * G a b ⊗ₜ 1 := by simp [φ]
  have a (x) : x ∈ sols u (W ∪ .ker G) ↔ x ∈ sols u W ∧ φ x = 0 := by
    have : ((((Blocks.Mark.zero (S := S)).ideal u).map S.reduce).restrictScalars Qbar).baseChange R = ⊥ := Blocks.mark_zero pos
    simp only [mem_sols, Set.mem_union, or_imp, forall_and, Problem.ker, Set.forall_mem_range, this, Submodule.mem_bot, funext_iff, hφ, Pi.zero_apply]
  have b (x) : x ∈ sols u (W ∪ W'.comap G) ↔ x ∈ sols u W ∧ φ x ∈ sols u W' := by
    have k (c : β → R) : ∑ b, φ x b * c b ⊗ₜ 1 = ∑ a, x a * G.mulVec c a ⊗ₜ 1 := by
      simp only [hφ, Finset.sum_mul, Matrix.mulVec, dotProduct, sum_tmul, Finset.mul_sum]; rw [Finset.sum_comm]; simp [mul_assoc]
    simp only [mem_sols, Set.mem_union, or_imp, forall_and, Problem.comap, Set.forall_mem_image, k]; rfl
  obtain ⟨i, hi⟩ := r₁.exists_hom r₂ .id (fun _ _ _ => rfl) fun _ x m => ⟨m.1, (b x).2 (((a x).1 m.2).imp_right (Set.mem_of_eq_of_mem · (sols u W').zero_mem))⟩
  obtain ⟨v, hv⟩ := r₂.exists_hom r₃ φ (by simp [hφ, Finset.sum_mul, mul_assoc]) fun _ x m =>
    ⟨fun k _ => hφ x k ▸ Submodule.sum_mem _ fun a _ => Blocks.mul_mem_baseChange _ (m.1 a trivial), ((b x).1 m.2).2⟩
  refine ⟨v, i, Rep.toImage v, fun a b q => r₁.inj ((hi a).symm.trans ((congrArg ι₂ q).trans (hi b))), fun m => Subtype.ext_iff.trans ⟨fun z => ?_, ?_⟩,
    v.hom.surjective_rangeRestrict⟩
  · rw [← DirectSum.sum_support_decompose (rep X u _).deg m]
    refine i.hom.range.sum_mem (e.degree.surjective.forall.2 fun g _ => ?_)
    have l := (r₂.level g).le ⟨_, Mod.proj_mem _ _ m, rfl⟩
    obtain ⟨n, -, k⟩ := (r₁.level g).ge ⟨l.1, (a _).2 ⟨((b _).1 l.2).1, by rw [← hv, ← Mod.proj_hom v.mod, show v.mod.hom m = 0 from z, map_zero, map_zero]⟩⟩
    exact ⟨n, r₂.inj ((hi n).trans k)⟩
  · rintro ⟨n, rfl⟩
    rw [← DirectSum.sum_support_decompose (rep X u _).deg n]
    exact (v.hom ∘ₗ i.hom).ker.sum_mem (e.degree.surjective.forall.2 fun g _ => r₃.inj <|
      (hv _).trans ((congrArg φ (hi _)).trans (((a _).1 ((r₁.level g).le ⟨_, Mod.proj_mem _ _ n, rfl⟩).2).2.trans ι₃.map_zero.symm)))

end GaussianVarieties.Class

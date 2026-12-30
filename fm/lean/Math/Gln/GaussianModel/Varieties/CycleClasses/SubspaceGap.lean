import Gln.GaussianModel.Varieties.CycleClasses.Solutions
import Gln.GaussianModel.Varieties.CycleClasses.Family
import Gln.GaussianModel.Varieties.Relation.Lifts

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GaussianVarieties.Class
open Filter GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Function CategoryTheory TensorProduct
open Omega (rows Sub)

variable {R κ κ' : Type} [OpField R] [Algebra Qbar R] {X : Variety Qbar} {S : Blocks} [e : Embedded X S] [Fintype κ] [Fintype κ']

theorem solutions_eq (n θ) (W : Problem S R κ) : Omega.solutions n θ W = sols (S.units n) (W.map θ) :=
  Submodule.ext fun _ => by rw [Omega.mem_solutions, mem_sols, Problem.map, Set.forall_mem_image]; rfl

namespace Realises
variable {M M' : X.Rep R} {V : Submodule R (κ → R ⊗[Qbar] S.Ring)} {V' : Submodule R (κ' → R ⊗[Qbar] S.Ring)}

theorem pow {V : Sub S R} {ι} (r : Realises M V.val ι) (N : ℕ) : ∃ ι, Realises (.pi fun _ : Fin N => M) (V.pow N).val ι := by
  let _ := Variety.Rep.instModuleCarrier (.pi fun _ : Fin N => M)
  refine ⟨⟨⟨fun m x => ι (m x.2) x.1, fun a b => funext fun x => congrFun (ι.map_add (a _) (b _)) _⟩, fun c m => funext fun x => congrFun (ι.map_smul c (m _)) _⟩,
    fun _ _ h => funext fun j => r.inj (funext fun k => congrFun h (k, j)), fun f m x => r.smul f (m _) _, fun g => le_antisymm ?_ fun z h => ?_⟩
  · rintro _ ⟨m, h, rfl⟩
    have k (j) := (r.level g).le ⟨m j, Mod.mem_pi.1 h j, rfl⟩
    exact ⟨fun x _ => (k x.2).1 x.1 trivial, (Submodule.mem_iInf _).2 fun j => (k j).2⟩
  · choose m a b using fun j => (r.level g).ge (show (z ⟨·, j⟩) ∈ _ from ⟨fun _ _ => h.1 _ trivial, (Submodule.mem_iInf _).1 h.2 j⟩)
    exact ⟨m, Mod.mem_pi.2 a, funext fun x => congrFun (b x.2) x.1⟩

theorem exists_sum {ι ι'} (r : Realises M V ι) (r' : Realises M' V' ι') [Spaced M] [Spaced M'] (φ : (κ → R ⊗[Qbar] S.Ring) →ₗ[R] κ' → R ⊗[Qbar] S.Ring)
    (c : ∀ f v k, φ (v · * 1 ⊗ₜ f) k = φ v k * 1 ⊗ₜ f) {d} (h : ∀ g, ∀ v ∈ rows S R κ g, φ v ∈ rows S R κ' (g + d)) :
    ∃ (N : X.Rep R) (_ : Spaced N) (u : M ⟶ N) (v : M'.twist (e.degree d) ⟶ N), (Injective φ → Injective u.hom) ∧ Injective v.hom ∧ ∀ g,
      linearMapRealRank (u.part (e.degree g)) = rdim R ((rows S R κ g ⊓ V).map φ) ∧ Class.dim N (e.degree g) = rdim R ↥((rows S R κ g ⊓ V).map φ ⊔ rows S R κ' (g + d) ⊓ V') := by
  obtain ⟨Q, j, q, -⟩ := exists_realises_top R κ' X
  have := q.spaced fun g => by rw [inf_top_eq]; exact .equiv (piEquiv _).symm
  obtain ⟨u, hu⟩ := r.exists_hom_twist q φ c fun g v m => ⟨h g v m.1, trivial⟩
  obtain ⟨v, hv⟩ := r'.exists_hom q .id (fun _ _ _ => rfl) fun _ _ m => ⟨m.1, trivial⟩
  obtain ⟨N, _, i, u', v', inj, a, b, onto⟩ : ∃ (N : X.Rep R) (_ : Spaced N) (i : N ⟶ Q.twist (e.degree d)) (u' : M ⟶ N) (v' : M'.twist (e.degree d) ⟶ N), Injective i.hom ∧
      (∀ m, i (u' m) = u m) ∧ (∀ m, i (v' m) = v m) ∧ ∀ g, ∀ n ∈ N.deg g, ∃ m ∈ M.deg g, ∃ m' ∈ M'.deg (g + e.degree d), u' m + v' m' = n := by
    let w := Rep.copair u (Rep.twistMap v _)
    refine ⟨Rep.image w, inferInstance, Rep.fromImage w, Rep.inl .. ≫ Rep.toImage w, Rep.inr .. ≫ Rep.toImage w, Subtype.val_injective,
      fun _ => add_eq_left.2 v.hom.map_zero, fun _ => add_eq_right.2 u.hom.map_zero, fun g n h => ?_⟩
    obtain ⟨m, k⟩ := Rep.part_surjective (u := Rep.toImage w) w.hom.surjective_rangeRestrict g ⟨n, h⟩
    exact ⟨_, m.2.1, _, m.2.2, ((Rep.toImage w).hom.map_add ..).symm.trans ((congrArg _ (Prod.fst_add_snd m.1)).trans congr(($k).val))⟩
  let J : N →ₗ[R] _ := j ∘ₗ i.lin
  have J1 : Injective J := q.inj.comp inj
  replace a (m) : J (u' m) = φ (ι m) := (congrArg j (a m)).trans (hu m)
  replace b (m) : J (v' m) = ι' m := (congrArg j (b m)).trans (hv m)
  refine ⟨N, ‹_›, u', v', fun k _ _ h => r.inj (k (by rw [← a, ← a]; exact congrArg J h)), fun _ _ h => r'.inj (by rw [← b, ← b]; exact congrArg J h), fun g => ⟨?_, ?_⟩⟩
  · rw [← rdim_map_level_eq_lrank, realModuleDim_congr (Submodule.equivMapOfInjective J J1 _), ← r.level, ← Submodule.map_comp, ← Submodule.map_comp, show J ∘ₗ u'.lin = φ ∘ₗ ι from LinearMap.ext a]
  refine realModuleDim_congr ((levelPart N _).symm ≪≫ₗ Submodule.equivMapOfInjective J J1 _ ≪≫ₗ .ofEq _ _ ?_)
  rw [← r.level, ← r'.level, map_add, ← Submodule.map_comp]
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun n h => ?_) (sup_le (Submodule.map_le_iff_le_comap.2 fun m h => ⟨_, u'.mod.map_mem h, a m⟩)
    (Submodule.map_le_iff_le_comap.2 fun m h => ⟨_, v'.mod.map_mem (g := e.degree g) h, b m⟩))
  obtain ⟨m, h, m', h', rfl⟩ := onto _ n h
  rw [Submodule.mem_comap, map_add, a, b]
  exact Submodule.add_mem_sup ⟨m, ‹_›, rfl⟩ ⟨m', h', rfl⟩

end Realises

theorem near_of_gap {I : Type*} {o : Order I} {u : I → S.ι → ℕ} {M M' : Family X R I} {V V' : I → Sub S R} (r : ∀ i, ∃ ι, Realises (M i) (V i).val ι)
    (r' : ∀ i, ∃ ι, Realises (M' i) (V' i).val ι) (c : ∀ i, Matrix (V i).ι (V' i).ι R)
    (h : ∀ᶠ j : ℤ in atTop, o fun i => (V i).gap (V' i) (c i) fun k => ⌈(j : ℝ) * u i k⌉) : Family.Near o (fun i => e.axes (u i)) M M' := by
  choose ι r using r
  choose ι' r' using r'
  have hφ (i v k) : (S.marked R 1).mat (c i) v k = ∑ a, v a * c i a k ⊗ₜ 1 := by simp
  have mem (i g v) (m : v ∈ rows S R _ g) : (S.marked R 1).mat (c i) v ∈ rows S R _ g := fun k _ =>
    hφ i v k ▸ Submodule.sum_mem _ fun a _ => Blocks.mul_mem_baseChange _ (m a trivial)
  choose N _ f g _ inj eq using fun i => (r i).exists_sum (r' i) ((S.marked R 1).mat (c i))
    (fun _ _ _ => by rw [hφ, hφ, Finset.sum_mul]; simp only [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]) (d := 0) (by simpa only [add_zero] using mem i)
  have key (i d) : dim (Rep.ker (f i)) (e.degree d) + dim (Rep.coker (f i)) (e.degree d) + dim (Rep.coker (g i)) (e.degree d) = (V i).gap (V' i) (c i) d := by
    have := Module.Finite.equiv ((r i).part d)
    have := Module.Finite.equiv ((r' i).part d)
    have := realModuleDim_sup_add_inf ((rows S R _ d ⊓ (V i).val).map ((S.marked R 1).mat (c i))) (rows S R _ d ⊓ (V' i).val)
    rw [← inf_assoc, (inf_eq_left (a := Submodule.map ((S.marked R 1).mat (c i)) (rows S R _ d ⊓ (V i).val))).2 fun _ ⟨v, m, e⟩ => e ▸ mem i d v m.1] at this
    rw [dim_ker, dim_coker, dim_coker, linearMapRealRank_of_injective (Rep.part_injective (inj i) _), ← dim, dim_twist, (eq i d).1, (eq i d).2, ← map_add, add_zero, (r i).dim, (r' i).dim, Sub.gap]
    linarith
  have le (i d) := And.intro (key i d) (And.intro (dim_nonneg (Rep.ker (f i)) (e.degree d)) (And.intro (dim_nonneg (Rep.coker (f i)) (e.degree d))
    (dim_nonneg (Rep.coker (g i)) (e.degree d))))
  refine .trans (B := ⟨N⟩) (.of f ?_ ?_) (.trans (B := ⟨fun i => (M' i).twist (e.degree 0)⟩) (.symm (.of g
    (Family.small_of_zero fun i d => by rw [dim_ker, linearMapRealRank_of_injective (Rep.part_injective (inj i) d), dim, sub_self]) ?_))
    (.of_bijective (fun i => ⟨⟨.id, fun m => (congrArg (M' i).deg (by simp)).le (m : _ ∈ (M' i).deg (_ + e.degree 0))⟩, fun _ _ => rfl⟩) fun _ => bijective_id)) <;>
    exact h.mono fun j h => o.le h fun i => by rw [zsmul_unit]; linarith [le i fun k => ⌈(j : ℝ) * u i k⌉]

end GaussianVarieties.Class

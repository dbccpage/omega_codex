import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup.BlockTriangular

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField IsDedekindDomain Filter Topology
open scoped Pointwise Matrix

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}
  {a b g u κ : G k n} {S S' : Set (Option (Place k))} {v : Place k} {ψ : AddChar (Adele k) Circle}

open Grp

instance : LocallyCompactSpace (G k n) :=
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) (Adele k)) := inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → Adele k))
  Units.isClosedEmbedding_embedProduct.locallyCompactSpace

instance instSecondCountableTopologyG : SecondCountableTopology (G k n) :=
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) (Adele k)) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → Adele k))
  have := (MulOpposite.opHomeomorph (M := Matrix (Fin n) (Fin n) (Adele k))).symm.secondCountableTopology
  Units.isEmbedding_embedProduct.secondCountableTopology

instance : Countable (global k n) :=
  have := countable_field k
  have : Countable (Matrix (Fin n) (Fin n) k) := inferInstanceAs (Countable (Fin n → Fin n → k))
  have : Countable (GL (Fin n) k) := Units.val_injective.countable
  (MonoidHom.rangeRestrict_surjective _).countable

@[fun_prop] theorem continuous_entry (i j) : Continuous fun g : G k n => g i j := Units.continuous_val.matrix_elem i j

theorem continuous_G_iff {X : Type*} [TopologicalSpace X] {f : X → G k n} :
    Continuous f ↔ (∀ i j, Continuous fun x => f x i j) ∧ ∀ i j, Continuous fun x => (f x)⁻¹ i j :=
  ⟨fun h => ⟨fun i j => (continuous_entry i j).comp h, fun i j => (continuous_entry i j).comp h.inv⟩,
    fun h => Units.continuous_iff.2 ⟨continuous_matrix h.1, continuous_matrix h.2⟩⟩

theorem continuous_generic (h : Continuous ψ) : Continuous (generic ψ : G k n → ℂ) := by
  unfold generic
  exact continuous_subtype_val.comp (h.comp (by fun_prop))

@[fun_prop] theorem continuous_infPart : Continuous (infPart : G k n → _) := Continuous.units_map _ (continuous_id.matrix_map continuous_fst)

@[fun_prop] theorem continuous_locPart (v) : Continuous (locPart v : G k n → _) :=
  Continuous.units_map _ (continuous_id.matrix_map (continuous_compAt v))

@[fun_prop] theorem continuous_atInfinity : Continuous (atInfinity : _ → G k n) :=
  Continuous.units_map _ (continuous_matrix fun i j => (continuous_id.matrix_elem i j).prodMk continuous_const)

@[fun_prop] theorem continuous_part (S) : Continuous (part S : G k n → _) :=
  Continuous.units_map _ (continuous_const.add ((continuous_id.sub continuous_const).const_smul (idem S)))

@[fun_prop] theorem continuous_torus : Continuous (torus : _ → G k n) :=
  Units.continuous_iff.2 ⟨Continuous.matrix_diagonal (continuous_pi fun i => Units.continuous_val.comp (continuous_apply i)),
    Continuous.matrix_diagonal (continuous_pi fun i => Units.continuous_coe_inv.comp (continuous_apply i))⟩

@[fun_prop] theorem continuous_transp : Continuous (transp : _ → G k n) :=
  Units.continuous_iff.2 ⟨Units.continuous_val.matrix_transpose, Units.continuous_coe_inv.matrix_transpose⟩

@[fun_prop] theorem continuous_invTranspose : Continuous (invTranspose₃ : _ → G k n) := continuous_transp.comp continuous_inv

@[fun_prop] theorem continuous_elem {i j : Fin n} (h : i ≠ j) : Continuous (elem h : _ → G k n) := by
  have : Continuous fun x => (elem h x : G k n).1 := continuous_matrix fun i' j' => by
    simp only [coe_elem, Matrix.add_apply, Matrix.single_apply]
    split_ifs <;> fun_prop
  exact Units.continuous_iff.2 ⟨this, this.comp continuous_neg⟩

@[fun_prop] theorem continuous_block (e : r + s = n) {X : Type*} [TopologicalSpace X] {h : X → G k r}
    {x : X → Matrix (Fin s) (Fin r) (Adele k)} {g : X → G k s} (hh : Continuous h) (hx : Continuous x) (hg : Continuous g) :
    Continuous fun t => block e (h t) (x t) (g t) := by
  have key {h : X → G k r} {x : X → Matrix (Fin s) (Fin r) (Adele k)} {g : X → G k s} (hh : Continuous h) (hx : Continuous x)
      (hg : Continuous g) : Continuous fun t => (block e (h t) (x t) (g t)).1 :=
    ((Units.continuous_val.comp hh).matrix_fromBlocks continuous_const hx (Units.continuous_val.comp hg)).matrix_reindex _ _
  refine Units.continuous_iff.2 ⟨key hh hx hg, ?_⟩
  simp only [block_inv]
  exact key hh.inv (((Units.continuous_coe_inv.comp hg).matrix_mul hx).matrix_mul (Units.continuous_coe_inv.comp hh)).neg hg.inv

@[fun_prop] theorem continuous_shear (e : r + (m + 1) = n) : Continuous (shear e : _ → G k n) :=
  continuous_block e continuous_const (continuous_id.finSnoc (A := fun _ => Fin r → Adele k) continuous_const) continuous_const

@[fun_prop] theorem continuous_frame (e : r + (m + 1) = n) {X : Type*} [TopologicalSpace X] {h : X → G k r}
    {z : X → Fin r → Adele k} {g : X → G k (m + 1)} (hh : Continuous h) (hz : Continuous z) (hg : Continuous g) :
    Continuous fun t => frame e (h t) (z t) (g t) :=
  continuous_block e hh (continuous_const.finSnoc (A := fun _ => Fin r → Adele k) hz) hg

@[fun_prop] theorem continuous_absDet : Continuous (absDet : G k n → ℝ) := by
  have h : Continuous (Matrix.GeneralLinearGroup.det : G k n → _) := Units.continuous_iff.2
    ⟨Units.continuous_val.matrix_det, Units.continuous_coe_inv.matrix_det⟩
  refine (continuous_ideleNorm.comp h).congr fun g => ?_
  simp only [Function.comp_apply, ideleNorm, absDet, Matrix.GeneralLinearGroup.val_det_apply]

theorem Grp.isClosed_entries {C : Fin n → Fin n → Set (Adele k)} (h : ∀ i j, IsClosed (C i j)) :
    IsClosed {g : G k n | ∀ i j, g i j ∈ C i j} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => (h i j).preimage (continuous_entry i j)

theorem Grp.isClosed_pattern (P : Fin n → Fin n → Prop) : IsClosed {g : G k n | ∀ i j, P i j → g i j = (1 : G k n) i j} :=
  isClosed_entries (C := fun i j => {x | P i j → x = (1 : G k n) i j}) fun i j => by by_cases h : P i j <;> simp [h]

theorem isClosed_Uni : IsClosed (Uni k n : Set (G k n)) := isClosed_pattern _
theorem isClosed_Rad : IsClosed (Rad k n r : Set (G k n)) := isClosed_pattern _
theorem isClosed_Corner : IsClosed (Corner k n : Set (G k n)) := isClosed_pattern _

theorem isClosed_At (S) : IsClosed (SubgroupAtPlaces k n S : Set (G k n)) := by
  rw [show (SubgroupAtPlaces k n S : Set (G k n)) = {g | part S g = g} from Set.ext fun _ => mem_At_iff_part]
  exact isClosed_eq (continuous_part S) continuous_id

theorem isClosed_real [IsImaginaryQuadratic k] : IsClosed (real k n : Set (G k n)) := by
  rw [show (real k n : Set (G k n)) = {g : G k n | ∀ i j, g i j ∈ realAdeles k} from Set.ext fun _ => mem_real_iff]
  exact isClosed_entries fun _ _ => isClosed_realAdeles

theorem Grp.isCompact_matrix {C : Set (Adele k)} (h : IsCompact C) :
    IsCompact {x : Matrix (Fin n) (Fin n) (Adele k) | ∀ i j, x i j ∈ C} :=
  isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => h

theorem Grp.isCompact_units {C C' : Set (Matrix (Fin n) (Fin n) (Adele k))} (h : IsCompact C) (h' : IsCompact C') :
    IsCompact {g : G k n | g.1 ∈ C ∧ g⁻¹.1 ∈ C'} :=
  Units.isClosedEmbedding_embedProduct.isCompact_preimage (h.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.2 h'))

theorem isCompact_of_entries {C : Set (Adele k)} (h : IsCompact C) :
    IsCompact {g : G k n | (∀ i j, g i j ∈ C) ∧ ∀ i j, g⁻¹ i j ∈ C} :=
  isCompact_units (Grp.isCompact_matrix h) (Grp.isCompact_matrix h)

theorem Grp.isClosed_hasOrder (v : Place k) (l : ℕ) : IsClosed {g : G k n | HasOrder g v l} :=
  (isClosed_entries fun _ _ => (isClopen_divides v 0).1).inter ((isClopen_val_eq v _).1.preimage Units.continuous_val.matrix_det)

theorem isCompact_maximalCompact₃ : IsCompact (Kmax k n : Set (G k n)) := by
  refine (isCompact_of_entries (isCompact_box 1)).of_isClosed_subset (IsClosed.and ?_ ?_) fun g h =>
    ⟨fun i j => ⟨isInt_of_mem_maximalCompact h i j, norm_le_of_mem_maximalCompact h i j⟩,
      fun i j => ⟨isInt_of_mem_maximalCompact (inv_mem h) i j, norm_le_of_mem_maximalCompact (inv_mem h) i j⟩⟩
  · exact isClosed_unitary.preimage (Units.continuous_val.comp continuous_infPart)
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_hasOrder v 0

theorem isOpen_principalCongruenceAdelic {q} (hq : q ≠ 0) : IsOpen {g : G k n | part {none}ᶜ g ∈ PrincipalCongruenceAdelic k n q} := by
  have o : IsOpen {g : G k n | ∀ i j, IsMul q (((part {none}ᶜ g).1 - 1) i j)} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => (isClopen_isMul hq).2.preimage
      (((continuous_entry i j).comp (continuous_part _)).sub continuous_const)
  convert o.inter o.inv
  refine Set.ext fun g => ⟨fun h => ⟨h.2.2, ((PrincipalCongruenceAdelic k n q).inv_mem h).2.2⟩, fun h => mem_principalCongruenceAdelic_of (mem_At_finite_iff.1 (part_mem_At _ _)) h.1 h.2⟩

theorem finite_global_inter [IsImaginaryQuadratic k] {C : Set (G k n)} (h : IsCompact C) : (↑(global k n) ∩ C).Finite := by
  refine ((Set.Finite.pi' fun i => Set.Finite.pi' fun j => (finite_principal_preimage (h.image (continuous_entry i j))).image
    (principal k)).preimage (f := fun (g : G k n) i j => g i j) fun _ _ _ _ e => Units.ext e).subset fun g hg i j => ?_
  obtain ⟨x, e⟩ := mem_global_iff.1 hg.1 i j
  exact ⟨x, ⟨g, hg.2, e.symm⟩, e⟩

instance [IsImaginaryQuadratic k] : DiscreteTopology (global k n) := by
  obtain ⟨C, hC, h⟩ := exists_compact_mem_nhds (1 : G k n)
  exact discreteTopology_of_isOpen_singleton_one (isOpen_singleton_of_finite_mem_nhds _
    (continuous_subtype_val.continuousAt.preimage_mem_nhds h)
    (((finite_global_inter hC).preimage Subtype.val_injective.injOn).subset fun g hg => ⟨g.2, hg⟩))

theorem isClosed_global [IsImaginaryQuadratic k] : IsClosed (global k n : Set (G k n)) := Subgroup.isClosed_of_discreteTopology

namespace Grp

theorem exists_Uni (x : Fin n → Fin n → Adele k) (h : ∀ i j, j ≤ i → x i j = (1 : G k n) i j) :
    ∃ u ∈ Uni k n, ∀ i j, u i j = x i j := by
  refine ⟨.mk'' (.of x) ?_, h, fun _ _ => rfl⟩
  rw [Matrix.det_of_isUpperTriangular (M := .of x) fun i j l => (h i j l.le).trans (Matrix.one_apply_ne (ne_of_gt l))]
  simp [h _ _ le_rfl]

theorem isCompact_Uni {C : Set (Adele k)} (h : IsCompact C) : IsCompact {u : G k n | u ∈ Uni k n ∧ ∀ i j, i < j → u i j ∈ C} := by
  have c := isCompact_matrix (n := n) ((h.insert 0).insert 1)
  refine (isCompact_units c (c.image continuous_id.matrix_adjugate)).of_isClosed_subset (isClosed_Uni.inter
    (isClosed_entries (C := fun i j => {x | i < j → x ∈ C}) fun i j => by by_cases l : i < j <;> simp [l, h.isClosed])) fun u hu => ?_
  have (i j : Fin n) : u i j ∈ insert 1 (insert 0 C) := by
    obtain l | l := lt_or_ge i j
    · simp [hu.2 i j l]
    · rw [hu.1 i j l]; by_cases e : i = j <;> simp [e]
  exact ⟨this, u.1, this, by rw [coe_inv, det_of_mem_Uni (inv_mem hu.1), one_smul]; rfl⟩

theorem exists_reduce {R Γ : Subring (Adele k)} (le : Γ ≤ R) {C : Set (Adele k)} (h : ∀ x ∈ R, ∃ γ ∈ Γ, x - γ ∈ C)
    (hu : u ∈ Uni k n) (hR : ∀ i j, u i j ∈ R) : ∃ γ ∈ Uni k n, (∀ i j, γ i j ∈ Γ) ∧ ∀ i j, i < j → (γ * u) i j ∈ C := by
  have row (i : Fin n) (m : ℕ) : ∃ c : Fin n → Adele k, (∀ j, c j ∈ Γ) ∧ (∀ j ≤ i, c j = (1 : G k n) i j) ∧
      ∀ j, i < j → j.1 < m → (c ᵥ* u.1) j ∈ C := by
    induction m with
    | zero => exact ⟨_, one_entry_mem Γ i, fun _ _ => rfl, by simp⟩
    | succ m ih =>
      obtain ⟨c, h1, h2, h3⟩ := ih
      by_cases hm : m < n ∧ i.1 < m
      swap; · exact ⟨c, h1, h2, fun j l l' => h3 j l (by omega)⟩
      obtain ⟨m, rfl⟩ : ∃ j : Fin n, j.1 = m := ⟨⟨m, hm.1⟩, rfl⟩
      obtain ⟨γ, hγ, hC⟩ := h ((c ᵥ* u.1) m) (mul_entry_mem (x := .of fun _ : Unit => c) (fun _ j => le (h1 j)) hR () m)
      refine ⟨c - Pi.single m γ, fun j => sub_mem (h1 j) (by by_cases e : j = m <;> simp [e, hγ]),
        fun j l => by simp [h2 j l, show j ≠ m by omega], fun j l l' => ?_⟩
      obtain rfl | lt : j = m ∨ j < m := by omega
      · simpa [Matrix.sub_vecMul, (mem_Uni.1 hu).2] using hC
      · simpa [Matrix.sub_vecMul, (mem_Uni.1 hu).1 lt] using h3 j l lt
  choose c h1 h2 h3 using (row · n)
  obtain ⟨γ, hγ, e⟩ := exists_Uni c h2
  exact ⟨γ, hγ, fun i j => e i j ▸ h1 i j, fun i j l => by
    simp only [Units.val_mul, Matrix.mul_apply, e]; exact h3 i j l j.2⟩

variable (k) in
theorem exists_cocompact [IsImaginaryQuadratic k] : ∃ C : Set (Adele k), IsCompact C ∧ ∀ x, ∃ γ ∈ (principal k).range, x - γ ∈ C := by
  obtain ⟨R, -, h⟩ := exists_covering_radius k
  refine ⟨_, isCompact_box R, fun x => ?_⟩
  obtain ⟨a, h1, h2⟩ := h 1 one_ne_zero x
  exact ⟨_, ⟨a, rfl⟩, h1.isInt, by simpa using h2⟩

end Grp

theorem exists_compact_Uni [IsImaginaryQuadratic k] : ∃ C ⊆ (Uni k n : Set (G k n)), IsCompact C ∧
    ∀ u ∈ Uni k n, ∃ γ ∈ global k n ⊓ Uni k n, γ * u ∈ C := by
  obtain ⟨C, hC, h⟩ := exists_cocompact k
  refine ⟨_, fun _ h => h.1, isCompact_Uni hC, fun u hu => ?_⟩
  obtain ⟨γ, h1, h2, h3⟩ := exists_reduce le_top (fun x _ => h x) hu fun _ _ => trivial
  exact ⟨γ, ⟨mem_global_iff.2 h2, h1⟩, mul_mem h1 hu, h3⟩

theorem exists_compact_Rad [IsImaginaryQuadratic k] (r) : ∃ C ⊆ (Rad k n r : Set (G k n)), IsCompact C ∧
    ∀ u ∈ Rad k n r, ∃ γ ∈ global k n ⊓ Rad k n r, γ * u ∈ C := by
  obtain ⟨C, hC, h⟩ := exists_cocompact k
  choose f h1 h2 using h
  refine ⟨_, Set.inter_subset_right, (isCompact_Uni (hC.insert 0)).inter_right isClosed_Rad, fun u hu => ?_⟩
  obtain ⟨γ, -, e⟩ := exists_Uni (fun i j : Fin n => if i < r ∧ r ≤ j then -f (u i j) else (1 : G k n) i j)
    fun i j l => ite_eq_right (by omega)
  have hγ : γ ∈ Rad k n r := fun i j l => (e i j).trans (ite_eq_right l)
  refine ⟨γ, ⟨mem_global_iff.2 fun i j => ?_, hγ⟩, ⟨Rad_le_Uni (mul_mem hγ hu), fun i j l => ?_⟩, mul_mem hγ hu⟩
  · rw [e]; split_ifs; exacts [neg_mem (h1 _), one_entry_mem (principal k).range i j]
  · by_cases c : i < r ∧ r ≤ j
    · rw [coe_mul_of_mem_Rad hγ hu, Matrix.sub_apply, Matrix.add_apply, e, ite_eq_left c, Matrix.one_apply_ne l.ne, sub_zero, neg_add_eq_sub]
      exact .inr (h2 _)
    · exact .inl ((mul_mem hγ hu i j c).trans (Matrix.one_apply_ne l.ne))

theorem exists_compact_real_Uni [IsImaginaryQuadratic k] : ∃ C ⊆ ((real k n ⊓ Uni k n : Subgroup _) : Set (G k n)), IsCompact C ∧
    ∀ u ∈ real k n ⊓ Uni k n, ∃ γ ∈ global k n ⊓ (real k n ⊓ Uni k n), γ * u ∈ C := by
  refine ⟨_, fun _ h => ⟨h.2, h.1.1⟩, (isCompact_Uni (isCompact_box 1)).inter_right isClosed_real, fun u hu => ?_⟩
  obtain ⟨γ, h1, h2, h3⟩ := exists_reduce (Γ := ((principal k).comp (Rat.castHom k)).range) (C := {x | IsInt x ∧ ‖x.1‖ ≤ 1})
    (by rintro _ ⟨a, rfl⟩; exact ratCast_mem_realAdeles a) (fun x hx => by
      obtain ⟨a, ⟨h1, h2⟩, -⟩ := existsUnique_rat hx
      refine ⟨_, ⟨a, rfl⟩, h1, (Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
      simpa [(mem_realAdeles_iff.1 hx).1, abs_of_nonneg h2.1] using h2.2.le) hu.2 (real_entry hu.1)
  have := mem_global_real_iff.2 h2
  exact ⟨γ, ⟨this.1, this.2, h1⟩, ⟨mul_mem h1 hu.2, h3⟩, mul_mem this.2 hu.1⟩

end AutomorphicGLn.Family

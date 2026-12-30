import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.HardSubspaceWidth.CostFunction
import Gln.GaussianModel.RankTwo.Multipliers.IdealMultipliers.SectionQuotient

noncomputable section
namespace RankTwoForms.Hybrid.Narrow
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Lin.Sub Hulls
open Anchored (apply_mem_pow)
open RankTwoForms.Label (exists_isSection rawHull_preimage_pow)

variable {Ω : Lin} [Tensor Ω] {K F : SubField Ω} {Z Z' N A : Ω.Sub Unit}

structure IsRatio (K F : SubField Ω) (R : Set Site) (Z Z' N A : Ω.Sub Unit) (φ : (Op Ω)ˣ) : Prop where
  field : F φ.1.graph
  cost (c : Cost K F) {I I' B : Ω.Sub Unit} : K I → K I' → On Rᶜ I → On Rᶜ I' → On Rᶜ B → letI Y := (Z ⊓ I ⊔ Z' ⊓ I') ⊓ (A ⊔ B)
    F Y → exc N A * c (I.prod I' ⊓ (φ.1.graph ⊔ Lin.Sub.prod ⊥ B)) ≤ c Y
  hull {M B : Ω.Sub Unit} {Λ} : K M → On Rᶜ M → On Rᶜ B → 0 ≤ Λ → exc N A * rawHull K Λ (M.pow _) (B.pow _ ⊔ φ.1.graph) ≤ rawHull K Λ (N ⊓ M) (A ⊔ B)

theorem exists_isRatio [Complete Ω] (r : K.Rich) (le : K ≤ F) (swaps : K.Swaps F) (w : (sys N A).Over K F) (z : K Z) (z' : K Z') (l : Z ≤ N) (l' : Z' ≤ N)
    (g : N ≤ Z ⊔ A) (g' : N ≤ Z' ⊔ A) : ∃ φ, ∀ᶠ R in Site.large, IsRatio K F R Z Z' N A φ := by
  obtain ⟨n, a, pos⟩ := Sys.over_sys.1 w
  obtain ⟨T, t, oN, oA, oZ, oZ'⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and ((eventually_on Z).and (eventually_on Z'))))
  obtain ⟨m, big⟩ := exists_nat_gt (exc N A)⁻¹
  have m0 : (0 : ℝ) < m := (inv_pos.2 pos).trans big
  obtain ⟨Q, q, oQ, rQ⟩ := r.ample.exists_rk t (t := (exc N A)⁻¹ / m) (by positivity) ((div_le_one m0).2 big.le)
  have one : exc N A * (m * rk Q) = 1 := by rw [rQ]; field_simp
  have sec {Z} (z : K Z) (l : Z ≤ N) (g : N ≤ Z ⊔ A) (o : On T Z) :=
    exists_isSection (κ := Fin m × Unit) r (Class.inf _ z q) (Nullstellensatz.Constants.le_baseConstants_of_swaps swaps a) (inf_le_inf_right Q l)
      (by grw [g, Indep.sup_inf (by sites) (by sites), inf_le_left (a := A)]) (by simp [excess_inf_eq_mul_rk₂ oN oA oQ]; linarith)
  obtain ⟨σ, c, s⟩ := sec z l g oZ
  obtain ⟨σ', c', s'⟩ := sec z' l' g' oZ'
  obtain ⟨φ, e⟩ := s.exists_ratio s'
  have ct : K.HasMap (σ.copair (-σ')) := c.copair c'.neg
  use φ
  filter_upwards [Site.eventually_subset t, eventually_on Q, eventually_on σ.graph, eventually_on σ'.graph] with R sT oR o o'
  have ot : (On R).HasMap (σ.copair (-σ')) := Class.HasMap.copair o (Class.HasMap.neg o')
  have into {I I' : Ω.Sub Unit} (i : On Rᶜ I) (i' : On Rᶜ I') : I.prod I' ≤ (σ.copair (-σ')).preimage (((Z ⊓ I ⊔ Z' ⊓ I') ⊓ Q).pow _) := by
    intro v h
    have x := mem_pow.1 (apply_mem_pow (f := σ) (x := fun i => v (.inl i)) (On.indep_compl o i) (mem_pow.2 fun _ => (mem_prod.1 h).1))
    have x' := mem_pow.1 (apply_mem_pow (f := σ') (x := fun i => v (.inr i)) (On.indep_compl o' i') (mem_pow.2 fun _ => (mem_prod.1 h).2))
    rw [Lin.Map.mem_preimage, Lin.Map.copair_apply, Lin.Map.neg_apply]
    exact add_mem (mem_pow.2 fun j => ⟨le_sup_left (a := Z ⊓ I) ⟨(mem_pow.1 (s.mem _) j).1, x j⟩, (mem_pow.1 (s.mem _) j).2⟩)
      (neg_mem (mem_pow.2 fun j => ⟨le_sup_right (b := Z' ⊓ I') ⟨(mem_pow.1 (s'.mem _) j).1, x' j⟩, (mem_pow.1 (s'.mem _) j).2⟩))
  generalize σ.copair (-σ') = τ at *
  have all {M : Ω.Sub Unit} (i : On Rᶜ M) : M.pow _ ≤ τ.preimage ((N ⊓ M ⊓ Q).pow _) := fun v h =>
    Lin.Map.mem_preimage.2 <| mem_pow.2 fun j => inf_le_inf_right Q (sup_le (inf_le_inf_right M l) (inf_le_inf_right M l'))
      (mem_pow.1 (Lin.Map.mem_preimage.1 (into i i (mem_prod.2 ⟨mem_pow.1 h (.inl ()), mem_pow.1 h (.inr ())⟩))) j)
  have back {B : Ω.Sub Unit} (b : On Rᶜ B) : τ.preimage ((A ⊔ B).pow _) = φ.1.graph ⊔ B.pow _ := by
    rw [Lin.Sub.pow_sup, Anchored.preimage_sup_pow (On.indep_compl ot b) (by sites), e]
  have oQ' : On (R \ T) Q := On.inter oR oQ
  have d : Disjoint (R \ T) T := Set.disjoint_sdiff_left
  have d' : Disjoint (R \ T) Rᶜ := disjoint_compl_right.mono_left Set.sdiff_subset
  refine ⟨e ▸ Class.HasMap.preimage (le ct) (Class.pow _ a), fun c I I' B i i' oI oI' oB y => ?_, fun {M B Λ} cM oM oB p => ?_⟩
  · have : φ.1.graph ⊔ Lin.Sub.prod ⊥ B = φ.1.graph ⊔ B.pow _ := by
      refine le_antisymm (sup_le_sup_left (fun v h => ?_) _) (sup_le le_sup_left fun v h => ?_)
      · exact mem_pow.2 (Sum.forall.2 ⟨fun _ => bot_le (a := B) (mem_prod.1 h).1, fun _ => (mem_prod.1 h).2⟩)
      let f : Ω.Map Unit Unit := ⟨fun x _ => φ.1 (x ()), φ.1.graph, by simp [funext_iff, Unique.forall_iff]⟩
      have : f.graph = φ.1.graph := rel_ext fun x y => by rw [Lin.Map.rel_graph, Op.rel_graph]; exact ⟨(congrFun · ()), fun h => funext fun _ => h⟩
      have b := mem_pow.1 (apply_mem_pow (f := f) (On.indep_compl (this ▸ e ▸ ot.preimage (by sites)) oB) (mem_pow.2 fun _ => mem_pow.1 h (.inl ()))) ()
      exact mem_sup.2 ⟨_, (Op.rel_graph (v := fun _ => v (.inl ())) (w := fun _ => _)).2 rfl, Sum.elim 0 (_ - _),
        mem_prod.2 ⟨zero_mem _, sub_mem (mem_pow.1 h (.inr ())) b⟩, by ext (_ | _); exacts [add_zero _, add_sub_cancel ..]⟩
    rw [this, ← back oB]
    have : NeZero m := ⟨mod_cast m0.ne'⟩
    grw [c.preimage_pow ct (Class.prod _ i i') (inf_right_comm _ _ Q ▸ Class.inf _ y (le q)) (into oI oI')]
    rw [inf_right_comm, ← Cut.pow_unit Q, c.inf_pow y q (On.indep (S := (R \ T)ᶜ) (by sites) oQ' disjoint_compl_left)]
    simp [← mul_assoc (m : ℝ), ← mul_assoc (exc N A), (mul_assoc ..).trans one]
  · rw [sup_comm, ← back oB]
    grw [rawHull_preimage_pow ct p (by simpa using m0) (all oM), unnormalisedHull_inf_const (S := (R \ T)ᶜ) r p (Class.inf _ n cM) q (by sites) (by sites) (by simpa)]
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_unique, mul_one]
    exact le_of_eq (by linear_combination rawHull K Λ (N ⊓ M) (A ⊔ B) * one)

end RankTwoForms.Hybrid.Narrow

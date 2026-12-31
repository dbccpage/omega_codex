import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Flatness

noncomputable section
namespace SteinbergRankThree.Lam
open GaussianFoundations Maass RankTwoForms Half Bundles Filter MeasureTheory MulOpposite

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H P₁ Γ₁ H₁ P₂ Γ₂ H₂ I I₁ I₂ α : Type}
  [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]
  [Leaf P₁] [TopologicalSpace H₁] [MeasureSpace H₁] [Group Γ₁] [MulAction Γ₁ P₁] [MulAction Γ₁ H₁]
  [Leaf P₂] [TopologicalSpace H₂] [MeasureSpace H₂] [Group Γ₂] [MulAction Γ₂ P₂] [MulAction Γ₂ H₂]
  {e : Factors P Γ H P₁ Γ₁ H₁ P₂ Γ₂ H₂} {L : Label K P Γ H} {L₁ : Label K P₁ Γ₁ H₁} {L₂ : Label K P₂ Γ₂ H₂}
  [IsLamination P Γ H] [IsLamination P₁ Γ₁ H₁] [IsLamination P₂ Γ₂ H₂] {S T : Set Site} {Φ : L.End} {Φ₁ : L₁.End} {Φ₂ : L₂.End}
  {N N' : Submodule (UnitBallSubring₆ K) L.Fun} {N₁ N₁' : Submodule (UnitBallSubring₆ K) L₁.Fun} {N₂ N₂' : Submodule (UnitBallSubring₆ K) L₂.Fun} {g : Equiv.Perm Site}

theorem _root_.SteinbergRankThree.Bundles.Symbol.commute_left (s : Symbol K T) {u : Bop K} (o : u.On Sᶜ) (l : L.allSites ⊆ S) (k : g '' T ⊆ S)
    (d : Disjoint (g '' T) L.allSites) (y) : Commute (L.left u) (s.act L.toJets g y) := .sum_right _ _ _ fun c _ => by
  have p := (s.on_coeff c).perm g
  have a := Cuts.Avoids.off (L := L.toCuts) ⟨_, o, disjoint_compl_left.mono_right l⟩
  have b := Cuts.Avoids.off (L := L.toCuts) ⟨_, p, d⟩
  exact .mul_right (by rw [commute_iff_eq, ← a.left_mul b, ← b.left_mul a, (o.commute p (disjoint_compl_left.mono_right k)).eq]) (a.commute_fine y (s.fn c))

theorem _root_.SteinbergRankThree.Bundles.Symbol.isOff (s : Symbol K T) (l : Disjoint L.allSites S) (k : Disjoint (g '' T) S) (d : Disjoint (g '' T) L.allSites)
    {y} (f : IsFn ⊥ y) {t : L.Fun} (o : IsOff S t) : IsOff S (s.act L.toJets g y t) := fun z => by
  simp only [Symbol.act, LinearMap.sum_apply, Jets.coe_sum, Finset.sum_apply]
  refine .sum fun c _ => ?_
  have p := (s.on_coeff c).perm g
  obtain ⟨_, m, n⟩ := (s.gaussian c).near (σ := σ) f
  rw [Module.End.mul_apply, (Cuts.Avoids.off (L := L.toCuts) ⟨_, p, d⟩).left_apply, Jets.fineMul, Jets.times_eq m n]
  exact (p.mono k.subset_compl_right).mul ((Cuts.IsOwn.app m.isOper).sites l.subset_compl_right o z)

namespace IsProduct

variable (h : IsProduct e L L₁ L₂)

theorem slice_symbol (s : Symbol K T) (d : Disjoint (g '' T) L.allSites) {y} (f : IsFn ⊥ y) (w r) :
    h.slice w (s.act L.toJets g (fun z => y (e.leaf.fst z)) r) = s.act L₁.toJets g y (h.slice w r) := by
  simp only [Symbol.act, LinearMap.sum_apply, map_sum, Module.End.mul_apply, Jets.fineMul]
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨_, m, n⟩ := (s.gaussian c).near (σ := σ) f
  rw [h.slice_left (((s.on_coeff c).perm g).mono d.subset_compl_right), Jets.times_eq m n, Jets.times_eq (m.comp e.leaf.isFn_fst) (n.comp e.leaf.isFn_fst), h.slice_mul m]

variable (S N N₁ N₂) in
structure IsTensor : Prop where
  acts : ActsOff K L₁.Fun S
  subset : L₁.allSites ⊆ S
  stable : StableOff S N₁
  off : OffLat S (N₂.map L₂.family)
  eq : N.map h.slices = tensorOff S (N₂.map L₂.family) N₁

private def tensSum {n} (v : Fin n → L₂.Fun) : (Fin n → L₁.Fun) →ₗ[UnitBallSubring₆ K] L.Fun := ∑ k, (h.tens (v k)).restrictScalars _ ∘ₗ .proj k

namespace IsTensor

variable {h} (t : h.IsTensor S N N₁ N₂)
include t

private theorem isOff {v : L₂.Fun} (o : IsOff S v) : IsOff L₁.allSites v := fun z => (o z).mono (Set.compl_subset_compl.2 t.subset)

private theorem slices_sum {n} {v : Fin n → L₂.Fun} (o : ∀ k, IsOff S (v k)) : h.slices ∘ₗ h.tensSum v = colMapOn L₁.Fun fun k => ⇑(v k) :=
  LinearMap.ext fun _ => funext fun _ => by simp [tensSum, colMapOn, h.slice_tens (t.isOff (o _)), LeftOps.left]

omit t in
private theorem family_comb {n} (v : Fin n → L₂.Fun) : L₂.family ∘ₗ comb K v = colMap fun k => ⇑(v k) :=
  LinearMap.ext fun c => (apply_comb L₂.family v c).trans (by simp [comb_apply])

private theorem of_gens {n} {v : Fin n → L₂.Fun} {Q} (o : ∀ k, IsOff S (v k)) (q : OffLat S Q) :
    h.IsTensor S ((tensorOff S Q N₁).map (h.tensSum v)) N₁ (Q.map (comb K v)) := by
  have x := t.acts.extends (N := Q) o
  refine ⟨t.acts, t.subset, t.stable, ?_, ?_⟩ <;> simp only [← Submodule.map_comp, family_comb, t.slices_sum o]
  exacts [q.map fun v m o => (x v m o).1, (t.acts.tensor_map t.stable q.genOff x).symm]

private theorem exists_gens : ∃ (n : ℕ) (v : Fin n → L₂.Fun) (Q : _), (∀ k, IsOff S (v k)) ∧ OffLat S Q ∧ N₂ = Q.map (comb K v) ∧
    N = (tensorOff S Q N₁).map (h.tensSum v) := by
  obtain ⟨n, u, o, r⟩ := t.off
  have (k : Fin n) : ∃ v, L₂.family v = u k := let ⟨v, _, e⟩ := r.le (mulPower_mem_openLat one_pos k)
    ⟨op (Bop.power K 1)⁻¹.1 • v, by rw [integral_linear_map_smul_operator, e, mulPower_apply, ← mul_smul, ← op_mul, Units.mul_inv, op_one, one_smul]⟩
  choose v f using this
  obtain rfl := funext f
  have q := offLat_openLat (K := K) (S := S) (v := fun k : Fin n => Pi.single k 1) fun k m => by rw [Pi.single_apply]; split <;> simp
  have : N₂ = (openLat K fun k : Fin n => Pi.single k 1).map (comb K v) :=
    Submodule.map_injective_of_injective (f := L₂.family) DFunLike.coe_injective (by simp [← r, map_openLat, comb_apply, Pi.single_apply, apply_ite op])
  exact ⟨n, v, _, o, q, this, Submodule.map_injective_of_injective h.slices_injective (by rw [t.eq, (t.of_gens o q).eq, ← this])⟩

theorem second (c : ∀ y r, h.symm.slice y (Φ r) = Φ₂ (h.symm.slice y r)) (k : ∀ v : L₂.Fun, IsOff S v → IsOff S (Φ₂ v)) :
    h.IsTensor S (N.map (Φ.restrictScalars _)) N₁ (N₂.map (Φ₂.restrictScalars _)) ∧
      h.IsTensor S (N ⊓ LinearMap.ker (Φ.restrictScalars _)) N₁ (N₂ ⊓ LinearMap.ker (Φ₂.restrictScalars _)) := by
  obtain ⟨n, v, Q, o, q, rfl, rfl⟩ := t.exists_gens
  have p i := k _ (o i)
  have a : Φ₂.restrictScalars _ ∘ₗ comb K v = comb K fun i => Φ₂ (v i) := LinearMap.ext (apply_comb (Φ₂.restrictScalars (UnitBallSubring₆ K)) v)
  have b : Φ.restrictScalars _ ∘ₗ h.tensSum v = h.tensSum fun i => Φ₂ (v i) := LinearMap.ext fun _ => h.symm.slices_injective <| funext fun _ => by
    simp [tensSum, c, h.symm_slice_tens (t.isOff (o _)), h.symm_slice_tens (t.isOff (p _))]
  simp only [← Submodule.map_comp, Submodule.map_inf_eq_map_inf_comap, ← LinearMap.ker_comp, a, b]
  refine ⟨t.of_gens p q, ?_⟩
  have x := t.acts.extends (N := Q) p
  rw [← LinearMap.ker_comp_of_ker_eq_bot (h.tensSum _) (LinearMap.ker_eq_bot.2 h.slices_injective), t.slices_sum p, ← t.acts.tensor_inf_ker x,
    ← LinearMap.ker_comp_of_ker_eq_bot (comb K fun i => Φ₂ (v i)) (g := L₂.family) (LinearMap.ker_eq_bot.2 DFunLike.coe_injective), family_comb]
  exact t.of_gens o (q.inf_ker t.acts.countable fun v m o => (x v m o).1)

theorem first (c : ∀ w r, h.slice w (Φ r) = Φ₁ (h.slice w r)) (k : ∀ u : Bop K, u.On Sᶜ → Commute (L₁.left u) Φ₁) :
    h.IsTensor S (N.map (Φ.restrictScalars _)) (N₁.map (Φ₁.restrictScalars _)) N₂ ∧
      h.IsTensor S (N ⊓ LinearMap.ker (Φ.restrictScalars _)) (N₁ ⊓ LinearMap.ker (Φ₁.restrictScalars _)) N₂ := by
  have a : h.slices ∘ₗ Φ.restrictScalars _ = (Φ₁.restrictScalars _).compLeft _ ∘ₗ h.slices := LinearMap.ext fun r => funext (c · r)
  have b u o m (_ : m ∈ N₁) : Φ₁.restrictScalars (UnitBallSubring₆ K) (LeftOps.left u m) = LeftOps.left u (Φ₁.restrictScalars (UnitBallSubring₆ K) m) := congr($((k u o).eq) m).symm
  refine ⟨⟨t.acts, t.subset, fun u o l _ ⟨m, n, e⟩ => ⟨_, t.stable u o l m n, e ▸ b u o m n⟩, t.off, ?_⟩, t.acts, t.subset,
    fun u o l m n => ⟨t.stable u o l m n.1, (b u o m n.1).trans ((congrArg _ n.2).trans (map_zero _))⟩, t.off, ?_⟩
  · rw [tensorOff_map_right b, ← t.eq, ← Submodule.map_comp, a, Submodule.map_comp]
  · rw [t.acts.tensor_inf_ker_right t.acts t.stable b, ← t.eq, Submodule.map_inf_eq_map_inf_comap, ← LinearMap.ker_comp, ← a,
      LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 h.slices_injective)]

theorem congr (a : N₁ = N₁') (b : N₂ = N₂') : h.IsTensor S N N₁' N₂' := a ▸ b ▸ t

theorem sup_first (u : h.IsTensor S N' N₁' N₂) : h.IsTensor S (N ⊔ N') (N₁ ⊔ N₁') N₂ :=
  ⟨t.acts, t.subset, fun a o l _ k => by
    obtain ⟨x, m, y, n, rfl⟩ := Submodule.mem_sup.1 k
    rw [map_add]; exact Submodule.add_mem_sup (t.stable a o l x m) (u.stable a o l y n), t.off, by rw [Submodule.map_sup, t.eq, u.eq, tensorOff_sup_right]⟩

theorem sup_second (u : h.IsTensor S N' N₁ N₂') : h.IsTensor S (N ⊔ N') N₁ (N₂ ⊔ N₂') := by
  refine ⟨t.acts, t.subset, t.stable, ?_, ?_⟩ <;> simp only [Submodule.map_sup, t.off.sup u.off, t.eq, u.eq, t.acts.tensor_sup t.stable t.off.genOff u.off.genOff]

end IsTensor
end IsProduct

variable [TatePeriod] {τ : Twist K} {X : τ.Setup L I} {X₁ : τ.Setup L₁ I₁} {X₂ : τ.Setup L₂ I₂}

structure Factors.Takes (e : Factors P Γ H P₁ Γ₁ H₁ P₂ Γ₂ H₂) (X : τ.Setup L I) (X₁ : τ.Setup L₁ I₁) (u : I₁ → I) : Prop where
  copy (a : I₁) : X.copy (u a) = X₁.copy a
  y (a : I₁) (k : Fin 2) (z : P) : X.y (u a) k z = X₁.y a k (e.leaf.fst z)

theorem Factors.Takes.slice {u} (m : e.Takes X X₁ u) (h : IsProduct e L L₁ L₂) (s : Symbol K τ.sites) (a w r) :
    h.slice w (s.act L.toJets (X.copy (u a)) (fun z k => X.y (u a) k z) r) = s.act L₁.toJets (X₁.copy a) (fun z k => X₁.y a k z) (h.slice w r) := by
  simp only [m.y, ← m.copy]; exact h.slice_symbol s (X.avoid _) (isFn_pi fun k => (X₁.y a k).isFn) w r

theorem IsProduct.IsTensor.twist [Fintype I] [Fintype I₁] [Fintype I₂] {h : IsProduct e L L₁ L₂} (t : h.IsTensor S N N₁ N₂) (r : τ.Regular) (u : I₁ ⊕ I₂ ≃ I)
    (m₁ : e.Takes X X₁ fun a => u (.inl a)) (m₂ : e.symm.Takes X X₂ fun a => u (.inr a)) (l : ∀ a, X₁.copy a '' τ.sites ⊆ S) (d : Disjoint L₂.allSites S)
    (k : ∀ a, Disjoint (X₂.copy a '' τ.sites) S) (c : I →₀ ℕ) : h.IsTensor S (X.twist N c)
      (X₁.twist N₁ (Finsupp.equivFunOnFinite.symm fun a => c (u (.inl a)))) (X₂.twist N₂ (Finsupp.equivFunOnFinite.symm fun a => c (u (.inr a)))) := by
  classical
  have one {N N₁ N₂} (t : h.IsTensor S N N₁ N₂) s a := t.first (m₁.slice h s a) fun _ o => s.commute_left o t.subset (l a) (X₁.avoid a) _
  have two {N N₁ N₂} (t : h.IsTensor S N N₁ N₂) s a :=
    t.second (m₂.slice h.symm s a) fun _ => s.isOff d (k a) (X₂.avoid a) (isFn_pi fun k => (X₂.y a k).isFn)
  induction c using degree_induction with
  | zero =>
    have (F : Finset (I₁ × Fin 2)) (G : Finset (I₂ × Fin 2)) : h.IsTensor S
        (N ⊓ (F.inf fun x => LinearMap.ker ((X.eqn (u (.inl x.1)) x.2).restrictScalars _)) ⊓ G.inf fun x => LinearMap.ker ((X.eqn (u (.inr x.1)) x.2).restrictScalars _))
        (N₁ ⊓ F.inf fun x => LinearMap.ker ((X₁.eqn x.1 x.2).restrictScalars _)) (N₂ ⊓ G.inf fun x => LinearMap.ker ((X₂.eqn x.1 x.2).restrictScalars _)) := by
      induction G using Finset.induction with
      | insert x G _ t => simp only [Finset.inf_insert, inf_comm (LinearMap.ker _), ← inf_assoc]; exact (two t ..).2
      | empty =>
        simp only [Finset.inf_empty, inf_top_eq]
        induction F using Finset.induction with
        | insert x F _ t => simp only [Finset.inf_insert, inf_comm (LinearMap.ker _), ← inf_assoc]; exact (one t ..).2
        | empty => simpa
    have z {I : Type} [Fintype I] : (Finsupp.equivFunOnFinite.symm fun _ : I => 0) = (0 : I →₀ ℕ) := Finsupp.ext fun _ => rfl
    simpa only [Finsupp.zero_apply, z, Twist.Setup.twist_zero, Twist.Setup.solutions, Finset.inf_univ_eq_iInf, iInf_prod, ← u.iInf_comp, iInf_sum, inf_assoc]
      using this .univ .univ
  | succ a c t =>
    have f {α : Type} [CompleteLattice α] (x : Fin 2 → α) : ⨆ b, x b = x 0 ⊔ x 1 := eq_of_forall_ge_iff (by simp)
    rw [X.twist_succ (r X).commute, f]
    obtain ⟨a | a, rfl⟩ := u.surjective a
    · refine ((one t (τ.pencil 0) a).1.sup_first (one t (τ.pencil 1) a).1).congr
        (((X₁.twist_succ (r X₁).commute a).trans (f _)).symm.trans (congrArg _ ?_)) (congrArg _ ?_)
      all_goals ext; simp [Finsupp.single_apply]
    · refine ((two t (τ.pencil 0) a).1.sup_second (two t (τ.pencil 1) a).1).congr
        (congrArg _ ?_) (((X₂.twist_succ (r X₂).commute a).trans (f _)).symm.trans (congrArg _ ?_))
      all_goals ext; simp [Finsupp.single_apply]

end SteinbergRankThree.Lam

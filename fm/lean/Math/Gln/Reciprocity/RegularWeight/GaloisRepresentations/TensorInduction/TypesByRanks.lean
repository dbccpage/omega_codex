import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.TensorWithLattice
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.BlockSums
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.AlignedDiagonalPoints
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.TransportAtP
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.MainTheorems
section

open scoped Matrix
open PadicHodge

namespace SemistableCompatibility
namespace ConjugationStepCharacters
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
open RestrictedTypeWeight PhiModuleTheory.G.PermutationConjugation

theorem inf_open {H H₀ : Subgroup (Γ p)} (h : IsOpen (H : Set (Γ p))) (h₀ : IsOpen (H₀ : Set (Γ p))) :
    IsOpen ((H ⊓ H₀ : Subgroup (Γ p)) : Set (Γ p)) := h.inter h₀

theorem cstep (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {J : Matrix (Fin n) (Fin n) ℤ} {H H₀ : Subgroup (Γ p)} {ρ ρ' : LRep p n}
    (s : SSt H ρ) (t : TyL J H ρ) (i : IsIntegralRepOn H ρ) (ho : IsOpen (H₀ : Set (Γ p))) (Y : GL (Fin n) (Qp p))
    (i' : IsIntegralRepOn H₀ ρ') (e : ∀ g ∈ H₀, ρ' g = Y * ρ g * Y⁻¹) : OrbitConnected J ρ ρ' := by
  have R := localConditions_restrict_subgroup (ρ := ρ) hL (inf_open s.1.1 ho) (inf_le_left : H ⊓ H₀ ≤ H)
  exact .single (.inl ⟨H ⊓ H₀, Y, R.1 s, R.2.2.1 J t, fun g hg => i g hg.1, fun g hg => i' g hg.2,
    fun g hg => e g hg.2⟩)

theorem perm_eq {σ ρ : LRep p n} {g : Γ p} (E : Fin n ≃ Fin n)
    (h : ∀ a b, (σ g).val a b = (ρ g).val (E a) (E b)) : σ g = permGL E * ρ g * (permGL E)⁻¹ := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, permGL_conj]
  ext a b
  rw [h, Matrix.submatrix_apply]

theorem rel_of_perm_basis (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {J : Matrix (Fin n) (Fin n) ℤ} {H H₀ : Subgroup (Γ p)} {ρ σ : LRep p n}
    (s : SSt H ρ) (t : TyL J H ρ) (i : IsIntegralRepOn H ρ) (ho : IsOpen (H₀ : Set (Γ p))) (E : Fin n ≃ Fin n)
    (e : ∀ g ∈ H₀, ∀ a b, (σ g).val a b = (ρ g).val (E a) (E b)) : OrbitConnected J ρ σ :=
  cstep hL (H₀ := H ⊓ H₀) s t i (inf_open s.1.1 ho) (permGL E)
    (fun g hg a b => by rw [e g hg.2]; exact i g hg.1 _ _) fun g hg => perm_eq E (e g hg.2)

theorem exists_type_rel_of_reindex (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hN : T.SemistableRepLaws p) {m m' : ℕ} (hm : m' = m) (E : Fin m' ≃ Fin m)
    {J : Matrix (Fin m) (Fin m) ℤ} {H H₀ : Subgroup (Γ p)} {ρ ρ' : LRep p m} {σ σ' : LRep p m'}
    (s : SSt H ρ) (t : TyL J H ρ) (i : IsIntegralRepOn H ρ) (h : OrbitConnected J ρ ρ') (ho : IsOpen (H₀ : Set (Γ p)))
    (e : ∀ g ∈ H₀, ∀ a b, (σ g).val a b = (ρ g).val (E a) (E b))
    (e' : ∀ g ∈ H₀, ∀ a b, (σ' g).val a b = (ρ' g).val (E a) (E b)) :
    ∃ J' : Matrix (Fin m') (Fin m') ℤ, TyL J' (H ⊓ H₀) σ ∧ OrbitConnected J' σ σ' := by
  subst hm
  obtain ⟨H', -, s', t', i', -⟩ := relWt hL hN s t i h
  refine ⟨J, (res1 hL (permGL E) (inf_open s.1.1 ho) inf_le_left fun g hg => perm_eq E (e g hg.2)).2.2.1 J t, ?_⟩
  exact (RestrictedTypeWeight.symm hL (rel_of_perm_basis hL s t i ho E e)).trans (h.trans (rel_of_perm_basis hL s' t' i' ho E e'))

theorem rk_two (hD : T.WeilDeligneLaws p) (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {J₁ J₂ : Matrix (Fin n) (Fin n) ℤ} {H H' : Subgroup (Γ p)}
    {ρ : LRep p n} (ho : IsOpen ((H ⊓ H' : Subgroup (Γ p)) : Set (Γ p))) (h₁ : TyL J₁ H ρ) (h₂ : TyL J₂ H' ρ)
    (i : ℕ) : rkJ J₁ i = rkJ J₂ i := by
  obtain ⟨r₁, w₁⟩ := (localConditions_restrict_subgroup hL ho inf_le_left).2.2.1 _ h₁
  obtain ⟨r₂, w₂⟩ := (localConditions_restrict_subgroup hL ho inf_le_right).2.2.1 _ h₂
  obtain ⟨Y, hY, -⟩ := hD.uq n _ ρ _ _ _ _ w₁ w₂
  have jr := fun J : Matrix (Fin n) (Fin n) ℤ => ((hD.jordanForm (Qp p) n 0 0 IsNilpotent.zero).2.2 J).2 i
  rw [← jr J₁, ← jr J₂]
  have pw : ∀ k : ℕ, (J₂.map (Int.castRingHom (Qp p))) ^ k * Y.val = Y.val * (J₁.map (Int.castRingHom (Qp p))) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, hY, ← mul_assoc, ih, mul_assoc, ← pow_succ]
  have u : IsUnit Y.val.det := (Matrix.isUnit_iff_isUnit_det _).1 Y.isUnit
  rw [← Matrix.rank_mul_eq_left_of_isUnit_det Y.val ((J₂.map (Int.castRingHom (Qp p))) ^ i) u, pw, Matrix.rank_mul_eq_right_of_isUnit_det _ _ u]

theorem toType (hD : T.WeilDeligneLaws p) (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {Jt J : Matrix (Fin n) (Fin n) ℤ} {H H' : Subgroup (Γ p)}
    {ρ ρ' : LRep p n} (ho : IsOpen ((H ⊓ H' : Subgroup (Γ p)) : Set (Γ p))) (hT : TyL Jt H ρ) (hJ : TyL J H' ρ)
    (h : OrbitConnected J ρ ρ') : OrbitConnected Jt ρ ρ' :=
  relTy hD (AttachedMonodromyNilpotent.isNilpotent_of_monodromyType hD hJ) (rk_two hD hL (by rwa [inf_comm]) hJ hT) h

def Nice (J : Matrix (Fin n) (Fin n) ℤ) (ρ : LRep p n) : Prop := ∃ H : Subgroup (Γ p), SSt H ρ ∧ TyL J H ρ ∧ IsIntegralRepOn H ρ

theorem nice_rel (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hN : T.SemistableRepLaws p) {J : Matrix (Fin n) (Fin n) ℤ} {ρ ρ' : LRep p n}
    (h : Nice J ρ) (r : OrbitConnected J ρ ρ') : Nice J ρ' := by
  obtain ⟨H, s, t, i⟩ := h
  obtain ⟨H', -, s', t', i', -⟩ := relWt hL hN s t i r
  exact ⟨H', s', t', i'⟩

theorem link (hD : T.WeilDeligneLaws p) (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hN : T.SemistableRepLaws p) {Jt J : Matrix (Fin n) (Fin n) ℤ}
    {H' : Subgroup (Γ p)} {ρ ρ' : LRep p n} (h : Nice Jt ρ) (ho : IsOpen (H' : Set (Γ p))) (hJ : TyL J H' ρ)
    (r : OrbitConnected J ρ ρ') : OrbitConnected Jt ρ ρ' ∧ Nice Jt ρ' := by
  obtain ⟨H, s, t, i⟩ := h
  have r' := toType hD hL (inf_open s.1.1 ho) t hJ r
  exact ⟨r', nice_rel hL hN ⟨H, s, t, i⟩ r'⟩

theorem hodgeTateWeights_unique {H : Subgroup (Γ p)} {ρ : LRep p n} {γ : Γ p} {M M' : Multiset ℤ} (h : HasHT H ρ γ M)
    (h' : HasHT H ρ γ M') : M = M' := Multiset.ext' fun i => (h i).trans (h' i).symm

theorem ht_card (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {H : Subgroup (Γ p)} {ρ : LRep p n} {γ : Γ p} {M : Multiset ℤ}
    (hd : DeR H ρ) (h : HasHT H ρ γ M) : M.card = n := by
  obtain ⟨M', c, h'⟩ := (hL.hodgeTateOfDeRham _ _ _ hd).2 γ
  rw [hodgeTateWeights_unique h h', c]

theorem wt_of_crys (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {H : Subgroup (Γ p)} {χ : Γ p → (Qp p)ˣ} (h : Crys H (ch1 χ)) :
    ∃ w : Γ p → ℤ, ∀ γ, HasHT H (ch1 χ) γ {w γ} := by
  have hc := (hL.hodgeTateOfDeRham _ _ _ (hL.cris_dR _ _ _ h)).2
  choose M c hM using hc
  choose w hw using fun γ => Multiset.card_eq_one.1 (c γ)
  exact ⟨w, fun γ => hw γ ▸ hM γ⟩

theorem chr_of (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {m : ℕ} {H : Subgroup (Γ p)} {χ : Fin m → Γ p → (Qp p)ˣ}
    (h : ∀ l, Crys H (ch1 (χ l))) : ∃ a : Γ p → Fin m → ℤ, PhiModuleTheory.P.Chr H χ a := by
  choose w hw using fun l => wt_of_crys hL (h l)
  exact ⟨fun γ l => w l γ, fun l => ⟨h l, hw l⟩⟩

theorem chr_mono (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {m : ℕ} {H H' : Subgroup (Γ p)} {χ : Fin m → Γ p → (Qp p)ˣ}
    {a : Γ p → Fin m → ℤ} (h : PhiModuleTheory.P.Chr H χ a) (ho : IsOpen (H' : Set (Γ p))) (le : H' ≤ H) :
    PhiModuleTheory.P.Chr H' χ a := fun l => by
  have R := localConditions_restrict_subgroup (ρ := ch1 (χ l)) hL ho le
  have c := (h l).1
  refine ⟨(hL.res 1 H H' _ _ 1 1 ho (by simpa using fun g hg => le hg) (by simp)).1 c, fun γ => ?_⟩
  exact ((R.2.2.2 (hL.hodgeTateOfDeRham _ _ _ (hL.cris_dR _ _ _ c))).2 γ _).1 ((h l).2 γ)

theorem chr_mul (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {H : Subgroup (Γ p)} {χ ψ : Γ p → (Qp p)ˣ} {γ : Γ p} {a b : ℤ}
    (c : Crys H (ch1 χ)) (c' : Crys H (ch1 ψ)) :
    Crys H (ch1 fun g => χ g * ψ g) ∧ (HasHT H (ch1 χ) γ {a} → HasHT H (ch1 ψ) γ {b} →
      HasHT H (ch1 fun g => χ g * ψ g) γ {a + b}) := by
  have T := hL.tens 1 1 H (ch1 χ) (ch1 ψ) (ch1 fun g => χ g * ψ g) fun g _ => by
    ext i j
    fin_cases i; fin_cases j
    simp [dgL, Matrix.reindex_apply, Matrix.kroneckerMap_apply]
  refine ⟨T.1 c c', fun h h' => ?_⟩
  have := (T.2.2 (hL.hodgeTateOfDeRham _ _ _ (hL.cris_dR _ _ _ c)) (hL.hodgeTateOfDeRham _ _ _ (hL.cris_dR _ _ _ c'))).2 γ _ _ h h'
  simpa using this

end
end ConjugationStepCharacters
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge PolarisedDeformation

namespace SemistableCompatibility
namespace TwoClusterSumset
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem card_sumset₂ (s t : Multiset ℤ) : (multisetSumset s t).card = s.card * t.card := by
  simp [multisetSumset, Multiset.card_bind, Multiset.map_const', Multiset.sum_replicate]

theorem add_mem_sumset {s t : Multiset ℤ} {a b : ℤ} (ha : a ∈ s) (hb : b ∈ t) : a + b ∈ multisetSumset s t :=
  Multiset.mem_bind.2 ⟨a, ha, Multiset.mem_map.2 ⟨b, hb, rfl⟩⟩

theorem sumset_left_comm (s t r : Multiset ℤ) : multisetSumset s (multisetSumset t r) = multisetSumset t (multisetSumset s r) := by
  simp only [multisetSumset, Multiset.map_bind, Multiset.map_map, Function.comp_def]
  rw [Multiset.bind_bind]
  congr 1; funext b; congr 1; funext a; congr 1; funext c; ring

theorem nodup_right {s t : Multiset ℤ} {a : ℤ} (ha : a ∈ s) (h : (multisetSumset s t).Nodup) : t.Nodup :=
  Multiset.Nodup.of_map (a + ·) (Multiset.nodup_of_le (Multiset.le_bind s ha) h)

theorem map_prod_add {α β : Type} [Fintype α] [Fintype β] (f : α → ℤ) (g : β → ℤ) :
    (Finset.univ : Finset (α × β)).val.map (fun x => f x.1 + g x.2) =
      multisetSumset ((Finset.univ : Finset α).val.map f) ((Finset.univ : Finset β).val.map g) := by
  rw [← Finset.univ_product_univ, Finset.product_val]
  simp [SProd.sprod, multisetSumset, Multiset.product, Multiset.map_bind, Multiset.bind_map, Multiset.map_map]

theorem map_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (g : β → ℤ) :
    (Finset.univ : Finset α).val.map (fun z => g (e z)) = (Finset.univ : Finset β).val.map g := by
  have h := Finset.map_val e.toEmbedding (Finset.univ : Finset α)
  rw [Finset.map_univ_equiv] at h
  rw [h, Multiset.map_map]; rfl

theorem map_fin2 (x y : ℤ) : (Finset.univ : Finset (Fin 2)).val.map ![x, y] = {x, y} := by
  rfl

theorem map_range (A : ℕ) (f : ℕ → ℤ) :
    (Finset.univ : Finset (Fin A)).val.map (fun k => f k.val) = (Multiset.range A).map f := by
  rw [show (fun k : Fin A => f k.val) = f ∘ Fin.val from rfl, ← Multiset.map_map f Fin.val]
  congr 1
  simp [Fin.univ_val_map, Multiset.range, List.ofFn_eq_map]

def TwoCl {m : ℕ} (a : Γ p → Fin m → ℤ) (P : Fin m → Prop) : Prop :=
  (∃ x, P x) ∧ (∃ y, ¬ P y) ∧ ∃ γ₁ γ₂ : Γ p, (∀ x y, P x → ¬ P y → a γ₁ x < a γ₁ y) ∧
    ∀ x y, P x → ¬ P y → a γ₂ y < a γ₂ x

theorem break_iff_of_twoClusters {m : ℕ} {a : Γ p → Fin m → ℤ} {P : Fin m → Prop} (h : TwoCl a P) (k : ℕ) :
    PhiModuleTheory.P.Brk a k ↔ k = 0 ∨ k = m := by
  obtain ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩, γ₁, γ₂, h₁, h₂⟩ := h
  constructor
  · rintro ⟨I, hc, hL⟩
    have key : ∀ x y, P x → ¬ P y → (x ∈ I ↔ y ∈ I) := fun x y px py => by
      constructor
      · intro hx; by_contra hy; exact absurd (hL γ₂ x hx y hy) (not_lt.2 (h₂ x y px py).le)
      · intro hy; by_contra hx; exact absurd (hL γ₁ y hy x hx) (not_lt.2 (h₁ x y px py).le)
    have const : ∀ z, z ∈ I ↔ y₀ ∈ I := fun z => by
      by_cases pz : P z
      · exact key z y₀ pz hy₀
      · exact (key x₀ z hx₀ pz).symm.trans (key x₀ y₀ hx₀ hy₀)
    by_cases hy : y₀ ∈ I
    · right
      rw [← hc, Finset.eq_univ_of_forall fun z => (const z).2 hy, Finset.card_univ, Fintype.card_fin]
    · left
      rw [← hc, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      exact fun z hz => hy ((const z).1 hz)
  · rintro (rfl | rfl)
    · exact ⟨∅, rfl, fun γ i hi => by simp at hi⟩
    · exact ⟨Finset.univ, by simp, fun γ i _ j hj => absurd (Finset.mem_univ j) hj⟩

theorem inj_of_nodup {m : ℕ} {f : Fin m → ℤ} (h : ((Finset.univ : Finset (Fin m)).val.map f).Nodup) :
    Function.Injective f := fun x y e =>
  Multiset.inj_on_of_nodup_map h x (by simp) y (by simp) e

theorem rel_diagonalRep_of_twoClusters (hPD : PhiModuleTheory.P.PDp p) {m : ℕ} {H : Subgroup (Γ p)} {χ χ' : Fin m → Γ p → (Qp p)ˣ}
    {a a' : Γ p → Fin m → ℤ} (h : PhiModuleTheory.P.Chr H χ a) (h' : PhiModuleTheory.P.Chr H χ' a')
    (inj : ∀ γ, Function.Injective (a γ))
    (eq : ∀ γ, (Finset.univ : Finset (Fin m)).val.map (a γ) = (Finset.univ : Finset (Fin m)).val.map (a' γ))
    {P P' : Fin m → Prop} (c : TwoCl a P) (c' : TwoCl a' P') : PadicHodge.Rel (dgL χ) (dgL χ') := by
  refine hPD m H χ χ' a a' h h' inj (fun γ => ?_) fun k => (break_iff_of_twoClusters c k).trans (break_iff_of_twoClusters c' k).symm
  ext v
  have := congrArg (fun s => v ∈ s) (eq γ)
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at this
  simp only [Set.mem_range]
  exact Iff.of_eq this

theorem twoCl_of {I : Type} [Fintype I] {m : ℕ} (e : Fin m ≃ I) {H : Subgroup (Γ p)} {θ : I → Γ p → (Qp p)ˣ}
    {a : I → Γ p → ℤ} (h : CrystallineCharacterClusters H θ a) : ∃ P : Fin m → Prop, TwoCl (fun γ z => a (e z) γ) P := by
  obtain ⟨S, γ₁, γ₂, ⟨x, hx⟩, ⟨y, hy⟩, h₁, h₂⟩ := h.cl
  refine ⟨fun z => e z ∈ S, ⟨e.symm x, by simpa using hx⟩, ⟨e.symm y, by simpa using hy⟩, γ₁, γ₂,
    fun z z' hz hz' => h₁ _ hz _ hz', fun z z' hz hz' => h₂ _ hz _ hz'⟩

theorem chr_of_cl {I : Type} [Fintype I] {m : ℕ} (e : Fin m ≃ I) {H : Subgroup (Γ p)} {θ : I → Γ p → (Qp p)ˣ}
    {a : I → Γ p → ℤ} (h : CrystallineCharacterClusters H θ a) : PhiModuleTheory.P.Chr H (fun z => θ (e z)) (fun γ z => a (e z) γ) :=
  fun z => ⟨(h.cr (e z)).1, (h.cr (e z)).2.2⟩

end
end TwoClusterSumset
end SemistableCompatibility
end
section

open scoped Matrix Classical
open PadicHodge

namespace SemistableCompatibility
namespace BlockIntegralRelation
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open RestrictedTypeWeight PhiModuleTheory.G.BlockSumRepresentation₂ PhiModuleTheory.G.PermutationConjugation PhiModuleTheory.G.BlockMatrixSucc PhiModuleTheory.G.BlockSumInduction ConjugationStepCharacters

theorem blk_apply {I : Type} [Fintype I] {N d : ℕ} (E : Fin N ≃ I × Fin d) (ρ : I → LRep p d) (g : Γ p)
    (s t : Fin N) : (blkRep E ρ g).val s t =
      if (E s).1 = (E t).1 then (ρ (E s).1 g).val (E s).2 (E t).2 else 0 :=
  isBlk_blkRep E Set.univ ρ g trivial s t

theorem int_blk {I : Type} [Fintype I] {N d : ℕ} (E : Fin N ≃ I × Fin d) {H : Subgroup (Γ p)}
    {ρ : I → LRep p d} (h : ∀ i, IsIntegralRepOn H (ρ i)) : IsIntegralRepOn H (blkRep E ρ) := fun g hg s t => by
  rw [blk_apply]
  split_ifs
  · exact h _ g hg _ _
  · simp

theorem blk_reidx {I I' : Type} [Fintype I] [Fintype I'] {N d : ℕ} (E : Fin N ≃ I × Fin d) (σ : I ≃ I')
    (ρ : I → LRep p d) :
    blkRep E ρ = blkRep (E.trans (σ.prodCongr (Equiv.refl _))) (fun j => ρ (σ.symm j)) := by
  funext g
  apply Units.ext
  ext s t
  rw [blk_apply, blk_apply]
  simp [σ.injective.eq_iff]

theorem blk_fin (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hD : T.WeilDeligneLaws p) (hR3 : T.RelationConjugationSumLaws p) (hB : T.FiniteDirectSumLaws p) {H : Subgroup (Γ p)}
    (ho : IsOpen (H : Set (Γ p))) (k : ℕ) : ∀ (N d : ℕ) (E : Fin N ≃ Fin k × Fin d) (ρ ρ' : Fin k → LRep p d)
    (Jb : Fin k → Matrix (Fin d) (Fin d) ℤ), (∀ i, SSt H (ρ i) ∧ IsIntegralRepOn H (ρ i) ∧ TyL (Jb i) H (ρ i)) →
    (∀ i, SSt H (ρ' i) ∧ IsIntegralRepOn H (ρ' i) ∧ TyL (Jb i) H (ρ' i)) → (∀ i, OrbitConnected (Jb i) (ρ i) (ρ' i)) →
    ∃ JT, TyL JT H (blkRep E ρ) ∧ TyL JT H (blkRep E ρ') ∧ OrbitConnected JT (blkRep E ρ) (blkRep E ρ') := by
  induction k with
  | zero =>
    intro N d E ρ ρ' Jb _ _ _
    have : IsEmpty (Fin N) := ⟨fun s => (E s).1.elim0⟩
    obtain ⟨J', hJ', -⟩ := (hB (Fin 0) N d H E ρ _ ho (isBlk_blkRep E _ ρ)).2.2.2.2.2 (fun i => i.elim0)
      fun i => i.elim0
    have e : blkRep E ρ' = blkRep E ρ := funext fun g => Subsingleton.elim _ _
    exact ⟨J', hJ', e ▸ hJ', e ▸ .refl⟩
  | succ k ih =>
    intro N d E ρ ρ' Jb hs hs' hr
    let e₁ : Fin (k * d) ≃ Fin k × Fin d := finProdFinEquiv.symm
    obtain ⟨JT, t1, t1', r1⟩ := ih (k * d) d e₁ (fun i => ρ i.castSucc) (fun i => ρ' i.castSucc)
      (fun i => Jb i.castSucc) (fun i => hs _) (fun i => hs' _) fun i => hr _
    have sB' := (hB (Fin k) (k * d) d H e₁ _ _ ho (isBlk_blkRep e₁ _ fun i => ρ' i.castSucc)).1 fun i => (hs' _).1
    have iB' := int_blk e₁ (H := H) fun i => (hs' (Fin.castSucc i)).2.1
    let S := sumRep (blkRep e₁ fun i => ρ i.castSucc) (ρ (Fin.last k))
    let Sm := sumRep (blkRep e₁ fun i => ρ' i.castSucc) (ρ (Fin.last k))
    let S' := sumRep (blkRep e₁ fun i => ρ' i.castSucc) (ρ' (Fin.last k))
    have ra : OrbitConnected (reindexedBlockSum JT (Jb (Fin.last k))) S Sm :=
      hR3.sumR _ _ _ _ H _ _ _ _ _ (hs _).1 (hs _).2.1 (hs _).2.2 (fun g _ => rfl) (fun g _ => rfl) r1
    have rb : OrbitConnected (reindexedBlockSum JT (Jb (Fin.last k))) Sm S' :=
      hR3.sumL _ _ _ _ H _ _ _ _ _ sB' iB' t1' (fun g _ => rfl) (fun g _ => rfl) (hr _)
    have tS : TyL (reindexedBlockSum JT (Jb (Fin.last k))) H S := monodromyType_sumRep hD t1 (hs _).2.2
    have tS' : TyL (reindexedBlockSum JT (Jb (Fin.last k))) H S' := monodromyType_sumRep hD t1' (hs' _).2.2
    have h := Fintype.card_congr E
    simp only [Fintype.card_fin, Fintype.card_prod] at h
    rw [add_mul, one_mul] at h
    subst h
    let π := E.trans (eSucc e₁).symm
    have hb := isBlk_sumRep e₁ ρ _ (isBlk_blkRep e₁ (Set.univ : Set (Γ p)) fun i => ρ i.castSucc)
    have hb' := isBlk_sumRep e₁ ρ' _ (isBlk_blkRep e₁ (Set.univ : Set (Γ p)) fun i => ρ' i.castSucc)
    have c1 : blkRep E ρ = cjL (permGL π) S := funext fun g => perm_eq π fun a b => by
      rw [blk_apply, hb g trivial]
      simp [π]
    have c2 : blkRep E ρ' = cjL (permGL π) S' := funext fun g => perm_eq π fun a b => by
      rw [blk_apply, hb' g trivial]
      simp [π]
    refine ⟨reindexedBlockSum JT (Jb (Fin.last k)), ?_, ?_, ?_⟩
    · rw [c1]; exact (res1 hL (permGL π) ho le_rfl fun g _ => rfl).2.2.1 _ tS
    · rw [c2]; exact (res1 hL (permGL π) ho le_rfl fun g _ => rfl).2.2.1 _ tS'
    · rw [c1, c2]; exact hR3.cj _ _ _ _ _ (ra.trans rb)

theorem blk_rel (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hD : T.WeilDeligneLaws p) (hR3 : T.RelationConjugationSumLaws p) (hB : T.FiniteDirectSumLaws p) {I : Type} [Fintype I]
    {N d : ℕ} (E : Fin N ≃ I × Fin d) {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) {ρ ρ' : I → LRep p d}
    {Jb : I → Matrix (Fin d) (Fin d) ℤ} (hs : ∀ i, SSt H (ρ i) ∧ IsIntegralRepOn H (ρ i) ∧ TyL (Jb i) H (ρ i))
    (hs' : ∀ i, SSt H (ρ' i) ∧ IsIntegralRepOn H (ρ' i) ∧ TyL (Jb i) H (ρ' i)) (hr : ∀ i, OrbitConnected (Jb i) (ρ i) (ρ' i)) :
    ∃ JT, TyL JT H (blkRep E ρ) ∧ OrbitConnected JT (blkRep E ρ) (blkRep E ρ') := by
  let σ := Fintype.equivFin I
  rw [blk_reidx E σ ρ, blk_reidx E σ ρ']
  obtain ⟨JT, t, -, r⟩ := blk_fin hL hD hR3 hB ho _ N d _ _ _ (fun j => Jb (σ.symm j)) (fun j => hs _)
    (fun j => hs' _) fun j => hr _
  exact ⟨JT, t, r⟩

end
end BlockIntegralRelation
end SemistableCompatibility
end
section

open scoped Matrix Classical
open PadicHodge

namespace SemistableCompatibility
namespace TensorReindexEntries
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open KroneckerProductRank TensorRepresentationFamily PhiModuleTheory.G.BlockMatrixSucc BlockIntegralRelation

def reorderFourFactors (n A n' : ℕ) : Fin n × (Fin n' × (Fin A × Fin 2)) ≃ ((Fin n × Fin A) × Fin n') × Fin 2 where
  toFun x := (((x.1, x.2.2.1), x.2.1), x.2.2.2)
  invFun y := (y.1.1.1, (y.1.2, (y.1.1.2, y.2)))
  left_inv _ := rfl
  right_inv _ := rfl

def fin4 (n A n' : ℕ) : ((Fin n × Fin A) × Fin n') × Fin 2 ≃ Fin (n * A * n' * 2) :=
  (((finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv).prodCongr (Equiv.refl _)).trans
    finProdFinEquiv

def tensorFinReindex {n A n' c : ℕ} (fc : Fin c ≃ Fin n' × (Fin A × Fin 2)) : Fin (n * c) ≃ Fin (n * A * n' * 2) :=
  finProdFinEquiv.symm.trans (((Equiv.refl _).prodCongr fc).trans ((reorderFourFactors n A n').trans (fin4 n A n')))

theorem diagonalRep_apply {m : ℕ} (χ : Fin m → Γ p → (Qp p)ˣ) (g : Γ p) (a b : Fin m) :
    (dgL χ g).val a b = if a = b then (χ a g : Qp p) else 0 := by
  simp [dgL, Matrix.diagonal_apply]

theorem entry_eq_tensor_tensorFinReindex {n A n' c : ℕ} (fc : Fin c ≃ Fin n' × (Fin A × Fin 2)) (r : LRep p n)
    (κ : Fin A → Γ p → (Qp p)ˣ) (ψ : Fin n' → Γ p → (Qp p)ˣ) (δ : Fin 2 → Γ p → (Qp p)ˣ) (g : Γ p)
    (s t : Fin (n * c)) :
    (tensorRepRight r (dgL fun z g => ψ (fc z).1 g * (κ (fc z).2.1 g * δ (fc z).2.2 g)) g).val s t =
      (tensorRepRight (tensorRepRight (tensorRepRight r (dgL κ)) (dgL ψ)) (dgL δ) g).val (tensorFinReindex fc s) (tensorFinReindex fc t) := by
  let G₂ : Fin n × (Fin n' × (Fin A × Fin 2)) ≃ Fin (n * c) :=
    ((Equiv.refl _).prodCongr fc.symm).trans finProdFinEquiv
  obtain ⟨⟨i, l, k, j⟩, rfl⟩ := G₂.surjective s
  obtain ⟨⟨i', l', k', j'⟩, rfl⟩ := G₂.surjective t
  simp only [G₂, tensorFinReindex, fin4, reorderFourFactors, tR_val, kro_apply_finProdFinEquiv, diagonalRep_apply, Equiv.trans_apply, Equiv.prodCongr_apply,
    Equiv.coe_refl, id, Prod.map, Equiv.symm_apply_apply, Equiv.apply_symm_apply, Equiv.coe_fn_mk,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases h1 : l = l' <;> by_cases h2 : k = k' <;> by_cases h3 : j = j' <;> simp [h1, h2, h3] <;> ring

def reorderFiveFactors (I : Type) (n A D : ℕ) : I × ((Fin n × (Fin A × Fin 2)) × Fin D) ≃ ((Fin n × Fin A) × (I × Fin D)) × Fin 2 where
  toFun x := (((x.2.1.1, x.2.1.2.1), (x.1, x.2.2)), x.2.1.2.2)
  invFun y := (y.1.2.1, ((y.1.1.1, (y.1.1.2, y.2)), y.1.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def fourFactorBlockProdEquiv {I : Type} {n A n' D m₂ : ℕ} (g₂ : Fin m₂ ≃ Fin n × (Fin A × Fin 2)) (eB : Fin n' ≃ I × Fin D) :
    I × Fin (m₂ * D) ≃ Fin (n * A * n' * 2) :=
  (((Equiv.refl _).prodCongr (finProdFinEquiv.symm.trans (g₂.prodCongr (Equiv.refl _)))).trans
    (reorderFiveFactors I n A D)).trans ((((Equiv.refl _).prodCongr eB.symm).prodCongr (Equiv.refl _)).trans (fin4 n A n'))

def fourFactorBlockEquiv {I : Type} {N n A n' D m₂ : ℕ} (EQ : Fin N ≃ I × Fin (m₂ * D)) (g₂ : Fin m₂ ≃ Fin n × (Fin A × Fin 2))
    (eB : Fin n' ≃ I × Fin D) : Fin N ≃ Fin (n * A * n' * 2) := EQ.trans (fourFactorBlockProdEquiv g₂ eB)

theorem fourFactorBlockEquiv_trans_symm {I : Type} {N n A n' D m₂ : ℕ} (E : Fin N ≃ Fin (n * A * n' * 2))
    (g₂ : Fin m₂ ≃ Fin n × (Fin A × Fin 2)) (eB : Fin n' ≃ I × Fin D) (s : Fin N) :
    fourFactorBlockEquiv (E.trans (fourFactorBlockProdEquiv g₂ eB).symm) g₂ eB s = E s := by
  simp [fourFactorBlockEquiv]

theorem entry_eq_tensor_fourFactorBlockEquiv {I : Type} [Fintype I] {N n A n' D m₂ : ℕ} (EQ : Fin N ≃ I × Fin (m₂ * D))
    (g₂ : Fin m₂ ≃ Fin n × (Fin A × Fin 2)) (eB : Fin n' ≃ I × Fin D) (X : I → LRep p D) (u : I → ℤ)
    (χ : Fin n → Γ p → (Qp p)ˣ) (κ : Fin A → Γ p → (Qp p)ˣ) (δ : Fin 2 → Γ p → (Qp p)ˣ) (g : Γ p)
    (s t : Fin N) :
    (blkRep EQ (fun i => tensorRepRight (dgL fun z g => epsL g ^ (-u i) * (χ (g₂ z).1 g * (κ (g₂ z).2.1 g *
      δ (g₂ z).2.2 g))) (X i)) g).val s t =
      (tensorRepRight (tensorRepRight (tensorRepRight (dgL χ) (dgL κ)) (blkRep eB fun i => twL (-u i) (X i))) (dgL δ) g).val
        (fourFactorBlockEquiv EQ g₂ eB s) (fourFactorBlockEquiv EQ g₂ eB t) := by
  let G : I × ((Fin n × (Fin A × Fin 2)) × Fin D) ≃ Fin N :=
    ((Equiv.refl _).prodCongr ((g₂.symm.prodCongr (Equiv.refl _)).trans finProdFinEquiv)).trans EQ.symm
  obtain ⟨⟨i, ⟨l, k, j⟩, d⟩, rfl⟩ := G.surjective s
  obtain ⟨⟨i', ⟨l', k', j'⟩, d'⟩, rfl⟩ := G.surjective t
  simp only [G, fourFactorBlockEquiv, fourFactorBlockProdEquiv, fin4, reorderFiveFactors, tR_val, kro_apply_finProdFinEquiv, diagonalRep_apply, blk_apply, tateTwist_val, Matrix.smul_apply,
    smul_eq_mul, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl, id, Prod.map,
    Equiv.symm_apply_apply, Equiv.apply_symm_apply, Equiv.coe_fn_mk, EmbeddingLike.apply_eq_iff_eq,
    Prod.mk.injEq]
  by_cases h0 : i = i'
  · subst h0
    by_cases h1 : l = l' <;> by_cases h2 : k = k' <;> by_cases h3 : j = j' <;> simp [h1, h2, h3] <;> ring
  · simp [h0]

def blockPairIndexEquiv {I I₂ : Type} {N D m₂ : ℕ} (EQ : Fin N ≃ I × Fin (m₂ * D)) (f : Fin m₂ ≃ I₂) : Fin N ≃ (I × I₂) × Fin D :=
  EQ.trans (((Equiv.refl _).prodCongr (finProdFinEquiv.symm.trans (f.prodCongr (Equiv.refl _)))).trans
    (Equiv.prodAssoc _ _ _).symm)

theorem entry_eq_ite_blockPairIndexEquiv {I I₂ : Type} [Fintype I] {N D m₂ : ℕ} (EQ : Fin N ≃ I × Fin (m₂ * D)) (f : Fin m₂ ≃ I₂)
    (X : I → LRep p D) (θ : I → I₂ → Γ p → (Qp p)ˣ) (g : Γ p) (s t : Fin N) :
    (blkRep EQ (fun i => tensorRepRight (dgL fun z => θ i (f z)) (X i)) g).val s t =
      if (blockPairIndexEquiv EQ f s).1 = (blockPairIndexEquiv EQ f t).1 then
        (θ (blockPairIndexEquiv EQ f s).1.1 (blockPairIndexEquiv EQ f s).1.2 g : Qp p) * (X (blockPairIndexEquiv EQ f s).1.1 g).val (blockPairIndexEquiv EQ f s).2 (blockPairIndexEquiv EQ f t).2
      else 0 := by
  let G : I × (I₂ × Fin D) ≃ Fin N :=
    ((Equiv.refl _).prodCongr ((f.symm.prodCongr (Equiv.refl _)).trans finProdFinEquiv)).trans EQ.symm
  obtain ⟨⟨i, y, d⟩, rfl⟩ := G.surjective s
  obtain ⟨⟨i', y', d'⟩, rfl⟩ := G.surjective t
  simp only [G, blockPairIndexEquiv, tR_val, kro_apply_finProdFinEquiv, diagonalRep_apply, blk_apply, Equiv.trans_apply, Equiv.prodCongr_apply,
    Equiv.coe_refl, id, Prod.map, Equiv.symm_apply_apply, Equiv.apply_symm_apply, Equiv.prodAssoc_symm_apply,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases h0 : i = i'
  · subst h0
    by_cases h1 : y = y' <;> simp [h1]
  · simp [h0]

end
end TensorReindexEntries
end SemistableCompatibility
end
section

open scoped Matrix Classical
open PadicHodge PolarisedDeformation

namespace SemistableCompatibility
namespace TwistHodgeTateWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open ConjugationStepCharacters TwoClusterSumset

theorem ht_tw (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {D : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p D} {γ : Γ p} {M : Multiset ℤ}
    (u : ℤ) (h : HasHT H ρ γ M) : HasHT H (twL (-u) ρ) γ (M.map (· + u)) := fun i => by
  rw [(hL.twist D H ρ (twL (-u) ρ) (-u) fun g _ => tateTwist_val _ _ g).2.2.2 γ i, ← h (i + -u)]
  have e : i = (i + -u) + u := by ring
  conv_lhs => rw [e]
  exact Multiset.count_map_eq_count' _ _ (add_left_injective u) _

theorem hasHodgeTate_diagonalRep (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {m : ℕ} {H : Subgroup (Γ p)} {χ : Fin m → Γ p → (Qp p)ˣ} {a : Γ p → Fin m → ℤ}
    (ho : IsOpen (H : Set (Γ p))) (h : PhiModuleTheory.P.Chr H χ a) (γ : Γ p) :
    HasHT H (dgL χ) γ ((Finset.univ : Finset (Fin m)).val.map (a γ)) :=
  (hL.diag m H χ ho).2.2 γ (a γ) fun l => ⟨hL.hodgeTateOfDeRham _ _ _ (hL.cris_dR _ _ _ (h l).1), (h l).2 γ⟩

theorem crystalline_diagonalRep (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {m : ℕ} {H : Subgroup (Γ p)} {χ : Fin m → Γ p → (Qp p)ˣ} {a : Γ p → Fin m → ℤ}
    (ho : IsOpen (H : Set (Γ p))) (h : PhiModuleTheory.P.Chr H χ a) : Crys H (dgL χ) :=
  (hL.diag m H χ ho).1.2 fun l => (h l).1

theorem characterFamily_mul_three (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {m m₁ m₂ m₃ : ℕ} {H : Subgroup (Γ p)} {χ₁ : Fin m₁ → Γ p → (Qp p)ˣ}
    {χ₂ : Fin m₂ → Γ p → (Qp p)ˣ} {χ₃ : Fin m₃ → Γ p → (Qp p)ˣ} {a₁ : Γ p → Fin m₁ → ℤ}
    {a₂ : Γ p → Fin m₂ → ℤ} {a₃ : Γ p → Fin m₃ → ℤ} (h₁ : PhiModuleTheory.P.Chr H χ₁ a₁) (h₂ : PhiModuleTheory.P.Chr H χ₂ a₂)
    (h₃ : PhiModuleTheory.P.Chr H χ₃ a₃) (φ : Fin m ≃ Fin m₁ × (Fin m₂ × Fin m₃)) :
    PhiModuleTheory.P.Chr H (fun z g => χ₁ (φ z).1 g * (χ₂ (φ z).2.1 g * χ₃ (φ z).2.2 g))
      (fun γ z => a₁ γ (φ z).1 + (a₂ γ (φ z).2.1 + a₃ γ (φ z).2.2)) := fun z => by
  have c23 := fun γ => chr_mul hL (γ := γ) (a := a₂ γ (φ z).2.1) (b := a₃ γ (φ z).2.2) (h₂ (φ z).2.1).1
    (h₃ (φ z).2.2).1
  have obj53 := fun γ => chr_mul hL (γ := γ) (a := a₁ γ (φ z).1) (b := a₂ γ (φ z).2.1 + a₃ γ (φ z).2.2)
    (h₁ (φ z).1).1 (c23 γ).1
  exact ⟨(obj53 1).1, fun γ => (obj53 γ).2 ((h₁ _).2 γ) ((c23 γ).2 ((h₂ _).2 γ) ((h₃ _).2 γ))⟩

theorem map_add_three_eq_sumset {m m₁ m₂ m₃ : ℕ} (φ : Fin m ≃ Fin m₁ × (Fin m₂ × Fin m₃)) (a₁ : Fin m₁ → ℤ) (a₂ : Fin m₂ → ℤ)
    (a₃ : Fin m₃ → ℤ) :
    (Finset.univ : Finset (Fin m)).val.map (fun z => a₁ (φ z).1 + (a₂ (φ z).2.1 + a₃ (φ z).2.2)) =
      multisetSumset ((Finset.univ : Finset (Fin m₁)).val.map a₁)
        (multisetSumset ((Finset.univ : Finset (Fin m₂)).val.map a₂) ((Finset.univ : Finset (Fin m₃)).val.map a₃)) := by
  rw [map_equiv φ (fun x => a₁ x.1 + (a₂ x.2.1 + a₃ x.2.2)), map_prod_add a₁ (fun x : Fin m₂ × Fin m₃ => a₂ x.1 + a₃ x.2),
    map_prod_add]

end
end TwistHodgeTateWeights
end SemistableCompatibility
end
section

open scoped Matrix Classical
open PadicHodge PolarisedDeformation

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open KroneckerProductRank RestrictedTypeWeight TensorRepresentationFamily PhiModuleTheory.G.BlockMatrixSucc ConjugationStepCharacters TwoClusterSumset BlockIntegralRelation TensorReindexEntries TwistHodgeTateWeights

theorem locRel2 (hS : T.SemistableLinkPotentiallyDiagonalizable p) (hR : T.OrbitConnectedBasicLaws p) (hR2 : T.OrbitConnectedTensorTwistLaws p) (hR3 : T.RelationConjugationSumLaws p) (hPD : PhiModuleTheory.P.PDp p)
    (hN : T.SemistableRepLaws p) (hD : T.WeilDeligneLaws p) (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hB : T.FiniteDirectSumLaws p) : T.LocRel2 p := by
  intro n D a c I _ H r X J JX μ ν u sr ir tr wr hX hpos hrk
  have hW := PadicHodge.weilDeligneProperties_holds p
  have hoH : IsOpen (H : Set (Γ p)) := sr.1.1
  have hcard : a * n = Fintype.card I * D := by
    have h0 := hrk 0
    simp only [CopiesHodgeTateIntegral.rank_pow_zero_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h0
    exact h0
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hpos
  have hD0 : 0 < D := Nat.pos_of_ne_zero fun h => by rw [hcard, h, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have hI0 : 0 < Fintype.card I := Nat.pos_of_ne_zero fun h => by rw [hcard, h, zero_mul] at hpos; exact lt_irrefl 0 hpos
  obtain ⟨i₀⟩ : Nonempty I := Fintype.card_pos_iff.1 hI0
  set A := a * n with hA
  set n' := Fintype.card I * D with hn'
  let eB : Fin n' ≃ I × Fin D := finProdFinEquiv.symm.trans ((Fintype.equivFin I).symm.prodCongr (Equiv.refl _))
  let Xt : I → LRep p D := fun i => twL (-u i) (X i)
  have sXt : ∀ i, SSt H (Xt i) := fun i => (hL.twist D H (X i) (Xt i) (-u i) fun g _ => tateTwist_val _ _ g).2.1 (hX i).1
  have iXt : ∀ i, IsIntegralRepOn H (Xt i) := fun i => (hX i).2.1.tw _
  have tXt : ∀ i, TyL (JX i) H (Xt i) := fun i => hR2.tyw _ _ H _ _ (hX i).2.2.1
  have wXt : ∀ i γ, HasHT H (Xt i) γ ((ν i γ).map (· + u i)) := fun i γ => ht_tw hL (u i) ((hX i).2.2.2 γ)
  let Bv : LRep p n' := blkRep eB Xt
  have BL := hB I n' D H eB Xt Bv hoH (isBlk_blkRep eB _ Xt)
  have sBv : SSt H Bv := BL.1 sXt
  have iBv : IsIntegralRepOn H Bv := int_blk eB iXt
  have wBv : ∀ γ, HasHT H Bv γ (∑ i, (ν i γ).map (· + u i)) := fun γ =>
    (BL.2.2.1 fun i => hN.dR _ _ _ (sXt i)).2 γ _ fun i => wXt i γ
  obtain ⟨JB, tBv, rkB⟩ := BL.2.2.2.2.2 JX tXt
  obtain ⟨H₁, χ, ψ, G₀, le₁, cχ, -, cψ, -, wχ, wψ, hG⟩ :=
    hS n n' a 1 H r Bv J JB sr sBv ir iBv tr tBv hpos fun i => by rw [one_mul, rkB, hrk]
  refine ⟨G₀, fun G hG₀ hGe I₂ I₃ _ _ H' θ aθ η aη δ₁ δ₂ δc₁ δc₂ e e₃ B R le' ho' hθ hη hδ cd₁ cd₂ waθ waη
    nod clu hBe hRe => ?_⟩
  obtain ⟨H₂, κ, le₂, cκ, -, wκ, rel⟩ := hG G hG₀ hGe
  have ho₁ : IsOpen (H₁ : Set (Γ p)) := cχ.1.1
  have ho₂ : IsOpen (H₂ : Set (Γ p)) := cκ.1.1
  have ho₅ : IsOpen ((H' ⊓ H₂ : Subgroup (Γ p)) : Set (Γ p)) := ho'.inter ho₂
  have l5' : H' ⊓ H₂ ≤ H' := inf_le_left
  have l51 : H' ⊓ H₂ ≤ H₁ := inf_le_right.trans le₂
  have l52 : H' ⊓ H₂ ≤ H₂ := inf_le_right
  have l5 : H' ⊓ H₂ ≤ H := l5'.trans le'
  obtain ⟨aχ, Cχ⟩ := chr_of hL ((hL.diag n H₁ χ ho₁).1.1 cχ)
  obtain ⟨aψ, Cψ⟩ := chr_of hL ((hL.diag n' H₁ ψ ho₁).1.1 cψ)
  obtain ⟨aκ, Cκ⟩ := chr_of hL ((hL.diag A H₂ κ ho₂).1.1 cκ)
  let δs : Fin 2 → Γ p → (Qp p)ˣ := ![δc₁, δc₂]
  let aδ : Γ p → Fin 2 → ℤ := fun γ => ![δ₁ γ, δ₂ γ]
  have Cδ : PhiModuleTheory.P.Chr H' δs aδ := fun j => by
    fin_cases j
    · exact ⟨cd₁.1, cd₁.2.2⟩
    · exact ⟨cd₂.1, cd₂.2.2⟩
  have htr : ∀ γ, HasHT H₁ r γ (μ γ) := fun γ =>
    ((localConditions_restrict_subgroup hL ho₁ le₁).2.2.2 (isHodgeTateLocal_of_semistable hL hN sr)).2 γ _ |>.1 (wr γ)
  have htB : ∀ γ, HasHT H₁ Bv γ (∑ i, (ν i γ).map (· + u i)) := fun γ =>
    ((localConditions_restrict_subgroup hL ho₁ le₁).2.2.2 (isHodgeTateLocal_of_semistable hL hN sBv)).2 γ _ |>.1 (wBv γ)
  have mχ : ∀ γ, (Finset.univ : Finset (Fin n)).val.map (aχ γ) = μ γ := fun γ =>
    hodgeTateWeights_unique (hasHodgeTate_diagonalRep hL ho₁ Cχ γ) ((wχ γ _).1 (htr γ))
  have mψ : ∀ γ, (Finset.univ : Finset (Fin n')).val.map (aψ γ) = ∑ i, (ν i γ).map (· + u i) := fun γ =>
    hodgeTateWeights_unique (hasHodgeTate_diagonalRep hL ho₁ Cψ γ) ((wψ γ _).1 (htB γ))
  have mκ : ∀ γ, (Finset.univ : Finset (Fin A)).val.map (aκ γ) =
      (Multiset.range A).map fun i => ((i * G : ℕ) : ℤ) := fun γ => by
    rw [hodgeTateWeights_unique (hasHodgeTate_diagonalRep hL ho₂ Cκ γ) (wκ γ)]
    exact map_range A fun i => ((i * G : ℕ) : ℤ)
  have mδ : ∀ γ, (Finset.univ : Finset (Fin 2)).val.map (aδ γ) = {δ₁ γ, δ₂ γ} := fun γ => map_fin2 _ _
  have Cχ5 := chr_mono hL Cχ ho₅ l51
  have Cψ5 := chr_mono hL Cψ ho₅ l51
  have Cκ5 := chr_mono hL Cκ ho₅ l52
  have Cδ5 := chr_mono hL Cδ ho₅ l5'
  have cν : ∀ i γ, (ν i γ).card = D := fun i γ => ht_card hL (hN.dR _ _ _ (hX i).1) ((hX i).2.2.2 γ)
  have cμ : ∀ γ, (μ γ).card = n := fun γ => ht_card hL (hN.dR _ _ _ sr) (wr γ)
  have cW : ∀ γ, (∑ i, (ν i γ).map (· + u i)).card = n' := fun γ => by
    rw [Multiset.card_sum]
    simp [cν, hn']
  have cgr : ∀ x y : ℤ, (grid A G x y).card = A * 2 := fun x y => by
    simp [grid, card_sumset₂]
  have hc : c = n' * (A * 2) := by
    have h1 := congrArg Multiset.card (waη 1)
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, ← Fintype.card_congr e₃, Fintype.card_fin,
      card_sumset₂, cW 1, cgr _ _] at h1
    exact h1
  have hm₂ : Fintype.card I₂ = n * (A * 2) := by
    have h1 := congrArg Multiset.card (waθ i₀ 1)
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Multiset.card_map, card_sumset₂, cμ 1, cgr _ _] at h1
    exact h1
  have hn'0 : 0 < n' := hcard ▸ hpos
  let fc : Fin c ≃ Fin n' × (Fin A × Fin 2) := Fintype.equivOfCardEq (by simp [hc])
  let f : Fin (Fintype.card I₂) ≃ I₂ := (Fintype.equivFin I₂).symm
  let g₂ : Fin (Fintype.card I₂) ≃ Fin n × (Fin A × Fin 2) := Fintype.equivOfCardEq (by simp [hm₂])
  let EQ : Fin (n * c) ≃ I × Fin (Fintype.card I₂ * D) := (tensorFinReindex (n := n) fc).trans (fourFactorBlockProdEquiv g₂ eB).symm
  have memχ : ∀ γ l, aχ γ l ∈ μ γ := fun γ l => mχ γ ▸ Multiset.mem_map_of_mem _ (by simp)
  have memW : ∀ γ l, aψ γ l ∈ ∑ i, (ν i γ).map (· + u i) := fun γ l => mψ γ ▸ Multiset.mem_map_of_mem _ (by simp)
  have memK : ∀ γ k, aκ γ k + 0 ∈ grid A G 0 0 := fun γ k =>
    add_mem_sumset (mκ γ ▸ Multiset.mem_map_of_mem _ (by simp)) (by simp)
  have δ0 : ∀ γ (j : Fin 2), j = 0 → aδ γ j = δ₁ γ := fun γ j hj => by subst hj; rfl
  have δ1 : ∀ γ (j : Fin 2), ¬ j = 0 → aδ γ j = δ₂ γ := fun γ j hj => by
    fin_cases j
    · exact absurd rfl hj
    · rfl
  obtain ⟨γ₁, γ₂, c₁, c₂⟩ := clu
  let η₃ : Fin c → Γ p → (Qp p)ˣ := fun z => η (e₃ z)
  let aη₃ : Γ p → Fin c → ℤ := fun γ z => aη (e₃ z) γ
  have Cη5 : PhiModuleTheory.P.Chr (H' ⊓ H₂) η₃ aη₃ := chr_mono hL (chr_of_cl e₃ hη) ho₅ l5'
  let lamc : Fin c → Γ p → (Qp p)ˣ := fun z g => ψ (fc z).1 g * (κ (fc z).2.1 g * δs (fc z).2.2 g)
  let alam : Γ p → Fin c → ℤ := fun γ z => aψ γ (fc z).1 + (aκ γ (fc z).2.1 + aδ γ (fc z).2.2)
  have Clam : PhiModuleTheory.P.Chr (H' ⊓ H₂) lamc alam := characterFamily_mul_three hL Cψ5 Cκ5 Cδ5 fc
  have eη : ∀ γ, (Finset.univ : Finset (Fin c)).val.map (aη₃ γ) = (Finset.univ : Finset I₃).val.map (fun y => aη y γ) :=
    fun γ => map_equiv e₃ (fun y => aη y γ)
  have eqη : ∀ γ, (Finset.univ : Finset (Fin c)).val.map (aη₃ γ) = (Finset.univ : Finset (Fin c)).val.map (alam γ) :=
    fun γ => by
      rw [eη γ, waη γ]
      refine Eq.trans ?_ (map_add_three_eq_sumset fc (aψ γ) (aκ γ) (aδ γ)).symm
      rw [mψ γ, mκ γ, mδ γ]
      rfl
  have injη : ∀ γ, Function.Injective (aη₃ γ) := fun γ => inj_of_nodup (by
    rw [eη γ]
    exact nodup_right (memχ γ ⟨0, hn⟩) (nod γ))
  obtain ⟨Pη, clη⟩ := twoCl_of e₃ hη
  have cllam : TwoCl alam (fun z => (fc z).2.2 = 0) := by
    refine ⟨⟨fc.symm (⟨0, hn'0⟩, ⟨0, hpos⟩, 0), by simp⟩, ⟨fc.symm (⟨0, hn'0⟩, ⟨0, hpos⟩, 1), by simp⟩, γ₁, γ₂,
      fun z z' hz hz' => ?_, fun z z' hz hz' => ?_⟩
    · have k := c₁ _ (add_mem_sumset (add_mem_sumset (memχ γ₁ ⟨0, hn⟩) (memW γ₁ (fc z).1)) (memK γ₁ (fc z).2.1))
        _ (add_mem_sumset (add_mem_sumset (memχ γ₁ ⟨0, hn⟩) (memW γ₁ (fc z').1)) (memK γ₁ (fc z').2.1))
      show aψ γ₁ (fc z).1 + (aκ γ₁ (fc z).2.1 + aδ γ₁ (fc z).2.2) <
        aψ γ₁ (fc z').1 + (aκ γ₁ (fc z').2.1 + aδ γ₁ (fc z').2.2)
      rw [δ0 γ₁ _ hz, δ1 γ₁ _ hz']
      linarith
    · have k := c₂ _ (add_mem_sumset (add_mem_sumset (memχ γ₂ ⟨0, hn⟩) (memW γ₂ (fc z).1)) (memK γ₂ (fc z).2.1))
        _ (add_mem_sumset (add_mem_sumset (memχ γ₂ ⟨0, hn⟩) (memW γ₂ (fc z').1)) (memK γ₂ (fc z').2.1))
      show aψ γ₂ (fc z').1 + (aκ γ₂ (fc z').2.1 + aδ γ₂ (fc z').2.2) <
        aψ γ₂ (fc z).1 + (aκ γ₂ (fc z).2.1 + aδ γ₂ (fc z).2.2)
      rw [δ0 γ₂ _ hz, δ1 γ₂ _ hz']
      linarith
  have pdη : PadicHodge.Rel (dgL η₃) (dgL lamc) := rel_diagonalRep_of_twoClusters hPD Cη5 Clam injη eqη clη cllam
  have sr5 : SSt (H' ⊓ H₂) r := (localConditions_restrict_subgroup hL ho₅ l5).1 sr
  have tr5 : TyL J (H' ⊓ H₂) r := (localConditions_restrict_subgroup hL ho₅ l5).2.2.1 J tr
  have ir5 : IsIntegralRepOn (H' ⊓ H₂) r := fun g hg => ir g (l5 hg)
  have sdg : ∀ {m : ℕ} {χ' : Fin m → Γ p → (Qp p)ˣ} {a' : Γ p → Fin m → ℤ}, PhiModuleTheory.P.Chr (H' ⊓ H₂) χ' a' →
      SSt (H' ⊓ H₂) (dgL χ') ∧ TyL 0 (H' ⊓ H₂) (dgL χ') ∧ IsIntegralRepOn (H' ⊓ H₂) (dgL χ') := fun h =>
    ⟨(semistable_and_type_zero_of_crystalline hN hW hD (crystalline_diagonalRep hL ho₅ h)).1, (semistable_and_type_zero_of_crystalline hN hW hD (crystalline_diagonalRep hL ho₅ h)).2, PhiModuleTheory.P.PermutationAlignment.chr_int h⟩
  obtain ⟨sη, tη, iη⟩ := sdg Cη5
  have T0 := semistable_and_type_tensorRepRight hL hN hD ho₅ le_rfl sη tη sr5 tr5
  rw [kronecker_zero_right₂, add_zero] at T0
  have i0 : IsIntegralRepOn (H' ⊓ H₂) (tensorRepRight r (dgL η₃)) := fun g hg i j => norm_kro_le_one (ir5 g hg) (iη g hg) i j
  have r0 : OrbitConnected (reindexedKronecker₂ J 1) (tensorRepRight r (dgL η₃)) R := cstep hL T0.1 T0.2 i0 ho₅ 1
    (fun g hg i j => by rw [hRe g (l5' hg)]; exact norm_kro_le_one (ir5 g hg) (iη g hg) i j) fun g hg => by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, hRe g (l5' hg)]
      simp only [tR_val, one_mul, Units.val_one, inv_one, mul_one]
      rfl
  have r1 : OrbitConnected (reindexedKronecker₂ J 1) (tensorRepRight r (dgL η₃)) (tensorRepRight r (dgL lamc)) := by
    have h := LeftTensorSemistableChain.tens hL hN hD sr ir tr (τ := tensorRepRight r (dgL η₃)) (τ' := tensorRepRight r (dgL lamc)) (fun g _ => rfl)
      (fun g _ => rfl) (hR.cris _ _ _ pdη)
    rwa [kronecker_zero_right₂, add_zero] at h
  have N2 : Nice (reindexedKronecker₂ J 1) (tensorRepRight r (dgL lamc)) := nice_rel hL hN ⟨_, T0.1, T0.2, i0⟩ r1
  obtain ⟨sκ, tκ, iκ⟩ := sdg Cκ5
  obtain ⟨sψ, tψ, iψ⟩ := sdg Cψ5
  obtain ⟨sδ, tδ, iδ⟩ := sdg Cδ5
  have relS := rel (tensorRepRight r (dgL κ)) (tensorRepRight (dgL χ) (dgL κ)) (tensorRepRight (tensorRepRight r (dgL κ)) (dgL ψ))
    (tensorRepRight (tensorRepRight (dgL χ) (dgL κ)) Bv) (fun g _ => rfl) (fun g _ => rfl) (fun g _ => rfl) (fun g _ => rfl)
  have rel4 := TensorRepresentationFamily.tens hL hN hD sδ iδ tδ (τ := tensorRepRight (tensorRepRight (tensorRepRight r (dgL κ)) (dgL ψ)) (dgL δs))
    (τ' := tensorRepRight (tensorRepRight (tensorRepRight (dgL χ) (dgL κ)) Bv) (dgL δs)) (fun g _ => rfl) (fun g _ => rfl) relS
  rw [kronecker_zero_right₂, add_zero] at rel4
  have T1 := semistable_and_type_tensorRepRight hL hN hD ho₅ le_rfl sκ tκ sr5 tr5
  have T2 := semistable_and_type_tensorRepRight hL hN hD ho₅ le_rfl sψ tψ T1.1 T1.2
  have T3 := semistable_and_type_tensorRepRight hL hN hD ho₅ le_rfl sδ tδ T2.1 T2.2
  simp only [kronecker_zero_right₂, add_zero] at T3
  have i3 : IsIntegralRepOn (H' ⊓ H₂) (tensorRepRight (tensorRepRight (tensorRepRight r (dgL κ)) (dgL ψ)) (dgL δs)) := fun g hg i j =>
    norm_kro_le_one (fun a b => norm_kro_le_one (fun a b => norm_kro_le_one (ir5 g hg) (iκ g hg) a b) (iψ g hg) a b) (iδ g hg) i j
  let κi : I → Fin (Fintype.card I₂) → Γ p → (Qp p)ˣ := fun i z g =>
    epsL g ^ (-u i) * (χ (g₂ z).1 g * (κ (g₂ z).2.1 g * δs (g₂ z).2.2 g))
  obtain ⟨J', tJ', rJ'⟩ := exists_type_rel_of_reindex hL hN (by rw [hc]; ring) (tensorFinReindex (n := n) fc) T3.1 T3.2 i3 rel4 ho₅
    (σ := tensorRepRight r (dgL lamc)) (σ' := blkRep EQ fun i => tensorRepRight (dgL (κi i)) (X i))
    (fun g _ a b => entry_eq_tensor_tensorFinReindex fc r κ ψ δs g a b) (fun g _ a b => by rw [entry_eq_tensor_fourFactorBlockEquiv, fourFactorBlockEquiv_trans_symm, fourFactorBlockEquiv_trans_symm])
  obtain ⟨r2, N3⟩ := link hD hL hN N2 (ho₅.inter ho₅) tJ' rJ'
  let θc : I → Fin (Fintype.card I₂) → Γ p → (Qp p)ˣ := fun i z => θ i (f z)
  have Cθ5 : ∀ i, PhiModuleTheory.P.Chr (H' ⊓ H₂) (θc i) (fun γ z => aθ i (f z) γ) := fun i =>
    chr_mono hL (chr_of_cl f (hθ i)) ho₅ l5'
  have Cκi : ∀ i, PhiModuleTheory.P.Chr (H' ⊓ H₂) (κi i)
      (fun γ z => (aχ γ (g₂ z).1 + (aκ γ (g₂ z).2.1 + aδ γ (g₂ z).2.2)) + u i) := fun i =>
    PhiModuleTheory.P.PermutationAlignment.chr_tw (characterFamily_mul_three hL Cχ5 Cκ5 Cδ5 g₂) (u i)
  have eκ1 : ∀ i γ, (Finset.univ : Finset (Fin (Fintype.card I₂))).val.map
      (fun z => (aχ γ (g₂ z).1 + (aκ γ (g₂ z).2.1 + aδ γ (g₂ z).2.2)) + u i) =
      (multisetSumset (μ γ) (grid A G (δ₁ γ) (δ₂ γ))).map (· + u i) := fun i γ => by
    rw [show grid A G (δ₁ γ) (δ₂ γ) = multisetSumset ((Multiset.range A).map fun i => ((i * G : ℕ) : ℤ)) {δ₁ γ, δ₂ γ} from rfl,
      ← mχ γ, ← mκ γ, ← mδ γ, ← map_add_three_eq_sumset g₂ (aχ γ) (aκ γ) (aδ γ), Multiset.map_map]
    rfl
  have eqκ : ∀ i γ, (Finset.univ : Finset (Fin (Fintype.card I₂))).val.map
      (fun z => (aχ γ (g₂ z).1 + (aκ γ (g₂ z).2.1 + aδ γ (g₂ z).2.2)) + u i) =
      (Finset.univ : Finset (Fin (Fintype.card I₂))).val.map (fun z => aθ i (f z) γ) := fun i γ => by
    rw [eκ1, ← waθ i γ]
    exact (map_equiv f (fun y => aθ i y γ)).symm
  have injκ : ∀ i γ, Function.Injective
      (fun z => (aχ γ (g₂ z).1 + (aκ γ (g₂ z).2.1 + aδ γ (g₂ z).2.2)) + u i) := fun i γ => inj_of_nodup (by
    rw [eκ1]
    have h := nod γ
    rw [waη γ, sumset_left_comm] at h
    exact Multiset.Nodup.map (add_left_injective (u i)) (nodup_right (memW γ ⟨0, hn'0⟩) h))
  have clκ : ∀ i, TwoCl (fun γ z => (aχ γ (g₂ z).1 + (aκ γ (g₂ z).2.1 + aδ γ (g₂ z).2.2)) + u i)
      (fun z => (g₂ z).2.2 = 0) := fun i => by
    refine ⟨⟨g₂.symm (⟨0, hn⟩, ⟨0, hpos⟩, 0), by simp⟩, ⟨g₂.symm (⟨0, hn⟩, ⟨0, hpos⟩, 1), by simp⟩, γ₁, γ₂,
      fun z z' hz hz' => ?_, fun z z' hz hz' => ?_⟩
    · have k := c₁ _ (add_mem_sumset (add_mem_sumset (memχ γ₁ (g₂ z).1) (memW γ₁ ⟨0, hn'0⟩)) (memK γ₁ (g₂ z).2.1))
        _ (add_mem_sumset (add_mem_sumset (memχ γ₁ (g₂ z').1) (memW γ₁ ⟨0, hn'0⟩)) (memK γ₁ (g₂ z').2.1))
      show (aχ γ₁ (g₂ z).1 + (aκ γ₁ (g₂ z).2.1 + aδ γ₁ (g₂ z).2.2)) + u i <
        (aχ γ₁ (g₂ z').1 + (aκ γ₁ (g₂ z').2.1 + aδ γ₁ (g₂ z').2.2)) + u i
      rw [δ0 γ₁ _ hz, δ1 γ₁ _ hz']
      linarith
    · have k := c₂ _ (add_mem_sumset (add_mem_sumset (memχ γ₂ (g₂ z).1) (memW γ₂ ⟨0, hn'0⟩)) (memK γ₂ (g₂ z).2.1))
        _ (add_mem_sumset (add_mem_sumset (memχ γ₂ (g₂ z').1) (memW γ₂ ⟨0, hn'0⟩)) (memK γ₂ (g₂ z').2.1))
      show (aχ γ₂ (g₂ z').1 + (aκ γ₂ (g₂ z').2.1 + aδ γ₂ (g₂ z').2.2)) + u i <
        (aχ γ₂ (g₂ z).1 + (aκ γ₂ (g₂ z).2.1 + aδ γ₂ (g₂ z).2.2)) + u i
      rw [δ0 γ₂ _ hz, δ1 γ₂ _ hz']
      linarith
  have pdκ : ∀ i, PadicHodge.Rel (dgL (κi i)) (dgL (θc i)) := fun i => by
    obtain ⟨Pθ, clθ⟩ := twoCl_of f (hθ i)
    exact rel_diagonalRep_of_twoClusters hPD (Cκi i) (Cθ5 i) (injκ i) (eqκ i) (clκ i) clθ
  have nb : ∀ {χ' : Fin (Fintype.card I₂) → Γ p → (Qp p)ˣ} {a' : Γ p → Fin (Fintype.card I₂) → ℤ} (i : I),
      PhiModuleTheory.P.Chr (H' ⊓ H₂) χ' a' → SSt (H' ⊓ H₂) (tensorRepRight (dgL χ') (X i)) ∧ IsIntegralRepOn (H' ⊓ H₂) (tensorRepRight (dgL χ') (X i)) ∧
        TyL (reindexedKronecker₂ 0 1 + reindexedKronecker₂ 1 (JX i)) (H' ⊓ H₂) (tensorRepRight (dgL χ') (X i)) := fun i h => by
    obtain ⟨s1, t1, i1⟩ := sdg h
    have T := semistable_and_type_tensorRepRight hL hN hD ho₅ l5 (hX i).1 (hX i).2.2.1 s1 t1
    exact ⟨T.1, fun g hg a b => norm_kro_le_one (i1 g hg) (fun a b => (hX i).2.1 g (l5 hg) a b) a b, T.2⟩
  obtain ⟨JT, tJT, rJT⟩ := blk_rel hL hD hR3 hB EQ ho₅ (ρ := fun i => tensorRepRight (dgL (κi i)) (X i))
    (ρ' := fun i => tensorRepRight (dgL (θc i)) (X i)) (Jb := fun i => reindexedKronecker₂ 0 1 + reindexedKronecker₂ 1 (JX i))
    (fun i => nb i (Cκi i)) (fun i => nb i (Cθ5 i)) fun i =>
      TensorRepresentationFamily.tens hL hN hD (hX i).1 (hX i).2.1 (hX i).2.2.1 (fun g _ => rfl) (fun g _ => rfl) (hR.cris _ _ _ (pdκ i))
  obtain ⟨r4, H₆, s6, t6, i6⟩ := link hD hL hN N3 ho₅ tJT rJT
  have r5 : OrbitConnected (reindexedKronecker₂ J 1) (blkRep EQ fun i => tensorRepRight (dgL (θc i)) (X i)) B :=
    rel_of_perm_basis hL s6 t6 i6 ho₅ (e.trans (blockPairIndexEquiv EQ f).symm) fun g hg a b => by
      rw [hBe g (l5' hg), entry_eq_ite_blockPairIndexEquiv]
      simp
  exact RestrictedTypeWeight.symm hL ((RestrictedTypeWeight.symm hL r0).trans (r1.trans (r2.trans (r4.trans r5))))

end
end SemistableCompatibility
end
section

open scoped Matrix Pointwise Classical
open PadicHodge

noncomputable section
namespace SemistableCompatibility
namespace CharacterTwistPurity
variable {p : ℕ} [Fact p.Prime]

def charTwist {D : ℕ} (χ : Γ p → (Qp p)ˣ) (ρ : LRep p D) : LRep p D := fun g =>
  ⟨(χ g : Qp p) • (ρ g).val, ((χ g)⁻¹ : (Qp p)ˣ).val • (ρ g)⁻¹.val,
    by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.mul_inv, one_smul, Units.mul_inv],
    by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.inv_mul, one_smul, Units.inv_mul]⟩

theorem charTwist_val {D : ℕ} (χ : Γ p → (Qp p)ˣ) (ρ : LRep p D) (g : Γ p) :
    (charTwist χ ρ g).val = (χ g : Qp p) • (ρ g).val := rfl

theorem cast_pure (hPu : T.PurityLaws p) {ι : Qp p ≃+* ℂ} {w : ℤ} {H : Subgroup (Γ p)} {m D : ℕ} (h : m = D)
    {τ : LRep p m} {σ : LRep p D} (E : Fin D ≃ Fin m) (he : ∀ g a b, (σ g).val a b = (τ g).val (E a) (E b))
    (hτ : IsWeilDelignePure ι w H τ) : IsWeilDelignePure ι w H σ := by
  subst h
  have o : IsOpen (H : Set (Γ p)) := by obtain ⟨r, N, hw, -⟩ := hτ; exact hw.1.1
  exact (hPu.res ι w m H H τ σ (PhiModuleTheory.G.PermutationConjugation.permGL E) 1 o (by simp) (fun g _ => by
    simpa using ConjugationStepCharacters.perm_eq (σ := σ) (ρ := τ) (g := g) E (he g))).1 hτ

theorem pure_charTwist (hPu : T.PurityLaws p) {ι : Qp p ≃+* ℂ} {w w' : ℤ} {H : Subgroup (Γ p)} {D : ℕ}
    {χ : Γ p → (Qp p)ˣ} {ρ : LRep p D} (h0 : IsWeilDelignePureZeroMonodromy ι w H (ch1 χ)) (h1 : IsWeilDelignePure ι w' H ρ) :
    IsWeilDelignePure ι (w + w') H (charTwist χ ρ) := by
  have ht := (hPu.tens ι w w' 1 D H (ch1 χ) ρ (TensorRepresentationFamily.tensorRepRight (ch1 χ) ρ) (fun g _ => rfl)).2.1 h0 h1
  refine cast_pure hPu (one_mul D) (((Equiv.uniqueProd (Fin D) (Fin 1)).symm).trans finProdFinEquiv)
    (fun g a b => ?_) ht
  rw [TensorRepresentationFamily.tR_val, KroneckerProductRank.kro_apply_finProdFinEquiv, charTwist_val]
  simp [ch1, dgL, Matrix.smul_apply]

end CharacterTwistPurity
end SemistableCompatibility

end
end

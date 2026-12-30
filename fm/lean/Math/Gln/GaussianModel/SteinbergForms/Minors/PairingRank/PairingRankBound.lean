import Gln.GaussianModel.SteinbergForms.Cycles.BundleTheory
import Gln.GaussianModel.SteinbergForms.Cycles.TermBundle
import Gln.GaussianModel.MaassForms.Variety.Hull.Product
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section
namespace SteinbergForms.Minors
open GaussianFoundations GaussianFoundations.Galois Maass MeasureTheory Function

variable {r : ℕ} {c : Equiv.Perm (Fin r) → ℝ}

def crossing (c : Equiv.Perm (Fin r) → ℝ) (σ : Fin r ⊕ Fin r ≃ Fin r ⊕ Fin r) : ℝ := ∑ π, if σ = .sumCongr (.refl _) π then c π else 0

theorem sum_crossing (f : _ → ℝ) : ∑ᶠ σ, crossing c σ * f σ = ∑ π, c π * f (.sumCongr (.refl _) π) := by
  simp only [finsum_eq_sum_of_fintype, crossing, Finset.sum_mul]; rw [Finset.sum_comm]; simp

theorem det_eq_zero_of_relation {A : Matrix (Fin r) (Fin r) ℝ} (n : c ≠ 0) (h : ∀ b : Fin r → Fin r, ∑ π, c π * ∏ i, A (b i) (π i) = 0) : A.det = 0 := by
  contrapose n; ext σ
  have : ∑ π, c π * ∏ i, (A⁻¹ * A) (σ i) (π i) = 0 := by
    simp only [Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum, mul_left_comm (c _)]
    rw [Finset.sum_comm]; simp [← Finset.mul_sum, h]
  simpa [A.nonsing_inv_mul (Ne.isUnit n), Matrix.one_apply, Fintype.prod_boole, ← Equiv.ext_iff] using this

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P J ι ι' κ κ' : Type} [MulAction G P] [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

structure IsProduct (Z : Sheaf Ω G P ι) (Y : ι → Sheaf Ω G P Unit) : Prop where
  frame (i) : Z.frame i = (Y i).frame ()
  cell (i) : Z.cell i = (Y i).cell ()
  rel : Z.space ⊓ Z.rel = Z.space ⊓ ⨆ i, (Y i).rel

theorem space_reindex (Z : Sheaf Ω G P ι) (e : ι' ≃ ι) : (Z.reindex e).space = Z.space := by
  simp only [Tuple.space, Finset.inf_univ_eq_iInf]; exact e.iInf_comp (g := fun i => (Z.frame i).space)

variable {S : SteinbergForms.Variety Ω G P} (F : S.Ground) (Y : J → Sheaf Ω G P Unit) (U : J → Set Site)

structure Assembles (f : ι → J) (Z : Sheaf Ω G P ι) : Prop extends IsProduct Z (Y ∘ f) where
  lies : Z.LiesOn (⋃ i, U (f i))
  bundle : ∃ v ≥ 1, Z.IsBundle F v

variable (κ) in
def Factorises : Prop := ∀ f : κ ⊕ κ → J, Injective f → ∃ Z, Assembles F Y U f Z ∧ Z.rel ≤ Z.space ∧
  ∀ g, Z.chi S (.refl _) g = ∏ k, ((Y (f (.inl k))).box (Y (f (.inr k)))).chi S (.refl _) fun _ => g k

variable {F Y U} [IsRich Ω] {f : ι → J} {f' : ι' → J} {Z : Sheaf Ω G P ι} {Z' : Sheaf Ω G P ι'} {v : ℝ}

set_option linter.unusedSectionVars false

theorem Assembles.reindex (h : Assembles F Y U f Z) (e : ι' ≃ ι) (k : ∀ i, f (e i) = f' i) : Assembles F Y U f' (Z.reindex e) := by
  obtain rfl := funext k
  exact ⟨⟨fun _ => h.frame _, fun _ => h.cell _, by rw [space_reindex]; exact h.rel.trans (congrArg _ e.iSup_comp.symm)⟩,
    (e.surjective.iUnion_comp fun i => U (f i)).symm ▸ ⟨fun _ => h.lies.frame _, h.lies.rel⟩, h.bundle.imp fun _ => .imp_right (·.reindex e)⟩

theorem Factorises.congr (h : Factorises κ F Y U) (e : κ ≃ κ') : Factorises κ' F Y U := fun f i => by
  obtain ⟨Z, a, l, k⟩ := h _ (i.comp (e.sumCongr e).injective)
  refine ⟨_, a.reindex (e.sumCongr e).symm (by simp), l.trans (space_reindex ..).ge, fun g => .trans ?_ ((k (g ∘ e)).trans (Fintype.prod_equiv e _ _ fun _ => rfl))⟩
  rw [Sheaf.chi, Sheaf.chi, ← Z.euler_reindex (e.sumCongr e).symm e]; congr 1 <;> ext (_ | _) <;> simp

variable [S.Smooth] (apart : Pairwise (Disjoint on U)) (lies : ∀ j, (Y j).LiesOn (U j)) (bundle : ∀ j, (Y j).IsBundle F v)
include apart lies

theorem Assembles.mul (a : Assembles F Y U f Z) (b : Assembles F Y U f' Z') (n : ∀ i j, f' j ≠ f i) :
    ∃ h, Assembles F Y U (Sum.elim f f') (Z.mul Z' a.lies h) ∧ (Z.mul Z' a.lies h).rel ≤ (Z.mul Z' a.lies h).space := by
  have d : ⋃ j, U (f' j) ⊆ (⋃ i, U (f i))ᶜ := Disjoint.subset_compl_right (by simpa using fun i j => apart (n i j))
  have h := b.lies.mono d
  have s : (Z.mul Z' a.lies h).space = Z.space ⊓ Z'.space := by simp only [Tuple.space, Finset.inf_univ_eq_iInf, iInf_sum]; rfl
  have o {ι : Type} [Fintype ι] (f : ι → J) : On (⋃ i, U (f i)) (⨆ i, (Y (f i)).rel) := Finset.sup_univ_eq_iSup (fun i => (Y (f i)).rel) ▸
    Finset.sup_induction (p := (On _ ·)) (by simp) (fun _ a _ => (On _).sup a) fun i _ => On.mono (lies _).rel (Set.subset_iUnion (fun i => U (f i)) i)
  have k {A B} (p q) := kernel_inf_sup (A := A) (B := B) (On.mono Z.on_space a.lies.sites) p (On.mono Z'.on_space h.sites) q
  have e : (Z.mul Z' a.lies h).rel = (Z.mul Z' a.lies h).space ⊓ ⨆ i, (Y (Sum.elim f f' i)).rel := by
    rw [s, iSup_sum]; exact congr($a.rel ⊓ _ ⊔ _ ⊓ $b.rel).trans (k (o f) (On.mono (o f') d)).symm
  obtain ⟨⟨v, l, p⟩, w, m, q⟩ := And.intro a.bundle b.bundle
  exact ⟨h, ⟨⟨Sum.rec a.frame b.frame, Sum.rec a.cell b.cell, by rw [e, inf_left_idem]; rfl⟩,
    .mul _ _ (a.lies.mono (by simp [Set.iUnion_sum])) (b.lies.mono (by simp [Set.iUnion_sum])), _, one_le_mul_of_one_le_of_one_le l m, p.mul q l m ..⟩, e.trans_le inf_le_left⟩

theorem Factorises.sum (h : Factorises κ F Y U) (k : Factorises κ' F Y U) : Factorises (κ ⊕ κ') F Y U := fun f i => by
  obtain ⟨Z, a, -, p⟩ := h _ (i.comp (Sum.inl_injective.sumMap Sum.inl_injective))
  obtain ⟨Z', b, -, q⟩ := k _ (i.comp (Sum.inr_injective.sumMap Sum.inr_injective))
  obtain ⟨o, m, l⟩ := a.mul apart lies b (by simp [i.eq_iff])
  obtain ⟨⟨_, -, x⟩, _, -, y⟩ := And.intro a.bundle b.bundle
  refine ⟨_, m.reindex (.sumSumSumComm ..) (by rintro ((_ | _) | _ | _) <;> rfl), l.trans (space_reindex ..).ge, fun g => ?_⟩
  rw [Fintype.prod_sum_type]
  refine .trans ?_ congr($(p (g ∘ .inl)) * $(q (g ∘ .inr)))
  simp only [Sheaf.chi]
  rw [← x.euler_mul y a.lies o, ← (Z.mul ..).euler_reindex (.sumSumSumComm ..) (.refl _)]; congr 1 <;> ext ((_ | _) | _ | _) <;> rfl

include bundle

theorem factorises (n) : Factorises (Fin (n + 1)) F Y U := by
  have one (j) : Assembles F Y U (fun _ => j) (Y j) :=
    ⟨⟨fun _ => rfl, fun _ => rfl, by simp⟩, by simpa only [Set.iUnion_const] using lies j, _, le_max_left 1 v, (bundle j).mono (.refl _) le_sup_right⟩
  replace one : Factorises Unit F Y U := fun f i => by
    obtain ⟨o, m, l⟩ := (one (f (.inl ()))).mul apart lies (one (f (.inr ()))) (by simp [i.eq_iff])
    obtain ⟨s, e⟩ := Sheaf.exists_move_mul (one _).lies o
    exact ⟨_, by convert m; ext (_ | _) <;> rfl, l, fun g => by rw [Fintype.prod_unique, ← e, Sheaf.chi, Sheaf.chi, Sheaf.euler_move]⟩
  induction n with
  | zero => exact one.congr finOneEquiv.symm
  | succ n h => exact (h.sum apart lies (one.congr finOneEquiv.symm)).congr finSumFinEquiv

theorem sum_prod_eq_zero {e} (p : 0 < r) {f : Fin r ⊕ Fin r → J} (inj : Injective f)
    (h : ∀ Z v, IsProduct Z (Y ∘ f) → Z.IsBundle F v → ∑ᶠ σ, crossing c σ * Z.pair S σ (fun _ => e) = 0) :
    ∑ π, c π * ∏ i, ((Y (f (.inl i))).box (Y (f (.inr (π i))))).pair S (.refl _) (fun _ => e) = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  obtain ⟨Z, a, l, -⟩ := factorises apart lies bundle n f inj
  obtain ⟨w, -, b⟩ := a.bundle
  refine .trans (Finset.sum_congr rfl fun π _ => congrArg _ ?_) ((sum_crossing _).symm.trans (h Z w a.1 b))
  obtain ⟨W, b, k, eq⟩ := factorises apart lies bundle n _ (inj.comp (Equiv.sumCongr (.refl _) π).injective)
  replace a := a.reindex (.sumCongr (.refl _) π) fun _ => rfl
  have frame := funext fun i => (b.frame i).trans (a.frame i).symm
  obtain rfl : W = Z.reindex (.sumCongr (.refl _) π) := Sheaf.ext frame (funext fun i => (b.cell i).trans (a.cell i).symm) <| by
    rw [← inf_eq_right.2 k, b.rel, Tuple.ext frame]; exact a.rel.symm.trans (inf_eq_right.2 (l.trans (space_reindex ..).ge))
  have chi (g) : Z.chi S (.sumCongr (.refl _) π) g = _ := .trans (by
    rw [Sheaf.chi, Sheaf.chi, ← Z.euler_reindex (.sumCongr (.refl _) π) (.refl _)]; congr 1 <;> ext1 (_ | _) <;> simp) (eq g)
  simp only [Sheaf.pair, chi, ← Finset.prod_mul_distrib, Fintype.prod_unique, ← (volume_preserving_funUnique Unit G).symm.integral_comp']
  exact (integral_fintype_prod_volume_eq_prod _).symm

end SteinbergForms.Minors

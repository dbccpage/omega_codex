import Gln.GaussianModel.SteinbergForms.Canonical.Twins.GaussJetReading

noncomputable section
namespace SteinbergForms.Canonical.PairedFactors
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling
open Cover.Lengths (Reads value)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {X : Target Y} {ι κ : Type} [Finite ι] [Finite κ]
  {S U : Set Site} {A B : Y.Pt → K.Sub ι} {Z : Y.Pt → K.Sub Unit} {g : Equiv.Perm Site} {Γ Δ : ∀ ⦃ι : Type⦄ [Finite ι], (Y.Pt → K.Sub ι) → K.Sub ι}
set_option linter.unusedSectionVars false

structure Sections (U : Set Site) (Γ : ∀ ⦃ι : Type⦄ [Finite ι], (Y.Pt → K.Sub ι) → K.Sub ι) : Prop where
  disjoint : Disjoint Y.sites U
  const {ι : Type} [Finite ι] {C : K.Sub ι} : On U C → C ≤ Γ fun _ => C
  inf {ι : Type} [Finite ι] {A B : Y.Pt → K.Sub ι} : Fam Y U A → Fam Y U B → Γ A ⊓ Γ B ≤ Γ fun y => A y ⊓ B y
  map {ι κ : Type} [Finite ι] [Finite κ] {A B} (f : Mat ι κ) : Fam Y U A → Fam Y U B → (∀ y, (A y).map f ≤ B y) → (Γ A).map f ≤ Γ B
  comap {ι κ : Type} [Finite ι] [Finite κ] {A} (f : Mat ι κ) : Fam Y U A → (Γ A).comap f ≤ Γ fun y => (A y).comap f

theorem Reader.sections (r : Reader X) (d : Disjoint r.R.sites U) : Sections U r.null where
  disjoint := d.mono_left r.subset
  const {_ _ C} o := by
    rw [Reader.null, (Reads.const (On.compl o (d.mono_left r.subset))).value_eq, ← Lin.Map.image_le_iff, ← sub_le_sub_iff_le, ← act_sub, Lax.map_left]
    exact r.jet_le_left
  inf a b := by simp [Reader.null, (a.reads.inf b.reads).value_eq, left_inf, Lin.Map.preimage_inf]
  map f a b l := map_le_iff.2 fun x m => by
    simp only [Reader.null, mem_comap, Lin.Map.mem_preimage, mem_left] at m ⊢
    exact fun j => (a.reads.map f).mono b.reads l ⟨_, m j, (wide_app ..).symm⟩
  comap f a x m := by simpa only [Reader.null, (a.reads.comap f).value_eq, mem_comap, Lin.Map.mem_preimage, mem_left, wide_app] using m

namespace Sections
variable (h : Sections U Γ)
include h

theorem both (k : Sections U Δ) : Sections U fun _ _ A => Γ A ⊓ Δ A where
  disjoint := h.disjoint
  const o := le_inf (h.const o) (k.const o)
  inf a b := (inf_inf_inf_comm ..).trans_le (inf_le_inf (h.inf a b) (k.inf a b))
  map f a b l := le_inf ((map_mono _ inf_le_left).trans (h.map f a b l)) ((map_mono _ inf_le_right).trans (k.map f a b l))
  comap f a := (comap_inf ..).trans_le (inf_le_inf (h.comap f a) (k.comap f a))

protected theorem perm (fix : ∀ s ∈ U, g s = s) : Sections U fun _ _ A => perm g (Γ A) where
  disjoint := h.disjoint
  const o := (On.fixed o fix).ge.trans ((perm g).mono (h.const o))
  inf a b := by simpa using (perm g).mono (h.inf a b)
  map f a b l := by simpa using (perm g).mono (h.map f a b l)
  comap f a := by simpa using (perm g).mono (h.comap f a)

theorem pad {T} (z : Fam Y T Z) (l : S ⊆ U := by sites) (k : T ⊆ U := by sites) (d : Disjoint S T := by sites) :
    Sections S fun ι _ A => Γ fun y => A y ⊔ (Z y).pow ι where
  disjoint := h.disjoint.mono_right l
  const o := (h.const (On.mono o l)).trans <| by
    have a := Fam.const (On.mono o l) h.disjoint
    simpa using h.map 1 a (a.sup (z.mono k).pow) (by simp)
  inf a b := by
    simp only [inf_sup_pow (On.indep (a.on _) (z.on _) d) (On.indep (b.on _) (z.on _) d)]
    exact h.inf ((a.mono l).sup (z.mono k).pow) ((b.mono l).sup (z.mono k).pow)
  map f a b m := h.map f ((a.mono l).sup (z.mono k).pow) ((b.mono l).sup (z.mono k).pow) fun y =>
    (Lin.Sub.map_sup ..).trans_le (sup_le_sup (m y) (map_le_iff.2 (pow_le_comap _ _)))
  comap f a := by simp only [← comap_sup_pow (On.indep (a.on _) (z.on _) d)]; exact h.comap f ((a.mono l).sup (z.mono k).pow)

theorem mono (a : Fam Y U A) (b : Fam Y U B) (l : ∀ y, A y ≤ B y) : Γ A ≤ Γ B := by simpa using h.map 1 a b (by simpa)

theorem finsetInf {A : κ → Y.Pt → K.Sub ι} (a : ∀ k, Fam Y U (A k)) (s : Finset κ) :
    Fam Y U (fun y => s.inf (A · y)) ∧ (s.inf fun k => Γ (A k)) ≤ Γ fun y => s.inf (A · y) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨.const (Class.top _) h.disjoint, h.const (Class.top _)⟩
  | cons i s _ k => simp only [Finset.inf_cons]; exact ⟨(a i).inf k.1, by grw [k.2, h.inf (a i) k.1]⟩

protected theorem pi {A : κ → Y.Pt → K.Sub ι} (a : ∀ k, Fam Y U (A k)) : (Lin.Sub.pi fun k => Γ (A k)) ≤ Γ fun y => .pi (A · y) :=
  (Finset.inf_mono_fun fun k _ => h.comap _ (a k)).trans (h.finsetInf (fun k => (a k).comap _) _).2

protected theorem pow (z : Fam Y U Z) : (Γ Z).pow ι ≤ Γ fun y => (Z y).pow ι :=
  (Finset.inf_mono_fun fun _ _ => h.comap _ z).trans (h.finsetInf (fun _ => z.comap _) _).2

theorem _root_.SteinbergForms.Canonical.PairedFactors.Fam.preimage {f : K.Map κ ι} (a : Fam Y U A) (o : On U f.graph) : Fam Y U fun y => f.preimage (A y) :=
  ((a.comap _).inf (.const o h.disjoint)).map _

theorem preimage {f : K.Map κ ι} (a : Fam Y U A) (o : On U f.graph) : f.preimage (Γ A) ≤ Γ fun y => f.preimage (A y) :=
  have k := Fam.const o h.disjoint
  (map_mono _ ((inf_le_inf (h.comap _ a) (h.const o)).trans (h.inf (a.comap _) k))).trans (h.map _ ((a.comap _).inf k) (a.preimage h o) fun _ => le_rfl)

theorem deficit [Fintype κ] {c e : ℝ} (low : ∀ {ι : Type} [Finite ι] {A : Y.Pt → K.Sub ι}, Fam Y U A →
      c * (Y.gauss.mean fun y => exc ⊤ (A y)) ≤ exc ⊤ (Γ A) + Nat.card ι * e)
    {A : κ → Y.Pt → K.Sub Unit} (a : ∀ k, Fam Y U (A k)) {R : K.Sub (κ × Unit ⊕ ι)} (o : On U R) :
    exc ⊤ (Γ fun y => R.relImage (.pi (A · y))) - c * (Y.gauss.mean fun y => exc ⊤ (R.relImage (.pi (A · y)))) ≤
      ∑ k, (exc ⊤ (Γ (A k)) - c * Y.gauss.mean fun y => exc ⊤ (A k y)) + (exc ⊤ (Γ fun _ => R) - c * exc ⊤ R) + (2 * Nat.card κ + Nat.card ι) * e := by
  have b := (Fam.pi a).comap (.fst : Mat (κ × Unit ⊕ ι) _)
  have r := Fam.const o h.disjoint
  have i := b.inf r
  have exact (C : K.Sub (κ × Unit ⊕ ι)) : rk (C.comap .inl) + rk (C.map .snd) = rk C := by rw [add_comm, ← rk_map_snd_add C]
  have fst (C : K.Sub (κ × Unit)) : rk (C.comap (.fst : Mat (_ ⊕ ι) _)) = rk C + Nat.card ι := by simpa [Lin.Sub.prod] using rk_prod C (⊤ : K.Sub ι)
  have h₁ := rk_mono (h.map .snd i (i.map _) fun _ => le_rfl)
  have h₂ := rk_mono (h.comap .inl i)
  have h₃ := rk_mono (h.inf b r)
  have h₄ := rk_mono (sup_le (h.mono b (b.sup r) fun _ => le_sup_left) (h.mono r (b.sup r) fun _ => le_sup_right))
  have h₅ := rk_mono ((comap_mono _ (h.pi a)).trans (h.comap (.fst : Mat (κ × Unit ⊕ ι) _) (.pi a)))
  have l₁ := low (i.comap .inl)
  have l₂ := low (b.sup r)
  have e₁ := Y.gauss.mean.congr fun y => exact ((Lin.Sub.pi (A · y)).comap .fst ⊓ R)
  have e₂ := Y.gauss.mean.congr fun y => RankLattice.rk_sup_add_inf ((Lin.Sub.pi (A · y)).comap .fst) R
  have e₃ := exact (Γ fun y => (Lin.Sub.pi (A · y)).comap .fst ⊓ R)
  have e₄ := RankLattice.rk_sup_add_inf (Γ fun y => (Lin.Sub.pi (A · y)).comap .fst) (Γ fun _ => R)
  simp (disch := fun_prop) only [relImage, excess_of_ge₂ le_top, Weight.map_sub, Weight.map_add, Weight.map_sum, rk_top, fst, rk_pi, mean_const,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_sum, Nat.card_prod, Nat.card_unique, Finset.card_univ, ← Nat.card_eq_fintype_card,
    nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one] at h₅ l₁ l₂ e₁ e₂ ⊢
  linear_combination h₁ + h₂ + h₃ + h₄ + h₅ + l₁ + l₂ + c * e₁ + c * e₂ - e₃ - e₄

end Sections
end SteinbergForms.Canonical.PairedFactors

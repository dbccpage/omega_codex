import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Cores.InitialGerms
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Generation.Lines

namespace SteinbergForms.Canonical.Folding.Cores
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors
open SteinbergRankThree (Bop)
open Cover.Lengths (sections Reads value)
open Filling.Divisor (std deg volume)
open SteinbergForms.Atom (rg range_mul_eq_image)
open Lin.Map (mem_image mem_preimage image_le_iff image_mono image_comp)
open Finset (univ mem_univ)
variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K}
variable {X : Target Y} {σ : Scales} {ι μ α : Type} [Finite ι] [Finite μ] {u v w : Fin 2 → ℝ} {b τ : ℝ} {U : Set Site} {B : Y.Pt → K.Sub Unit} {O : Set X.G} {ψ : Cell X.G}

namespace Expr
variable {A A' : Y.Pt → K.Sub ι} {C : Y.Pt → K.Sub μ}

theorem relImage (h : Expr X O A) (S : K.Sub (ι ⊕ μ)) : Expr X O fun y => S.relImage (A y) :=
  have ⟨κ, f, T, ψ, R, m, e⟩ := h; ⟨κ, f, T, ψ, S.relComp R, m, fun y => by rw [relImage_relComp, e]⟩

protected theorem map (h : Expr X O A) (f : Mat ι μ) : Expr X O fun y => (A y).map f := by simpa only [relImage_relOfMat] using h.relImage (relOfMat f)

theorem preimage (h : Expr X O A) (f : K.Map μ ι) : Expr X O fun y => f.preimage (A y) := by simpa only [relImage_relSymm] using! h.relImage f.graph.relSymm

protected theorem comap (h : Expr X O A) (f : Mat μ ι) : Expr X O fun y => (A y).comap f := by simpa using h.preimage (.ofMat f)

protected theorem prod (a : Expr X O A) (c : Expr X O C) : Expr X O fun y => (A y).prod (C y) := by
  obtain ⟨α, _, T, ψ, R, f, a⟩ := a
  obtain ⟨κ, _, N, χ, S, g, c⟩ := c
  refine ⟨α ⊕ κ, inferInstance, Sum.elim T N, Sum.elim ψ χ, (R.relProd S).relComp (relOfMat (.pull (Equiv.sumProdDistrib α κ Unit))).relSymm, Sum.rec f g, fun y => ?_⟩
  have : (Stalk.block (Sum.elim T N) (Sum.elim ψ χ) (X.pt y)).comap (.pull (Equiv.sumProdDistrib α κ Unit)) = (Stalk.block T ψ (X.pt y)).prod (Stalk.block N χ (X.pt y)) := by
    ext; simp [Stalk.block]
  rw [relImage_relComp, relImage_relSymm, relPreimage_relOfMat, this, relImage_relProd, a, c]

protected theorem const (Z : K.Sub ι) : Expr X O fun _ => Z :=
  ⟨Empty, inferInstance, Empty.elim, Empty.elim, .prod ⊤ Z, nofun, fun _ => by ext; simpa [mem_relImage, Lin.Sub.Rel] using fun _ => ⟨0, zero_mem _⟩⟩

protected theorem sup (a : Expr X O A) (b : Expr X O A') : Expr X O fun y => A y ⊔ A' y := by simpa only [← Lin.Sub.sup_eq_map] using (a.prod b).map (.fst + .snd)

protected theorem inf (a : Expr X O A) (b : Expr X O A') : Expr X O fun y => A y ⊓ A' y := by convert (a.prod b).comap (.pull (Sum.elim id id)); ext; simp

theorem finsetInf {A : α → Y.Pt → K.Sub ι} (h : ∀ a, Expr X O (A a)) (s : Finset α) : Expr X O fun y => s.inf (A · y) := by
  induction s using Finset.cons_induction with
  | empty => exact .const ⊤
  | cons a s _ ih => simpa only [Finset.inf_cons] using (h a).inf ih

theorem finsetSup {A : α → Y.Pt → K.Sub ι} (h : ∀ a, Expr X O (A a)) (s : Finset α) : Expr X O fun y => s.sup (A · y) := by
  induction s using Finset.cons_induction with
  | empty => exact .const ⊥
  | cons a s _ ih => simpa only [Finset.sup_cons] using (h a).sup ih

protected theorem pow (h : Expr X O B) : Expr X O fun y => (B y).pow ι := by
  have := Fintype.ofFinite ι
  convert finsetInf (fun i : ι => h.comap (.pull fun _ => i)) univ; ext; simp [mem_pow]

theorem kernel {T} (f : X.V.Fits T ψ) (l : ψ.supp ⊆ O) : Expr X O fun y => T.K (X.pt y) ψ := by
  convert Expr.comap (X := X) (O := O) (A := fun y => Stalk.block (fun _ : Unit => T) (fun _ => ψ) (X.pt y))
    ⟨Unit, inferInstance, fun _ => T, fun _ => ψ, relOfMat 1, fun _ => ⟨f, l⟩, by simp⟩ (.pull fun _ => ())
  ext; simp [Stalk.block]

end Expr

theorem fam_kernel (ℓ : Line X U B w b τ) (far : Disjoint Y.sites U) : Fam Y U ℓ.kernel :=
  .of (by simpa only [relImage_relSymm] using! (Reads.const (On.compl (Class.relSymm _ ℓ.on_f) far)).relImage (ℓ.fam_ker far).pow.reads)
    fun y => Class.HasMap.preimage ℓ.on_f ((ℓ.fam_ker far).pow.on y)

def trueLine (ℓ : Line X U B w b τ) (far : Disjoint Y.sites U) : Line X U ℓ.kernel w b τ := { ℓ with fam := fam_kernel ℓ far, le _ := le_rfl }

theorem line_count (packs : X.Packs σ.div) (ℓ : Line X U B w b τ) (far : Disjoint Y.sites U) (p : Width.Pos v) (q : 0 ≤ w) (l : ∀ i, τ ≤ v i) :
    exc (Y.frame (σ.div v)) (sections Y _ ℓ.kernel) ≤ b * rk (Y.frame (σ.div (v + w))) := Generate.line_count packs (trueLine ℓ far) far p q l

theorem pad_count (packs : X.Packs σ.div) (ℓ : Line X U B w b τ) (far : Disjoint Y.sites U) (r : Reader X) {g : Equiv.Perm Site} (f : X.V.Fits r.R ψ)
    (off : Disjoint (Y.sites ∪ U) (g '' r.R.sites)) (p : Width.Pos v) (q : 0 ≤ w) (l : ∀ i k, τ + X.V.bound * ψ.peak i ≤ v k)
    (le : ∀ i, v i + w i + r.R.width i + X.V.bound * ψ.peak i ≤ u i) :
    exc (Y.frame (σ.div v)) (sections Y _ (r.pad g ψ ℓ.kernel)) ≤ b * (r.R.unit * ψ.area) * rk (Y.frame (σ.div u)) := by
  refine le_of_forall_pos_le_add fun e pe => ?_
  obtain ⟨C, pC, robust⟩ := Generate.exists_sections_semicontinuous ((fam_kernel ℓ far).inl.sup (r.fam_Z f (off.mono_left le_sup_left)).inr.pow) (ℓ.countable.union (r.R.countable.image g)) (σ.div v) (half_pos pe)
  obtain ⟨δ, pδ, small⟩ := exists_pos_mul_lt (half_pos pe) C
  obtain ⟨x, near, mem⟩ := (((X.near f pδ).filter_mono nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT ℓ.pos)).exists
  obtain ⟨L⟩ := Generate.line_pad (trueLine ℓ far) r f off mem (v := u - v) (τ' := ⨅ i, v i) (fun i => by rw [Pi.sub_apply]; linarith [le i]) (le_ciInf <| l ·)
  have k := Generate.line_count packs L (far.union_right (off.mono_left le_sup_left)) p (fun i => by
    have := mul_nonneg X.bound_pos.le (ψ.peak_nonneg i); have := q i
    simp only [Pi.sub_apply, Pi.zero_apply] at *; linarith [le i, r.R.width_pos i]) (ciInf_le (Finite.bddBelow_range _))
  rw [show rk (Y.frame (σ.div (v + (u - v)))) = rk (Y.frame (σ.div u)) by rw [add_sub_cancel]] at k
  have close := robust L.fam (Class.top _)
  grw [Y.gauss.mean.mono (g := fun _ => δ) fun y => le_trans (by
    grw [excess_le_dist₂, Reader.pad, dist_sup_sup]; simp only [pow_unit, Emb.dist_eq, Reader.Z]; grw [dist_sup_sup]; simp) (near (X.pt y)).le, Map.mean_const,
    inf_eq_left.2 (by simp), show rk (⊤ : K.Sub Unit) = 1 by simp] at close
  exact (excess_triangle₄ ..).trans (add_le_add k (close.trans (by linarith)))

theorem expr_pad (ℓ : Line X U B w b τ) (small : ∀ j, (ℓ.χ j).supp ⊆ O) {D} (p : X.Pack v D) (f : X.V.Fits p.R ψ) (l : ψ.supp ⊆ O) :
    Expr X O fun y => ℓ.kernel y ⊔ p.Z ψ y :=
  ((Expr.finsetSup (fun j => .kernel (X.lower (ℓ.fits j) ℓ.d) ((Cell.supp_subset (Cell.lower_le_self ..)).trans (small j))) univ).pow.preimage ℓ.f).sup ((Expr.kernel f l).sup (.const _))

end SteinbergForms.Canonical.Folding.Cores

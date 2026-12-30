import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants
import Gln.GaussianModel.Foundations.Classes.LinearRelations

namespace Maass.Remote
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Equiv
variable {L Ω M : Lin} [Tensor L] [Tensor Ω] [Tensor M] {ι κ μ ν : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν]
  (j : SitedFieldEmbedding L Ω) (i : SitedFieldEmbedding L M) (R : Set Site)

def Below (X : Ω.Sub ι) (X' : M.Sub ι) : Prop := ∀ Z : L.Sub ι, On Rᶜ Z → rk (X ⊓ j Z) ≤ rk (X' ⊓ i Z)

structure Both (X : Ω.Sub ι) (X' : M.Sub ι) (Y : Ω.Sub κ) (Y' : M.Sub κ) : Prop where
  out : Below j i R (X.prod Y) (X'.prod Y')

variable {j i R} {X X₁ : Ω.Sub ι} {X' X₁' : M.Sub ι} {Y : Ω.Sub κ} {Y' : M.Sub κ} {g : Perm Site}

theorem off_perm (o : On Rᶜ X) (f : ∀ s ∈ R, g s = s) : On Rᶜ (perm g X) := by
  simpa only [g.image_compl, Site.image_of_fix f] using On.image o g

theorem inv_fix (f : ∀ s ∈ R, g s = s) : ∀ s ∈ R, g⁻¹ s = s := fun s m => Perm.inv_eq_iff_eq.2 (f s m).symm

theorem _root_.GaussianFoundations.Packs.comap_inl {Ψ : L.Sub (ι ⊕ κ)} {Q} (p : Packs Ψ Q) : Ψ.comap .inl = ⊥ := by
  rw [← relPreimage_bot, eq_bot_iff]; intro x m
  obtain ⟨y, z, r⟩ := mem_relPreimage.1 m
  exact (p.zero_iff r).2 z

theorem _root_.GaussianFoundations.Packs.relSymm_comap_inl {Ψ : L.Sub (ι ⊕ κ)} {Q} (p : Packs Ψ Q) : Ψ.relSymm.comap .inl = ⊥ := by
  rw [← relPreimage_bot, eq_bot_iff]; intro x m
  obtain ⟨y, z, r⟩ := mem_relPreimage.1 m
  exact (p.zero_iff (rel_relSymm.1 r)).1 z

theorem pack_eq_relImage (Ψ : L.Sub (ι ⊕ κ)) (X) : pack Ψ X = Ψ.relImage X := by rw [pack, inf_comm]; rfl
theorem unpack_eq_relImage (Ψ : L.Sub (ι ⊕ κ)) (X) : unpack Ψ X = Ψ.relSymm.relImage X := by rw [relImage_relSymm, unpack, inf_comm]; rfl

namespace Below

theorem rk_le (h : Below j i R X X') : rk X ≤ rk X' := by simpa using h ⊤ (Class.top _)

theorem mono (h : Below j i R X X') (l : X₁ ≤ X) (l' : X' ≤ X₁') : Below j i R X₁ X₁' := fun Z o => by grw [l, h Z o, l']

protected theorem perm (h : Below j i R X X') (f : ∀ s ∈ R, g s = s) : Below j i R (perm g X) (perm g X') := fun Z o => by
  rw [← (perm g⁻¹).rk_eq, ← (perm g⁻¹).rk_eq (_ ⊓ i Z)]
  simpa only [Hom.map_inf, perm_inv_perm, SitedFieldEmbedding.map_perm] using h _ (off_perm o (inv_fix f))

protected theorem relImage (h : Below j i R X X') {Ψ : L.Sub (ι ⊕ κ)} (o : On Rᶜ Ψ) (n : Ψ.comap .inl = ⊥) :
    Below j i R ((j Ψ).relImage X) ((i Ψ).relImage X') := fun Z z => by
  have key {N : Lin} [Tensor N] (σ : SitedFieldEmbedding L N) (X : N.Sub ι) :
      rk ((σ Ψ).relImage X ⊓ σ Z) = rk (X ⊓ σ ((Ψ ⊓ Z.comap .snd).map .fst)) + rk ((Ψ ⊓ Z.comap .snd).comap .inr) := by
    have e : (σ Ψ).relImage X ⊓ σ Z = (σ (Ψ ⊓ Z.comap .snd)).relImage X := by ext; simp; grind
    rw [e, rk_relImage, ← Hom.map_comap, ← Hom.map_comap, ← Hom.map_map, comap_inf .inl, n, σ.rk_eq]; simp
  rw [key, key]; grw [h _ (by in_class)]

protected theorem comap (h : Below j i R X X') (f : Mat κ ι) : Below j i R (X.comap f) (X'.comap f) := by
  simpa using h.relImage (Ψ := (relOfMat f).relSymm) (Class.relSymm _ (Class.relOfMat _)) (by simp [← relPreimage_bot])

protected theorem left [IsRich L] (c : R.Countable) (h : Below j i R X X') (κ : Type) [Finite κ] [Nonempty κ] :
    Below j i R (X.left κ) (X'.left κ) := fun Z z => by
  obtain ⟨S, cS, l, o, o', oz⟩ := Site.exists_large ((Site.eventually_subset c).and ((eventually_on X).and ((eventually_on X').and (eventually_on Z))))
  obtain ⟨Φ, p, -, q⟩ := (rich_top (Ω := L)).ample.exists_packing κ cS
  have key {N : Lin} [Tensor N] (σ : SitedFieldEmbedding L N) {X : N.Sub ι} (o : On S X) :
      rk (X ⊓ σ (pack (packAlong ι Φ) Z)) = rk (X.left κ ⊓ σ Z) / Nat.card κ := by
    have p := p.hom σ.toHom; have oz := σ.on oz; have q := σ.on q
    rw [← p.rk_packAlong (On.indep_compl (by in_class) q), (p.along ι).pack_inf, p.pack_left (On.indep_compl o q)]; simp
  have := h _ (Class.pack _ (Class.packAlong _ (On.mono q (Set.compl_subset_compl.2 l))) z)
  rwa [key j o, key i o', div_le_div_iff_of_pos_right (by exact_mod_cast Nat.card_pos)] at this

theorem rk_map_le (h : Below j i R X X') (r : rk X' = rk X) (f : Mat ι κ) : rk (X'.map f) ≤ rk (X.map f) := by
  have := h (ker f) (by in_class); simp only [Hom.map_comap, Lax.map_bot] at this
  linarith [rk_exact f X, rk_exact f X']

theorem both [IsRich L] (c : R.Countable) (h : Below j i R X X') : Both j i R X X' X X' := by
  have e {N : Lin} (X : N.Sub ι) : (X.left Bool).comap (.pull fun p => bif p.2 then .inr p.1 else .inl p.1) = X.prod X := by ext; simp
  exact ⟨e X ▸ e X' ▸ (h.left c Bool).comap _⟩

theorem of_near (h : ∀ ε > 0, ∃ X₁ X₁', Below j i R X₁ X₁' ∧ dist X X₁ < ε ∧ dist X' X₁' < ε) : Below j i R X X' := fun Z z => by
  have c : IsClosed {p : Ω.Sub ι × M.Sub ι | rk (p.1 ⊓ j Z) ≤ rk (p.2 ⊓ i Z)} := isClosed_le (by fun_prop) (by fun_prop)
  refine c.closure_subset (a := (X, X')) (Metric.mem_closure_iff.2 fun ε p => ?_)
  obtain ⟨A, B, b, d⟩ := h ε p
  exact ⟨(A, B), b Z z, max_lt d.1 d.2⟩

end Below

namespace Both
variable (h : Both j i R X X' Y Y')
include h

theorem symm : Both j i R Y Y' X X' := by
  have e {N : Lin} (X : N.Sub ι) (Y : N.Sub κ) : (X.prod Y).comap (.pull Sum.swap) = Y.prod X := by ext; simp [and_comm]
  exact ⟨e X Y ▸ e X' Y' ▸ h.out.comap _⟩

theorem mono (l : X₁ ≤ X) (l' : X' ≤ X₁') : Both j i R X₁ X₁' Y Y' :=
  ⟨h.out.mono (inf_le_inf_right _ (comap_mono _ l)) (inf_le_inf_right _ (comap_mono _ l'))⟩

theorem below : Below j i R X X' := by
  have e {N : Lin} (X : N.Sub ι) (Y : N.Sub κ) : (X.prod Y).comap .inl = X := by ext; simp
  exact e X Y ▸ e X' Y' ▸ h.out.comap _

protected theorem perm (f : ∀ s ∈ R, g s = s) : Both j i R (perm g X) (perm g X') (perm g Y) (perm g Y') := ⟨by simpa using h.out.perm f⟩

protected theorem relImage {Ψ : L.Sub (ι ⊕ μ)} (o : On Rᶜ Ψ) (n : Ψ.comap .inl = ⊥) : Both j i R ((j Ψ).relImage X) ((i Ψ).relImage X') Y Y' := by
  refine ⟨?_⟩
  have := h.out.relImage (Ψ := Ψ.relProd (relOfMat (1 : Mat κ κ))) (Class.relProd _ o (Class.relOfMat _)) <| by
    rw [← relPreimage_bot, eq_bot_iff] at n ⊢; intro x m
    obtain ⟨_, rfl, r⟩ := mem_relPreimage.1 m
    obtain ⟨a, b⟩ := rel_relProd.1 r
    exact funext (Sum.rec (congrFun (n (mem_relPreimage.2 ⟨0, rfl, a⟩))) (by simpa [funext_iff] using b))
  simpa using this

protected theorem comap (f : Mat μ ι) : Both j i R (X.comap f) (X'.comap f) Y Y' := by
  simpa using h.relImage (Ψ := (relOfMat f).relSymm) (Class.relSymm _ (Class.relOfMat _)) (by simp [← relPreimage_bot])

protected theorem pack {Ψ : L.Sub (ι ⊕ μ)} {Q} (o : On Rᶜ Ψ) (p : Packs Ψ Q) : Both j i R (pack (j Ψ) X) (pack (i Ψ) X') Y Y' := by
  simpa only [pack_eq_relImage] using h.relImage o p.comap_inl

protected theorem left [IsRich L] (c : R.Countable) (μ : Type) [Finite μ] [Nonempty μ] : Both j i R (X.left μ) (X'.left μ) Y Y' := by
  have e {N : Lin} (X : N.Sub ι) (Y : N.Sub κ) : ((X.prod Y).left μ).comap (.pull fun p => p.1.map (·, p.2) id) = (X.left μ).prod Y := by
    ext; simp [forall_and]
  exact ⟨e X Y ▸ e X' Y' ▸ (h.out.left c μ).comap _⟩

protected theorem turn [IsRich L] (c : R.Countable) {Θ} (o : On Rᶜ Θ) (p : IsPacking Θ) : Both j i R (turn (j Θ) X) (turn (i Θ) X') Y Y' := by
  simpa [turn] using (h.left c Unit).pack (Class.packAlong _ o) (p.along ι)

omit h

theorem excess_le_excess_of_rank_eq (h : Both j i R X X' X₁ X₁') (r : rk X' = rk X) : exc X' X₁' ≤ exc X X₁ := by
  have e {N : Lin} (X Y : N.Sub ι) : (X.prod Y).comap (.pair 1 1) = X ⊓ Y := by ext; simp
  have := (h.out.comap (.pair (1 : Mat ι ι) 1)).rk_le
  rw [e, e] at this; rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith

theorem le (h : Both j i R X X' X₁ X₁') (r : rk X' = rk X) (l : X ≤ X₁) : X' ≤ X₁' :=
  excess_eq_zero₂.1 (((h.excess_le_excess_of_rank_eq r).trans (excess_eq_zero₂.2 l).le).antisymm (exc_nonneg ..))

theorem dist_le (h : Both j i R X X' X₁ X₁') (r : rk X' = rk X) (r₁ : rk X₁' = rk X₁) : dist X' X₁' ≤ dist X X₁ := by
  rw [dist_eq_two_mul_excess, dist_eq_two_mul_excess]; linarith [h.excess_le_excess_of_rank_eq r]

theorem cancel [IsRich L] (c : R.Countable) {x z : Ω.Sub Unit} {x' z' : M.Sub Unit} (h : Both j i R (x ⊓ z) (x' ⊓ z') Y Y') {Φ : L.Sub (μ ⊕ Unit)}
    (p : IsPacking Φ) (o : On Rᶜ Φ) (l : j (packBase Φ) ≤ z) (a : Indep (j Φ) x) (a' : Indep (i Φ) x') : Both j i R x x' Y Y' := by
  have := p.nonempty
  have e {N : Lin} (x : N.Sub Unit) : (x.left μ).comap (.pull Prod.snd) = x.pow μ := by ext; simp
  refine (((h.left c μ).comap (.pull Prod.snd)).pack o p.packs).mono ?_ ?_ <;> rw [e]
  · have q := (p.hom j.toHom).packs
    refine le_trans ?_ (pack_mono (X := x.pow μ ⊓ (packBase (j Φ)).pow μ) fun v m => ?_)
    · rw [q.pack_inf_base, q.pack_pow a]; exact fun v m => mem_pow.2 fun _ => m
    · exact mem_pow.2 fun k => ⟨mem_pow.1 m.1 k, l (by simpa using mem_pow.1 m.2 k)⟩
  · refine (pack_mono (X := (x' ⊓ z').pow μ) (X' := x'.pow μ) fun v m => mem_pow.2 fun k => (mem_pow.1 m k).1).trans ?_
    rw [(p.hom i.toHom).packs.pack_pow a']; exact fun v m => mem_pow.1 m ()

end Both
end Maass.Remote

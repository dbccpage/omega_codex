import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.Points.Complement
import Gln.GaussianModel.Foundations.Nullstellensatz.Spectral.Measure
import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Main
import Gln.GaussianModel.MaassForms.RichFields.Subfield

noncomputable section

namespace SteinbergRankThree.Descent.Matrices.Points

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass Lin.Sub Equiv Set Spectrum

variable {K F L M : Lin} [Tensor K] [Tensor F] [Sited L] [Sited M] {α ι κ : Type} [Finite α] [Finite ι] [Finite κ] {x : L.Sub κ} {j : SitedFieldEmbedding K L}

def singletonFamily₂ (x : L.Sub κ) : Family (κ ≃ Fin ·) L := fun _ e => x.reindex e

abbrev members (j : SitedFieldEmbedding K L) (x : L.Sub κ) := (Family.ofEmb j.toEmb).join (singletonFamily₂ x)

theorem map_members {φ : Lax L M} {i : SitedFieldEmbedding K M} (h : ∀ n (X : K.Sub (Fin n)), i X = φ (j X)) :
    (fun n a => φ (members j x n a)) = members i (φ x) := by
  funext n a; cases a <;> simp [singletonFamily₂, h]

def Commutes (x : L.Sub κ) : Prop := ∃ k, Indep x (perm k x) ∧ rk x ^ 2 ≤ rk (x.tens (perm k x))

theorem indep_emb (σ : SitedFieldEmbedding L M) {y : L.Sub ι} : Indep (σ x) (σ y) ↔ Indep x y := by simp [Indep]

theorem commutes_emb (σ : SitedFieldEmbedding L M) : Commutes (σ x) ↔ Commutes x := exists_congr fun k => by
  rw [← σ.map_perm, indep_emb, σ.rk_eq, ← σ.rk_eq (x.tens _)]; simp only [tens, Hom.map_inf, Lax.map_left, Lax.map_right]

theorem Commutes.le (h : Commutes x) {g} (i : Indep x (perm g x)) : rk x ^ 2 ≤ rk (x.tens (perm g x)) := by
  obtain ⟨k, ⟨S, a, b⟩, h⟩ := h
  obtain ⟨S', a', b'⟩ := i
  obtain ⟨T, l, t, o⟩ := On.exists_countable (On.inter (On.inter a (on_perm.1 b)) (On.inter a' (on_perm.1 b')))
  obtain ⟨u, f, e⟩ := Site.exists_glue₂ t (t.image g) 1 (k * g⁻¹) (disjoint_right.2 (forall_mem_image.2 fun s m n => (l m).2.2 (l n).2.1))
    (disjoint_right.2 (forall_mem_image.2 (forall_mem_image.2 fun s m n => (l m).1.2 (l (by simpa using n)).1.1)))
  rwa [← (perm u).rk_eq (x.tens _), perm_tens, On.fixed o f, ← perm_mul, On.congr o (h := k) fun s m => by simpa using e _ ⟨s, m, rfl⟩]

theorem rk_tens_comm (X : L.Sub ι) (Y : L.Sub κ) : rk (X.tens Y) = rk (Y.tens X) := by
  rw [← rk_reindex (prodComm ι κ)]; congr 1; ext; simp [and_comm]

theorem free_pi {A : α → L.Sub κ} (h : ∀ a, Free (A a)) : Free (Lin.Sub.pi A) := fun ι _ X i => by
  classical
  have := Fintype.ofFinite α
  have d (a) : Indep (A a) X := by
    rw [show A a = (Lin.Sub.pi A).comap (.of fun x p => if p.1 = a then x p.2 else 0) by
      ext; simpa using ⟨fun h b => by split_ifs with e <;> simp [e, h], fun h => by simpa using h a⟩]
    exact (Apart X).comap i
  rw [← rk_reindex (prodAssoc ..), show ((Lin.Sub.pi A).tens X).reindex (prodAssoc ..) = .pi fun a => (A a).tens X by
    ext; simpa [forall_and] using fun _ => forall_comm]
  simp [h _ (d _), Finset.sum_mul]

theorem tens_le_of_isCompl {Z : L.Sub κ} (z : Free Z) (c : IsCompl x Z) {X : L.Sub ι} (i : Indep x X) : rk (x.tens X) ≤ rk x * rk X := by
  wlog d : Indep Z X generalizing X
  · obtain ⟨S, T, s, t, d, a, b⟩ := i.exists_countable
    obtain ⟨R, r, o⟩ := exists_on Z
    obtain ⟨g, f, e⟩ := exists_copy s t r d
    have := this (On.fixed a f ▸ i.perm g) (On.indep o (On.image b g) e)
    rw [← (perm g).rk_eq, perm_tens, On.fixed a f]; simpa
  have e := rk_sup_add_inf (x.tens X) (Z.tens X)
  have k : rk (x.tens X ⊔ Z.tens X) ≤ rk (X.right κ) := rk_mono (sup_le inf_le_right inf_le_right)
  rw [tens_inf_tens, c.inf_eq_bot, z d, (isCompl_iff_rk.1 c).1] at e
  simp only [rk_right, bot_tens, rk_bot] at k e; linarith

theorem isModule (s : Scalars j) {Z : K.Sub κ} (c : IsCompl x (j Z)) (h : Commutes x) : (members j x).IsModule j := by
  refine ⟨s.packings, fun _ X => ⟨.inl X, rfl⟩, ?_, ?_⟩
  · rintro n (a | a) ι _ X i
    · exact (s.free a i).le
    simpa [singletonFamily₂, rk_reindex_tens] using tens_le_of_isCompl (s.free Z) c (indep_of_reindex i)
  rintro n a m (b | b) g i
  · simpa using (s.free b).perm g i
  obtain a | a := a
  · rw [rk_tens_comm, mul_comm]; simpa using s.free a i.symm
  simp only [Family.join_inr, singletonFamily₂, Lax.map_reindex, rk_reindex_tens, rk_tens_reindex, rk_reindex] at i ⊢
  replace i := indep_of_reindex (indep_of_reindex i).symm
  rw [rk_tens_comm]; exact le_antisymm (by simpa using tens_le_of_isCompl (s.free Z) c i) (sq (rk x) ▸ h.le i)

theorem exists_amalgam {Ω : Lin} [Tensor Ω] [Complete Ω] [Complete K] [IsRich K] [Complete F] [IsRich F] (e : SitedFieldEmbedding K F) (m : SitedFieldEmbedding F Ω) {X : Ω.Sub κ}
    (flat : Flat (m.comp e) (singletonFamily₂ X)) (o : old (m.comp e).range X) :
    ∃ (c : FlatAmalgam e) (Y : c.N.Sub κ) (u : SitedFieldEmbedding c.E Ω), u.comp c.right = m ∧ u (c.left Y) = X := by
  have l : (m.comp e).range ≤ m.range := (SitedFieldEmbedding.range_le _).2 fun _ _ _ => m.range_self _
  let N := (m.comp e).range ⊔ .single X; let E := m.range ⊔ .single X
  have : IsRich N.lin := ((SitedFieldEmbedding.rich_range _).hasPackingsAndSwaps_of_le_of_le le_sup_left (sup_le le_baseConstantPart (by simpa))).isRich_lin
  have : IsRich E.lin := (m.rich_range.hasPackingsAndSwaps_of_le_of_le le_sup_left (sup_le le_baseConstantPart (SubField.single_le.2 (auxiliaryOperator_mono l o)))).isRich_lin
  obtain ⟨Y, y⟩ := N.exists_incl (SubField.sup_right (SubField.single_self X))
  let b := (m.comp e).codRestrict N fun _ _ _ => SubField.sup_left (SitedFieldEmbedding.range_self ..)
  have c : N.incl.comp b = m.comp e := by ext1; simp [b]
  have f : FlatExt b := Flat.generated (σ := N.incl) (c ▸ flat) fun n Z => by
    refine SubField.mono (sup_le_sup (c ▸ le_rfl) (SubField.single_le.2 ?_)) (N.incl_mem Z)
    exact (mem_toFin _).1 ((singletonFamily₂ X).mem_field _ _)
  exact ⟨⟨N.lin, E.lin, b, SubField.inclusion (sup_le_sup_right l _), m.codRestrict E fun _ _ _ => SubField.sup_left (m.range_self _), f,
    SitedFieldEmbedding.ext fun _ _ _ => E.incl.eq_iff.1 (by simp [b, -Emb.eq_iff])⟩, Y, E.incl, by ext1; simp, by simpa⟩

end SteinbergRankThree.Descent.Matrices.Points

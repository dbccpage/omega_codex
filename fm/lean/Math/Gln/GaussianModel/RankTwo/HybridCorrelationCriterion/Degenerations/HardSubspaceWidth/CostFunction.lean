import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.HardSubspaceWidth.CostMonotonicity

noncomputable section
namespace RankTwoForms.Hybrid.Narrow
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Finset

variable {Ω : Lin} [Tensor Ω] {K F : SubField Ω} {ι κ J : Type} [Finite ι] [Finite κ] [Nonempty ι] [Nonempty κ] [Fintype J] {Y Y' C C' : Ω.Sub ι} {N A Q : Ω.Sub Unit}

variable (K F) in
structure Cost where
  unit : Ω.Sub Unit → ℝ
  is : IsCorankMultiplicativeCost K F.toClass unit
  unit_perm (g) {A} : F A → unit (perm g A) = unit A

namespace Cost
variable (c : Cost K F)

@[irreducible] def toFun {ι : Type} [Finite ι] [Nonempty ι] (Y : Ω.Sub ι) : ℝ := Nat.card ι * c.unit (pack (exists_indep_packing c.is.rich ι Y).choose Y)

instance : CoeFun (Cost K F) fun _ => ∀ {ι : Type} [Finite ι] [Nonempty ι], Ω.Sub ι → ℝ := ⟨@toFun Ω _ K F⟩

def sys (X : Sys Ω) : ℝ := c (X.source ⊓ X.kernel) / X.rank

include c in
omit [Nonempty ι] in
theorem le (h : K C) : F C := c.is.le h

theorem nonneg (Y : Ω.Sub ι) : 0 ≤ c Y := by unfold toFun; exact mul_nonneg (Nat.cast_nonneg _) (c.is.nonneg _)

variable [Complete Ω]

theorem eq {Φ} (p : IsPacking Φ) (k : K Φ) (y : F Y) (i : Indep Y Φ) : c Y = Nat.card ι * c.unit (pack Φ Y) := by
  have ⟨q, d, j⟩ := (exists_indep_packing c.is.rich ι Y).choose_spec
  unfold toFun; rw [c.is.pack_congr y p q k d i j]

theorem pow (a : F A) : c (A.pow ι) = Nat.card ι * c.unit A := by
  obtain ⟨Φ, p, k, i⟩ := exists_indep_packing c.is.rich ι A
  rw [c.eq p k (Class.pow _ a) (by sites), p.packs.pack_pow i.symm, Cut.pow_unit]

theorem eq_unit (a : F A) : c A = c.unit A := by simpa using c.pow (ι := Unit) a

theorem const (y : K Y) : c Y = 0 := by
  obtain ⟨Φ, p, k, i⟩ := exists_indep_packing c.is.rich ι Y
  rw [c.eq p k (c.le y) i, c.is.const (Class.pack _ k y), mul_zero]

theorem map_perm (g) (y : F Y) : c (perm g Y) = c Y := by
  obtain ⟨Φ, p, k, i⟩ := exists_indep_packing c.is.rich ι Y
  rw [c.eq p k y i, c.eq (p.perm g) (by simpa) (by simpa) (i.perm g), ← Hom.map_pack, c.unit_perm g (Class.pack _ (c.le k) y)]

theorem sys_eq (n : K N) (a : F A) : c.sys (Maass.sys N A) = c (N ⊓ A) / exc N A := by
  obtain ⟨g, e, f⟩ := Sys.exists_perm N A
  rw [sys, e, f, ← Hom.map_inf, c.map_perm g (Class.inf _ (c.le n) a), Sys.rank_sys]

theorem submodular (y : F Y) (y' : F Y') : c (Y ⊔ Y') + c (Y ⊓ Y') ≤ c Y + c Y' := by
  obtain ⟨Φ, p, k, i⟩ := exists_indep_packing c.is.rich ι (Y.prod Y')
  have ⟨i, j⟩ := Change.indep_prod.1 i
  rw [c.eq p k y i, c.eq p k y' j, c.eq p k (Class.sup _ y y') (i.sup_left j), c.eq p k (Class.inf _ y y') (i.inf_left j), p.packs.pack_inf, p.packs.pack_sup i.base j.base,
    ← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (c.is.submodular (Class.pack _ (c.le k) y) (Class.pack _ (c.le k) y')) (Nat.cast_nonneg _)

theorem relImage {R : Ω.Sub (ι ⊕ κ)} (r : K R) (y : F Y) : c (R.relImage Y) ≤ c Y := by
  obtain ⟨Φ, p, k, i⟩ := exists_indep_packing c.is.rich ι Y
  obtain ⟨Ψ, q, d, j⟩ := exists_indep_packing c.is.rich κ (R.relImage Y)
  rw [c.eq p k y i, c.eq q d (Class.relImage _ (c.le r) y) j]
  exact c.is.pack_le ⟨R, r, rfl⟩ y p q k d i j

theorem map_le (f : Mat ι κ) (y : F Y) : c (Y.map f) ≤ c Y := by simpa using c.relImage (R := relOfMat f) (by simp) y

theorem inf_pow (y : F Y) (q : K Q) (i : Indep Y Q) : c (Y ⊓ Q.pow ι) = rk Q * c Y := by
  obtain ⟨Φ, p, k, j⟩ := exists_indep_packing c.is.rich ι (Y.prod Q)
  have ⟨a, b⟩ := Change.indep_prod.1 j
  rw [c.eq p k y a, c.eq p k (Class.inf _ y (Class.pow _ (c.le q))) (by sites), p.packs.pack_inf_pow b.symm, Cut.pow_unit,
    c.is.inf (Class.pack _ (c.le k) y) q (by sites), mul_left_comm]

theorem cut (y : F Y) (k : K C) : c (Y ⊔ C) + c (Y ⊓ C) ≤ c Y := by simpa [c.const k] using c.submodular y (c.le k)

theorem inf_le (y : F Y) (k : K C) : c (C ⊓ Y) ≤ c Y := inf_comm Y C ▸ (le_add_of_nonneg_left (c.nonneg _)).trans (c.cut y k)

theorem mono (y : F Y) (k : K C) (k' : K C') (l : C ≤ C') : c (C ⊓ Y) ≤ c (C' ⊓ Y) := by simpa [← inf_assoc, l] using c.inf_le (Class.inf _ (c.le k') y) k

theorem sup_of_disjoint (y : F Y) (y' : F Y') (w : K C) (w' : K C') (l : Y ≤ C) (l' : Y' ≤ C') (d : Disjoint C C') : c (Y ⊔ Y') = c Y + c Y' := by
  have s := Class.sup _ y y'
  have h := c.cut s w
  have g := c.inf_le (Class.sup _ s (c.le w)) w'
  rw [sup_inf_assoc_of_le _ l, (d.mono_right l').symm.eq_bot, sup_bot_eq] at h
  rw [show C' ⊓ (Y ⊔ Y' ⊔ C) = Y' by rw [inf_comm, sup_right_comm, sup_of_le_right l, sup_comm, sup_inf_assoc_of_le _ l', d.eq_bot, sup_bot_eq]] at g
  linarith [c.submodular y y', c.nonneg (Y ⊓ Y')]

theorem mix {W : Maass.Partition Ω J} (w : W.In K.toClass) {Y : J → Ω.Sub ι} (y : ∀ j, F (Y j)) : c (W.mix Y) = ∑ j, c (Y j ⊓ (W j).pow ι) := by
  have y j := Class.inf _ (y j) (c.le (Class.pow _ (w j)))
  unfold Partition.mix
  induction (univ : Finset J) using Finset.cons_induction with
  | empty => simpa using c.const K.bot
  | cons j s n h =>
    rw [sup_cons, sum_cons, ← h]
    refine c.sup_of_disjoint (C' := (s.sup W).pow ι) (y j) (Class.finsetSup _ fun j _ => y j) (Class.pow _ (w j))
      (Class.pow _ (Class.finsetSup _ fun j _ => w j)) inf_le_right
      (Finset.sup_le fun j m x h => mem_pow.2 fun i => le_sup (f := W) m (mem_pow.1 h.2 i)) (disjoint_iff_inf_le.2 fun x h => ?_)
    have d := W.disjoint_sup (disjoint_singleton_left.2 n)
    rw [sup_singleton] at d
    exact mem_bot.2 (funext fun i => congrFun (mem_bot.1 (d.le_bot ⟨mem_pow.1 h.1 i, mem_pow.1 h.2 i⟩)) ())

theorem relation {Γ : Ω.Sub (Unit ⊕ Unit)} {U₀ U₁ U₂ V₀ V₂ : Ω.Sub Unit} (g : F Γ) (u₀ : K U₀) (u₁ : K U₁) (u₂ : K U₂) (v₀ : K V₀) (v₂ : K V₂)
    (a : U₀ ≤ U₁) (b : U₁ ≤ U₂) (l : V₀ ≤ V₂) : c (V₂ ⊓ Γ.relImage U₁ ⊔ V₀) + (c (U₁ ⊓ Γ.relPreimage V₀ ⊔ U₀) + c (U₀.prod V₀ ⊓ Γ)) ≤ c (U₂.prod V₂ ⊓ Γ) := by
  have m {V : Ω.Sub Unit} (v : K V) := Class.inf _ (c.le (Class.prod _ u₁ v)) g
  have p : K (V₀.comap (.snd : Mat (Unit ⊕ Unit) _)) := Class.comap _ v₀
  have q : K (U₀.comap (.fst : Mat (Unit ⊕ Unit) _)) := Class.comap _ u₀
  refine ((add_le_add ?_ ?_).trans (c.cut (m v₂) p)).trans (c.mono g (Class.prod _ u₁ v₂) (Class.prod _ u₂ v₂) fun _ h => ⟨b h.1, h.2⟩)
  · convert c.map_le .snd (Class.sup _ (m v₂) (c.le p)) using 2
    rw [Lin.Sub.map_sup]; congr 1
    · rw [Lin.Sub.relImage, inf_comm, ← map_inf_comap, Lin.Sub.prod, inf_right_comm]
    · exact (map_le_iff.2 le_rfl).antisymm' fun x h => ⟨Sum.elim x x, mem_comap.2 (by simpa), by simp⟩
  rw [show U₁.prod V₂ ⊓ Γ ⊓ V₀.comap .snd = U₁.prod V₀ ⊓ Γ by
    rw [inf_right_comm, Lin.Sub.prod, inf_assoc (U₁.comap _), ← comap_inf, inf_of_le_right l]; rfl]
  refine (add_le_add ?_ (le_of_eq (congrArg _ ?_))).trans (c.cut (m v₀) q)
  · convert c.map_le .fst (Class.sup _ (m v₀) (c.le q)) using 2
    rw [Lin.Sub.map_sup]; congr 1
    · rw [relPreimage, inf_comm, ← map_inf_comap, Lin.Sub.prod, inf_comm, inf_assoc]
    · exact (map_le_iff.2 le_rfl).antisymm' fun x h => ⟨Sum.elim x x, mem_comap.2 (by simpa), by simp⟩
  · ext x; exact ⟨fun h => ⟨⟨⟨a h.1.1, h.1.2⟩, h.2⟩, h.1.1⟩, fun h => ⟨⟨h.2, h.1.1.2⟩, h.1.2⟩⟩

theorem preimage_pow {τ : Ω.Map ι κ} {X} (t : K.HasMap τ) (x : K X) (a : F (N ⊓ A)) (h : X ≤ τ.preimage (N.pow _)) :
    c (X ⊓ τ.preimage (A.pow _)) ≤ Nat.card κ * c (N ⊓ A) := by
  have e : X ⊓ τ.preimage (A.pow _) = X ⊓ τ.graph.relSymm.relImage ((N ⊓ A).pow _) := by
    ext v
    refine and_congr_right fun m => ?_
    have := h m
    simp_all
  rw [e, c.eq_unit a, ← c.pow a]
  exact (c.inf_le (Class.relImage _ (c.le (Class.relSymm _ t)) (Class.pow _ a)) x).trans (c.relImage (Class.relSymm _ t) (Class.pow _ a))

end Cost
end RankTwoForms.Hybrid.Narrow

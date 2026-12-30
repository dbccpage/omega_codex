import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Comparison.Defs
import Gln.GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.Ultrapower.ConstantExtension

namespace SteinbergRankThree.Descent.Compare
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
open RankTwoForms (Fun Surf)
variable {ι : Type} [Finite ι]

theorem abs_rk_inf {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {A : Ω.Sub Unit} {C X Y : Ω.Sub ι} {ε : ℝ} (p : rk A < 1)
    (flat : 1 - ε ≤ rawHull k (1 - rk A)⁻¹ ⊤ A) (e0 : 0 ≤ ε) (c : k C) (x : k X) (i : Indep X A) (j : Indep Y A)
    (e : exc C (A.pow ι ⊔ Y) ≤ (1 - rk A) * ε) (r : rk Y ≤ rk C + ε) : |rk (X ⊓ C) - rk (X ⊓ Y)| ≤ (Nat.card ι + 2) * ε := by
  replace p := sub_pos.2 p
  have key {C Y : Ω.Sub ι} (c : k C) (i : Indep Y A) (e : exc C (A.pow ι ⊔ Y) ≤ (1 - rk A) * ε) : rk C ≤ rk Y + ε + Nat.card ι * ε := by
    have := Falls.copies (E := Unit) (P := k.toClass) (N := ⊤) (A := fun _ => A) (c := 1 - rk A) (s := (1 - rk A) * ε) (fun K m _ => by
      have := flat.trans (rawHull_le (by positivity) m)
      rw [excess_of_ge₂ le_top] at this; field_simp at this; simp at this ⊢; linarith) ι _ c (by simp)
    simp at this
    exact le_of_mul_le_mul_left (by linarith [RankTwoForms.Values.excess_pow_le_excess_pow_sup i C]) p
  have z : exc X (A.pow ι ⊔ X) = 0 := excess_eq_zero₂.2 le_sup_right
  have a := key (k.inf x c) (i.inf_left j) (by linarith [RankTwoForms.Values.excess_inf_le_add_of_indep i j X C])
  have b := key (Class.sup _ x c) (i.sup_left j) (by linarith [RankTwoForms.Values.rankModulo_sup_le_add (A.pow ι) X Y X C])
  exact abs_le.2 ⟨by linarith [rk_sup_add_inf X C, rk_sup_add_inf X Y], by linarith⟩

namespace Iso
variable {G : HaarGroup} {A : Base G} {B C : A.Over} {S : Surf B.k} {T : Surf C.k} (σ : Iso B.toBase S) (f : B.Hom C)

theorem rk_inf {Y : B.Ω.Sub ι} (y : B.V.field Y) (X : C.k.Sub ι) : rk (Fun.const _ X ⊓ Fun.map f.emb (σ.emb Y)) = rk (C.const X ⊓ f.fn.emb Y) := by
  refine eq_of_forall_dist_le fun ε e => ?_
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e (2 * (Nat.card ι + 2))
  obtain ⟨R, r, ox⟩ := exists_on X
  obtain ⟨U, u, oy⟩ := exists_on Y
  replace ox : On (R ∪ U) X := On.inl ox; replace oy : On (R ∪ U) Y := On.inr oy
  obtain ⟨_, P, m, flat, -, dis, o, h⟩ := S.exists_presents (f := .id _) (Y := fun _ : Unit => σ.emb Y) (fun _ => by simpa using σ.field y) (r.union u) d
  obtain ⟨K, k, rfl⟩ := σ.field_iff.1 m
  obtain ⟨D, h, -⟩ := h ()
  replace h : RankTwoForms.Fun.Presents δ (σ.emb K) D (σ.emb Y) := by simpa using h
  replace o : On (R ∪ U)ᶜ (σ.emb K) := On.mono o dis.subset_compl_left
  have a := (h.emb f.emb).abs_rk_inf (flat.map f.emb) (SitedFieldEmbedding.on _ o) (SitedFieldEmbedding.on _ (σ.emb.on y oy)) ox
  have ok : On (R ∪ U)ᶜ (f.fn.emb K) := f.fn.emb.on k <| by
    rw [← B.V.field.incl_toLin k] at o ⊢
    exact SitedFieldEmbedding.on _ ((σ.emb.after B.V.field.incl fun _ _ => B.V.field.incl_mem).on_iff.1 o)
  have p : rk K < 1 := σ.emb.rk_eq k ▸ flat.pos
  have exc {Ω : Lin} [Tensor Ω] (τ : PartialFieldEmb B.V.field Ω) : exc (τ (B.const D)) ((τ K).pow ι ⊔ τ Y) = exc (B.const D) (K.pow ι ⊔ Y) := by
    rw [← τ.exc_apply_apply (B.V.le (Ultra.const_mem D)) (Class.sup _ (Class.pow _ k) y), τ.map_sup (Class.pow _ k) y, τ.map_pow k]
  have hull := Ultra.hull_sys f (X := sys ⊤ K) (Sys.over_sys.2 ⟨Class.top _, k, by simpa [excess_of_ge₂]⟩) (inv_nonneg.2 (sub_pos.2 p).le)
  rw [Base.Over.Hom.sys, Sys.map_sys f.fn.emb.toPPoint (Class.top _) k, Sys.hull_sys, Sys.hull_sys] at hull
  have rk' : rk (f.fn.emb K) = rk K := f.fn.emb.rk_eq k
  replace hull : rawHull C.v.const (1 - rk K)⁻¹ ⊤ (f.fn.emb K) = rawHull B.V.const (1 - rk K)⁻¹ ⊤ K := by
    simpa [excess_of_ge₂, rk', (sub_pos.2 p).ne'] using! hull
  have b := abs_rk_inf (k := C.v.const) (A := f.fn.emb K) (ε := δ) (rk'.trans_lt p)
    (by
      rw [rk', hull, ← unnormalisedHull_emb σ.emb B.V.le σ.const_iff (Class.top _) k, S.const_eq, ← σ.emb.rk_eq k]
      simpa using (RankTwoForms.Fun.flat_iff flat.pos).1 flat)
    d.le (Ultra.const_mem (f.emb D)) (Ultra.const_mem X) (On.indep_compl (C.const.on ox) ok) (On.indep_compl (f.fn.emb.on y oy) ok)
    (by rw [← f.fn_const, rk', ← σ.emb.rk_eq k]; exact ((exc f.fn.emb).trans (exc σ.emb).symm).trans_le (σ.emb_const D ▸ h.1))
    (by simpa [f.fn.emb.rk_eq y, σ.emb.rk_eq y] using h.2)
  rw [← Hom.map_inf, Emb.rk_eq] at b
  rw [abs_le] at a b
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem exists_change (c : S.IsChange T f.emb) : ∃ τ : Iso C.toBase T,
    ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : B.Ω.Sub ι⦄, B.v.field X → τ.emb (f.fn.emb X) = Fun.map f.emb (σ.emb X) := by
  have s : SameType (C.const.transfer (Fun.const C.k)) (fun X : {X : B.Ω.Sub Unit // B.v.field X} => f.fn.emb X.1)
      fun X => Fun.map f.emb (σ.emb X.1) := SameType.transfer_iff.2 fun α _ p g X => by
    have a := σ.rk_inf f (blockOf_mem (A := fun X : {X : B.Ω.Sub Unit // B.v.field X} => X.1) (·.2) p g) X
    rw [inf_comm, inf_comm (C.const X)] at a
    convert a using 3
    · exact (PPoint.map_blockOf ((Fun.map f.emb).compPartialFieldEmb σ.emb).toPPoint (A := fun X : {X : B.Ω.Sub Unit // B.v.field X} => X.1) (·.2) p g).symm
    · exact (PPoint.map_blockOf f.fn.emb.toPPoint (A := fun X : {X : B.Ω.Sub Unit // B.v.field X} => X.1) (·.2) p g).symm
  obtain ⟨τ, a, b⟩ : ∃ τ : PartialFieldEmb C.v.field (Fun C.k), (∀ {ι : Type} [Finite ι] (X : C.k.Sub ι), τ (C.const X) = Fun.const _ X) ∧
      ∀ X : B.Ω.Sub Unit, B.v.field X → τ (f.fn.emb X) = Fun.map f.emb (σ.emb X) := by
    obtain ⟨τ, a, b⟩ := s.exists_emb
    refine ⟨τ.restrict (C.v.field_le.2 ⟨C.const_eq.trans_le (SubField.le_adjoin ..), fun _ m ψ => ?_⟩),
      fun X => (a _ (C.const.range_self X)).trans (SitedFieldEmbedding.transfer_apply ..), fun X x => b ⟨X, x⟩⟩
    obtain ⟨T, t, rfl⟩ := C.frames_eq.le m
    rw [← f.fn_K t]
    exact SubField.adjoin_self _ (fun X : {X : B.Ω.Sub Unit // B.v.field X} => f.fn.emb X.1) ⟨_, B.v.field_K (B.ground.mem t) ψ⟩
  replace b ⦃ι : Type⦄ [Finite ι] ⦃X : B.Ω.Sub ι⦄ (x : B.v.field X) : τ (f.fn.emb X) = Fun.map f.emb (σ.emb X) :=
    Base.Over.Hom.emb_ext (τ.comp f.fn.emb fun _ _ _ => f.fn.field) ((Fun.map f.emb).compPartialFieldEmb σ.emb)
      (fun X => show τ (f.fn.emb _) = Fun.map f.emb (σ.emb _) by rw [f.fn_const, a, σ.emb_const, RankTwoForms.Fun.map_const])
      (fun T m ψ => b _ (B.v.field_K (B.ground.mem m) ψ)) x
  suffices e : T.V.field = τ.range from ⟨⟨τ, a, by rw [e]; exact .rfl⟩, b⟩
  rw [c.field_eq]
  refine (S.fieldOver_le (F := τ.range) (fun _ _ X => ⟨_, C.v.const_le (Ultra.const_mem X), a X⟩) fun _ _ _ y => ?_).antisymm ((PartialFieldEmb.range_le _).2 fun _ _ _ x => ?_)
  · obtain ⟨X, x, rfl⟩ := σ.field_iff.1 y
    exact ⟨_, f.fn.field x, b x⟩
  refine PartialFieldEmb.mem_of_adjoin τ (fun _ m => ?_) (fun ⟨⟨_, m⟩, ψ⟩ => ?_) x
  · obtain ⟨X, rfl⟩ := Ultra.exists_const m
    exact (a X).symm ▸ S.fieldOver_const X
  obtain ⟨T, t, rfl⟩ := C.frames_eq.le m
  have k := B.v.field_K (B.ground.mem t) ψ
  exact (f.fn_K t ψ ▸ b k).symm ▸ S.fieldOver_map (σ.field k)

end Iso
end SteinbergRankThree.Descent.Compare

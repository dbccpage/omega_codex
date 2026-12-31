import Gln.GaussianModel.RankTwo.Multipliers.Balls.Centre
import Gln.GaussianModel.RankTwo.BaseChange.Values.GenericPoints

noncomputable section
namespace RankTwoForms.Balls
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Surf

variable {K K' L : Ground} {Q : ℕ} {f : K.Hom L} {z : Fin Q → Centre K L} {F F' : SubField L.k}

def Successive (z : Fin Q → Centre K L) : Prop :=
  ∀ j, ∃ (K' : _) (g : K.Hom K') (w : Centre K' L), z j = w.restrict g ∧ ∀ i < j, ∃ v : Centre K K', z i = v.push w.toHom

theorem exists_successive (K : Ground) (Q) : ∃ (L : _) (f : K.Hom L) (z : Fin Q → Centre K L), (∀ i, (z i).toHom = f) ∧ Successive z := by
  induction Q with
  | zero => exact ⟨K, K.id, Fin.elim0, (·.elim0), (·.elim0)⟩
  | succ Q ih =>
    obtain ⟨L, f, z, b, h⟩ := ih
    obtain ⟨M, ⟨c⟩⟩ : ∃ M, Nonempty (Centre L M) := ⟨_, ⟨L.centre⟩⟩
    refine ⟨M, c.toHom.comp f, Fin.snoc (fun i => (z i).push c.toHom) (c.restrict f), Fin.lastCases ?_ fun i => ?_, Fin.lastCases ?_ fun j => ?_⟩
    · rw [Fin.snoc_last]; rfl
    · rw [Fin.snoc_castSucc, ← b i]; rfl
    · exact ⟨L, f, c, by simp, Fin.lastCases (by simp) fun i _ => ⟨z i, by simp⟩⟩
    obtain ⟨K', g, w, e, h⟩ := h j
    refine ⟨K', g, w.push c.toHom, by rw [Fin.snoc_castSucc, e]; rfl, Fin.lastCases (fun l => (l.not_ge (Fin.le_last _)).elim) fun i l => (h i l).imp fun v e => ?_⟩
    rw [Fin.snoc_castSucc, e]; rfl

theorem generic_range (z : Centre K L) : K.S.Generic z.emb z.emb.range z.value := ⟨le_rfl, by
  rintro ι _ _ Y ⟨C, -, rfl⟩ y
  have c : K.S.V.field (Fun.const _ C) := K.S.V.le (K.S.const_eq ▸ SitedFieldEmbedding.range_self ..)
  rw [← map_const, ← Hom.map_inf, (Fun.map z.emb).rk_eq, ← z.value.rk_eq (K.S.V.field.inf c y), z.value.map_inf c y, ← z.value_const]⟩

theorem generic_restrict {z : Centre K' L} (h : K'.S.Generic z.emb F z.value) (g : K.Hom K') (lo : (z.restrict g).emb.range ≤ F') (hi : F' ≤ F) :
    K.S.Generic (z.restrict g).emb F' (z.restrict g).value := ⟨lo, fun c y => by
  obtain ⟨e, eq⟩ := g.change
  have := e.field y
  rw [eq] at this
  exact (h.rk_eq (hi c) this).trans (congrArg (fun σ : SitedFieldEmbedding _ _ => rk (_ ⊓ σ _)) (map_comp z.emb g.emb).symm)⟩

theorem Successive.independent (h : Successive z) (b : ∀ i, (z i).toHom = f) : K.S.Independent f.emb f.emb.range fun i => (z i).value := fun j => by
  obtain ⟨K', g, w, e, h⟩ := h j
  beta_reduce
  rw [← b j, e]
  refine generic_restrict (generic_range w) g le_sup_left (sup_le ((SitedFieldEmbedding.range_le _).2 fun _ _ _ => w.emb.range_self _) (iSup₂_le fun i l => ?_))
  obtain ⟨v, e⟩ := h i l
  rw [e]
  rintro ι _ _ ⟨Y, -, rfl⟩
  exact w.emb.range_self _

theorem independent_restrict (h : K.S.Independent f.emb f.emb.range fun i => (z i).value) (b : ∀ i, (z i).toHom = f) (g : K'.Hom K) :
    K'.S.Independent (f.comp g).emb (f.comp g).emb.range fun i => ((z i).restrict g).value := fun j => by
  obtain rfl := b j
  refine generic_restrict (h j) g le_sup_left (sup_le_sup ((SitedFieldEmbedding.range_le _).2 fun _ _ _ => (z j).emb.range_self _) (iSup₂_mono fun i _ => ?_))
  rintro ι _ _ ⟨Y, y, rfl⟩
  obtain ⟨e, eq⟩ := g.change
  exact ⟨_, eq ▸ e.field y, rfl⟩

end RankTwoForms.Balls

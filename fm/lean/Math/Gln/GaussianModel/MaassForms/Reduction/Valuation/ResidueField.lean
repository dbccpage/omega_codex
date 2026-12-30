import Gln.GaussianModel.MaassForms.Reduction.Valuation.ResidueLifting
import Gln.GaussianModel.MaassForms.RichFields.CauchyCriterion
import Gln.GaussianModel.Foundations.Fibres.Packings

namespace Maass.Reduction.Valuation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology
noncomputable section

variable {F Ω : Lin} [Tensor F] [Tensor Ω] {ι κ : Type} [Finite ι] [Finite κ] {x : Point F Ω} {C : SubField F}

structure HasConstants (x : Point F Ω) (C : SubField F) : Prop where
  rich : C.Rich
  old {ι : Type} [Finite ι] (X : F.Sub ι) : old C X
  rk_sup ⦃ι : Type⦄ [Finite ι] ⦃X Y : F.Sub ι⦄ : C X → C Y → rk (X ⊔ Y) ≤ rk (x X ⊔ x Y)

namespace HasConstants
variable (h : HasConstants x C)

def emb : PartialFieldEmb C Ω := (x.toPPoint C).toPartialFieldEmb h.rk_sup

theorem «extends» : (x.toPPoint ⊤).Extends h.emb := ⟨le_top, fun _ => rfl⟩

include h

theorem exists_induces (o : Onto x) {σ : SitedFieldEmbedding F F} (s : ∀ ⦃ι : Type⦄ [Finite ι] (Y : F.Sub ι), ∃ X, σ X = Y)
    (c : ∀ {ι : Type} [Finite ι] {X : F.Sub ι}, C X → C (σ X)) (u : ∀ X Y : F.Sub Unit, x (σ X) ≤ x (σ Y) ↔ x X ≤ x Y) : ∃ σ', Induces x σ σ' := by
  refine exists_induces_of_le_iff o s fun {ι} _ X Y => ?_
  rcases isEmpty_or_nonempty ι with e | e
  · constructor <;> intro _ z _ <;> simp [Subsingleton.elim z 0]
  have key {S} {X Y : F.Sub ι} {Φ} (p : IsPacking Φ) (m : C Φ) (a : On S X) (b : On S Y) (o : On Sᶜ Φ) :
      x (pack Φ X) ≤ x (pack Φ Y) ↔ x X ≤ x Y := by
    have q : IsPacking (x Φ) := h.extends.toFound.isPacking m p
    have e {X : F.Sub ι} (a : On S X) : x (pack Φ X) = pack (x Φ) (x X) := h.extends.map_pack m p trivial ⟨S, a, o⟩
    rw [e a, e b, q.packs.pack_le_iff (x.indep ⟨S, a, o⟩).base (x.indep ⟨S, b, o⟩).base q.base_ne_bot]
  obtain ⟨S, n, a⟩ := exists_on X; obtain ⟨T, n', b⟩ := exists_on Y
  obtain ⟨Φ, p, m⟩ := h.rich.packings ι
  obtain ⟨g, -, d⟩ := exists_perm_off (n.union n') (X := (⊤ : F.Sub Unit)) (by simp) Φ
  have a : On (S ∪ T) X := On.inl a; have b : On (S ∪ T) Y := On.inr b
  rw [← key (p.perm g) (C.perm_mem g m) a b d, ← key ((p.perm g).hom σ.toHom) (c (C.perm_mem g m)) (σ.on a) (σ.on b) (σ.on d), ← u (pack _ X)]
  simp

variable [Complete F] [Complete Ω]

theorem value_mem_overfield (X : F.Sub ι) : Maass.old h.emb.range (x X) := h.rich.value_mem_overfield h.extends (fun _ _ _ => h.emb.range_self) trivial (h.old X)

theorem exists_isCompl {Y : Ω.Sub ι} (y : Maass.old h.emb.range Y) : ∃ D, IsCompl Y (x D) := by
  obtain ⟨_, ⟨D, -, rfl⟩, i⟩ := (h.rich.range h.emb).exists_isCompl y
  exact ⟨D, i⟩

theorem exists_inf (X Y : F.Sub ι) : ∃ Z ≤ X, x Z = x X ⊓ x Y := by
  obtain ⟨D, i⟩ := h.exists_isCompl ((Maass.old _).sup (h.value_mem_overfield X) (h.value_mem_overfield Y))
  have e := map_sup_of_inf x.toSpec (i.disjoint.mono_left le_sup_right).eq_bot
  refine ⟨X ⊓ (Y ⊔ D), inf_le_left, ?_⟩
  rw [map_inf_of_sup _ (by rw [e, ← sup_assoc, i.sup_eq_top]), e]
  calc _ = x X ⊓ ((x Y ⊔ x D) ⊓ (x X ⊔ x Y)) := by rw [inf_comm (x Y ⊔ _), ← inf_assoc, inf_sup_self]
    _ = _ := by rw [sup_inf_assoc_of_le _ le_sup_right, i.symm.inf_eq_bot, sup_bot_eq]

theorem exists_map (f : Mat ι κ) (X : F.Sub ι) : ∃ Z, x Z = (x X).map f := by
  obtain ⟨D, i⟩ := h.exists_isCompl ((Maass.old _).inf (h.value_mem_overfield X) (Class.comap _ (f := f) (Class.bot _)))
  obtain ⟨Z, -, e⟩ := h.exists_inf D X
  have z : x Z ⊓ ker f = ⊥ := by rw [e, inf_assoc, i.symm.inf_eq_bot]
  refine ⟨Z.map f, (x.map_map_of_rk f (by have := rk_exact f (x Z); rw [z, rk_bot, Spec.rk_eq] at this; linarith [rk_map_le f Z])).trans ?_⟩
  have : x X ⊓ ker f ⊔ x Z = x X := by rw [e, ← sup_inf_assoc_of_le _ inf_le_left, i.sup_eq_top, top_inf_eq]
  rw [← this, Lin.Sub.map_sup, eq_comm, sup_eq_right]
  exact (map_le_iff.2 inf_le_right).trans bot_le

theorem exists_near (Z X : F.Sub ι) : ∃ Z', x Z' = x X ∧ dist Z Z' ≤ dist (x Z) (x X) := by
  obtain ⟨P, l, p⟩ := h.exists_inf Z X
  obtain ⟨D, i⟩ := h.exists_isCompl (h.value_mem_overfield P)
  obtain ⟨Q, -, q⟩ := h.exists_inf D X
  have e : x (P ⊔ Q) = x X := by
    rw [map_sup_of_inf _ (by simp [q, ← inf_assoc, i.inf_eq_bot]), q, ← sup_inf_assoc_of_le _ (p.trans_le inf_le_right), i.sup_eq_top, top_inf_eq]
  refine ⟨_, e, ?_⟩
  have a := congrArg rk e; have b := congrArg rk p; have c := rk_sup_add_inf (x Z) (x X)
  simp only [Spec.rk_eq] at a b c
  rw [dist_eq_rk, dist_eq_rk]; linarith [rk_sup_add_inf Z (P ⊔ Q), rk_mono (le_inf l (le_sup_left (b := Q)))]

def residue : SubField Ω where
  Mem Y := ∃ X, x X = Y
  top := ⟨⊤, by simp⟩
  inf := by rintro _ _ _ _ ⟨X, rfl⟩ ⟨Y, rfl⟩; exact (h.exists_inf X Y).imp fun _ => And.right
  map := by rintro _ _ _ _ f _ ⟨X, rfl⟩; exact h.exists_map f X
  comap := by
    rintro _ _ _ _ f _ ⟨X, rfl⟩
    obtain ⟨Z, -, e⟩ := h.exists_inf (X.comap .snd) (relOfMat f)
    rw [← relPreimage_relOfMat, relPreimage, ← x.map_relOfMat, ← x.map_comap_snd, ← e]; exact h.exists_map _ _
  perm_mem := by rintro _ _ g _ ⟨X, rfl⟩; exact ⟨perm g X, by simp⟩
  closed ι _ := isClosed_of_closure_subset fun Y y => by
    have (n : ℕ) : ∃ X, dist Y (x X) < 2⁻¹ ^ n := by
      obtain ⟨_, ⟨X, rfl⟩, d⟩ := Metric.mem_closure_iff.1 y (2⁻¹ ^ n) (by positivity); exact ⟨X, d⟩
    choose X d using this
    choose step e l using h.exists_near (ι := ι)
    let Z (n : ℕ) : F.Sub ι := n.rec (X 0) fun n Z => step Z (X (n + 1))
    have z (n) : x (Z n) = x (X n) := by cases n; exacts [rfl, e ..]
    obtain ⟨A, t, -⟩ := exists_tendsto_of_geometric (X := Z) (C := 2) (r := 2⁻¹) (by norm_num) fun n => (l ..).trans (by
      rw [z]; linarith [dist_triangle_left (x (X n)) (x (X (n + 1))) Y, d n, d (n + 1), pow_succ (2⁻¹ : ℝ) n, dist_nonneg (x := Y) (y := x (X n))])
    refine ⟨A, tendsto_nhds_unique ((x.continuous.tendsto A).comp t) (tendsto_iff_dist_tendsto_zero.2 ?_)⟩
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [Function.comp, z, dist_comm]; exact (d n).le)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

theorem exists_onto : ∃ (k : Lin) (_ : Tensor k) (_ : Complete k) (_ : IsRich k) (ρ : Point F k) (j : SitedFieldEmbedding k Ω),
    Onto ρ ∧ HasConstants ρ C ∧ ∀ {ι : Type} [Finite ι] (X : F.Sub ι), j (ρ X) = x X := by
  have r : h.residue.Rich := (h.rich.range h.emb).hasPackingsAndSwaps_of_le_of_le (fun _ _ _ ⟨X, _, e⟩ => ⟨X, e⟩) (by rintro _ _ _ ⟨X, rfl⟩; exact h.value_mem_overfield X)
  let ρ := (h.residue.toLin.toPPoint.comp (x.toPPoint ⊤) fun _ _ X _ => ⟨X, rfl⟩).total
  have e {ι : Type} [Finite ι] (X : F.Sub ι) : h.residue.incl (ρ X) = x X := h.residue.incl_toLin ⟨X, rfl⟩
  refine ⟨_, _, inferInstance, r.isRich_lin, ρ, _, fun ι _ Y => ?_, ⟨h.rich, h.old, fun ι _ X Y a b => ?_⟩, e⟩
  · exact (h.residue.incl_mem Y).imp fun X k => h.residue.incl.eq_iff.1 ((e X).trans k)
  · simpa only [← e, ← Hom.map_sup, Emb.rk_eq] using h.rk_sup a b

end HasConstants
end
end Maass.Reduction.Valuation
